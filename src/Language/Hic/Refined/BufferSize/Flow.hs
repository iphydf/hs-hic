{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}

-- | Data flow analysis of the buffer size facts, with the invariants of loops.
module Language.Hic.Refined.BufferSize.Flow
    ( Flow (..)
    , duringStmt
    , slotVar
    , uncastWith
    , divided
    , pictureFacts
    , picturesIn
    , planeOf
    , tableField
    , sibling
    , heldLength
    , isAssumed
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard)
import           Control.Monad.Identity                   (Identity (..))
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Function                            ((&))
import           Data.List                                (nub, partition)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isJust, isNothing,
                                                           listToMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.DataFlow               (DataFlow (..))
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Held     (keepsIndex)
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Transfer
import qualified Language.Hic.Refined.Inference.Libraries as Libraries

-- | The function whose facts we work out.
newtype Flow l = Flow (FunctionCtx l)

instance DataFlow Identity Flow Text Facts () where
    emptyFacts _ = return Unreached
    join (Flow ctx) a b = return (writtenOnOneSide ctx a b (joinFacts (sizeHints ctx) a b))
    joinLoop (Flow ctx) a b = return (writtenOnOneSide ctx a b (joinLoopFacts (sizeHints ctx) [] [] a b))
    joinLoopHead (Flow ctx) stmts =
        let written = writtenIn stmts
            kept = unchangedIn ctx stmts
            guesses = stepGuesses ctx stmts
            loopLimits = limitGuesses ctx kept stmts
            -- If we don't know the range of a place, we use the range of the
            -- type.
            typed = [ (n, r)
                    | Fix (BinaryExpr x op y) <- concatMap subnodes stmts, isJust (comparison op)
                    , Just (n, _) <- [trackedPath ctx x, trackedPath ctx y], Just r <- [Map.lookup n (fcIntBounds ctx)] ]
        in \before0 round' ->
            let before = addRangeBounds typed (sizedApart written before0)
            in return (writtenOnOneSide ctx before round' (keepingEntry kept before (joinLoopFacts (sizeHints ctx) (guesses before) loopLimits before round')))
    widen (Flow ctx) old new = return (keepElements ctx new (withinTypes ctx (widenFacts old new)))
    widenLoop (Flow ctx) stmts paths =
        let kept = unchangedIn ctx stmts
            cap = capped ctx paths
        in \old new -> return (cap new (keepElements ctx new (withinTypes ctx (widenFactsKeeping kept old new))))
    transfer (Flow ctx) _ _ facts stmt = return (stepFacts ctx facts stmt, Set.empty)
    atLoopHead (Flow ctx) paths = let sums = loopSums ctx paths; written = writtenIn (concat paths) in \before back -> return . sums (sizedApart written before) back
    pureTransfer _ = True

-- | Variables assigned, incremented, decremented, address-taken, or declared
-- in the given statements.
writtenIn :: [C.Node (Lexeme Text)] -> Set.Set Text
writtenIn = List.foldl' (flip go) Set.empty
  where
    go (Fix n) acc =
        let acc' = case n of
                AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> Set.insert v acc
                UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> Set.insert v acc
                VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> Set.insert v acc
                _ -> acc
        in List.foldl' (flip go) acc' n

-- | At a loop head, replace any buffer size that depends on loop-modified
-- variables with a fixed symbol equal to its entry value. Because the symbol
-- never changes, 'loopSums' can bound cursors advancing through the buffer.
sizedApart :: Set.Set Text -> Facts -> Facts
sizedApart _ Unreached = Unreached
sizedApart written facts@Facts{fPointers = ps}
    | Map.null moving = facts
    | otherwise = List.foldl' bound (withPointers (Map.map apart) facts) (Map.toList moving)
  where
    moving = Map.fromList [ (o, b) | Pointer o (Size b) <- Map.elems ps, any (`Set.member` written) (Map.keys (linVars b)) ]
    symbol o = "size@" <> o
    apart (Pointer o (Size b))
        | Map.lookup o moving == Just b = Pointer o (Size (linVar (symbol o)))
    apart pt = pt
    bound fs (o, b) =
        let v = linVar (symbol o)
        in setRange (symbol o) (rangeOfLin facts b) (addIneq (v `linMinus` b) (addIneq (b `linMinus` v) fs))

-- | Candidate linear expressions that may remain bounded below by their
-- loop-entry value across iterations, passed to 'joinLoopFacts' for
-- verification. Generates two kinds of candidates against a unit-stepped
-- counter @u@:
--
-- * @w - k*u@ when @w@ is only incremented by at least @k > 1@ per iteration
--   (using 'offsetVar' for pointers).
-- * @k*u - w@ when @w += v@ appears alongside a comparison of @v@ against a
--   positive constant @k@ (e.g. @total += count; if (count < MAX) break;@),
--   or when @w@ is a wider integer accumulator updated only by @+=@ of
--   expressions with a finite positive upper bound @k > 1@ (e.g. summing
--   @uint32_t@ elements into @int64_t@).
stepGuesses :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Facts -> [Map Text Integer]
stepGuesses ctx stmts = \case
    Unreached -> []
    facts ->
        let steps = Map.fromListWith (++) [ (v, [evalStep facts s]) | (v, s) <- stepItems ]
            totals = Map.map (fmap sum . sequence) (Map.withoutKeys steps others)
            upperSteps = Map.fromListWith (++) [ (v, [evalMaxStep facts s]) | (v, s) <- stepItems ]
            upperTotals = Map.map (fmap sum . sequence) (Map.withoutKeys upperSteps others)
            unitSteps = [ u | (u, Just 1) <- Map.toList totals ]
        in if null unitSteps then []
           else [ Map.fromList [(named w, 1), (named u, negate k)]
                | u <- unitSteps
                , (w, Just k) <- Map.toList totals
                , k > 1
                ]
                ++ [ Map.fromList [(u, k), (w, -1)]
                   | let added = nubOrd [ (w, k) | (w, y) <- addPairs, Range (Just k) (Just k') <- [rangeOf ctx facts y], k == k', k > 0 ]
                   , u <- unitSteps
                   , (w, k) <- added
                   , w /= u
                   ]
                ++ [ Map.fromList [(u, k), (w, -1)]
                   | u <- unitSteps
                   , (w, Just k) <- Map.toList upperTotals
                   , w /= u, k > 1
                   , Just wt <- [Map.lookup w (fcTypes ctx) >>= integerType (fcEnv ctx)]
                   , maybe False (> k) (rHigh (itHolds wt))
                   ]
  where
    nodes = concatMap subnodes stmts
    addPairs =
        [ (w, y)
        | Fix (AssignExpr (Fix (VarExpr (L _ _ w))) C.AopPlus e) <- nodes
        , Fix (VarExpr (L _ _ v)) <- [stripped e]
        , Fix (BinaryExpr a op b) <- nodes
        , op `elem` [C.BopLt, C.BopLe, C.BopGt, C.BopGe, C.BopEq, C.BopNe]
        , (x, y) <- [(a, b), (b, a)]
        , Fix (VarExpr (L _ _ v')) <- [stripped x], v' == v
        ]
    stepItems = [ it | Fix n <- nodes, Just it <- [stepItem n] ]
    others = Set.fromList [ v | Fix n <- nodes, isNothing (stepItem n), v <- storedBy n ]
    named v = case Map.lookup v (fcTypes ctx) of
        Just t | isPointerType (resolveType (fcEnv ctx) t) -> offsetVar v
        _                                                  -> v
    stepItem = \case
        UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v)))    -> Just (v, Left (Just 1))
        UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v)))    -> Just (v, Left Nothing)
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopPlus e -> Just (v, Right e)
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopMinus _ -> Just (v, Left Nothing)
        _                                                -> Nothing
    evalStep _ (Left d)      = d
    evalStep facts (Right e) = rLow (rangeOf ctx facts e) >>= \d -> if d >= 0 then Just d else Nothing
    evalMaxStep _ (Left d)      = d
    evalMaxStep facts (Right e) = rHigh (rangeOf ctx facts e) >>= \d -> if d > 0 then Just d else Nothing
    storedBy = \case
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> [v]
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> [v]
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _      -> [v]
        _                                                -> []

-- | Candidates @limit - v@ that may stay at least 1 at the loop head, for a
-- counter @v@ that the loop counts up and tests with @v == limit@ or
-- @v != limit@, where the loop doesn't change @limit@. 'joinLoopFacts' checks
-- them on the way in and on every way back.
limitGuesses :: FunctionCtx Text -> Set.Set Text -> [C.Node (Lexeme Text)] -> [Map Text Integer]
limitGuesses ctx kept stmts = nubOrd
    [ Map.fromList [(limit, 1), (v, -1)]
    | not (Set.null counted)
    , Fix (BinaryExpr a op b) <- nodes
    , op `elem` [C.BopEq, C.BopNe]
    , (x, y) <- [(a, b), (b, a)]
    , Fix (VarExpr (L _ _ v)) <- [stripped x]
    , Fix (VarExpr (L _ _ limit)) <- [stripped y]
    , Set.member v counted
    , Set.member limit kept
    , all isInteger [v, limit]
    ]
  where
    nodes = concatMap subnodes stmts
    counted = Set.fromList [ v | Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v)))) <- nodes ]
    isInteger v = isJust (Map.lookup v (fcTypes ctx) >>= integerType (fcEnv ctx))

-- | Derive loop-invariant upper bounds for linear combinations of loop counters
-- (local integers and pointer offsets) with non-positive net change along every
-- loop path, even if individual terms grow. Counters must update
-- unconditionally by constants, path-local immutable variables (e.g. @data +=
-- n; length -= n;@), or constant pointer-advancing calls. Candidate invariants
-- must also satisfy back-edge facts to rule out unsigned wraparound. We
-- precompute candidate combinations from the loop paths.
loopSums :: FunctionCtx Text -> [[C.Node (C.Lexeme Text)]] -> Facts -> Facts -> Facts -> Facts
loopSums ctx paths
    | null sums = const (const id)
    | otherwise = \before back joined -> case (before, back, joined) of
        (Facts{}, Facts{}, Facts{}) ->
            let candidateIneqs = nubOrd
                    [ ineq
                    | c <- sums
                    , ineq <- take 1 ([ entry `linMinus` Lin c 0 | entry <- entryAs (normalise before (Lin c 0)) ]
                                      -- For a pointer cursor, try a symbolic
                                      -- upper bound in loop-invariant
                                      -- variables.
                                      ++ [ bound `linMinus` Lin c 0 | any (isJust . cursorOf') (Map.keys c), bound <- take 1 (filter (not . Map.null . linVars) (boundsIn unwritten before (Lin c 0))) ]
                                      ++ numberOf before c)
                              -- Also include the numeric entry bound when a
                              -- cursor moves by a fixed multiple (> 2) of
                              -- another counter, even if a symbolic bound was
                              -- already added.
                              ++ [ n | any (isJust . cursorOf') (Map.keys c), any ((> 2) . abs) (Map.elems c), n <- numberOf before c ] ]
                -- Accept candidates that already hold on @back@. On branching
                -- loops, internal joins can drop multi-variable or scaled sums,
                -- so check the rest together on every loop path and drop any
                -- that fail until the rest hold ('houdini'). Single-path loops
                -- have no internal joins, so anything failing on @back@ is out.
                (direct, pending) = partition (holdsOn back) candidateIneqs
                verified
                    | null pending || null (drop 1 paths) = direct
                    | otherwise = direct ++ houdini (List.foldl' (flip addIneq) joined direct) pending
            in List.foldl' (flip addIneq) joined verified
        _ -> joined
  where
    holdsOn fs ineq =
        lowerLinAtLeast fs 0 ineq
        || lowerLinAtLeast (typedFacts ctx fs ineq) 0 ineq
    houdini base xs
        | null xs = []
        | otherwise =
            let seed = List.foldl' (flip addIneq) base xs
                stepPath remaining p
                    | null remaining = []
                    | otherwise = case List.foldl' (stepFacts ctx) seed p of
                        Unreached -> remaining
                        fs        -> filter (holdsOn fs) remaining
                kept = List.foldl' stepPath xs paths
            in if length kept == length xs then kept else houdini base kept
    written = Set.fromList [ v | p <- steps, (v, _) <- p ]
    unwritten = (`Set.notMember` written)
    numberOf before c = [ Lin (Map.map negate c) hi | Just hi <- [upperLin before (Lin c 0)] ]
    entryAs l = [ l | not (Map.null (linVars l)), all unwritten (Map.keys (linVars l)) ]
    -- Drop combinations subsumed by a larger one that keeps the same terms
    -- and adds extra variables with positive coefficients.
    sums = [ c | c <- qualifying, not (any (`saysAllOf` c) qualifying) ]
    saysAllOf c' c = Map.size c' > Map.size c
        && and [ Map.lookup v c' == Just n | (v, n) <- Map.toList c ]
        && all (> 0) (Map.elems (Map.difference c' c))
    qualifying =
        [ c
        | not (null paths)
        , c <- candidates
        , let terms = [ [ linScale n (Map.findWithDefault (linConstant 0) v d) | (v, n) <- Map.toList c ] | d <- deltas ]
        , all (\ts -> let l = List.foldl' linPlus (linConstant 0) ts in Map.null (linVars l) && linConst l <= 0) terms
        -- Skip combinations with no growing term. Individual counters already
        -- imply these.
        , any (any (\l -> not (Map.null (linVars l)) || linConst l > 0)) terms
        ]
    steps = map stepsOn paths
    deltas = [ Map.fromListWith linPlus [ (v, k) | (v, Just k) <- p ] | p <- steps ]
    unknown = Set.fromList [ v | p <- steps, (v, Nothing) <- p ]
    counters = Set.toList (Set.fromList [ v | d <- deltas, v <- Map.keys d ] `Set.difference` unknown)
        & filter (\v -> Set.notMember v (fcEscaped ctx) && (maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup v (fcTypes ctx)) || isJust (cursorOf' v)) && not (Map.member v (envGlobals (fcEnv ctx))))
        & take 8
    candidates = [ Map.fromList (zip vs ns) | vs <- subsetsUpTo 3 counters, ns <- signs (length vs) ]
        -- Pairs where one counter moves twice as far as another (e.g. two
        -- elements per step).
        ++ [ Map.fromList [(a, na), (b, 2 * nb)] | a <- counters, b <- counters, a /= b, na <- [1, -1], nb <- [1, -1] ]
        -- Pairs where one counter moves by a fixed multiple (> 2) of another
        -- on every path (e.g. a cursor advancing one record per count).
        ++ [ Map.fromList [(a, n), (b, negate (n * k))] | a <- counters, b <- counters, a /= b, Just k <- [timesAsFar a b], n <- [1, -1] ]
    timesAsFar a b = case nubOrd [ (linConst da, linConst db) | d <- deltas, let da = moveOf a d, let db = moveOf b d, da /= linConstant 0 || db /= linConstant 0 ] of
        ways@((da, db) : _)
            | db > 0, da `mod` db == 0, let k = da `div` db, k > 2
            , all (\(x, y) -> x == k * y) ways
            , all (\d -> Map.null (linVars (moveOf a d)) && Map.null (linVars (moveOf b d))) deltas -> Just k
        _ -> Nothing
    moveOf v = Map.findWithDefault (linConstant 0) v
    signs n = sequence (replicate n [1, -1])
    subsetsUpTo :: Int -> [a] -> [[a]]
    subsetsUpTo k xs = filter (not . null) (go k xs)
      where
        go 0 _        = [[]]
        go _ []       = [[]]
        go m (y : ys) = map (y :) (go (m - 1) ys) ++ go m ys
    -- Per-statement update along a loop path: a constant, a path-local
    -- immutable variable, or Nothing (unknown). Conditional updates record
    -- Nothing to exclude the affected counter instead of treating it as
    -- unconditional or unchanged. Local pointers track offsets via 'offsetVar'.
    stepsOn way =
        [ (counter v, if always then k else Nothing)
        | (i, stmt) <- zip [0 :: Int ..] way
        , not (isAssumed stmt)
        , (always, Fix n) <- evaluatedExprs stmt
        , (v, k) <- case n of
            UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v))) -> [(v, Just (linConstant 1))]
            UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v))) -> [(v, Just (linConstant (-1)))]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopPlus e -> [(v, amount i e)]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopMinus e -> [(v, linScale (-1) <$> amount i e)]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq e -> [(v, linConstant <$> movedOn i v e)]
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> [(v, Nothing)]
            UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> [(v, Nothing)]
            VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> [(v, Nothing)]
            _ -> []
        ]
      where
        amount i e = (linConstant <$> number e) <|> (linVar <$> fixedAt i e)
        -- Constant element advance when a pointer is reassigned from a call in
        -- 'envReturnsInto', allowing an intermediate immutable local variable
        -- as long as the pointer is not modified in between.
        movedOn i v e = case unParen e of
            Fix (VarExpr (L _ _ w))
                | Set.notMember w moved, Set.notMember w (fcEscaped ctx)
                , [(j, call)] <- [ (j, c) | (j, st) <- zip [0 ..] way, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w') _)) (Just c)) <- subnodes st, w' == w ]
                , j < i
                , null [ () | (h, st) <- zip [0 ..] way, h > j, h < i, Fix n' <- subnodes st, movesVar v n' ] -> returnedOn v call
            call -> returnedOn v call
        returnedOn v call = case unParen call of
            Fix (CastExpr _ x) -> returnedOn v x
            Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)
                | Map.notMember f (fcTypes ctx)
                , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx)), Map.null vars
                , arg : _ <- drop k args
                , Fix (VarExpr (L _ _ v')) <- unParen arg, v' == v
                , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
                , sameElements ctx (sigReturn sig) (exprType ctx arg) -> Just c
            _ -> Nothing
        movesVar v = \case
            AssignExpr (Fix (VarExpr (L _ _ v'))) _ _ -> v' == v
            UnaryExpr o (Fix (VarExpr (L _ _ v'))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> v' == v
            _ -> False
        -- Local integer variable never reassigned on any path and declared
        -- before step @i@ if declared on this path.
        fixedAt i (Fix e) = case e of
            ParenExpr x -> fixedAt i x
            VarExpr (L _ _ w)
                | Set.notMember w moved
                , Set.notMember w (fcEscaped ctx)
                , maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup w (fcTypes ctx))
                , not (Map.member w (envGlobals (fcEnv ctx)))
                , all (< i) [ j | (j, st) <- zip [0 ..] way, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w') _)) _) <- subnodes st, w' == w ] -> Just w
            _ -> Nothing
    -- Variables assigned, incremented, decremented, or address-taken on any
    -- path (excluding declarations).
    moved = Set.fromList
        [ v
        | way <- paths, stmt <- way, not (isAssumed stmt), (_, Fix n) <- evaluatedExprs stmt
        , v <- case n of
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> [v]
            UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [v]
            _ -> []
        ]
    counter v = if isPointer v then offsetVar v else v
    isPointer v = maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (resolveType (fcEnv ctx) <$> Map.lookup v (fcTypes ctx))
    -- Extract the local pointer variable from an offset counter name.
    cursorOf' w = do
        v <- T.stripSuffix "@" w
        True <- Just (isPointer v)
        return v
    -- Evaluate a constant expression built only from literals and named
    -- constants.
    number e = case rangeOf ctx noFacts e of
        Range (Just a) (Just b) | a == b, null [ () | Fix (VarExpr (L _ _ v)) <- subnodes e, not (Map.member v (envConstants (fcEnv ctx))) ] -> Just a
        _ -> Nothing

-- | Clamp integer ranges in 'Facts' to the C type bounds. This restores type
-- limits after widening drops them.
withinTypes :: FunctionCtx Text -> Facts -> Facts
withinTypes _ Unreached = Unreached
withinTypes ctx facts = mapRanges clamp facts
  where
    clamp v r = maybe r (intersectRange r . itCanHold) (typeOfPlace ctx v >>= integerType (fcEnv ctx))

-- | Non-escaped local variables not modified, address-taken, or declared in
-- the given loop statements.
unchangedIn :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Set.Set Text
unchangedIn ctx stmts = Set.fromList
    [ v
    | v <- Map.keys (fcTypes ctx)
    , Set.notMember v changed
    , Set.notMember v (fcEscaped ctx)
    , not (Map.member v (envGlobals (fcEnv ctx)))
    ]
  where
    changed = List.foldl' (flip go) Set.empty stmts
    go (Fix node) acc =
        let acc' = case node of
                AssignExpr x _ _                                              -> addNamed x acc
                UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> addNamed x acc
                VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _                   -> Set.insert v acc
                VLA _ (L _ _ v) _                                             -> Set.insert v acc
                _                                                             -> acc
        in List.foldl' (flip go) acc' node
    addNamed (Fix node) acc = case node of
        VarExpr (L _ _ v) -> Set.insert v acc
        ParenExpr x       -> addNamed x acc
        _                 -> acc

-- | Preserve upper bounds during widening for counters that the loop only
-- increments by 1 under a constant guard @v < k@ ('cappedIn'), or pointer
-- iterators over sentinel-terminated @const@ local arrays ('sentinelCappedIn'),
-- when @new@ already satisfies the bound.
capped :: FunctionCtx Text -> [[C.Node (Lexeme Text)]] -> Facts -> Facts -> Facts
capped ctx paths =
    let fixedCaps = cappedIn ctx paths
    in \new widened -> case new of
        Facts{} -> List.foldl' (cap new) widened (fixedCaps ++ sentinelCappedIn ctx paths new)
        _       -> widened
  where
    cap new fs (v, k)
        | maybe False (<= k) (rHigh (rangeIn new v)) = setRange v (intersectRange (rangeIn fs v) (Range Nothing (Just k))) fs
        | otherwise = fs
    rangeIn fs v = case fs of
        Facts{} -> Map.findWithDefault unknownRange v (fInts fs)
        _       -> unknownRange

-- | Variables modified (assigned, incremented, decremented, address-taken, or
-- declared) within a statement.
changesIn :: C.Node (Lexeme Text) -> [Text]
changesIn stmt = go stmt []
  where
    go (Fix node) acc =
        let rest = foldr go acc node
        in case node of
            AssignExpr x _ _                                              -> addNamed x rest
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> addNamed x rest
            VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _                   -> v : rest
            _                                                             -> rest
    addNamed (Fix node) rest = case node of
        VarExpr (L _ _ v) -> v : rest
        ParenExpr x       -> addNamed x rest
        _                 -> rest

-- | Non-escaped locals that every loop path only changes with @v++@, after
-- assuming @v < k@ for the same constant @k@ (other statements may sit in
-- between). Empty if there are no paths.
cappedIn :: FunctionCtx Text -> [[C.Node (Lexeme Text)]] -> [(Text, Integer)]
cappedIn ctx paths =
    [ (v, k)
    | not (null paths)
    , v <- nub (concatMap (concatMap changesIn) paths)
    , Set.notMember v (fcEscaped ctx)
    , not (Map.member v (envGlobals (fcEnv ctx)))
    , Just ks <- [traverse (guardedOn v) paths]
    , [k] <- [nub (concat ks)]
    ]
  where
    -- Collect the constant upper-bound guards preceding every @v++@ on one
    -- path, returning Nothing if @v@ is modified in any other way.
    guardedOn v = go Nothing
      where
        go _ [] = Just []
        go bound (stmt : rest)
            | Just k <- belowIn stmt = go (Just k) rest
            | v `elem` changesIn stmt = case (stmt, bound) of
                (Fix (ExprStmt (Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v')))))), Just k) | v' == v -> (k :) <$> go Nothing rest
                _ -> Nothing
            | otherwise = go bound rest
        belowIn (Fix st) = case st of
            ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [c])) -> below c
            _ -> Nothing
        below (Fix c) = case c of
            ParenExpr x                                             -> below x
            BinaryExpr (Fix (VarExpr (L _ _ w))) C.BopLt k | w == v -> number k
            BinaryExpr k C.BopGt (Fix (VarExpr (L _ _ w))) | w == v -> number k
            _                                                       -> Nothing
    number e = case rangeOf ctx noFacts e of
        Range (Just a) (Just b) | a == b, null [ () | Fix (VarExpr (L _ _ w)) <- subnodes e, not (Map.member w (envConstants (fcEnv ctx))) ] -> Just a
        _ -> Nothing

-- | Find non-escaped pointer iterators into sentinel-terminated @const@ local
-- arrays ('fcSentinels') that every loop path advances solely by @++v@ or
-- @v += 1@ after assuming @*v != nullptr@ (or @*v@).
sentinelCappedIn :: FunctionCtx Text -> [[C.Node (Lexeme Text)]] -> Facts -> [(Text, Integer)]
sentinelCappedIn ctx paths new
    | Map.null (fcSentinels ctx) || null paths = []
    | otherwise = case new of
        Facts{fPointers = ps} ->
            [ (offsetVar v, k)
            | v <- nub (concatMap (concatMap changesIn) paths)
            , Set.notMember v (fcEscaped ctx)
            , not (Map.member v (envGlobals (fcEnv ctx)))
            , Just (Pointer o _) <- [Map.lookup v ps]
            , Just k <- [Map.lookup o (fcSentinels ctx)]
            , all (guardedOn v) paths
            ]
        Unreached -> []
  where
    guardedOn v = go False
      where
        go _ [] = True
        go ok (stmt : rest)
            | nonNullDeref v stmt = go True rest
            | v `elem` changesIn stmt = ok && stepOne v stmt && go False rest
            | otherwise = go ok rest
    nonNullDeref v (Fix st) = case st of
        ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [c])) -> isNonNull v True c
        ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_false"))) [c])) -> isNonNull v False c
        _ -> False
    isNonNull v truth (Fix c) = case c of
        ParenExpr x -> isNonNull v truth x
        UnaryExpr C.UopNot x -> isNonNull v (not truth) x
        BinaryExpr a C.BopAnd b | truth -> isNonNull v True a || isNonNull v True b
        BinaryExpr a C.BopOr b | not truth -> isNonNull v False a || isNonNull v False b
        BinaryExpr a C.BopNe b | truth -> (isDeref v a && isNullptr b) || (isDeref v b && isNullptr a)
        BinaryExpr a C.BopEq b | not truth -> (isDeref v a && isNullptr b) || (isDeref v b && isNullptr a)
        _ | truth -> isDeref v (Fix c)
        _ -> False
    isDeref v (Fix e) = case e of
        ParenExpr x            -> isDeref v x
        UnaryExpr C.UopDeref x -> isVar v x
        _                      -> False
    stepOne v (Fix st) = case st of
        ExprStmt e               -> stepOne v e
        UnaryExpr C.UopIncr x    -> isVar v x
        AssignExpr x C.AopPlus y -> isVar v x && isOne y
        _                        -> False
    isVar v (Fix e) = case e of
        ParenExpr x       -> isVar v x
        VarExpr (L _ _ w) -> w == v
        _                 -> False

-- | Statement transfer function used both during fixpoint iteration and during
-- checking so both observe identical facts.
stepFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
stepFacts ctx facts stmt = pictureFacts ctx $ divided ctx (slotGiven ctx during stmt (elementsGiven ctx during stmt (heldGiven ctx stmt (transferStmt ctx facts stmt))))
  where during = duringStmt ctx facts stmt

-- | Get the facts that hold wherever a statement reads something. A call in one
-- part of the statement may change a variable that another part reads
-- ('readsChanged'), so we combine the facts from before and after each call.
duringStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
duringStmt _ Unreached _ = Unreached
duringStmt ctx facts stmt
    | readsChanged ctx Later stmt = List.foldl' (\fs -> joinFacts (sizeHints ctx) fs . transferStmt ctx fs . Fix . ExprStmt) facts (filter changing (statementExprs stmt))
    | otherwise = facts
  where
    changing e@(Fix n) = Fix (ExprStmt e) /= stmt && case n of
        FunctionCall f _ -> not (isAssume f)
        AssignExpr{}     -> True
        UnaryExpr o _    -> o `elem` [C.UopIncr, C.UopDecr]
        _                -> False

-- | Ghost variable recording the table index used to initialise a local
-- pointer in 'fcSlots'.
slotVar :: Text -> Text
slotVar v = v <> "#slot"

slotGiven :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts -> Facts
slotGiven ctx before stmt after = case unFix stmt of
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _ | Just ix <- Map.lookup v (fcSlots ctx) ->
        let iv = intValue ctx before ix
        in case exactForm iv of
            Just l  -> setIntLin (slotVar v) l (forgetInt (slotVar v) after)
            Nothing -> setRange (slotVar v) (ivRange iv) (forgetInt (slotVar v) after)
    _ -> after

-- | Strip enclosing parentheses and casts, returning intermediate cast target
-- types from innermost (closest to the expression) to outermost.
uncastWith :: C.Node (Lexeme Text) -> ([CType], C.Node (Lexeme Text))
uncastWith e = case unFix e of
    ParenExpr x  -> uncastWith x
    CastExpr ty x -> let (cs, inner) = uncastWith x in (cs ++ [typeOfDecl ty], inner)
    _            -> ([], e)

-- | Update summary element ranges ('elementVar') for tracked local arrays from
-- initialiser lists (including 0 for omitted elements) or element assignments.
elementsGiven :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts -> Facts
elementsGiven ctx before stmt after
    | Set.null (fcElements ctx) = after
    | otherwise = case (unFix stmt, after) of
        (_, Unreached) -> Unreached
        (VarDeclStmt (Fix (VarDecl _ (L _ _ a) _)) (Just (Fix (InitialiserList es))), _) | Set.member a (fcElements ctx) ->
            setRange (elementVar a) (List.foldl' hull (exactly 0) (map (given a) es)) after
        _ -> List.foldl' store after
            [ (a, given a rhs)
            | Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ a))) _)) C.AopEq rhs) <- statementExprs stmt
            , Set.member a (fcElements ctx) ]
  where
    -- First store sets the summary range; subsequent stores hull into it.
    store fs (a, r) = case fs of
        Facts{fInts = is} -> setRange (elementVar a) (maybe r (hull r) (Map.lookup (elementVar a) is)) fs
        _ -> fs
    -- Range of the stored value after conversion to the array's element type.
    given a e = ivRange (convertValue ctx before (Map.lookup a (fcTypes ctx) >>= \t -> integerType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) t))) (intValue ctx before e))

-- | After joining two branches, if a tracked local array was written on only
-- one side, keep that side's summary range (the other side stored nothing; see
-- 'elementsIn').
writtenOnOneSide :: FunctionCtx Text -> Facts -> Facts -> Facts -> Facts
writtenOnOneSide ctx a b joined = case (a, b, joined) of
    (Facts{fInts = ia}, Facts{fInts = ib}, Facts{}) ->
        List.foldl' (\fs (v, r) -> setRange v r fs) joined
            [ (v, r)
            | e <- Set.toList (fcElements ctx)
            , let v = elementVar e
            , Just r <- [case (Map.lookup v ia, Map.lookup v ib) of
                            (Just r, Nothing) -> Just r
                            (Nothing, Just r) -> Just r
                            _                 -> Nothing]
            ]
    _ -> joined

-- | Keep tracked local array element ranges across widening (their values
-- come from expressions that are already widened). If an array in 'fcCyclic'
-- still grows, assume it can hold any value of its element type.
keepElements :: FunctionCtx Text -> Facts -> Facts -> Facts
keepElements ctx new widened = case (new, widened) of
    (Facts{fInts = is}, Facts{fInts = ws}) ->
        List.foldl' (\fs a -> maybe fs (\r -> setRange (elementVar a) (kept ws a r) fs) (Map.lookup (elementVar a) is)) widened (Set.toList (fcElements ctx))
    _ -> widened
  where
    kept ws a r
        | Set.member a (fcCyclic ctx), Map.lookup (elementVar a) ws /= Just r = anything a
        | otherwise = r
    anything a = maybe unknownRange itCanHold (Map.lookup a (fcTypes ctx) >>= integerType (fcEnv ctx) . elementOf . resolveType (fcEnv ctx))

-- | Re-assert quotient constraints for each tracked division ('fcDivisions')
-- whenever they no longer hold.
divided :: FunctionCtx Text -> Facts -> Facts
divided ctx facts0 = List.foldl' one facts0 (fcDivisions ctx)
  where
    one Unreached _ = Unreached
    one facts e = case divisionOf ctx facts e of
        Just (q, la, k)
            | not (all (\(Lin vars c) -> maybe False (>= negate c) (Map.lookup (mkCoeffs vars) (fIneqs facts))) (divisionSums q la k)) ->
                let r = rangeArith C.BopDiv (rangeOfLin facts la) (exactly k)
                in List.foldl' (flip addIneq) (setRange q r (forgetVar q facts)) (divisionSums q la k)
        _ -> facts

-- | Match an element of an array in a picture ('Libraries.planesIn'). Return the
-- array and the divisor for the width and height of the plane.
planeOf :: FunctionCtx Text -> (Libraries.Planes -> Text) -> C.Node (Lexeme Text) -> Maybe (Libraries.Planes, C.Node (Lexeme Text), Integer)
planeOf ctx array e = case unFix (unParen e) of
    ArrayAccess a i -> do
        (q, f) <- case unFix (unParen a) of
            PointerAccess q (L _ _ f) -> Just (q, f)
            MemberAccess q (L _ _ f)  -> Just (q, f)
            _                         -> Nothing
        planes <- (`Map.lookup` Libraries.planesIn) . ctName . resolveType (fcEnv ctx) =<< exprType ctx q
        part <- case envConstRange (fcEnv ctx) i of
            Range (Just k) (Just k') | k == k', k >= 0 -> listToMaybe (drop (fromInteger k) (Libraries.plParts planes))
            _                                          -> Nothing
        (planes, a, part) <$ guard (f == array planes)
    _ -> Nothing

-- | Find what we know about the sizes of pictures ('fcPictures'). A row of a plane
-- is never longer than the stride.
picturesIn :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> [Lin]
picturesIn ctx nodes = nub $ concat
    [ [ linVar stride | Just stride <- [strideOf] ]
        ++ [ linScale part (linVar stride) `linMinus` linVar width | Just stride <- [strideOf], Just width <- [widthOf] ]
        ++ [ linConstant (Libraries.plMost planes) `linMinus` linVar size | Just size <- [widthOf, placeOf ctx (sibling a (Libraries.plHeight planes))] ]
    | e@(Fix ArrayAccess{}) <- nodes
    , Just (planes, a, part) <- [planeOf ctx Libraries.plStrides e]
    , let strideOf = placeOf ctx e
          widthOf = placeOf ctx (sibling a (Libraries.plWidth planes)) ]

pictureFacts :: FunctionCtx Text -> Facts -> Facts
pictureFacts ctx facts = List.foldl' (flip addIneq) facts (fcPictures ctx)

-- | Match a field access on a struct owning lookup tables ('envHeldIndexes'),
-- returning @(fieldName, tables)@.
tableField :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, [HeldIndex])
tableField ctx n = case unFix (unParen n) of
    PointerAccess q (L _ _ f) -> of_ 1 q f
    MemberAccess q (L _ _ f)  -> of_ 0 q f
    _                         -> Nothing
  where
    env = fcEnv ctx
    of_ pointers q f = case resolveType env <$> exprType ctx q of
        Just t | ctPointers t == pointers, null (ctDims t)
               , tables@(_ : _) <- [ hi | hi <- envHeldIndexes env, hiStruct hi == ctName t ] -> Just (f, tables)
        _ -> Nothing

-- | Access sibling field @g@ on the same struct expression as @n@.
sibling :: C.Node (Lexeme Text) -> Text -> C.Node (Lexeme Text)
sibling n g = case unFix (unParen n) of
    PointerAccess q _ -> Fix (PointerAccess q l)
    MemberAccess q _  -> Fix (MemberAccess q l)
    _                 -> n
  where
    l = L (C.AlexPn 0 0 0) C.IdVar g

-- | Tracked place name for the buffer length paired with lookup table @hi@.
heldLength :: FunctionCtx Text -> C.Node (Lexeme Text) -> HeldIndex -> Maybe Text
heldLength ctx n hi = placeOf ctx (sibling n (hiLength hi))

-- | Bound a variable assigned from a lookup-table query ('envHeldReturns'):
-- its value is either one of the negative "not found" sentinels or a valid
-- index (@< len@) into every buffer the table indexes (guaranteed because
-- 'heldFailures' checks all insertions and prevents buffer shrinking).
heldGiven :: FunctionCtx Text -> C.Node (Lexeme Text) -> Facts -> Facts
heldGiven ctx stmt facts
    | Map.null (envHeldReturns env) = facts
    | otherwise = case binding of
        Just (v, casts, Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args))
            | Facts{} <- facts
            , Just (HeldReturn k fs e none) <- Map.lookup g (envHeldReturns env)
            , keepsIndex none (Map.lookup g (envFunctions env) >>= integerType env . sigReturn)
                (map (integerType env) casts ++ [Map.lookup v (fcTypes ctx) >>= integerType env])
            , Just a <- lookup k (zip [0 ..] args)
            , Just field <- case (fs, unParen a) of
                ([], Fix (UnaryExpr C.UopAddress x)) -> Just x
                ([f], q)                             -> Just (Fix (PointerAccess q (L (C.AlexPn 0 0 0) C.IdVar f)))
                _                                    -> Nothing
            , Just (f, all') <- tableField ctx field
            , tables@(_ : _) <- [ hi | hi <- all', hiField hi == f, hiArray hi == e ] ->
                let ranged = setRange v (intersectRange (Map.findWithDefault unknownRange v (fInts facts)) (Range (Just (minimum (0 : none))) Nothing)) facts
                    below fs' hi = case heldLength ctx field hi of
                        Just len | all (< 0) none -> addIneq (linVar len `linMinus` linVar v `linMinus` linConstant 1) fs'
                        _ -> fs'
                in List.foldl' below ranged tables
        _ -> facts
  where
    env = fcEnv ctx
    binding = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just c)            -> Just (bound v c)
        ExprStmt (Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq c)) -> Just (bound v c)
        _                                                             -> Nothing
    bound v c = let (casts, x) = uncastWith c in (v, casts, x)

-- | Walk all evaluated subexpressions of a statement or expression, pairing
-- each node with 'True' when evaluated unconditionally and 'False' when
-- guarded by @&&@, @||@, or @?:@.
evaluatedExprs :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))]
evaluatedExprs e0 = go True e0 []
  where
    go always = stepEval id (go always) (\_ a b -> go always a . go False b) (\c a b -> go always c . go False a . go False b)
        (\e@(Fix n) rest -> (always, e) : foldr (go always) rest n)

-- | Whether a statement is a synthetic CFG branch assumption
-- (@__tokstyle_assume_*@).
isAssumed :: C.Node (Lexeme Text) -> Bool
isAssumed (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _)))) = "__tokstyle_assume_" `T.isPrefixOf` f
isAssumed _ = False

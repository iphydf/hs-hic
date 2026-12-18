{-# LANGUAGE BangPatterns          #-}
{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MagicHash             #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE StrictData            #-}

-- | Check buffer sizes per function. Arguments passed to sized array parameters
-- (@x[_Nonnull SIZE]@) must have at least that many elements.
--
-- Pointer size depends on the origin: an array, an array parameter, a pointer
-- parameter paired with a length, an array field or a function return value.
-- Pointer arithmetic reduces the remaining size. Guards on lengths (@if (length
-- < 33) return -1;@) refine lower bounds.
--
-- We track struct fields like local variables. When reading a buffer field
-- paired with a length field (such as @data@ and @data_length@), we assume the
-- buffer has at least that many elements. We check this invariant whenever
-- external code can observe the object, both at calls receiving the enclosing
-- object and at function return.
module Language.Hic.Refined.BufferSize
    ( checkBufferSizes
    , checkBufferSizesWith
    , World (..)
    , Sizes
    , sizeClosed
    , sizeUnreached
    , Counted (..)
    , sizeCounted
    , sizeSummaries
    , sizeOutside
    , sizeWithBytes
    , sizeExternal
    , sizeDesugared
    , analyseBufferSizes
    , analyseBufferSizesWith
    , sizeErrors
    , usedAsValues
    , leastBefore
    , returnedPlaces
    , Known (..)
    ) where

import           Control.Applicative                       ((<|>))
import           Control.Monad                             (guard, mfilter)
import           Control.Monad.Identity                    (Identity (..))
import           Data.Containers.ListUtils                 (nubOrd, nubOrdOn)
import           Data.Fix                                  (Fix (..), foldFix,
                                                            unFix)
import           Data.Foldable                             (fold, toList)
import           Data.Function                             ((&))
import qualified Data.Graph                                as Graph
import           Data.List                                 (elemIndex, find,
                                                            intersect,
                                                            isPrefixOf,
                                                            isSuffixOf, nub,
                                                            partition, sort)
import qualified Data.Map.Merge.Strict                     as Merge
import           Data.Map.Strict                           (Map)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (catMaybes,
                                                            fromMaybe, isJust,
                                                            isNothing,
                                                            listToMaybe,
                                                            mapMaybe,
                                                            maybeToList)
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import qualified Data.Text                                 as T
import qualified Data.Text.Read                            as TR
import           GHC.Exts                                  (isTrue#,
                                                            reallyUnsafePtrEquality#)
import           Language.Cimple                           (Lexeme (..),
                                                            NodeF (..))
import qualified Language.Cimple                           as C
import           Language.Cimple.Pretty                    (showNodePlain)
import           Language.Hic.Core.AstUtils                (getAlexPosn,
                                                            getLexeme,
                                                            getParamName,
                                                            parseInteger)
import           Language.Hic.Core.DataFlow                (CFG, CFGNode (..),
                                                            DataFlow (..),
                                                            buildCFG, fixpoint)
import           Language.Hic.Core.Errors                  (Context (..),
                                                            ErrorInfo (..),
                                                            TypeError (..))
import           Language.Hic.Refined.BufferSize.Callbacks (fieldAt,
                                                            growingFields,
                                                            registeredIn)
import           Language.Hic.Refined.BufferSize.Copies    (copiesPerTable)
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Escape
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Held      (withHeld)
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Desugar              (desugar,
                                                            unscopeStatic)
import           Language.Hic.Refined.Effects              (Effects (..),
                                                            Loc (..), Summaries,
                                                            callEffects,
                                                            footprint,
                                                            functionTargets,
                                                            mayChange,
                                                            publicStructs,
                                                            rawStructs,
                                                            releasedAt,
                                                            scopeMacros,
                                                            slotFlows, storeAt,
                                                            summariseWith,
                                                            targetsOf, typeKey)
import qualified Language.Hic.Refined.Inference.Libraries  as Libraries
import qualified Language.Hic.Refined.Inference.Platform   as Platform

------------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------------

-- | Analysis context for a single function.
data FunctionCtx l = FunctionCtx
    { fcEnv         :: Env
    , fcTypes       :: Map Text CType
      -- ^ Maps parameters, locals and globals to types.
    , fcParams      :: Set.Set Text
      -- ^ Function parameters; an array parameter is assumed to have at least
      -- its declared element count.
    , fcArgs        :: [Text]
      -- ^ Parameter names in declaration order.
    , fcEscaped     :: Set.Set Text
      -- ^ Contains variables a call or pointer store can modify: address-taken
      -- variables, globals and local arrays with escaping element addresses.
    , fcPaths       :: Map Text PathInfo
      -- ^ Memory locations referenced in the function, tracked like local
      -- variables.
    , fcPairs       :: [Pair]
    , fcLoc         :: Maybe (Lexeme Text)
      -- ^ Function name lexeme, used as the diagnostic location for return
      -- checks.
    , fcIndex       :: PathIndex
    , fcIntBounds   :: Map Text Range
      -- ^ Cached 'itCanHold' type bounds per integer variable and path, used
      -- by 'typedFacts'.
    , fcSummaries   :: Summaries
      -- ^ Side-effect summaries recording what memory each function may
      -- modify.
    , fcAliases     :: Map Text Path
      -- ^ Pointer variables that always alias a single memory path, either
      -- initialized with @&path@ or returned by a call in 'envReturnsPlace'.
    , fcHeldIn      :: Map Text Text
      -- ^ Pointer variables only ever assigned the address of an element of
      -- an array held in a single struct field, mapped to that field name
      -- ('heldKey').
    , fcCompared    :: Set.Set Text
      -- ^ Variables compared against a constant with @==@ or @!=@, which may
      -- be distinguished from a sentinel value for none ('givenNone').
    , fcCallTests   :: Map C.AlexPosn (Text, Text, [C.Node (Lexeme Text)], [CType])
      -- ^ Conditions immediately following a local variable initialized by a
      -- call, mapped by position to @(local, callee, args)@ ('testedCall').
    , fcRooms       :: Map Text (Text, Text, C.Node (Lexeme Text), Integer)
      -- ^ Immutable locals holding a byte count for a struct allocated with
      -- extra elements in its trailing array ('roomFor').
    , fcTrailed     :: Map Text (Text, Text)
      -- ^ Locals pointing to a struct allocated using an 'fcRooms' byte
      -- count, mapped to @(trailingField, byteCountVar)@.
    , fcBuild       :: [(Text, Bool)]
      -- ^ Preprocessor guard conditions enclosing this function: pairs of
      -- @(macroName, isDefined)@ from surrounding @#ifdef@ directives.
    , fcCallVars    :: Map Text (Text, [C.Node (Lexeme Text)], [CType])
      -- ^ Immutable locals initialized by a function call, mapped to
      -- @(callee, args)@.
    , fcHolds       :: Set.Set Text
      -- ^ Parameters that are arrays of pointers and are only read one
      -- element at a time ('holdingParams').
    , fcEachSizes   :: Map Text Integer
      -- ^ Minimum element count among arrays stored into each local pointer
      -- array ('eachSizesIn').
    , fcElements    :: Set.Set Text
      -- ^ Set of local numeric arrays summarised as a single abstract element
      -- ('elementsIn').
    , fcDivisions   :: [C.Node (Lexeme Text)]
      -- ^ Division expressions tracked in this function ('divided').
    , fcFresh       :: Map Text Text
      -- ^ Variables holding freshly allocated structs being initialized in
      -- this function, mapped to their struct name ('freshObjects'). Their
      -- fields are not yet assumed to satisfy global field ranges.
    , fcNonnull     :: Set.Set Text
      -- ^ Parameters declared @_Nonnull@ and never reassigned, guaranteed
      -- non-null by the nullability checker.
    , fcSlots       :: Map Text (C.Node (Lexeme Text))
      -- ^ Maps local pointers initialised to @&t->handlers[i]@ to the index
      -- expression. 'slotVar' records the index value at initialisation
      -- ('callbackSlots').
    , fcParamCopies :: Map Text Text
      -- ^ Pointer parameters copied at function entry into an immutable
      -- local pointer (possibly with a cast), mapped to that local. Linear
      -- bounds on paths through the parameter also hold through the local.
    , fcSentinels   :: Map Text Integer
      -- ^ Immutable @const@-element local pointer arrays initialized with a
      -- literal @nullptr@ sentinel, mapped from their per-declaration
      -- 'newOrigin' to the index of the first @nullptr@ element.
    }

-- | Precomputed index over tracked paths and buffer/length pairs.
data PathIndex = PathIndex
    { ixWith    :: Map Text [Text]
      -- ^ Maps each variable to the tracked paths that depend on it.
    , ixByRoot  :: Map Text [(Text, Path)]
    , ixPairsOf :: Map Text [Pair]
      -- ^ Maps any member of a 'Pair' (buffer, length, count, or stride) to
      -- its enclosing pairs.
    , ixEscaped :: [Text]
      -- ^ Tracked paths rooted at escaped variables.
    }

pathIndex :: Set.Set Text -> Map Text PathInfo -> [Pair] -> PathIndex
pathIndex escaped paths pairs = PathIndex
    { ixWith = Map.fromListWith (++) [ (v, [n]) | (n, info) <- named, v <- nub (pathVars (piPath info)) ]
    , ixByRoot = Map.fromListWith (++) [ (pathRoot (piPath info), [(n, piPath info)]) | (n, info) <- named ]
    , ixPairsOf = Map.fromListWith (++) [ (n, [pr]) | pr <- pairs, n <- prBuffer pr : prLength pr : toList (prCount pr) ++ toList (prStride pr) ]
    , ixEscaped = [ n | (n, info) <- named, pathRoot (piPath info) `Set.member` escaped ]
    }
  where
    named = Map.toList paths

data PathInfo = PathInfo
    { piPath     :: Path
    , piFoot     :: [Loc]
      -- ^ Footprint locations through which a store may modify this path
      -- ('footprint').
    , piType     :: Maybe CType
    , piOutlives :: Bool
      -- ^ Whether this path resides in memory that outlives the function (a
      -- global or through a pointer).
    }

-- | A buffer paired with its length (such as a struct buffer/length field pair
-- or matching out-parameters).
data Pair = Pair
    { prBuffer     :: Text
    , prLength     :: Text
    , prElements   :: Maybe Integer
      -- ^ Fixed element count if the buffer is an array; valid regardless
      -- of the length field.
    , prLengthType :: Maybe IntType
    , prOutlives   :: Bool
    , prCount      :: Maybe Text
      -- ^ Number of used elements (when 'prLength' is a capacity) or sent
      -- elements.
    , prCountType  :: Maybe IntType
    , prLengthKey  :: Maybe (Text, Text)
      -- ^ Enclosing @(struct, field)@ for looking up global field ranges
      -- ('envFieldRanges').
    , prCountKey   :: Maybe (Text, Text)
    , prStride     :: Maybe Text
      -- ^ Variable holding the byte size per element, for byte buffers with
      -- a dynamic element stride ('Strided').
    }
    deriving (Eq)

instance DataFlow Identity FunctionCtx Text Facts () where
    emptyFacts _ = return Unreached
    join ctx a b = return (writtenOnOneSide ctx a b (joinFacts (sizeHints ctx) a b))
    joinLoop ctx a b = return (writtenOnOneSide ctx a b (joinLoopFacts (sizeHints ctx) [] a b))
    joinLoopHead ctx stmts =
        let written = writtenIn stmts
            kept = unchangedIn ctx stmts
            guesses = stepGuesses ctx stmts
        in \before0 round' ->
            let before = sizedApart written before0
            in return (writtenOnOneSide ctx before round' (keepingEntry kept before (joinLoopFacts (sizeHints ctx) (guesses before) before round')))
    widen ctx old new = return (keepElements ctx new (withinTypes ctx (widenFacts old new)))
    widenLoop ctx stmts paths =
        let kept = unchangedIn ctx stmts
            cap = capped ctx paths
        in \old new -> return (cap new (keepElements ctx new (withinTypes ctx (widenFactsKeeping kept old new))))
    transfer ctx _ _ facts stmt = return (stepFacts ctx facts stmt, Set.empty)
    atLoopHead ctx paths = let sums = loopSums ctx paths; written = writtenIn (concat paths) in \before back -> return . sums (sizedApart written before) back
    pureTransfer _ = True

-- | Return 'True' if variable @v@ appears anywhere in an AST node.
mentionsVar :: Text -> C.Node (Lexeme Text) -> Bool
mentionsVar v = go
  where
    go (Fix n) = case n of
        VarExpr (L _ _ w) -> w == v
        _                 -> any go n

-- | Parse a parameter placeholder variable name @"#<k>"@ into its 0-based index.
parseParamIndex :: Text -> Maybe Int
parseParamIndex v = case T.stripPrefix "#" v of
    Just s | Right (k, rest) <- TR.decimal s, T.null rest -> Just k
    _                                                     -> Nothing

-- | Variables assigned, incremented, decremented, address-taken, or declared
-- in the given statements.
writtenIn :: [C.Node (Lexeme Text)] -> Set.Set Text
writtenIn = foldl' (flip go) Set.empty
  where
    go (Fix n) acc =
        let acc' = case n of
                AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> Set.insert v acc
                UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> Set.insert v acc
                VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> Set.insert v acc
                _ -> acc
        in foldl' (flip go) acc' n

-- | At a loop head, replace any buffer size that depends on loop-modified
-- variables with a fixed symbol equal to its entry value. Because the symbol
-- never changes, 'loopSums' can bound cursors advancing through the buffer.
sizedApart :: Set.Set Text -> Facts -> Facts
sizedApart _ Unreached = Unreached
sizedApart written facts@Facts{fPointers = ps}
    | Map.null moving = facts
    | otherwise = foldl' bound (withPointers (Map.map apart) facts) (Map.toList moving)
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
--   positive constant @k@ (e.g. @total += count; if (count < MAX) break;@).
stepGuesses :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Facts -> [Map Text Integer]
stepGuesses ctx stmts = \case
    Unreached -> []
    facts ->
        let steps = Map.fromListWith (++) [ (v, [evalStep facts s]) | (v, s) <- stepItems ]
            totals = Map.map (fmap sum . sequence) (Map.withoutKeys steps others)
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
    storedBy = \case
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> [v]
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> [v]
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _      -> [v]
        _                                                -> []

-- | Derive loop-invariant upper bounds for linear combinations of loop counters
-- (local integers and pointer offsets) with non-positive net change along every
-- loop path, even if individual terms grow. Counters must update
-- unconditionally by constants, path-local immutable variables (e.g. @data +=
-- n; length -= n;@) or constant pointer-advancing calls. Candidate invariants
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
                -- Fast path: accept candidates already proved on the joined
                -- back-edge. On branching loops (@length paths > 1@), verify
                -- remaining candidates (e.g. multi-variable or scaled sums
                -- dropped at internal joins) simultaneously along every
                -- single-iteration path via greatest-fixpoint elimination
                -- (Houdini). Single-path loops have no internal joins, so a
                -- candidate that fails on @back@ is already refuted.
                (direct, pending) = partition (holdsOn back) candidateIneqs
                verified
                    | null pending || null (drop 1 paths) = direct
                    | otherwise = direct ++ houdini (foldl' (flip addIneq) joined direct) pending
            in foldl' (flip addIneq) joined verified
        _ -> joined
  where
    holdsOn fs ineq =
        lowerLinAtLeast fs 0 ineq
        || lowerLinAtLeast (typedFacts ctx fs ineq) 0 ineq
    houdini base xs
        | null xs = []
        | otherwise =
            let seed = foldl' (flip addIneq) base xs
                stepPath remaining p
                    | null remaining = []
                    | otherwise = case foldl' (stepFacts ctx) seed p of
                        Unreached -> remaining
                        fs        -> filter (holdsOn fs) remaining
                kept = foldl' stepPath xs paths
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
        , all (\ts -> let l = foldl' linPlus (linConstant 0) ts in Map.null (linVars l) && linConst l <= 0) terms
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
    -- immutable variable or Nothing (unknown). Conditional updates record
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
    changed = foldl' (flip go) Set.empty stmts
    go (Fix node) acc =
        let acc' = case node of
                AssignExpr x _ _                                              -> addNamed x acc
                UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> addNamed x acc
                VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _                   -> Set.insert v acc
                VLA _ (L _ _ v) _                                             -> Set.insert v acc
                _                                                             -> acc
        in foldl' (flip go) acc' node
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
        Facts{} -> foldl' (cap new) widened (fixedCaps ++ sentinelCappedIn ctx paths new)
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

-- | Find non-escaped local variables that every loop path modifies solely by
-- incrementing by 1 immediately after assuming @v < k@ for the same constant
-- @k@. Returns empty if no paths are given.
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
    isOne (Fix e) = case e of
        ParenExpr x                   -> isOne x
        LiteralExpr C.Int (L _ _ "1") -> True
        _                             -> False

-- | Return True if a path stays within the root variable storage (only struct
-- fields and array indexing, without pointer dereferences).
inOwnMemory :: FunctionCtx Text -> Path -> Bool
inOwnMemory ctx (Path root steps) = maybe False (go steps . resolveType env) (Map.lookup root (fcTypes ctx))
  where
    env = fcEnv ctx
    go [] _ = True
    go (step : rest) t = case step of
        Field f | ctPointers t == 0, null (ctDims t) ->
            null rest || maybe False (go rest . resolveType env) (Map.lookup (ctName t) (envStructs env) >>= Map.lookup f)
        Index{} | _ : dims <- ctDims t -> go rest t { ctDims = dims }
        _ -> False

exprType :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe CType
exprType ctx = typeOfExpr (fcEnv ctx) (fcTypes ctx)

-- | Return the lower-bound element count of the outermost array dimension.
arrayElements :: CType -> Maybe Size
arrayElements t = case ctDims t of
    (Range (Just n) _ : _) -> Just (elements n)
    _                      -> Nothing

-- | Resolve a pointer expression to @(origin, offset, baseSize)@, where
-- @offset@ is the distance from @origin@ and @baseSize@ is the buffer's size
-- from @origin@.
cursorOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Size)
cursorOf _ Unreached _ = Nothing
cursorOf ctx facts e@(Fix node) = case node of
    ParenExpr x -> cursorOf ctx facts x
    CastExpr ty x | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> cursorOf ctx facts x
    _ | Just v <- placeOf ctx e, Just (Pointer o base) <- Map.lookup v (fPointers facts) ->
        Just (o, linVar (offsetVar v), base)
    VarExpr (L _ _ v) | Just size <- exprType ctx e >>= arrayElements -> Just (arrayOrigin v, linConstant 0, size)
    -- Trailing array field of a struct allocated with extra element capacity.
    PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f)
        | Just (f', v) <- Map.lookup p (fcTrailed ctx), f == f' ->
            Just (arrayOrigin (p <> "->" <> f), linConstant 0, Size (linVar (roomVar v)))
    BinaryExpr a C.BopPlus b
        | pointerSide ctx facts a, Just k <- formOf ctx facts b -> moved k <$> cursorOf ctx facts a
        | pointerSide ctx facts b, Just k <- formOf ctx facts a -> moved k <$> cursorOf ctx facts b
    UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) | Just k <- formOf ctx facts i ->
        moved k <$> cursorOf ctx facts a
    -- Pointer subtraction, provided the resulting offset stays non-negative.
    BinaryExpr a C.BopMinus b
        | pointerSide ctx facts a, not (pointerSide ctx facts b), Just k <- formOf ctx facts b
        , Just (o, off, base) <- cursorOf ctx facts a
        , lowerLinAtLeast facts 0 (off `linMinus` k) -> Just (o, off `linMinus` k, base)
    -- Call returning a pointer argument advanced by a known expression
    -- ('envReturnsInto'), when the relevant arguments are constants or
    -- non-escaped variables and the element types match.
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | Map.notMember f (fcTypes ctx)
        , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
        , arg : _ <- drop k args
        , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
        , sameElements ctx (sigReturn sig) (exprType ctx arg)
        , all own (arg : [ a | (v, _) <- Map.toList vars, Just j <- [parseParamIndex v], a <- take 1 (drop j args) ])
        , Just terms <- traverse (term args) (Map.toList vars) ->
            (\(o, off, base) -> (o, normalise facts (off `linPlus` foldl' linPlus (linConstant c) terms), base)) <$> cursorOf ctx facts arg
    _ -> Nothing
  where
    moved k (o, off, base) = (o, off `linPlus` k, base)
    term args (v, n) = do
        j <- parseParamIndex v
        a <- listToMaybe (drop j args)
        linScale n <$> formOf ctx facts a
    -- Literals and non-escaped variables.
    own (Fix x) = case x of
        ParenExpr y       -> own y
        LiteralExpr{}     -> True
        VarExpr (L _ _ v) -> not (Set.member v (fcEscaped ctx))
        _                 -> False

pointerSide :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Bool
pointerSide ctx facts x = maybe (isJust (sizeOf ctx facts x)) isPointerType (exprType ctx x)

sameElements :: FunctionCtx Text -> CType -> Maybe CType -> Bool
sameElements ctx t (Just u) =
    let t' = elementOf (resolveType env t)
        u' = elementOf (resolveType env u)
    in t' == u' || (isByteType env t' && isByteType env u')
  where
    env = fcEnv ctx
sameElements _ _ Nothing = False

-- | Element type of a pointer or array type.
elementOf :: CType -> CType
elementOf ty = case ctDims ty of
    _ : ds -> ty { ctDims = ds }
    []     -> ty { ctPointers = max 0 (ctPointers ty - 1) }

-- | Byte size of a type as a linear expression: either a constant or a
-- symbolic @sizeof(...)@ term (when size varies by platform or padding),
-- scaled by any array dimensions.
bytesLin :: Env -> CType -> Maybe Lin
bytesLin env t0 = do
    let t = resolveType env t0
        element = t { ctDims = [] }
    counts <- traverse exact (ctDims t)
    base <- case exact (typeBytes env element) of
        Just n  -> Just (linConstant n)
        Nothing -> linVar (sizeofName element) <$ rLow (typeBytes env element)
    return (linScale (product counts) base)
  where
    exact (Range (Just lo) (Just hi)) | lo == hi = Just lo
    exact _                                      = Nothing

-- | Symbolic variable name representing @sizeof@ of a type.
sizeofName :: CType -> Text
sizeofName t = "sizeof(" <> ctName t <> T.replicate (ctPointers t) "*" <> ")"

-- | Size of a pointer expression in bytes. A non-byte pointer with unknown
-- element count is assumed to point to at least one element.
bytesOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
bytesOf ctx facts e = case sizeOf ctx facts e of
    Just NullPointer -> Just NullPointer
    size -> case resolveType env <$> exprType ctx e of
        Just t | isPointerType t, not (isByteType env (elementOf t)) -> do
            each <- bytesLin env (elementOf t)
            case fromMaybe (elements 1) size of
                NullPointer -> Just NullPointer
                Strided{} -> Nothing
                Size l
                    | Map.null (linVars l) -> Just (Size (linScale (linConst l) each))
                    | Map.null (linVars each) -> Just (Size (linScale (linConst each) l))
                    | otherwise -> (\n -> Size (linScale n each)) <$> lowerLin facts l
        _ -> size
  where
    env = fcEnv ctx

-- | Compute argument size in parameter units: bytes for a byte buffer
-- parameter, otherwise the argument element count.
argumentSize :: FunctionCtx Text -> Facts -> Param -> C.Node (Lexeme Text) -> Maybe Size
argumentSize ctx facts param arg
    | isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) (paramType param))) = bytesOf ctx facts arg
    | seenAnew ctx (paramType param) arg = Nothing
    | otherwise = sizeOf ctx facts arg

-- | Whether a non-null byte pointer (such as an uncast @void *@) is passed to
-- a non-byte pointer type, where its byte count does not equal the target
-- element count.
seenAnew :: FunctionCtx Text -> CType -> C.Node (Lexeme Text) -> Bool
seenAnew ctx t e = case exprType ctx e of
    Just u -> not (isNullptr (unParen e))
        && not (isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) t)))
        && isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) u))
    Nothing -> False

sizeOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
sizeOf _ Unreached _ = Nothing
sizeOf ctx facts e@(Fix node) = case cursorOf ctx facts e of
    Just (_, off, Size base) -> Just (Size (base `linMinus` off))
    Just (_, off, Strided s base) | atStart facts off -> Just (Strided s base)
    Just (_, _, NullPointer) -> Just NullPointer
    Just (_, _, Strided{}) -> Nothing
    Nothing -> case node of
        ParenExpr x -> sizeOf ctx facts x
        ArrayAccess a _ | Just sz <- eachSize ctx a -> Just sz
        CastExpr ty x
            | Just sz <- allocated ctx facts (typeOfDecl ty) x -> Just sz
            | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> sizeOf ctx facts x
            -- Reinterpreting a pointer as bytes yields its byte size.
            | isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) (typeOfDecl ty))) -> bytesOf ctx facts x
            | otherwise -> Nothing
        BinaryExpr a C.BopPlus b
            | pointerSide ctx facts a -> sizeOf ctx facts a >>= past b
            | pointerSide ctx facts b -> sizeOf ctx facts b >>= past a
        UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) ->
            sizeOf ctx facts a >>= past i
        UnaryExpr C.UopAddress _ -> Just (elements 1)
        FunctionCall f _
            | Just (_, sig) <- signatureOf ctx f, Just sz <- allocated ctx facts (sigReturn sig) e -> Just sz
        -- Call returning a buffer with a linear argument-dependent size
        -- ('envReturnsSized').
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (Lin vars c) <- Map.lookup f (envReturnsSized (fcEnv ctx))
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace k [], n) | (v, n) <- Map.toList vars, Just k <- [parseParamIndex v] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (l `linPlus` linConstant c))
        -- Call returning a pointer into argument @k@ advanced by a linear
        -- expression ('envReturnsInto').
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , arg : _ <- drop k args
            , Just (Size base) <- sizeOf ctx facts arg
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace j [], n) | (v, n) <- Map.toList vars, Just j <- [parseParamIndex v] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (base `linMinus` l `linMinus` linConstant c))
        -- Character search in a string (e.g. @strchr@): at least 2 bytes when
        -- the target character is known non-NUL (character plus terminator),
        -- otherwise at least 1.
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just k <- Platform.findsCharacter f
            , c : _ <- drop k args ->
                Just $ case rangeOf ctx facts c of
                    Range (Just lo) (Just hi) | lo == hi, lo /= 0 -> elements 2
                    _                                             -> elements 1
        -- Ignore a 0-element lower bound from 'envReturns' (uninformative).
        FunctionCall (Fix (VarExpr (L _ _ f))) _ | Map.notMember f (fcTypes ctx) -> elements <$> (Map.lookup f (envReturns (fcEnv ctx)) >>= \n -> n <$ guard (n > 0))
        -- Indirect call: minimum buffer size returned by any matching callee.
        FunctionCall f _ -> elements <$> returnedThrough ctx f
        PointerAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        MemberAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        _ | isNullptr e -> Just NullPointer
        -- String literal: character count including the NUL terminator.
        LiteralExpr C.String (L _ _ t) -> Just (elements (stringBytes t))
        LiteralExpr C.ConstId (L _ _ v) | Just n <- Map.lookup v (envConstStrings (fcEnv ctx)) -> Just (elements n)
        TernaryExpr c a b ->
            let ft = narrow ctx True c facts
                ff = narrow ctx False c facts
                bound fs = \case
                    Size l -> case lowerLin fs l of
                        Just n | n > 0 -> Just n
                        lo             -> lowerLin (typedFacts ctx fs l) l <|> lo
                    sz -> lowerBound fs sz
            in case (ft, ff) of
                (Unreached, _) -> sizeOf ctx ff b
                (_, Unreached) -> sizeOf ctx ft a
                _ -> case (sizeOf ctx ft a, sizeOf ctx ff b) of
                    (Just NullPointer, y) -> y
                    (x, Just NullPointer) -> x
                    (x, y)                -> do
                        x' <- x >>= bound ft
                        y' <- y >>= bound ff
                        return (elements (min x' y'))
        _ -> exprType ctx e >>= arrayElements
  where
    -- Advance a buffer size by index @i@, subtracting the symbolic linear form
    -- when @i >= 0@ to preserve relational bounds.
    past i size = case (size, formOf ctx facts i) of
        (Size l, Just off) | maybe False (>= 0) (rLow (rangeOf ctx facts i)) -> Just (Size (l `linMinus` off))
        -- Advance a strided buffer by a multiple of its stride.
        (Strided s l, _) | Just (n, _) <- stridesOf ctx facts s i -> Just (Strided s (l `linMinus` n))
        _ -> advance (rangeOf ctx facts i) size

-- | Decompose a byte-offset expression matching @s@, @s * n@, or @n * s@ for
-- a stride variable @s@ ('Strided') into @(countForm, countRange)@ when
-- @n >= 0@. Because the buffer already holds at least that many strides, a
-- fitting stride count cannot overflow in bytes.
stridesOf :: FunctionCtx Text -> Facts -> Text -> C.Node (Lexeme Text) -> Maybe (Lin, Range)
stridesOf ctx facts s e = case unFix (unParen e) of
    _ | isStride e -> Just (linConstant 1, exactly 1)
    BinaryExpr a C.BopMul b
        | isStride a -> times b
        | isStride b -> times a
    _ -> Nothing
  where
    isStride x = placeOf ctx (unParen x) == Just s
    times n = do
        form <- formOf ctx facts n
        let r = rangeOf ctx facts n
        guard (maybe False (>= 0) (rLow r))
        return (form, r)

-- | Element count of an allocation expression viewed as target pointer type
-- @T *@ (e.g. allocating @n * sizeof(T)@ yields @n@ elements).
allocated :: FunctionCtx Text -> Facts -> CType -> C.Node (Lexeme Text) -> Maybe Size
allocated ctx facts ty (Fix node) = case node of
    ParenExpr x -> allocated ctx facts ty x
    FunctionCall f args -> do
        (name, _) <- signatureOf ctx f
        positions <- Map.lookup name (envAllocSizes env)
        sizeArgs <- traverse (\i -> lookup i (zip [1 ..] args)) positions
        let target = resolveType env ty
        guard (ctPointers target > 0)
        let element = target { ctPointers = ctPointers target - 1 }
            elementSize = if ctPointers element > 0 then pointerSize else envNamedSize env (ctName element)
            ofElements arg = case unFix arg of
                SizeofType t -> resolveType env (typeOfDecl t) == element
                _            -> False
        case sizeArgs of
            [count, each] | ofElements each -> Size <$> formOf ctx facts count
            -- Byte allocation with a dynamic unsigned stride (e.g.
            -- @calloc(n, stride)@).
            [count, each]
                | isByteType env element
                , Just s <- placeOf ctx (unParen each)
                , Just it <- exprType ctx each >>= integerType env
                , not (itSigned it) -> Strided s <$> formOf ctx facts count
            _ | elementSize == exactly 1 || isByteType env element, [bytes] <- sizeArgs -> Size <$> formOf ctx facts bytes
            -- Byte count is an exact multiple of the symbolic @sizeof(element)@
            -- (valid across all platforms).
            _ | [bytes] <- sizeArgs, Just n <- formOf ctx facts bytes, Just one <- bytesLin env element, Just k <- timesOf one n -> Just (elements k)
            -- Byte count for a struct with a trailing array ('fcRooms' or 'roomFor'):
            -- allocates at least 1 struct instance.
            _ | [bytes] <- sizeArgs, ctPointers element == 0, null (ctDims element)
              , Just (st, _, _, _) <- (case unFix (unParen bytes) of { VarExpr (L _ _ v) -> Map.lookup v (fcRooms ctx); _ -> Nothing }) <|> roomFor env bytes
              , st == ctName element -> Just (elements 1)
            -- Byte count is proved at least @sizeof(element)@ (e.g. a struct
            -- with a flexible/trailing array: @sizeof(T) + extra@).
            _ | [bytes] <- sizeArgs, Just one <- bytesLin env element
              , any (\n -> let d = n `linMinus` one in provedNonNegative (typedFacts ctx facts d) d)
                    (lowerForms (intValue ctx facts bytes)) ->
                Just (elements (max 1 (fromMaybe 1 $ do
                    b <- rLow (rangeOf ctx facts bytes)
                    most <- rHigh elementSize
                    guard (most > 0)
                    return (b `div` most))))
            _ -> do
                bytes <- product <$> traverse (rLow . rangeOf ctx facts) sizeArgs
                most <- rHigh elementSize
                guard (most > 0)
                return (elements (bytes `div` most))
    _ -> Nothing
  where
    env = fcEnv ctx

-- | Non-negative integer quotient @q@ such that @q * one == n@, when @one@
-- contains at least one variable.
timesOf :: Lin -> Lin -> Maybe Integer
timesOf one n = do
    (v, c) <- Map.lookupMin (linVars one)
    k <- Map.lookup v (linVars n)
    let q = k `div` c
    guard (k `mod` c == 0 && q >= 0 && linScale q one == n)
    return q

-- | Enclosing @(struct, field)@ for a member or pointer field access.
fieldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
fieldKey ctx (Fix node) = case node of
    PointerAccess b (L _ _ f) -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    MemberAccess b (L _ _ f)  -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    _                         -> Nothing

-- | Key for looking up a field in 'envFieldRanges'. For an element of an
-- array held by a struct field in 'envHeld', qualifies the struct name with
-- that holding field so distinct arrays keep separate ranges.
heldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
heldKey ctx e = do
    k@(st, f) <- fieldKey ctx e
    return $ fromMaybe k $ do
        g <- through <|> written
        guard (Set.member (st, g) (envHeld (fcEnv ctx)))
        return (heldName st g, f)
  where
    -- Access through a local pointer always targeting a specific field array.
    through = case unFix e of
        PointerAccess (Fix (VarExpr (L _ _ v))) _ -> Map.lookup v (fcHeldIn ctx)
        _                                         -> Nothing
    -- Direct syntactic access: find the holding field preceding the indices.
    written = do
        Path _ steps <- canonical ctx <$> pathOf e
        Field _ : before <- Just (reverse steps)
        let (indices, rest) = span element before
        guard (not (null indices))
        Field g : _ <- Just (dropWhile (== Deref) rest)
        return g
    element = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Find local pointer variables that only ever point to elements of a single
-- struct field's array ('fcHeldIn'), mapping each variable to that field name.
-- Excludes variables that are address-taken, incremented, decremented, or
-- compound-assigned.
heldLocals :: C.Node (Lexeme Text) -> Map Text Text
heldLocals body = Map.mapMaybe one (Map.fromListWith (++) given) `Map.withoutKeys` addressed
  where
    given =
        [ (v, [holder x])
        | Fix n <- subnodes body
        , (v, x) <- case n of
            VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just x) -> [(v, x)]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq x      -> [(v, x)]
            _                                                   -> []
        ]
    addressed = Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
        <> Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr] ]
        <> Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) o _) <- subnodes body, o /= C.AopEq ]
    one hs = case nub hs of
        [Just g] -> Just g
        _        -> Nothing
    holder x = case unParen x of
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess a _))) -> case unParen a of
            Fix (PointerAccess _ (L _ _ g)) -> Just g
            Fix (MemberAccess _ (L _ _ g))  -> Just g
            _                               -> Nothing
        _ -> Nothing

-- | Synthetic struct key qualifying @st@ with its holding array field @g@.
heldName :: Text -> Text -> Text
heldName st g = st <> "@" <> g

-- | Abstract value of an integer expression: its type, numeric range, optional
-- linear form (exact when the bit count is 'Nothing', or congruent modulo
-- @2^bits@ after wrapping arithmetic), and symbolic upper/lower bounds.
data IntValue = IntValue
    { ivType    :: Maybe IntType
    , ivRange   :: ~Range
    , ivForm    :: ~(Maybe (Lin, Maybe Integer))
      -- ^ Linear expression and optional modulus bit-width (@Nothing@ if
      -- exact; @Just n@ if exact modulo @2^n@).
    , ivAtMost  :: ~[Lin]
      -- ^ Linear expressions that upper-bound the value.
    , ivAtLeast :: ~[Lin]
      -- ^ Linear lower bounds for this value.
    }

-- | Construct an 'IntValue' from a range, recording an exact constant form
-- when the range is a singleton.
bounded :: Maybe IntType -> Range -> IntValue
bounded t r = IntValue t r form [] []
  where
    form = case r of
        Range (Just lo) (Just hi) | lo == hi -> Just (linConstant lo, Nothing)
        _                                    -> Nothing

exactForm :: IntValue -> Maybe Lin
exactForm iv = case ivForm iv of
    Just (l, Nothing) -> Just l
    _                 -> Nothing

-- | Return linear upper bounds for an 'IntValue': the exact form plus
-- 'ivAtMost'. Include a form exact modulo @2^n@ if it is non-negative and the
-- value lies in @[0, 2^n - 1]@, because truncation only decreases it.
upperForms :: Facts -> IntValue -> [Lin]
upperForms facts iv = own ++ ivAtMost iv
  where
    own = case ivForm iv of
        Just (l, Nothing) -> [l]
        Just (l, Just bits)
            | lowerLinAtLeast facts 0 l
            , ivRange iv `within` Range (Just 0) (Just (2 ^ bits - 1)) -> [l]
        _ -> []

-- | Return linear lower bounds for an 'IntValue': the exact form plus
-- 'ivAtLeast'.
lowerForms :: IntValue -> [Lin]
lowerForms iv = maybe id (:) (exactForm iv) (ivAtLeast iv)

intValue :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
intValue ctx facts e = case (unFix e, facts) of
    -- Intersect with the summary range for tracked local numeric arrays.
    (ArrayAccess (Fix (VarExpr (L _ _ a))) _, Facts{fInts = is})
        | Set.member a (fcElements ctx), Just r <- Map.lookup (elementVar a) is ->
            let iv = intValueOf ctx facts e in iv { ivRange = intersectRange r (ivRange iv) }
    _ -> intValueOf ctx facts e

intValueOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
intValueOf _ Unreached _ = IntValue Nothing unknownRange Nothing [] []
intValueOf ctx facts e@(Fix node) = case node of
    VarExpr (L _ _ v)
        | Just ty <- Map.lookup v (fcTypes ctx) ->
            let t = integerType env ty
            in IntValue t (maybe id (intersectRange . itCanHold) t (Map.findWithDefault unknownRange v (fInts facts))) ((linVar v, Nothing) <$ t) [] []
        | otherwise -> constant v
    _ | Just (n, info) <- trackedPath ctx e, Just t <- piType info >>= integerType env ->
        IntValue (Just t) (intersectRange given (pathRange t n facts)) (Just (linVar n, Nothing)) [] []
    LiteralExpr C.Bool (L _ _ "true") -> bounded (Map.lookup "bool" intTypes) (exactly 1)
    LiteralExpr C.Bool (L _ _ "false") -> bounded (Map.lookup "bool" intTypes) (exactly 0)
    LiteralExpr C.ConstId (L _ _ v) -> constant v
    LiteralExpr C.Int (L _ _ t) -> bounded (literalType t) (maybe unknownRange exactly (parseIntLiteral t))
    LiteralExpr C.Char (L _ _ t) -> bounded (Map.lookup "int" intTypes) (maybe unknownRange exactly (charValue t))
    ParenExpr x -> value x
    CastExpr ty x -> convertValue ctx facts (integerType env (typeOfDecl ty)) (value x)
    SizeofType t -> sizeofValue (typeOfDecl t) (envConstRange env e)
    -- @sizeof@ of an array with a symbolic length equals length * element size.
    SizeofExpr x
        | Just v <- placeOf ctx x
        , Just (Pointer o (Size l)) <- Map.lookup v (fPointers facts)
        , o == arrayOrigin v
        , Just t <- resolveType env <$> exprType ctx x
        , not (null (ctDims t))
        , Range (Just k) (Just k') <- typeBytes env t { ctDims = drop 1 (ctDims t) }
        , k == k'
        , let bytes = linScale k l
        -> IntValue (Just sizeType) (rangeOfLin facts bytes) (Just (bytes, Nothing)) [] []
    SizeofExpr x -> maybe (bounded (Just sizeType) unknownRange) (\t -> sizeofValue t (typeBytes env t)) (exprType ctx x)
    UnaryExpr C.UopMinus x ->
        let ix = value x
            t = promote <$> ivType ix
        in arithmetic t C.BopMinus (bounded t (exactly 0)) (convertValue ctx facts t ix)
    -- Idiom @sizeof(a) / sizeof(a[0])@ or @sizeof(a) / sizeof(*a)@.
    BinaryExpr (Fix (SizeofExpr a)) C.BopDiv (Fix (SizeofExpr el))
        | Just k <- elementsOf a el -> bounded (Just sizeType) (exactly k)
    -- Division by a constant matching a tracked quotient variable ('divided').
    BinaryExpr a C.BopDiv b
        | Just (q, _, k) <- division ctx facts e
        , let t = binaryType C.BopDiv (ivType (value a)) (ivType (value b))
        -- Intersect with the direct range of @a / k@ so global field ranges
        -- (not stored in 'Facts') still tighten the quotient.
        , let read' = rangeArith C.BopDiv (ivRange (value a)) (exactly k) ->
            IntValue t (intersectRange read' (Map.findWithDefault unknownRange q (fInts facts))) (Just (linVar q, Nothing)) [] []
    BinaryExpr a C.BopMinus b
        | pointerSide ctx facts a && pointerSide ctx facts b ->
            case (cursorOf ctx facts a, cursorOf ctx facts b) of
                (Just (oa, offA, _), Just (ob, offB, _)) | oa == ob && comparableOrigin oa ->
                    let l = offA `linMinus` offB
                    in IntValue (Just ptrdiffType) (rangeOfLin facts l `intersectRange` itCanHold ptrdiffType) (Just (l, Nothing)) [] []
                _ -> bounded (Just ptrdiffType) (itCanHold ptrdiffType)
    BinaryExpr a op b
        | pointerSide ctx facts a || pointerSide ctx facts b -> IntValue Nothing unknownRange Nothing [] []
        | otherwise ->
            let ia = value a
                ib = value b
                t = binaryType op (ivType ia) (ivType ib)
                tb = if op `elem` [C.BopLsh, C.BopRsh] then promote <$> ivType ib else t
            in if isJust (comparison op) || op `elem` [C.BopAnd, C.BopOr]
               then bounded t (Range (Just 0) (Just 1))
               else arithmetic t op (convertValue ctx facts t ia) (convertValue ctx facts tb ib)
    -- C99 @<stdint.h>@ integer-constant macros (@UINT32_C@, @UINT64_C@, etc.).
    FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) [x]
        | Just t <- intConstMacro m -> convertValue ctx facts (Just t) (value x)
    -- @strlen@ of a fixed-size array is at most @size - 1@ (excluding NUL).
    FunctionCall (Fix (VarExpr (L _ _ "strlen"))) [s]
        | Just n <- stringArray s ->
            (bounded (Just sizeType) (Range (Just 0) (Just (n - 1)))) { ivAtMost = [linConstant (n - 1)] }
    -- Call returning @[0, arg - 1]@ when @arg >= 1@, or @0@ otherwise.
    FunctionCall f args
        | Just k <- callBelow ctx f
        , arg : _ <- drop k args
        , let t = exprType ctx e >>= integerType env
        , let ia = value arg ->
            let hi = maybe (rHigh (maybe unknownRange itCanHold t)) (Just . max 0 . subtract 1) (rHigh (ivRange ia))
                positive = maybe False (>= 1) (rLow (ivRange ia)) || maybe False (lowerLinAtLeast facts 1) (exactForm ia)
            in (bounded t (Range (Just 0) hi)) { ivAtMost = [ l `linMinus` linConstant 1 | positive, Just l <- [exactForm ia] ] }
    -- Indirect call: hull of callee return ranges and common linear upper
    -- bounds across all possible callees.
    FunctionCall fe args
        | not (isNamed fe)
        , gs@(_ : _) <- calleesOf ctx fe
        , all (`Map.member` envFunctions env) gs ->
            let ivs = [ called fe g args | g <- gs ]
                atMost u = all (\iv -> any (\l -> lowerLinAtLeast facts 0 (u `linMinus` l)) (ivAtMost iv)) ivs
            in (bounded (ivType =<< listToMaybe ivs) (foldl1 hull (map ivRange ivs)))
                { ivAtMost = filter atMost (nub (concatMap ivAtMost ivs)) }
    -- Inlined body of a small function, intersected with summary facts from
    -- the call itself.
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Just inlined <- inlinedCall ctx e ->
            let iv = value inlined
                c = called fe f args
            in iv { ivRange = intersectRange (ivRange iv) (ivRange c)
                  , ivAtMost = nub (ivAtMost iv ++ ivAtMost c)
                  , ivAtLeast = nub (ivAtLeast iv ++ ivAtLeast c)
                  }
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> called fe f args
    -- Ternary on a 0/1 variable choosing between two linear forms that differ
    -- by a constant @d@: @c ? b + d : b@ simplifies to @b + d * c@, preserving
    -- exact correlation with @c@.
    TernaryExpr c a b
        | Just v <- placeOf ctx (unParen c)
        , Range (Just lo) (Just hi) <- rangeOf ctx facts c, lo >= 0, hi <= 1
        , Just la <- exactForm (value a)
        , Just lb <- exactForm (value b)
        , let d = la `linMinus` lb
        , Map.null (linVars d) ->
            let l = lb `linPlus` linScale (linConst d) (linVar v)
                t = commonType <$> ivType (value a) <*> ivType (value b)
            in IntValue t (rangeOfLin facts l) (Just (l, Nothing)) [] []
    -- General ternary: evaluate each branch under its narrowed condition and
    -- keep linear bounds that hold on both reachable branches.
    TernaryExpr c a b ->
        let ia = value a
            ib = value b
            t = commonType <$> ivType ia <*> ivType ib
            sides = [ (fs, convertValue ctx fs t (operandBound truth x fs (intValue ctx fs x)))
                    | (truth, x) <- [(True, a), (False, b)], let fs = narrow ctx truth c facts ]
            -- Refine min/max idioms (e.g. @a > b ? a : b@) using the comparison
            -- condition when both operands and result share the same integer
            -- type.
            operandBound truth x fs iv = case unFix (unParen c) of
                BinaryExpr p op q
                    | Just cmp <- comparison op
                    , let ip = value p
                          iq = value q
                    , sameType (ivType ip) (ivType iq) && sameType (ivType ip) (ivType iv) ->
                        let cmp' = if truth then cmp else negateCmp cmp
                            against other k = iv { ivRange = intersectRange (ivRange iv) (asCmp k (rangeOf ctx fs other)) }
                        in if unParen x == unParen p then against q cmp'
                           else if unParen x == unParen q then against p (flipCmp cmp')
                           else iv
                _ -> iv
            sameType (Just i) (Just j) = i == j
            sameType _ _               = False
            -- Range implied for @x@ given @x <op> y@ where @y@ lies in the
            -- given range.
            asCmp k (Range lo hi) = case k of
                CLt -> Range Nothing (subtract 1 <$> hi)
                CLe -> Range Nothing hi
                CGt -> Range ((+ 1) <$> lo) Nothing
                CGe -> Range lo Nothing
                CEq -> Range lo hi
                CNe -> unknownRange
            uppers = [ (fs, upperForms fs iv) | (fs, iv) <- sides ]
            lowers = [ (fs, lowerForms iv) | (fs, iv) <- sides ]
            atMost u (fs, ls) = fs == Unreached || any (\l -> lowerLinAtLeast fs 0 (u `linMinus` l)) ls
            atLeast u (fs, ls) = fs == Unreached || any (\l -> lowerLinAtLeast fs 0 (l `linMinus` u)) ls
            -- Hull of reachable branch ranges; fall back to unnarrowed sides
            -- if neither branch appears reachable.
            reached = [ ivRange iv | (fs, iv) <- sides, fs /= Unreached ]
            range = case reached of
                r : rs -> foldl' hull r rs
                []     -> hull (ivRange (convertValue ctx facts t ia)) (ivRange (convertValue ctx facts t ib))
        in (bounded t range)
            { ivAtMost = [ u | u <- nub (concatMap snd uppers), all (atMost u) uppers ]
            , ivAtLeast = [ u | u <- nub (concatMap snd lowers), all (atLeast u) lowers ]
            }
    _ -> let t = exprType ctx e >>= integerType env in bounded t (intersectRange given (maybe unknownRange itCanHold t))
  where
    -- Match @sizeof(a) / sizeof(a[0])@ or @sizeof(a) / sizeof(*a)@, returning
    -- the exact first dimension of array @a@.
    elementsOf a el = do
        t <- resolveType env <$> exprType ctx (unParen a)
        Range (Just k) (Just k') : _ <- Just (ctDims t)
        guard (k == k' && elementOf' (unParen el) (unParen a))
        return k
    elementOf' (Fix el) arr = case el of
        ArrayAccess b _        -> sameExpr b arr
        UnaryExpr C.UopDeref b -> sameExpr b arr
        _                      -> False
    sameExpr x y = showNodePlain (unParen x) == showNodePlain (unParen y)
    env = fcEnv ctx
    -- Abstract return value of calling @f@ with @args@.
    called fe f args =
        let sig = Map.lookup f (envFunctions env)
            -- Undeclared platform functions listed in 'Platform.returnsAtMost'
            -- or 'Platform.returnsUpTo' are assumed to return @int@.
            t = (sig >>= integerType env . sigReturn) <|> (intType <$ guard (isNothing sig && (not (Map.null (Platform.returnsAtMost f)) || isJust upTo)))
            -- Upper bound for undeclared library functions
            -- ('Platform.returnsUpTo').
            upTo = guard (isNothing sig) *> Platform.returnsUpTo f
            atMost = maybe (systemAtMost f args) (returnedAtMost f args) sig ++ placedAtMost fe f args
            returned = intersectRange (Range Nothing upTo) (Map.findWithDefault (maybe unknownRange itCanHold t) f (envIntReturns env))
            -- When @f@ has known failure return values and a symbolic upper
            -- bound fitting in its return type, the result lies in
            -- @[0, minUpper]@ or in the failure ranges.
            range = case (Map.lookup f (envFailures env), mapMaybe (upperLin facts) atMost, t) of
                (Just fails, most@(_ : _), Just it)
                    | Just top <- rHigh (itHolds it), minimum most <= top ->
                        intersectRange returned (foldl' hull (Range (Just 0) (Just (minimum most))) fails)
                _ -> returned
        in (bounded t range) { ivAtMost = atMost }
    -- Direct call to a function name (not a local/parameter function pointer).
    isNamed fe = case fe of
        Fix (VarExpr (L _ _ name)) -> not (Map.member name (fcTypes ctx))
        _                          -> False
    -- Global field range from 'envFieldRanges', preferring the held-array key.
    given = atMostOf (fromMaybe unknownRange ((heldKey ctx e >>= (`Map.lookup` envFieldRanges env)) <|> (fieldKey ctx e >>= (`Map.lookup` envFieldRanges env))))
    -- Cap ranges of OS-populated fields using 'Libraries.fieldAtMost'.
    atMostOf r = case fieldKey ctx e >>= (`Map.lookup` Libraries.fieldAtMost) of
        Just hi -> Range (rLow r) (Just (maybe hi (min hi) (rHigh r)))
        Nothing -> r
    value = intValue ctx facts
    -- Element count of the fixed-size array backing a string expression,
    -- either directly or via an immutable local returned at offset 0 from an
    -- 'envReturnsInto' call.
    stringArray s = case wholeArray s of
        Just n -> Just n
        Nothing -> do
            Fix (VarExpr (L _ _ v)) <- Just (unParen s)
            (f, args, _) <- Map.lookup v (fcCallVars ctx)
            (k, Lin vars 0) <- Map.lookup f (envReturnsInto env)
            arg : _ <- Just (drop k args)
            if Map.null vars then wholeArray arg else Nothing
    -- Exact element count of a 1D non-parameter array (local, global, or
    -- struct field).
    wholeArray x@(Fix inner) = case inner of
        ParenExpr y                                         -> wholeArray y
        VarExpr (L _ _ v) | Set.member v (fcParams ctx)     -> Nothing
        _ | isWhole inner, Just t <- exprType ctx x
          , [Range (Just lo) (Just hi)] <- ctDims (resolveType env t)
          , lo == hi                                        -> Just lo
        _                                                   -> Nothing
    isWhole = \case
        VarExpr{}       -> True
        MemberAccess{}  -> True
        PointerAccess{} -> True
        _               -> False
    constant v = case Map.lookup v (envConstForms env) of
        Just body -> value body
        Nothing   -> bounded (Map.lookup v (envConstTypes env)) (Map.findWithDefault unknownRange v (envConstants env))
    -- Linear upper bounds on the return value derived from 'envAtMost', kept
    -- only when the bound is at least -1 (so negative error returns still
    -- satisfy it).
    returnedAtMost f args sig =
        [ bound
        | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMost env))
        , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
        , u <- upperForms facts (convertValue ctx facts (integerType env (paramType param)) (value arg))
        , let bound = u `linPlus` linConstant d
        , lowerLinAtLeast (typedFacts ctx facts bound) (-1) bound
        ]
    -- Linear upper bounds for undeclared platform functions
    -- ('Platform.returnsAtMost'), kept when at least -1.
    systemAtMost f args =
        [ bound
        | (k, d) <- Map.toList (Platform.returnsAtMost f)
        , arg <- take 1 (drop k args)
        , u <- upperForms facts (value arg)
        , let bound = u `linPlus` linConstant d
        , lowerLinAtLeast (typedFacts ctx facts bound) (-1) bound
        ]
    -- Linear upper bounds from 'envAtMostPlaces' for tracked argument paths
    -- that the call cannot modify.
    placedAtMost fe f args =
        [ linVar name `linPlus` linConstant d
        | (ParamPlace k steps, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMostPlaces env))
        , Fix (VarExpr (L _ _ v)) <- take 1 (drop k args)
        , unchangeable ctx v
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
                                           _ -> Nothing) steps]
        , Just name <- [placeName ctx (Path v steps')]
        , name `notElem` changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
        ]
    -- Represent a non-constant @sizeof@ result using its symbolic linear form.
    sizeofValue t r = case bytesLin env t of
        Just l | not (Map.null (linVars l)) -> IntValue (Just sizeType) r (Just (l, Nothing)) [] []
        _                                   -> bounded (Just sizeType) r
    -- Evaluate arithmetic on operands already converted to result type @t@.
    -- Preserves exact numeric and linear bounds when overflow cannot occur;
    -- otherwise falls back to the full type range, keeping linear sums and
    -- differences valid modulo @2^bits@.
    arithmetic t op ia ib =
        let ra = ivRange ia
            -- Tighten divisor lower bound using relational facts.
            rb | op `elem` [C.BopDiv, C.BopMod], Just l <- exactForm ib, Just lo <- lowerLin (typedFacts ctx facts l) l =
                   intersectRange (ivRange ib) (Range (Just lo) Nothing)
               | otherwise = ivRange ib
            -- Signed overflow in +, -, * is undefined behavior (checked
            -- separately by 'overflowFailures'), so clamp to the signed range.
            undefinedOverflow = op `elem` [C.BopPlus, C.BopMinus, C.BopMul] && maybe False itSigned t
            inType = maybe id (\it -> if undefinedOverflow then intersectRange (itHolds it) else id) t
            -- When operand ranges alone might overflow, tighten them using
            -- relational inequalities before rechecking wrap.
            related iv r' = maybe r' (\x -> intersectRange r' (rangeOfLin (typedFacts ctx facts x) x)) (exactForm iv)
            evalArith r1 r2
                | op `elem` [C.BopLsh, C.BopRsh] =
                    let w = fewestBits t
                    in if w == 0 || maybe True (< 0) (rLow r1) || maybe True (< 0) (rLow r2) || maybe True (>= w) (rHigh r2)
                       then unknownRange
                       else rangeArith op r1 r2
                | otherwise = rangeArith op r1 r2
            (ra', rb')
                | undefinedOverflow || noWrap t op ra rb (inType (evalArith ra rb)) = (ra, rb)
                | otherwise = (related ia ra, related ib rb)
            numbers = inType (evalArith ra' rb')
            fits r = undefinedOverflow || noWrap t op ra' rb' r
            anything = maybe unknownRange itCanHold t
            sumForm = do
                guard (op `elem` [C.BopPlus, C.BopMinus])
                (la, ma) <- ivForm ia
                (lb, mb) <- ivForm ib
                Just ((if op == C.BopPlus then linPlus else linMinus) la lb, ma, mb)
            -- Multiplication of a linear form by a constant, if it cannot wrap.
            productForm = do
                guard (op == C.BopMul)
                la <- exactForm ia
                lb <- exactForm ib
                l <- case (Map.null (linVars la), Map.null (linVars lb)) of
                    (True, _) -> Just (linScale (linConst la) lb)
                    (_, True) -> Just (linScale (linConst lb) la)
                    _         -> Nothing
                let numbers' = inType (rangeArith op (related ia ra) (related ib rb))
                guard (undefinedOverflow || maybe False (numbers' `within`) (itHolds <$> t))
                return (IntValue t (rangeOfLin facts l `intersectRange` numbers') (Just (l, Nothing)) [] [])
            -- Bound @la / s@ when @la >= 0@ and @s >= 1@ is a single variable
            -- (such as symbolic @sizeof(T)@) by checking multiples @c * s@
            -- present in relational inequalities.
            quotient = do
                guard (op == C.BopDiv)
                la <- exactForm ia
                lb <- exactForm ib
                [(s, 1)] <- Just (Map.toList (linVars lb))
                guard (linConst lb == 0)
                let fs = typedFacts ctx (typedFacts ctx facts la) lb
                    holds l = lowerLinAtLeast fs 0 l
                    times = sort (nubOrd [ abs c | Facts{} <- [fs], cg <- Map.keys (fIneqs fs), Just c <- [Map.lookup s (coeffsMap cg)], c /= 0 ])
                guard (holds (lb `linMinus` linConstant 1) && holds la)
                hi <- find (\c -> holds (linScale c lb `linMinus` la)) times
                let lo = fromMaybe 0 (find (\c -> holds (la `linMinus` linScale c lb)) (reverse times))
                return (bounded t (Range (Just lo) (Just hi) `intersectRange` numbers))
            -- Bitwise @|@ or @&@ equivalent to adding a constant offset
            -- ('bitsAsSum').
            bitForm = listToMaybe
                [ IntValue t (rangeOfLin facts l `intersectRange` numbers) (Just (l, Nothing)) [] []
                | op `elem` [C.BopBitOr, C.BopBitAnd]
                , (ix, ry) <- [(ia, rb), (ib, ra)]
                , Just lx <- [exactForm ix]
                , Just d <- [bitsAsSum op (ivRange ix) ry]
                , let l = lx `linPlus` linConstant d ]
            -- Propagate linear upper bounds through +, -, and % (for @a % b@
            -- with @a >= 0@ and @b >= 1@, the remainder is at most @b - 1@).
            atMost
                | not (fits numbers) = []
                | op == C.BopPlus = moved linPlus ia ib ++ moved linPlus ib ia ++ ranged rHigh ia rb ++ ranged rHigh ib ra
                | op == C.BopMinus = moved linMinus ia ib ++ ranged (fmap negate . rLow) ia rb
                | op == C.BopMod, maybe False (>= 0) (rLow ra), maybe False (>= 1) (rLow rb) =
                    [ l `linMinus` linConstant 1 | Just l <- [exactForm ib] ]
                | otherwise = []
            -- Propagate linear lower bounds through + and -.
            atLeast
                | not (fits numbers) = []
                | op == C.BopPlus = movedUp linPlus ia ib ++ movedUp linPlus ib ia ++ ranged rLow ia rb ++ ranged rLow ib ra
                | op == C.BopMinus = movedUp linMinus ia ib ++ ranged (fmap negate . rHigh) ia rb
                | otherwise = []
            moved f ix iy = [ f u l | u <- ivAtMost ix, Just l <- [exactForm iy] ]
            movedUp f ix iy = [ f u l | u <- ivAtLeast ix, Just l <- [exactForm iy] ]
            -- Shift a non-constant linear form by a range endpoint of the other
            -- operand.
            ranged end ix ry = [ l `linPlus` linConstant k | Just l <- [exactForm ix], not (Map.null (linVars l)), Just k <- [end ry] ]
            value' = case (productForm <|> quotient <|> bitForm, sumForm) of
                (Just iv, _) -> iv
                (_, Just (l, Nothing, Nothing))
                    | let r = rangeOfLin facts l `intersectRange` numbers
                    , fits r -> IntValue t r (Just (l, Nothing)) [] []
                (_, Just (l, ma, mb)) ->
                    let range = if fits numbers then numbers else anything
                    in IntValue t range (Just (l, Just (minimum (fewestBits t : catMaybes [ma, mb])))) [] []
                (_, Nothing) -> bounded t (if fits numbers then numbers else anything)
        in value' { ivAtMost = atMost, ivAtLeast = if isJust (exactForm value') then [] else atLeast }

-- | Convert an 'IntValue' to integer type @to@. If @to@ preserves the value, we
-- retain ranges and exact forms intact. A form exact modulo at least as many
-- bits as @to@ (excluding @bool@) becomes exact again if the linear range fits
-- in @to@; otherwise the modulus narrows to the width of @to@. Non-negative
-- values retain the original upper bounds.
convertValue :: FunctionCtx Text -> Facts -> Maybe IntType -> IntValue -> IntValue
convertValue _ facts to (IntValue from r form atMost atLeast) = value
    { ivAtMost = (if kept || nonNegative then atMost else []) ++ narrowedForms
    , ivAtLeast = if kept then atLeast else []
    }
  where
    nonNegative = maybe False (>= 0) (rLow r)
    -- Narrowing a non-negative value to an unsigned type reduces modulo a power
    -- of 2. The original linear form remains an upper bound.
    narrowedForms = [ l | not kept, nonNegative, Just t <- [to], not (itSigned t), Just (l, Nothing) <- [form] ]
    value = case form of
        Just (_, Nothing) | kept -> IntValue to r form [] []
        Just (l, m) | Just t <- to, itRank t > 0 ->
            let rl = rangeOfLin facts l
                fewerBits bits = maybe False ((<= bits) . (* 8)) (rHigh (itBytes t))
            in case m of
                Just bits | fewerBits bits, rl `within` itHolds t -> IntValue to rl (Just (l, Nothing)) [] []
                _ -> IntValue to converted (Just (l, Just (maybe id min m (fewestBits to)))) [] []
        _ -> bounded to converted
    kept = keepsValue from to r
    converted = if kept then r else maybe unknownRange itCanHold to

-- | Return the known range of an integer path within the C type bounds.
pathRange :: IntType -> Text -> Facts -> Range
pathRange _ _ Unreached = unknownRange
pathRange t n facts = intersectRange (itCanHold t) (Map.findWithDefault unknownRange n (fInts facts))

-- | Exact linear form of an integer expression, if known.
formOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Lin
formOf ctx facts = exactForm . intValue ctx facts

rangeOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Range
rangeOf ctx facts = ivRange . intValue ctx facts

-- | Exact linear form of an integer expression after conversion to @to@.
convertedForm :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Lin
convertedForm ctx facts to = exactForm . convertValue ctx facts to . intValue ctx facts

-- | Linear upper bounds of an integer expression after conversion to @to@.
convertedUpper :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> [Lin]
convertedUpper ctx facts to = upperForms facts . convertValue ctx facts to . intValue ctx facts

-- | Numeric range of an integer expression after conversion to @to@.
convertedRange :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Range
convertedRange ctx facts to = ivRange . convertValue ctx facts to . intValue ctx facts

-- | Return a tight upper bound for an expression converted to @to@. Only return
-- a bound strictly below both source and target type maxima to avoid huge
-- buffer requirements from type widths.
boundedMost :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Integer
boundedMost ctx facts to e = do
    most <- rHigh (convertedRange ctx facts to e)
    guard (and [ most < limit | Just t <- [ivType (intValue ctx facts e), to], Just limit <- [rHigh (itHolds t)] ])
    return most

------------------------------------------------------------------------------
-- Places
------------------------------------------------------------------------------

-- | Look up a non-trivial expression's canonical path in 'fcPaths'.
trackedPath :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, PathInfo)
trackedPath ctx e = do
    p <- canonical ctx <$> pathOf e
    guard (not (null (pathSteps p)))
    let n = pathName p
    (,) n <$> Map.lookup n (fcPaths ctx)

-- | Variable or tracked path name represented by an expression.
placeOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
placeOf ctx e = pathOf e >>= placeName ctx

placeName :: FunctionCtx Text -> Path -> Maybe Text
placeName ctx p0
    | null (pathSteps p) = Just (pathRoot p)
    | otherwise = let n = pathName p in n <$ guard (Map.member n (fcPaths ctx))
  where
    p = canonical ctx p0

-- | Rewrite a dereference through an 'fcAliases' pointer to its target path.
canonical :: FunctionCtx Text -> Path -> Path
canonical ctx p = case (Map.lookup (pathRoot p) (fcAliases ctx), pathSteps p) of
    (Just place, Deref : rest) -> place { pathSteps = pathSteps place ++ rest }
    _                          -> p

-- | Normalize a path name @p->rest@ through an 'fcAliases' pointer @p@ to its
-- canonical @target.rest@ form.
placeNamed :: FunctionCtx Text -> Text -> Text
placeNamed ctx v = fromMaybe v $ listToMaybe
    [ pathName place <> "." <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (p <> "->") v]
    ]

-- | Reverse of 'placeNamed': rewrite canonical @target.rest@ back to
-- @p->rest@.
sourceNamed :: FunctionCtx Text -> Text -> Text
sourceNamed ctx v = fromMaybe v $ listToMaybe
    [ p <> "->" <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (pathName place <> ".") v]
    ]

-- | Find immutable, non-escaped local pointer variables (declared once) that
-- always alias a single memory path, either via @&path@ or via a call
-- returning a place address ('envReturnsPlace'), where nothing modifies the
-- path's variables.
aliasesIn :: Env -> Set.Set Text -> Set.Set Text -> C.Node (Lexeme Text) -> Map Text Path
aliasesIn env escaped params body = Map.fromList $
    -- Immutable local initialized directly with @&place@.
    [ (v, place)
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopAddress e)))) <- bodyNodes
    , Just place <- [pathOf e]
    , not (null (pathSteps place))
    , all fixed (v : pathVars place)
    , Set.notMember v params
    , Map.lookup v decls == Just 1
    ] ++
    [ (v, Path r steps')
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)))) <- bodyNodes
    , Just (ParamPlace k steps) <- [Map.lookup f (envReturnsPlace env)]
    , Fix (VarExpr (L _ _ r)) <- take 1 (drop k args)
    , all fixed [v, r]
    , Set.notMember v params
    , Map.lookup v decls == Just 1
    , Just steps' <- [argSteps (\j -> case drop j args of
                                       Fix (VarExpr (L _ _ i)) : _ | fixed i -> Just i
                                       _                                   -> Nothing) steps]
    ]
  where
    bodyNodes = subnodes body
    decls = Map.fromListWith (+) [ (w, 1 :: Int) | Fix (VarDecl _ (L _ _ w) _) <- bodyNodes ]
    assigned = assignedVars body
    fixed x = Set.notMember x assigned && Set.notMember x escaped

-- | Substitute parameter-position indices (@#k@) in path steps using @arg@.
argSteps :: (Int -> Maybe Text) -> [Step] -> Maybe [Step]
argSteps arg = traverse $ \case
    Index i True | Just k <- parseParamIndex i -> (`Index` True) <$> arg k
    Index _ True -> Nothing
    st -> Just st

-- | Replace variable indices in path steps with parameter-position indices
-- (@#k@), failing if any variable index is not a parameter.
paramSteps :: Map Text Int -> [Step] -> Maybe [Step]
paramSteps params = traverse $ \case
    Index i True -> (\k -> Index ("#" <> T.pack (show k)) True) <$> Map.lookup i params
    st -> Just st

-- | Record a 'ParamPlace' for any function where every non-null return
-- statement returns the address of the same memory path rooted at an unmodified
-- parameter with unmodified parameter indices.
returnedPlaces :: [C.Node (Lexeme Text)] -> Map Text ParamPlace
returnedPlaces nodes = Map.mapMaybe id $ Map.fromListWith (\a b -> if a == b then a else Nothing)
    [ (name, place)
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap functionDefns nodes
    , let names = Map.fromList [ (p, k) | (k, param) <- zip [0 ..] params, Just p <- [getParamName param] ]
          changed = assignedVars body
          returned e = case unFix e of
              ParenExpr x -> returned x
              _ | isNullptr e -> Just Nothing
              UnaryExpr C.UopAddress x -> do
                  Path r steps <- pathOf x
                  guard (all (`Set.notMember` changed) (r : [ i | Index i True <- steps ]))
                  k <- Map.lookup r names
                  Just . ParamPlace k <$> paramSteps names steps
              _ -> Nothing
          place = do
              places <- catMaybes <$> traverse returned [ e | Fix (Return (Just e)) <- subnodes body ]
              case places of
                  p : ps | all (== p) ps -> Just p
                  _                      -> Nothing
    ]

typeOfPlace :: FunctionCtx Text -> Text -> Maybe CType
typeOfPlace ctx v = resolveType (fcEnv ctx) <$> case Map.lookup v (fcPaths ctx) of
    Just info -> piType info
    Nothing   -> Map.lookup v (fcTypes ctx)

-- | Return all paths starting at @v@ or indexed via @v@.
pathsWith :: FunctionCtx Text -> Text -> [Text]
pathsWith ctx v = Map.findWithDefault [] v (ixWith (fcIndex ctx))

pairsTouching :: FunctionCtx Text -> [Text] -> [Pair]
pairsTouching ctx ns = nub (concatMap (\n -> Map.findWithDefault [] n (ixPairsOf (fcIndex ctx))) ns)

isPairMember :: FunctionCtx Text -> Text -> Bool
isPairMember ctx n = Map.member n (ixPairsOf (fcIndex ctx))

-- | Remove all facts about the given variables/paths.
forgetPlaces :: [Text] -> Facts -> Facts
forgetPlaces ns facts = foldl' (flip forgetVar) facts ns

-- | Known numeric range of a place, clamped to its integer type for tracked
-- paths.
placeRange :: FunctionCtx Text -> Text -> Facts -> Range
placeRange ctx v facts = case Map.lookup v (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx) of
    Just t  -> pathRange t v facts
    Nothing -> case facts of
        Unreached -> unknownRange
        _         -> Map.findWithDefault unknownRange v (fInts facts)

-- | Store 'placeRange' for a place into 'Facts' for downstream queries.
withRange :: FunctionCtx Text -> Text -> Facts -> Facts
withRange ctx v facts = setRange v (placeRange ctx v facts) facts

-- | Forget paths potentially modified externally while re-establishing
-- buffer/length 'Pair' invariants (which are verified wherever they change).
forgetPaths :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetPaths ctx ns = trust ctx (`elem` ns) (pairsTouching ctx ns) . forgetTyped ctx ns

-- | Forget facts about the given places while restoring each integer
-- variable's full type range.
forgetTyped :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetTyped ctx ns facts = foldl' (flip (typeRanged ctx)) (forgetPlaces ns facts) ns

-- | Restore buffer/length/count invariants for the given pairs: the buffer has
-- at least length elements and any count is at most length. We preserve
-- existing facts on unchanged lengths or counts.
trust :: FunctionCtx Text -> (Text -> Bool) -> [Pair] -> Facts -> Facts
trust ctx changed prs facts = foldl' one (foldl' forgotten facts prs) prs
  where
    -- Forget all affected pair members first, since pairs may share a length.
    forgotten fs pr =
        let forget v = if changed v then forgetVar v else id
        in forgetVar (prBuffer pr) (forget (prLength pr) (foldr forget fs (prCount pr)))
    one fs' pr =
        let len = prLength pr
            known = case fs' of
                Unreached -> unknownRange
                Facts{}   -> Map.findWithDefault unknownRange len (fInts fs')
            holds = intersectRange known (intersectRange (maybe unknownRange itCanHold (prLengthType pr)) (everGiven ctx len (prLengthKey pr)))
            counted gs = foldr (\c -> addIneq (linVar len `linMinus` linVar c) . withinType c) gs (prCount pr)
            withinType v gs = case gs of
                Unreached -> Unreached
                Facts{}   -> setRange v (intersectRange (Map.findWithDefault unknownRange v (fInts gs)) (intersectRange (maybe unknownRange itCanHold (prCountType pr)) (everGiven ctx v (prCountKey pr)))) gs
        in counted $ case prElements pr of
            Just n  -> setRange len (intersectRange holds (Range Nothing (Just n))) fs'
            Nothing -> setNewPointer (prBuffer pr) (prBuffer pr <> "#") (maybe Size Strided (prStride pr) (linVar len)) (setRange len holds fs')

-- | Return the global field range ('envFieldRanges') for a length or count
-- field when the struct is in 'envFollowed'. Skip freshly allocated structs
-- still under initialisation ('fcFresh').
everGiven :: FunctionCtx Text -> Text -> Maybe (Text, Text) -> Range
everGiven ctx n key = case key of
    Just k@(st, _) | Set.member st (envFollowed env), not filling -> Map.findWithDefault unknownRange k (envFieldRanges env)
    _ -> unknownRange
  where
    env = fcEnv ctx
    filling = maybe True ((`Map.member` fcFresh ctx) . pathRoot . piPath) (Map.lookup n (fcPaths ctx))

-- | Candidate symbolic sizes (paired length fields) for preserving a pointer's
-- size across control-flow joins.
sizeHints :: FunctionCtx Text -> Text -> [Lin]
sizeHints ctx p = [ linVar (prLength pr) | pr <- fcPairs ctx, prBuffer pr == p, isNothing (prElements pr) ]

-- | Paths reachable from an argument expression, tagged with @True@ when taken
-- by address (or through an 'fcAliases' pointer) and @False@ otherwise.
pointsInto :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Path, Bool)]
pointsInto ctx (Fix node) = case node of
    ParenExpr e                -> pointsInto ctx e
    CastExpr _ e               -> pointsInto ctx e
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> pointsInto ctx a ++ pointsInto ctx b
    TernaryExpr _ a b          -> pointsInto ctx a ++ pointsInto ctx b
    UnaryExpr C.UopAddress x   -> [ (canonical ctx p, True) | Just p <- [pathOf x] ]
    -- An alias pointer represents the address of the target path.
    VarExpr (L _ _ v) | Just place <- Map.lookup v (fcAliases ctx) -> [(place, True)]
    _                          -> [ (canonical ctx p, False) | Just p <- [pathOf (Fix node)] ]

type Call = (C.Node (Lexeme Text), [C.Node (Lexeme Text)])

-- | Return function calls in statement subexpressions. Ignore CFG assumes and
-- @assert@.
callsIn :: [C.Node (Lexeme Text)] -> [Call]
callsIn exprs = [ (f, args) | Fix (FunctionCall f args) <- exprs, not (isAssume f) ]

-- | Tracked paths reachable by any call in the list (through pointer/address
-- arguments or escaped root variables).
callsReach :: FunctionCtx Text -> [Call] -> [Text]
callsReach ctx = nub . concatMap (callReach ctx)

-- | Whether @v@ is a local/parameter of this function that no callee can
-- modify.
unchangeable :: FunctionCtx Text -> Text -> Bool
unchangeable ctx v = Map.member v (fcTypes ctx) && not (reachedVar ctx v)

-- | Whether external code can reach @v@: either @v@ is in 'fcEscaped' or it is
-- an array parameter (which decays to a caller-supplied pointer).
reachedVar :: FunctionCtx Text -> Text -> Bool
reachedVar ctx v = Set.member v (fcEscaped ctx)
    || Set.member v (fcParams ctx) && maybe False (not . null . ctDims . resolveType (fcEnv ctx)) (Map.lookup v (fcTypes ctx))

-- | Return paths that the given 'Effects' may modify.
changedBy :: FunctionCtx Text -> Effects -> [Text]
changedBy ctx effects = [ n | (n, info) <- Map.toList (fcPaths ctx), mayChange (fcSummaries ctx) effects (piFoot info) ]

-- | Return paths that a single call can modify.
callReach :: FunctionCtx Text -> Call -> [Text]
callReach ctx (_, args) = nub $ ixEscaped (fcIndex ctx) ++
    [ n
    | (p, address) <- concatMap (pointsInto ctx) args
    , (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx))
    , if address then q `isPartOf` p else q `isThrough` p
    ]

-- | Pair members directly pointed to by a call argument (via @&member@ or a
-- pointer dereferencing to the member), which the call may overwrite.
writtenThrough :: FunctionCtx Text -> [Call] -> [Text]
writtenThrough ctx calls =
    [ n
    | (_, args) <- calls
    , (p, address) <- concatMap (pointsInto ctx) args
    , Just n <- [placeName ctx (if address then p else p { pathSteps = pathSteps p ++ [Deref] })]
    , isPairMember ctx n
    ]

-- | Whether a callee is a synthetic CFG branch assumption or @assert@.
isAssume :: C.Node (Lexeme Text) -> Bool
isAssume (Fix (VarExpr (L _ _ f))) = "__tokstyle_" `T.isPrefixOf` f || f == "assert"
isAssume _                         = False

------------------------------------------------------------------------------
-- Transfer
------------------------------------------------------------------------------

-- | Statement transfer function used both during fixpoint iteration and during
-- checking so both observe identical facts.
stepFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
stepFacts ctx facts stmt = divided ctx (slotGiven ctx facts stmt (elementsGiven ctx facts stmt (heldGiven ctx stmt (transferStmt ctx facts stmt))))

-- | Ghost variable recording the table index used to initialize a local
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

transferStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
transferStmt ctx facts stmt = transferOne ctx (keptPlaces ctx stmt) (countedDown ctx facts stmt) stmt

-- | Before decrementing an object-count field in 'envLive', assume the count
-- is non-zero (since the object being released is still counted).
countedDown :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
countedDown ctx facts = \case
    Fix (ExprStmt (Fix (UnaryExpr C.UopDecr x)))
        | Just k <- fieldKey ctx (unParen x), Set.member k (envLive (fcEnv ctx)) ->
            narrow ctx True (Fix (BinaryExpr x C.BopNe (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))))) facts
    _ -> facts

-- | Detect integer fields that track live objects created by one function and
-- released by another:
--
-- @
-- T *make(H *h) { ... ++h->count; return t; }
-- void drop(H *h, T *t) {
--     if (t == nullptr || t->gone) { return; }
--     --h->count; ...
-- }
-- @
--
-- The count field must never be assigned or address-taken, and must be
-- incremented once (in @make@) and decremented once (in @drop@). @make@ must
-- return @nullptr@ when the count reaches a constant bound it tests first,
-- one the count's type can hold (so the count can't wrap round to 0), and
-- increment right before returning a
-- freshly allocated, immutable local, returning @nullptr@ on all other paths.
-- @drop@ must return early when the object's flag is set (one of the terms of
-- an @||@ guard tests the flag itself), and every later way out must set the
-- flag to @true@ before returning, or else fall through to pass the object to
-- its final call. The flag is only ever set to @true@, and only in @drop@.
-- Neither the flag's struct nor the count's struct, nor a struct holding
-- either by value, is ever written whole (assigned, or written as bytes by a
-- call), which would reset either. Under these conditions
-- the count equals live objects, assuming each released object belongs to the
-- same holder (left to lifetime checking).
countedFields :: [Function] -> [Counted]
countedFields fns =
    [ Counted k (fnName up) (fnName down) at (Map.findWithDefault "" k structs)
    | (k, [(up, C.UopIncr)], [(down, C.UopDecr)]) <- [ (k, ups, downs) | (k, uses) <- Map.toList byField, let ups = filter ((== C.UopIncr) . snd) uses, let downs = filter ((/= C.UopIncr) . snd) uses, all ((`elem` [C.UopIncr, C.UopDecr]) . snd) uses ]
    , Set.notMember k stored
    , fnDirect up, fnDirect down
    , made k up
    , Just (flag, at) <- [dropped k down]
    , and [ fnName fn == fnName down && op == C.AopEq && isTrue rhs | (fn, lhs, op, rhs) <- stores, fieldKey (fnCtx fn) (unParen lhs) == Just flag ]
    , Set.notMember (fst k) wholes, Set.notMember (fst flag) wholes
    ]
  where
    -- Struct type for the counted objects from the creator return type.
    structs = Map.fromList
        [ (k, ctName t)
        | fn <- fns
        , Fix (ExprStmt (Fix (UnaryExpr C.UopIncr x))) <- body fn
        , Just k <- [fieldKey (fnCtx fn) (unParen x)]
        , Just sig <- [Map.lookup (fnName fn) (envFunctions (fcEnv (fnCtx fn)))]
        , let t = resolveType (fcEnv (fnCtx fn)) (sigReturn sig)
        ]
    byField = Map.fromListWith (flip (++))
        [ (k, [(fn, o)])
        | fn <- fns
        , Fix (UnaryExpr o x) <- subnodes (fnDefn fn)
        , o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
        , Just k <- [fieldKey (fnCtx fn) (unParen x)]
        ]
    stores = [ (fn, lhs, op, rhs) | fn <- fns, Fix (AssignExpr lhs op rhs) <- subnodes (fnDefn fn) ]
    stored = Set.fromList [ k | (fn, lhs, _, _) <- stores, Just k <- [fieldKey (fnCtx fn) (unParen lhs)] ]
    -- Get the structs a write can reset whole. A struct assignment does it,
    -- and so do bytes ('rawStructs') and a library function writing through a
    -- pointer to one. Zeros count: they reset a count. A struct inside one of
    -- these is reset too.
    wholes = case fns of
        fn : _ -> structsWithin (fcEnv (fnCtx fn))
            (Set.fromList (assigned ++ written) <> rawStructs (fcSummaries (fnCtx fn)))
        []     -> Set.empty
    assigned = [ ctName t | (fn, lhs, _, _) <- stores, Just t <- [structValue fn lhs] ]
    written =
        [ ctName t
        | fn <- fns
        , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnDefn fn)
        , Just ks <- [Platform.bytesWrittenThrough f]
        , (j, arg) <- zip [0 ..] args, j `elem` ks
        , Just p <- [exprType (fnCtx fn) (uncast arg)]
        , let t = resolveType (fcEnv (fnCtx fn)) p
        , (ctPointers t == 1 && null (ctDims t)) || (ctPointers t == 0 && not (null (ctDims t)))
        ]
    structValue fn e = do
        t <- resolveType (fcEnv (fnCtx fn)) <$> exprType (fnCtx fn) (unParen e)
        if ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (fcEnv (fnCtx fn))) then Just t else Nothing
    isTrue e = case unFix (unParen e) of
        LiteralExpr C.Bool (L _ _ "true") -> True
        _                                 -> False
    body fn = case unFix (fnDefn fn) of
        FunctionDefn _ _ (Fix (CompoundStmt stmts)) -> stmts
        _                                           -> []
    counts k fn o = \case
        Fix (ExprStmt (Fix (UnaryExpr o' x))) -> o' == o && fieldKey (fnCtx fn) (unParen x) == Just k
        _                                     -> False
    made k fn = case break (counts k fn C.UopIncr) (body fn) of
        (before, _ : [Fix (Return (Just (Fix (VarExpr (L _ _ v)))))]) ->
            Set.notMember v (assignedVars (fnDefn fn))
            && [ () | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') _)) (Just e)) <- before, v' == v, allocates fn e ] == [()]
            && and [ isNullptr e | Fix (Return (Just e)) <- concatMap subnodes before ]
            && any (guardsCount k fn) before
        _ -> False
    -- Match @if (h->count >= N) { return nullptr; }@ (or @>@ or mirrored @<=@
    -- and @<@) to stop the increment from wrapping round.
    guardsCount k fn = \case
        Fix (IfStmt cond (Fix (CompoundStmt [Fix (Return (Just e))])) Nothing) | isNullptr e ->
            case unFix (unParen cond) of
                BinaryExpr a op b
                    | op `elem` [C.BopGe, C.BopGt], isCount a -> fits (op == C.BopGt) b
                    | op `elem` [C.BopLe, C.BopLt], isCount b -> fits (op == C.BopLt) a
                _ -> False
        _ -> False
      where
        env = fcEnv (fnCtx fn)
        isCount x = fieldKey (fnCtx fn) (unParen x) == Just k
        -- Check the bound fits the type of the count. After the test, the
        -- count is at most the bound, or one more with @>@.
        fits strict n = case (rHigh (envConstRange env n), top) of
            (Just bound, Just most) -> bound + (if strict then 1 else 0) <= most
            _                       -> False
        top = Map.lookup (fst k) (envStructs env) >>= Map.lookup (snd k) >>= integerType env >>= rHigh . itHolds
    allocates fn e = isFreshAlloc (fcEnv (fnCtx fn)) e
    -- Extract the object's released-flag field and parameter index when @fn@
    -- matches the destructor pattern.
    dropped k fn = case break (counts k fn C.UopDecr) (body fn) of
        (before, _ : after@(_ : _)) -> listToMaybe
            [ (flag, at)
            | Fix (IfStmt cond (Fix (CompoundStmt [Fix (Return Nothing)])) Nothing) <- before
            , e@(Fix (PointerAccess (Fix (VarExpr (L _ _ t))) _)) <- disjuncts cond
            , t `elem` fnArgs fn, Set.notMember t (assignedVars (fnDefn fn))
            , Just flag <- [fieldKey (fnCtx fn) e]
            , let flagged = [ block | Fix (IfStmt _ (Fix (CompoundStmt block@(_ : _))) Nothing) <- after, setsFlag flag block ]
            , not (null flagged)
            , length [ () | Fix Return{} <- concatMap subnodes after ] == length flagged
            , Fix (ExprStmt (Fix (FunctionCall _ args))) <- [last after]
            , t `elem` [ a | Fix (VarExpr (L _ _ a)) <- map stripped args ]
            , (at, t') <- zip [0 ..] (fnArgs fn), t' == t
            ]
        _ -> Nothing
      where
        -- A block that sets the flag and returns without any other exit.
        setsFlag flag block =
            returns (last block)
            && length [ () | Fix Return{} <- concatMap subnodes block ] == 1
            && or [ fieldKey (fnCtx fn) (unParen lhs) == Just flag && isTrue rhs
                  | Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) <- block ]
    -- The terms of an @||@ chain, each with parentheses removed.
    disjuncts e = case unFix (unParen e) of
        BinaryExpr a C.BopOr b -> disjuncts a ++ disjuncts b
        _                      -> [unParen e]
    returns = \case
        Fix (Return _) -> True
        _              -> False

-- | Strip outer parentheses and casts from an expression.
uncast :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
uncast = snd . uncastWith

-- | Strip enclosing parentheses and casts, returning intermediate cast target
-- types from innermost (closest to the expression) to outermost.
uncastWith :: C.Node (Lexeme Text) -> ([CType], C.Node (Lexeme Text))
uncastWith e = case unFix e of
    ParenExpr x  -> uncastWith x
    CastExpr ty x -> let (cs, inner) = uncastWith x in (cs ++ [typeOfDecl ty], inner)
    _            -> ([], e)

-- | Apply call-result bounds ('envAtMost' and 'envAtLeast') to a local
-- initialized by a call and tested immediately afterward, once the test
-- establishes the local is non-negative (negative results indicate failure).
-- Referenced arguments must depend only on constants and unescaped local
-- variables so the call cannot have modified them.
testedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Facts -> Facts
testedCall _ _ Unreached = Unreached
testedCall ctx cond facts = case getLexeme cond >>= \(L pos _ _) -> Map.lookup pos (fcCallTests ctx) of
    Just (v, f, args, casts) | lowerLinAtLeast facts 0 (linVar v) -> resultBounds ctx (const True) v f args casts facts
    _ -> facts

-- | Apply 'resultBounds' to an immutable call-result local at a @return@ site,
-- assuming the result is non-negative (callers of this helper exclude negative
-- failure returns). Restricted to unmodified parameter arguments.
returnedCall :: FunctionCtx Text -> Text -> Facts -> Facts
returnedCall _ _ Unreached = Unreached
returnedCall ctx v facts = case Map.lookup v (fcCallVars ctx) of
    Just (f, args, casts) | not (upperLinAtMost facts (-1) (linVar v)) ->
        resultBounds ctx (`elem` fcArgs ctx) v f args casts (addIneq (linVar v) facts)
    _ -> facts

-- | Add 'envAtMost' and 'envAtLeast' inequalities for a non-negative local @v@
-- holding the result of @f(args)@, for arguments built only from constants and
-- non-escaped local variables satisfying @steady@.
resultBounds :: FunctionCtx Text -> (Text -> Bool) -> Text -> Text -> [C.Node (Lexeme Text)] -> [CType] -> Facts -> Facts
resultBounds ctx steady v f args casts facts
    | Map.notMember f (fcTypes ctx), Set.notMember v (fcEscaped ctx)
    , Just sig <- Map.lookup f (envFunctions env)
    , Just vt <- Map.lookup v (fcTypes ctx) >>= integerType env
    , let rt = integerType env (sigReturn sig)
          callRange = Map.findWithDefault (maybe unknownRange itCanHold rt) f (envIntReturns env)
          preserves = \case
              (cur, ct : rest) -> maybe False (\it -> keepsValue cur (Just it) callRange && preserves (Just it, rest)) (integerType env ct)
              (cur, [])        -> keepsValue cur (Just vt) callRange
    , preserves (rt, casts) =
        foldl' (flip addIneq) facts $
            [ (u `linPlus` linConstant d) `linMinus` linVar v
            | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMost env))
            , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
            , own arg
            , u <- upperForms facts (convertValue ctx facts (integerType env (paramType param)) (intValue ctx facts arg))
            ] ++
            [ linVar v `linMinus` (l `linPlus` linConstant d)
            | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtLeast env))
            , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
            , own arg
            , Just l <- [exactForm (convertValue ctx facts (integerType env (paramType param)) (intValue ctx facts arg))]
            ]
    | otherwise = facts
  where
    env = fcEnv ctx
    own arg = and
        [ case x of
            VarExpr (L _ _ w) -> Map.member w (envConstants env) || (Map.member w (fcTypes ctx) && Set.notMember w (fcEscaped ctx) && not (Map.member w (envGlobals env)) && steady w)
            LiteralExpr{}     -> True
            BinaryExpr{}      -> True
            ParenExpr{}       -> True
            CastExpr{}        -> True
            SizeofType{}      -> True
            _                 -> False
        | Fix x <- subnodes arg ]

-- | Ghost variable for a struct allocation byte count ('roomFor'), storing the
-- trailing array element count evaluated at the variable's declaration.
roomVar :: Text -> Text
roomVar v = v <> "#room"

-- | Match a byte-size expression for a struct ending in a 1-element array
-- @E field[1]@: returns @(structName, fieldName, countExpr, extra)@ where
-- @sizeof(T) + (n - 1) * sizeof(E)@ yields @(T, field, n, 0)@ and
-- @sizeof(T) + n * sizeof(E)@ yields @(T, field, n, 1)@.
roomFor :: Env -> C.Node (Lexeme Text) -> Maybe (Text, Text, C.Node (Lexeme Text), Integer)
roomFor env e = case unFix (unParen e) of
    BinaryExpr a C.BopPlus b -> go a b <|> go b a
    _                        -> Nothing
  where
    go whole more = do
        Fix (SizeofType t) <- Just (unParen whole)
        let st = resolveType env (typeOfDecl t)
        guard (ctPointers st == 0 && null (ctDims st))
        f <- Map.lookup (ctName st) (envFieldOrder env) >>= listToMaybe . reverse
        ft <- resolveType env <$> (Map.lookup (ctName st) (envStructs env) >>= Map.lookup f)
        [Range (Just 1) (Just 1)] <- Just (ctDims ft)
        let isElement x = case unFix (unParen x) of
                SizeofType t' -> resolveType env (typeOfDecl t') == ft { ctDims = [] }
                _             -> False
        Fix (BinaryExpr x C.BopMul y) <- Just (unParen more)
        n <- if isElement y then Just x else if isElement x then Just y else Nothing
        return $ case unFix (unParen n) of
            BinaryExpr m C.BopMinus (Fix (LiteralExpr C.Int (L _ _ "1"))) -> (ctName st, f, m, 0)
            _                                                              -> (ctName st, f, n, 1)

-- | Return True if an AST node assigns, increments, decrements or addresses
-- @v@.
changesVar :: Text -> NodeF (Lexeme Text) (C.Node (Lexeme Text)) -> Bool
changesVar v = \case
    AssignExpr (Fix (VarExpr (L _ _ v'))) _ _ -> v' == v
    UnaryExpr o (Fix (VarExpr (L _ _ v'))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> v' == v
    _ -> False

-- | Apply a statement's effects while sparing places in @spared@ (places a
-- fallible call leaves unchanged on failure, which are forgotten on the
-- non-failure branch by 'settled').
transferOne :: FunctionCtx Text -> [Text] -> Facts -> C.Node (Lexeme Text) -> Facts
transferOne _ _ Unreached _ = Unreached
transferOne ctx spared facts stmt@(Fix node) = case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [cond])) ->
        testedCall ctx cond (narrow ctx True cond facts)
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_false"))) [cond])) ->
        testedCall ctx cond (narrow ctx False cond facts)
    -- Assume an @assert@ condition holds afterward; unprovable assertions are
    -- reported separately by 'assertFailures'.
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond])) ->
        narrow ctx True cond (transferStmt ctx facts (Fix (ExprStmt cond)))
    VLA _ (L _ _ name) size ->
        let facts' = changed
        in case lengthSize ctx facts' size of
            Just sz -> setNewPointer name (arrayOrigin name) sz facts'
            Nothing -> forgetVar name facts'
    VarDeclStmt d mInit -> case declType (fcEnv ctx) d of
        -- Preserve paths through a parameter copy ('fcParamCopies') instead of
        -- resetting them.
        Just (name, ty) -> roomy name mInit (zeroed (sized d name mInit (declare ctx name ty mInit ((if name `elem` fcParamCopies ctx then id else fresh name mInit) (forgetVar name changed)))))
        Nothing         -> changed
    _ -> changed
  where
    roomy name _ fs
        -- Snapshot the trailing-array element count at declaration.
        | Just (_, _, n, extra) <- Map.lookup name (fcRooms ctx) =
            case formOf ctx fs n of
                Just l  -> setIntLin (roomVar name) (l `linPlus` linConstant extra) (forgetInt (roomVar name) fs)
                Nothing -> forgetInt (roomVar name) fs
        | otherwise = fs
    -- Effect pipeline: call side effects -> assignments -> pointer/escaped
    -- stores -> out-parameter bindings and zero-initialization.
    exprs = statementExprs stmt
    calls = callsIn exprs
    effectsOf (f, args) = callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f args
    effects = foldMap effectsOf calls
    called = forgetTyped ctx (unspared (writtenThrough ctx calls)) (forgetPaths ctx (unspared (changedBy ctx effects)) marked)
    unspared = filter (`notElem` spared)
    marked = foldl' (\fs n -> setRange (sparedMark n) (exactly 1) fs) snapshotted spared
    -- Snapshot pre-call values of places in 'envMadeChanges' or @inOut@.
    snapshotted = foldl' (\fs n -> setIntLin (beforeVar n) (linVar n) (forgetInt (beforeVar n) fs)) facts
        ([ n
         | (f, args) <- calls
         , Just (name, _) <- [signatureOf ctx f]
         , (pl, _, _, _) <- Map.findWithDefault [] name (envMadeChanges (fcEnv ctx))
         , Just n <- [argPlace ctx args pl]
         ] ++ inOut)
    -- In-out length fields of OS structs passed to undeclared functions, which
    -- are guaranteed not to increase ('Libraries.inOutLengths').
    inOut =
        [ n
        | (Fix (VarExpr (L _ _ f)), args) <- calls
        , Map.notMember f (envFunctions (fcEnv ctx))
        , (k, arg) <- zip [0 ..] args
        , Just t <- [resolveType (fcEnv ctx) <$> exprType ctx arg]
        , ctPointers t == 1, null (ctDims t)
        , Just field <- [Map.lookup (ctName t) Libraries.inOutLengths]
        , Just n <- [lengthIn args k arg field]
        ]
    -- Resolve @&s@ to @s.field@ so the path stays valid if fields change.
    lengthIn args k arg field = case arg of
        Fix (UnaryExpr C.UopAddress x) -> do
            p <- canonical ctx <$> pathOf x
            placeName ctx p { pathSteps = pathSteps p ++ [Field field] }
        _ -> argPlace ctx args (ParamPlace k [Deref, Field field])
    givenNoMore fs = foldl' (flip addIneq) fs (concat [ [linVar (beforeVar n) `linMinus` linVar n, linVar n] | n <- inOut ])
    -- Apply postcondition 'envLeaves' ranges and 'envLeavesSums' bounds.
    leftBy fs = case statementCall of
        Just (fe, f, args) ->
            let libLeaves =
                    [ (ParamPlace k [Deref, Field fld], Range (Just lo) Nothing)
                    | Map.notMember f (envFunctions (fcEnv ctx))
                    , (k, fld, lo) <- Map.findWithDefault [] f Libraries.outFieldAtLeast
                    ]
                ranged = foldl' (leaveAt args) fs (Map.toList (Map.findWithDefault Map.empty f (envLeaves (fcEnv ctx))) ++ libLeaves)
            in foldl' (leftSum fe f args) ranged (Map.findWithDefault [] f (envLeavesSums (fcEnv ctx)))
        Nothing -> fs
    statementCall = case unFix stmt of
        ExprStmt e             -> callOf e
        VarDeclStmt _ (Just e) -> callOf e
        -- Bare condition expression from a branch.
        _                      -> callOf stmt
    callOf (Fix e) = case e of
        ParenExpr x                                    -> callOf x
        CastExpr _ x                                   -> callOf x
        UnaryExpr C.UopNot x                           -> callOf x
        AssignExpr _ C.AopEq x                         -> callOf x
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> Just (fe, f, args)
        _                                              -> Nothing
    -- Instantiate a postcondition linear inequality in caller terms.
    leftSum fe f args fs (g, b) = fromMaybe fs $ do
        sig <- Map.lookup f (envFunctions (fcEnv ctx))
        l <- madeSum ctx fe sig args fs g
        return (addIneq (l `linMinus` linConstant b) fs)
    leaveAt args fs (ParamPlace k steps, r) = fromMaybe fs $ do
        steps' <- argSteps (\j -> case drop j args of
                                    Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
                                    _ -> Nothing) steps
        path <- case drop k args of
            Fix (VarExpr (L _ _ v)) : _ | unchangeable ctx v -> Just (Path v steps')
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) : _ | Deref : rest <- steps' -> Just (Path v rest)
            -- Also handle @&path@ arguments for paths with steps.
            Fix (UnaryExpr C.UopAddress x) : _ | Deref : rest <- steps', Just p <- canonical ctx <$> pathOf x -> Just p { pathSteps = pathSteps p ++ rest }
            _ -> Nothing
        name <- placeName ctx path
        return (setRange name (intersectRange r (placeRange ctx name fs)) fs)
    -- Apply call postconditions after forgetting address-taken locations, then
    -- process statement assignments.
    assigned = assignments ctx (leftBy (givenNoMore (givenBack ctx facts calls exprs (addressTaken ctx spared [ (call, effectsOf call) | call <- calls ] taken called)))) stmt
    -- Initializing an alias pointer ('fcAliases') with @&place@ does not cause
    -- that place to escape.
    taken = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _ | Map.member v (fcAliases ctx) -> []
        _ -> exprs
    stored = forgetTyped ctx
        (nubOrd ([ v | not (null calls), v <- Set.toList (fcEscaped ctx), mayChange (fcSummaries ctx) effects (footprint (fcEnv ctx) (fcTypes ctx) (reachedVar ctx) (Path v [])) ]
                 ++ filter (storedTo ctx exprs) (Set.toList (fcEscaped ctx))))
        assigned
    changed = assignedZeros (givenOut ctx spared calls stored)
    -- Initialize tracked integer fields to 0 for freshly zeroed allocations
    -- ('envZeroed').
    zeroed fs = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs) | fromZeroed rhs -> zeros v fs
        _ -> fs
    assignedZeros fs = case unFix stmt of
        ExprStmt (Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq rhs)) | fromZeroed rhs -> zeros v fs
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) | zeroConstant rhs, Just p <- pathOf lhs -> zerosIn (canonical ctx p) fs
        _ -> fs
    zeroConstant (Fix e) = case e of
        ParenExpr x       -> zeroConstant x
        VarExpr (L _ _ c) -> Set.member c (envZeroConsts (fcEnv ctx))
        _                 -> False
    -- Set all non-pointer-dereferenced tracked integer fields within @p@ to 0.
    zerosIn p fs = foldl' (\acc n -> setRange n (exactly 0) acc) fs
        [ n
        | (n, info) <- Map.toList (fcPaths ctx)
        , let q = piPath info
        , q `isPartOf` p
        , Deref `notElem` drop (length (pathSteps p)) (pathSteps q)
        , isJust (piType info >>= integerType (fcEnv ctx))
        ]
    fromZeroed (Fix e) = case e of
        ParenExpr x -> fromZeroed x
        CastExpr _ x -> fromZeroed x
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Set.member f (envZeroed (fcEnv ctx))
        _ -> False
    zeros v fs = foldl' (\acc n -> setRange n (exactly 0) acc) fs
        [ n
        | (n, info) <- Map.toList (fcPaths ctx)
        , Path root (Deref : rest) <- [piPath info]
        , root == v
        , Deref `notElem` rest
        , isJust (piType info >>= integerType (fcEnv ctx))
        ]
    -- Record a symbolic array size for a non-constant linear dimension (e.g.
    -- with symbolic @sizeof@). For an initialised 1D array, record a
    -- per-declaration origin and exact length so same-named arrays in distinct
    -- blocks retain separate lengths and 'fcSentinels' entries.
    sized (Fix (VarDecl _ _ (Fix (DeclSpecArray _ (Just dim)) : _))) name _ fs
        | Just l <- formOf ctx fs dim, not (Map.null (linVars l)) = setNewPointer name (arrayOrigin name) (Size l) fs
    sized d@(Fix (VarDecl _ _ [Fix (DeclSpecArray _ mDim)])) name (Just (Fix (InitialiserList xs))) fs
        | let origin = newOrigin name d
        , Map.member origin (fcSentinels ctx) || isNothing mDim
        , Just sz <- case mDim of
            Nothing -> Just (elements (toInteger (length xs)))
            Just dim -> case rangeOf ctx noFacts dim of
                Range (Just lo) (Just hi) | lo == hi -> Just (elements lo)
                _                                    -> Nothing
        = setNewPointer name origin sz fs
    sized _ _ _ fs = fs
    -- Reset paths rooted at a newly declared variable. Trust buffer/length
    -- pairs unless initialized with a non-zero initializer list (which may not
    -- yet establish the pair invariant).
    fresh name mInit fs =
        let ps = pathsWith ctx name
        in if maybe True given mInit
           then forgetPaths ctx ps fs
           else forgetPlaces (ps ++ concat [ [prBuffer pr, prLength pr] | pr <- pairsTouching ctx ps ]) fs
    given (Fix (InitialiserList es)) = all zeroInitialiser es
    given _                          = True

-- | Whether any indirect write or increment/decrement in @exprs@ may alias and
-- modify the address-taken variable @v@ (ignoring self-assignments @*p = v@).
storedTo :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Text -> Bool
storedTo ctx exprs v = any writes exprs
  where
    env = fcEnv ctx
    varType = resolveType env <$> Map.lookup v (fcTypes ctx)
    writes (Fix node) = case node of
        AssignExpr (Fix VarExpr{}) _ _ -> False
        AssignExpr lhs op rhs          -> mayAlias lhs && not (op == C.AopEq && isItself rhs)
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case x of
            Fix VarExpr{} -> False
            _             -> mayAlias x
        _ -> False
    isItself (Fix e) = case e of
        ParenExpr x       -> isItself x
        VarExpr (L _ _ w) -> w == v
        _                 -> False
    mayAlias lhs
        | maybe False (not . null . ctDims) varType = False
        | otherwise = case storeAt (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) lhs of
            Just eff | mayChange (fcSummaries ctx) eff foot -> True
            Nothing  -> True
            _ -> case (resolveType env <$> exprType ctx lhs, varType) of
                (Just t, Just u)
                    | isDeref lhs, Just a <- integerType env t, Just b <- integerType env u
                    , itRank a == itRank b && itFamily a == itFamily b -> True
                _ -> False
      where
        foot = maybe [LSomewhere] (\u -> [LVar v (typeKey env u)]) varType
        isDeref (Fix n) = case n of
            UnaryExpr C.UopDeref _ -> True
            ArrayAccess b _        -> maybe True (null . ctDims . resolveType env) (exprType ctx b)
            ParenExpr x            -> isDeref x
            _                      -> False

-- | Convert an integer length expression to a buffer 'Size' (symbolic form if
-- known, otherwise its numeric lower bound).
lengthSize :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
lengthSize ctx facts e = case formOf ctx facts e of
    Just l  -> Just (Size l)
    Nothing -> elements <$> rLow (rangeOf ctx facts e)

-- | Invalidate paths addressed in a statement. Use callee effect summaries when
-- a struct address only passes to calls with known footprints.
addressTaken :: FunctionCtx Text -> [Text] -> [(Call, Effects)] -> [C.Node (Lexeme Text)] -> Facts -> Facts
addressTaken ctx spared calls exprs facts = foldl' forget facts
    [ p | Fix (UnaryExpr C.UopAddress x) <- exprs, Just p <- [canonical ctx <$> pathOf x], maybe True (`notElem` spared) (placeName ctx p) ]
  where
    forget fs p = case placeName ctx p of
        _ | Just effects <- passedEffects p ->
            forgetPaths ctx [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p
                                , any (\e -> mayChange (fcSummaries ctx) e (through p q)) effects ] fs
        Just v | null (pathSteps p) -> forgetPaths ctx (pathsWith ctx v) (forgetTyped ctx [v] fs)
        Just v -> forgetPlaces [v] (forgetPaths ctx [ n | n <- partsOf p, n /= v ] fs)
        Nothing -> forgetPaths ctx (partsOf p) fs
    partsOf p = [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p ]
    -- Return call effects when a struct address only passes to calls with
    -- precise ('Only') summaries. We then invalidate only fields those calls
    -- may write.
    passedEffects p = do
        guard (null (pathSteps p))
        t <- resolveType (fcEnv ctx) <$> Map.lookup (pathRoot p) (fcTypes ctx)
        guard (ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (fcEnv ctx)))
        let effects = [ e | ((_, args), e) <- calls, Fix (UnaryExpr C.UopAddress x) <- args, (canonical ctx <$> pathOf x) == Just p ]
            every = [ () | Fix (UnaryExpr C.UopAddress x) <- exprs, (canonical ctx <$> pathOf x) == Just p ]
        guard (length effects == length every && all (\case Only _ -> True; _ -> False) effects)
        return effects
    -- Footprint of a sub-path as seen through a pointer parameter to @p@.
    through p q = footprint (fcEnv ctx) (Map.insert given (pointerTo p) (fcTypes ctx)) (reachedVar ctx) (Path given (Deref : pathSteps q))
    pointerTo p = maybe (CType "void" 1 []) (\t -> t { ctPointers = ctPointers t + 1 }) (Map.lookup (pathRoot p) (fcTypes ctx))
    given = "#given"

-- | Link paired buffer/length out-parameters populated by calls.
givenOut :: FunctionCtx Text -> [Text] -> [Call] -> Facts -> Facts
givenOut ctx spared calls facts = foldl' give facts
    [ (buf, len)
    | (f, args) <- calls
    , Just (_, sig) <- [signatureOf ctx f]
    , (i, Just param) <- zip [0 :: Int ..] (sigParams sig)
    , Just j <- [paramOutLength param]
    , Just buf <- [lookup i (zip [0 ..] args) >>= outTarget ctx]
    , Just len <- [lookup j (zip [0 ..] args) >>= outTarget ctx]
    , buf `notElem` spared, len `notElem` spared
    ]
  where
    give fs (buf, len) = setNewPointer buf (buf <> "#out") (Size (linVar len)) (forgetPlaces [buf, len] fs)

-- | Tracked place written through an out-parameter argument (@&x@ or @*p@).
outTarget :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
outTarget ctx arg = case unFix arg of
    ParenExpr x              -> outTarget ctx x
    UnaryExpr C.UopAddress x -> placeOf ctx x
    _                        -> pathOf arg >>= \p -> placeName ctx p { pathSteps = pathSteps p ++ [Deref] }

-- | Reset an integer variable to the full C type range.
typeRanged :: FunctionCtx Text -> Text -> Facts -> Facts
typeRanged ctx v facts = case Map.lookup v (fcTypes ctx) >>= integerType (fcEnv ctx) of
    Just t  -> setRange v (itCanHold t) facts
    Nothing -> facts

declare :: FunctionCtx Text -> Text -> CType -> Maybe (C.Node (Lexeme Text)) -> Facts -> Facts
declare ctx name ty mInit facts = case mInit of
    Nothing -> facts
    Just e
        | isPointerType ty && null (ctDims ty) -> assignPointer ctx name e facts
        | isIntegerType (fcEnv ctx) ty -> setInt ctx name ty e facts
        | otherwise -> facts

-- | Update pointer facts for @p = e@: preserve the buffer origin/offset when
-- @e@ has a known cursor, otherwise assign a fresh origin with @e@'s size.
assignPointer :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts
assignPointer ctx p e facts0 = nonNullGiven ctx p e facts0 $ case cursorOf ctx facts e of
    _ | maybe False (\t -> seenAnew ctx t e) (Map.lookup p (fcTypes ctx)) -> forgetVar p facts
    Just (o, off, base) -> setPointer p o off base facts
    Nothing -> case sizeOf ctx facts e of
        Just sz -> setNewPointer p (newOrigin p e) sz facts
        Nothing -> forgetVar p facts
  where
    facts = forgetInt (nullVar p) facts0

-- | Record conditional postconditions ('envNonNull' and 'envMadeSums') when
-- pointer @p@ receives a call's return value. Introduces a 0/1 indicator
-- @z = 'nullVar' p@ (1 when @p@ is null) and encodes each guarantee using a
-- big-M relaxation that activates once @p@ is proved non-null. For indirect
-- calls, takes the guarantees common to every possible callee.
nonNullGiven :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
nonNullGiven ctx p e before after = case unParen e of
    Fix (CastExpr _ x) -> nonNullGiven ctx p x before after
    Fix (FunctionCall fe args)
        | gs@(_ : _) <- calleesOf ctx fe
        , Just (sig : _) <- traverse (`Map.lookup` envFunctions env) gs ->
            let z = nullVar p
                ranges = maybe Map.empty (foldl1 (Map.intersectionWith hull)) (traverse (`Map.lookup` envNonNull env) gs)
                -- Linear bounds common to all possible callees, using the
                -- weakest (minimum) lower bound across callees.
                sums = Map.toList $ foldl1 (Map.intersectionWith min)
                    [ Map.fromListWith max (Map.findWithDefault [] g (envMadeSums env)) | g <- gs ]
                -- Encode @s >= b@ when @z == 0@ as @s - b + m * z >= 0@, where
                -- @m@ is the maximum possible shortfall.
                made =
                    [ Lin (Map.insert z m vars) (c - b)
                    | (g, b) <- sums
                    , Just l@(Lin vars c) <- [madeSum ctx fe sig args after g]
                    , not (Map.member z vars)
                    , Just lo <- [lowerLin (typedFacts ctx after l) l]
                    , let m = b - lo
                    , m > 0
                    ]
                bounds =
                    [ ineq
                    | (k, r) <- Map.toList ranges
                    , Just arg <- [lookup k (zip [0 ..] args)]
                    , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
                    , let iv = intValue ctx before arg
                    , keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv)
                    , Just (Lin vars c) <- [exactForm iv]
                    , [(v, 1)] <- [Map.toList vars]
                    , Just t <- [Map.lookup v (fcTypes ctx) >>= integerType env]
                    , Range (Just tlo) (Just thi) <- [itCanHold t]
                    , let m = thi - tlo
                    , ineq <- [ Lin (Map.fromList [(v, 1), (z, m)]) (c - lo) | Just lo <- [rLow r] ]
                           ++ [ Lin (Map.fromList [(v, -1), (z, m)]) (hi - c) | Just hi <- [rHigh r] ]
                    ]
            in if null (bounds ++ made) then after else foldl' (flip addIneq) (setRange z (Range (Just 0) (Just 1)) after) (bounds ++ made)
    _ -> after
  where
    env = fcEnv ctx

-- | Instantiate a callee linear expression ('envMadeSums') in the caller's
-- variables and tracked paths, succeeding only when every referenced variable
-- or path is unmodified by the call.
madeSum :: FunctionCtx Text -> C.Node (Lexeme Text) -> Signature -> [C.Node (Lexeme Text)] -> Facts -> Map ParamPlace Integer -> Maybe Lin
madeSum ctx fe sig args fs g = foldl' linPlus (linConstant 0) <$> traverse (madeTerm ctx untouched sig args fs) (Map.toList g)
  where
    changed = changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
    untouched w = if Map.member w (fcTypes ctx) then unchangeable ctx w else w `notElem` changed

-- | Instantiate one scaled term of a 'madeSum' expression.
madeTerm :: FunctionCtx Text -> (Text -> Bool) -> Signature -> [C.Node (Lexeme Text)] -> Facts -> (ParamPlace, Integer) -> Maybe Lin
madeTerm ctx untouched sig args fs (ParamPlace k steps, n) = do
    arg <- lookup k (zip [0 ..] args)
    linScale n <$> case steps of
        [] -> do
            Just param <- lookup k (zip [0 ..] (sigParams sig))
            let iv = intValue ctx fs arg
            guard (keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv))
            l <- exactForm iv
            l <$ guard (all untouched (Map.keys (linVars l)))
        _ -> case arg of
            Fix (VarExpr (L _ _ v)) | unchangeable ctx v -> do
                steps' <- argSteps fixedArg steps
                linVar <$> placeName ctx (Path v steps')
            -- Dereferencing @&v@ simplifies directly to @v@.
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) | Deref : rest <- steps -> do
                steps' <- argSteps fixedArg rest
                linVar <$> placeName ctx (Path v steps')
            _ -> Nothing
  where
    env = fcEnv ctx
    fixedArg j = case drop j args of
        Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
        _                                                -> Nothing

-- | Ghost variable summarizing the value range across all elements of local
-- array @a@.
elementVar :: Text -> Text
elementVar a = a <> "[*]"

-- | Find non-escaped 1D local integer arrays that only read or assign elements
-- with @=@ (never address-taken, incremented/decremented or compound-assigned)
-- without cyclic element-to-element dependencies (avoiding widening).
-- Uninitialised arrays and VLAs start without a summary range until the first
-- store (reads follow writes).
elementsIn :: Env -> Set.Set Text -> C.Node (Lexeme Text) -> Set.Set Text
elementsIn env escaped body = Set.filter (\a -> Set.notMember a (reach (Set.toList (deps a)) Set.empty)) candidates
  where
    nodes = subnodes body
    declared =
        [ a
        | Fix node <- nodes
        , (ty, a) <- case node of
            VarDeclStmt (Fix (VarDecl ty (L _ _ a) [_])) (Just (Fix InitialiserList{})) -> [(ty, a)]
            VarDeclStmt (Fix (VarDecl ty (L _ _ a) [_])) Nothing                       -> [(ty, a)]
            VLA ty (L _ _ a) _                                                        -> [(ty, a)]
            _                                                                         -> []
        , isJust (integerType env (resolveType env (typeOfDecl ty)))
        , Set.notMember a escaped ]
    count p = length (filter p nodes)
    plain a = count (\case Fix (VarExpr (L _ _ v)) -> v == a; _ -> False)
        == count (\case Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _) -> v == a; _ -> False)
        && count (\case Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _)) op _) -> v == a && op /= C.AopEq; _ -> False) == 0
        && count (\case Fix (UnaryExpr o (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _))) -> v == a && o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]; _ -> False) == 0
        && length ([ () | Fix (VarDecl _ (L _ _ v) _) <- nodes, v == a ] ++ [ () | Fix (VLA _ (L _ _ v) _) <- nodes, v == a ]) == 1
    candidates = Set.fromList (filter plain declared)
    deps a = Set.fromList
        [ b
        | Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _)) C.AopEq rhs) <- nodes, v == a
        , Fix (ArrayAccess (Fix (VarExpr (L _ _ b))) _) <- subnodes rhs, Set.member b candidates ]
    reach [] seen = seen
    reach (b : bs) seen
        | Set.member b seen = reach bs seen
        | otherwise = reach (Set.toList (deps b) ++ bs) (Set.insert b seen)

-- | Update summary element ranges ('elementVar') for tracked local arrays from
-- initializer lists (including 0 for omitted elements) or element assignments.
elementsGiven :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts -> Facts
elementsGiven ctx before stmt after
    | Set.null (fcElements ctx) = after
    | otherwise = case (unFix stmt, after) of
        (_, Unreached) -> Unreached
        (VarDeclStmt (Fix (VarDecl _ (L _ _ a) _)) (Just (Fix (InitialiserList es))), _) | Set.member a (fcElements ctx) ->
            setRange (elementVar a) (foldl' hull (exactly 0) (map (given a) es)) after
        _ -> foldl' store after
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
        foldl' (\fs (v, r) -> setRange v r fs) joined
            [ (v, r)
            | e <- Set.toList (fcElements ctx)
            , let v = elementVar e
            , Just r <- [case (Map.lookup v ia, Map.lookup v ib) of
                            (Just r, Nothing) -> Just r
                            (Nothing, Just r) -> Just r
                            _                 -> Nothing]
            ]
    _ -> joined

-- | Preserve tracked local array element ranges across widening (their values
-- come from expressions that are already widened, and cyclic arrays are
-- excluded by 'elementsIn').
keepElements :: FunctionCtx Text -> Facts -> Facts -> Facts
keepElements ctx new widened = case (new, widened) of
    (Facts{fInts = is}, Facts{}) ->
        foldl' (\fs a -> maybe fs (\r -> setRange (elementVar a) r fs) (Map.lookup (elementVar a) is)) widened (Set.toList (fcElements ctx))
    _ -> widened

-- | Match integer division @a / k@ of a non-negative non-constant linear
-- expression @a@ by a constant @k >= 1@, returning @(quotientVar, a, k)@
-- constrained by @k * q <= a <= k * q + k - 1@. 'divided' re-establishes these
-- constraints after each statement whenever they are invalidated.
divisionOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Integer)
divisionOf ctx facts e = case unFix e of
    BinaryExpr a C.BopDiv b
        | Range (Just k) (Just k') <- rangeOf ctx facts b, k == k', k >= 1
        , let ia = intValue ctx facts a
        , Just la <- exactForm ia
        , not (Map.null (linVars la))
        , maybe False (>= 0) (rLow (ivRange ia)) ->
            Just ("div#" <> showNodePlain e, la, k)
    _ -> Nothing

-- | Inequalities @a - k*q >= 0@ and @k*q + k - 1 - a >= 0@ defining
-- @q = a / k@.
divisionSums :: Text -> Lin -> Integer -> [Lin]
divisionSums q la k = [la `linMinus` linScale k (linVar q), linScale k (linVar q) `linPlus` linConstant (k - 1) `linMinus` la]

division :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Integer)
division _ Unreached _ = Nothing
division ctx facts e = do
    d@(q, la, k) <- divisionOf ctx facts e
    d <$ guard (all (\(Lin vars c) -> maybe False (>= negate c) (Map.lookup (mkCoeffs vars) (fIneqs facts))) (divisionSums q la k))

-- | Re-assert quotient constraints for each tracked division ('fcDivisions')
-- whenever they no longer hold.
divided :: FunctionCtx Text -> Facts -> Facts
divided ctx facts0 = foldl' one facts0 (fcDivisions ctx)
  where
    one Unreached _ = Unreached
    one facts e = case divisionOf ctx facts e of
        Just (q, la, k)
            | not (all (\(Lin vars c) -> maybe False (>= negate c) (Map.lookup (mkCoeffs vars) (fIneqs facts))) (divisionSums q la k)) ->
                let r = rangeArith C.BopDiv (rangeOfLin facts la) (exactly k)
                in foldl' (flip addIneq) (setRange q r (forgetVar q facts)) (divisionSums q la k)
        _ -> facts

-- | Fresh buffer origin name tagged with the source offset of expression @e@.
newOrigin :: Text -> C.Node (Lexeme Text) -> Text
newOrigin p e = p <> "#" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn e)

-- | Assign an integer expression @e@ to variable @v@ of type @ty@, preserving
-- exact forms when @ty@ does not truncate or wrap, and retaining symbolic
-- upper/lower bounds ('upperForms') otherwise.
setInt :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
setInt ctx v ty e facts = case unParen e of
    -- For an inlined pure-ternary call, combine direct summary facts with
    -- per-branch relational bounds from 'fromSides'.
    e' | Just (Fix (TernaryExpr c a b)) <- unParen <$> inlinedCall ctx e', all changesNothing [c, a, b] ->
        fromSides v (related [c, a, b]) (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts)) plain
    -- Pure ternary with no single linear form: evaluate both branches and join.
    Fix (TernaryExpr c a b) | all changesNothing [c, a, b], isNothing (formOf ctx facts e) ->
        choice ctx v (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts))
    _ -> plain
  where
    plain = strung (named (countedBuffers ctx v ty e (returned (unlessNone ctx v ty e facts (givenNone ctx v ty e facts (setIntValue ctx v ty e facts))))))
    -- For @v = strlen(p) + c@, @p@ must have at least @strlen(p) + 1@ elements
    -- remaining (including NUL). This gives @size(p) >= v + 1 - c@. Apply this
    -- only when @p@ uses an unknown size symbol. Concrete or external sizes are
    -- lower bounds and the string could be longer.
    strung fs = case (stringLength (unParen e), fs) of
        (Just (s@(Fix (VarExpr (L _ _ p))), c), Facts{})
            | Just t <- Map.lookup p (fcTypes ctx)
            , let t' = resolveType (fcEnv ctx) t
            , ctPointers t' == 1, null (ctDims t')
            , p /= v
            , Just (Size l) <- sizeOf ctx facts s
            , Map.lookup (sizeName p) (linVars l) == Just 1
            , all (`elem` [sizeName p, offsetVar p]) (Map.keys (linVars l)) ->
                addIneq (l `linMinus` (linVar v `linPlus` linConstant (1 - c))) fs
        _ -> fs
    stringLength (Fix x) = case x of
        FunctionCall (Fix (VarExpr (L _ _ "strlen"))) [s] | Map.notMember "strlen" (fcTypes ctx) -> Just (unParen s, 0)
        BinaryExpr a C.BopPlus b
            | Just (s, c) <- stringLength (unParen a), Range (Just k) (Just k') <- rangeOf ctx facts b, k == k' -> Just (s, c + k)
            | Just (s, c) <- stringLength (unParen b), Range (Just k) (Just k') <- rangeOf ctx facts a, k == k' -> Just (s, c + k)
        _ -> Nothing
    -- For a @bool@ assigned an ordered comparison @a <op> b@ of linear forms,
    -- relate @v@ (0 or 1) to both the comparison and its negation via big-M
    -- linear inequalities.
    named fs = case (unFix (unParen e), fs) of
        (BinaryExpr a op b, Facts{})
            | resolveType (fcEnv ctx) ty == CType "bool" 0 []
            , Just cmp <- comparison op
            , cmp `notElem` [CEq, CNe]
            , Just la <- formOf ctx facts a
            , Just lb <- formOf ctx facts b
            , not (linMentions v la || linMentions v lb) ->
                let d = la `linMinus` lb
                    -- Linear form >= 0 iff comparison @k@ is true.
                    holdsWhere k = case k of
                        CLt -> linConstant (-1) `linMinus` d
                        CLe -> linScale (-1) d
                        CGt -> d `linMinus` linConstant 1
                        _   -> d
                    -- Big-M slack needed when the comparison does not hold.
                    offBy l = max 0 . negate <$> lowerLin (typedFacts ctx facts l) l
                    yes = holdsWhere cmp
                    no = holdsWhere (negateCmp cmp)
                    withYes gs = maybe gs (\m -> addIneq (yes `linPlus` linConstant m `linMinus` linScale m (linVar v)) gs) (offBy yes)
                    withNo gs = maybe gs (\m -> addIneq (no `linPlus` linScale m (linVar v)) gs) (offBy no)
                in withNo (withYes fs)
        _ -> fs
    -- Variables in @es@ plus any variables linked to them in 'fIneqs'.
    related es = case facts of
        Facts{} ->
            let vs = Set.fromList [ w | x <- es, Fix (VarExpr (L _ _ w)) <- subnodes x ]
            in Set.toList (vs <> Set.fromList [ w | cg <- Map.keys (fIneqs facts), let g = coeffsMap cg, any (`Map.member` g) vs, w <- Map.keys g ])
        Unreached -> []
    returned fs = foldl' (\gs u -> addIneq (u `linMinus` linVar v) gs) fs
        [ u | (u, rt) <- placesReturnedAtMost ctx e, rt == integerType (fcEnv ctx) ty, isJust rt ]

-- | Inline a call to a single-expression function ('envReturnsExpr') by
-- substituting pure arguments for its parameters, inserting explicit casts
-- when an integer argument differs in type from the parameter.
inlinedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text))
inlinedCall ctx (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) = do
    guard (Map.notMember f (fcTypes ctx))
    (params, e) <- Map.lookup f (envReturnsExpr env)
    guard (length params == length args && all pureArg args)
    given <- Map.fromList <$> traverse (\((p, ty), a) -> (,) p <$> givenAs ty a) (zip params args)
    return (foldFix (\n -> case n of
                        VarExpr (L _ _ p) | Just a <- Map.lookup p given -> a
                        _                                                -> Fix n) e)
  where
    env = fcEnv ctx
    givenAs ty a
        | fits t a = Just (bracketed a)
        | isJust (integerType env t), isJust (exprType ctx a >>= integerType env) = Just (Fix (CastExpr ty (bracketed a)))
        | otherwise = Nothing
      where
        t = resolveType env (typeOfDecl ty)
    -- Side-effect-free expressions, allowing nested calls to other
    -- 'envReturnsExpr' functions.
    pureArg a = changesNothing a || case unParen a of
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) as) -> Map.notMember g (fcTypes ctx) && Map.member g (envReturnsExpr env) && all pureArg as
        _ -> False
    -- Whether argument @a@ matches parameter type @t@ (exact type, same
    -- integer rank/signedness, or constant literal fitting in @t@).
    fits t a = case (integerType env t, argInt a) of
        (Just i, _) | Just r <- number a -> r `within` itHolds i
        (Just i, Just j) -> i == j
        _                -> (resolveType env <$> exprType ctx a) == Just t
    -- Exact numeric value of an integer literal or named constant.
    number a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> exactly <$> parseIntLiteral n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> mfilter (\r -> isJust (rLow r) && rLow r == rHigh r) (Map.lookup v (envConstants env))
        _                                     -> Nothing
    argInt a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> literalType n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> Map.lookup v (envConstTypes env)
        _                                     -> exprType ctx a >>= integerType env
    -- Keep bare variables unwrapped so they still parse as paths.
    bracketed a@(Fix VarExpr{}) = a
    bracketed a                 = Fix (ParenExpr a)
inlinedCall _ _ = Nothing

-- | Refine @base@ facts for variable @v@ using two branch states @a@ and @b@:
-- intersect @v@'s range with the hull of reachable branches and add difference
-- bounds @v - w@ and @w - v@ that hold on both branches.
fromSides :: Text -> [Text] -> Facts -> Facts -> Facts -> Facts
fromSides v ws a b base = case ([ s | s@Facts{} <- [a, b] ], base) of
    ([], _) -> Unreached
    (sides, Facts{}) ->
        let r = foldr1 hull [ Map.findWithDefault unknownRange v (fInts s) | s <- sides ]
            against fs = [ w | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, Map.member v g, w <- Map.keys g ]
                ++ [ w | (u, (w, _)) <- Map.toList (fLinear fs), u == v ] ++ [ u | (u, (w, _)) <- Map.toList (fLinear fs), w == v ]
            lows = map lowerLin sides
            apart =
                [ Lin g (negate (minimum bs))
                | w <- nubOrd (ws ++ concatMap against sides)
                , w /= v
                , g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]]
                , Just bs <- [traverse ($ Lin g 0) lows]
                ]
        in foldl' (flip addIneq) (setRange v (intersectRange r (Map.findWithDefault unknownRange v (fInts base))) base) apart
    (_, Unreached) -> Unreached

-- | Join two branch states after assigning @v@, additionally preserving
-- pairwise difference bounds @v - w@ and @w - v@ derivable on both sides.
choice :: FunctionCtx Text -> Text -> Facts -> Facts -> Facts
choice ctx v a b = case joinFacts (sizeHints ctx) a b of
    joined@Facts{} | Facts{} <- a, Facts{} <- b ->
        let against fs = [ w | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, Map.member v g, w <- Map.keys g, w /= v ]
                ++ [ w | (u, (w, _)) <- Map.toList (fLinear fs), u == v ] ++ [ u | (u, (w, _)) <- Map.toList (fLinear fs), w == v ]
            apart = Map.fromList
                [ (cg, min x y)
                | w <- nubOrd (against a ++ against b)
                , g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]]
                , let cg = mkCoeffs g
                , Map.notMember cg (fIneqs joined)
                , Just x <- [lowerLin a (Lin g 0)]
                , Just y <- [lowerLinUpTo b x (Lin g 0)]
                ]
        in addSums apart joined
    joined -> joined

-- | When variable @v@ receives the return value of a call in 'envCounted'
-- (matching the callee's return type), record that each non-pair output buffer
-- populated by the call has at least @v@ elements (vacuously true when
-- @v <= 0@). Pair buffers keep their paired length field instead.
countedBuffers :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
countedBuffers ctx v ty e facts = case unParen e of
    Fix (FunctionCall fe args) ->
        foldl' give facts (countedBy ctx (\t -> isJust t && t == integerType (fcEnv ctx) ty) fe args)
    _ -> facts
  where
    give fs name
        | isPairMember ctx name = fs
        | otherwise             = setNewPointer name (newOrigin name e) (Size (linVar v)) fs

-- | Return caller-side places receiving at least the return value in buffer
-- elements ('envCounted'), when every possible callee return type satisfies
-- @right@.
countedBy :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Text]
countedBy ctx right fe args = mapMaybe (argPlace ctx args) (countedPlaces ctx right fe)

-- | Parameter places in 'envCounted' common to all callees with return types
-- satisfying @right@.
countedPlaces :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [ParamPlace]
countedPlaces ctx right fe = case calleesOf ctx fe of
    gs@(_ : _)
        | Just sigs <- traverse (`Map.lookup` envFunctions env) gs
        , all (right . integerType env . sigReturn) sigs ->
            foldl1 intersect [ Map.findWithDefault [] g (envCounted env) | g <- gs ]
    _ -> []
  where
    env = fcEnv ctx

-- | Possible callee names for a call expression: the named function for a
-- direct call, or all 'targetsOf' the function pointer type otherwise.
calleesOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
calleesOf ctx fe = case fe of
    Fix (VarExpr (L _ _ name)) | not (Map.member name (fcTypes ctx)) -> [name]
    _ -> maybe [] (targetsOf (fcSummaries ctx) . ctName . resolveType (fcEnv ctx)) (exprType ctx fe)

-- | Return post-call linear upper bounds from 'envAtMostPlaces' for a call or
-- ternary of calls with the integer return type.
placesReturnedAtMost :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Lin, Maybe IntType)]
placesReturnedAtMost ctx (Fix e) = case e of
    ParenExpr x -> placesReturnedAtMost ctx x
    TernaryExpr _ a b -> let as = placesReturnedAtMost ctx a in filter (`elem` as) (placesReturnedAtMost ctx b)
    FunctionCall (Fix (VarExpr (L _ _ f))) args | Just sig <- Map.lookup f (envFunctions env) ->
        [ (linVar name `linPlus` linConstant d, integerType env (sigReturn sig))
        | (ParamPlace k steps, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMostPlaces env))
        , Fix (VarExpr (L _ _ v)) <- take 1 (drop k args)
        , unchangeable ctx v
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
                                           _ -> Nothing) steps]
        , Just name <- [placeName ctx (Path v steps')]
        ]
    _ -> []
  where
    env = fcEnv ctx

-- | Track a 0/1 sentinel indicator ('noneVar') for an unsigned variable in
-- 'fcCompared' where type maximum @k@ means "none". Set @z = 1@ when assigned
-- @k@, @z = 0@ when assigned @< k@ (if already tracked) and @[0, 1]@ otherwise.
-- Link them with @k*z <= v <= k - 1 + z@.
givenNone :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
givenNone ctx v ty e before after = case integerType (fcEnv ctx) ty of
    Just t | Set.member v (fcCompared ctx), not (itSigned t), Just k <- rHigh (itHolds t) ->
        let r = ivRange (convertValue ctx before (Just t) (intValue ctx before e))
            z = noneVar v k
            linked zr = foldl' (flip addIneq) (setRange z zr (forgetInt z after))
                [ linVar v `linMinus` linScale k (linVar z)
                , linConstant (k - 1) `linPlus` linVar z `linMinus` linVar v ]
        in if r == exactly k then linked (exactly 1)
           else if not (had z) then after
           else if maybe False (< k) (rHigh r) then linked (exactly 0)
           else linked (Range (Just 0) (Just 1))
    _ -> after
  where
    had z = case before of
        Facts{fInts = is} -> Map.member z is
        Unreached         -> False

-- | Variables compared against a literal constant using @==@ or @!=@.
comparedWithConstants :: C.Node (Lexeme Text) -> Set.Set Text
comparedWithConstants body = Set.fromList
    [ v
    | Fix (BinaryExpr a op b) <- subnodes body
    , op `elem` [C.BopEq, C.BopNe]
    , (Fix (VarExpr (L _ _ v)), Fix LiteralExpr{}) <- [(a, b), (b, a)]
    ]

-- | Encode conditional call upper bounds ('envAtMostUnless') when @v@ is
-- assigned a call that returns at most @u@ unless it returns sentinel @k@.
-- Introduces 0/1 indicator @z = 'noneVar' v k@ with @k*z <= v <= k - 1 + z@
-- and @v <= u + (k + 1)*z@ (for @u >= -1@), so proving @v != k@ forces @z = 0@
-- and yields @v <= u@.
unlessNone :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
unlessNone ctx v ty e before after = case e of
    Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)
        | Just (k, most) <- Map.lookup f (envAtMostUnless env)
        , Just sig <- Map.lookup f (envFunctions env)
        , Just t <- integerType env (sigReturn sig)
        , integerType env ty == Just t
        , let z = noneVar v k
        , let us = [ u `linPlus` linConstant d
                   | (j, d) <- Map.toList most
                   , (Just param, arg) <- take 1 (drop j (zip (sigParams sig) args))
                   , u <- upperForms before (convertValue ctx before (integerType env (paramType param)) (intValue ctx before arg))
                   , not (linMentions v u)
                   , lowerLinAtLeast before (-1) (u `linPlus` linConstant d)
                   ]
        , not (null us) ->
            let linked = foldl' (flip addIneq) (setRange z (Range (Just 0) (Just 1)) (forgetInt z after))
                    [ linVar v `linMinus` linScale k (linVar z)
                    , linConstant (k - 1) `linPlus` linVar z `linMinus` linVar v ]
            in foldl' (\fs u -> addIneq (u `linMinus` linVar v `linPlus` linScale (k + 1) (linVar z)) fs) linked us
    _ -> after
  where
    env = fcEnv ctx

setIntValue :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
setIntValue ctx v ty e facts =
    let iv = convertValue ctx facts (integerType (fcEnv ctx) ty) (intValue ctx facts e)
        r = ivRange iv
    in case exactForm iv of
        -- Materialize path ranges before linking @v@ to linear form @l@, and
        -- keep the root of @fLinear@ consistent with @v@'s tighter range.
        Just l | not (linMentions v l) ->
            let known = foldl' (\acc w -> if Map.member w (fcPaths ctx) then withRange ctx w acc else acc) facts (Map.keys (linVars l))
                fs = setIntLin v l known
                r' = intersectRange r (placeRange ctx v fs)
                fs' = setRange v r' fs
            in case fs' of
                Facts{} | Just (root, d) <- Map.lookup v (fLinear fs') ->
                    setRange root (intersectRange (Range (subtract d <$> rLow r') (subtract d <$> rHigh r')) (placeRange ctx root fs')) fs'
                _ -> fs'
        -- Unsigned sum that can wrap at most once (@0 <= l < 2^(bits+1)@):
        -- introduce 0/1 'wrapVar' @w@ with @v = l - 2^bits * w@ so a later
        -- overflow check can distinguish wrapped from unwrapped cases.
        _ | Just (l, Just bits) <- ivForm iv
          , not (linMentions v l)
          , Just t <- integerType (fcEnv ctx) ty
          , not (itSigned t), itHolds t == itCanHold t
          , rHigh (itHolds t) == Just (2 ^ bits - 1)
          , Range (Just lo) (Just hi) <- rangeOfLin facts l
          , lo >= 0, hi < 2 ^ (bits + 1) ->
            let w = wrapVar v
                back = linVar v `linMinus` l `linPlus` linScale (2 ^ bits) (linVar w)
            in foldl' (flip addIneq) (setRange w (Range (Just 0) (Just 1)) (setRange v r (forgetInt w facts)))
                   [back, linScale (-1) back]
        _ -> foldl' (flip addIneq) (setRange v r facts)
                 ([ l `linMinus` linVar v | l <- upperForms facts iv, not (linMentions v l) ]
                  ++ [ linVar v `linMinus` l | l <- ivAtLeast iv, not (linMentions v l) ])

-- | Apply all assignments, increments, and decrements in a statement in
-- evaluation order, handling short-circuiting @&&@/@||@ and @?:@ path-
-- sensitively and skipping unevaluated @sizeof@ operands.
assignments :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
assignments ctx = go
  where
    go Unreached _ = Unreached
    go fs e = stepEval fs (go fs)
        (\truth a b ->
            let fa = go fs a
            in if hasSideAssign b
               then joinFacts (sizeHints ctx) (narrow ctx (not truth) a fa) (go (narrow ctx truth a fa) b)
               else fa)
        (\c a b ->
            let fc = go fs c
            in if hasSideAssign a || hasSideAssign b
               then joinFacts (sizeHints ctx) (go (narrow ctx True c fc) a) (go (narrow ctx False c fc) b)
               else fc)
        (\(Fix node) -> case node of
            AssignExpr lhs op rhs -> apply (go fs rhs) (Left (lhs, op, rhs))
            UnaryExpr C.UopIncr x -> apply (go fs x) (Right (x, 1))
            UnaryExpr C.UopDecr x -> apply (go fs x) (Right (x, -1))
            _                     -> foldl' go fs node)
        e
    hasSideAssign = anyEvaluated $ \case
        Fix AssignExpr{}                                    -> True
        Fix (UnaryExpr o _) | o `elem` [C.UopIncr, C.UopDecr] -> True
        _                                                   -> False
    typeOfVar = typeOfPlace ctx
    apply before = \case
        Left (lhs, op, rhs) -> case placeOf ctx lhs of
            Nothing -> unknownStore lhs before
            Just v -> let facts = beforeStore lhs v before in case (typeOfVar v, op) of
                (Just ty, C.AopEq)
                    | isPointerType ty -> assignPointer ctx v rhs facts
                    | Just (op', e) <- selfMove facts v rhs -> apply before (Left (lhs, op', e))
                    | isPairMember ctx v -> fromItself v ty rhs facts (setInt ctx v ty rhs (keepingOld v facts))
                    | otherwise        -> fromItself v ty rhs facts (setInt ctx v ty rhs (forgetInt v facts))
                (Just ty, C.AopPlus)
                    | isPointerType ty -> movePointer v (formOf ctx facts rhs) (rangeOf ctx facts rhs) facts
                    | Just l <- formOf ctx facts rhs, not (linMentions v l) -> moveIntFitting v ty (ivType (intValue ctx facts rhs)) l facts
                    | otherwise -> fromItself v ty (Fix (BinaryExpr (var v) C.BopPlus rhs)) facts (forgetVar v facts)
                (Just ty, C.AopMinus)
                    | isPointerType ty ->
                        movePointer v (linScale (-1) <$> formOf ctx facts rhs) (rangeArith C.BopMinus (exactly 0) (rangeOf ctx facts rhs)) facts
                    | Just l <- formOf ctx facts rhs, not (linMentions v l) ->
                        moveIntFitting v ty (ivType (intValue ctx facts rhs)) (linScale (-1) l) facts
                    | otherwise -> fromItself v ty (Fix (BinaryExpr (var v) C.BopMinus rhs)) facts (forgetVar v facts)
                (Just ty, _)
                    | not (isPointerType ty), Just bop <- assignToBinOp op ->
                        fromItself v ty (Fix (BinaryExpr (var v) bop rhs)) facts (forgetVar v facts)
                _ -> forgetVar v facts
        Right (x, k) -> case placeOf ctx x of
            Nothing -> unknownStore x before
            Just v -> let facts = beforeStore x v before in case typeOfVar v of
                Just ty
                    | isPointerType ty -> movePointer v (Just (linConstant k)) (exactly k) facts
                    | otherwise        -> moveIntFitting v ty (Just intType) (linConstant k) facts
                Nothing -> forgetVar v facts
    -- For self-referential assignments (e.g. @n += f(m - n)@), intersect with
    -- the pre-update result range and keep any @v@-free linear bounds (e.g.
    -- @n <= m@ when @f@ returns at most its argument).
    fromItself v ty e before after
        | mentionsVar v e, Just t <- integerType (fcEnv ctx) ty =
            let iv = convertValue ctx before (Just t) (intValue ctx before e)
                inRange = setRange v (intersectRange (ivRange iv) (Map.findWithDefault (itCanHold t) v (intsOf after))) after
            in foldl' (flip addIneq) inRange
                ([ u `linMinus` linVar v | u <- ivAtMost iv, not (linMentions v u) ]
                 ++ [ linVar v `linMinus` l | l <- ivAtLeast iv, not (linMentions v l) ])
        | otherwise = after
    -- Treat @v = v + e@ and @v = v - e@ identically to @v += e@ and @v -= e@
    -- (C performs the same arithmetic conversions for both).
    selfMove fs v (Fix (ParenExpr e)) = selfMove fs v e
    selfMove fs v (Fix (BinaryExpr a op b))
        | placeOf ctx a == Just v, op == C.BopPlus, keeps b  = Just (C.AopPlus, b)
        | placeOf ctx a == Just v, op == C.BopMinus, keeps b = Just (C.AopMinus, b)
        | placeOf ctx b == Just v, op == C.BopPlus, keeps a  = Just (C.AopPlus, a)
      where keeps e = maybe False (not . linMentions v) (formOf ctx fs e)
    selfMove _ _ _ = Nothing
    -- Invalidate dependent and potentially aliasing paths before storing to
    -- @lhs@ (tracked at @v@), reusing 'Effects.storeAt' and 'Effects.mayChange'
    -- (so addressable fields, array elements, pair members, and raw byte
    -- aliases are invalidated, while distinct own-memory roots and distinct
    -- constant indices on the same root are preserved).
    beforeStore lhs v fs = case Map.lookup v (fcPaths ctx) of
        Nothing -> forgetPaths ctx (pathsWith ctx v) fs
        Just info ->
            let p = piPath info
                sm = fcSummaries ctx
                eff = storeAt sm (fcTypes ctx) (reachedVar ctx) lhs
                apart q = pathRoot q /= pathRoot p && inOwnMemory ctx p && inOwnMemory ctx q
                distinctIndex q =
                    pathRoot p == pathRoot q
                    && length (pathSteps p) == length (pathSteps q)
                    && and (zipWith sameOrConst (pathSteps p) (pathSteps q))
                    && any (uncurry diffConst) (zip (pathSteps p) (pathSteps q))
                  where
                    sameOrConst a b = a == b || diffConst a b
                    diffConst (Index a False) (Index b False) = a /= "*" && b /= "*" && a /= b
                    diffConst _ _                             = False
                mayHit i = not (apart (piPath i)) && not (distinctIndex (piPath i))
                    && maybe True (\e -> mayChange sm e (piFoot i)) eff
                aliases = [ i | (n, i) <- Map.toList (fcPaths ctx), n /= v, mayHit i ]
                from q = [ n | (n, i) <- Map.toList (fcPaths ctx), piPath i `isPartOf` piPath q, n /= pathName (piPath q) ]
            in forgetPaths ctx (nubOrd (concatMap from (info : aliases) ++ [ pathName (piPath i) | i <- aliases ])) fs
    -- Indirect store to an untracked lvalue: forget paths (including pair
    -- members) with footprints flagged as potentially affected by
    -- 'Effects.mayChange', keeping distinct own-memory roots separate.
    unknownStore lhs fs =
        let sm = fcSummaries ctx
            eff = storeAt sm (fcTypes ctx) (reachedVar ctx) lhs
            inside = [ q | Just q <- [pathOf lhs], inOwnMemory ctx q ]
            mayBe i = all (\q -> pathRoot (piPath i) == pathRoot q || not (inOwnMemory ctx (piPath i))) inside
                && maybe True (\e -> mayChange sm e (piFoot i)) eff
        in forgetPaths ctx [ n | (n, i) <- Map.toList (fcPaths ctx), mayBe i ] fs
    -- Move pointer @p@ by delta @(mForm, r)@: shift its tracked offset when
    -- the resulting offset stays non-negative, or reset to a new origin with
    -- the remaining size when moving forward with only a range known.
    movePointer p mForm r fs = case Map.lookup p (pointersOf fs) of
        Nothing
            | Just sz <- typeOfVar p >>= arrayElements ->
                movePointer p mForm r (setNewPointer p (arrayOrigin p) sz fs)
            | otherwise -> forgetVar p fs
        Just _ -> case mForm of
            Just l | not (linMentions (offsetVar p) l), let fs' = ranged l fs
                   , lowerLinAtLeast fs' 0 l
                     || lowerLinAtLeast fs' 0 (linVar (offsetVar p) `linPlus` l) ->
                moveInt (offsetVar p) l fs'
            _ | maybe False (>= 0) (rLow r) -> case sizeOf ctx fs (var p) >>= advance r of
                Just sz -> setNewPointer p (p <> "#moved") sz fs
                Nothing -> forgetVar p fs
            _ -> forgetVar p fs
    -- Update @v@ by linear delta @l@. Check wrap as @v - (-l)@ so 'noWrap'
    -- rules out crossing the opposite endpoint. On potential overflow: signed
    -- arithmetic in @v@'s type is UB (reported separately), so clamp to the
    -- type range; unsigned addition by a positive constant keeps
    -- @v <= v#before + l@ via 'keepingOld'; otherwise forget @v@.
    moveIntFitting v ty other l fs0 =
        let fs = ranged l (withRange ctx v fs0)
            moved0 = moveInt v l fs
            -- Tighten the updated range using relational bounds on @v + l@.
            exact = rangeOfLin fs (linVar v `linPlus` l)
            moved = setRange v (intersectRange exact (Map.findWithDefault unknownRange v (intsOf moved0))) moved0
            old = Map.findWithDefault unknownRange v (intsOf fs)
            new = Map.findWithDefault unknownRange v (intsOf moved)
            back = rangeOfLin fs (linScale (-1) l)
            t = integerType (fcEnv ctx) ty
        in if noWrap t C.BopMinus old back new then moved
           else case t of
               Just it | undefinedIn it other -> setRange v (intersectRange (itHolds it) new) moved
               Just it | not (itSigned it), Map.null (linVars l), linConst l > 0 ->
                   addIneq (linVar (oldOf v) `linPlus` l `linMinus` linVar v)
                       (setRange v (Range (Just 0) (rHigh (intersectRange (itCanHold it) new))) (keepingOld v fs))
               _                              -> forgetInt v fs0
    -- Snapshot @v@ under @v#before@ before forgetting @v@, preserving bounds
    -- relative to its prior value (e.g. a buffer staying at least as large as
    -- a decreased count).
    oldOf v = v <> "#before"
    keepingOld v fs = forgetInt v (setIntLin (oldOf v) (linVar v) (forgetInt (oldOf v) fs))
    -- Populate default C-type ranges for any untracked variables mentioned in
    -- @l@ (such as out-parameter targets).
    ranged l fs = foldl' typeRange fs (Map.keys (linVars l))
    typeRange fs v = case typeOfVar v >>= integerType (fcEnv ctx) of
        Just t | Map.notMember v (intsOf fs) -> setRange v (itCanHold t) fs
        _                                    -> fs
    pointersOf Unreached = Map.empty
    pointersOf fs        = fPointers fs
    intsOf Unreached = Map.empty
    intsOf fs        = fInts fs
    var p = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))

-- | Whether arithmetic between a variable of type @t@ and an operand of type
-- @other@ executes in @t@ as a signed type (making overflow UB).
undefinedIn :: IntType -> Maybe IntType -> Bool
undefinedIn t other = itSigned t && promote t == t && maybe False (\o -> commonType t (promote o) == t) other

-- | Refine 'Facts' assuming condition @e@ evaluates to @truth@.
narrow :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrow _ _ _ Unreached   = Unreached
narrow ctx truth e facts
    -- Fold constant boolean and integer conditions directly.
    | Fix (LiteralExpr C.Bool (L _ _ "true")) <- unParen e = if truth then facts else Unreached
    | Fix (LiteralExpr C.Bool (L _ _ "false")) <- unParen e = if truth then Unreached else facts
    | Fix (LiteralExpr C.Int (L _ _ n)) <- unParen e, Just k <- parseIntLiteral n =
        if (k /= 0) == truth then facts else Unreached
    -- Fold comparisons of compile-time constants directly.
    | Fix (BinaryExpr a op b) <- unParen e
    , Just cmp <- comparison op
    , Range (Just x) (Just x') <- envConstRange (fcEnv ctx) a, x == x'
    , Range (Just y) (Just y') <- envConstRange (fcEnv ctx) b, y == y'
    = if holdsFor cmp x y == truth then facts else Unreached
    | otherwise = unwrapped (madeBy ctx truth e (narrowed ctx truth e (settled ctx truth e facts)))
  where
    holdsFor cmp x y = case cmp of
        CLt -> x < y
        CLe -> x <= y
        CGt -> x > y
        CGe -> x >= y
        CEq -> x == y
        CNe -> x /= y

-- | Tighten each 'wrapVar' indicator from current linear inequalities (e.g.
-- resolving whether a potentially wrapping sum wrapped after a guard).
unwrapped :: Facts -> Facts
unwrapped Unreached = Unreached
unwrapped facts = foldl' settleWrap facts [ w | w <- Map.keys (fInts facts), wrapVar "" `T.isSuffixOf` w ]
  where
    settleWrap fs w = case fs of
        Unreached -> Unreached
        Facts{}   -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts fs)) (rangeOfLin fs (linVar w))) fs

-- | Map a callee 'ParamPlace' to a tracked caller place ('envMadeSizes',
-- 'envKeptOnFail'), accepting unmodified root variables or @&path@.
argPlace :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> ParamPlace -> Maybe Text
argPlace ctx args (ParamPlace k steps) = do
    steps' <- argSteps fixed steps
    path <- case drop k args of
        Fix (VarExpr (L _ _ v)) : _ | unchangeable ctx v -> Just (Path v steps')
        Fix (UnaryExpr C.UopAddress x) : _
            | Just p <- canonical ctx <$> pathOf x, unchangeable ctx (pathRoot p), Deref : rest <- steps' ->
                Just p { pathSteps = pathSteps p ++ rest }
        _ -> Nothing
    placeName ctx path
  where
    fixed j = case drop j args of
        Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
        _                                                -> Nothing

-- | Ghost marker indicating that a tracked place was spared from invalidation
-- during a branch condition call, pending determination of call failure.
sparedMark :: Text -> Text
sparedMark n = n <> "#spared"

-- | Match a branch condition that directly tests a boolean/integer call or
-- compares an integer call's result against a constant. Returns the call and
-- a predicate mapping branch polarity to whether the call failed.
checkedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text, [C.Node (Lexeme Text)], Bool -> Bool)
checkedCall ctx (Fix e) = case e of
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> do
        sig <- Map.lookup f (envFunctions env)
        if resolveType env (sigReturn sig) == CType "bool" 0 [] then Just (fe, f, args, not)
        else (fe, f, args, id) <$ integerType env (sigReturn sig)
    BinaryExpr a op b -> do
        cmp <- comparison op
        (Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args), c, cmp') <- case (number a, number b) of
            (Nothing, Just c) -> Just (a, c, cmp)
            (Just c, Nothing) -> Just (b, c, flipCmp cmp)
            _                 -> Nothing
        sig <- Map.lookup f (envFunctions env)
        _ <- integerType env (sigReturn sig)
        -- For integer-returning calls, failure means 0 is excluded by the
        -- comparison.
        return (fe, f, args, \truth -> not (holds (if truth then cmp' else negateCmp cmp') c))
    _ -> Nothing
  where
    env = fcEnv ctx
    number :: C.Node (Lexeme Text) -> Maybe Integer
    number (Fix x) = case x of
        LiteralExpr C.Int (L _ _ t) -> parseInteger t
        UnaryExpr C.UopMinus y      -> negate <$> number y
        _                           -> Nothing
    holds cmp c = case cmp of
        CLt -> 0 < c
        CLe -> 0 <= c
        CGt -> 0 > c
        CGe -> 0 >= c
        CEq -> 0 == c
        CNe -> 0 /= c

-- | Caller places passed to a branch condition call that the callee leaves
-- unmodified on failure ('envKeptOnFail'), excluding parameters the callee
-- retains a pointer to ('envKeeps').
keptPlaces :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
keptPlaces ctx stmt = fromMaybe [] $ do
    pls <- calledIn stmt >>= (`Map.lookup` envKeptOnFail (fcEnv ctx))
    (_, f, args, _) <- checkedCall ctx stmt
    let kept = Map.findWithDefault Set.empty f (envKeeps (fcEnv ctx))
    return (mapMaybe (argPlace ctx args) [ pl | pl@(ParamPlace k _) <- pls, Set.notMember k kept ])
  where
    -- Fast pre-check extracting the callee name before full analysis.
    calledIn (Fix e) = case e of
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Just f
        BinaryExpr a _ b                         -> calledIn a <|> calledIn b
        _                                        -> Nothing

-- | Finalize places spared by 'keptPlaces' once the branch determines call
-- outcome: preserve them on the failure branch, or invalidate them according
-- to call effects on the success branch.
settled :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
settled _ _ _ Unreached = Unreached
settled ctx truth cond facts = case checkedCall ctx cond of
    _ | null spared -> facts
    Just (fe, _, args, failed) ->
        let unmarked = foldl' (\fs n -> forgetInt (sparedMark n) fs) facts spared
            written = writtenThrough ctx [(fe, args)]
            byEffects = changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
        in if failed truth then unmarked
           else forgetPlaces (filter (`elem` written) spared) (forgetPaths ctx (filter (\n -> n `elem` byEffects && n `notElem` written) spared) unmarked)
    _ -> facts
  where
    spared = [ n | n <- keptPlaces ctx cond, Map.member (sparedMark n) (fInts facts) ]

-- | When a branch confirms a call succeeded, apply success postconditions in
-- caller terms for unmodified arguments: allocated sizes ('envMadeSizes'),
-- pointer stores ('envMadeStores'), linear invariants ('envMadeSums') and
-- deltas ('envMadeChanges').
madeBy :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
madeBy _ _ _ Unreached = Unreached
madeBy ctx truth (Fix node) facts = case node of
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Just sig <- Map.lookup f (envFunctions env)
        , if resolveType env (sigReturn sig) == CType "bool" 0 [] then truth else not truth && isJust (integerType env (sigReturn sig)) ->
            made fe f sig args
    BinaryExpr a op b
        | Just cmp <- comparison op
        , let cmp' = if truth then cmp else negateCmp cmp
        , Just (fe, f, args, c, cmp'') <- case (a, b) of
            (Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args), _) | Just c <- number b -> Just (fe, f, args, c, cmp')
            (_, Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args)) | Just c <- number a -> Just (fe, f, args, c, flipCmp cmp')
            _ -> Nothing
        , Just sig <- Map.lookup f (envFunctions env)
        , Just (Range (Just lo) (Just hi)) <- Map.lookup f (envIntReturns env)
        , hi - lo <= 64
        , [0] <- filter (\v -> holdsCmp cmp'' v c) [lo .. hi] ->
            made fe f sig args
    _ -> facts
  where
    env = fcEnv ctx
    number x = case rangeOf ctx facts x of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing
    holdsCmp cmp v c = case cmp of
        CLt -> v < c
        CLe -> v <= c
        CGt -> v > c
        CGe -> v >= c
        CEq -> v == c
        CNe -> v /= c
    made fe f sig args =
        let changed = changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
            untouched w = if Map.member w (fcTypes ctx) then unchangeable ctx w else w `notElem` changed
            sized' = foldl' (sized fe untouched sig args) facts (Map.toList (Map.findWithDefault Map.empty f (envMadeSizes env)))
            stored' = foldl' (storedIn args) sized' (Map.toList (Map.findWithDefault Map.empty f (envMadeStores env)))
            summed' = foldl' (summed fe sig args) stored' (Map.findWithDefault [] f (envMadeSums env))
        in tightened changed (foldl' (changedTo untouched sig args) summed' (Map.findWithDefault [] f (envMadeChanges env)))
    -- Re-tighten existing inequalities involving places modified by the call
    -- using the newly added postconditions.
    tightened changed fs = case fs of
        Facts{} ->
            let low = lowerLin fs
            in foldl' (flip addIneq) fs
                [ Lin g (negate b')
                | (cg, b) <- Map.toList (fIneqs fs)
                , let g = coeffsMap cg
                , any (`elem` changed) (Map.keys g)
                , Just b' <- [low (Lin g 0)]
                , b' > b ]
        Unreached -> Unreached
    -- Bound place changes relative to the pre-call snapshot ('beforeVar') plus
    -- a linear combination of integer arguments.
    changedTo untouched sig args fs (pl, lin, lo, hi) = fromMaybe fs $ do
        name <- argPlace ctx args pl
        terms <- traverse (\(v, n) -> do
                    k <- parseParamIndex v
                    madeTerm ctx untouched sig args fs (ParamPlace k [], n)) (Map.toList (linVars lin))
        let d = linVar name `linMinus` linVar (beforeVar name) `linMinus` foldl' linPlus (linConstant (linConst lin)) terms
        return $ foldl' (flip addIneq) fs
            ([ d `linMinus` linConstant l | Just l <- [lo] ] ++ [ linConstant h `linMinus` d | Just h <- [hi] ])
    summed fe sig args fs (g, b) = case madeSum ctx fe sig args fs g of
        Just l  -> addIneq (l `linMinus` linConstant b) fs
        Nothing -> fs
    -- Intersect the pointee of argument @k@ (@&v@ or @*v@ for an unmodified
    -- variable @v@) with the postcondition range @r@.
    storedIn args fs (k, r) = fromMaybe fs $ do
        arg <- lookup k (zip [0 ..] args)
        name <- case arg of
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) -> Just v
            Fix (VarExpr (L _ _ v)) | unchangeable ctx v -> placeName ctx (Path v [Deref])
            _ -> Nothing
        return (setRange name (intersectRange r (placeRange ctx name fs)) fs)
    sized fe untouched sig args fs (pl, l) = fromMaybe fs $ do
        name <- argPlace ctx args pl
        terms <- traverse (\(p, n) -> do
                    j <- parseParamIndex p
                    arg <- listToMaybe (drop j args)
                    Just param <- listToMaybe (drop j (sigParams sig))
                    let iv = intValue ctx fs arg
                    guard (keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv))
                    form <- exactForm iv
                    guard (all untouched (Map.keys (linVars form)))
                    return (linScale n form)) (Map.toList (linVars l))
        let size = foldl' linPlus (linConstant (linConst l)) terms
        -- Keep an existing offset-0 size unless the new size is provably >= it.
        case fs of
            Facts{fPointers = ps, fInts = is}
                | Just (Pointer _ (Size known)) <- Map.lookup name ps
                , Map.lookup (offsetVar name) is == Just (exactly 0)
                , not (lowerLinAtLeast fs 0 (size `linMinus` known)) -> Nothing
            _ -> return (setNewPointer name (newOrigin name fe) (Size size) fs)

narrowed :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrowed _ _ _ Unreached = Unreached
narrowed ctx truth (Fix node) facts = case node of
    ParenExpr e -> narrow ctx truth e facts
    UnaryExpr C.UopNot e -> narrow ctx (not truth) e facts
    BinaryExpr a C.BopAnd b
        -- Pure conjunction of @!=@ checks: iterate to fixpoint so trimming one
        -- endpoint enables trimming the next (e.g. @x != -1 && x != -2@ when
        -- @x >= -2@).
        | truth, all isUnequal conjuncts -> settleUnequal (length conjuncts) facts
        | truth     -> narrow ctx True b (narrow ctx True a facts)
        | otherwise -> joinFacts (sizeHints ctx) (narrow ctx False a facts) (narrow ctx False b facts)
      where
        conjuncts = andOf a ++ andOf b
        andOf x = case unFix (unParen x) of
            BinaryExpr l C.BopAnd r -> andOf l ++ andOf r
            _                       -> [x]
        isUnequal x = case unFix (unParen x) of
            BinaryExpr _ C.BopNe _ -> changesNothing x
            _                      -> False
        settleUnequal n fs =
            let fs' = foldl' (flip (narrow ctx True)) fs conjuncts
            in if n <= 1 || fs' == fs then fs' else settleUnequal (n - 1 :: Int) fs'
    BinaryExpr a C.BopOr b
        | truth     -> joinFacts (sizeHints ctx) (narrow ctx True a facts) (narrow ctx True b facts)
        | otherwise -> narrow ctx False b (narrow ctx False a facts)
    -- Handle @p == nullptr@ / @p != nullptr@ checks.
    BinaryExpr a op b
        | op `elem` [C.BopEq, C.BopNe], isNullptr b -> nullAs (truth == (op == C.BopEq)) a
        | op `elem` [C.BopEq, C.BopNe], isNullptr a -> nullAs (truth == (op == C.BopEq)) b
    -- Compare integers in the common type. This is valid if conversion
    -- preserves both values or, for @==@, if the operand range span is below
    -- @2^bits@ of the common type.
    BinaryExpr a op b
        | Just op' <- comparison op
        , let op'' = if truth then op' else negateCmp op'
        , let ia = intValue ctx facts a
        , let ib = intValue ctx facts b
        , let t = commonType <$> ivType ia <*> ivType ib
        , all (\iv -> keepsValue (ivType iv) t (ivRange iv)) [ia, ib] || op'' == CEq && closer t [ia, ib] ->
        let -- Narrow a variable+constant side (and linearly linked variables),
            -- then add the linear comparison inequalities.
            withBounds = case (exactForm ia >>= single, exactForm ib >>= single) of
                (Just (v, k), _) -> boundWithRelated v (shiftRange (negate k) (ivRange ib)) op'' facts
                (_, Just (v, k)) -> boundWithRelated v (shiftRange (negate k) (ivRange ia)) (flipCmp op'') facts
                _                -> facts
        in case (exactForm ia, exactForm ib) of
            (Just fa, Just fb) -> equated op'' fa fb (none op'' fa fb (foldl' (flip addIneq) withBounds (compared op'' (fa `linMinus` fb) ++ unequal op'' (fa `linMinus` fb))))
            _                  -> withBounds
    -- Apply argument range guarantees when an 'envTrue' predicate returns true.
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | truth, Just checked <- Map.lookup f (envTrue (fcEnv ctx)), Just sig <- Map.lookup f (envFunctions (fcEnv ctx)) ->
            foldl' (given sig args) facts (Map.toList checked)
    _ | maybe False isPointerType (exprType ctx (Fix node)) -> nullAs (not truth) (Fix node)
    -- Treat a bare integer variable or path condition as @x != 0@.
    _ | isJust (readPathOf (Fix node)), isJust (exprType ctx (Fix node) >>= integerType (fcEnv ctx)) ->
        narrow ctx truth (Fix (BinaryExpr (Fix node) C.BopNe (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.IdVar "0"))))) facts
    _ -> facts
  where
    nullAs isNull p = sentinel isNull p (marked isNull p (lengthless isNull p))
    -- If @*q != nullptr@ (or @q[i] != nullptr@) for a pointer into a
    -- sentinel-terminated @const@ local array with literal @nullptr@ at element
    -- @k@, the accessed offset cannot equal @k@.
    sentinel isNull p fs
        | not isNull
        , Just (o, off) <- indexed p
        , Just k <- Map.lookup o (fcSentinels ctx)
        , Just (v, c) <- single (normalise fs off)
        = boundWithRelated v (exactly (k - c)) CNe fs
        | otherwise = fs
    indexed x = case unFix (unParen x) of
        UnaryExpr C.UopDeref q -> (\(o, off, _) -> (o, off)) <$> cursorOf ctx facts q
        ArrayAccess q ix -> do
            (o, off, _) <- cursorOf ctx facts q
            i <- formOf ctx facts ix
            return (o, off `linPlus` i)
        _ -> Nothing
    -- Resolve the 'nullVar' indicator for a call-returned pointer and tighten
    -- variables linked to it ('nonNullGiven').
    marked isNull p fs = case (placeOf ctx p, fs) of
        (Just v, Facts{fInts = is, fIneqs = ineqs}) | Map.member (nullVar v) is ->
            let z = nullVar v
                fs' = setRange z (exactly (if isNull then 1 else 0)) fs
                related = nub [ w | cg <- Map.keys ineqs, let g = coeffsMap cg, Map.member z g, w <- Map.keys g, w /= z ]
            in foldl' (\acc w -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts acc)) (rangeOfLin acc (linVar w))) acc) fs' related
        _ -> fs
    -- If a parameter or paired buffer at offset 0 of the original origin is
    -- null, the paired length must be 0. Allocations use a distinct origin,
    -- because a failed allocation says nothing about the requested size.
    lengthless isNull p
        | isNull
        , Just v <- placeOf ctx p
        , Just (Pointer o (Size (Lin vars 0))) <- Map.lookup v (fPointers facts)
        , o == arrayOrigin v
        , [(len, 1)] <- Map.toList vars
        , not ("size(" `T.isPrefixOf` len)
        , Map.lookup (offsetVar v) (fInts facts) == Just (exactly 0)
        = addIneq (linScale (-1) (linVar len)) facts
        | otherwise = facts
    -- Values separated by less than @2^w@ are equal after @w@-bit conversion
    -- iff they were already equal.
    closer t ivs =
        let ranges = [ maybe id (intersectRange . itCanHold) (ivType iv) (ivRange iv) | iv <- ivs ]
        in case (traverse rLow ranges, traverse rHigh ranges) of
            (Just los, Just his) -> maximum his - minimum los < 2 ^ fewestBits t
            _                    -> False
    -- Apply an 'envTrue' range @r@ to an argument of the form @v + c@ when
    -- parameter conversion preserves its value.
    given sig args fs (k, r)
        | Just arg <- lookup k (zip [0 ..] args)
        , Just (Just param) <- lookup k (zip [0 ..] (sigParams sig))
        , let iv = intValue ctx fs arg
        , keepsValue (ivType iv) (integerType (fcEnv ctx) (paramType param)) (ivRange iv)
        , Just (v, c) <- exactForm iv >>= single
        = boundWithRelated v (shiftRange (negate c) r) CEq fs
        | otherwise = fs
    -- Match @v + c@.
    single (Lin vars c) = case Map.toList vars of
        [(v, 1)] -> Just (v, c)
        _        -> Nothing
    shiftRange k (Range lo hi) = Range ((+ k) <$> lo) ((+ k) <$> hi)
    -- Record @v == w + (cb - ca)@ when equating two @var + const@ forms.
    equated cmp (Lin va ca) (Lin vb cb) fs
        | cmp == CEq, [(v, 1)] <- Map.toList va, [(w, 1)] <- Map.toList vb, v /= w = equate v w (cb - ca) fs
    equated _ _ _ fs = fs
    -- Resolve a 'noneVar' indicator when @v@ is compared to sentinel @k@
    -- ('unlessNone').
    none cmp fa fb fs
        | cmp `elem` [CEq, CNe]
        , Just (v, k) <- case (Map.toList (linVars fa), Map.toList (linVars fb)) of
            ([(x, 1)], []) | linConst fa == 0 -> Just (x, linConst fb)
            ([], [(x, 1)]) | linConst fb == 0 -> Just (x, linConst fa)
            _                                 -> Nothing
        , let z = noneVar v k
        , Facts{fIneqs = ineqs} <- fs
        , Map.lookup (mkCoeffs (Map.fromList [(v, 1), (z, negate k)])) ineqs == Just 0 =
            settle z (if cmp == CEq then 1 else 0) fs
        | otherwise = fs
    -- Refine @f != 0@ to @f >= 1@ (if @f >= 0@) or @f <= -1@ (if @f <= 0@).
    unequal cmp f
        | cmp /= CNe = []
        | lowerLinUpTo facts 1 f == Just 0 = [f `linMinus` linConstant 1]
        | lowerLinUpTo facts 1 (linScale (-1) f) == Just 0 = [linScale (-1) f `linMinus` linConstant 1]
        | otherwise = []
    -- Encode @f <cmp> 0@ as linear forms constrained to be >= 0.
    compared cmp f = case cmp of
        CGe -> [f]
        CGt -> [f `linMinus` linConstant 1]
        CLe -> [linScale (-1) f]
        CLt -> [linScale (-1) f `linMinus` linConstant 1]
        CEq -> [f, linScale (-1) f]
        CNe -> []
    -- Propagate a bound on @v@ to its linear root (@v = root + c@) and sibling
    -- variables (@u = root + d@, hence @u = v - c + d@).
    boundWithRelated v r cmp fs =
        let linear = case fs of
                Unreached -> Map.empty
                _         -> fLinear fs
            (root, offset) = fromMaybe (v, 0) (Map.lookup v linear)
            related = [ (root, negate offset) | root /= v ]
                   ++ [ (u, d - offset) | (u, (w, d)) <- Map.toList linear, w == root, u /= v ]
        in foldl' (\acc (x, c) -> bound x (shiftRange c r) cmp acc) (bound v r cmp fs) related
    bound v (Range lo hi) cmp fs =
        let current = placeRange ctx v fs
            -- For @!=@, only trim an endpoint when comparing against a single
            -- value.
            point = if lo == hi then lo else Nothing
            newLow = case cmp of
                CGt                                           -> (+ 1) <$> lo
                CGe                                           -> lo
                CEq                                           -> lo
                CNe | Just k <- point, rLow current == Just k -> Just (k + 1)
                _                                             -> Nothing
            newHigh = case cmp of
                CLt -> subtract 1 <$> hi
                CLe -> hi
                CEq -> hi
                CNe | Just k <- point, rHigh current == Just k -> Just (k - 1)
                _   -> Nothing
        in setRange v (intersectRange current (Range newLow newHigh)) fs

------------------------------------------------------------------------------
-- Checking calls
------------------------------------------------------------------------------

-- | A check failure discovered during buffer size analysis.
data Failure = Failure
    { flLoc         :: Maybe (Lexeme Text)
    , flKind        :: FailureKind
    , flKnown       :: Maybe Integer
    , flRequirement :: Maybe (Text, Integer)
      -- ^ Return the variable constraining the check and the minimum value
      -- required for that variable.
    , flDeficit     :: Maybe (Lin, Lin)
      -- ^ @(availableSize, requiredSize)@ as linear expressions, used to infer
      -- buffer requirements on caller-supplied parameters ('sizeName').
    }

-- | Classification of a buffer-size or safety check failure.
data FailureKind
    = TooShort Text Int Integer
      -- ^ Argument @i@ (1-based) to @f@ lacks the required element count
      -- ('ArgumentTooShort').
    | TooSmall Text Int Integer
      -- ^ Integer argument @i@ (1-based) to @f@ is below the required minimum
      -- ('ArgumentTooSmall').
    | TooBig Text Int Integer
      -- ^ Integer argument @i@ (1-based) to @f@ exceeds the allowed maximum
      -- ('ArgumentTooBig').
    | PointsTooHigh Text Int Integer
      -- ^ Argument @i@ (1-based) to @f@ points to an integer exceeding the
      -- allowed maximum ('PointeeTooBig').
    | Unbalanced Text [(Integer, Int)] Integer
      -- ^ Linear combination of 1-based integer arguments to @f@ plus constant
      -- @c@ may be negative ('ArgumentsUnbalanced').
    | ShorterThanLength Text Int Int (Maybe Integer)
      -- ^ Buffer argument @i@ to @f@ may be shorter than length argument @j@
      -- (with optional upper bound on @j@) ('ArgumentShorterThanLength').
    | ShorterThanNeeded Text Int (Maybe Integer)
      -- ^ Buffer argument @i@ to @f@ may be shorter than required (with
      -- optional upper bound on required size) ('ArgumentShorterThanNeeded').
    | EachShorterThanNeeded Text Int (Maybe Integer)
      -- ^ Pointer-array argument @i@ to @f@ may contain buffers shorter than
      -- required ('PointersShorterThanNeeded').
    | PairShorterThanLength Pair (Maybe Integer)
      -- ^ Paired buffer may be shorter than its length field (with optional
      -- upper bound on length) ('BufferShorterThanLength').
    | CountOverCapacity Text Text
      -- ^ Count field may exceed the paired capacity field
      -- ('CountAboveCapacity').
    | AssertFails Text
      -- ^ Assertion condition cannot be proved ('AssertMayFail').
    | PreconditionFails Text Text
      -- ^ Entry assertion precondition of @f@, instantiated with call
      -- arguments, cannot be proved ('PreconditionMayFail').
    | ToUnsigned Text Text Range
      -- ^ Signed expression @what@ converted to unsigned type @ty@ may be
      -- negative ('NegativeToUnsigned').
    | ToSigned Text Text Range
      -- ^ Unsigned expression @what@ converted to signed type @ty@ may exceed
      -- @ty@'s maximum ('TooBigForSigned').
    | OutOfBounds Text Text Range
      -- ^ Index @ix@ into @arr@ (range @r@) may exceed bounds
      -- ('IndexOutOfBounds').
    | MovedPast Text Text Range
      -- ^ Pointer @ptr@ advanced by @by@ (range @r@) may pass the buffer end
      -- ('PointerPastEnd').
    | Overflows (Maybe Integer) (Maybe Integer) Integer Integer
      -- ^ Signed arithmetic result @[lo, hi]@ may overflow type bounds
      -- @[least, most]@ ('SignedOverflow').
    | DivByZero Text
      -- ^ Divisor may be zero ('DivisionByZero').
    | DivOverflow Text
      -- ^ Signed division or remainder may overflow ('DivisionOverflow').
    | BadShift Text Range Integer
      -- ^ Shift operand or count is out of range ('InvalidShift').
    | HeldOutOfBounds Text Text Text Range
      -- ^ Value @v@ (range @r@) inserted into lookup table @t@ may be out of
      -- bounds for buffer @b@ ('HeldIndexOutOfBounds').
    | HeldUnfollowed Text Text Text
      -- ^ Lookup table @t@ (indexing buffer @b@) escapes to untracked context
      -- @f@ ('HeldNotFollowed').
    | HeldShrinks Text Text Text
      -- ^ Buffer @b@ length @l@ may shrink while lookup table @t@ still stores
      -- indices into @b@ ('HeldBufferShrinks').

failureError :: FilePath -> Failure -> ErrorInfo p
failureError file fl =
    ErrorInfo (flLoc fl) [InFile file] err []
  where
    u = unscopeStatic
    err = case flKind fl of
        TooShort f i needed            -> ArgumentTooShort (u f) i needed (flKnown fl)
        TooSmall f i needed            -> ArgumentTooSmall (u f) i needed (flKnown fl)
        TooBig f i most                -> ArgumentTooBig (u f) i most (flKnown fl)
        PointsTooHigh f i most         -> PointeeTooBig (u f) i most (flKnown fl)
        Unbalanced f terms c           -> ArgumentsUnbalanced (u f) terms c (flKnown fl)
        ShorterThanLength f i j most   -> ArgumentShorterThanLength (u f) i j (flKnown fl) most
        ShorterThanNeeded f i most     -> ArgumentShorterThanNeeded (u f) i (flKnown fl) most
        EachShorterThanNeeded f i most -> PointersShorterThanNeeded (u f) i (flKnown fl) most
        PairShorterThanLength pr most  -> BufferShorterThanLength (u (prBuffer pr)) (u (prLength pr)) (flKnown fl) most
        CountOverCapacity c capacity   -> CountAboveCapacity (u c) (u capacity)
        HeldOutOfBounds v t b r        -> HeldIndexOutOfBounds (u v) (u t) (u b) (rLow r) (rHigh r)
        HeldUnfollowed f t b           -> HeldNotFollowed (u f) (u t) (u b)
        HeldShrinks l t b              -> HeldBufferShrinks (u l) (u t) (u b)
        Overflows lo hi least most     -> SignedOverflow lo hi least most
        DivByZero what                 -> DivisionByZero (u what)
        DivOverflow what               -> DivisionOverflow (u what)
        BadShift what r width          -> InvalidShift (u what) (rLow r) (rHigh r) width
        AssertFails cond               -> AssertMayFail (u cond)
        PreconditionFails f cond       -> PreconditionMayFail (u f) (u cond)
        OutOfBounds arr ix r           -> IndexOutOfBounds (u arr) (u ix) (flKnown fl) (rLow r) (rHigh r)
        MovedPast ptr by r             -> PointerPastEnd (u ptr) (u by) (flKnown fl) (rLow r) (rHigh r)
        ToUnsigned what ty r           -> NegativeToUnsigned (u what) ty (rLow r)
        ToSigned what ty r             -> TooBigForSigned (u what) ty (rHigh r)

-- | Map a compound assignment operator to its underlying binary operator.
assignToBinOp :: C.AssignOp -> Maybe C.BinaryOp
assignToBinOp = \case
    C.AopEq     -> Nothing
    C.AopMul    -> Just C.BopMul
    C.AopDiv    -> Just C.BopDiv
    C.AopMod    -> Just C.BopMod
    C.AopPlus   -> Just C.BopPlus
    C.AopMinus  -> Just C.BopMinus
    C.AopBitAnd -> Just C.BopBitAnd
    C.AopBitOr  -> Just C.BopBitOr
    C.AopBitXor -> Just C.BopBitXor
    C.AopLsh    -> Just C.BopLsh
    C.AopRsh    -> Just C.BopRsh

-- | Collect all buffer-size, bounds, conversion, assertion, and pair-invariant
-- failures in a statement.
checkStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
checkStmt _ Unreached _ = []
checkStmt _ _ (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ assume))) _))))
    -- Branch conditions are checked where evaluated, not at CFG assume nodes.
    | "__tokstyle_assume_" `T.isPrefixOf` assume = []
checkStmt ctx facts stmt =
    assertFailures ctx facts stmt
    ++ heldFailures ctx facts stmt
    ++ concat [ callFailures ctx fs call | (fs, call) <- callsWithFacts ctx facts stmt ]
    ++ concat [ indexFailures ctx fs a i addr | (fs, addr, Fix (ArrayAccess a i)) <- evaluated ]
    -- Dereferences (@*p@ and @p->f@) of a buffer with a known size must be in
    -- bounds (at least 1 element remaining, or 0 for @&(*p)@).
    ++ concat [ derefFailures fs (unParen p) addr | (fs, addr, Fix (UnaryExpr C.UopDeref p)) <- evaluated ]
    ++ concat [ derefFailures fs (unParen p) False | (fs, _, Fix (PointerAccess p _)) <- evaluated ]
    -- Pointer addition/increment (@p + i@, @p += i@, @++p@) and subtraction/
    -- decrement (@p - i@, @p -= i@, @--p@) must stay within @[0, size]@.
    ++ concat [ map moved (indexFailures ctx fs p i True)
              | (fs, _, Fix (BinaryExpr a C.BopPlus b)) <- evaluated
              , (p, i) <- [ (a, b) | pointerSide ctx fs a ] ++ [ (b, a) | not (pointerSide ctx fs a), pointerSide ctx fs b ] ]
    ++ concat [ map moved (indexFailures ctx fs lhs rhs True)
              | (fs, _, Fix (AssignExpr lhs C.AopPlus rhs)) <- evaluated
              , pointerSide ctx fs lhs ]
    ++ concat [ map moved (indexFailures ctx fs x oneNode True)
              | (fs, _, Fix (UnaryExpr C.UopIncr x)) <- evaluated
              , pointerSide ctx fs x ]
    ++ concat [ minusFailures fs a b
              | (fs, _, Fix (BinaryExpr a C.BopMinus b)) <- evaluated
              , pointerSide ctx fs a, not (pointerSide ctx fs b) ]
    ++ concat [ minusFailures fs lhs rhs
              | (fs, _, Fix (AssignExpr lhs C.AopMinus rhs)) <- evaluated
              , pointerSide ctx fs lhs ]
    ++ concat [ minusFailures fs x oneNode
              | (fs, _, Fix (UnaryExpr C.UopDecr x)) <- evaluated
              , pointerSide ctx fs x ]
    ++ concat [ conversionFailures ctx fs (typeOfDecl ty) (showNodePlain ty) e | (fs, _, Fix (CastExpr ty e)) <- evaluated, not (modularDifference ctx (typeOfDecl ty) e) ]
    -- Implicit conversions in assignments (plain and compound), call arguments,
    -- returns, variable initializers, and compound literals.
    ++ concat [ conversionFailures ctx fs t (ctName t) rhs | (fs, _, Fix (AssignExpr lhs C.AopEq rhs)) <- evaluated, Just t <- [exprType ctx lhs] ]
    ++ concat [ conversionFailures ctx fs t (ctName t) (Fix (BinaryExpr lhs bop rhs))
              | (fs, _, Fix (AssignExpr lhs op rhs)) <- evaluated
              , Just bop <- [assignToBinOp op]
              , not (pointerSide ctx fs lhs)
              , Just t <- [exprType ctx lhs]
              , isJust (integerType (fcEnv ctx) t) ]
    ++ concat [ initConversions fs (typeOfDecl ty) [] e | (fs, _, Fix (CompoundLiteral ty e)) <- evaluated ]
    ++ concat [ conversionFailures ctx fs (paramType param) (ctName (paramType param)) arg
              | (fs, _, Fix (FunctionCall f args)) <- evaluated
              , Just (_, sig) <- [signatureOf ctx f]
              , (Just param, arg) <- zip (sigParams sig) args ]
    ++ case unFix stmt of
        Return (Just e) | Just (L _ _ name) <- fcLoc ctx, Just sig <- Map.lookup name (envFunctions (fcEnv ctx)) ->
            conversionFailures ctx facts (sigReturn sig) (ctName (sigReturn sig)) e
        VarDeclStmt (Fix (VarDecl ty _ ds)) (Just e) -> initConversions facts (typeOfDecl ty) ds e
        _ -> []
    -- Check buffer/length pairs at visibility boundaries: pairs reachable by
    -- calls, outliving pairs rooted at variables about to be overwritten, and
    -- all outliving pairs on function return.
    ++ concat [ checkPairs ctx facts (getLexeme f) prs | (f, prs) <- called ]
    ++ concat [ checkPairs ctx facts (Just l) (unseen (filter prOutlives (pairsTouching ctx (pathsWith ctx v))))
              | l@(L _ _ v) <- concatMap assigned exprs ]
    ++ case unFix stmt of
        Return mExpr -> checkPairs ctx facts ((mExpr >>= getLexeme) <|> fcLoc ctx) (unseen (filter prOutlives (fcPairs ctx)))
        _            -> []
  where
    evaluated = evaluatedWithFacts ctx facts stmt
    exprs = statementExprs stmt
    zeroNode = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))
    oneNode = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "1"))
    initConversions fs ty ds e = go (length ds) ty e
      where
        env = fcEnv ctx
        go extra ty' x =
            let t = resolveType env ty'
                dims = extra + length (ctDims t)
            in case unFix x of
                InitialiserList es
                    | dims > 0 ->
                        let t' = if extra > 0 then ty' else t { ctDims = drop 1 (ctDims t) }
                        in concatMap (go (max 0 (extra - 1)) t') es
                    | ctPointers t == 0
                    , Just order <- Map.lookup (ctName t) (envFieldOrder env)
                    , Just fields <- Map.lookup (ctName t) (envStructs env) ->
                        concat [ go 0 ft e' | (f, e') <- zip order es, Just ft <- [Map.lookup f fields] ]
                    | otherwise -> []
                _ | dims == 0 -> conversionFailures ctx fs ty' (ctName ty') x
                  | otherwise -> []
    derefFailures fs p addr = case sizeOf ctx fs p of
        Just NullPointer -> []
        Just _           -> indexFailures ctx fs p zeroNode addr
        Nothing          -> []
    minusFailures fs p i = case cursorOf ctx fs p of
        Just (_, _, NullPointer) -> []
        Just (_, off, Size base) ->
            let staysAfterStart = holdsLength fs (Just (Size off)) (formOf ctx fs i) r
                staysBeforeEnd = maybe False (>= 0) (rLow r)
                    || holdsLength fs (Just (Size (base `linMinus` off))) (linScale (-1) <$> formOf ctx fs i) negR
                known = max 0 <$> lowerLin fs (base `linMinus` off)
            in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
               | not (staysAfterStart && staysBeforeEnd) ]
        Just (_, off, Strided _ base) ->
            let staysAfterStart = holdsLength fs (Just (Size off)) (formOf ctx fs i) r
                staysBeforeEnd = maybe False (>= 0) (rLow r)
                known = max 0 <$> lowerLin fs base
            in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
               | not (staysAfterStart && staysBeforeEnd) ]
        Nothing -> case sizeOf ctx fs p of
            Just NullPointer -> []
            Just sz ->
                let staysAfterStart = maybe False (<= 0) (rHigh r)
                    staysBeforeEnd = maybe False (>= 0) (rLow r)
                        || holdsLength fs (Just sz) (linScale (-1) <$> formOf ctx fs i) negR
                    known = max 0 <$> lowerBound fs sz
                in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
                   | not (staysAfterStart && staysBeforeEnd) ]
            Nothing ->
                [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) Nothing Nothing Nothing
                | r /= exactly 0 ]
      where
        r = rangeOf ctx fs i
        negR = rangeArith C.BopMinus (exactly 0) r
        byName = "-" <> showNodePlain (unParen i)
    moved fl = case flKind fl of
        OutOfBounds p i r -> fl { flKind = MovedPast p i r }
        _                 -> fl
    called = [ (f, pairsTouching ctx (callReach ctx call)) | call@(f, _) <- callsIn exprs ]
    unseen = filter (`notElem` concatMap snd called)
    assigned (Fix n) = case n of
        AssignExpr (Fix (VarExpr l)) _ _      -> [l]
        UnaryExpr C.UopIncr (Fix (VarExpr l)) -> [l]
        UnaryExpr C.UopDecr (Fix (VarExpr l)) -> [l]
        _                                     -> []

------------------------------------------------------------------------------
-- Lookup tables
------------------------------------------------------------------------------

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

-- | Build an AST expression for a lookup table's element-count field (paired
-- with 'hiArray'), starting from any field access on the enclosing struct.
tableCount :: FunctionCtx Text -> C.Node (Lexeme Text) -> HeldIndex -> Maybe (C.Node (Lexeme Text))
tableCount ctx x hi = do
    let table = sibling x (hiField hi)
    t <- resolveType (fcEnv ctx) <$> exprType ctx table
    c <- listToMaybe [ c | pr <- Map.findWithDefault [] (ctName t) (envPairs (fcEnv ctx)), fpBuffer pr == hiArray hi, Just c <- [fpCount pr] ]
    let name = L (C.AlexPn 0 0 0) C.IdVar c
    Just (Fix (if ctPointers t == 0 then MemberAccess table name else PointerAccess table name))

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
heldGiven ctx stmt facts = case binding of
    Just (v, Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args))
        | Facts{} <- facts
        , Just (HeldReturn k fs e none) <- Map.lookup g (envHeldReturns (fcEnv ctx))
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
            in foldl' below ranged tables
    _ -> facts
  where
    binding = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just c)            -> Just (v, unCast c)
        ExprStmt (Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq c)) -> Just (v, unCast c)
        _                                                             -> Nothing
    unCast c = case unParen c of
        Fix (CastExpr _ x) -> unCast x
        x                  -> x

-- | Check lookup-table invariants in a statement: inserted indices must be in
-- bounds, the table must not escape or be overwritten untracked, and indexed
-- buffers must not shrink while the table is non-empty.
heldFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
heldFailures ctx facts stmt =
    concat [ puts fs fe args | (fs, _, Fix (FunctionCall fe args)) <- evaluated ]
    ++ [ failure (getLexeme e) (HeldUnfollowed "" (showNodePlain x) (buffer x hi))
       | (_, _, e@(Fix (UnaryExpr C.UopAddress x))) <- evaluated
       , e `notElem` given
       , Just (f, tables) <- [tableField ctx x]
       , hi <- tables, hiField hi == f ]
    ++ [ failure (getLexeme lhs) (HeldUnfollowed "" (showNodePlain x) (buffer x hi))
       | (_, _, Fix (AssignExpr lhs _ _)) <- evaluated
       , x <- subnodes lhs
       , Just (f, tables) <- [tableField ctx x]
       , hi <- tables, hiField hi == f ]
    ++ [ failure (getLexeme x) (HeldShrinks (showNodePlain x) (showNodePlain (sibling x (hiField hi))) (buffer x hi))
       | (fs, _, n) <- evaluated
       , Just (x, grows) <- [changedLength fs n]
       , Just (l, tables) <- [tableField ctx x]
       , hi <- tables, hiLength hi == l
       , not grows
       , not (emptied fs x hi) ]
  where
    -- An empty lookup table (count == 0) holds no indices; shrinking is safe.
    emptied fs x hi = maybe False (\count -> rangeOf ctx fs count == exactly 0) (tableCount ctx x hi)
    evaluated = evaluatedWithFacts ctx facts stmt
    given = [ a | (_, _, Fix (FunctionCall _ args)) <- evaluated, a <- args ]
    failure loc kind = Failure loc kind Nothing Nothing Nothing
    buffer x hi = showNodePlain (sibling x (hiBuffer hi))
    -- Modified lvalue paired with whether the update is non-decreasing.
    changedLength fs (Fix n) = case n of
        AssignExpr lhs C.AopEq rhs -> Just (lhs, maybe False (\r -> maybe False (\l -> provedNonNegative fs (r `linMinus` linVar l)) (placeOf ctx lhs)) (formOf ctx fs rhs))
        AssignExpr lhs C.AopPlus rhs -> Just (lhs, maybe False (>= 0) (rLow (rangeOf ctx fs rhs)))
        AssignExpr lhs _ _ -> Just (lhs, False)
        UnaryExpr C.UopIncr x -> Just (x, True)
        UnaryExpr C.UopDecr x -> Just (x, False)
        UnaryExpr C.UopAddress x -> Just (x, False)
        _ -> Nothing
    -- Check calls receiving @&table@: verify inserted index arguments against
    -- each indexed buffer's length, or reject calls not summarized in
    -- 'envHeldPuts'.
    puts fs fe args =
        [ fl
        | (i, Fix (UnaryExpr C.UopAddress x)) <- zip [0 ..] (map unParen args)
        , Just (f, tables) <- [tableField ctx x]
        , hi <- tables, hiField hi == f
        , fl <- case fe of
            Fix (VarExpr (L _ _ g)) | Just ps <- Map.lookup g (envHeldPuts (fcEnv ctx)) >>= Map.lookup (i, hiArray hi) ->
                [ failure (getLexeme v) (HeldOutOfBounds (showNodePlain v) (showNodePlain x) (buffer x hi) r)
                | j <- ps
                , Just v <- [lookup j (zip [0 ..] args)]
                , let r = rangeOf ctx fs v
                      inBounds = maybe False (>= 0) (rLow r) && case heldLength ctx x hi of
                          Just len -> holdsLength fs (Just (Size (linVar len))) ((`linPlus` linConstant 1) <$> formOf ctx fs v) (rangeArith C.BopPlus r (exactly 1))
                          Nothing  -> False
                , not inBounds ]
            _ -> [ failure (getLexeme fe) (HeldUnfollowed (showNodePlain fe) (showNodePlain x) (buffer x hi)) ]
        ]

-- | Dispatch a statement or expression according to C's evaluation rules:
-- unevaluated contexts ('SizeofExpr', nested 'CompoundStmt'), statement
-- header expressions, short-circuiting @&&@ ('True') / @||@ ('False') and
-- @?:@, or plain unconditional evaluation of the node.
stepEval
    :: a
    -> (C.Node (Lexeme Text) -> a)
    -> (Bool -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> a)
    -> (C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> a)
    -> (C.Node (Lexeme Text) -> a)
    -> C.Node (Lexeme Text)
    -> a
{-# INLINE stepEval #-}
stepEval onSkip onOnly onShort onBranch onPlain e@(Fix node) = case node of
    SizeofExpr _            -> onSkip
    CompoundStmt _          -> onSkip
    IfStmt c _ _            -> onOnly c
    WhileStmt c _           -> onOnly c
    DoWhileStmt _ c         -> onOnly c
    ForStmt i _ _ _         -> onOnly i
    SwitchStmt c _          -> onOnly c
    BinaryExpr a C.BopAnd b -> onShort True a b
    BinaryExpr a C.BopOr b  -> onShort False a b
    TernaryExpr c a b       -> onBranch c a b
    _                       -> onPlain e

-- | Test whether any evaluated subexpression satisfies @p@ (skipping
-- unevaluated @sizeof@ operands and nested statements).
anyEvaluated :: (C.Node (Lexeme Text) -> Bool) -> C.Node (Lexeme Text) -> Bool
{-# INLINE anyEvaluated #-}
anyEvaluated p = go
  where
    go = stepEval False go (\_ a b -> go a || go b) (\c a b -> go c || go a || go b)
        (\e@(Fix n) -> p e || any go n)

-- | Walk all evaluated subexpressions of a statement or expression, pairing
-- each node with 'True' when evaluated unconditionally and 'False' when
-- guarded by @&&@, @||@, or @?:@.
evaluatedExprs :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))]
evaluatedExprs e0 = go True e0 []
  where
    go always = stepEval id (go always) (\_ a b -> go always a . go False b) (\c a b -> go always c . go False a . go False b)
        (\e@(Fix n) rest -> (always, e) : foldr (go always) rest n)

-- | Walk evaluated subexpressions of a statement with path-sensitive 'Facts'
-- narrowed across @&&@, @||@, and @?:@, tracking address-of context (@&@)
-- and prepending @f addr facts expr@ at each node.
walkEvalFacts :: FunctionCtx Text -> (Bool -> Facts -> C.Node (Lexeme Text) -> [a] -> [a]) -> Facts -> C.Node (Lexeme Text) -> [a]
{-# INLINE walkEvalFacts #-}
walkEvalFacts ctx f facts0 e0 = go False facts0 e0 []
  where
    go _ Unreached _ rest = rest
    go addr facts e rest = stepEval rest (\c -> go False facts c rest)
        (\truth a b -> f addr facts e (go False facts a (go False (narrow ctx truth a facts) b rest)))
        (\c a b -> f addr facts e (go False facts c (go addr (narrow ctx True c facts) a (go addr (narrow ctx False c facts) b rest))))
        (\(Fix node) -> f addr facts e $ case node of
            UnaryExpr C.UopAddress x -> go True facts x rest
            ParenExpr x              -> go addr facts x rest
            _                        -> foldr (go False facts) rest node)
        e

-- | Function calls in a statement paired with path-sensitive 'Facts' refined
-- across @&&@, @||@, and @?:@.
callsWithFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(Facts, Call)]
callsWithFacts ctx = walkEvalFacts ctx $ \_ fs e rest -> case unFix e of
    FunctionCall f args -> (fs, (f, args)) : rest
    _                   -> rest

-- | Evaluated subexpressions of a statement (skipping unevaluated @sizeof@
-- operands), paired with path-sensitive 'Facts' and a flag indicating
-- address-of context (under @&@, where one-past-the-end indexing is valid).
evaluatedWithFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(Facts, Bool, C.Node (Lexeme Text))]
evaluatedWithFacts ctx = walkEvalFacts ctx (\addr fs e rest -> (fs, addr, e) : rest)

-- | Check that index @i@ into buffer @a@ is non-negative and strictly less
-- than the buffer's element count (or @<=@ when @addr@ is 'True').
indexFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool -> [Failure]
indexFailures ctx facts a i addr =
    [ Failure (getLexeme a) (OutOfBounds (showNodePlain a) (showNodePlain i) r) (max 0 <$> (size >>= lowerBound facts)) Nothing deficit
    | not (nonNegative && fits) ]
  where
    r = rangeOf ctx facts i
    size = sizeOf ctx facts a
    nonNegative = maybe False (>= 0) (rLow r)
    past = if addr then 0 else 1 :: Integer
    needed = linPlus (linConstant past) <$> formOf ctx facts i
    fits = holdsLength facts size needed (rangeArith C.BopPlus r (exactly past))
        || maybe False (\s -> holdsLength (typedFacts ctx facts s) size needed (rangeArith C.BopPlus r (exactly past))) (sizeLin size)
        || stridesFit
    sizeLin (Just (Size s)) = Just s
    sizeLin _               = Nothing
    -- Address-of at @n@ strides into a strided buffer is valid when @n <= len@.
    stridesFit = case size of
        Just (Strided s l) | addr, Just (n, _) <- stridesOf ctx facts s i -> provedNonNegative facts (l `linMinus` n)
        _ -> False
    -- Infer a parameter buffer deficit: if an unsized pointer parameter @p@ is
    -- indexed below the following integer parameter @n@, require @n@ elements;
    -- otherwise require the index (or an upper bound on it) expressed in terms
    -- of function parameters.
    deficit = listToMaybe (
        [ (l', normalise facts (linVar n `linPlus` rest))
        | nonNegative
        , Just (Size l) <- [size]
        , Just need <- [needed]
        , let l' = normalise facts l
        , (p, n) <- zip (fcArgs ctx) (drop 1 (fcArgs ctx))
        , let sz = sizeName p
        , Map.lookup sz (linVars l') == Just 1
        , let rest = l' `linMinus` linVar sz
        , maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup n (fcTypes ctx))
        , lowerLinAtLeast facts 0 (linVar n `linPlus` rest `linMinus` need)
        ] ++
        [ (l', need')
        | nonNegative
        , Just (Size l) <- [size]
        , let l' = normalise facts l
        , any (\p -> Map.lookup (sizeName p) (linVars l') == Just 1) (fcArgs ctx)
        , need <- maybeToList needed ++ [ linPlus (linConstant past) u | u <- upperForms facts (intValue ctx facts i) ]
        , need' <- let n' = normalise facts need in n' : inArgs ctx facts n'
        , not (Map.null (linVars need'))
        , all (`elem` fcArgs ctx) (Map.keys (linVars need'))
        ])

-- | Find the tightest non-constant linear upper bound on @l@ expressed purely
-- in terms of the function's parameters ('boundsIn'). Constants are excluded
-- so requirements stay symbolic unless explicitly bounded.
inArgs :: FunctionCtx Text -> Facts -> Lin -> [Lin]
inArgs ctx facts l
    | all own (Map.keys (linVars l)) = []
    | otherwise = take 1 (filter (not . Map.null . linVars) (boundsIn own facts (throughParams ctx facts l)))
  where
    own = (`elem` fcArgs ctx)

-- | Linear definition of @v@ from 'fDefs', if expressed purely in terms of
-- function parameters.
paramsSum :: FunctionCtx Text -> Facts -> Text -> Maybe Lin
paramsSum _ Unreached _ = Nothing
paramsSum ctx facts v = mfilter (all (`elem` fcArgs ctx) . Map.keys . linVars) (Map.lookup v (fDefs facts))

-- | Normalize a linear expression and substitute any variable with a
-- parameter-only definition ('paramsSum').
throughParams :: FunctionCtx Text -> Facts -> Lin -> Lin
throughParams ctx facts = substitute (\v -> fromMaybe (linVar v) (paramsSum ctx facts v)) . normalise facts

-- | Substitute call arguments for function parameters in an expression,
-- simplifying @(&x)->f@ to @x.f@ and @*&x@ to @x@.
putIn :: [(Text, C.Node (Lexeme Text))] -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
putIn given = go
  where
    go (Fix node) = case node of
        VarExpr (L _ _ v) | Just a <- lookup v given -> wrapped a
        PointerAccess x l | Just y <- addressOf (go x) -> Fix (MemberAccess y l)
        UnaryExpr C.UopDeref x | Just y <- addressOf (go x) -> y
        _ -> Fix (fmap go node)
    addressOf x = case unFix (unParen x) of
        UnaryExpr C.UopAddress y -> Just y
        _                        -> Nothing
    wrapped a = case unFix a of
        VarExpr{}       -> a
        LiteralExpr{}   -> a
        ParenExpr{}     -> a
        PointerAccess{} -> a
        MemberAccess{}  -> a
        ArrayAccess{}   -> a
        FunctionCall{}  -> a
        _               -> Fix (ParenExpr a)

-- | Strip outer parentheses from an expression.
unParen :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unParen (Fix (ParenExpr x)) = unParen x
unParen x                   = x

-- | Match intentional wraparound subtraction @(uintN_t)(a - b)@ where both
-- operands have that unsigned type (or are constants fitting in it), such as
-- sequence-number comparisons.
modularDifference :: FunctionCtx Text -> CType -> C.Node (Lexeme Text) -> Bool
modularDifference ctx ty e = case (unFix (unParen e), integerType env ty) of
    (BinaryExpr a C.BopMinus b, Just t) | not (itSigned t) -> all (\x -> ofType x || holdsConstant t x) [a, b]
    _                                                    -> False
  where
    env = fcEnv ctx
    ofType x = (resolveType env <$> exprType ctx (unParen x)) == Just (resolveType env ty)
    holdsConstant t x = case envConstRange env x of
        Range (Just k) (Just k') -> k == k' && isWithin k (itHolds t)
        _                        -> False
    isWithin k (Range lo hi) = maybe True (<= k) lo && maybe True (>= k) hi

-- | Check integer sign-changing conversions for value loss: signed to unsigned
-- when the value may be negative, and unsigned to signed when the value may
-- exceed the signed type's maximum.
conversionFailures :: FunctionCtx Text -> Facts -> CType -> Text -> C.Node (Lexeme Text) -> [Failure]
conversionFailures ctx facts ty written e =
    [ Failure (getLexeme e) (ToUnsigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , not (itSigned to)
    , Just from <- [ivType iv]
    , from /= to
    , itMayBeSigned from
    , not (maybe False (>= 0) (rLow (ivRange iv)))
    , not (maybe False (\l -> lowerLinAtLeast (typedFacts ctx facts l) 0 l) (exactForm iv))
    ] ++
    -- Unsigned-to-signed conversion must fit in the signed range guaranteed on
    -- every platform ('itHolds'), unless 'convertValue' recovers an exact form
    -- (e.g. round-tripping signed arithmetic performed in an unsigned type).
    [ Failure (getLexeme e) (ToSigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , itMayBeSigned to
    , Just from <- [ivType iv]
    , from /= to
    , not (itSigned from)
    , Just most <- [rHigh (itHolds to)]
    , not (maybe False (<= most) (rHigh (ivRange iv)))
    , not (maybe False (\l -> upperLinAtMost (typedFacts ctx facts l) most l) (exactForm iv))
    , isNothing (exactForm (convertValue ctx facts (Just to) iv))
    ]
  where
    env = fcEnv ctx
    iv = intValue ctx facts e
    -- Tighten range with relational inequalities (evaluated lazily on failure).
    r = maybe (ivRange iv) (\l -> intersectRange (ivRange iv) (rangeOfLin (typedFacts ctx facts l) l)) (exactForm iv)

-- | Check all callee parameter requirements, buffer sizes, and preconditions
-- at a call site.
callFailures :: FunctionCtx Text -> Facts -> Call -> [Failure]
callFailures ctx facts = check
  where
    env = fcEnv ctx
    check (f, args) = case signatureOf ctx f of
        Nothing -> []
        Just (name, sig) ->
            let requires = obliged envRequires (Map.unionWith intersectRange) Map.empty name
            in [ Failure (getLexeme f) (TooShort name i needed) known (requirement size needed) (deficit size (linConstant needed))
               | (i, Just param, arg) <- zip3 [1 ..] (sigParams sig ++ repeat Nothing) args
               -- Use the dimension's upper bound so platform-dependent array
               -- sizes require enough elements on every platform.
               , Just needed <- [case ctDims (paramType param) of
                                     (Range _ (Just n) : _) -> Just n
                                     _                      -> Nothing]
               -- Skip @nullptr@ arguments (checked separately for nullability).
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , not (case size of { Just (Size s) -> lowerLinAtLeast facts needed s; _ -> False })
               , let known = max 0 <$> (size >>= lowerBound facts)
               , maybe True (< needed) known
               ]
            -- Callee integer parameter lower/upper bounds ('envRequires').
            ++ [ Failure (getLexeme f) (TooSmall name (k + 1) needed) known (form >>= single needed) ((\l -> (normalise facts l, linConstant needed)) <$> form)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just needed <- [Map.lookup k requires >>= rLow]
               , let paramInt = param >>= integerType env . paramType
               , let known = rLow (convertedRange ctx facts paramInt arg)
               , let form = convertedForm ctx facts paramInt arg
               , maybe True (< needed) known
               , not (maybe False (\l -> lowerLinAtLeast facts needed l) form)
               ]
            ++ [ Failure (getLexeme f) (TooBig name (k + 1) most) known Nothing ((\l -> (linConstant most, normalise facts l)) <$> listToMaybe uppers)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just most <- [Map.lookup k requires >>= rHigh]
               , let paramInt = param >>= integerType env . paramType
               , let known = rHigh (convertedRange ctx facts paramInt arg)
               , let uppers = convertedUpper ctx facts paramInt arg
               , maybe True (> most) known
               , not (any (upperLinAtMost facts most) uppers)
               ]
            -- Callee upper bounds on pointed-to integers ('envPointsAtMost').
            ++ [ Failure (getLexeme f) (PointsTooHigh name (k + 1) most) known Nothing Nothing
               | (k, most) <- Map.toList (obliged envPointsAtMost (Map.unionWith min) Map.empty name)
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let iv = intValue ctx facts (pointee arg)
                     known = rHigh (ivRange iv)
               , maybe True (> most) known
               , not (any (upperLinAtMost facts most) (upperForms facts iv))
               ]
            -- Callee linear relations on integer arguments ('envRelations').
            ++ [ Failure (getLexeme f) (Unbalanced name terms c) (made >>= lowerLin facts) Nothing Nothing
               | Lin vars c <- obliged envRelations (\a b -> nub (a ++ b)) [] name
               , let made = leastOf sig args (Lin vars c)
               , not (maybe False (lowerLinAtLeast facts 0) made)
               , let terms = [ (n, k + 1) | (v, n) <- Map.toList vars, Just k <- [parseParamIndex v] ]
               ]
            ++ [ Failure (getLexeme f) (ShorterThanLength name (i + 1) (j + 1) most) known Nothing short
               | (i, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
               , Just j <- [paramLength param]
               , Just lenArg <- [lookup j (zip [0 ..] args)]
               , let lenInt = case drop j (sigParams sig) of
                         Just lenParam : _ -> integerType env (paramType lenParam)
                         _                 -> Nothing
               , Just (known, most, short) <- [shorterThan facts param lenInt arg lenArg]
               ]
            -- Callee inferred buffer size requirements ('envNeeds'),
            -- instantiated with call arguments. Deficits are propagated upward
            -- only when bounded more tightly than bare type maxima.
            ++ [ Failure (getLexeme f) (ShorterThanNeeded name (k + 1) most) (max 0 <$> (size >>= lowerBound facts)) Nothing
                     (deficit size =<< inParams [instantiate (boundedMost ctx facts) sig args need, instantiateUpper sig args need])
               | (k, needs) <- Map.toList (obliged envNeeds (Map.unionWith (\a b -> pruneNeeds (a ++ b))) Map.empty name)
               , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , let holds = maybe False (\n -> holdsLength facts size (Just n) (Range Nothing (upperLin facts n)))
               , let unmet = [ (need, needed) | need <- needs, let needed = instantiate (\t -> rHigh . convertedRange ctx facts t) sig args need
                                              , not (holds needed || holds (instantiateUpper sig args need)) ]
               , (need, _) : _ <- [unmet]
               , let most = maximum (map ((>>= \l -> upperLin (typedFacts ctx facts l) l) . snd) unmet)
               ]
            -- Same 'envNeeds' check for elements of pointer-array arguments.
            ++ [ Failure (getLexeme f) (EachShorterThanNeeded name (k + 1) most) (max 0 <$> (size >>= lowerBound facts)) Nothing
                     (deficit size =<< inParams [instantiate (boundedMost ctx facts) sig args need, instantiateUpper sig args need])
               | (key, needs) <- Map.toList (obliged envNeeds (Map.unionWith (\a b -> pruneNeeds (a ++ b))) Map.empty name)
               , Just k <- [eachAt key]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = eachSize ctx arg
               , let holds = maybe False (\n -> holdsLength facts size (Just n) (Range Nothing (upperLin facts n)))
               , let unmet = [ (need, needed) | need <- needs, let needed = instantiate (\t -> rHigh . convertedRange ctx facts t) sig args need
                                              , not (holds needed || holds (instantiateUpper sig args need)) ]
               , (need, _) : _ <- [unmet]
               , let most = maximum (map ((>>= \l -> upperLin (typedFacts ctx facts l) l) . snd) unmet)
               ]
            -- Entry-assert preconditions ('envPreconditions'), substituting
            -- call arguments for parameters under instantiated enclosing guards
            -- (failing immediately if a used argument has side effects).
            ++ [ Failure (getLexeme f) (PreconditionFails name (showNodePlain c)) Nothing Nothing short
               | (target, pc) <- case Map.lookup name (envThrough env) of
                     Just gs -> [ (Just g, pc) | g <- gs, pc <- Map.findWithDefault [] g (envPreconditions env) ]
                     Nothing -> [ (Nothing, pc) | pc <- Map.findWithDefault [] name (envPreconditions env) ]
                         -- Also check preconditions of every target function
                         -- matching a function-pointer type.
                         ++ [ (Nothing, pc) | g <- targetsOf (fcSummaries ctx) name, pc <- Map.findWithDefault [] g (envPreconditions env) ]
               , let given = zip (pcParams pc) args
                     used = [ a | (p, a) <- given, any (mentionsVar p) (pcCond pc : pcGuards pc) ]
                     fs = foldl' (flip guarded) (atSlot f target) (map (putIn given) (pcGuards pc))
               , (c, short) <- if all changesNothing' used
                                   then unheld ctx fs (putIn given (pcCond pc))
                                   else [ (putIn given (pcCond pc), Nothing) ]
               ]
    -- For an indexed callback table call, constrain the index to the slot
    -- range where target callback @g@ was registered ('callbackSlots').
    atSlot f target = fromMaybe facts $ do
        g <- target
        let reg = envRegistered env
        (b, st, cb) <- fieldAt env (fcTypes ctx) f
        guard (maybe False (Set.member cb) (Map.lookup st (rdStructs reg)))
        at <- case unFix (unParen b) of
            VarExpr (L _ _ v) | Map.member v (fcSlots ctx) -> Just (linVar (slotVar v))
            ArrayAccess _ ix                                -> exactForm (intValue ctx facts ix)
            _                                               -> Nothing
        r <- Map.lookup (st, Just g) (envSlots env)
        Range (Just lo) (Just hi) <- Just (maybe r (hull r) (Map.lookup (st, Nothing) (envSlots env)))
        return (addIneq (at `linMinus` linConstant lo) (addIneq (linConstant hi `linMinus` at) facts))
    pointee arg = case unFix arg of
        ParenExpr x              -> pointee x
        UnaryExpr C.UopAddress x -> x
        _                        -> Fix (UnaryExpr C.UopDeref arg)
    -- Short-circuit precondition guards on provably non-null arguments (e.g.
    -- @&x@, string literals, local arrays, or @_Nonnull@ parameters).
    guarded g fs = case unFix (unParen g) of
        BinaryExpr a C.BopEq b | isNullptr b && notNull a || isNullptr a && notNull b -> Unreached
        BinaryExpr a C.BopNe b | isNullptr b && notNull a || isNullptr a && notNull b -> fs
        UnaryExpr C.UopNot a | notNull a -> Unreached
        _ -> narrow ctx True g fs
    notNull e = case unFix (unParen e) of
        UnaryExpr C.UopAddress _      -> True
        LiteralExpr C.String _        -> True
        VarExpr (L _ _ v)             -> not (Set.member v (fcParams ctx)) && maybe False (not . null . ctDims) (Map.lookup v (fcTypes ctx))
                                         || Set.member v (fcNonnull ctx)
        _                             -> False
    -- Allow pure expressions and calls, rejecting assignments and ++/--.
    changesNothing' = go
      where
        go (Fix n) = case n of
            AssignExpr{}                                    -> False
            UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> False
            _                                               -> all go n
    -- Look up a callee obligation directly or combine across all targets of a
    -- function pointer type ('envThrough').
    obliged :: (Env -> Map Text v) -> (v -> v -> v) -> v -> Text -> v
    obliged field both none name = case Map.lookup name (envThrough env) of
        Just gs -> foldl' both none [ Map.findWithDefault none g (field env) | g <- gs ]
        Nothing -> Map.findWithDefault none name (field env)
    -- Instantiate a linear relation with call arguments, using worst-case
    -- (minimizing) range endpoints for arguments without an exact linear form.
    leastOf sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
                r = convertedRange ctx facts t arg
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then rLow r else rHigh r)
            return (sumSoFar `linPlus` term)
    -- Instantiate a buffer size requirement with call arguments, using
    -- worst-case (maximizing) range endpoints when an argument lacks an exact
    -- linear form.
    instantiate mostOf sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then mostOf t arg else rLow (convertedRange ctx facts t arg))
            return (sumSoFar `linPlus` term)
    -- Like 'instantiate', substituting a symbolic linear upper bound for
    -- positive-coefficient arguments that lack an exact form.
    instantiateUpper sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case (convertedForm ctx facts t arg, convertedUpper ctx facts t arg) of
                (Just l, _)        -> Just (linScale n l)
                (_, u : _) | n > 0 -> Just (linScale n u)
                _                  -> Nothing
            return (sumSoFar `linPlus` term)
    -- Prefer the first linear form expressed solely in function parameters.
    inParams ls0 =
        let given = map (throughParams ctx facts) (catMaybes ls0)
            ls = given ++ concatMap (inArgs ctx facts) given
        in listToMaybe ([ l | l <- ls, all (`elem` fcArgs ctx) (Map.keys (linVars l)) ] ++ ls)
    deficit size needed = case size of
        Just (Size l) -> Just (throughParams ctx facts l, throughParams ctx facts needed)
        _             -> Nothing
    -- Check whether buffer @arg@ is at least @lenArg@ elements long, returning
    -- @(knownSize, maxLen, deficit)@ on failure. Splits ternary lengths under
    -- their conditions, matches strided buffers, and reduces @n * sizeof(T)@
    -- byte lengths to element count @n@.
    shorterThan fs param lenInt arg lenArg = case unFix lenArg of
        _ | Unreached <- fs -> Nothing
        ParenExpr x -> shorterThan fs param lenInt arg x
        TernaryExpr c a b -> case catMaybes [ shorterThan (narrow ctx True c fs) param lenInt arg a
                                            , shorterThan (narrow ctx False c fs) param lenInt arg b ] of
            []    -> Nothing
            sides -> Just (minimum [ k | (k, _, _) <- sides ], maximum [ m | (_, m, _) <- sides ], Nothing)
        -- Check a strided buffer against a multiple of the stride.
        _ | Just (Strided s l) <- argumentSize ctx fs param arg, Just (n, r) <- stridesOf ctx fs s lenArg ->
            measured fs (Just (Size l)) [n] r Nothing
        _ | Just count <- elementCount param arg lenArg ->
            measured fs (sizeOf ctx fs arg <|> Just (elements 1)) (upperForms fs (intValue ctx fs count)) (rangeOf ctx fs count) (boundedMost ctx fs Nothing count)
          | otherwise ->
            measured fs (argumentSize ctx fs param arg) (convertedUpper ctx fs lenInt lenArg) (convertedRange ctx fs lenInt lenArg) (boundedMost ctx fs lenInt lenArg)
    measured fs size lenForms lenRange lenMost
        | size == Just NullPointer || any (\l -> holdsLength fs size l lenRange) (Nothing : map Just lenForms) = Nothing
        | otherwise = Just (max 0 <$> (size >>= lowerBound fs), rHigh lenRange, short)
      where
        short = case size of
            Just (Size l) -> (,) (takenOff (normalise fs l)) . normalise fs <$> (listToMaybe (given ++ lenForms) <|> linConstant <$> lenMost)
            _             -> Nothing
        -- Express a parameter buffer's remaining size purely in parameters by
        -- replacing any non-parameter offset (such as a loop counter) with an
        -- upper bound in parameters, so callers can be required to meet it.
        takenOff l = case [ sz | p <- fcArgs ctx, let sz = sizeName p, Map.lookup sz (linVars l) == Just 1 ] of
            [sz] | let off = linVar sz `linMinus` l
                 , not (all (`elem` fcArgs ctx) (Map.keys (linVars off)))
                 , u : _ <- [ u | u <- boundsIn (`elem` fcArgs ctx) fs off, all (`elem` fcArgs ctx) (Map.keys (linVars u)) ]
                 -> linVar sz `linMinus` u
            _ -> l
        -- Parameter-only upper bounds on the required length to propagate to
        -- callers.
        given = [ u | l <- lenForms, u <- l : boundsIn (`elem` fcArgs ctx) fs l, not (Map.null (linVars u)), all (`elem` fcArgs ctx) (Map.keys (linVars u)) ]
    -- Extract element count @n@ when a byte-buffer parameter receives a typed
    -- pointer @T *@ with length @n * sizeof(T)@.
    elementCount param arg lenArg = do
        t <- resolveType env <$> exprType ctx arg
        let element = elementOf t
        guard (isPointerType t && isByteType env (elementOf (resolveType env (paramType param))) && not (isByteType env element))
        case unFix lenArg of
            BinaryExpr a C.BopMul b
                | sizeOfType a == Just element -> Just b
                | sizeOfType b == Just element -> Just a
            _ -> Nothing
    sizeOfType (Fix n) = case n of
        ParenExpr x  -> sizeOfType x
        SizeofType t -> Just (resolveType env (typeOfDecl t))
        SizeofExpr x -> resolveType env <$> exprType ctx x
        _            -> Nothing
    -- Extract the single variable lower bound needed to satisfy @needed@.
    requirement (Just (Size l)) needed = single needed l
    requirement _ _                    = Nothing
    -- For @v + c >= needed@, return @(v, needed - c)@.
    single needed l = case normalise facts l of
        Lin vars c | [(v, 1)] <- Map.toList vars -> Just (v, needed - c)
        _                                        -> Nothing

-- | Check integer comparisons and flags inside an @assert@ and record deficits
-- as caller requirements on parameters. Skip entry-assert preconditions here;
-- 'callFailures' checks them at call sites.
assertFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
assertFailures ctx facts (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond]))))
    | Just (L _ _ name) <- fcLoc ctx
    , any ((== cond) . pcCond) (Map.findWithDefault [] name (envPreconditions (fcEnv ctx))) = []
    | otherwise = [ Failure (getLexeme c) (AssertFails (showNodePlain c)) Nothing Nothing short | (c, short) <- unheld ctx facts cond ]
assertFailures _ _ _ = []

-- | Conjuncts of an integer/flag condition that cannot be proved true (via
-- refutation, linear inequalities, or endpoint ranges), paired with any
-- single-inequality deficit.
unheld :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(C.Node (Lexeme Text), Maybe (Lin, Lin))]
unheld _ Unreached _ = []
unheld ctx facts cond =
    [ (c, short c)
    | c <- conjuncts cond
    , comparesIntegers c || isFlag c
    , narrow ctx False c facts /= Unreached
    , not (maybe False (\ls -> not (null ls) && all atLeast0 ls) (holding c))
    , not (ranged c)
    ]
  where
    -- Check whether the operands' interval ranges alone decide the comparison
    -- (incorporating global field ranges).
    ranged (Fix n) = case n of
        ParenExpr e -> ranged e
        BinaryExpr a op b | Just cmp <- comparison op ->
            let Range alo ahi = rangeOf ctx facts a
                Range blo bhi = rangeOf ctx facts b
                below x y = fromMaybe False ((<) <$> x <*> y)
                atMost x y = fromMaybe False ((<=) <$> x <*> y)
            in case cmp of
                CLt -> below ahi blo
                CLe -> atMost ahi blo
                CGt -> below bhi alo
                CGe -> atMost bhi alo
                CNe -> below ahi blo || below bhi alo
                CEq -> isJust alo && alo == ahi && alo == blo && alo == bhi
        _ -> False
    conjuncts (Fix n) = case n of
        ParenExpr e             -> conjuncts e
        BinaryExpr a C.BopAnd b -> conjuncts a ++ conjuncts b
        _                       -> [Fix n]
    comparesIntegers (Fix n) = case n of
        BinaryExpr a op b -> isJust (comparison op) && integer a && integer b
        _                 -> False
    integer e = not (pointerSide ctx facts e) && isJust (ivType (intValue ctx facts e))
    -- Integer variable or path used as a boolean condition (possibly negated).
    isFlag (Fix n) = case n of
        ParenExpr e          -> isFlag e
        UnaryExpr C.UopNot e -> isFlag e
        _                    -> integer (Fix n) && isJust (readPathOf (stripped (Fix n)))
    -- Linear expressions that must be >= 0 for the comparison to hold in its
    -- common promoted type (e.g. @b - a - 1@ for @a < b@).
    holding (Fix (BinaryExpr a op b)) = do
        t <- commonType <$> (promote <$> ivType (intValue ctx facts a)) <*> (promote <$> ivType (intValue ctx facts b))
        la <- convertedForm ctx facts (Just t) a
        lb <- convertedForm ctx facts (Just t) b
        return $ case op of
            C.BopLt -> [lb `linMinus` la `linMinus` linConstant 1]
            C.BopLe -> [lb `linMinus` la]
            C.BopGt -> [la `linMinus` lb `linMinus` linConstant 1]
            C.BopGe -> [la `linMinus` lb]
            C.BopEq -> [lb `linMinus` la, la `linMinus` lb]
            _       -> []
    holding _ = Nothing
    atLeast0 l = lowerLinAtLeast (typedFacts ctx facts l) 0 l
    -- Deficit pair @(expr, 0)@ when the comparison reduces to a single
    -- inequality.
    short c = case holding c of
        Just [l] -> Just (normalise facts l, linConstant 0)
        _        -> Nothing

-- | Check for signed integer overflow in arithmetic expressions, compound
-- assignments, and increments/decrements (evaluated path-sensitively across
-- @&&@, @||@, and @?:@). Because signed overflow is undefined behavior, it is
-- reported here and assumed absent elsewhere; linear forms are tightened using
-- relational facts before reporting.
overflowFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
overflowFailures ctx = walkEvalFacts ctx (\_ facts e rest -> check facts e ++ rest)
  where
    env = fcEnv ctx
    check facts e@(Fix node) = case node of
        BinaryExpr a op b
            | op `elem` [C.BopPlus, C.BopMinus, C.BopMul]
            , not (pointerSide ctx facts a || pointerSide ctx facts b) ->
                let ia = intValue ctx facts a
                    ib = intValue ctx facts b
                    t = binaryType op (ivType ia) (ivType ib)
                in past facts e t (rangeArith op (converted facts t ia) (converted facts t ib)) (exactForm (intValue ctx facts e))
        BinaryExpr a op b
            | op `elem` [C.BopDiv, C.BopMod] ->
                checkDiv facts e a b
        BinaryExpr a op b
            | op `elem` [C.BopLsh, C.BopRsh] ->
                checkShift facts e op a b
        UnaryExpr C.UopMinus x ->
            let ix = intValue ctx facts x
                t = promote <$> ivType ix
            in past facts e t (rangeArith C.BopMinus (exactly 0) (converted facts t ix)) (exactForm (intValue ctx facts e))
        AssignExpr lhs op rhs
            | Just bop <- lookup op [(C.AopPlus, C.BopPlus), (C.AopMinus, C.BopMinus), (C.AopMul, C.BopMul)]
            , not (pointerSide ctx facts lhs)
            , Just tl <- exprType ctx lhs >>= integerType env
            , let ir = intValue ctx facts rhs
            , let tc = commonType (promote tl) . promote <$> ivType ir
            , maybe False itMayBeSigned tc ->
                let il = intValue ctx facts lhs
                    sumForm = guard (bop /= C.BopMul && tc == Just tl && itSigned tl)
                        >> (if bop == C.BopPlus then linPlus else linMinus) <$> formOf ctx facts lhs <*> exactForm ir
                in past facts e tc (rangeArith bop (converted facts tc il) (converted facts tc ir)) sumForm
        AssignExpr lhs op rhs
            | op `elem` [C.AopDiv, C.AopMod] ->
                checkDiv facts e lhs rhs
        AssignExpr lhs op rhs
            | Just bop <- lookup op [(C.AopLsh, C.BopLsh), (C.AopRsh, C.BopRsh)] ->
                checkShift facts e bop lhs rhs
        UnaryExpr op x
            | Just k <- lookup op [(C.UopIncr, 1), (C.UopDecr, -1)]
            , Just t <- exprType ctx x >>= integerType env
            , undefinedIn t (Just intType) ->
                past facts e (Just t) (rangeArith C.BopPlus (rangeOf ctx facts x) (exactly k)) ((`linPlus` linConstant k) <$> formOf ctx facts x)
        _ -> []
    converted facts t = ivRange . convertValue ctx facts t
    tight facts iv = maybe (ivRange iv) (\l -> intersectRange (ivRange iv) (rangeOfLin (typedFacts ctx facts l) l)) (exactForm iv)
    mayContain k (Range lo hi) = maybe True (<= k) lo && maybe True (>= k) hi
    -- Representable range on platforms where @it@ is signed. When @itSigned@ is
    -- false (e.g. @long + uint32_t@), the operation is signed only on the wider
    -- platform, where @itCanHold@ spans @[min_s, 2 * max_s + 1]@.
    signedRange it
        | itSigned it = itHolds it
        | otherwise   = Range (rLow (itCanHold it)) ((`div` 2) <$> rHigh (itCanHold it))
    isFloat x = case resolveType env <$> exprType ctx x of
        Just ct | ctPointers ct == 0, null (ctDims ct)
                , ctName ct `elem` ["float", "double", "long double"] -> True
        _ -> case unFix x of
            LiteralExpr C.Float _ -> True
            ParenExpr y           -> isFloat y
            UnaryExpr _ y         -> isFloat y
            CastExpr ty _ ->
                let ct = resolveType env (typeOfDecl ty)
                in ctPointers ct == 0 && null (ctDims ct) && ctName ct `elem` ["float", "double", "long double"]
            BinaryExpr l _ r      -> isFloat l || isFloat r
            TernaryExpr _ l r     -> isFloat l || isFloat r
            _                     -> False
    checkDiv facts e a b
        | isFloat a || isFloat b = []
        | otherwise =
        let ia = intValue ctx facts a
            ib = intValue ctx facts b
            t = commonType <$> ivType ia <*> ivType ib
            ib' = convertValue ctx facts t ib
            rb0 = ivRange ib'
            mayZero = mayContain 0 rb0 && not (maybe False (\l -> let tf = typedFacts ctx facts l in lowerLinAtLeast tf 1 l || upperLinAtMost tf (-1) l) (exactForm ib'))
            mayNegOne = mayContain (-1) rb0 && not (maybe False (\l -> let tf = typedFacts ctx facts l in lowerLinAtLeast tf 0 l || upperLinAtMost tf (-2) l) (exactForm ib'))
        in [ Failure (getLexeme b) (DivByZero (showNodePlain b)) Nothing Nothing Nothing
           | mayZero ]
        ++ [ Failure (getLexeme e) (DivOverflow (showNodePlain e)) Nothing Nothing Nothing
           | Just it <- [t]
           , itMayBeSigned it
           , Range (Just least) _ <- [signedRange it]
           , mayNegOne
           , let ia' = convertValue ctx facts t ia
           , mayContain least (ivRange ia')
           , not (maybe False (\l -> let tf = typedFacts ctx facts l in lowerLinAtLeast tf (least + 1) l || upperLinAtMost tf (least - 1) l) (exactForm ia')) ]
    checkShift facts e op a b =
        let ia = intValue ctx facts a
            ib = intValue ctx facts b
            ta = promote <$> ivType ia
            tb = promote <$> ivType ib
            ra = tight facts (convertValue ctx facts ta ia)
            rb = tight facts (convertValue ctx facts tb ib)
            w = fewestBits ta
            badCount = w == 0 || not (maybe False (>= 0) (rLow rb) && maybe False (< w) (rHigh rb))
            badNeg = maybe False itMayBeSigned ta && not (maybe False (>= 0) (rLow ra))
            badOvf = case (op, ta) of
                (C.BopLsh, Just it) | itMayBeSigned it, not badCount, not badNeg ->
                    not (rangeArith C.BopLsh ra rb `within` signedRange it)
                _ -> False
        in [ Failure (getLexeme e) (BadShift (showNodePlain e) rb w) Nothing Nothing Nothing
           | badCount || badNeg || badOvf ]
    past facts e t numbers form =
        [ Failure (getLexeme e) (Overflows (rLow r) (rHigh r) least most) Nothing Nothing Nothing
        | Just it <- [t]
        , itMayBeSigned it
        , let sr = signedRange it
        , Range (Just least) (Just most) <- [sr]
        , not (numbers `within` sr)
        , let tf = maybe facts (typedFacts ctx facts) form
              lowOk = maybe False (>= least) (rLow numbers) || maybe False (lowerLinAtLeast tf least) form
              highOk = maybe False (<= most) (rHigh numbers) || maybe False (upperLinAtMost tf most) form
        , not (lowOk && highOk)
        , let r = maybe numbers (\l -> intersectRange numbers (rangeOfLin tf l)) form
        , not (r `within` sr)
        ]

-- | Populate C-type range bounds in 'Facts' for all variables appearing in
-- @l@, 'fIneqs', and 'fLinear' so relational queries have full type bounds.
typedFacts :: FunctionCtx Text -> Facts -> Lin -> Facts
typedFacts _ Unreached _ = Unreached
typedFacts ctx facts l = addRangeBounds updates facts
  where
    bounds = fcIntBounds ctx
    add v acc = case Map.lookup v bounds of
        Just canHold -> (v, canHold) : acc
        Nothing      -> acc
    u1 = Map.foldrWithKey (\v _ -> add v) [] (fLinear facts)
    u2 = Set.foldr add u1 (ineqVars facts)
    updates = Map.foldrWithKey (\v _ -> add v) u2 (linVars l)

-- | Whether a buffer's 'Size' provably satisfies a length requirement (either
-- symbolically via @size - len >= 0@ or numerically via @minSize >= maxLen@).
holdsLength :: Facts -> Maybe Size -> Maybe Lin -> Range -> Bool
holdsLength facts size lenForm lenRange = case size of
    Just (Size s) ->
        maybe False (provedNonNegative facts . linMinus s) lenForm
        || maybe False (\most -> lowerLinAtLeast facts most s) (rHigh lenRange)
    _ -> False

-- | Verify buffer/length and count/capacity invariants for the given pairs
-- (treating @nullptr@ as having 0 elements).
checkPairs :: FunctionCtx Text -> Facts -> Maybe (Lexeme Text) -> [Pair] -> [Failure]
checkPairs _ Unreached _ _ = []
checkPairs ctx facts loc prs =
    [ Failure loc (CountOverCapacity (sourceNamed ctx c) (sourceNamed ctx (prLength pr))) Nothing Nothing
        (Just (normalise facts (linVar (prLength pr)), normalise facts (linVar c)))
    | pr <- prs
    , Just c <- [prCount pr]
    , let room = linVar (prLength pr) `linMinus` linVar c
    , not (lowerLinAtLeast (typedFacts ctx facts room) 0 room)
    ] ++
    [ Failure loc (PairShorterThanLength pr { prBuffer = sourceNamed ctx (prBuffer pr), prLength = sourceNamed ctx (prLength pr) } (rHigh lenRange)) (max 0 <$> (size >>= lowerBound facts)) Nothing Nothing
    | pr <- prs
    , let lenRange = maybe unknownRange (\t -> pathRange t (prLength pr) facts) (prLengthType pr)
          size = case prElements pr of
              Just n  -> Just (elements n)
              Nothing -> case Map.lookup (prBuffer pr) (fPointers facts) of
                  Just (Pointer _ (Size base)) | isNothing (prStride pr) -> Just (Size (base `linMinus` linVar (offsetVar (prBuffer pr))))
                  -- Strided buffer at offset 0: length is measured in strides.
                  Just (Pointer _ (Strided s base))
                      | Just s == prStride pr, atStart facts (linVar (offsetVar (prBuffer pr))) -> Just (Size base)
                  Just (Pointer _ NullPointer) -> Just (elements 0)
                  _ -> Nothing
    , not (holdsLength facts size (Just (linVar (prLength pr))) lenRange)
    ]

signatureOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Signature)
signatureOf ctx f = case unFix f of
    VarExpr (L _ _ name) | Just sig <- Map.lookup name (envFunctions env) -> Just (name, sig)
    _ -> do
        t <- exprType ctx f
        let t' = resolveType env t
        sig <- Map.lookup (ctName t') (envFunctions env)
        return (ctName t', sig)
  where
    env = fcEnv ctx

------------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------------

data Function = Function
    { fnFile        :: FilePath
    , fnName        :: Text
    , fnDefn        :: C.Node (Lexeme Text)
    , fnCtx         :: FunctionCtx Text
    , fnStart       :: Facts
      -- ^ Entry facts derived from parameter declarations and initial pairs.
    , fnInit        :: Facts
      -- ^ Entry facts combining 'fnStart' with interprocedural caller
      -- summaries.
    , fnArgs        :: [Text]
      -- ^ Parameter names in declaration order.
    , fnDirect      :: Bool
      -- ^ Whether the function is called within the program via known call
      -- sites (directly by name, or only through tracked pointers when used as
      -- a value).
    , fnClosed      :: Bool
      -- ^ Whether every possible caller is visible in the analyzed program
      -- (static or non-exported under 'ClosedExcept', and if used as a value,
      -- only called through tracked pointers).
    , fnParams      :: Map Text Int
      -- ^ Unmodified parameters, mapped to their 0-based positions.
    , fnStores      :: Map Text Int
      -- ^ Unmodified integer-pointer parameters that the function only
      -- dereferences, writes to, or compares with @nullptr@, mapped to 0-based
      -- positions.
    , fnCopies      :: Map Text Int
      -- ^ Local variables initialized by dereferencing an 'fnStores'
      -- parameter, mapped to that parameter's 0-based position.
    , fnSelfCalling :: Bool
      -- ^ Whether the function directly calls itself by name.
    , fnKey         :: Text
      -- ^ Lookup key for caller-supplied facts: the function name, or a
      -- distinct specialization key for a copy ('planCopies').
    , fnCallees     :: Map Int Text
      -- ^ For a specialized copy, maps call-site source offsets to the
      -- specialized callee keys receiving its arguments.
    , fnSuperseded  :: Bool
      -- ^ Whether specialized copies replace this original function during
      -- analysis.
    }

functionsOf :: Env -> Summaries -> World -> (Set.Set Text, Map FilePath (Set.Set Text)) -> Set.Set Text -> Set.Set Text -> FilePath -> C.Node (Lexeme Text) -> [Function]
functionsOf env summaries world asValues called through = functionsIn env summaries world asValues called through []

-- | Extract 'Function' descriptors under surrounding @#ifdef@/@#ifndef@ guards.
functionsIn :: Env -> Summaries -> World -> (Set.Set Text, Map FilePath (Set.Set Text)) -> Set.Set Text -> Set.Set Text -> [(Text, Bool)] -> FilePath -> C.Node (Lexeme Text) -> [Function]
functionsIn env summaries world asValues called through build file n@(Fix node) = case node of
    PreprocIfdef (L _ _ x) thens e  -> concatMap (under ((x, True) : build)) thens ++ under ((x, False) : build) e
    PreprocIfndef (L _ _ x) thens e -> concatMap (under ((x, False) : build)) thens ++ under ((x, True) : build) e
    FunctionDefn scope proto body -> case unFix proto of
        FunctionPrototype _ nameLexeme@(L _ _ name) params ->
            let own = [ x | Just x <- map (declType env) params ]
                -- Combine declared prototype metadata (types, paired lengths)
                -- with parameter names from the definition.
                declared = maybe [] sigParams (Map.lookup name (envFunctions env))
                params' = [ (pname, maybe ty paramType d, d >>= paramLength >>= nameAt)
                          | ((pname, ty), d) <- zip own (declared ++ repeat Nothing) ]
                nameAt i = fst <$> lookup i (zip [0 ..] own)
                locals = Map.fromList (localsOf env (Map.fromList own <> envGlobals env) body)
                types = Map.unions [locals, Map.fromList [ (p, ty) | (p, ty, _) <- params' ], envGlobals env]
                own' = Set.fromList (Map.keys locals ++ [ p | (p, _, _) <- params' ])
                isPointer v = maybe False ((\t -> ctPointers t > 0 && null (ctDims t)) . resolveType env) (Map.lookup v types)
                -- Only local arrays count here; array parameters decay to
                -- pointers.
                isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v locals)
                escaped = addressesKept env types isPointer isArray (envKeeps env) (throughWith env (targetsOf summaries) types) body <> (envMutable env `Set.difference` own')
                outs = [ (pname, out) | ((pname, _), Just d) <- zip own declared, Just out <- [paramOutLength d >>= nameAt] ]
                ctx0 = FunctionCtx
                    { fcEnv = env
                    , fcTypes = types
                    , fcParams = Set.fromList [ p | (p, _, _) <- params' ]
                    , fcArgs = [ p | (p, _, _) <- params' ]
                    , fcEscaped = escaped
                    , fcPaths = Map.empty
                    , fcPairs = []
                    , fcLoc = Just nameLexeme
                    , fcIndex = pathIndex escaped Map.empty []
                    , fcIntBounds = Map.empty
                    , fcSummaries = summaries
                    , fcAliases = aliasesIn env escaped (Set.fromList (map fst own)) body
                    , fcHeldIn = heldLocals body
                    , fcCompared = comparedWithConstants body
                    , fcElements = Set.empty
                    , fcHolds = Set.empty
                    , fcEachSizes = Map.empty
                    , fcDivisions = []
                    , fcFresh = Map.empty
                    , fcBuild = build
                    , fcRooms = rooms
                    , fcTrailed = Map.fromList
                        [ (p, (field, v))
                        | (p, d, ini) <- settledVars
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ callee))) args) <- [uncast ini]
                        , Just positions <- [Map.lookup callee (envAllocSizes env)]
                        , [Fix (VarExpr (L _ _ v))] <- [[ unParen a | (i, a) <- zip [1 ..] args, i `elem` positions ]]
                        , Just (st, field, _, _) <- [Map.lookup v rooms]
                        , Just t <- [resolveType env . snd <$> declType env d]
                        , ctPointers t == 1, ctName t == st
                        ]
                    , fcNonnull = Set.empty
                    , fcSlots = Map.empty
                    , fcCallVars = Map.fromList
                        [ (v, (f, args, casts))
                        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                        , let (casts, inner) = uncastWith ini
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- [inner]
                        , Map.lookup v bodyDecls == Just 1
                        , Set.notMember v changed
                        ]
                    , fcCallTests = Map.fromList
                        [ (pos, (v, f, args, casts))
                        | Fix (CompoundStmt ss) <- bodyNodes
                        , (Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)), Fix (IfStmt cond _ _)) <- zip ss (drop 1 ss)
                        , let (casts, inner) = uncastWith ini
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- [inner]
                        , null [ () | Fix nd <- subnodes cond, changesVar v nd ]
                        , Just (L pos _ _) <- [getLexeme cond]
                        ]
                    , fcParamCopies = Map.empty
                    , fcSentinels = sentinelsIn bodyNodes
                    }
                    & \c -> c { fcFresh = Map.fromList [ (v, st) | (v, st, _) <- freshObjects c body ]
                               , fcNonnull = Set.fromList [ pname | ((pname, _), Just d) <- zip own declared, paramNonnull d, Set.notMember pname changed ]
                               , fcElements = elementsIn env escaped body
                               , fcHolds = holdingParams env own body
                               , fcEachSizes = eachSizesIn env (fcTypes c) body
                               , fcSlots = Map.fromList
                                    [ (v, ix)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                                    , Set.notMember v changed
                                    , Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess t ix))) <- [unParen ini]
                                    , case unFix (unParen t) of
                                        PointerAccess{} -> True
                                        MemberAccess{}  -> True
                                        _               -> False ]
                               , fcDivisions = nub [ d | d@(Fix (BinaryExpr _ C.BopDiv _)) <- bodyNodes ]
                               , fcParamCopies = Map.fromList
                                    [ (p, v)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- leading body
                                    , Fix (VarExpr (L _ _ p)) <- [stripped ini]
                                    , p `elem` [ q | (q, _, _) <- params' ]
                                    , all isPointer [v, p]
                                    , all (`Set.notMember` changed) [v, p]
                                    , all (`Set.notMember` escaped) [v, p]
                                    , Map.lookup v bodyDecls == Just 1 ] }
                bodyNodes = subnodes body
                bodyDecls = Map.fromListWith (+) [ (w, 1 :: Int) | Fix (VarDecl _ (L _ _ w) _) <- bodyNodes ]
                settledVars =
                    [ (v, d, ini)
                    | Fix (VarDeclStmt d@(Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                    , Map.lookup v bodyDecls == Just 1
                    , Set.notMember v changed
                    ]
                rooms = Map.fromList [ (v, room) | (v, _, ini) <- settledVars, Just room <- [roomFor env ini] ]
                (paths, pairs) = placesOf ctx0 own' outs body
                -- Leading variable declarations before the first statement or
                -- call.
                leading b = case unFix b of
                    CompoundStmt ss -> takeWhile (\st -> isDecl st && null [ () | Fix FunctionCall{} <- subnodes st ]) ss
                    _               -> []
                isDecl st = case unFix st of
                    VarDeclStmt{} -> True
                    _             -> False
                sentinelsIn bNodes = Map.mapMaybe id $ Map.fromListWith (\x y -> if x == y then x else Nothing)
                    [ (newOrigin a d, Just (toInteger k))
                    | Fix (VarDeclStmt d@(Fix (VarDecl ty (L _ _ a) [_])) (Just (Fix (InitialiserList xs)))) <- bNodes
                    , constElement ty
                    , Set.notMember a writtenArrs
                    , Just k <- [elemIndex True (map isNullptr xs)]
                    ]
                  where
                    constElement (Fix t) = case t of
                        TyConst _    -> True
                        TyNonnull x  -> constElement x
                        TyNullable x -> constElement x
                        _            -> False
                    writtenArrs = Set.fromList
                        [ a
                        | Fix e <- bNodes
                        , Just lhs <- [case e of
                                          AssignExpr x _ _ -> Just x
                                          UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> Just x
                                          _ -> Nothing]
                        , Just a <- [rootVar lhs]
                        ]
                    rootVar (Fix x) = case x of
                        ParenExpr y       -> rootVar y
                        ArrayAccess y _   -> rootVar y
                        VarExpr (L _ _ v) -> Just v
                        _                 -> Nothing
                intBounds = Map.mapMaybe (\mt -> mt >>= \t -> itCanHold <$> integerType env (resolveType env t))
                    (Map.map piType paths `Map.union` Map.map Just types)
                ctx = ctx0 { fcPaths = paths, fcPairs = pairs, fcIndex = pathIndex escaped paths pairs, fcIntBounds = intBounds }
                -- For @qsort@ comparators, each @void *@ parameter points to
                -- an element of the sorted element size.
                compared fs = case Map.lookup name (envComparators env) of
                    Just k -> foldl' (\acc (p, _, _) -> setPointer p (arrayOrigin p) (linConstant 0) (elements k) acc) fs
                        [ x | x@(_, ty, _) <- take 2 params', resolveType env ty == CType "void" 1 [] ]
                    Nothing -> fs
                -- Assume all buffer/length pairs hold at entry (local pairs
                -- are re-established at declaration).
                start = trust ctx (const True) pairs (compared (foldl' (\fs (p, ty, mLen) -> paramFacts p ty mLen fs) noFacts params'))
                    & \fs -> foldl' (\acc (sym, r) -> setRange sym r acc) fs (sizeSymbols ctx body)
                    & \facts -> foldl' (\acc place -> setIntLin (entryVar place) (linVar place) acc) facts (storedPlaces ctx body)
                    -- Snapshot entry values of modified integer parameters.
                    & \placed -> foldl' (\acc p -> setIntLin (entryVar p) (linVar p) acc) placed
                        [ p | (p, ty, _) <- params', Set.member p changed, isJust (integerType env ty) ]
                    & divided ctx
                changed = assignedVars body
                unchanged = Map.fromList [ (p, k) | (k, (p, _, _)) <- zip [0 ..] params', not (Set.member p changed) ]
                -- Static functions in @.c@ files have translation-unit-local
                -- visibility.
                inFile = scope == C.Static && ".c" `isSuffixOf` file
                usedAsValue = Set.member name (if inFile then Map.findWithDefault Set.empty file (snd asValues) else fst asValues)
                -- True when external code outside the analyzed set cannot call
                -- this function.
                seenEverywhere = case world of
                    OpenWorld        -> scope == C.Static
                    ClosedExcept out -> scope == C.Static || not (Set.member name out)
                -- Functions used as values remain closed if only called
                -- through tracked pointers ('throughOnly').
                closed = seenEverywhere && (not usedAsValue || Set.member name through)
                direct = if usedAsValue then Set.member name through else Set.member name called
                stores = Map.fromList
                    [ (p, k)
                    | (p, k) <- Map.toList unchanged
                    , Just ty <- [Map.lookup p types]
                    , let t = resolveType env ty
                    , ctPointers t == 1 && null (ctDims t)
                    , isJust (integerType env t { ctPointers = 0 })
                    , onlyStoredTo p body
                    ]
                copies = Map.fromList
                    [ (v, k)
                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ p))))))) <- bodyNodes
                    , Just k <- [Map.lookup p stores]
                    ]
                selfCalling = or [ f == name | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- bodyNodes ]
            in [withSummaries env Function
                { fnFile = file
                , fnName = name
                , fnDefn = n
                , fnCtx = ctx
                , fnStart = start
                , fnInit = start
                , fnArgs = [ p | (p, _, _) <- params' ]
                , fnDirect = direct
                , fnClosed = closed
                , fnParams = unchanged
                , fnStores = stores
                , fnCopies = copies
                , fnSelfCalling = selfCalling
                , fnKey = name
                , fnCallees = Map.empty
                , fnSuperseded = False
                }]
        _ -> []
    _ -> concatMap (under build) (toList node)
  where
    under b = functionsIn env summaries world asValues called through b file
    -- Initialize entry facts for a parameter: fixed array size, paired length
    -- parameter, symbolic pointer size, or integer type range.
    paramFacts p ty mLen fs = case (arrayElements ty, mLen) of
        (Just sz, _)      -> setPointer p (arrayOrigin p) (linConstant 0) sz fs
        (Nothing, Just len) -> setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar len)) fs
        -- Unsized pointer parameter: introduce a symbolic size >= 1.
        _ | ctPointers ty > 0 && null (ctDims ty) ->
            setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar (sizeName p))) (setRange (sizeName p) (Range (Just 1) Nothing) fs)
        _ | Just t <- integerType env ty -> setRange p (itCanHold t) fs
        _ -> fs

-- | Discover all memory paths referenced in a function and construct their
-- buffer/length 'Pair's (from struct field pairs and paired out-parameters).
placesOf :: FunctionCtx Text -> Set.Set Text -> [(Text, Text)] -> C.Node (Lexeme Text) -> (Map Text PathInfo, [Pair])
placesOf ctx own outs body = (Map.fromList infos, nub (fieldPairs ++ outPairs))
  where
    env = fcEnv ctx
    bodyNodes = subnodes body
    named = [ (e, canonical ctx p) | e <- bodyNodes ++ givenPairs ++ calledPlaces ++ zeroedFields ++ tableCounts, Just p <- [pathOf e], isPlace p ]
    -- Include lookup-table count fields whenever the indexed buffer's length
    -- is assigned, so shrinking is allowed when the table is empty.
    tableCounts =
        [ count
        | Fix (AssignExpr lhs _ _) <- bodyNodes
        , Just (l, tables) <- [tableField ctx lhs]
        , hi <- tables, hiLength hi == l
        , Just count <- [tableCount ctx lhs hi]
        ]
    -- Track paths referenced by callee summaries ('envCallPlaces') through
    -- argument variables.
    calledPlaces =
        [ e
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- bodyNodes
        , ParamPlace k steps <- Map.findWithDefault [] f (envCallPlaces env)
        , a@(Fix (VarExpr _)) <- take 1 (drop k args)
        , Just e <- [placeIn args a steps]
        ]
    placeIn args = go
      where
        lexeme = L (C.AlexPn 0 0 0) C.IdVar
        go acc = \case
            Deref : Field f : rest -> go (Fix (PointerAccess acc (lexeme f))) rest
            Field f : rest -> go (Fix (MemberAccess acc (lexeme f))) rest
            Deref : rest -> go (Fix (UnaryExpr C.UopDeref acc)) rest
            Index i True : rest
                | Just j <- parseParamIndex i
                , i'@(Fix (VarExpr _)) : _ <- drop j args -> go (Fix (ArrayAccess acc i')) rest
            Index i False : rest -> go (Fix (ArrayAccess acc (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger i))))) rest
            [] -> Just acc
            _ -> Nothing
    -- Integer fields of structs assigned a zero constant ('envZeroConsts').
    zeroedFields =
        [ Fix (MemberAccess lhs (L (C.AlexPn 0 0 0) C.IdVar f))
        | Fix (AssignExpr lhs C.AopEq (Fix (VarExpr (L _ _ c)))) <- bodyNodes
        , Set.member c (envZeroConsts env)
        , Just t <- [resolveType env <$> exprType ctx lhs]
        , ctPointers t == 0 && null (ctDims t)
        , (f, ft) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
        , isJust (integerType env (resolveType env ft))
        ]
    -- Track paired length and count fields of struct pointers passed to calls
    -- so callee summaries can refer to them.
    givenPairs =
        [ Fix (PointerAccess a (L (C.AlexPn 0 0 0) C.IdVar l))
        | Fix (FunctionCall _ args) <- bodyNodes
        , a@(Fix (VarExpr _)) <- args
        , Just t <- [resolveType env <$> exprType ctx a]
        , ctPointers t == 1 && null (ctDims t)
        , fp <- Map.findWithDefault [] (ctName t) (envPairs env)
        , l <- fpLength fp : toList (fpCount fp)
        ]
    isPlace p = case reverse (pathSteps p) of
        []               -> False
        Index _ True : _ -> False
        _                -> True
    info p ty out = (pathName p, PathInfo p (footprint env (fcTypes ctx) (reachedVar ctx) p) (resolveType env <$> ty) out)
    fieldPaths =
        [ ((info buf (Just bufType) out, info len (Just lenType) out, count, bufType, lenType), (Just (s, l), (,) s <$> c, each))
        | (e, p) <- named
        , Just (s, f) <- [fieldKey ctx e]
        , FieldPair x l c stride <- Map.findWithDefault [] s (envPairs env)
        , f == x || f == l || Just f == c || Just f == stride
        -- Skip field pairs excluded by the current @#ifdef@ build guards.
        , not (any (\(m, on) -> lookup m (fcBuild ctx) == Just (not on)) (Map.findWithDefault [] (s, x) (envBuilds env)))
        , let out = outlives e
              swap g = p { pathSteps = init (pathSteps p) ++ [Field g] }
              (buf, len) = (swap x, swap l)
              fields = Map.findWithDefault Map.empty s (envStructs env)
        , Just bufType <- [resolveType env <$> Map.lookup x fields]
        , Just lenType <- [resolveType env <$> Map.lookup l fields]
        , count <- case c of
            Nothing -> [Nothing]
            Just h  -> [ Just (info (swap h) (Just (resolveType env t)) out) | t <- toList (Map.lookup h fields) ]
        , each <- case stride of
            Nothing -> [Nothing]
            Just h  -> [ Just (info (swap h) (Just (resolveType env t)) out) | t <- toList (Map.lookup h fields) ]
        ]
    outPaths =
        [ ((info buf (Just bufType) True, info len (Just lenType) True, Nothing, bufType, lenType), (Nothing, Nothing, Nothing))
        | (b, l) <- outs
        , let buf = Path b [Deref]
              len = Path l [Deref]
        , Just bufType <- [deref . resolveType env <$> Map.lookup b (fcTypes ctx)]
        , Just lenType <- [deref . resolveType env <$> Map.lookup l (fcTypes ctx)]
        ]
    deref t = t { ctPointers = ctPointers t - 1 }
    infos = [ info p (exprType ctx e) (outlives e) | (e, p) <- named ]
        ++ concat [ b : l : toList c ++ toList g | ((b, l, c, _, _), (_, _, g)) <- fieldPaths ++ outPaths ]
    pair (((bn, b), (ln, _), c, bufType, lenType), (lenKey, countKey, stride)) = Pair
        { prBuffer = bn
        , prLength = ln
        , prElements = case ctDims bufType of
            Range (Just n) _ : _ -> Just n
            _                    -> Nothing
        , prLengthType = integerType env lenType
        , prOutlives = piOutlives b
        , prCount = fst <$> c
        , prCountType = c >>= piType . snd >>= integerType env
        , prLengthKey = lenKey
        , prCountKey = countKey
        , prStride = fst <$> stride
        }
    fieldPairs = map pair fieldPaths
    outPairs = map pair outPaths
    -- True if the path accesses memory through a pointer or a global variable.
    outlives (Fix n) = case n of
        PointerAccess{}        -> True
        UnaryExpr C.UopDeref _ -> True
        MemberAccess b _       -> outlives b
        ParenExpr b            -> outlives b
        ArrayAccess b _        -> maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (resolveType env <$> exprType ctx b) || outlives b
        VarExpr (L _ _ v)      -> not (Set.member v own)
        _                      -> False

-- | Platform-dependent @sizeof@ symbols referenced in a function (directly or
-- via macro expansions), paired with their possible byte-size ranges.
sizeSymbols :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Text, Range)]
sizeSymbols ctx body = nub
    [ (sizeofName t, r)
    | n <- subnodes body ++ concatMap subnodes (formsIn Set.empty (namesIn body))
    , t0 <- case unFix n of
        SizeofType ty       -> [typeOfDecl ty]
        SizeofExpr x        -> maybe [] pure (exprType ctx x)
        CastExpr _ x        -> maybe [] (pure . elementOf) (exprType ctx x)
        FunctionCall _ args -> [ elementOf t | a <- args, Just t <- [exprType ctx a] ]
        _                   -> []
    , let t = (resolveType env t0) { ctDims = [] }
          r = typeBytes env t
    , isNothing (exactSize r)
    , isJust (rLow r)
    ]
  where
    env = fcEnv ctx
    exactSize (Range (Just lo) (Just hi)) | lo == hi = Just lo
    exactSize _                                      = Nothing
    -- Recursively expand referenced constant macro definitions
    -- ('envConstForms').
    formsIn _ [] = []
    formsIn seen (v : vs)
        | Set.member v seen = formsIn seen vs
        | Just e <- Map.lookup v (envConstForms env) = e : formsIn (Set.insert v seen) (namesIn e ++ vs)
        | otherwise = formsIn (Set.insert v seen) vs
    namesIn n = [ v | Fix m <- subnodes n, v <- case m of
                    VarExpr (L _ _ v)               -> [v]
                    LiteralExpr C.ConstId (L _ _ v) -> [v]
                    _                               -> [] ]

-- | Rebuild a function's entry 'Facts' using current interprocedural summaries
-- in 'Env'. Parameter requirements are assumed at entry (since callers are
-- checked against them); superseded or unreachable functions start as
-- 'Unreached'.
withSummaries :: Env -> Function -> Function
withSummaries env fn = fn
    { fnCtx = (fnCtx fn) { fcEnv = env }
    , fnInit = if fnSuperseded fn || Set.member (fnKey fn) (envUnreached env) then Unreached else foldl' (flip addIneq) (foldl' narrowTo (fnStart fn)
        ([ (p, r) | (k, p) <- zip [0 ..] (fnArgs fn), Just r <- [Map.lookup k requires, Map.lookup k given] ]
         ++ [ (place, Range Nothing (Just most))
            | (k, most) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envPointsAtMost env))
            , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
            , Just place <- [placeName (fnCtx fn) (Path p [Deref])] ]
         -- Constrain paired length and count fields by their global field
         -- ranges.
         ++ [ (n, everGiven ctx n key)
            | pr <- fcPairs ctx
            , (n, key) <- (prLength pr, prLengthKey pr) : [ (c, prCountKey pr) | c <- toList (prCount pr) ] ]))
        ([ linVar (sizeName p) `linMinus` substitute named need
         | (k, needs) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envNeeds env))
         , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
         , need <- needs ]
         ++ [ linVar (eachName p) `linMinus` substitute named need
            | (key, needs) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envNeeds env))
            , Just k <- [eachAt key]
            , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
            , need <- needs ]
         ++ map (substitute named) (Map.findWithDefault [] (fnName fn) (envRelations env))
         ++ [ foldl' linPlus (linConstant (negate b)) terms
            | (g, b) <- Map.findWithDefault [] (fnKey fn) (envGivenSums env)
            , Just terms <- [traverse own (Map.toList g)] ])
    }
  where
    ctx = (fnCtx fn) { fcEnv = env }
    requires = Map.findWithDefault Map.empty (fnName fn) (envRequires env)
    given = Map.findWithDefault Map.empty (fnKey fn) (envGiven env)
    -- Instantiate a 'ParamPlace' term in this function's parameter names.
    own (ParamPlace k steps, n) = do
        p <- lookup k (zip [0 ..] (fnArgs fn))
        steps' <- argSteps (\j -> lookup j (zip [0 ..] (fnArgs fn))) steps
        linScale n . linVar <$> if null steps then Just p else throughCopy p steps' <|> placeName (fnCtx fn) (Path p steps')
    -- Resolve a dereferenced parameter path via the local alias
    -- ('fcParamCopies').
    throughCopy p steps = do
        Deref : _ <- Just steps
        v <- Map.lookup p (fcParamCopies (fnCtx fn))
        placeName (fnCtx fn) (Path v steps)
    named v = maybe (linVar v) linVar (parseParamIndex v >>= \k -> lookup k (zip [0 :: Int ..] (fnArgs fn)))
    narrowTo fs (p, r) = case fs of
        Unreached -> Unreached
        _         -> setRange p (intersectRange r (Map.findWithDefault unknownRange p (fInts fs))) fs

-- | Whether a pointer parameter @p@ is only used via standalone writes
-- @*p = rhs;@, reads @*p@, boolean tests @!p@, and @nullptr@ comparisons.
onlyStoredTo :: Text -> C.Node (Lexeme Text) -> Bool
onlyStoredTo p = go
  where
    go (Fix node) = case node of
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) | through lhs -> go rhs
        AssignExpr lhs _ _ | through lhs -> False
        UnaryExpr op x | op `elem` [C.UopIncr, C.UopDecr, C.UopAddress], through x -> False
        UnaryExpr C.UopDeref x | itself x -> True
        UnaryExpr C.UopNot x | itself x -> True
        BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe], itself a && isNull b || isNull a && itself b -> True
        VarExpr (L _ _ v) -> v /= p
        _ -> all go node
    itself (Fix x) = case x of
        ParenExpr y       -> itself y
        VarExpr (L _ _ v) -> v == p
        _                 -> False
    through (Fix x) = case x of
        ParenExpr y            -> through y
        UnaryExpr C.UopDeref y -> itself y
        _                      -> False
    isNull (Fix x) = case x of
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        _                                       -> False

-- | Variables assigned, incremented, decremented, or address-taken in an AST.
assignedVars :: C.Node (Lexeme Text) -> Set.Set Text
assignedVars (Fix node) = case node of
    AssignExpr (Fix (VarExpr (L _ _ v))) _ rhs       -> Set.insert v (assignedVars rhs)
    UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v)))    -> Set.singleton v
    UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v)))    -> Set.singleton v
    UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> Set.singleton v
    _                                                -> foldMap assignedVars node

-- | Return identifiers used outside direct call position to find address-taken
-- function pointers.
usedAsValues :: C.Node (Lexeme Text) -> Set.Set Text
usedAsValues (Fix node) = case node of
    FunctionCall (Fix (VarExpr _)) args -> foldMap usedAsValues args
    VarExpr (L _ _ v)                   -> Set.singleton v
    _                                   -> foldMap usedAsValues node

analyse :: Function -> CFG Text Facts
analyse fn =
    let cfg = runIdentity (buildCFG (fnCtx fn) (fnDefn fn) (fnInit fn))
    in fst (runIdentity (fixpoint (fnCtx fn) (fnName fn) cfg))

-- | Entry facts for every statement in the CFG.
statementFacts :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))]
statementFacts fn cfg = concatMap block (Map.elems cfg)
  where
    block node = zip (scanl (stepFacts (fnCtx fn)) (cfgInFacts node) (cfgStmts node)) (cfgStmts node)

-- | Minimum element count across all reachable non-null return statements.
returnSize :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Integer
returnSize fn stmts =
    let sizes = [ size >>= lowerBound facts
                | (facts, Fix (Return (Just e))) <- stmts
                , facts /= Unreached
                , let size = sizeOf (fnCtx fn) facts e
                , size /= Just NullPointer ]
    in if null sizes then Nothing else minimum <$> sequence sizes

-- | Find a non-constant linear combination of unmodified integer parameters
-- that lower-bounds the returned buffer size across all reachable non-null
-- returns (requiring every non-null return to have a known size).
returnSized :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Lin
returnSized fn stmts = listToMaybe
    [ l
    | complete
    , l <- nub (mapMaybe (\(fs, base) -> byPosition fn (normalise fs base)) sized)
    , not (Map.null (linVars l))
    , Just named <- [traverse nameOf (Map.toList (linVars l))]
    , let here = Lin (Map.fromList named) (linConst l)
    , all (\(fs, base) -> lowerLinAtLeast fs 0 (base `linMinus` here)) sized
    ]
  where
    returns = [ (facts, sizeOf (fnCtx fn) facts e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached ]
    sized = [ (fs, base) | (fs, Just (Size base)) <- returns ]
    -- Require every non-null return to have a known size.
    complete = all (\(_, sz) -> isJust sz) returns
    nameOf (v, n) = do
        k <- parseParamIndex v
        p <- listToMaybe (drop k (fnArgs fn))
        return (p, n)

-- | If every reachable non-null return points into the same pointer parameter
-- @k@ at the same offset (a linear expression in unmodified parameters),
-- return @(k, offset)@.
returnInto :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Int, Lin)
returnInto fn stmts = case nub <$> traverse into returns of
    Just [r] -> Just r
    _        -> Nothing
  where
    ctx = fnCtx fn
    returns = [ (facts, e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached, sizeOf ctx facts e /= Just NullPointer ]
    into (fs, e) = do
        (o, off, _) <- cursorOf ctx fs e
        -- Match the parameter with entry buffer origin @o@.
        k <- listToMaybe [ k | (k, p) <- zip [0 ..] (fnArgs fn), arrayOrigin p == o ]
        l <- byPosition fn (normalise fs off)
        return (k, l)

-- | Hull of return value ranges across all reachable returns of an
-- integer-returning function.
returnRange :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Range
returnRange fn stmts = case Map.lookup (fnName fn) (envFunctions env) >>= integerType env . sigReturn of
    Just t ->
        case [ returned facts t e | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached ] of
            []     -> Nothing
            r : rs -> Just (foldr hull r rs)
    Nothing -> Nothing
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- Tighten with relational inequalities (e.g. a count bounded by a loop
    -- index).
    returned facts t e =
        let r = convertedRange ctx facts (Just t) e
        in maybe r (\l -> intersectRange r (rangeOfLin (typedFacts ctx facts l) l)) (convertedForm ctx facts (Just t) e)

-- | Map each integer parameter position @k@ to an offset @d@ such that every
-- non-negative return is at most @param_k + d@, omitting trivial bounds that
-- do not constrain the return type below its maximum.
returnAtMost :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMost fn = returnAtMostBut fn (const False)

-- | Map each unmodified integer parameter position @k@ to an offset @d@ such
-- that every non-negative return is at least @param_k + d@, requiring an exact
-- linear form at each non-negative return.
returnAtLeast :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtLeast fn values0 = case values0 of
    Just (_, values) ->
        let returns = [ r | r@(_, iv, _) <- values, maybe True (>= 0) (rHigh (ivRange iv)) ]
            -- Include the pre-conversion exact form when its range is
            -- non-negative.
            exacts iv v = catMaybes [exactForm iv, if maybe False (>= 0) (rLow (ivRange v)) then exactForm v else Nothing]
            less p (facts, iv, v) = case catMaybes [ lowerLin facts (l `linMinus` linVar p) | l <- exacts iv v ] of
                [] -> Nothing
                ds -> Just (maximum ds)
        in if null returns then Map.empty else Map.fromList
            [ (k, d)
            | (k, p) <- zip [0 ..] (fnArgs fn)
            , isJust (Map.lookup p (fcTypes ctx) >>= integerType env)
            , Map.member p (fnParams fn)
            , Just d <- [minimum <$> traverse (less p) returns]
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Unmodified parameter position @k@ such that every reachable return is a
-- 'callBelow' call returning @< param_k@ (when @param_k >= 1@) or @0@.
returnBelow :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Int
returnBelow fn stmts = case nub [ below e | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached ] of
    [Just k] -> Just k
    _        -> Nothing
  where
    ctx = fnCtx fn
    below e = case e of
        Fix (ParenExpr x) -> below x
        Fix (FunctionCall f args) -> do
            j <- callBelow ctx f
            Fix (VarExpr (L _ _ p)) : _ <- Just (drop j args)
            Map.lookup p (fnParams fn)
        _ -> Nothing

-- | Minimum returned buffer size across all target functions matching function
-- pointer @f@, if non-empty and known for every target.
returnedThrough :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Integer
returnedThrough ctx f = do
    t <- exprType ctx f
    case targetsOf (fcSummaries ctx) (ctName (resolveType env t)) of
        [] -> Nothing
        gs -> minimum <$> traverse (`Map.lookup` envReturns env) gs
  where
    env = fcEnv ctx

-- | Argument position @k@ such that the call returns @< arg_k@ (when
-- @arg_k >= 1@) or @0@, resolved via 'envBelow', 'Platform.returnsBelow', or
-- unanimous agreement across indirect call targets.
callBelow :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Int
callBelow ctx f = case f of
    Fix (VarExpr (L _ _ name)) | not (Map.member name (fcTypes ctx)) -> case Map.lookup name (envBelow env) of
        Just k -> Just k
        Nothing | Map.notMember name (envFunctions env) -> Platform.returnsBelow name
        Nothing -> Nothing
    _ -> do
        t <- exprType ctx f
        case nub [ Map.lookup g (envBelow env) | g <- targetsOf (fcSummaries ctx) (ctName (resolveType env t)) ] of
            [Just k] -> Just k
            _        -> Nothing
  where
    env = fcEnv ctx

-- | For an unsigned-returning function that can return its type maximum @k@ as
-- a "none" sentinel, return @(k, bounds)@ where @bounds@ holds for all
-- non-sentinel returns.
returnAtMostUnless :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe (Integer, Map Int Integer)
returnAtMostUnless fn values0 = do
    (t, values) <- values0
    guard (not (itSigned t))
    k <- rHigh (itHolds t)
    guard (any (\(_, iv, _) -> ivRange iv == exactly k) values)
    let most = returnAtMostBut fn (== exactly k) values0
    (k, most) <$ guard (not (Map.null most))

-- | Like 'returnAtMost', but ignore returns with ranges matching @but@.
returnAtMostBut :: Function -> (Range -> Bool) -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMostBut fn but values0 = case values0 of
    Just (t, values) ->
        let returns = [ r | r@(_, iv, _) <- values, maybe True (>= 0) (rHigh (ivRange iv)), not (but (ivRange iv)) ]
            -- A non-negative pre-conversion value upper-bounds its converted
            -- result.
            uppers facts iv v = upperForms facts iv ++ (if maybe False (>= 0) (rLow (ivRange v)) then upperForms facts v else [])
            more p (facts, iv, v) = case catMaybes [ upperLin facts (u `linMinus` linVar p) | u <- uppers facts iv v ] of
                [] -> Nothing
                ds -> Just (minimum ds)
        in if null returns then Map.empty else Map.fromList
            [ (k, d)
            | (k, p) <- zip [0 ..] (fnArgs fn)
            , Just pt <- [Map.lookup p (fcTypes ctx) >>= integerType env]
            -- For modified parameters, compare against their entry snapshot.
            , let given = if Map.member p (fnParams fn) then p else entryVar p
            , Just d <- [maximum <$> traverse (more given) returns]
            , Just lo <- [rLow (itHolds pt)]
            , Just hi <- [rHigh (itCanHold t)]
            , lo + d < hi
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Map each tracked integer path rooted at an unmodified parameter to the
-- maximum offset @d@ such that every return is at most @path + d@.
returnAtMostPlaces :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map ParamPlace Integer
returnAtMostPlaces fn values0 = case values0 of
    Just (_, values) ->
        let returns = [ (facts, iv) | (facts@Facts{}, iv, _) <- values ]
            more v (facts0, iv) = let facts = withRange ctx v facts0 in case catMaybes [ upperLin facts (u `linMinus` linVar v) | u <- upperForms facts iv ] of
                [] -> Nothing
                ds -> Just (minimum ds)
        in if null returns then Map.empty else Map.fromList
            [ (ParamPlace k steps', d)
            | (v, info) <- Map.toList (fcPaths ctx)
            , let Path root steps = piPath info
            , Just k <- [Map.lookup root (fnParams fn)]
            , not (null steps)
            , Just steps' <- [paramSteps (fnParams fn) steps]
            , isJust (piType info >>= integerType env)
            , Just d <- [maximum <$> traverse (more v) returns]
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Parameter-rooted buffer places written by this function (directly or via a
-- 'countedBy' call) that hold at least as many elements as the function
-- returns at every return site (or where the return is @<= 0@ or forwarded
-- directly from such a call).
returnCounted :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> [ParamPlace]
returnCounted fn stmts values0 = case values0 of
    Just (t, values@(_ : _))
        | any (\(_, iv, _) -> not (maybe False (<= 0) (rHigh (ivRange iv)))) values ->
            let returns = zip [ e | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached ] values
            in [ pl | pl <- nubOrd (Map.keys named ++ concat [ forwarded (const True) fe args | Fix (FunctionCall fe args) <- body ])
                    , all (counts t pl) returns ]
    _ -> []
  where
    ctx = fnCtx fn
    body = subnodes (fnDefn fn)
    -- Parameter-rooted places assigned directly or populated by a 'countedBy'
    -- call.
    named = Map.fromList
        [ (pl, n)
        | n <- [ n | Fix (AssignExpr lhs C.AopEq _) <- body, Just n <- [placeOf ctx lhs] ]
            ++ concat [ countedBy ctx (const True) fe args | Fix (FunctionCall fe args) <- body ]
        , Just pl <- [paramPlace fn n]
        ]
    -- Translate callee 'countedPlaces' into this function's parameter places.
    forwarded right fe args =
        [ ParamPlace k' steps''
        | ParamPlace k steps <- countedPlaces ctx right fe
        , Fix (VarExpr (L _ _ p)) : _ <- [drop k args]
        , Just k' <- [Map.lookup p (fnParams fn)]
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
                                           _ -> Nothing) steps]
        , Just steps'' <- [paramSteps (fnParams fn) steps']
        ]
    counts t pl (e, (fs, iv, v)) =
        maybe False (<= 0) (rHigh (ivRange iv))
        || maybe False (\n -> any (room fs n) (forms iv v)) (Map.lookup pl named)
        || case unParen e of
            Fix (FunctionCall fe args) -> pl `elem` forwarded (== Just t) fe args
            _                          -> False
    -- Exact returned form, plus non-negative pre-conversion form (an upper
    -- bound).
    forms iv v = maybeToList (exactForm iv) ++ [ l | maybe False (>= 0) (rLow (ivRange v)), Just l <- [exactForm v] ]
    room fs n l = case fs of
        Facts{fPointers = ps}
            | Just (Pointer _ (Size base)) <- Map.lookup n ps ->
                lowerLinAtLeast fs 0 (base `linMinus` linVar (offsetVar n) `linMinus` l)
        _ -> False

-- | Collect negative failure return ranges when every other return is provably
-- non-negative before conversion.
returnFailures :: Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe [Range]
returnFailures values0 = do
    (_, values) <- values0
    let failure (_, iv, v)
            | maybe False (< 0) (rHigh (ivRange iv)) = Just [ivRange iv]
            | maybe False (>= 0) (rLow (ivRange v)) = Just []
            | otherwise = Nothing
    nub . concat <$> traverse failure values

-- | Return values for an integer-returning function: @(returnType, list)@
-- where each entry is @(facts, convertedValue, rawValue)@ across reachable
-- returns (stripping an explicit cast to @returnType@ for @rawValue@).
returnValues :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)])
returnValues fn stmts = do
    t <- Map.lookup (fnName fn) (envFunctions env) >>= integerType env . sigReturn
    return (t, [ (facts', convertValue ctx facts' (Just t) v, v)
               | (facts, Fix (Return (Just e))) <- stmts
               , facts /= Unreached
               , let (facts', v) = returned t facts (stripCast t e) ])
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- Evaluate a returned call after applying its transfer effects and
    -- post-call 'placesReturnedAtMost' bounds (mirroring 'setInt'); for an
    -- immutable call-result local, apply 'returnedCall'.
    returned t facts e = case unParen e of
        call@(Fix FunctionCall{}) ->
            let after = transferStmt ctx facts (Fix (ExprStmt call))
                v = intValue ctx after call
            in (after, v { ivAtMost = ivAtMost v ++ [ u | (u, rt) <- placesReturnedAtMost ctx call, rt == Just t ] })
        Fix (VarExpr (L _ _ v)) | Map.member v (fcCallVars ctx) ->
            let after = returnedCall ctx v facts
            in (after, intValue ctx after e)
        _ -> (facts, intValue ctx facts e)
    stripCast t e = case unParen e of
        Fix (CastExpr ty x) | integerType env (typeOfDecl ty) == Just t -> x
        _                                                               -> e

-- | Non-null buffer element lower bounds stored into struct pointer fields via
-- assignments or struct initializers ('Nothing' when mutated indirectly or
-- address-taken).
fieldStores :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Maybe Integer)]
fieldStores fn stmts =
    [ (key, size)
    | (facts, stmt) <- stmts
    , facts /= Unreached
    , (key, mRhs) <- [ (key, mRhs)
                     | (lhs, mRhs) <- concatMap writes (statementExprs stmt)
                     , Just key <- [fieldKey ctx lhs]
                     , maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (exprType ctx lhs) ]
                  ++ concat [ initialiserFields (fcEnv ctx) ty ini | (ty, ini) <- concatMap initialised (statementExprs stmt) ]
    , let rhsSize = mRhs >>= sizeOf ctx facts
    , rhsSize /= Just NullPointer
    , let size = rhsSize >>= lowerBound facts
    ]
  where
    ctx = fnCtx fn
    -- Only inspect non-array struct variable initializers and compound
    -- literals.
    initialised (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl ty _ dims)) (Just ini@(Fix InitialiserList{})) -> [(typeOfDecl ty, ini <$ guard (null dims))]
        CompoundLiteral ty ini@(Fix InitialiserList{}) -> [(typeOfDecl ty, Just ini)]
        _ -> []
    writes (Fix node) = case node of
        AssignExpr lhs C.AopEq rhs -> [(lhs, Just rhs)]
        AssignExpr lhs _ _         -> [(lhs, Nothing)]
        UnaryExpr C.UopIncr x      -> [(x, Nothing)]
        UnaryExpr C.UopDecr x      -> [(x, Nothing)]
        UnaryExpr C.UopAddress x   -> [(x, Nothing)]
        _                          -> []

-- | Candidate upper bounds for incremented integer struct fields, derived from
-- constant comparisons in the same function (@f >= k@ or @f < k@ suggests
-- @f <= k@; @f > k@ or @f <= k@ suggests @f <= k + 1@). Candidates are verified
-- globally across all stores by 'boundFields'.
comparedBounds :: Function -> [((Text, Text), Integer)]
comparedBounds fn =
    [ (k, b)
    | Fix (BinaryExpr x op y) <- subnodes (fnDefn fn)
    , Just cmp <- [comparison op]
    , (fe, cmp', ce) <- [(x, cmp, y), (y, flipCmp cmp, x)]
    , Just k <- [fieldKey ctx (unParen fe)]
    , Set.member k added
    , isJust (exprType ctx fe >>= integerType (fcEnv ctx))
    , Just c <- [number ce]
    , Just b <- [case cmp' of
                    CGe -> Just c
                    CLt -> Just c
                    CGt -> Just (c + 1)
                    CLe -> Just (c + 1)
                    _   -> Nothing]
    , b >= 0
    ]
  where
    ctx = fnCtx fn
    number e = case rangeOf ctx noFacts e of
        Range (Just a) (Just b) | a == b, null [ () | Fix (VarExpr (L _ _ w)) <- subnodes e, not (Map.member w (envConstants (fcEnv ctx))) ] -> Just a
        _ -> Nothing
    added = Set.fromList
        [ k
        | Fix n <- subnodes (fnDefn fn)
        , Just f <- [case n of
                        UnaryExpr C.UopIncr f    -> Just f
                        AssignExpr f C.AopPlus _ -> Just f
                        _                        -> Nothing]
        , Just k <- [fieldKey ctx (unParen f)]
        ]

-- | Inductively verify candidate upper bounds from 'comparedBounds' that
-- tighten 'envFieldRanges' (excluding structs in @withBytes@). Assumes all
-- candidates, re-analyzes affected functions, and drops any bound exceeded by
-- a store until a fixpoint is reached (structs start zero-initialized, so
-- non-negative bounds hold initially). Returns 'Nothing' if no candidate
-- survives.
boundFields :: Set.Set Text -> [Function] -> [(Set.Set Text, Set.Set (Text, Text))] -> Map (Text, Text) Integer
            -> (PassState, Env, Set.Set Text) -> Maybe (Env, PassState, Set.Set Text)
boundFields withBytes functions0 mentions bounds (pass, env, _) = go candidates
  where
    current k = Map.findWithDefault unknownRange k (envFieldRanges env)
    candidates = Map.filterWithKey (\k b -> Set.notMember (T.takeWhile (/= '@') (fst k)) withBytes && maybe True (> b) (rHigh (current k))) bounds
    go caps
        | Map.null caps = Nothing
        | Map.size held == Map.size caps = Just (env', pass', chgAgain)
        | otherwise = go held
      where
        assumed = env { envFieldRanges = Map.union (Map.mapWithKey (\k b -> intersectRange (current k) (Range Nothing (Just b))) caps) (envFieldRanges env) }
        using = Map.keysSet caps
        changedFor = (Map.fromList (zip [0 ..] [ not (Set.disjoint using used) | (_, used) <- mentions ]) Map.!)
        (pass', env', chgAgain, _) = calleesFirst True assumed (zip functions0 (map fst mentions)) changedFor pass
        given = Map.fromListWith hull [ (k, r) | (a, _) <- Map.elems (psDone pass'), (k, r, _) <- suFields (anSummary a), Map.member k caps ]
        held = Map.filterWithKey (\k b -> maybe True (maybe False (<= b) . rHigh) (Map.lookup k given)) caps

-- | Collect @(fieldKey, actualRange, optimisticRange)@ for every integer field
-- a function modifies via direct stores, inlined 'envParamStores' calls or
-- whole-struct copies into held arrays. A store provably @<=@ the prior field
-- value contributes only a lower bound. The optimistic range also assumes
-- unsigned decrements do not wrap.
fieldRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Range, Range)]
fieldRanges fn stmts =
    [ (key, actual, if takenDown facts lhs value && rLow (itCanHold t) == Just 0 then exactly 0 else actual)
    | (facts0, stmt) <- stmts
    , facts0 /= Unreached
    , let facts = countedDown ctx facts0 stmt
    , (lhs, value) <- concatMap stored (statementExprs stmt)
    , not (leftToCallers (fnName fn) lhs value)
    , Just key <- [heldKey ctx lhs]
    , Just t <- [exprType ctx lhs >>= integerType (fcEnv ctx)]
    , let actual = maybe (itCanHold t) (given facts lhs . convertValue ctx facts (Just t) . intValue ctx facts) value
    ]
    -- Inline field stores performed by closed direct callees in
    -- 'envParamStores' at their call sites so held-array keys stay separate.
    ++ [ (key, r, r)
       | (facts, stmt) <- stmts
       , not (isAssumed stmt)
       , (fs@Facts{}, (Fix (VarExpr (L pos _ g)), args)) <- callsWithFacts ctx facts stmt
       , Map.notMember g (fcTypes ctx)
       , givesCallers g
       , (f, j, k) <- Map.findWithDefault [] g (envParamStores env)
       , Just to <- [lookup j (zip [0 ..] args)]
       , Just from <- [lookup k (zip [0 ..] args)]
       , let place = Fix (PointerAccess to (L pos C.IdVar f))
       , Just key <- [heldKey ctx place]
       , Just t <- [exprType ctx place >>= integerType env]
       , let r = convertedRange ctx fs (Just t) from
       ]
    -- Propagate integer field ranges for whole-struct assignments into held
    -- arrays (0 for zeroed sources; skipped when source and destination share
    -- the same key).
    ++ [ (to, r, if known then r else exactly 0)
       | (facts, stmt) <- stmts
       , facts /= Unreached
       , Fix (AssignExpr lhs C.AopEq rhs) <- statementExprs stmt
       , Just t <- [resolveType env <$> exprType ctx lhs]
       , ctPointers t == 0, null (ctDims t)
       , let st = ctName t
       , any ((== st) . fst) (Set.toList (envHeld env))
       , Just fields <- [Map.lookup st (envStructs env)]
       , (f, ft) <- Map.toList fields
       , Just it <- [integerType env ft]
       , let field x = Fix (MemberAccess x (L (C.AlexPn 0 0 0) C.IdVar f))
       , Just to <- [heldKey ctx (field lhs)]
       , let from = heldKey ctx (field rhs)
       , from /= Just to
       , let srcRange = from >>= (`Map.lookup` envFieldRanges env)
             known = zeros rhs || isJust srcRange
             r | zeros rhs = exactly 0
               | otherwise = fromMaybe (itCanHold it) srcRange
       ]
  where
    env = fcEnv ctx
    through = Set.fromList (concat (Map.elems (envThrough env)))
    -- True when every call to @g@ is visible and direct, so its
    -- 'envParamStores' writes can be attributed at call sites instead.
    givesCallers g = Set.member g (envClosed env) && Set.notMember g through
    leftToCallers name lhs value = givesCallers name && case (unFix (unParen lhs), unParen <$> value) of
        (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f), Just (Fix (VarExpr (L _ _ q)))) ->
            or [ f' == f && lookup j (zip [0 ..] (fnArgs fn)) == Just p && lookup k (zip [0 ..] (fnArgs fn)) == Just q
               | (f', j, k) <- Map.findWithDefault [] name (envParamStores env) ]
        _ -> False
    zeros (Fix x) = case x of
        ParenExpr y                         -> zeros y
        CastExpr _ y                        -> zeros y
        CompoundLiteral _ y                 -> zeros y
        InitialiserList ys                  -> all zeros ys
        LiteralExpr C.Int (L _ _ "0")       -> True
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        VarExpr (L _ _ v)                   -> Set.member v (envZeroConsts env) && Map.notMember v (fcTypes ctx)
        _                                   -> False
    takenDown facts lhs = \case
        Just (Fix (BinaryExpr x C.BopMinus k)) -> isJust (pathOf lhs) && pathOf x == pathOf lhs && maybe False (>= 0) (rLow (rangeOf ctx facts k))
        _ -> False
    ctx = fnCtx fn
    stored (Fix node) = case node of
        AssignExpr lhs C.AopEq rhs    -> [(lhs, Just rhs)]
        AssignExpr lhs C.AopPlus rhs  -> [(lhs, Just (Fix (BinaryExpr lhs C.BopPlus rhs)))]
        AssignExpr lhs C.AopMinus rhs -> [(lhs, Just (Fix (BinaryExpr lhs C.BopMinus rhs)))]
        AssignExpr lhs _ _            -> [(lhs, Nothing)]
        UnaryExpr C.UopIncr x         -> [(x, Just (Fix (BinaryExpr x C.BopPlus one)))]
        UnaryExpr C.UopDecr x         -> [(x, Just (Fix (BinaryExpr x C.BopMinus one)))]
        UnaryExpr C.UopAddress x      -> [(x, Nothing)]
        _                             -> []
    one = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "1"))
    given facts lhs iv
        | Just (n, _) <- trackedPath ctx lhs
        , Just l <- exactForm iv
        , lowerLinAtLeast facts 0 (linVar n `linMinus` l)
        , Just lo <- rLow (ivRange iv) = exactly lo
        | otherwise = ivRange iv

-- | @(elementStruct, fieldName)@ pairs where every struct field named
-- @fieldName@ holding @elementStruct@ is either an inline array or an owned
-- pointer ('envOwnedFields'), eligible for per-array field range tracking
-- ('envHeld').
heldArrays :: Env -> Set.Set (Text, Text)
heldArrays env = Map.keysSet (Map.filter and (Map.fromListWith (++)
    [ ((ctName t, g), [not (null (ctDims t)) || (ctPointers t == 1 && Set.member (s, g) (envOwnedFields env))])
    | (s, fields) <- Map.toList (envStructs env)
    , (g, ty) <- Map.toList fields
    , let t = resolveType env ty
    , Map.member (ctName t) (envStructs env)
    , ctPointers t <= 1
    , ctPointers t == 1 || not (null (ctDims t))
    ]))

-- | Find @(field, ptrParam, valParam)@ triples where a function writes
-- @ptrParam->field = valParam@ (neither parameter modified) and every call
-- passes an element address of a held array, across at least two distinct
-- holding fields ('envParamStores').
paramStores :: [C.Node (Lexeme Text)] -> Map Text [(Text, Int, Int)]
paramStores nodes = Map.filter (not . null) $ Map.mapWithKey (\name -> filter (apart name)) direct
  where
    defs = [ (name, params, body) | n <- nodes, Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns n ]
    direct = Map.fromList
        [ (name, nub
            [ (f, j, k)
            | Fix (AssignExpr (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f))) C.AopEq rhs) <- subnodes body
            , Fix (VarExpr (L _ _ q)) <- [unParen rhs]
            , Just j <- [Map.lookup p paramIdx]
            , Just k <- [Map.lookup q paramIdx]
            , Set.notMember p changed, Set.notMember q changed
            ])
        | (name, params, body) <- defs
        , let paramIdx = Map.fromList [ (v, k) | (k, param) <- zip [0 ..] params, Just v <- [getParamName param] ]
              changed = assignedVars body <> Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
        ]
    -- Require every call site to pass a held-array element and at least two
    -- distinct holding array fields across call sites.
    apart name (_, j, _) = case traverse id (Map.findWithDefault [] (name, j) holders) of
        Just hs@(_ : _) -> length (nub hs) > 1
        _               -> False
    holders = Map.fromListWith (++)
        [ ((g, j), [holder locals arg])
        | (_, _, body) <- defs
        , let locals = Map.fromList [ (v, h) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- subnodes body, Just h <- [element ini] ]
        , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes body
        , Map.member g direct
        , (j, arg) <- zip [0 ..] args
        ]
    holder locals arg = case unParen arg of
        Fix (VarExpr (L _ _ v)) -> Map.lookup v locals
        x                       -> element x
    -- Extract holding field @h@ from @&x->h[i]@ or @&x.h[i]@.
    element x = case unParen x of
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess a _))) -> case unParen a of
            Fix (PointerAccess _ (L _ _ h)) -> Just h
            Fix (MemberAccess _ (L _ _ h))  -> Just h
            _                               -> Nothing
        _ -> Nothing

-- | Struct name pointed to by a single-indirection struct pointer type.
structPointee :: Env -> CType -> Maybe Text
structPointee env ty =
    let t = resolveType env ty
    in ctName t <$ guard (ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (envStructs env))

-- | Whether an expression is a call to an allocator ('envAllocSizes') or
-- zeroing allocator ('envZeroed').
isAllocation :: Env -> C.Node (Lexeme Text) -> Bool
isAllocation env e = case stripped e of
    Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) -> Map.member g (envAllocSizes env) || Set.member g (envZeroed env)
    _                                              -> False

-- | Find local struct pointers receiving a single-struct allocation
-- (@sizeof(S)@) and return @(var, structName, call)@. We track struct fields
-- until the pointer escapes ('madeFields').
freshObjects :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Text, Text, C.Node (Lexeme Text))]
freshObjects ctx body =
    [ (v, st, call)
    | (v, rhs) <- [ (v, rhs) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- subnodes body ]
               ++ [ (v, rhs) | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq rhs) <- subnodes body ]
    , Just st <- [Map.lookup v (fcTypes ctx) >>= structPointee env]
    , let call = stripped rhs
    , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- [call]
    , Just positions <- [Map.lookup g (envFreshAllocs env)]
    , let sizes = [ a | (i, a) <- zip [1 ..] args, i `elem` positions ]
    , length sizes == length positions
    , [Fix (SizeofType t)] <- [filter (not . isOne) sizes]
    , resolveType env (typeOfDecl t) == CType st 0 []
    ]
  where
    env = fcEnv ctx
    isOne (Fix (LiteralExpr C.Int (L _ _ "1"))) = True
    isOne _                                     = False

-- | Find structs with fields that may start zero-initialised or change via
-- untyped pointer calls (outside 'freshObjects' allocations). This includes
-- untracked allocations and struct pointers passed to non-releasing calls
-- expecting another pointer type (e.g. @void *@).
startedIn :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
startedIn ctx body = nubOrd (allocated' ++ given)
  where
    env = fcEnv ctx
    followed = [ call | (_, _, call) <- freshObjects ctx body ]
    returnType = do
        L _ _ name <- fcLoc ctx
        sigReturn <$> Map.lookup name (envFunctions env)
    allocated' =
        [ st
        | (ty, call) <- [ (t, stripped x) | e@(Fix (CastExpr _ x)) <- subnodes body, isAllocation env x, Just t <- [exprType ctx e] ]
                     ++ [ (ty, stripped rhs) | Fix (VarDeclStmt d (Just rhs)) <- subnodes body, isAllocation env rhs, Just (_, ty) <- [declType env d] ]
                     ++ [ (ty, stripped rhs) | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes body, isAllocation env rhs, Just ty <- [exprType ctx lhs] ]
                     ++ [ (ty, stripped rhs) | Fix (Return (Just rhs)) <- subnodes body, isAllocation env rhs, Just ty <- [returnType] ]
        , Just st <- [structPointee env ty]
        , call `notElem` followed
        ]
    given =
        [ st
        | Fix (FunctionCall f args) <- subnodes body
        , not (isAssume f)
        , (k, a) <- zip [0 ..] args
        , Just st <- [exprType ctx (stripped a) >>= structPointee env]
        , not (ownType f k st)
        , not (releasedAt (fcSummaries ctx) (fcTypes ctx) f k)
        ]
    ownType f k st = case signatureOf ctx f of
        Just (_, sig) | Just (Just param) <- lookup k (zip [0 ..] (sigParams sig)) -> structPointee env (paramType param) == Just st
        _ -> False

-- | Struct types instantiated by value outside function prototypes (locals,
-- globals, arrays, constants, struct fields, and compound literals), which may
-- be zero-initialized.
declaredStructs :: Env -> C.Node (Lexeme Text) -> [Text]
declaredStructs env (Fix node) = case node of
    FunctionPrototype{} -> []
    VarDecl{} | Just (_, t) <- declType env (Fix node) -> self t ++ rest
    ConstDefn _ ty _ _ -> self (typeOfDecl ty) ++ rest
    CompoundLiteral ty _ -> self (typeOfDecl ty) ++ rest
    _ -> rest
  where
    rest = concatMap (declaredStructs env) (toList node)
    self ty = let t = resolveType env ty in [ ctName t | ctPointers t == 0, Map.member (ctName t) (envStructs env) ]

-- | Integer field ranges of each freshly allocated struct ('freshObjects') at
-- every point where the pointer escapes (returned, stored, or passed to a
-- non-releasing call; see 'releasedAt'). Unreferenced fields default to 0.
madeFields :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Range)]
madeFields fn stmts =
    [ ((st, f), maybe (exactly 0) (\n -> placeRange ctx n facts) (placeName ctx (Path v [Deref, Field f])))
    | (v, st) <- Map.toList (fcFresh ctx)
    , let fields = [ f | (f, ft) <- maybe [] Map.toList (Map.lookup st (envStructs env)), isJust (integerType env ft) ]
    , not (null fields)
    , (facts, stmt) <- stmts
    , facts /= Unreached
    , letGo v stmt
    , f <- fields
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    isV v x = case stripped x of
        Fix (VarExpr (L _ _ w)) -> w == v
        _                       -> False
    -- A bare boolean test on @v@ checks nullability, not escape.
    letGo v stmt = not (isV v stmt) && goesOut v stmt
    goesOut v (Fix node) = case node of
        VarExpr (L _ _ w) -> w == v
        PointerAccess b _ | isV v b -> False
        MemberAccess (Fix (UnaryExpr C.UopDeref b)) _ | isV v b -> False
        BinaryExpr a op b | isJust (comparison op) -> any (\x -> not (isV v x) && goesOut v x) [a, b]
        UnaryExpr C.UopNot x | isV v x -> False
        SizeofExpr _ -> False
        AssignExpr lhs _ rhs | isV v lhs -> goesOut v rhs
        VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) (Just rhs) | w == v -> goesOut v rhs
        FunctionCall f args -> goesOut v f || or
            [ if isV v a then not (isAssume f || releasedAt (fcSummaries ctx) (fcTypes ctx) f k) else goesOut v a
            | (k, a) <- zip [0 ..] args ]
        _ -> any (goesOut v) (toList node)

-- | Return unions and structs with non-zero initialisers. We treat those field
-- values as unconstrained.
initialisedWith :: Env -> C.Node (Lexeme Text) -> [Text]
initialisedWith env (Fix node) = case node of
    Union (L _ _ name) _ -> name : rest
    VarDeclStmt (Fix (VarDecl ty _ _)) (Just e) -> given (typeOfDecl ty) e ++ rest
    ConstDefn _ ty _ e -> given (typeOfDecl ty) e ++ rest
    CompoundLiteral ty e -> given (typeOfDecl ty) e ++ rest
    _ -> rest
  where
    rest = concatMap (initialisedWith env) (toList node)
    given ty e
        | allZero e = []
        | otherwise = [ ctName t | let t = resolveType env ty, ctPointers t == 0, Map.member (ctName t) (envStructs env) ]
    allZero (Fix e) = case e of
        InitialiserList es                      -> all allZero es
        LiteralExpr C.Int (L _ _ "0")           -> True
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        LiteralExpr C.Bool (L _ _ "false")      -> True
        _                                       -> False

-- | All subexpressions evaluated directly by a statement, skipping
-- unevaluated @sizeof@ operands and nested statements (which have their own
-- CFG nodes).
statementExprs :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
statementExprs e0 = go e0 []
  where
    go = stepEval id go (\_ a b -> go a . go b) (\c a b -> go c . go a . go b)
        (\e@(Fix n) rest -> e : foldr go rest n)

-- | Return struct pointer fields recursively initialised by non-zero top-level
-- initialisers outside functions; we leave sizes untracked.
initialisedFields :: Env -> C.Node (Lexeme Text) -> [(Text, Text)]
initialisedFields env (Fix node) = case node of
    FunctionDefn{} -> []
    VarDeclStmt (Fix (VarDecl ty _ _)) (Just ini@(Fix InitialiserList{})) -> given (typeOfDecl ty) ini ++ rest
    CompoundLiteral ty ini -> given (typeOfDecl ty) ini ++ rest
    _ -> rest
  where
    rest = concatMap (initialisedFields env) (toList node)
    given ty ini = [ key | not (zeroInitialiser ini), (key, _) <- initialiserFields env ty Nothing ]

-- | Extract @(structFieldKey, maybeExpr)@ for pointer fields populated by a
-- struct initializer list (matching fields in declaration order and recursing
-- into nested structs). Zero initializers and omitted fields yield @nullptr@
-- and are skipped.
initialiserFields :: Env -> CType -> Maybe (C.Node (Lexeme Text)) -> [((Text, Text), Maybe (C.Node (Lexeme Text)))]
initialiserFields env ty = go Set.empty (resolveType env ty)
  where
    go seen t mIni
        | ctPointers t > 0 || Set.member (ctName t) seen = []
        | Just ini <- mIni, zeroInitialiser ini = []
        | Just (Fix (InitialiserList es)) <- mIni
        , Just order <- Map.lookup (ctName t) (envFieldOrder env)
        , Just fields <- Map.lookup (ctName t) (envStructs env) = concat
            [ if ctPointers ft > 0 && null (ctDims ft) then [((ctName t, f), Just e)]
              else go (Set.insert (ctName t) seen) ft { ctDims = [] } (e <$ guard (null (ctDims ft)))
            | (f, e) <- zip order es
            , Just ft <- [resolveType env <$> Map.lookup f fields]
            ]
        | otherwise = concat
            [ if ctPointers ft > 0 && null (ctDims ft) then [((ctName t, f), Nothing)] else go (Set.insert (ctName t) seen) ft { ctDims = [] } Nothing
            | (f, ft0) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
            , let ft = resolveType env ft0
            ]

-- | Check outliving buffer/length pairs at implicit fallthrough exits (blocks
-- reaching exit without a @return@ statement).
endFailures :: Function -> CFG Text Facts -> [Failure]
endFailures fn cfg =
    [ fl
    | node <- Map.elems cfg
    , any (`Set.member` exits) (cfgSuccs node)
    , not (endsInReturn (cfgStmts node))
    , fl <- checkPairs ctx (foldl' (stepFacts ctx) (cfgInFacts node) (cfgStmts node)) (fcLoc ctx)
        (filter prOutlives (fcPairs ctx))
    ]
  where
    ctx = fnCtx fn
    exits = Set.fromList [ cfgNodeId node | node <- Map.elems cfg, null (cfgSuccs node), null (cfgStmts node) ]
    endsInReturn stmts = case reverse stmts of
        Fix Return{} : _ -> True
        _                -> False

-- | Deduplicate buffer needs and drop any need dominated by another with the
-- same variable terms and a strictly larger constant.
pruneNeeds :: [Lin] -> [Lin]
pruneNeeds needs = nub [ n | n <- needs, not (any (covers n) needs) ]
  where
    covers n m = linVars m == linVars n && linConst m > linConst n

-- | Collect statement check failures used to derive interprocedural caller
-- requirements (only needed for closed or directly-called functions).
summaryFailures :: Function -> [(Facts, C.Node (Lexeme Text))] -> [Failure]
summaryFailures fn stmts
    | fnClosed fn || fnDirect fn = concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ]
    | otherwise = []

-- | Symbolic variable representing a buffer parameter's element count.
sizeName :: Text -> Text
sizeName p = "size(" <> p <> ")"

-- | Symbolic variable for the per-element buffer size of a pointer-array
-- parameter.
eachName :: Text -> Text
eachName p = "each(" <> p <> ")"

-- | Negative map key encoding per-element needs of pointer-array parameter
-- @k@, distinct from direct parameter keys in 'needsOf'.
eachKey :: Int -> Int
eachKey k = negate k - 1

-- | Decode a parameter position from an 'eachKey' key.
eachAt :: Int -> Maybe Int
eachAt key = if key < 0 then Just (negate key - 1) else Nothing

-- | Per-element buffer 'Size' for a pointer array: symbolic 'eachName' for a
-- holding parameter ('fcHolds'), or the minimum stored array size for a
-- tracked local array ('fcEachSizes').
eachSize :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Size
eachSize ctx e = case unFix (unParen e) of
    VarExpr (L _ _ a)
        | Set.member a (fcHolds ctx) -> Just (Size (linVar (eachName a)))
        | Just n <- Map.lookup a (fcEachSizes ctx) -> Just (elements n)
    _ -> Nothing

-- | Find pointer-array parameters with elements only read by indexing (never
-- written, incremented/decremented or address-taken).
holdingParams :: Env -> [(Text, CType)] -> C.Node (Lexeme Text) -> Set.Set Text
holdingParams env own body = Set.fromList [ p | (p, ty) <- own, pointerArray env ty, onlyIndexed (const False) p body ]

-- | Whether a type is a pointer-to-pointer or 1D array of pointers.
pointerArray :: Env -> CType -> Bool
pointerArray env ty = let t = resolveType env ty in ctPointers t >= 1 && ctPointers t + length (ctDims t) == 2

-- | Whether variable @a@ is only read via indexing @a[i]@ (no writes,
-- address-of, or ++/--) or passed whole to a call position approved by
-- @allows@.
onlyIndexed :: ((Text, Int) -> Bool) -> Text -> C.Node (Lexeme Text) -> Bool
onlyIndexed allows a = go
  where
    go (Fix node) = case node of
        AssignExpr lhs _ rhs -> not (mentionsVar a lhs) && go rhs
        UnaryExpr o x | o `elem` [C.UopAddress, C.UopIncr, C.UopDecr] -> not (mentionsVar a x)
        ArrayAccess (Fix (VarExpr (L _ _ v))) i | v == a -> go i
        FunctionCall (Fix (VarExpr (L _ _ g))) args ->
            and [ (isArray arg && allows (g, k)) || go arg | (k, arg) <- zip [0 ..] args ]
        VarExpr (L _ _ v) -> v /= a
        _ -> all go node
    isArray x = case unFix (unParen x) of
        VarExpr (L _ _ v) -> v == a
        _                 -> False

-- | Map each uninitialized local pointer array that is only populated by
-- element-wise assignments from fixed-size arrays (and only read by indexing
-- or passed to 'envHolds' parameters) to the minimum stored array size.
-- Assumes elements are initialized before being read.
eachSizesIn :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Map Text Integer
eachSizesIn env types body = Map.fromList
    [ (a, minimum sizes)
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ a) [_])) Nothing) <- subnodes body
    , maybe False (pointerArray env) (Map.lookup a types)
    , onlyIndexed (\(g, k) -> maybe False (Set.member k) (Map.lookup g (envHolds env))) a (withoutStores a body)
    , Just sizes@(_ : _) <- [traverse fixedSize [ rhs | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes body, elementOf' a lhs ]]
    ]
  where
    elementOf' a lhs = case unFix lhs of
        ArrayAccess (Fix (VarExpr (L _ _ v))) _ -> v == a
        _                                       -> False
    -- Replace element stores @a[i] = rhs@ with their index and RHS so
    -- 'onlyIndexed' can check the rest of the body.
    withoutStores a (Fix node) = case node of
        AssignExpr lhs@(Fix (ArrayAccess _ i)) C.AopEq rhs | elementOf' a lhs -> Fix (Group [withoutStores a i, withoutStores a rhs])
        _ -> Fix (fmap (withoutStores a) node)
    fixedSize rhs = case ctDims . resolveType env <$> typeOfExpr env types rhs of
        Just (Range (Just n) (Just m) : _) | n == m -> Just n
        _                                           -> Nothing

-- | Infer caller buffer-size requirements for a function with known call sites
-- ('fnDirect') from its check failure deficits, expressed in unmodified
-- parameter positions (@#k@).
needsOf :: Function -> [Failure] -> Map Int [Lin]
needsOf fn failures
    | not (fnDirect fn) = Map.empty
    | otherwise = Map.map pruneNeeds $ Map.fromListWith (++)
        [ (k, [need'])
        | fl <- failures
        , Just (size, needed) <- [flDeficit fl]
        , (k0, p) <- zip [0 ..] (fnArgs fn)
        , (k, sz) <- [(k0, sizeName p), (eachKey k0, eachName p)]
        , Map.lookup sz (linVars size) == Just 1
        , let need = needed `linMinus` (size `linMinus` linVar sz)
        , Just need' <- [byPosition fn need]
        ]

-- | Rewrite a linear expression over unmodified parameters to use 0-based
-- @#k@ position keys.
byPosition :: Function -> Lin -> Maybe Lin
byPosition fn (Lin vars c) = (`Lin` c) . Map.fromList <$> traverse (\(v, n) -> (\k -> ("#" <> T.pack (show k), n)) <$> Map.lookup v (fnParams fn)) (Map.toList vars)

-- | Hull of unmodified parameter ranges across all reachable @return true@
-- sites of a @bool@-returning function.
trueRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Map Int Range)
trueRanges fn stmts = do
    trues <- trueFacts fn stmts
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange (fnCtx fn) p fs | fs <- trues ])
        | (p, k) <- Map.toList (fnParams fn) ]

-- | Hull of unmodified integer parameter ranges across all reachable non-null
-- return sites of a pointer-returning function.
nonNullRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Map Int Range)
nonNullRanges fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    guard (isPointerType (resolveType env (sigReturn sig)))
    let returns = [ fs | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, not (isNullptr e) ]
    guard (not (null returns))
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange ctx p fs | fs <- returns ])
        | (p, k) <- Map.toList (fnParams fn), isJust (Map.lookup p (fcTypes ctx) >>= integerType env) ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Collect narrowed 'Facts' at every reachable return site of a
-- @bool@-returning function where the returned expression can be true.
trueFacts :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [Facts]
trueFacts fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    guard (resolveType env (sigReturn sig) == CType "bool" 0 [])
    let trues = [ fs' | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, rangeOf ctx fs e /= exactly 0
                      , let fs' = narrow ctx True e fs, fs' /= Unreached ]
    trues <$ guard (not (null trues))
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Linear lower bounds over unmodified integer parameters and
-- parameter-rooted paths that hold at every success return ('succeededFacts').
madeSums :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [(Map ParamPlace Integer, Integer)]
madeSums fn stmts = placeSums fn (const True) <$> succeededFacts fn stmts

-- | Linear lower bounds involving at least one stored parameter path that hold
-- across all function exits ('endFacts').
leavesSums :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> [(Map ParamPlace Integer, Integer)]
leavesSums fn cfg stmts = case endFacts fn cfg stmts of
    []   -> []
    ends -> placeSums fn (any (`elem` storedPlaces (fnCtx fn) (fnDefn fn)) . Map.keys) ends

-- | Extract linear lower bounds over unmodified parameters and
-- parameter-rooted paths that hold across every state in @facts@ (from
-- explicit inequalities, linear equalities, and pairwise differences involving
-- stored places), filtered by @wanted@.
placeSums :: Function -> (Map Text Integer -> Bool) -> [Facts] -> [(Map ParamPlace Integer, Integer)]
placeSums fn wanted facts =
    [ (placed, minimum bounds)
    | (g, apart) <- Map.toList sums
    , wanted g
    -- Pairwise differences for stored places may require full elimination
    -- ('provedLower').
    , let least = if apart then provedLower else lowerLin
    , Just bounds <- [traverse (\fs -> least fs (Lin g 0)) facts]
    , Just placed <- [Map.fromList <$> traverse (\(v, n) -> (\pl -> (pl, n)) <$> paramPlace fn v) (Map.toList g)]
    ]
  where
    places = Set.toList $ Set.fromList
        [ v
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , v <- concatMap (Map.keys . coeffsMap) (Map.keys ineqs) ++ concat [ [v, w] | (v, (w, _)) <- Map.toList linear ]
        , isJust (paramPlace fn v) ]
    sums = Map.fromListWith (&&) $
        [ (g, False)
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , g <- map coeffsMap (Map.keys ineqs) ++ concat [ [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] | (v, (w, _)) <- Map.toList linear, v /= w ]
        , all (isJust . paramPlace fn) (Map.keys g) ]
        ++ [ (g, True) | v <- places, v `elem` stored, w <- places, v /= w, g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] ]
    stored = storedPlaces (fnCtx fn) (fnDefn fn)

-- | Summarize net deltas on stored parameter-rooted integer places across all
-- success returns ('envMadeChanges'): lower and upper bounds on
-- @(new - entry - lin)@ where @lin@ is 0 or an unmodified integer parameter.
madeChanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
madeChanges fn stmts = do
    succeeded <- succeededFacts fn stmts
    let changes =
            [ (pl, lin', lo, hi)
            | n <- storedPlaces ctx (fnDefn fn)
            , Just pl@(ParamPlace _ (_ : _)) <- [paramPlace fn n]
            , lin <- linConstant 0 : [ linVar p | p <- Map.keys (fnParams fn), isJust (Map.lookup p (fcTypes ctx) >>= integerType env) ]
            , let d = linVar n `linMinus` linVar (entryVar n) `linMinus` lin
                  lo = minimum <$> traverse (`lowerLin` d) succeeded
                  hi = maximum <$> traverse (`upperLin` d) succeeded
            , isJust lo || isJust hi
            , Just lin' <- [byPosition fn lin]
            ]
    changes <$ guard (not (null changes))
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Return parameter-rooted integer paths that the body assigns, increments or
-- decrements. We snapshot them at entry via 'entryVar'.
storedPlaces :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
storedPlaces ctx body = nub
    [ n
    | x <- [ lhs | Fix (AssignExpr lhs _ _) <- subnodes body ]
        ++ [ x | Fix (UnaryExpr op x) <- subnodes body, op `elem` [C.UopIncr, C.UopDecr] ]
    , Just n <- [placeOf ctx x]
    , Just info <- [Map.lookup n (fcPaths ctx)]
    , Set.member (pathRoot (piPath info)) (fcParams ctx)
    , isJust (piType info >>= integerType (fcEnv ctx))
    ]

-- | Post-exit value ranges for tracked integer paths rooted at unmodified
-- pointer parameters across all exits (after return-expression evaluation),
-- omitting trivial full-type ranges.
leavesOf :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> Map ParamPlace Range
leavesOf fn cfg stmts = Map.fromList
    [ (pl, r)
    | not (null ends)
    , (n, info) <- Map.toList (fcPaths ctx)
    , Just t <- [piType info >>= integerType env]
    , Just pl@(ParamPlace k (_ : _)) <- [paramPlace fn n]
    , there@(_ : _) <- [Map.findWithDefault ends k withOne]
    , let r = foldr1 hull [ placeRange ctx n fs | fs <- there ]
    , r /= itCanHold t
    , r /= unknownRange
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    ends = endFacts fn cfg stmts
    -- Pair each return-site exit state with its @return@ statement.
    atReturns = [ (fs', Just stmt) | (fs, stmt@(Fix Return{})) <- stmts, fs /= Unreached, let fs' = stepFacts ctx fs stmt, fs' /= Unreached ]
    returns = atReturns ++ [ (fs, Nothing) | fs <- drop (length atReturns) ends ]
    -- Exclude exits guarded by @p == nullptr@: the dereferenced path cannot
    -- exist on that branch, and a caller passing a valid pointer will not take
    -- it.
    withOne = Map.fromList
        [ (k, [ fs | (fs, ret) <- returns, maybe True (`notElem` under) ret ])
        | (k, p) <- zip [0 :: Int ..] (fnArgs fn)
        , Set.notMember p assigned
        , let under = concat [ subnodes body | Fix (IfStmt c body _) <- nodes, isNullTest p c ]
        , not (null under)
        ]
    nodes = subnodes (fnDefn fn)
    assigned = assignedVars (fnDefn fn)
    isNullTest p c = case unFix (unParen c) of
        BinaryExpr (Fix (VarExpr (L _ _ v))) C.BopEq r -> v == p && isNullptr r
        _                                              -> False

-- | Reachable exit states of a function, after evaluating each @return@
-- statement or falling off the end of a non-returning exit block.
endFacts :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> [Facts]
endFacts fn cfg stmts = filter (/= Unreached) $
    [ stepFacts ctx fs stmt | (fs, stmt@(Fix Return{})) <- stmts, fs /= Unreached ]
    ++ [ foldl' (stepFacts ctx) (cfgInFacts node) (cfgStmts node)
       | node <- Map.elems cfg
       , any (`Set.member` exits) (cfgSuccs node)
       , case reverse (cfgStmts node) of
           Fix Return{} : _ -> False
           _                -> True
       ]
  where
    ctx = fnCtx fn
    exits = Set.fromList [ cfgNodeId node | node <- Map.elems cfg, null (cfgSuccs node), null (cfgStmts node) ]

-- | Hull of pointee ranges across all success returns ('succeededFacts') for
-- integer-pointer parameters in 'fnStores'.
madeStores :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Int Range
madeStores fn stmts = fromMaybe Map.empty $ do
    succeeded <- succeededFacts fn stmts
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange (fnCtx fn) name fs | fs <- succeeded ])
        | (p, k) <- Map.toList (fnStores fn)
        , Just name <- [placeName (fnCtx fn) (Path p [Deref])]
        ]

-- | Convert an unmodified parameter or tracked path rooted at one into a
-- position-based 'ParamPlace'.
paramPlace :: Function -> Text -> Maybe ParamPlace
paramPlace fn v = case Map.lookup v (fnParams fn) of
    Just k -> Just (ParamPlace k [])
    Nothing -> do
        Path root steps <- piPath <$> Map.lookup v (fcPaths (fnCtx fn))
        k <- Map.lookup root (fnParams fn)
        ParamPlace k <$> paramSteps (fnParams fn) steps

-- | Narrowed 'Facts' at every reachable success return: @true@ for @bool@
-- functions, @0@ for integer functions, or non-null for pointer functions.
succeededFacts :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [Facts]
succeededFacts fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    if resolveType env (sigReturn sig) == CType "bool" 0 [] then trueFacts fn stmts
    else if isPointerType (resolveType env (sigReturn sig)) then
        let made = [ fs'
                   | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, not (isNullptr e)
                   , let fs' = narrow ctx True (Fix (BinaryExpr e C.BopNe nullptrExpr)) fs, fs' /= Unreached ]
        in made <$ guard (not (null made))
    else do
        _ <- integerType env (sigReturn sig)
        let zeros = [ fs'
                    | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, exactly 0 `within` rangeOf ctx fs e
                    , let fs' = narrow ctx True (Fix (BinaryExpr e C.BopEq zero)) fs, fs' /= Unreached ]
        zeros <$ guard (not (null zeros))
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    zero = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))
    nullptrExpr = Fix (LiteralExpr C.ConstId (L (C.AlexPn 0 0 0) C.IdVar "nullptr"))

-- | Find double-pointer out-parameters (@T **@) with unmodified pointees on
-- every path to a failure return (@false@ for @bool@, non-zero for integer
-- functions). No store, address-of or modifying call may affect the pointee in
-- any backward-reachable block.
keptOnFail :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> [ParamPlace]
keptOnFail fn cfg stmts = fromMaybe [] $ do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    let addresses = [ k | (k, Just param) <- zip [0 ..] (sigParams sig), ctPointers (resolveType env (paramType param)) >= 2 ]
    guard (not (null addresses))
    let isBool = resolveType env (sigReturn sig) == CType "bool" 0 []
    guard (isBool || isJust (integerType env (sigReturn sig)))
    let mayFail fs e
            | isBool    = exactly 0 `within` rangeOf ctx fs e
            | otherwise = rangeOf ctx fs e /= exactly 0
        -- Align node IDs with 'statementFacts' order.
        nodeIds = concatMap (\nd -> cfgNodeId nd <$ cfgStmts nd) (Map.elems cfg)
        ends = nubOrd [ i | (i, (fs, Fix (Return (Just e)))) <- zip nodeIds stmts, fs /= Unreached, mayFail fs e ]
        candidates =
            [ (pl, info)
            | (n, info) <- Map.toList (fcPaths ctx)
            , Just pl@(ParamPlace k [Deref]) <- [paramPlace fn n]
            , k `elem` addresses
            ]
    guard (not (null ends) && not (null candidates))
    -- Collect all stores, address-of expressions, and call effects in blocks
    -- that can reach a failing return.
    let onTheWay = concatMap subnodes (concatMap cfgStmts (mapMaybe (`Map.lookup` cfg) (Set.toList (reaching ends))))
        stored = [ x | Fix (AssignExpr x _ _) <- onTheWay ] ++ [ x | Fix (UnaryExpr o x) <- onTheWay, o `elem` [C.UopIncr, C.UopDecr] ]
        storedPaths = [ (canonical ctx <$> pathOf x, resolveType env <$> exprType ctx x) | x <- stored ]
        addressed = [ pathRoot <$> pathOf x | Fix (UnaryExpr C.UopAddress x) <- onTheWay ]
        effects = [ callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f args | Fix (FunctionCall f args) <- onTheWay ]
        changes info =
            let p = piPath info
            in any (mayBe info) storedPaths
               || any (maybe True (== pathRoot p)) addressed
               || any (\eff -> mayChange (fcSummaries ctx) eff (piFoot info)) effects
    return [ pl | (pl, info) <- candidates, not (changes info) ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reaching seeds = go (Set.fromList seeds) seeds
      where
        go seen [] = seen
        go seen (x : xs) =
            let next = [ s | Just nd <- [Map.lookup x cfg], s <- cfgPreds nd, Set.notMember s seen ]
            in go (foldr Set.insert seen next) (next ++ xs)
    -- Whether a store writes @info@ directly or indirectly via a matching type.
    mayBe info (path, ty) = case path of
        Just q | q == piPath info -> True
        Just (Path _ [])          -> False
        _                         -> fromMaybe True ((==) <$> ty <*> piType info)

-- | For each parameter-rooted buffer place at offset 0 on all success returns
-- ('succeededFacts'), find a non-zero linear expression over unmodified
-- integer parameters that lower-bounds its size everywhere (allowing @nullptr@
-- only where the required size is @<= 0@).
madeSizes :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map ParamPlace Lin
madeSizes fn stmts = fromMaybe Map.empty $ do
    succeeded <- succeededFacts fn stmts
    let candidates = Map.fromListWith (++)
            [ (n, [base])
            | fs <- succeeded
            , n <- Map.keys (fcPaths (fnCtx fn))
            , Just (Size base) <- [sizeAt fs n]
            , isJust (byPosition fn base)
            -- Ignore trivial constant <= 0 sizes.
            , not (Map.null (linVars base)) || linConst base > 0
            ]
    return $ Map.fromList
        [ (pl, l')
        | (n, ls) <- Map.toList candidates
        , Just pl <- [paramPlace fn n]
        , l : _ <- [filter (\l -> all (holds n l) succeeded) (nub ls)]
        , Just l' <- [byPosition fn l]
        ]
  where
    -- Buffer size of @n@ when its offset is provably 0.
    sizeAt fs n = case fs of
        Facts{fPointers = ps, fInts = is}
            | Just (Pointer _ size) <- Map.lookup n ps
            , Map.lookup (offsetVar n) is == Just (exactly 0) -> Just size
        _ -> Nothing
    holds n l fs = case sizeAt fs n of
        Just (Size s)    -> lowerLinAtLeast fs 0 (s `linMinus` l)
        Just NullPointer -> upperLinAtMost fs 0 l
        _                -> False

-- | Infer required linear relations (@>= 0@) across unmodified integer
-- parameters for a 'fnDirect' function from multi-variable or scaled
-- single-variable check deficits.
relationsOf :: Function -> [Failure] -> [Lin]
relationsOf fn failures = nub
    [ rel
    | fnDirect fn
    , fl <- failures
    , Just (size, needed) <- [flDeficit fl]
    , let short@(Lin vars _) = size `linMinus` needed
    , case Map.elems vars of
        []  -> False
        [n] -> abs n /= 1
        _   -> True
    , Just rel <- [byPosition fn short]
    ]

-- | Infer single-parameter integer range requirements on unmodified
-- parameters: minimum values from 'flRequirement' (for 'fnClosed' functions)
-- and unit-coefficient single-variable bounds from 'flDeficit' (for 'fnDirect'
-- functions).
requirementsOf :: Function -> [Failure] -> Map Int Range
requirementsOf fn failures = Map.fromListWith intersectRange (least ++ bounds)
  where
    least =
        [ (k, Range (Just r) Nothing)
        | fnClosed fn
        , fl <- failures
        , Just (v, r) <- [flRequirement fl]
        , Just k <- [Map.lookup v (fnParams fn)]
        ]
    -- Solve @n * v + c >= 0@ for @abs n == 1@.
    bounds =
        [ (k, if n > 0 then Range (Just (negate c)) Nothing else Range Nothing (Just c))
        | fnDirect fn
        , fl <- failures
        , Just (size, needed) <- [flDeficit fl]
        , let Lin vars c = size `linMinus` needed
        , [(v, n)] <- [Map.toList vars]
        , abs n == 1
        , Just k <- [Map.lookup v (fnParams fn)]
        ]

-- | Infer upper bounds on the initial pointee values of 'fnStores' parameters
-- for a 'fnDirect' function, from constant-size buffer deficits involving
-- local copies in 'fnCopies'.
pointeeRequirements :: Function -> [Failure] -> Map Int Integer
pointeeRequirements fn failures = Map.fromListWith min
    [ (k, most - c)
    | fnDirect fn
    , fl <- failures
    , Just (Lin sizeVars most, Lin vars c) <- [flDeficit fl]
    , Map.null sizeVars
    , [(v, 1)] <- [Map.toList vars]
    , Just k <- [Map.lookup v (fnCopies fn)]
    ]

-- | Collect hull ranges of integer arguments passed by this function to closed
-- callees ('envClosed'), keyed by callee (or specialized copy key) and 0-based
-- parameter position.
givenTo :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Text (Map Int Range)
givenTo fn stmts = Map.fromListWith (Map.unionWith hull)
    [ (callee, Map.fromList [ (k, fromMaybe (convertedRange ctx fs (Just t) arg) (mfilter (`within` itCanHold t) (stored arg)))
                            | (k, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
                            , Just t <- [integerType env (paramType param)] ])
    | (facts, stmt) <- stmts
    -- Skip synthetic CFG assumes; conditions are visited where evaluated.
    , not (isAssumed stmt)
    , (fs, (f, args)) <- callsWithFacts ctx facts stmt
    , Just (name, sig) <- [signatureOf ctx f]
    , Set.member name (envClosed env)
    , (callee, stored) <- case dispatchedCall ctx f of
        Just (b, st) -> concat
            [ maybe [(g, storedWith b st g)] (map (\(key, site) -> (key, storedAt b st g site))) (Map.lookup g (envCopies env))
            | g <- calleesOf ctx f ]
        Nothing      -> [ (routedCall fn f name, const Nothing) ]
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- When an argument reads a sibling field of the dispatched callback
    -- object, refine its range from values stored with callback @g@ (plus any
    -- callback-agnostic stores).
    storedWith b st g arg = do
        (b', st', v) <- fieldAt env (fcTypes ctx) arg
        guard (st' == st && showNodePlain (unParen b) == showNodePlain (unParen b'))
        guard (Set.notMember g (rdNamed (envRegistered env)))
        values <- Map.map (foldl1 hull . Map.elems) <$> Map.lookup (st, v) (envStored env)
        r <- Map.lookup (Just g) values
        return (maybe r (hull r) (Map.lookup Nothing values))
    -- For a specialized callback copy ('planCopies'), use values stored at its
    -- registration site plus any unplanned sites (falling back to all sites if
    -- that site does not store the field).
    storedAt b st g site arg = do
        (b', st', v) <- fieldAt env (fcTypes ctx) arg
        guard (st' == st && showNodePlain (unParen b) == showNodePlain (unParen b'))
        values <- Map.lookup (st, v) (envStored env)
        let byPlace = [ m | k <- [Just g, Nothing], Just m <- [Map.lookup k values] ]
            planned = Set.fromList (map snd (Map.findWithDefault [] g (envCopies env)))
            atPlace = [ r | m <- byPlace, Just r <- [Map.lookup site m] ]
            unplanned = [ r | m <- byPlace, (place, r) <- Map.toList m, Set.notMember place planned ]
            every = concatMap Map.elems byPlace
        case (atPlace, every) of
            ([], [])     -> Nothing
            ([], r : rs) -> Just (foldl' hull r rs)
            (r : rs, _)  -> Just (foldl' hull r (rs ++ unplanned))

-- | Match a call through a registered callback field ('envRegistered'),
-- returning @(objectExpr, structName)@.
dispatchedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text)
dispatchedCall ctx f = do
    (b, st, cb) <- fieldAt env (fcTypes ctx) f
    guard (maybe False (Set.member cb) (Map.lookup st (rdStructs (envRegistered env))))
    _ <- pathOf (unParen b)
    return (b, st)
  where
    env = fcEnv ctx

-- | Resolve the target key for a direct call: either the specialized callee
-- copy planned for this call site ('fnCallees') or the callee's own name.
routedCall :: Function -> C.Node (Lexeme Text) -> Text -> Text
routedCall fn f name = case f of
    Fix (VarExpr (L (C.AlexPn offset _ _) _ _)) | Just key <- Map.lookup offset (fnCallees fn) -> key
    _ -> name

-- | Whether a statement is a synthetic CFG branch assumption
-- (@__tokstyle_assume_*@).
isAssumed :: C.Node (Lexeme Text) -> Bool
isAssumed (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _)))) = "__tokstyle_assume_" `T.isPrefixOf` f
isAssumed _ = False

-- | Retrieve linear invariants stored with callback @g@ ('envStoredSums') over
-- sibling fields passed to a dispatched callback. An invariant applies when
-- every registration site writing the value fields records that invariant. For
-- a specialised copy, restrict to the copy site plus unplanned sites if that
-- site writes the fields.
storedSumsAt :: FunctionCtx Text -> C.Node (Lexeme Text) -> Text -> Text -> Maybe Text -> [C.Node (Lexeme Text)] -> Map (Map ParamPlace Integer) Integer
storedSumsAt ctx b st g site args
    | Set.member g (rdNamed (envRegistered env)) = Map.empty
    | otherwise = Map.fromList
        [ (terms, minimum bounds)
        | sm <- nubOrd (concatMap (map fst) (Map.elems atPlaces))
        , let places = placesFor [ v | ((v, []), _) <- Map.toList sm ]
        , not (null places)
        , Just bounds <- [traverse (\place -> lookup sm (Map.findWithDefault [] place atPlaces)) places]
        , Just terms <- [Map.fromList <$> traverse (\((v, steps), n) -> (\k -> (ParamPlace k steps, n)) <$> Map.lookup v params) (Map.toList sm)]
        ]
  where
    env = fcEnv ctx
    atPlaces = Map.findWithDefault Map.empty st (envStoredSums env)
    -- Registration sites storing any of @fields@ with @g@ (or any callback).
    placesFor fields =
        let every = nubOrd
                [ place
                | v <- fields
                , Just values <- [Map.lookup (st, v) (envStored env)]
                , k <- [Just g, Nothing]
                , Just m <- [Map.lookup k values]
                , place <- Map.keys m ]
        in case site of
            Just s | s `elem` every -> s : filter (`Set.notMember` planned) every
            _                      -> every
    planned = Set.fromList (map snd (Map.findWithDefault [] g (envCopies env)))
    params = Map.fromList
        [ (v, k)
        | (k, arg) <- zip [0 ..] args
        , Just (b', st', v) <- [fieldAt env (fcTypes ctx) arg]
        , st' == st
        , showNodePlain (unParen b) == showNodePlain (unParen b') ]

-- | Record linear lower bounds ('envStoredSums') holding at callback
-- registration sites, indexed by struct and registration site. Bounds may
-- relate stored value fields (written by every registrar for the struct) and
-- monotonically growing fields ('envGrowing') of callback-owned object fields
-- ('rdKept') with positive coefficients, provided at least one value field
-- appears.
callbackSums :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
callbackSums fn stmts = Map.fromListWith Map.union
    [ (st, Map.singleton (storeSite (fnName fn) fe) (Map.toList stored))
    | (facts, stmt) <- stmts
    , not (isAssumed stmt)
    , (fs@Facts{}, (fe@(Fix (VarExpr (L _ _ r))), args)) <- callsWithFacts ctx facts stmt
    , Just (_, sig) <- [signatureOf ctx fe]
    , (st, _, vals, Nothing) <- Map.findWithDefault [] r (rdRegisters reg)
    , let fieldOf = Map.fromList [ (j, v) | (v, j) <- Map.toList vals ]
          term (ParamPlace j steps, n) = do
              v <- Map.lookup j fieldOf
              case steps of
                  [] -> ((v, steps), n) <$ guard (Set.member v (everyStores st))
                  [Deref, Field f] -> do
                      guard (n > 0 && maybe False (Set.member v) (Map.lookup st (rdKept reg)))
                      ost <- listToMaybe (drop j args) >>= exprType ctx >>= structPointee env
                      ((v, steps), n) <$ guard (growing ost f)
                  _ -> Nothing
          stored = Map.fromList
              [ (Map.fromList terms, bound)
              | (g, bound) <- Map.toList (callSums ctx fs sig args)
              , Just terms <- [traverse term (Map.toList g)]
              , any (null . snd . fst) terms ]
    , not (Map.null stored)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reg = envRegistered env
    everyStores st = case [ Map.keysSet vals | regs <- Map.elems (rdRegisters reg), (st', _, vals, _) <- regs, st' == st ] of
        []     -> Set.empty
        x : xs -> foldl' Set.intersection x xs
    -- A field in 'envGrowing' stays monotonic as long as all stores remain
    -- strictly below its type maximum (preventing wraparound).
    growing st f = Set.member (st, f) (envGrowing env) && fromMaybe False (do
        t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
        top <- rHigh (itCanHold t)
        return (maybe (Set.notMember (st, f) (envWrittenFields env)) (maybe False (< top) . rHigh) (Map.lookup (st, f) (envFieldRanges env))))

-- | Collect ranges stored into integer value fields of callback structs
-- ('envRegistered') keyed by @(struct, field)@, callback (or 'Nothing' for
-- callback-agnostic stores) and store site. Registration calls record provided
-- arguments under the callback and mark omitted fields unknown. Defer direct
-- stores from registrar parameters to callers.
callbackValues :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map (Text, Text) (Map (Maybe Text) (Map Text Range))
callbackValues fn stmts = Map.fromListWith (Map.unionWith (Map.unionWith hull))
    [ (k, Map.singleton g (Map.singleton site r)) | (k, g, site, r) <- fromCalls ++ fromStores ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reg = envRegistered env
    own = fnName fn
    fieldType st v = Map.lookup st (envStructs env) >>= Map.lookup v >>= integerType env
    valueAt fs st v e = (\t -> convertedRange ctx fs (Just t) e) <$> fieldType st v
    valueFields st = [ v | (v, t) <- maybe [] Map.toList (Map.lookup st (envStructs env)), isJust (integerType env t) ]
    nth j xs = lookup j (zip [0 ..] xs)
    fromCalls =
        [ entry
        | (facts, stmt) <- stmts
        , not (isAssumed stmt)
        , (fs, (fe@(Fix (VarExpr (L _ _ r))), args)) <- callsWithFacts ctx facts stmt
        , let site = storeSite own fe
        , entry <-
            [ ((st, v), callback, site, value)
            | (st, i, vals, _) <- Map.findWithDefault [] r (rdRegisters reg)
            , Just cb <- [nth i args]
            , not (isNullptr cb)
            , let callback = case unParen cb of
                    Fix (VarExpr (L _ _ g)) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
                    Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ g)))) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
                    _ -> Nothing
            , v <- valueFields st
            , let value = case Map.lookup v vals of
                    Just j  -> fromMaybe unknownRange (nth j args >>= valueAt fs st v)
                    Nothing -> unknownRange
            ]
            ++ [ ((st, v), Nothing, site, range)
               | ((st, v), j) <- Map.findWithDefault [] r (rdAlone reg)
               , Just arg <- [nth j args]
               , Just range <- [valueAt fs st v arg] ]
        ]
    -- Parameter stores handled at caller registration sites instead of here.
    fromParams = Set.fromList $
        [ (st, v, j) | (st, _, vals, _) <- Map.findWithDefault [] own (rdRegisters reg), (v, j) <- Map.toList vals ]
        ++ [ (st, v, j) | ((st, v), j) <- Map.findWithDefault [] own (rdAlone reg) ]
    fromStores =
        [ ((st, v), Nothing, storeSite own l, range)
        | (facts, stmt) <- stmts
        , facts /= Unreached
        , e <- statementExprs stmt
        , (l, range0) <- case unFix e of
            AssignExpr l C.AopEq rhs -> [(l, \st v -> if ownParam st v rhs then Nothing else Just (fromMaybe unknownRange (valueAt facts st v rhs)))]
            AssignExpr l _ _ -> [(l, \_ _ -> Just unknownRange)]
            UnaryExpr o l | o `elem` [C.UopIncr, C.UopDecr] -> [(l, \_ _ -> Just unknownRange)]
            _ -> []
        , Just (_, st, v) <- [fieldAt env (fcTypes ctx) l]
        , Just cbs <- [Map.lookup st (rdStructs reg)]
        , Set.notMember v cbs
        , v `elem` valueFields st
        , Just range <- [range0 st v]
        ]
    ownParam st v rhs = case unParen rhs of
        Fix (VarExpr (L _ _ p)) | Just j <- lookup p (zip (fnArgs fn) [0 ..]) -> Set.member (st, v, j) fromParams
        _ -> False

-- | Plan specialized copies of callbacks and their closed direct callees (see
-- @doc/project/callbacks.md@). A callback registered with values at 2 to 4
-- sites ('callbackValues') is superseded by one copy per site. A closed
-- function called directly from those copies with an argument derived from the
-- callback's integer parameters gets one copy per call site when that produces
-- at most 4 copies.
planCopies :: Env -> Map (Text, Text) (Map (Maybe Text) (Map Text Range)) -> [Function] -> (Map Text [(Text, Text)], [Function], [Function])
planCopies env stored fns = (callbackCopies, map supersede fns, concat (Map.elems copiesOf) ++ calleeCopies)
  where
    reg = envRegistered env
    targets = Set.fromList (concat (Map.elems (envThrough env)))
    defs = Map.fromListWith (flip (++)) [ (fnName fn, [fn]) | fn <- fns ]
    -- Map each indirectly called callback to all sites storing any field
    -- passed to it (with that callback or callback-agnostically).
    sitesOf = Map.fromListWith Set.union
        [ (g, Set.fromList (Map.keys sitesG ++ maybe [] Map.keys (Map.lookup Nothing byCb)))
        | (k, byCb) <- Map.toList stored
        , Set.member k passed
        , (Just g, sitesG) <- Map.toList byCb
        , Set.member g targets
        , Set.notMember g (rdNamed reg)
        ]
    -- Sibling fields of the callback struct passed as arguments at callback
    -- calls.
    passed = Set.fromList
        [ (st, v)
        | fn <- fns
        , let types = fcTypes (fnCtx fn)
        , Fix (FunctionCall f args) <- subnodes (fnDefn fn)
        , Just (b, st, cb) <- [fieldAt env types f]
        , maybe False (Set.member cb) (Map.lookup st (rdStructs reg))
        , arg <- args
        , Just (b', st', v) <- [fieldAt env types arg]
        , st' == st
        , showNodePlain (unParen b) == showNodePlain (unParen b') ]
    callbackCopies = Map.fromList
        [ (g, [ (g <> "@" <> site, site) | site <- Set.toList sites ])
        | (g, sites) <- Map.toList sitesOf
        , Set.size sites >= 2, Set.size sites <= 4
        , Map.member g defs ]
    copiesOf = Map.mapWithKey (\g cs -> [ copy fn key (routes fn key) | (key, _) <- cs, fn <- Map.findWithDefault [] g defs ]) callbackCopies
    copy fn key callees = fn { fnKey = key, fnCallees = callees, fnSuperseded = False }
    supersede fn = if Map.member (fnName fn) callbackCopies then fn { fnSuperseded = True } else fn
    -- Find direct calls from a callback to closed functions passing
    -- parameter-tainted integer expressions. Return @(offset, callee)@.
    passing fn =
        [ (offset, h)
        | Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn offset _ _) _ h))) args) <- subnodes (fnDefn fn)
        , h /= fnName fn
        , Set.member h (envClosed env)
        , Map.member h defs
        , any (\a -> isJust (exprType (fnCtx fn) a >>= integerType env) && any (`Set.member` tainted fn) (valueVars a)) args
        ]
    -- Collect integer parameters and locals derived from parameters.
    tainted fn = go (Set.fromList [ p | p <- fnArgs fn, isJust (Map.lookup p (fcTypes (fnCtx fn)) >>= integerType env) ])
      where
        go set =
            let set' = set <> Set.fromList
                    [ v
                    | Fix n <- subnodes (fnDefn fn)
                    , (v, e) <- case n of
                        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just e) -> [(v, e)]
                        AssignExpr (Fix (VarExpr (L _ _ v))) _ e         -> [(v, e)]
                        _                                                -> []
                    , any (`Set.member` set) (valueVars e) ]
            in if set' == set then set else go set'
    -- Variables directly combined by arithmetic/casts/ternaries (excluding
    -- array indices and call arguments).
    valueVars (Fix e) = case e of
        VarExpr (L _ _ v) -> [v]
        ParenExpr x       -> valueVars x
        CastExpr _ x      -> valueVars x
        UnaryExpr _ x     -> valueVars x
        BinaryExpr x _ y  -> valueVars x ++ valueVars y
        TernaryExpr _ x y -> valueVars x ++ valueVars y
        _                 -> []
    -- Specialize a callee only when at most 4 @(copyKey, callOffset)@ sites
    -- target it.
    contexts = Map.filter (\cs -> length cs <= 4) $ Map.fromListWith (++)
        [ (h, [(key, offset)])
        | (g, cs) <- Map.toList callbackCopies
        , fn <- take 1 (Map.findWithDefault [] g defs)
        , (key, _) <- cs
        , (offset, h) <- passing fn ]
    calleeKey h key offset = h <> "@" <> key <> "@" <> T.pack (show offset)
    routes fn key = Map.fromList
        [ (offset, calleeKey h key offset)
        | (offset, h) <- passing fn
        , maybe False ((key, offset) `elem`) (Map.lookup h contexts) ]
    calleeCopies =
        [ copy fn (calleeKey h key offset) Map.empty
        | (h, cs) <- Map.toList contexts
        , (key, offset) <- cs
        , fn <- Map.findWithDefault [] h defs ]

-- | Identify a callback registration or store site by enclosing function and
-- source offset.
storeSite :: Text -> C.Node (Lexeme Text) -> Text
storeSite fn n = fn <> "@" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn n)

-- | Map @(tableStruct, maybeCallback)@ to the hull of table slot indices
-- passed to registration calls ('rdRegisters'). Anonymous function pointers
-- are recorded under 'Nothing'; registrations without a slot index record
-- 'unknownRange'.
callbackSlots :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map (Text, Maybe Text) Range
callbackSlots fn stmts = Map.fromListWith hull
    [ ((st, callback), slot)
    | (facts, stmt) <- stmts
    , not (isAssumed stmt)
    , (fs, (Fix (VarExpr (L _ _ r)), args)) <- callsWithFacts ctx facts stmt
    , Just sig <- [Map.lookup r (envFunctions env)]
    , (st, i, _, k) <- Map.findWithDefault [] r (rdRegisters (envRegistered env))
    , Just cb <- [lookup i (zip [0 ..] args)]
    , not (isNullptr cb)
    , let callback = case unParen cb of
            Fix (VarExpr (L _ _ g)) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ g)))) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
            _ -> Nothing
          slot = fromMaybe unknownRange $ do
            j <- k
            arg <- lookup j (zip [0 ..] args)
            Just param <- lookup j (zip [0 ..] (sigParams sig))
            return (convertedRange ctx fs (integerType env (paramType param)) arg)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Linear lower bounds over callee parameters and parameter-rooted paths that
-- hold across all calls from this function to each closed callee ('callSums').
-- Dispatched callback calls also include invariants from 'storedSumsAt';
-- direct calls from specialized copies route via 'routedCall'.
givenSumsTo :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Text (Map (Map ParamPlace Integer) Integer)
givenSumsTo fn stmts = Map.fromListWith (Map.intersectionWith min)
    [ (callee, Map.unionWith max sums stored)
    | (facts, stmt) <- stmts
    , not (isAssumed stmt)
    , (fs@Facts{}, (f, args)) <- callsWithFacts ctx facts stmt
    , Just (name, sig) <- [signatureOf ctx f]
    , Set.member name (envClosed env)
    , let sums = callSums ctx fs sig args
    , (callee, stored) <- case dispatchedCall ctx f of
        Just (b, st) ->
            [ (key, storedSumsAt ctx b st g site args)
            | g <- calleesOf ctx f
            , (key, site) <- maybe [(g, Nothing)] (map (fmap Just)) (Map.lookup g (envCopies env)) ]
        Nothing -> [(routedCall fn f name, Map.empty)]
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Translate caller-side linear lower bounds at a call site into callee
-- 'ParamPlace' coordinates (integer arguments of the form @v + c@ and tracked
-- paths reachable through pointer arguments).
callSums :: FunctionCtx Text -> Facts -> Signature -> [C.Node (Lexeme Text)] -> Map (Map ParamPlace Integer) Integer
callSums ctx fs sig args =
    let given = concat (zipWith3 placesGiven [0 ..] (sigParams sig ++ repeat Nothing) args)
        places = Map.fromList given
        -- Equate callee places backed by the same caller variable (up to
        -- constant offsets).
        alike =
            [ (Map.fromList [(pa, 1), (pb, -1)], db - da)
            | ps <- Map.elems (Map.fromListWith (++) [ (v, [p]) | (v, p) <- given ])
            , (pa, da) <- ps
            , (pb, db) <- ps
            , pa /= pb
            ]
        -- Unary lower and upper bounds on each mapped place.
        bounds =
            [ sumOf
            | (v, (pl, d)) <- given
            , let r = intersectRange (Map.findWithDefault unknownRange v (fInts fs)) (rangeOfLin fs (linVar v))
            , sumOf <- [ (Map.singleton pl 1, lo - d) | Just lo <- [rLow r] ] ++ [ (Map.singleton pl (-1), d - hi) | Just hi <- [rHigh r] ]
            ]
        -- Derived pairwise differences between integer arguments and related
        -- places (inferred by 'lowerLin' even when not stored directly).
        apart =
            [ (Map.fromList [(pa, n), (pb, negate n)], lo - n * da + n * db)
            | (va, (pa@(ParamPlace _ []), da)) <- given
            , (vb, (pb, db)) <- given
            , pa /= pb, va /= vb
            , related va vb
            , n <- [1, -1]
            , Just lo <- [low (Lin (Map.fromList [(va, n), (vb, negate n)]) 0)]
            ]
        low = lowerLin fs
        -- Consider pairs where @vb@ is another integer argument, a singleton
        -- constant, directly linked to @va@ in 'fIneqs'/'fLinear', or linked
        -- via one intermediate variable (e.g. index < count <= capacity).
        related va vb = Map.member vb integerArgs || isJust (fixed' vb) || Set.member (va, vb) together
            || maybe False (any (\y -> Set.member (y, vb) together)) (Map.lookup va beside)
        integerArgs = Map.fromList [ (v, ()) | (v, (ParamPlace _ [], _)) <- given ]
        together = Set.fromList $
            [ (x, y) | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, x <- Map.keys g, y <- Map.keys g, x /= y ]
            -- Include direct linear definitions from 'fLinear'.
            ++ concat [ [(x, y), (y, x)] | (x, (y, _)) <- Map.toList (fLinear fs) ]
        beside = Map.fromListWith (++) [ (x, [y]) | (x, y) <- Set.toList together ]
        fixed' v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
            _                                           -> Nothing
        -- Constant value for an unmapped variable known to be a singleton.
        fixed v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi, Map.notMember v places -> Just lo
            _                                                                  -> Nothing
    in Map.fromListWith max $ alike ++ bounds ++ apart ++
        [ (placed, b - sum [ n * d | (v, n) <- Map.toList g, Just (_, d) <- [Map.lookup v places] ] - sum [ n * k | (v, n) <- Map.toList g, Just k <- [fixed v] ])
        | (cg, b) <- Map.toList (fIneqs fs)
        , let g = coeffsMap cg
        , let unfixed = [ vn | vn@(v, _) <- Map.toList g, isNothing (fixed v) ]
        , Just placed <- [Map.filter (/= 0) . Map.fromListWith (+) <$> traverse (\(v, n) -> (\(pl, _) -> (pl, n)) <$> Map.lookup v places) unfixed]
        , not (Map.null placed)
        ]
  where
    env = fcEnv ctx
    -- Map caller variables and tracked paths to @(ParamPlace, offset)@ where
    -- @callerVar = paramPlace + offset@.
    placesGiven k param arg = case integerType env . paramType =<< param of
        Just t
            | let iv = intValue ctx fs arg
            , keepsValue (ivType iv) (Just t) (ivRange iv)
            , Just (Lin vars c) <- exactForm iv
            , [(v, 1)] <- Map.toList vars -> [(v, (ParamPlace k [], negate c))]
            | otherwise -> []
        Nothing -> case pointedAt arg of
            Just (q, through) ->
                [ (n, (ParamPlace k rest', 0))
                | (n, info) <- Map.toList (fcPaths ctx)
                , let p = piPath info
                , pathRoot p == pathRoot q
                , pathSteps q `isPrefixOf` pathSteps p
                , let rest = through ++ drop (length (pathSteps q)) (pathSteps p)
                , not (null rest)
                , Just rest' <- [paramSteps (Map.fromList (reverse [ (i, j) | (j, Fix (VarExpr (L _ _ i))) <- zip [0 ..] args ])) rest]
                ]
            Nothing -> []
    -- Resolve a pointer argument to @(basePath, extraSteps)@, expanding
    -- 'fcAliases' pointers to their aliased target path.
    pointedAt arg = case arg of
        Fix (VarExpr (L _ _ v)) | Just place <- Map.lookup v (fcAliases ctx) -> Just (place, [Deref])
        _ -> (\q -> (q, [])) <$> pathOf arg

-- | For each integer-pointer parameter in 'fnStores', summarize all direct
-- writes @*p = rhs;@ as @(valueRange, paramUpperOffsets)@ relative to
-- unmodified integer parameters.
storedThrough :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Int (Range, Map Int Integer)
storedThrough fn stmts = Map.fromList
    [ (k, (foldr1 hull [ ivRange iv | (_, iv) <- stores ], Map.fromList (mapMaybe (more stores) (Map.toList (fnParams fn)))))
    | (p, k) <- Map.toList (fnStores fn)
    , Just t <- [Map.lookup p (fcTypes ctx) >>= \ty -> integerType env (resolveType env ty) { ctPointers = 0 }]
    , let stores = [ (fs, convertValue ctx fs (Just t) (intValue ctx fs rhs))
                   | (fs, Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)))) <- stmts
                   , fs /= Unreached
                   , through p lhs
                   ]
    , not (null stores)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    more stores (q, k) = do
        _ <- Map.lookup q (fcTypes ctx) >>= integerType env
        ds <- traverse (\(fs, iv) -> least (catMaybes [ upperLin fs (u `linMinus` linVar q) | u <- upperForms fs iv ])) stores
        return (k, maximum ds)
    least [] = Nothing
    least ds = Just (minimum ds)
    through q (Fix x) = case x of
        ParenExpr y                                    -> through q y
        UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ v))) -> v == q
        _                                              -> False

-- | Apply post-call range and linear upper-bound facts for integer
-- out-pointers summarized in 'envStores' (hulling with the prior value in case
-- the callee does not overwrite it), restricted to places not modified
-- elsewhere in the statement and bounds independent of call-modified
-- variables.
givenBack :: FunctionCtx Text -> Facts -> [Call] -> [C.Node (Lexeme Text)] -> Facts -> Facts
givenBack _ Unreached _ _ facts = facts
givenBack ctx before calls exprs facts = foldl' put facts
    [ (n, values) | (n, values) <- Map.toList stored, n `notElem` elsewhere, taken n == length [ () | (_, _, n', True, _) <- given, n' == n ] ]
  where
    env = fcEnv ctx
    given =
        [ (i, k, n, isAddress arg, (r, [ linPlus u (linConstant d) | (j, d) <- Map.toList most, Just u <- [argForm sig args j] ]))
        | (i, (f, args)) <- zip [0 :: Int ..] calls
        , Just (name, sig) <- [signatureOf ctx f]
        , (k, (r, most)) <- Map.toList (Map.findWithDefault Map.empty name (envStores env))
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Just n <- [outTarget ctx arg]
        ]
    stored = Map.fromListWith (\(r1, u1) (r2, u2) -> (hull r1 r2, filter (`elem` u2) u1)) [ (n, v) | (_, _, n, _, v) <- given ]
    -- Arguments not accounted for by 'envStores'.
    others = [ (f, [ a | (k, a) <- zip [0 ..] args, (i, k) `notElem` [ (i', k') | (i', k', _, _, _) <- given ] ]) | (i, (f, args)) <- zip [0 ..] calls ]
    elsewhere = callsReach ctx others ++ writtenThrough ctx others
    changed = callsReach ctx calls ++ writtenThrough ctx calls
    taken n = length [ () | Fix (UnaryExpr C.UopAddress x) <- exprs, placeOf ctx x == Just n ]
    isAddress (Fix x) = case x of
        ParenExpr y              -> isAddress y
        UnaryExpr C.UopAddress _ -> True
        _                        -> False
    argForm sig args j = do
        arg <- lookup j (zip [0 ..] args)
        let t = case drop j (sigParams sig) of
                Just param : _ -> integerType env (paramType param)
                _              -> Nothing
        convertedForm ctx before t arg
    put fs (n, (r, uppers)) =
        let old = placeRange ctx n before
            kept = [ u | u <- uppers
                       , not (any (`elem` (n : changed)) (Map.keys (linVars u)))
                       , lowerLinAtLeast before 0 (u `linMinus` linVar n) ]
        in foldl' (\acc u -> addIneq (u `linMinus` linVar n) acc) (setRange n (intersectRange (hull old r) (placeRange ctx n fs)) fs) kept

-- | Functions called inside macro definitions or outside any function body,
-- where not all call sites can be analyzed.
calledUnseen :: C.Node (Lexeme Text) -> Set.Set Text
calledUnseen = go False
  where
    go inFunction n@(Fix node) = case node of
        FunctionDefn _ _ body -> go True body
        PreprocDefineMacro{} -> callees n
        PreprocDefineConst{} -> callees n
        FunctionCall (Fix (VarExpr (L _ _ f))) args | not inFunction -> Set.insert f (foldMap (go inFunction) args)
        _ -> foldMap (go inFunction) node
    callees n = Set.fromList [ f | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes n ]

-- | Functions called in AST statements omitted from the function's CFG.
calledOffGraph :: Analysed -> Set.Set Text
calledOffGraph Analysed{anFunction = fn, anCfg = cfg} = Set.fromList [ f | (pos, f) <- callsOf [fnDefn fn], not (Set.member (pos, f) inGraph) ]
  where
    inGraph = Set.fromList (callsOf (concatMap cfgStmts (Map.elems cfg)))
    callsOf nodes = [ (pos, f) | n <- nodes, Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn pos _ _) _ f))) _) <- subnodes n ]

-- | Under 'ClosedExcept', find address-taken functions with all indirect calls
-- inside the analysed program, plus closed function pointer types and targets.
-- Exclude functions or pointer types escaping via exports, public struct
-- fields, globals, casts, untyped slots, undefined callees or indirect calls in
-- macros and top-level expressions.
throughOnly :: Env -> World -> Map Text [Text] -> [(FilePath, [C.Node (Lexeme Text)])] -> (Set.Set Text, Map Text [Text])
throughOnly env world targets files = case world of
    ClosedExcept out | not unseenThrough ->
        let open t = Set.member t out || Set.member t leaked || any (`Set.member` out) (holders t)
            typesOf g = [ t | (t, gs) <- Map.toList targets, g `elem` gs ]
            only = Set.fromList
                [ g
                | g <- concat (Map.elems targets)
                , Set.member g defined
                , Set.notMember g out, Set.notMember g escaping
                , all (not . open) (typesOf g) ]
        in (only, Map.filter (\gs -> not (null gs) && all (`Set.member` only) gs) targets)
    _ -> (Set.empty, Map.empty)
  where
    nodes = concatMap snd files
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ]
    -- Struct definitions visible in headers (@.h@).
    shared = Set.fromList [ name | (file, ns) <- files, ".h" `isSuffixOf` file, Fix (Struct (L _ _ name) _) <- concatMap subnodes ns ]
    -- Function pointer types that flow into untyped slots or unknown callees.
    leaked = Set.fromList [ t | (Right t, Nothing) <- slotFlows env nodes ]
    -- Identifiers appearing in casts or arguments to undefined functions.
    escaping = foldMap escapes nodes
    escapes (Fix node) = case node of
        CastExpr _ x -> names x <> escapes x
        FunctionCall (Fix (VarExpr (L _ _ f))) args | Set.notMember f defined -> foldMap names args <> foldMap escapes args
        _ -> foldMap escapes node
    names x = Set.fromList [ v | Fix (VarExpr (L _ _ v)) <- subnodes x ]
    -- Header struct fields, globals, and function returns exposing type @t@.
    holders t =
        [ f | (st, fields) <- Map.toList (envStructs env), Set.member st shared, (f, ft) <- Map.toList fields, isPointerTo t ft ]
        ++ [ v | (v, vt) <- Map.toList (envGlobals env), isPointerTo t vt ]
        ++ [ f | (f, sig) <- Map.toList (envFunctions env), isPointerTo t (sigReturn sig) ]
    isPointerTo t ty = let u = resolveType env ty in ctName u == t && ctPointers u >= 1
    -- Any indirect call in a macro (including macro parameters) or outside a
    -- function could invoke any address-taken function.
    unseenThrough = any (unseen False) nodes
    unseen inFunction n@(Fix node) = case node of
        FunctionDefn _ _ body -> unseen True body
        PreprocDefineMacro _ params _ -> throughIn (Set.fromList [ p | Fix (MacroParam (L _ _ p)) <- params ]) n
        PreprocDefineConst{} -> throughIn Set.empty n
        FunctionCall f args | not inFunction -> not (isName Set.empty f) || any (unseen inFunction) args
        _ -> any (unseen inFunction) node
    throughIn params n = or [ not (isName params f) | Fix (FunctionCall f _) <- subnodes n ]
    isName params (Fix f) = case f of
        VarExpr (L _ _ v)       -> Set.notMember v params
        LiteralExpr C.ConstId _ -> True
        _                       -> False

-- | Combine caller-supplied facts for each function in 'envThrough' with facts
-- from indirect calls through every matching function pointer type, merging
-- present entries with @both@.
givenThrough :: Map Text [Text] -> (v -> v -> v) -> Map Text v -> Map Text v
givenThrough types both given = Map.union (Map.mapMaybe id (Map.fromList [ (g, combined g) | g <- concat (Map.elems types) ])) given
  where
    combined g = case mapMaybe (`Map.lookup` given) (g : [ t | (t, gs) <- Map.toList types, g `elem` gs ]) of
        []     -> Nothing
        v : vs -> Just (foldl' both v vs)

-- | Function pointer types invoked by indirect calls omitted from the CFG.
calledOffGraphThrough :: Analysed -> Set.Set Text
calledOffGraphThrough Analysed{anFunction = fn, anCfg = cfg} = Set.fromList
    [ ctName (resolveType (fcEnv ctx) t) | (pos, f) <- callsOf [fnDefn fn], not (Set.member pos inGraph), Just t <- [exprType ctx f] ]
  where
    ctx = fnCtx fn
    inGraph = Set.fromList (map fst (callsOf (concatMap cfgStmts (Map.elems cfg))))
    callsOf nodes =
        [ (pos, f)
        | n <- nodes
        , Fix (FunctionCall f _) <- subnodes n
        , case f of
            Fix (VarExpr (L _ _ v)) -> Map.member v (fcTypes ctx)
            _                       -> True
        , Just (C.AlexPn pos _ _) <- [getAlexPosn f]
        ]

-- | Deduplicate 'Overflows' reports at the same source location using the union
-- range across CFG statement copies.
overflowsOnce :: [Failure] -> [Failure]
overflowsOnce fls = Map.elems (Map.fromListWith widest [ ((flLoc fl, tag (flKind fl)), fl) | fl <- fls ])
  where
    tag = \case
        Overflows{}   -> 0 :: Int
        DivByZero{}   -> 1
        DivOverflow{} -> 2
        BadShift{}    -> 3
        _             -> 4
    widest a b = case (flKind a, flKind b) of
        (Overflows alo ahi least most, Overflows blo bhi _ _) ->
            a { flKind = Overflows (min <$> alo <*> blo) (max <$> ahi <*> bhi) least most }
        _ -> a

-- | Analysis result for a function: instantiated 'Function', solved CFG,
-- per-statement entry facts and extracted 'Summary'.
data Analysed = Analysed
    { anFunction :: Function
    , anCfg      :: CFG Text Facts
    , anFacts    :: [(Facts, C.Node (Lexeme Text))]
    , anSummary  :: Summary
    }

data Summary = Summary
    { suSize         :: Maybe Integer
    , suSized        :: Maybe Lin
    , suInto         :: Maybe (Int, Lin)
    , suRange        :: Maybe Range
    , suAtMost       :: Map Int Integer
    , suAtMostUnless :: Maybe (Integer, Map Int Integer)
    , suAtLeast      :: Map Int Integer
    , suBelow        :: Maybe Int
    , suAtMostPlaces :: Map ParamPlace Integer
    , suFailures     :: Maybe [Range]
    , suStores       :: [((Text, Text), Maybe Integer)]
    , suFields       :: [((Text, Text), Range, Range)]
    , suMadeFields   :: [((Text, Text), Range)]
    , suRequires     :: Map Int Range
    , suPointsAtMost :: Map Int Integer
    , suNeeds        :: Map Int [Lin]
    , suRelations    :: [Lin]
    , suTrue         :: Maybe (Map Int Range)
    , suNonNull      :: Maybe (Map Int Range)
    , suMadeSums     :: Maybe [(Map ParamPlace Integer, Integer)]
    , suMadeChanges  :: Maybe [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
    , suMadeSizes    :: Map ParamPlace Lin
    , suKeptOnFail   :: [ParamPlace]
    , suCounted      :: [ParamPlace]
    , suMadeStores   :: Map Int Range
    , suLeaves       :: Map ParamPlace Range
    , suLeavesSums   :: [(Map ParamPlace Integer, Integer)]
    , suGives        :: Map Text (Map Int Range)
    , suGivesSums    :: Map Text (Map (Map ParamPlace Integer) Integer)
    , suOut          :: Map Int (Range, Map Int Integer)
    , suStored       :: Map (Text, Text) (Map (Maybe Text) (Map Text Range))
    , suStoredSums   :: Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
    , suSlots        :: Map (Text, Maybe Text) Range
    }

analysedWith :: Env -> Function -> Analysed
analysedWith env fn0 =
    let fn = withSummaries env fn0
        cfg = analyse fn
        stmts = statementFacts fn cfg
        failures = summaryFailures fn stmts
        values = returnValues fn stmts
    in Analysed fn cfg stmts Summary
        { suSize = returnSize fn stmts
        , suSized = returnSized fn stmts
        , suInto = returnInto fn stmts
        , suRange = returnRange fn stmts
        , suAtMost = returnAtMost fn values
        , suAtMostUnless = returnAtMostUnless fn values
        , suAtLeast = returnAtLeast fn values
        , suBelow = returnBelow fn stmts
        , suAtMostPlaces = returnAtMostPlaces fn values
        , suFailures = returnFailures values
        , suStores = fieldStores fn stmts
        , suFields = fieldRanges fn stmts
        , suMadeFields = madeFields fn stmts
        , suRequires = requirementsOf fn failures
        , suPointsAtMost = pointeeRequirements fn failures
        , suNeeds = needsOf fn failures
        , suRelations = relationsOf fn failures
        , suTrue = trueRanges fn stmts
        , suNonNull = nonNullRanges fn stmts
        , suMadeSums = madeSums fn stmts
        , suMadeChanges = madeChanges fn stmts
        , suMadeSizes = madeSizes fn stmts
        , suKeptOnFail = keptOnFail fn cfg stmts
        , suCounted = returnCounted fn stmts values
        , suMadeStores = madeStores fn stmts
        , suLeaves = leavesOf fn cfg stmts
        , suLeavesSums = leavesSums fn cfg stmts
        , suGives = givenTo fn stmts
        , suGivesSums = givenSumsTo fn stmts
        , suOut = storedThrough fn stmts
        , suStored = callbackValues fn stmts
        , suStoredSums = callbackSums fn stmts
        , suSlots = callbackSlots fn stmts
        }

-- | Update a single function name's per-name summary fields in 'Env' in
-- O(log n) using @growBase@ as the monotonic baseline for 'envRequires',
-- 'envPointsAtMost', 'envRelations', and 'envNeeds', and @cmpBase@ for
-- convergence tracking. Preserves existing map nodes when a field's summary is
-- unchanged. Reports whether any field changed relative to @env@, whether any
-- tracked convergence field changed relative to @env@ or @cmpBase@, and whether
-- any caller-assumed requirement changed relative to @env@.
updateNameSummary :: Env -> Env -> Text -> [Analysed] -> Env -> (Bool, Bool, Bool, Bool, Env)
updateNameSummary growBase cmpBase name defs env = (changedAny, changedCurTracked, changedBaseTracked, changedAssumed, env')
  where
    (c1, b1, m1)   = setMaybe (combine (\a b -> min <$> a <*> b) suSize) (envReturns cmpBase) (envReturns env)
    (c2, b2, m2)   = setMaybe (combine (\a b -> a <* guard (a == b)) suSized) (envReturnsSized cmpBase) (envReturnsSized env)
    (c3, b3, m3)   = setMaybe (combine (\a b -> a <* guard (a == b)) suInto) (envReturnsInto cmpBase) (envReturnsInto env)
    (c4, b4, m4)   = setMaybeIf (/= unknownRange) (combine (\a b -> hull <$> a <*> b) suRange) (envIntReturns cmpBase) (envIntReturns env)
    (c5, b5, m5)   = setIf (not . Map.null) (combine (Map.intersectionWith max) suAtMost) (envAtMost cmpBase) (envAtMost env)
    (c6, b6, m6)   = setMaybe (combine bothUnless suAtMostUnless) (envAtMostUnless cmpBase) (envAtMostUnless env)
    (c7, b7, m7)   = setIf (not . Map.null) (combine (Map.intersectionWith min) suAtLeast) (envAtLeast cmpBase) (envAtLeast env)
    (c8, b8, m8)   = setMaybe (combine (\a b -> a <* guard (a == b)) suBelow) (envBelow cmpBase) (envBelow env)
    (c9, b9, m9)   = setIf (not . Map.null) (combine (Map.intersectionWith max) suAtMostPlaces) (envAtMostPlaces cmpBase) (envAtMostPlaces env)
    (c10, b10, m10) = setMaybe (combine (\a b -> (\x y -> nub (x ++ y)) <$> a <*> b) suFailures) (envFailures cmpBase) (envFailures env)
    (c11, b11, m11) = growIf (not . Map.null) (Map.unionWith intersectRange) (combine (Map.unionWith intersectRange) suRequires) (envRequires growBase) (envRequires cmpBase) (envRequires env)
    (c12, b12, m12) = growIf (not . Map.null) (Map.unionWith min) (combine (Map.unionWith min) suPointsAtMost) (envPointsAtMost growBase) (envPointsAtMost cmpBase) (envPointsAtMost env)
    (c13, b13, m13) = setMaybe (combine (\a b -> Map.intersectionWith hull <$> a <*> b) suTrue) (envTrue cmpBase) (envTrue env)
    (c14, _, m14)   = setMaybeIf (not . Map.null) (combine (\a b -> Map.intersectionWith hull <$> a <*> b) suNonNull) (envNonNull cmpBase) (envNonNull env)
    (c15, b15, m15) = setMaybeIf (not . null) (combine (\a b -> bothSums <$> a <*> b) suMadeSums) (envMadeSums cmpBase) (envMadeSums env)
    (c16, _, m16)   = setMaybeIf (not . null) (combine (\a b -> intersect <$> a <*> b) suMadeChanges) (envMadeChanges cmpBase) (envMadeChanges env)
    (c17, b17, m17) = setIf (not . Map.null) (combine (Map.intersectionWith hull) suMadeStores) (envMadeStores cmpBase) (envMadeStores env)
    (c18, b18, m18) = setIf (not . Map.null) (combine (Map.intersectionWith hull) suLeaves) (envLeaves cmpBase) (envLeaves env)
    (c19, b19, m19) = setIf (not . null) (combine bothSums suLeavesSums) (envLeavesSums cmpBase) (envLeavesSums env)
    (c20, b20, m20) = setIf (not . null) (combine intersect suKeptOnFail) (envKeptOnFail cmpBase) (envKeptOnFail env)
    (c21, _, m21)   = setIf (not . null) (combine intersect suCounted) (envCounted cmpBase) (envCounted env)
    (c22, b22, m22) = setIf (not . Map.null) (combine (\a b -> Map.mapMaybe id (Map.intersectionWith (\x y -> x <$ guard (x == y)) a b)) suMadeSizes) (envMadeSizes cmpBase) (envMadeSizes env)
    (c23, b23, m23) = growIf (not . null) (\a b -> nub (a ++ b)) (combine (++) suRelations) (envRelations growBase) (envRelations cmpBase) (envRelations env)
    (c24, b24, m24) = growIf (not . Map.null) (Map.unionWith (\a b -> pruneNeeds (a ++ b))) (combine (Map.unionWith (\a b -> pruneNeeds (a ++ b))) suNeeds) (envNeeds growBase) (envNeeds cmpBase) (envNeeds env)
    (c25, b25, m25) = setIf (not . Map.null) (combine (Map.intersectionWith (\(r1, s1) (r2, s2) -> (hull r1 r2, Map.intersectionWith max s1 s2))) suOut) (envStores cmpBase) (envStores env)
    changedAssumed = c11 || c12 || c23 || c24
    changedCurTracked = c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8 || c9 || c10 || c11 || c12 || c13 || c15 || c17 || c18 || c19 || c20 || c22 || c23 || c24 || c25
    changedBaseTracked = b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11 || b12 || b13 || b15 || b17 || b18 || b19 || b20 || b22 || b23 || b24 || b25
    changedAny = changedCurTracked || c14 || c16 || c21
    env' = if not changedAny then env else env
        { envReturns      = m1
        , envReturnsSized = m2
        , envReturnsInto  = m3
        , envIntReturns   = m4
        , envAtMost       = m5
        , envAtMostUnless = m6
        , envAtLeast      = m7
        , envBelow        = m8
        , envAtMostPlaces = m9
        , envFailures     = m10
        , envRequires     = m11
        , envPointsAtMost = m12
        , envTrue         = m13
        , envNonNull      = m14
        , envMadeSums     = m15
        , envMadeChanges  = m16
        , envMadeStores   = m17
        , envLeaves       = m18
        , envLeavesSums   = m19
        , envKeptOnFail   = m20
        , envCounted      = m21
        , envMadeSizes    = m22
        , envRelations    = m23
        , envNeeds        = m24
        , envStores       = m25
        }
    active = [ anSummary d | d <- defs, let fn = anFunction d, not (fnSuperseded fn), Set.notMember (fnKey fn) (envUnreached env) ]
    -- Match 'Map.fromListWith f' fold argument order (@f new old@).
    combine f g = case active of
        []     -> Nothing
        s : ss -> Just (foldl' (\old x -> f (g x) old) (g s) ss)
    setVal :: Eq v => Maybe v -> Map Text v -> Map Text v -> (Bool, Bool, Map Text v)
    setVal new mBase mCur =
        let cur = Map.lookup name mCur
            sameCur = cur == new
            sameBase = if isTrue# (reallyUnsafePtrEquality# mBase mCur) then sameCur else Map.lookup name mBase == new
            m' = if sameCur then mCur else case new of
                Nothing -> Map.delete name mCur
                Just v  -> Map.insert name v mCur
        in (not sameCur, not sameBase, m')
    setMaybe mv = setVal (mv >>= id)
    setMaybeIf p mv = setVal (mfilter p (mv >>= id))
    setIf p mv = setVal (mfilter p mv)
    growIf p f mv mGrow mCmp mCur =
        let merged = case (Map.lookup name mGrow, mv) of
                (Nothing, Nothing)   -> Nothing
                (Just old, Nothing)  -> mfilter p (Just old)
                (Nothing, Just new)  -> mfilter p (Just new)
                (Just old, Just new) -> mfilter p (Just (f old new))
        in setVal merged mCmp mCur
    bothSums a b = Map.toList (Map.intersectionWith min (Map.fromList a) (Map.fromList b))
    bothUnless a b = do
        (k, m) <- a
        (k', m') <- b
        guard (k == k')
        let both = Map.intersectionWith max m m'
        (k, both) <$ guard (not (Map.null both))

changedKeys :: (Ord k, Eq v) => Map k v -> Map k v -> Set.Set k
changedKeys a b = Map.keysSet $ Merge.merge
    (Merge.mapMissing (\_ _ -> ()))
    (Merge.mapMissing (\_ _ -> ()))
    (Merge.zipWithMaybeMatched (\_ x y -> if x == y then Nothing else Just ()))
    a b

-- | Cached interprocedural analysis state across 'calleesFirst' passes.
-- Per-name version counters replace deep equality checks on 25-field summary
-- snapshots across every call edge.
data PassState = PassState
    { psDone       :: Map Int (Analysed, (Int, [Int]))
    , psNamedVer   :: Map Text Int
    , psAssumedVer :: Map Text Int
    , psNextVer    :: {-# UNPACK #-} !Int
    }

emptyPass :: PassState
emptyPass = PassState Map.empty Map.empty Map.empty 1

-- | Analyse functions in bottom-up SCC order (callees before callers) and
-- update per-name summaries incrementally. Reuse cached results from @pass@
-- when @changedFor@ is false and summary versions are unchanged. Re-analyse
-- any function with inputs modified later in the pass (e.g. recursion cycles),
-- then fold those updated summaries into 'Env'. When @keepStep@ is 'True',
-- monotonic requirements gathered during the main pass are retained across the
-- cycle refresh; when 'False', they merge against @env0@. Returns the updated
-- state, updated 'Env', names changed during the post-pass cycle refresh, and
-- all names changed relative to @env0@.
calleesFirst :: Bool -> Env -> [(Function, Set.Set Text)] -> (Int -> Bool) -> PassState -> (PassState, Env, Set.Set Text, Set.Set Text)
calleesFirst keepStep env0 functionsUsing changedFor PassState{psDone = before, psNamedVer = nv0, psAssumedVer = av0, psNextVer = nextV0} =
    (PassState done1 nv2 av2 nextV2, envAfter, chgAgain, chgAll)
  where
    functions = map fst functionsUsing
    indexed = zip [0 :: Int ..] functions
    byName = Map.fromListWith (++) [ (fnName fn, [i]) | (i, fn) <- indexed ]
    -- Only track dependencies on functions defined in the program.
    uses = Map.fromList (zip [0 :: Int ..] (map (Set.toList . Set.filter (`Map.member` byName) . snd) functionsUsing))
    fnAt = Map.fromList indexed
    calleeNamesAt = Map.fromList
        [ (i, [ n | n <- Map.findWithDefault [] i uses, n /= fnName fn || fnSelfCalling fn ])
        | (i, fn) <- indexed
        ]
    inputs nv av i =
        ( Map.findWithDefault 0 (fnName (fnAt Map.! i)) av
        , [ Map.findWithDefault 0 n nv | n <- Map.findWithDefault [] i calleeNamesAt ]
        )
    -- Call-graph edges to all other defined functions referenced by @i@.
    callees i = concat [ Map.findWithDefault [] f byName | f <- Map.findWithDefault [] i uses, f /= fnName (fnAt Map.! i) ]
    order = Graph.flattenSCCs (Graph.stronglyConnComp [ ((i, fn), i, callees i) | (i, fn) <- indexed ])
    (done0, envStep, nv1, av1, nextV1, chgStep) = foldl' step (Map.empty, env0, nv0, av0, nextV0, Set.empty) order
    step (!soFar, !env, !nv, !av, !nextV, !chg) (i, fn) =
        let seen = inputs nv av i
        in case Map.lookup i before of
            Just (b, seen') | not (changedFor i), seen' == seen ->
                (Map.insert i (b, seen) soFar, env, nv, av, nextV, chg)
            _ ->
                let a = analysedWith env fn
                    soFar' = Map.insert i (a, seen) soFar
                    name = fnName fn
                    defs = [ d | j <- Map.findWithDefault [] name byName, Just (d, _) <- [Map.lookup j soFar' <|> Map.lookup j before] ]
                    (chgAny, _, chgBaseTrk, chgAsm, env') = updateNameSummary env env0 name defs env
                    nv' = if chgAny then Map.insert name nextV nv else nv
                    av' = if chgAsm then Map.insert name nextV av else av
                    nextV' = if chgAny || chgAsm then nextV + 1 else nextV
                    chg' = if chgBaseTrk then Set.insert name chg else Set.delete name chg
                in (soFar', env', nv', av', nextV', chg')
    (done1, reanalysed) = Map.foldlWithKey' rerun (done0, Set.empty) done0
    rerun (!m, !names) i (_, seen) =
        let now = inputs nv1 av1 i
        in if seen /= now
           then let fn = fnAt Map.! i
                    a' = analysedWith envStep fn
                in (Map.insert i (a', now) m, Set.insert (fnName fn) names)
           else (m, names)
    againGrow = if keepStep then envStep else env0
    (envAfter, nv2, av2, nextV2, chgAgain, chgAll) = Set.foldl' applyAgain (envStep, nv1, av1, nextV1, Set.empty, chgStep) reanalysed
    applyAgain (!env, !nv, !av, !nextV, !againChg, !allChg) name =
        let defs = [ d | j <- Map.findWithDefault [] name byName, Just (d, _) <- [Map.lookup j done1] ]
            (chgAny, chgCurTrk, chgBaseTrk, chgAsm, env') = updateNameSummary againGrow env0 name defs env
            nv' = if chgAny then Map.insert name nextV nv else nv
            av' = if chgAsm then Map.insert name nextV av else av
            nextV' = if chgAny || chgAsm then nextV + 1 else nextV
            againChg' = if chgCurTrk then Set.insert name againChg else againChg
            allChg' = if chgBaseTrk then Set.insert name allChg else Set.delete name allChg
        in (env', nv', av', nextV', againChg', allChg')

-- | Run buffer size analysis under 'OpenWorld' and return all reported errors.
checkBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizes = checkBufferSizesWith OpenWorld

checkBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizesWith world = sizeErrors . analyseBufferSizesWith world

-- | Maximum fixpoint rounds for the interprocedural summary loop before
-- falling back from optimistic field ranges (top-down caller facts propagate
-- one call-chain hop per round).
summaryRounds :: Int
summaryRounds = 30

-- | Phase of optimistic integer field-range inference in the summary loop.
data FieldPhase
    = FirstRound
    | Checking (Map (Text, Text) Range) (Set.Set (Text, Text)) (Map (Text, Text) Integer)
      -- ^ Store conservative first-round fallback ranges, tightened fields and
      -- watched fields with prior upper bounds.
    | FallingBack (Map (Text, Text) Range)
    | Safe

-- | Whole-program buffer size analysis results. Drops per-function fixpoint
-- summaries once convergence finishes so downstream passes do not retain them.
data Sizes = Sizes
    { szAnalysed  :: [(Function, CFG Text Facts, [(Facts, C.Node (Lexeme Text))])]
    , szSummaries :: Summaries
    , szOutside   :: Maybe (Set.Set Text)
      -- ^ Externally callable names under 'ClosedExcept', or 'Nothing' under
      -- 'OpenWorld'.
    , szClosed    :: Set.Set Text
      -- ^ Set of functions with all callers visible in the analysed program.
    , szCounted   :: [Counted]
      -- ^ Live-object count fields detected by 'countedFields'.
    , szUnreached :: Set.Set Text
      -- ^ Closed direct-only functions unreachable from any entry point
      -- ('neverRun').
    , szWithBytes :: Set.Set Text
      -- ^ Structs (and nested by-value members) with fields that unions,
      -- non-zero initialisers or raw byte stores may overwrite.
    , szExternal  :: Set.Set Text
      -- ^ Structs and unions (closed over embedded by-value members) exposed to
      -- external code: public-header aggregates under 'ClosedExcept', or all
      -- header aggregates under 'OpenWorld'.
    , szDesugared :: [(FilePath, [C.Node (Lexeme Text)])]
      -- ^ Desugared AST (before 'copiesPerTable') reused by downstream checkers.
    }

-- | Struct field counting live objects created by one function and released by
-- another.
data Counted = Counted
    { cnCount    :: (Text, Text)
      -- ^ Enclosing @(struct, field)@ of the counter.
    , cnMaker    :: Text
    , cnReleaser :: Text
    , cnObjectAt :: Int
      -- ^ 0-based parameter position of the object in 'cnReleaser'.
    , cnStruct   :: Text
      -- ^ Struct name of the counted objects.
    }
    deriving (Show, Eq)

-- | Live-object counters assumed to be at least 1 when decremented (their
-- holder-matching invariant is left to lifetime checking).
sizeCounted :: Sizes -> [Counted]
sizeCounted = szCounted

-- | Closed direct-only functions unreachable from any entry point
-- ('neverRun').
sizeUnreached :: Sizes -> Set.Set Text
sizeUnreached = szUnreached

-- | Find unreachable functions in @direct@ (closed, never address-taken). Start
-- from @unnamed@ (functions without calls) and propagate to functions where all
-- callers are dead.
neverRun :: Set.Set Text -> Set.Set Text -> [Function] -> Set.Set Text
neverRun direct unnamed fns = go (unnamed `Set.intersection` direct)
  where
    callers = Map.fromListWith (<>)
        [ (f, Set.singleton (fnName fn)) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
    go dead =
        let dead' = dead <> Set.filter (\f -> maybe False (`Set.isSubsetOf` dead) (Map.lookup f callers)) direct
        in if dead' == dead then dead else go dead'

-- | Return functions with all callers visible in the analysed program.
sizeClosed :: Sizes -> Set.Set Text
sizeClosed = szClosed

-- | Precomputed side-effect summaries reused by other checkers.
sizeSummaries :: Sizes -> Summaries
sizeSummaries = szSummaries

-- | Externally callable names under 'ClosedExcept', or 'Nothing' under
-- 'OpenWorld'.
sizeOutside :: Sizes -> Maybe (Set.Set Text)
sizeOutside = szOutside

sizeWithBytes :: Sizes -> Set.Set Text
sizeWithBytes = szWithBytes

-- | Structs and unions exposed to external code (closed over embedded by-value
-- members), excluded from closed-world field invariants.
sizeExternal :: Sizes -> Set.Set Text
sizeExternal = szExternal

-- | Pre-specialisation desugared AST reused by nullability and lifetime checks.
sizeDesugared :: Sizes -> [(FilePath, [C.Node (Lexeme Text)])]
sizeDesugared = szDesugared

sizeErrors :: Sizes -> [ErrorInfo p]
sizeErrors Sizes{szAnalysed = analysed} = nubOrdOn (\e -> show (errLoc e, errContext e, errType e))
    -- Deduplicate identical diagnostics from unrolled loops or specialized
    -- function copies.
    [ failureError (fnFile fn) fl
    | (fn, cfg, stmts) <- analysed
    , fl <- concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ] ++ endFailures fn cfg
         ++ overflowsOnce (concat [ overflowFailures (fnCtx fn) facts stmt | (facts, stmt) <- stmts ])
    ]

-- | Query interface for facts holding at a statement (or at a subexpression
-- position after refining across @&&@, @||@, and @?:@): integer lower/upper
-- bounds, strict orderings, pointer element counts, and non-null length
-- checks.
data Known = Known
    { knownLeast          :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownMost           :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownElements       :: C.Node (Lexeme Text) -> Maybe Integer
    , knownBelow          :: Maybe C.AlexPosn -> Text -> Text -> Bool
      -- ^ Whether the first integer place is provably strictly less than the
      -- second at the given position.
    , knownAtMost         :: Maybe C.AlexPosn -> Text -> Text -> Bool
      -- ^ Whether the first integer place is provably less than or equal to the
      -- second at the given position.
    , knownMayNeedNonNull :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))] -> Maybe IntType -> C.Node (Lexeme Text) -> [Text] -> Bool
      -- ^ Return True if a length argument may be >= 1 while all buffer
      -- argument lengths are <= 0 under the given branch conditions.
    }

-- | Statement-level 'Known' queries indexed by @file@, then @fnPos@, and then
-- @(cfgNodeId, stmtIndex)@.
leastBefore :: Sizes -> Map FilePath (Map C.AlexPosn (Map (Int, Int) Known))
leastBefore Sizes{szAnalysed = analysed} = Map.fromListWith (Map.unionWith (Map.unionWith eitherCopy))
    [ (fnFile fn, Map.singleton pos (Map.fromList [ (key, knownIn (fnCtx fn) facts stmt) | (key, (facts, stmt)) <- zip keys stmts, facts /= Unreached ]))
    | (fn, cfg, stmts) <- analysed
    -- Skip superseded functions; combine facts across their 'planCopies'
    -- copies.
    , not (fnSuperseded fn)
    , Just (L pos _ _) <- [fcLoc (fnCtx fn)]
    , let keys = [ (cfgNodeId n, i) | n <- Map.elems cfg, i <- [0 .. length (cfgStmts n) - 1] ]
    ]
  where
    -- Merge 'Known' across specialized copies, keeping only bounds valid in
    -- every copy reaching the statement.
    eitherCopy a b = Known
        { knownLeast = \pos v -> min <$> knownLeast a pos v <*> knownLeast b pos v
        , knownMost = \pos v -> max <$> knownMost a pos v <*> knownMost b pos v
        , knownElements = \e -> min <$> knownElements a e <*> knownElements b e
        , knownBelow = \pos v w -> knownBelow a pos v w && knownBelow b pos v w
        , knownAtMost = \pos v w -> knownAtMost a pos v w && knownAtMost b pos v w
        , knownMayNeedNonNull = \call conds lenInt lenArg argLens ->
            knownMayNeedNonNull a call conds lenInt lenArg argLens
            || knownMayNeedNonNull b call conds lenInt lenArg argLens
        }
    knownIn ctx facts stmt =
        let evaluated = evaluatedWithFacts ctx facts stmt
            at = Map.fromListWith both
                [ (p, least ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            atMost = Map.fromListWith (\f g v -> max <$> f v <*> g v)
                [ (p, most ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            factsAt e = fromMaybe facts (listToMaybe [ fs | (fs, _, e') <- evaluated, e' == e ])
            belowAt = Map.fromListWith (\f g v w -> f v w && g v w)
                [ (p, below ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            atMostRelAt = Map.fromListWith (\f g v w -> f v w && g v w)
                [ (p, atMostRel ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
        in Known
            { knownLeast = \pos -> fromMaybe (least ctx facts) (pos >>= (`Map.lookup` at))
            , knownMost = \pos -> fromMaybe (most ctx facts) (pos >>= (`Map.lookup` atMost))
            , knownElements = \e -> let fs = factsAt e in sizeOf ctx fs e >>= lowerBound fs
            , knownBelow = \pos -> fromMaybe (below ctx facts) (pos >>= (`Map.lookup` belowAt))
            , knownAtMost = \pos -> fromMaybe (atMostRel ctx facts) (pos >>= (`Map.lookup` atMostRelAt))
            , knownMayNeedNonNull = \call conds lenInt lenArg argLens ->
                mayNeedNonNull ctx (factsAt call) conds lenInt lenArg argLens
            }
    mayNeedNonNull ctx fs0 conds lenInt lenArg argLens =
        let fs1 = foldl' (\fs (truth, c) -> narrow ctx truth c fs) fs0 conds
            fs2 = foldl' (assumeNonPositive ctx) fs1 argLens
        in case fs2 of
            Unreached -> False
            _ ->
                let iv = convertValue ctx fs2 lenInt (intValue ctx fs2 lenArg)
                    nonPositive = maybe False (<= 0) (rHigh (ivRange iv))
                        || any (upperLinAtMost fs2 0) (upperForms fs2 iv)
                in not nonPositive
    assumeNonPositive ctx fs v0 = case fs of
        Unreached -> Unreached
        _ ->
            let v = placeNamed ctx v0
                tyRange = maybe unknownRange itCanHold (Map.lookup v (fcTypes ctx) >>= integerType (fcEnv ctx))
                lo = least ctx fs v0
                r = intersectRange (Range lo Nothing)
                    (intersectRange tyRange (intersectRange (placeRange ctx v fs) (Range Nothing (Just 0))))
            in case r of
                Range (Just 0) (Just 0) -> settle v 0 fs
                _                       -> setRange v r fs
    -- Merge facts when a macro expands to multiple nodes at the same position.
    both f g v = min <$> f v <*> g v
    least _ Unreached _ = Nothing
    least ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rLow (placeRange ctx v facts), lowerLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (maximum ks)
    below _ Unreached _ _ = False
    below ctx facts v w = lowerLinAtLeast facts 1 (linVar (placeNamed ctx w) `linMinus` linVar (placeNamed ctx v))
    atMostRel _ Unreached _ _ = False
    atMostRel ctx facts v w = lowerLinAtLeast facts 0 (linVar (placeNamed ctx w) `linMinus` linVar (placeNamed ctx v))
    most _ Unreached _ = Nothing
    most ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rHigh (placeRange ctx v facts), upperLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (minimum ks)

-- | Maximum call-chain depth for propagating 'envCallPlaces'.
callPlaceRounds :: Int
callPlaceRounds = 4

-- | Paired length and count paths rooted at unmodified parameters of each
-- function ('envCallPlaces').
callPlaces :: [Function] -> Map Text [ParamPlace]
callPlaces fns = Map.map nubOrd $ Map.fromListWith (++)
    [ (fnName fn, places)
    | fn <- fns
    , let ctx = fnCtx fn
          places =
              [ ParamPlace k steps'
              | pr <- fcPairs ctx
              , n <- prLength pr : toList (prCount pr)
              , Just info <- [Map.lookup n (fcPaths ctx)]
              , let Path root steps = piPath info
              , Just k <- [Map.lookup root (fnParams fn)]
              , not (null steps)
              , Just steps' <- [paramSteps (fnParams fn) steps]
              ]
    , not (null places)
    ]

-- | Closed-world assumption specifying which functions may be called from
-- outside the analyzed translation units.
data World
    = OpenWorld
      -- ^ Any non-static function may be called externally.
    | ClosedExcept (Set.Set Text)
      -- ^ Only the named functions may be called externally; all other
      -- functions have all callers visible.
    deriving (Show, Eq)

analyseBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizes = analyseBufferSizesWith OpenWorld

analyseBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizesWith world parsed =
    let desugared = desugar parsed
        files = scopeMacros (copiesPerTable desugared)
        allNodes = concatMap snd files
        baseEnv = withHeld allNodes (collectEnv allNodes)
        functionTypes = functionTargets baseEnv allNodes
        retPlaces = returnedPlaces allNodes
        env0 = baseEnv
            { envUnnamed = unnamed
            , envHolds = holds baseEnv
            , envKeeps = keptParams baseEnv functionTypes allNodes
            , envReturnsPlace = retPlaces
            , envHeld = heldArrays baseEnv
            , envParamStores = paramStores allNodes
            }
        initialised = [ (key, Nothing) | node <- allNodes, key <- initialisedFields env0 node ]
        valuesIn = Map.fromListWith (<>) [ (file, foldMap usedAsValues nodes) | (file, nodes) <- files ]
        asValues = (fold valuesIn, valuesIn)
        called = Set.fromList [ f | node <- allNodes, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes node ]
        -- Pointer-array parameter positions that each function only reads via
        -- indexing.
        holds e = Map.filter (not . Set.null) $ Map.fromList
            [ (name, Set.fromList [ k | (k, (p, _)) <- zip [0 ..] own, Set.member p (holdingParams e own body) ])
            | node <- allNodes
            , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns node
            , let own = mapMaybe (declType e) params ]
        -- Functions neither directly called nor used as values (checking the
        -- pre-desugar AST too so inlined helper names still count as used;
        -- scoped colliding static functions match only within their own file).
        parsedNamesByFile = Map.fromListWith (<>)
            [ (file, Set.fromList [ v | node <- ns, Fix (VarExpr (L _ _ v)) <- subnodes node ])
            | (file, ns) <- parsed ]
        parsedNamesAll = fold parsedNamesByFile
        seenInParsed file name =
            let bare = unscopeStatic name
            in if bare == name then Set.member name parsedNamesAll else Set.member bare (Map.findWithDefault Set.empty file parsedNamesByFile)
        unnamed = Set.fromList
            [ name
            | (file, nodes) <- files, node <- nodes
            , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- functionDefns node
            , Set.notMember name called
            , Set.notMember name (fst asValues)
            , not (seenInParsed file name)
            ]
        outside = case world of { ClosedExcept out -> Just out; OpenWorld -> Nothing }
        storeSummaries = summariseWith env0 outside retPlaces functionTypes files
        (through, closedTypes) = throughOnly env0 world functionTypes files
        functionsWith e = concat [ concatMap (functionsOf e storeSummaries world asValues called through file) nodes | (file, nodes) <- files ]
        -- Iteratively propagate 'envCallPlaces' upward across call chains for
        -- up to 'callPlaceRounds' rounds.
        settlePlaces e fns n
            | n <= (0 :: Int) || places == envCallPlaces e = (e, fns)
            | otherwise = let e' = e { envCallPlaces = places } in settlePlaces e' (functionsWith e') (n - 1)
          where
            places = callPlaces fns
        (env1, functions0) = settlePlaces env0 (functionsWith env0) callPlaceRounds
        -- Per-function summary dependencies: all referenced identifiers (plus
        -- indirect call targets) and accessed struct fields.
        mentions =
            [ (Set.fromList ([ t | L _ _ t <- foldFix C.lexemes (fnDefn fn) ] ++ calledThrough fn), fieldsUsed fn)
            | fn <- functions0 ]
        -- Possible target functions of indirect calls inside @fn@.
        calledThrough fn =
            [ g
            | Fix (FunctionCall f _) <- subnodes (fnDefn fn)
            , case f of
                Fix (VarExpr (L _ _ v)) -> Map.member v (fcTypes (fnCtx fn))
                _                       -> True
            , Just t <- [exprType (fnCtx fn) f]
            , g <- targetsOf storeSummaries (ctName (resolveType env0 t))
            ]
        fieldsUsed fn = Set.fromList
            [ k
            | e@(Fix node) <- subnodes (fnDefn fn)
            , case node of
                PointerAccess{} -> True
                MemberAccess{}  -> True
                _               -> False
            , Just k <- [fieldKey (fnCtx fn) e]
            ]
        -- Functions closed across all their definitions and never called from
        -- unseen contexts (macros/top-level), so all caller facts are visible.
        closed = Set.fromList [ fnName fn | fn <- functions0, fnClosed fn ]
            `Set.difference` Set.fromList [ fnName fn | fn <- functions0, not (fnClosed fn) ]
            `Set.difference` foldMap (foldMap calledUnseen . snd) files
        (first, known, firstChgAgain, _) = calleesFirst True env1 { envClosed = closed <> Map.keysSet closedTypes, envThrough = closedTypes } (zip functions0 (map fst mentions)) (const True) emptyPass
        closed' = (closed <> Map.keysSet closedTypes)
            `Set.difference` foldMap (calledOffGraph . fst) (psDone first)
            `Set.difference` foldMap (\t -> Set.insert t (Set.fromList (Map.findWithDefault [] t closedTypes))) (foldMap (calledOffGraphThrough . fst) (psDone first))
        -- Structs (and nested by-value members) with fields that unions,
        -- non-zero initialisers or raw byte stores may overwrite.
        withBytes = inStructs (Set.fromList (concatMap (concatMap (initialisedWith env0) . snd) files) <> rawStructs storeSummaries)
        inStructs set =
            let set' = set <> Set.fromList
                    [ ctName u
                    | st <- Set.toList set
                    , ft <- maybe [] Map.elems (Map.lookup st (envStructs env0))
                    , let u = resolveType env0 ft
                    , ctPointers u == 0
                    , Map.member (ctName u) (envStructs env0) ]
            in if set' == set then set else inStructs set'
        headerAggregates = Set.fromList
            [ n
            | (file, nodes) <- files
            , ".h" `isSuffixOf` file
            , node <- nodes
            , Fix m <- topSubnodes node
            , n <- case m of
                Struct (L _ _ s) _ -> [s]
                Union (L _ _ s) _  -> [s]
                _                  -> []
            ]
        externalStructs = structsWithin env0 (fromMaybe headerAggregates (publicStructs storeSummaries))
        blocked = withBytes <> externalStructs
        -- Opaque structs (defined only in @.c@ files) constructed solely via
        -- 'freshObjects' allocations. Initial field ranges derive from
        -- 'madeFields' instead of defaulting to 0.
        defined suffix = Set.fromList [ n | (file, nodes) <- files, suffix file, node <- nodes, Fix (Struct (L _ _ n) _) <- topSubnodes node ]
        opaque = defined (".c" `isSuffixOf`) `Set.difference` defined (not . (".c" `isSuffixOf`))
        followed = Set.fromList (concatMap (Map.elems . fcFresh . fnCtx) functions0)
        started = Set.fromList (concatMap (concatMap (declaredStructs env0) . snd) files ++ concat [ startedIn (fnCtx fn) (fnDefn fn) | fn <- functions0 ])
        fresh = (opaque `Set.intersection` followed) `Set.difference` (started <> withBytes)
        -- Retain only live-object counters where both maker and releaser are
        -- closed.
        counted = filter (\cn -> all (`Set.member` closed') [cnMaker cn, cnReleaser cn]) (countedFields functions0)
        withClosed = known { envClosed = closed', envFollowed = fresh, envGrowing = growingFields known blocked allNodes, envLive = Set.fromList (map cnCount counted) }
        -- Detect callback registrations once closed functions are known, then
        -- re-analyze functions touching callback structs or registrars.
        registered = registeredIn withClosed withBytes allNodes
        registeredFields = Set.fromList [ (st, f) | (st, _) <- Map.toList (rdStructs registered), f <- maybe [] Map.keys (Map.lookup st (envStructs env0)) ]
        storing = Map.keysSet (rdRegisters registered) <> Map.keysSet (rdAlone registered)
        mentionsAt = Map.fromList (zip [0 ..] mentions)
        reRegistered i = maybe False (\(names, used) -> not (Set.disjoint registeredFields used && Set.disjoint storing names)) (Map.lookup i mentionsAt)
        (firstRegistered, knownRegistered, regChgAgain)
            | Map.null (rdStructs registered) = (first, withClosed, firstChgAgain)
            | otherwise = let (p, e, c, _) = calleesFirst True withClosed { envRegistered = registered } (zip functions0 (map fst mentions)) reRegistered first in (p, e, c)
        -- Plan specialized callback/callee copies ('planCopies') using
        -- first-pass stored callback values.
        storedFirst = Map.unionsWith (Map.unionWith (Map.unionWith hull)) [ suStored (anSummary a) | (a, _) <- Map.elems (psDone firstRegistered) ]
        (callbackCopies, marked, copies) = planCopies knownRegistered storedFirst functions0
        functions1 = marked ++ copies
        mentionsByName = Map.fromList (reverse [ (fnName fn, m) | (fn, m) <- zip functions0 mentions ])
        mentions1 = mentions ++ [ Map.findWithDefault (Set.empty, Set.empty) (fnName c) mentionsByName | c <- copies ]
        withCopies = knownRegistered { envCopies = callbackCopies, envClosed = envClosed knownRegistered <> Set.fromList (map fnKey copies) }
        supersededAt = Set.fromList [ i | (i, fn) <- zip [0 ..] marked, fnSuperseded fn ]
        reCopied i = i >= length functions0 || Set.member i supersededAt || reRegistered i
        (firstCopied, knownCopied, copiedChgAgain)
            | null copies = (firstRegistered, knownRegistered, regChgAgain)
            | otherwise = let (p, e, c, _) = calleesFirst True withCopies (zip functions1 (map fst mentions1)) reCopied firstRegistered in (p, e, c)
        settledFirst = summaries initialised blocked externalStructs functions1 mentions1 FirstRound knownCopied copiedChgAgain summaryRounds firstCopied
        -- Verify candidate field upper bounds ('comparedBounds') after initial
        -- convergence so nothing depends on unverified bounds, then re-settle
        -- with surviving bounds.
        bounds = Map.fromListWith max (concatMap comparedBounds functions1)
        bounded' = boundFields blocked functions1 mentions1 bounds settledFirst
        settledAll = maybe (let (p, _, _) = settledFirst in p) (\(env', pass', chg') -> let (p, _, _) = summaries initialised blocked externalStructs functions1 mentions1 Safe env' chg' summaryRounds pass' in p) bounded'
        analysed = [ (anFunction a, anCfg a, anFacts a) | (a, _) <- Map.elems (psDone settledAll), not (fnSuperseded (anFunction a)) ]
    in Sizes analysed storeSummaries outside closed' counted (neverRun (closed' `Set.difference` fst asValues) unnamed functions0) withBytes externalStructs desugared
  where
    -- Iterate interprocedural summaries (returns, field ranges/sizes, caller
    -- arguments, and requirements) to fixpoint, re-analyzing only functions
    -- affected by changed summaries. Any pointer field assigned an unknown
    -- size drops its size summary.
    summaries initialised withBytes externalStructs functions0 mentions = go
      where
        fnUses = zip functions0 (map fst mentions)
        calledByName = Set.fromList [ f | fn <- functions0, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
        -- Specialized copy keys ('planCopies').
        copyKeys = Set.fromList [ fnKey fn | fn <- functions0, fnKey fn /= fnName fn ]
        staticClosed = calledByName <> copyKeys
        go phase env changedNames n pass
            | not changed = (pass, env, changedNames)
            | n <= 1, Checking safe _ _ <- phase = go (FallingBack safe) envNext changedAll' summaryRounds pass'
            | n <= 1 =
                let fallback = case phase of
                        FallingBack safe -> safe
                        _                -> Map.empty
                    safeEnv = envNext
                        { envFieldRanges = fallback
                        , envFields = Map.empty
                        , envGiven = Map.empty
                        , envGivenSums = Map.empty
                        , envUnreached = Set.empty
                        , envStored = Map.empty
                        , envStoredSums = Map.empty
                        , envSlots = Map.empty
                        }
                    (passFb, envFb, chgFb, _) = calleesFirst True safeEnv fnUses (const True) pass'
                in (passFb, envFb, chgFb)
            | otherwise = go phase' envNext changedAll' (n - 1) pass'
          where
            analysed = filter (not . fnSuperseded . anFunction) (map fst (Map.elems (psDone pass)))
            fields = Map.filterWithKey (\(st, _) _ -> Set.notMember (T.takeWhile (/= '@') st) externalStructs) $
                Map.mapMaybe id $ Map.fromListWith (\a b -> min <$> a <*> b)
                    (initialised ++ concatMap (suStores . anSummary) analysed)
            -- Aggregate integer field ranges across all stores (hulling with 0 for
            -- zero-initialized structs, or 'suMadeFields' for 'envFollowed'
            -- structs, and excluding @withBytes@ structs). Round 1 uses optimistic
            -- non-wrapping ranges; once other summaries stabilize, any violated
            -- optimistic range is dropped (falling back to conservative round-1
            -- ranges if the loop hits 'summaryRounds').
            ranges pick = Map.filterWithKey (\(st, _) _ -> Set.notMember (T.takeWhile (/= '@') st) withBytes) $ everyHolder $
                Map.fromListWith hull $
                    [ (k, if Set.member (fst k) followed then pick (r, h) else hull (exactly 0) (pick (r, h))) | a <- analysed, (k, r, h) <- suFields (anSummary a) ]
                    ++ [ (k, r) | a <- analysed, (k, r) <- suMadeFields (anSummary a), Set.member (fst k) followed ]
            -- Synchronize qualified held-array keys ('heldKey') with their
            -- unqualified struct key: unqualified writes apply to every held
            -- array, and unqualified reads see the hull across all held arrays.
            everyHolder m =
                let name = T.takeWhile (/= '@')
                    held = Map.fromListWith hull [ ((name st, f), r) | ((st, f), r) <- Map.toList m, T.any (== '@') st ]
                    plain k = Map.lookup k m
                in Map.mapWithKey (\(st, f) r ->
                        if T.any (== '@') st then maybe r (hull r) (plain (name st, f))
                        else maybe r (hull r) (Map.lookup (st, f) held)) m
                   `Map.union` held
            followed = envFollowed env
            -- Watch a field written from an unmodified parameter when its inferred
            -- range stops at @typeMax - 1@, returning that upper bound.
            watch k@(st, f) g = do
                t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
                top <- rHigh (itCanHold t)
                hi <- rHigh g
                guard (hi == top - 1)
                guard (any (storesParam k . anFunction) analysed)
                return hi
            -- Accelerate slow countdown convergence (e.g. a caller passing
            -- @field - 1@ to a setter, shaving 1 off @hi@ each round) by jumping
            -- straight to the hull of non-setter stores and constant comparisons;
            -- subsequent checking rounds drop the jump if any store exceeds it.
            below k hi g = do
                guard (rHigh g == Just (hi - 1))
                let rest = givenBy k (not . storesParam k) ++ [ Range (Just 0) (Just (maximum cs)) | let cs = comparedWith k, not (null cs) ]
                guard (not (null rest))
                return (foldr1 hull rest)
            -- Non-negative constants compared against field @k@ anywhere in the
            -- program.
            comparedWith k =
                [ c
                | a <- analysed
                , let ctx = fnCtx (anFunction a)
                , Fix (BinaryExpr x op y) <- subnodes (fnDefn (anFunction a))
                , isJust (comparison op)
                , (field, other) <- [(x, y), (y, x)]
                , fieldKey ctx field == Just k
                , Range (Just c) (Just c') <- [rangeOf ctx noFacts other]
                , c == c', c >= 0
                ]
            givenBy k wanted =
                [ if Set.member (fst k) followed then r else hull (exactly 0) r
                | a <- analysed, wanted (anFunction a), (k', r, _) <- suFields (anSummary a), k' == k ]
                ++ [ r | a <- analysed, (k', r) <- suMadeFields (anSummary a), k' == k, Set.member (fst k) followed ]
            storesParam k fn = or
                [ fieldKey (fnCtx fn) lhs == Just k
                | Fix (AssignExpr lhs C.AopEq (Fix (VarExpr (L _ _ p)))) <- subnodes (fnDefn fn)
                , p `elem` fnArgs fn
                , Set.notMember p (assignedVars (fnDefn fn)) ]
            (fieldRanges', phase') = case phase of
                FirstRound -> (ranges snd, Checking (ranges fst) Set.empty Map.empty)
                -- Once other summaries settle, drop any optimistic field range
                -- exceeded by actual stores and tighten each field at most once
                -- (accelerating watched decrement chains) so iteration terminates.
                Checking safe tightened watched
                    | Set.null changedNames && Set.null changedGiven && envFields env == fields ->
                        let given' = ranges fst
                            kept = Map.filterWithKey (\k r -> maybe True (`within` r) (Map.lookup k given')) (envFieldRanges env)
                            tighter = Map.filterWithKey (\k g -> Set.notMember k tightened && g /= unknownRange && maybe False (\r -> g `within` r && g /= r) (Map.lookup k kept)) given'
                            -- Watched field upper bound dropped by 1 again;
                            -- accelerate via 'below'.
                            lower = Map.mapMaybeWithKey (\k hi -> below k hi =<< Map.lookup k given') (Map.intersection watched kept)
                            early = Map.mapMaybeWithKey (\k g -> watch k g >>= \hi -> guard (any (< hi) (comparedWith k)) >> below k (hi + 1) g) tighter
                        in (Map.unions [lower, early, tighter, kept], Checking safe (tightened <> Map.keysSet tighter) (Map.mapMaybeWithKey watch (tighter `Map.difference` early)))
                    | otherwise -> (envFieldRanges env, Checking safe tightened watched)
                FallingBack safe -> (safe, Safe)
                Safe -> (envFieldRanges env, Safe)
            -- Recompute caller argument ranges and sums for closed functions from
            -- the latest round summaries.
            given = Map.filter (not . Map.null) $ Map.map (Map.filter (/= unknownRange)) $ (`Map.restrictKeys` envClosed env) $
                givenThrough (envThrough env) (Map.intersectionWith hull) (Map.unionsWith (Map.unionWith hull) (map (suGives . anSummary) analysed))
            givenSums = Map.map Map.toList $ Map.filter (not . Map.null) $ (`Map.restrictKeys` envClosed env) $
                givenThrough (envThrough env) (Map.intersectionWith min) (Map.unionsWith (Map.intersectionWith min) (map (suGivesSums . anSummary) analysed))
            -- Closed functions (named callees, specialised copies or unused)
            -- without reachable call sites in this round.
            unreached = (envClosed env `Set.intersection` (staticClosed <> envUnnamed env)) `Set.difference` foldMap (Map.keysSet . suGives . anSummary) analysed
            stored = Map.unionsWith (Map.unionWith (Map.unionWith hull)) (map (suStored . anSummary) analysed)
            storedSums = Map.unionsWith Map.union (map (suStoredSums . anSummary) analysed)
            slots = Map.unionsWith hull (map (suSlots . anSummary) analysed)
            writtenFields = Set.fromList [ (T.takeWhile (/= '@') st, f) | a <- analysed, ((st, f), _, _) <- suFields (anSummary a) ]
            env' = env { envFields = fields, envFieldRanges = fieldRanges', envWrittenFields = writtenFields, envGiven = given, envGivenSums = givenSums, envUnreached = unreached, envStored = stored, envStoredSums = storedSums, envSlots = slots }
            -- Invalidate callback dispatch sites whenever stored callback values,
            -- sums, or table slots change.
            changedStored = Set.fromList
                [ (st, f)
                | st <- map fst (Set.toList (changedKeys (envStored env) stored)) ++ map fst (Set.toList (changedKeys (envSlots env) slots))
                     ++ Set.toList (changedKeys (envStoredSums env) storedSums)
                , f <- maybe [] Set.toList (Map.lookup st (rdStructs (envRegistered env))) ]
            -- Caller-supplied facts and reachability affect only the target
            -- function.
            changedGiven = changedKeys (envGiven env) given <> changedKeys (envGivenSums env) givenSums
                <> ((envUnreached env `Set.difference` unreached) <> (unreached `Set.difference` envUnreached env))
            changedFields = changedKeys (envFields env) fields <> changedKeys (envFieldRanges env) fieldRanges' <> changedStored
            changed = not (Set.null changedNames && Set.null changedGiven && Set.null changedFields)
            -- 'calleesFirst' checks per-name callee summary changes itself, so
            -- @changedFor@ only flags changes to caller-supplied facts or fields.
            changedFor = (Map.fromList (zip [0 ..] (zipWith changedIn functions0 mentions)) Map.!)
            changedIn fn0 (_, used) = Set.member (fnName fn0) changedGiven || Set.member (fnKey fn0) changedGiven || not (Set.disjoint changedFields used)
            (pass', envNext, _, changedAll') = calleesFirst False env' fnUses changedFor pass

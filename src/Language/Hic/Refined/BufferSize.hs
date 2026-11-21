{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE StrictData            #-}

-- | Buffer sizes, followed through each function: an argument for an array
-- parameter with a size (@x[_Nonnull SIZE]@) must have at least that many
-- elements.
--
-- A pointer's size comes from what it was made from: an array, an array
-- parameter, a pointer parameter followed by its length, a field that is an
-- array, or what a function returns. Pointer arithmetic takes from it, and
-- guards on lengths (@if (length < 33) return -1;@) tell how much there is.
--
-- Fields are followed like variables. A buffer field with a length field
-- (@data@ and @data_length@) has as many elements as the length says
-- wherever it's read, which is checked wherever something else can see
-- them: at calls given what they're in, and where the function returns.
module Language.Hic.Refined.BufferSize
    ( checkBufferSizes
    , checkBufferSizesWith
    , World (..)
    , Sizes
    , sizeClosed
    , sizeSummaries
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
import           Data.List                                 (find, intersect,
                                                            isPrefixOf,
                                                            isSuffixOf, nub,
                                                            sort)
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
import           Language.Cimple                           (Lexeme (..),
                                                            NodeF (..))
import qualified Language.Cimple                           as C
import           Language.Cimple.Pretty                    (showNodePlain)
import           Language.Hic.Core.AstUtils                (getAlexPosn,
                                                            getLexeme)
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
import           Language.Hic.Refined.Desugar              (desugar)
import           Language.Hic.Refined.Effects              (Effects (..), Loc,
                                                            Summaries,
                                                            callEffects,
                                                            footprint,
                                                            functionTargets,
                                                            mayChange,
                                                            ownArrayIn,
                                                            rawStructs,
                                                            releasedAt,
                                                            scopeMacros,
                                                            slotFlows,
                                                            summarise,
                                                            targetsOf)
import qualified Language.Hic.Refined.Inference.Libraries  as Libraries
import qualified Language.Hic.Refined.Inference.Platform   as Platform
import           Text.Read                                 (readMaybe)

------------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------------

-- | What one function's analysis needs.
data FunctionCtx l = FunctionCtx
    { fcEnv         :: Env
    , fcTypes       :: Map Text CType
      -- ^ Parameters, locals and globals.
    , fcParams      :: Set.Set Text
      -- ^ Its parameters: one that's an array points to at least so many.
    , fcArgs        :: [Text]
      -- ^ The same, in order.
    , fcEscaped     :: Set.Set Text
      -- ^ Variables that a call or a store through a pointer may change:
      -- those whose address is taken, local arrays named where their
      -- elements may be kept, and globals.
    , fcPaths       :: Map Text PathInfo
      -- ^ The places in memory the function names, followed like variables.
    , fcPairs       :: [Pair]
    , fcLoc         :: Maybe (Lexeme Text)
      -- ^ The function's name, for what's checked where it ends.
    , fcIndex       :: PathIndex
    , fcSummaries   :: Summaries
      -- ^ Where each function may store.
    , fcAliases     :: Map Text Path
    , fcHeldIn      :: Map Text Text
      -- ^ Pointer variables only ever given the address of an element of
      -- the array one field holds: the name of the field ('heldKey').
      -- ^ Pointer variables that only ever point to one place, given by a
      -- call ('envReturnsPlace'): the place.
    , fcCompared    :: Set.Set Text
      -- ^ Variables compared with a constant by @==@ or @!=@: those that
      -- may be told apart from a number for none ('givenNone').
    , fcElements    :: Set.Set Text
      -- ^ Its local arrays of numbers whose elements are followed as one
      -- ('elementsIn').
    , fcDivisions   :: [C.Node (Lexeme Text)]
      -- ^ Its divisions ('divided').
    , fcFresh       :: Map Text Text
      -- ^ Variables given memory the function allocates for a struct it
      -- goes on to fill in ('freshObjects'), with the struct: what's in
      -- their fields isn't what fields of the struct are ever given yet.
    , fcNonnull     :: Set.Set Text
      -- ^ Its parameters declared @_Nonnull@ that it never gives anything
      -- else: never nullptr, as the nullability check makes sure.
    , fcSlots       :: Map Text (C.Node (Lexeme Text))
      -- ^ Its local pointers given once the address of an element of a
      -- table (@&t->handlers[i]@), with the index: 'slotVar' is what it
      -- was ('callbackSlots').
    , fcParamCopies :: Map Text Text
      -- ^ Pointer parameters the function starts by copying into a local
      -- pointer, maybe with a cast, where neither changes after: the local.
      -- Sums given over places through the parameter hold of places
      -- through the local.
    }

-- | The paths and pairs of a function, looked up in the ways the analysis
-- needs.
data PathIndex = PathIndex
    { ixWith    :: Map Text [Text]
      -- ^ By the variables their place depends on.
    , ixByRoot  :: Map Text [(Text, Path)]
    , ixPairsOf :: Map Text [Pair]
      -- ^ By either of their members.
    , ixEscaped :: [Text]
      -- ^ Those from variables any code may have the address of.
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
      -- ^ What a store may change it through ('footprint').
    , piType     :: Maybe CType
    , piOutlives :: Bool
      -- ^ Whether it's in memory that outlives the function: a global, or
      -- through a pointer.
    }

-- | A buffer kept with its length: a field and its length field, or what
-- out-parameters for both point to.
data Pair = Pair
    { prBuffer     :: Text
    , prLength     :: Text
    , prElements   :: Maybe Integer
      -- ^ An array's, which has them whatever the length says.
    , prLengthType :: Maybe IntType
    , prOutlives   :: Bool
    , prCount      :: Maybe Text
      -- ^ How many of the elements are used, if the length is a capacity, or
      -- how many are sent.
    , prCountType  :: Maybe IntType
    , prLengthKey  :: Maybe (Text, Text)
      -- ^ The struct and field the length is, for what it's ever given
      -- ('envFieldRanges').
    , prCountKey   :: Maybe (Text, Text)
    , prStride     :: Maybe Text
      -- ^ How many bytes each element has, for a buffer of bytes with
      -- elements of a size a variable says ('Strided').
    }
    deriving (Eq)

instance DataFlow Identity FunctionCtx Text Facts () where
    emptyFacts _ = return Unreached
    join ctx a b = return (writtenOnOneSide ctx a b (joinFacts (sizeHints ctx) a b))
    joinLoop ctx a b = return (writtenOnOneSide ctx a b (joinLoopFacts (sizeHints ctx) [] a b))
    joinLoopHead ctx stmts before0 round' =
        let before = sizedApart (writtenIn stmts) before0
        in return (writtenOnOneSide ctx before round' (keepingEntry (unchangedIn ctx stmts) before (joinLoopFacts (sizeHints ctx) (stepGuesses ctx before stmts) before round')))
    widen ctx old new = return (keepElements ctx new (withinTypes ctx (widenFacts old new)))
    widenLoop ctx stmts paths old new = return (capped ctx paths new (keepElements ctx new (withinTypes ctx (widenFactsKeeping (unchangedIn ctx stmts) old new))))
    transfer ctx _ _ facts stmt = return (stepFacts ctx facts stmt, Set.empty)
    atLoopHead ctx paths = let sums = loopSums ctx paths; written = writtenIn (concat paths) in \before -> return . sums (sizedApart written before)

-- | The variables statements give something, move, point to or declare.
writtenIn :: [C.Node (Lexeme Text)] -> Set.Set Text
writtenIn stmts = Set.fromList
    [ v
    | stmt <- stmts, Fix n <- subnodes stmt
    , v <- case n of
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> [v]
        UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [v]
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> [v]
        _ -> []
    ]

-- | At a loop head, give a buffer a fixed symbol for its size when that
-- size is written in terms of variables the loop changes. The symbol equals
-- the size on entry and doesn't change, so 'loopSums' can bound a cursor
-- moving along the buffer.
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

-- | What a loop's steps say may stay so far apart, to be checked where it
-- starts and each time round ('joinLoopFacts'): something it only adds to,
-- at least k each time if each step it takes is, against a counter it only
-- adds 1 to. A pointer moved is its offset ('offsetVar').
stepGuesses :: FunctionCtx Text -> Facts -> [C.Node (Lexeme Text)] -> [(Text, Text, Integer)]
stepGuesses _ Unreached _ = []
stepGuesses ctx facts stmts =
    [ (named w, named u, k)
    | (u, Just 1) <- Map.toList totals
    , (w, Just k) <- Map.toList totals
    , k > 1
    ]
  where
    nodes = concatMap subnodes stmts
    steps = Map.fromListWith (++) [ (v, [d]) | Fix n <- nodes, Just (v, d) <- [stepOf n] ]
    others = Set.fromList [ v | Fix n <- nodes, Nothing <- [stepOf n], v <- storedBy n ]
    totals = Map.map (fmap sum . sequence) (Map.withoutKeys steps others)
    named v = case Map.lookup v (fcTypes ctx) of
        Just t | isPointerType (resolveType (fcEnv ctx) t) -> offsetVar v
        _                                                  -> v
    -- How much a step adds at least, if it never takes away.
    stepOf = \case
        UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v))) -> Just (v, Just 1)
        UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v))) -> Just (v, Nothing)
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopPlus e -> Just (v, rLow (rangeOf ctx facts e) >>= \d -> if d >= 0 then Just d else Nothing)
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopMinus _ -> Just (v, Nothing)
        _ -> Nothing
    storedBy = \case
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> [v]
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> [v]
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _      -> [v]
        _                                                -> []

-- | Sums of a loop's counters that no way round it makes bigger, though
-- one in them may grow, are at most what they were coming in (a number, or
-- a sum of what the loop doesn't change): each way's steps say so,
-- whatever else is known. A counter is a local number moved
-- only by constants (++, --, += and -= of a number), or by a variable that
-- has one value each way round (@data += n; length -= n;@). Which sums
-- those are comes from the ways alone, so it's worked out once.
loopSums :: FunctionCtx Text -> [[C.Node (C.Lexeme Text)]] -> Facts -> Facts -> Facts
loopSums ctx paths
    | null sums = const id
    | otherwise = \before joined -> case (before, joined) of
        (Facts{}, Facts{}) -> foldl' (flip addIneq) joined
            -- What it was coming in, as a sum of what the loop doesn't
            -- change (which with that sum's bounds says what a number
            -- would), else a number.
            [ ineq
            | c <- sums
            , ineq <- take 1 ([ entry `linMinus` Lin c 0 | entry <- entryAs (normalise before (Lin c 0)) ]
                              -- A cursor's: the most it's at, of what the loop doesn't change.
                              ++ [ bound `linMinus` Lin c 0 | any (isJust . cursorOf') (Map.keys c), bound <- take 1 (filter (not . Map.null . linVars) (boundsIn unwritten before (Lin c 0))) ]
                              ++ [ Lin (Map.map negate c) hi | Just hi <- [upperLin before (Lin c 0)] ]) ]
        _ -> joined
  where
    written = Set.fromList [ v | p <- steps, (v, _) <- p ]
    unwritten = (`Set.notMember` written)
    entryAs l = [ l | not (Map.null (linVars l)), all unwritten (Map.keys (linVars l)) ]
    -- Of those, one some bigger one says all of with the least its other
    -- counters can be (the same counters the same way round, and more
    -- added) isn't needed.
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
        -- One whose counters each don't grow says nothing they don't.
        , any (any (\l -> not (Map.null (linVars l)) || linConst l > 0)) terms
        ]
    steps = map stepsOn paths
    deltas = [ Map.fromListWith linPlus [ (v, k) | (v, Just k) <- p ] | p <- steps ]
    unknown = Set.fromList [ v | p <- steps, (v, Nothing) <- p ]
    counters = Set.toList (Set.fromList [ v | d <- deltas, v <- Map.keys d ] `Set.difference` unknown)
        & filter (\v -> Set.notMember v (fcEscaped ctx) && (maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup v (fcTypes ctx)) || isJust (cursorOf' v)) && not (Map.member v (envGlobals (fcEnv ctx))))
        & take 8
    candidates = [ Map.fromList (zip vs ns) | vs <- subsetsUpTo 3 counters, ns <- signs (length vs) ]
        -- One counter that moves twice as far as another each way round
        -- (two elements of a pair a step).
        ++ [ Map.fromList [(a, na), (b, 2 * nb)] | a <- counters, b <- counters, a /= b, na <- [1, -1], nb <- [1, -1] ]
    signs n = sequence (replicate n [1, -1])
    subsetsUpTo :: Int -> [a] -> [[a]]
    subsetsUpTo k xs = filter (not . null) (go k xs)
      where
        go 0 _        = [[]]
        go _ []       = [[]]
        go m (y : ys) = map (y :) (go (m - 1) ys) ++ go m ys
    -- The steps each statement on a way takes for the variables it moves: a
    -- number, a variable that has one value on the way, or unknown. A local
    -- pointer moving along a buffer moves where it is in it ('offsetVar').
    stepsOn way =
        [ (counter v, k)
        | (i, stmt) <- zip [0 :: Int ..] way
        , Fix n <- subnodes stmt
        , (v, k) <- case n of
            UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v))) -> [(v, Just (linConstant 1))]
            UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v))) -> [(v, Just (linConstant (-1)))]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopPlus e -> [(v, amount i e)]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopMinus e -> [(v, linScale (-1) <$> amount i e)]
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> [(v, Nothing)]
            UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> [(v, Nothing)]
            VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> [(v, Nothing)]
            _ -> []
        ]
      where
        amount i e = (linConstant <$> number e) <|> (linVar <$> fixedAt i e)
        -- A local number nothing on any way changes but its declaration,
        -- which on this way comes before the step if it's there at all.
        fixedAt i (Fix e) = case e of
            ParenExpr x -> fixedAt i x
            VarExpr (L _ _ w)
                | Set.notMember w moved
                , Set.notMember w (fcEscaped ctx)
                , maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup w (fcTypes ctx))
                , not (Map.member w (envGlobals (fcEnv ctx)))
                , all (< i) [ j | (j, st) <- zip [0 ..] way, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w') _)) _) <- subnodes st, w' == w ] -> Just w
            _ -> Nothing
    -- Variables a way assigns, increments or takes the address of.
    -- Declaring doesn't count.
    moved = Set.fromList
        [ v
        | way <- paths, stmt <- way, Fix n <- subnodes stmt
        , v <- case n of
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> [v]
            UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [v]
            _ -> []
        ]
    counter v = if isPointer v then offsetVar v else v
    isPointer v = maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (resolveType (fcEnv ctx) <$> Map.lookup v (fcTypes ctx))
    -- The pointer a counter is where of.
    cursorOf' w = do
        v <- T.stripSuffix "@" w
        True <- Just (isPointer v)
        return v
    -- A number by how it's written: of literals and named constants only.
    number e = case rangeOf ctx noFacts e of
        Range (Just a) (Just b) | a == b, null [ () | Fix (VarExpr (L _ _ v)) <- subnodes e, not (Map.member v (envConstants (fcEnv ctx))) ] -> Just a
        _ -> Nothing

-- | Facts whose integers are no wider than their types hold: a bound given
-- up by widening is the type's.
withinTypes :: FunctionCtx Text -> Facts -> Facts
withinTypes _ Unreached = Unreached
withinTypes ctx facts = mapRanges clamp facts
  where
    clamp v r = maybe r (intersectRange r . itCanHold) (typeOfPlace ctx v >>= integerType (fcEnv ctx))

-- | The function's own variables a loop doesn't change: nothing else can
-- reach them, and in the loop they're not given anything, moved, pointed
-- to or declared.
unchangedIn :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Set.Set Text
unchangedIn ctx stmts = Set.fromList
    [ v
    | v <- Map.keys (fcTypes ctx)
    , Set.notMember v changed
    , Set.notMember v (fcEscaped ctx)
    , not (Map.member v (envGlobals (fcEnv ctx)))
    ]
  where
    changed = Set.fromList (concatMap changes (concatMap subnodes stmts))
    changes (Fix node) = case node of
        AssignExpr x _ _                                              -> named x
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> named x
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _                   -> [v]
        VLA _ (L _ _ v) _                                             -> [v]
        _                                                             -> []
    named (Fix node) = case node of
        VarExpr (L _ _ v) -> [v]
        ParenExpr x       -> named x
        _                 -> []

-- | Counters a loop only adds 1 to where they're below a number
-- ('cappedIn'): at most that number where they are coming round, so
-- widening keeps that bound.
capped :: FunctionCtx Text -> [[C.Node (Lexeme Text)]] -> Facts -> Facts -> Facts
capped ctx paths new widened = case new of
    Facts{} -> foldl' cap widened (cappedIn ctx paths)
    _       -> widened
  where
    cap fs (v, k)
        | maybe False (<= k) (rHigh (rangeIn new v)) = setRange v (intersectRange (rangeIn fs v) (Range Nothing (Just k))) fs
        | otherwise = fs
    rangeIn fs v = case fs of
        Facts{} -> Map.findWithDefault unknownRange v (fInts fs)
        _       -> unknownRange

-- | The variables each way round a loop changes only by adding 1 to them
-- after it's found they're below a number, the same each time: no more
-- than it once they are, as long as they were coming in. None without the
-- ways.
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
    -- Along one way: the numbers each step of v is found below first, if
    -- every change of v is such a step.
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
    changesIn stmt = concatMap changed (subnodes stmt)
    changed (Fix node) = case node of
        AssignExpr x _ _                                              -> named x
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> named x
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _                   -> [v]
        _                                                             -> []
    named (Fix node) = case node of
        VarExpr (L _ _ v) -> [v]
        ParenExpr x       -> named x
        _                 -> []

-- | Whether a path is in its variable's own memory: fields of structs and
-- elements of arrays it holds, never through a pointer.
inOwnMemory :: FunctionCtx Text -> Path -> Bool
inOwnMemory ctx (Path root steps) = maybe False (go steps . resolveType env) (Map.lookup root (fcTypes ctx))
  where
    env = fcEnv ctx
    go [] _ = True
    go (step : rest) t = case step of
        Field f | ctPointers t == 0, null (ctDims t) ->
            maybe False (go rest . resolveType env) (Map.lookup (ctName t) (envStructs env) >>= Map.lookup f)
        Index{} | _ : dims <- ctDims t -> go rest t { ctDims = dims }
        _ -> False

exprType :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe CType
exprType ctx = typeOfExpr (fcEnv ctx) (fcTypes ctx)

-- | How many elements an array type has.
arrayElements :: CType -> Maybe Size
arrayElements t = case ctDims t of
    (Range (Just n) _ : _) -> Just (elements n)
    _                      -> Nothing

-- | Where a pointer expression points: the origin of its buffer, how far it
-- is from there, and how many elements the buffer has from the origin.
cursorOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Size)
cursorOf _ Unreached _ = Nothing
cursorOf ctx facts e@(Fix node) = case node of
    ParenExpr x -> cursorOf ctx facts x
    CastExpr ty x | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> cursorOf ctx facts x
    _ | Just v <- placeOf ctx e, Just (Pointer o base) <- Map.lookup v (fPointers facts) ->
        Just (o, linVar (offsetVar v), base)
    VarExpr (L _ _ v) | Just size <- exprType ctx e >>= arrayElements -> Just (arrayOrigin v, linConstant 0, size)
    BinaryExpr a C.BopPlus b
        | pointerSide ctx facts a, Just k <- formOf ctx facts b -> moved k <$> cursorOf ctx facts a
        | pointerSide ctx facts b, Just k <- formOf ctx facts a -> moved k <$> cursorOf ctx facts b
    UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) | Just k <- formOf ctx facts i ->
        moved k <$> cursorOf ctx facts a
    -- Back towards the start, but not before it.
    BinaryExpr a C.BopMinus b
        | pointerSide ctx facts a, not (pointerSide ctx facts b), Just k <- formOf ctx facts b
        , Just (o, off, base) <- cursorOf ctx facts a
        , maybe False (>= 0) (lowerLin facts (off `linMinus` k)) -> Just (o, off `linMinus` k, base)
    -- A call that returns one of its pointer arguments moved on by a known
    -- amount ('envReturnsInto'). The arguments must be constants or
    -- variables no call can change, and the pointer must have the same
    -- element type as the result.
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | Map.notMember f (fcTypes ctx)
        , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
        , arg : _ <- drop k args
        -- So far on in elements of what it gives back.
        , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
        , sameElements ctx (sigReturn sig) (exprType ctx arg)
        , all own (arg : [ a | (v, _) <- Map.toList vars, Just j <- [T.stripPrefix "#" v >>= readMaybe . T.unpack], a <- take 1 (drop j args) ])
        , Just terms <- traverse (term args) (Map.toList vars) ->
            (\(o, off, base) -> (o, normalise facts (off `linPlus` foldl' linPlus (linConstant c) terms), base)) <$> cursorOf ctx facts arg
    _ -> Nothing
  where
    moved k (o, off, base) = (o, off `linPlus` k, base)
    term args (v, n) = do
        j <- T.stripPrefix "#" v >>= readMaybe . T.unpack
        a <- listToMaybe (drop j args)
        linScale n <$> formOf ctx facts a
    -- Constants, and variables never given away by address.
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

-- | What a pointer or array type's elements are.
elementOf :: CType -> CType
elementOf ty = case ctDims ty of
    _ : ds -> ty { ctDims = ds }
    []     -> ty { ctPointers = max 0 (ctPointers ty - 1) }

-- | How many bytes a value of a type has, as a sum: a number, or a symbol
-- for the size of a type that differs between platforms or with padding,
-- times the dimensions.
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

-- | The symbol for the size of a type.
sizeofName :: CType -> Text
sizeofName t = "sizeof(" <> ctName t <> T.replicate (ctPointers t) "*" <> ")"

-- | A pointer expression's size in bytes. A pointer to something of which
-- only the type is known points to at least one.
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

-- | An argument's size in what the parameter counts: bytes for a buffer of
-- bytes, else its own elements.
argumentSize :: FunctionCtx Text -> Facts -> Param -> C.Node (Lexeme Text) -> Maybe Size
argumentSize ctx facts param arg
    | isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) (paramType param))) = bytesOf ctx facts arg
    | seenAnew ctx (paramType param) arg = Nothing
    | otherwise = sizeOf ctx facts arg

-- | Whether a pointer given to one of a type has other elements, and the
-- type's aren't bytes: a @void *@ given without a cast. Its bytes aren't
-- as many elements.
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
        CastExpr ty x
            | Just sz <- allocated ctx facts (typeOfDecl ty) x -> Just sz
            | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> sizeOf ctx facts x
            -- Something seen as bytes has as many as its size.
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
        -- As many as the sum of what it's given it returns at least.
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (Lin vars c) <- Map.lookup f (envReturnsSized (fcEnv ctx))
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace k [], n) | (v, n) <- Map.toList vars, Just k <- [T.stripPrefix "#" v >>= readMaybe . T.unpack] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (l `linPlus` linConstant c))
        -- What's left of a buffer it's given, so many elements on.
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , arg : _ <- drop k args
            , Just (Size base) <- sizeOf ctx facts arg
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace j [], n) | (v, n) <- Map.toList vars, Just j <- [T.stripPrefix "#" v >>= readMaybe . T.unpack] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (base `linMinus` l `linMinus` linConstant c))
        -- A character found in a string: it, and at least the terminator
        -- after it if it isn't the terminator.
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just k <- Platform.findsCharacter f
            , c : _ <- drop k args ->
                Just $ case rangeOf ctx facts c of
                    Range (Just lo) (Just hi) | lo == hi, lo /= 0 -> elements 2
                    _                                             -> elements 1
        -- At least no elements says nothing of the size.
        FunctionCall (Fix (VarExpr (L _ _ f))) _ | Map.notMember f (fcTypes ctx) -> elements <$> (Map.lookup f (envReturns (fcEnv ctx)) >>= \n -> n <$ guard (n > 0))
        -- Through a pointer: the least any function given as its type gives.
        FunctionCall f _ -> elements <$> returnedThrough ctx f
        PointerAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        MemberAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        _ | isNullptr e -> Just NullPointer
        -- A string: its characters and the terminator.
        LiteralExpr C.String (L _ _ t) -> Just (elements (stringBytes t))
        LiteralExpr C.ConstId (L _ _ v) | Just n <- Map.lookup v (envConstStrings (fcEnv ctx)) -> Just (elements n)
        TernaryExpr _ a b -> case (sizeOf ctx facts a, sizeOf ctx facts b) of
            (Just NullPointer, y) -> y
            (x, Just NullPointer) -> x
            (x, y)                -> do
                x' <- x >>= lowerBound facts
                y' <- y >>= lowerBound facts
                return (elements (min x' y'))
        _ -> exprType ctx e >>= arrayElements
  where
    -- So many elements on: by the offset itself where it's known as a sum,
    -- so what's left keeps its relation to it.
    past i size = case (size, formOf ctx facts i) of
        (Size l, Just off) | maybe False (>= 0) (rLow (rangeOf ctx facts i)) -> Just (Size (l `linMinus` off))
        -- So many strides on.
        (Strided s l, _) | Just (n, _) <- stridesOf ctx facts s i -> Just (Strided s (l `linMinus` n))
        _ -> advance (rangeOf ctx facts i) size

-- | A number of bytes that's so many of a stride ('Strided'): @s * n@,
-- @n * s@ or @s@. How many, as a sum, and what that can be, where it's
-- known to be at least 0. That many strides fit in no more than the
-- strides a buffer has, so where they do, their bytes don't wrap.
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

-- | The size of allocated memory, as the type it's cast to or returned as:
-- in elements of that type. An allocation of n times @sizeof(T)@ cast to
-- @T *@ has n.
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
            -- Bytes, so many of the size a variable says.
            [count, each]
                | isByteType env element
                , Just s <- placeOf ctx (unParen each)
                , Just it <- exprType ctx each >>= integerType env
                , not (itSigned it) -> Strided s <$> formOf ctx facts count
            _ | elementSize == exactly 1 || isByteType env element, [bytes] <- sizeArgs -> Size <$> formOf ctx facts bytes
            -- So many times the element's size, which may differ between
            -- platforms: so many elements on every one.
            _ | [bytes] <- sizeArgs, Just n <- formOf ctx facts bytes, Just one <- bytesLin env element, Just k <- timesOf one n -> Just (elements k)
            _ -> do
                bytes <- product <$> traverse (rLow . rangeOf ctx facts) sizeArgs
                most <- rHigh elementSize
                guard (most > 0)
                return (elements (bytes `div` most))
    _ -> Nothing
  where
    env = fcEnv ctx

-- | How many times one sum is another, if it's a whole number of times.
timesOf :: Lin -> Lin -> Maybe Integer
timesOf one n = do
    (v, c) <- Map.lookupMin (linVars one)
    k <- Map.lookup v (linVars n)
    let q = k `div` c
    guard (k `mod` c == 0 && q >= 0 && linScale q one == n)
    return q

-- | The struct and field an access is of.
fieldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
fieldKey ctx (Fix node) = case node of
    PointerAccess b (L _ _ f) -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    MemberAccess b (L _ _ f)  -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    _                         -> Nothing

-- | Get the key of a field in 'envFieldRanges'. For an element of an array
-- held by one field ('envHeld'), the key names that field too. The ranges
-- of two such arrays are then kept apart.
heldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
heldKey ctx e = do
    k@(st, f) <- fieldKey ctx e
    return $ fromMaybe k $ do
        g <- through <|> written
        guard (Set.member (st, g) (envHeld (fcEnv ctx)))
        return (heldName st g, f)
  where
    -- Through a variable only ever pointing into the array of one field.
    through = case unFix e of
        PointerAccess (Fix (VarExpr (L _ _ v))) _ -> Map.lookup v (fcHeldIn ctx)
        _                                         -> Nothing
    -- As it's written: the field before the indices.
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

-- | Find the pointer variables that only point into the array of one
-- field ('fcHeldIn'). Each assignment gives such a variable the address of
-- an element, and nothing takes the address of the variable. Gives the
-- name of the field for each.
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

-- | The name such a key has for the struct.
heldName :: Text -> Text -> Text
heldName st g = st <> "@" <> g

-- | What's known of an integer expression: its type, its bounds, the sum
-- of variables it is with the fewest bits that sum is right modulo
-- ('Nothing' if it's right), and other sums it's at most. A sum or
-- difference that wraps is still right modulo 2 to the power of the bits of
-- the type it's done in.
data IntValue = IntValue
    { ivType    :: Maybe IntType
    , ivRange   :: ~Range
    , ivForm    :: ~(Maybe (Lin, Maybe Integer))
    , ivAtMost  :: ~[Lin]
    , ivAtLeast :: ~[Lin]
      -- ^ Sums of variables the value is at least.
    }

-- | A value of which only the bounds are known; one value is a constant.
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

-- | Sums of variables the value is at most: the one it is, or one it's
-- right modulo 2 to the power of n of, if that sum is at least 0 and the
-- value is from 0 to below 2 to the n (a value that has lost bits that way
-- is smaller), and the others known.
upperForms :: Facts -> IntValue -> [Lin]
upperForms facts iv = own ++ ivAtMost iv
  where
    own = case ivForm iv of
        Just (l, Nothing) -> [l]
        Just (l, Just bits)
            | maybe False (>= 0) (lowerLin facts l)
            , ivRange iv `within` Range (Just 0) (Just (2 ^ bits - 1)) -> [l]
        _ -> []

-- | Sums of variables the value is at least: the one it is, and the others
-- known.
lowerForms :: IntValue -> [Lin]
lowerForms iv = maybe id (:) (exactForm iv) (ivAtLeast iv)

intValue :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
intValue ctx facts e = case (unFix e, facts) of
    -- An element of a local array is one of what the array was given.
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
    -- An array as long as a sum is that many times its element's size.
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
    -- How many elements an array has: its size over its first element's.
    BinaryExpr (Fix (SizeofExpr a)) C.BopDiv (Fix (SizeofExpr el))
        | Just k <- elementsOf a el -> bounded (Just sizeType) (exactly k)
    -- A division by a number, where it's still what 'divided' made it.
    BinaryExpr a C.BopDiv b
        | Just (q, _, _) <- division ctx facts e
        , let t = binaryType C.BopDiv (ivType (value a)) (ivType (value b)) ->
            IntValue t (Map.findWithDefault unknownRange q (fInts facts)) (Just (linVar q, Nothing)) [] []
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
            in if isJust (comparison op) || op `elem` [C.BopAnd, C.BopOr]
               then bounded t (Range (Just 0) (Just 1))
               else arithmetic t op (convertValue ctx facts t ia) (convertValue ctx facts t ib)
    -- A string is shorter than the array it's in, which holds its
    -- terminator too.
    FunctionCall (Fix (VarExpr (L _ _ "strlen"))) [s]
        | Just n <- wholeArray s ->
            (bounded (Just sizeType) (Range (Just 0) (Just (n - 1)))) { ivAtMost = [linConstant (n - 1)] }
    -- Less than an argument of at least 1, else 0.
    FunctionCall f args
        | Just k <- callBelow ctx f
        , arg : _ <- drop k args
        , let t = exprType ctx e >>= integerType env
        , let ia = value arg ->
            let hi = maybe (rHigh (maybe unknownRange itCanHold t)) (Just . max 0 . subtract 1) (rHigh (ivRange ia))
                positive = maybe False (>= 1) (rLow (ivRange ia)) || maybe False (>= 1) (exactForm ia >>= lowerLin facts)
            in (bounded t (Range (Just 0) hi)) { ivAtMost = [ l `linMinus` linConstant 1 | positive, Just l <- [exactForm ia] ] }
    -- What every function a pointer may be to returns: at most a sum each
    -- is at most.
    FunctionCall fe args
        | not (isNamed fe)
        , gs@(_ : _) <- calleesOf ctx fe
        , all (`Map.member` envFunctions env) gs ->
            let ivs = [ called fe g args | g <- gs ]
                atMost u = all (\iv -> any (\l -> maybe False (>= 0) (lowerLin facts (u `linMinus` l))) (ivAtMost iv)) ivs
            in (bounded (ivType =<< listToMaybe ivs) (foldl1 hull (map ivRange ivs)))
                { ivAtMost = filter atMost (nub (concatMap ivAtMost ivs)) }
    -- A small function's expression, as of what it's given.
    -- What's known of the call holds too.
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Just inlined <- inlinedCall ctx e ->
            let iv = value inlined
                c = called fe f args
            in iv { ivRange = intersectRange (ivRange iv) (ivRange c)
                  , ivAtMost = nub (ivAtMost iv ++ ivAtMost c)
                  , ivAtLeast = nub (ivAtLeast iv ++ ivAtLeast c)
                  }
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> called fe f args
    -- At most a sum each side is at most, and at least one each side is at
    -- least, under its condition.
    -- A choice on a number that's 0 or 1 of two sums a constant apart is a
    -- sum of it: @member ? 7 : 5@ is @5 + 2 * member@, so what's later
    -- found of it says which.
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
    TernaryExpr c a b ->
        let ia = value a
            ib = value b
            t = commonType <$> ivType ia <*> ivType ib
            sides = [ (fs, convertValue ctx fs t (operandBound truth x fs (intValue ctx fs x)))
                    | (truth, x) <- [(True, a), (False, b)], let fs = narrow ctx truth c facts ]
            -- A side that's one side of the condition (@a > b ? a : b@)
            -- is as the condition says against the other where it's
            -- chosen, when both are of one type.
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
            sameType (Just i) (Just j) = itRank i == itRank j && itSigned i == itSigned j
            sameType _ _               = False
            -- What a number is, that's so compared with something in a range.
            asCmp k (Range lo hi) = case k of
                CLt -> Range Nothing (subtract 1 <$> hi)
                CLe -> Range Nothing hi
                CGt -> Range ((+ 1) <$> lo) Nothing
                CGe -> Range lo Nothing
                CEq -> Range lo hi
                CNe -> unknownRange
            uppers = [ (fs, upperForms fs iv) | (fs, iv) <- sides ]
            lowers = [ (fs, lowerForms iv) | (fs, iv) <- sides ]
            atMost u (fs, ls) = fs == Unreached || any (\l -> maybe False (>= 0) (lowerLin fs (u `linMinus` l))) ls
            atLeast u (fs, ls) = fs == Unreached || any (\l -> maybe False (>= 0) (lowerLin fs (l `linMinus` u))) ls
            -- Each side as it is where it's chosen.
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
    -- The array an expression names, and its element (@a[0]@ or @*a@) by
    -- the other: the array's first dimension if it's one number.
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
    -- What a call of a function returns.
    called fe f args =
        let sig = Map.lookup f (envFunctions env)
            -- The operating system's functions in 'Platform.returnsAtMost' return an int.
            t = (sig >>= integerType env . sigReturn) <|> (intType <$ guard (isNothing sig && not (Map.null (Platform.returnsAtMost f))))
            atMost = maybe (systemAtMost f args) (returnedAtMost f args) sig ++ placedAtMost fe f args
            returned = Map.findWithDefault (maybe unknownRange itCanHold t) f (envIntReturns env)
            -- A number of at least 0 at most what the type holds here is
            -- returned as it is: it's that or a failure.
            range = case (Map.lookup f (envFailures env), mapMaybe (upperLin facts) atMost, t) of
                (Just fails, most@(_ : _), Just it)
                    | Just top <- rHigh (itHolds it), minimum most <= top ->
                        intersectRange returned (foldl' hull (Range (Just 0) (Just (minimum most))) fails)
                _ -> returned
        in (bounded t range) { ivAtMost = atMost }
    -- A call of a function, not through a pointer.
    isNamed fe = case fe of
        Fix (VarExpr (L _ _ name)) -> not (Map.member name (fcTypes ctx))
        _                          -> False
    -- What a field is ever given.
    given = fromMaybe unknownRange ((heldKey ctx e >>= (`Map.lookup` envFieldRanges env)) <|> (fieldKey ctx e >>= (`Map.lookup` envFieldRanges env)))
    value = intValue ctx facts
    -- How many elements an array that is all of its object has: a local, a
    -- global or a field, not a parameter.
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
    -- What a function returns at most, from the arguments: a sum that is at
    -- least -1 here, as what it returns otherwise is less than 0.
    returnedAtMost f args sig =
        [ bound
        | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMost env))
        , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
        , u <- upperForms facts (convertValue ctx facts (integerType env (paramType param)) (value arg))
        , let bound = u `linPlus` linConstant d
        , maybe False (>= -1) (lowerLin (typedFacts ctx facts bound) bound)
        ]
    -- What one of the operating system's functions the program doesn't
    -- declare returns at most ('Platform.returnsAtMost').
    systemAtMost f args =
        [ bound
        | (k, d) <- Map.toList (Platform.returnsAtMost f)
        , arg <- take 1 (drop k args)
        , u <- upperForms facts (value arg)
        , let bound = u `linPlus` linConstant d
        , maybe False (>= -1) (lowerLin (typedFacts ctx facts bound) bound)
        ]
    -- What a function returns at most, from places given to it that the
    -- call can't change.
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
    -- A size that isn't one number is a symbol for it.
    sizeofValue t r = case bytesLin env t of
        Just l | not (Map.null (linVars l)) -> IntValue (Just sizeType) r (Just (l, Nothing)) [] []
        _                                   -> bounded (Just sizeType) r
    -- Arithmetic on operands already in the type it's done in: what the
    -- numbers give if it doesn't wrap, else anything the type holds. A sum
    -- or difference stays one of variables, modulo the type's bits if it
    -- may have wrapped.
    arithmetic t op ia ib =
        let ra = ivRange ia
            -- What's divided by is at least what the facts say of it.
            rb | op `elem` [C.BopDiv, C.BopMod], Just l <- exactForm ib, Just lo <- lowerLin (typedFacts ctx facts l) l =
                   intersectRange (ivRange ib) (Range (Just lo) Nothing)
               | otherwise = ivRange ib
            -- Signed arithmetic past what its type holds is undefined: it's
            -- reported where it's done ('overflowFailures'), and doesn't
            -- happen.
            undefinedOverflow = op `elem` [C.BopPlus, C.BopMinus, C.BopMul] && maybe False itSigned t
            inType = maybe id (\it -> if undefinedOverflow then intersectRange (itHolds it) else id) t
            -- If the ranges of the sides alone may wrap, narrow them by how
            -- the sides relate to other variables.
            related iv r' = maybe r' (\x -> intersectRange r' (rangeOfLin (typedFacts ctx facts x) x)) (exactForm iv)
            (ra', rb')
                | undefinedOverflow || noWrap t op ra rb (inType (rangeArith op ra rb)) = (ra, rb)
                | otherwise = (related ia ra, related ib rb)
            numbers = inType (rangeArith op ra' rb')
            fits r = undefinedOverflow || noWrap t op ra' rb' r
            anything = maybe unknownRange itCanHold t
            sumForm = do
                guard (op `elem` [C.BopPlus, C.BopMinus])
                (la, ma) <- ivForm ia
                (lb, mb) <- ivForm ib
                Just ((if op == C.BopPlus then linPlus else linMinus) la lb, ma, mb)
            -- A sum times a number is a sum, if it doesn't wrap.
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
            -- A number of at least 0 divided by a variable of at least 1
            -- (a size only known as a symbol): at most as many of it as the
            -- number is at most, and at least as many as it's at least.
            quotient = do
                guard (op == C.BopDiv)
                la <- exactForm ia
                lb <- exactForm ib
                [(s, 1)] <- Just (Map.toList (linVars lb))
                guard (linConst lb == 0)
                let fs = typedFacts ctx (typedFacts ctx facts la) lb
                    holds l = maybe False (>= 0) (lowerLin fs l)
                    times = sort (nubOrd [ abs c | Facts{} <- [fs], g <- Map.keys (fIneqs fs), Just c <- [Map.lookup s g], c /= 0 ])
                guard (holds (lb `linMinus` linConstant 1) && holds la)
                hi <- find (\c -> holds (linScale c lb `linMinus` la)) times
                let lo = fromMaybe 0 (find (\c -> holds (la `linMinus` linScale c lb)) (reverse times))
                return (bounded t (Range (Just lo) (Just hi) `intersectRange` numbers))
            -- Bits set below the others, or kept below the same high bits:
            -- a sum ('bitsAsSum').
            bitForm = listToMaybe
                [ IntValue t (rangeOfLin facts l `intersectRange` numbers) (Just (l, Nothing)) [] []
                | op `elem` [C.BopBitOr, C.BopBitAnd]
                , (ix, ry) <- [(ia, rb), (ib, ra)]
                , Just lx <- [exactForm ix]
                , Just d <- [bitsAsSum op (ivRange ix) ry]
                , let l = lx `linPlus` linConstant d ]
            -- What a side is at most, moved by what the other is. What's left
            -- of a division of a number of at least 0 by a sum of at least 1
            -- is less than the sum.
            atMost
                | not (fits numbers) = []
                | op == C.BopPlus = moved linPlus ia ib ++ moved linPlus ib ia ++ ranged rHigh ia rb ++ ranged rHigh ib ra
                | op == C.BopMinus = moved linMinus ia ib ++ ranged (fmap negate . rLow) ia rb
                | op == C.BopMod, maybe False (>= 0) (rLow ra), maybe False (>= 1) (rLow rb) =
                    [ l `linMinus` linConstant 1 | Just l <- [exactForm ib] ]
                | otherwise = []
            -- What a side is at least, moved the same way.
            atLeast
                | not (fits numbers) = []
                | op == C.BopPlus = movedUp linPlus ia ib ++ movedUp linPlus ib ia ++ ranged rLow ia rb ++ ranged rLow ib ra
                | op == C.BopMinus = movedUp linMinus ia ib ++ ranged (fmap negate . rHigh) ia rb
                | otherwise = []
            moved f ix iy = [ f u l | u <- ivAtMost ix, Just l <- [exactForm iy] ]
            movedUp f ix iy = [ f u l | u <- ivAtLeast ix, Just l <- [exactForm iy] ]
            -- A sum and a number known only as a range: the sum moved by
            -- the range's end.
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

-- | A value converted to an integer type: what it was if the type keeps
-- it. A sum of variables right modulo more bits than the type has, of
-- which the type holds what the numbers give, is right. A bool isn't
-- modulo anything. A value of at least 0 is at most what it was.
convertValue :: FunctionCtx Text -> Facts -> Maybe IntType -> IntValue -> IntValue
convertValue _ facts to (IntValue from r form atMost atLeast) = value
    { ivAtMost = (if kept || nonNegative then atMost else []) ++ narrowedForms
    , ivAtLeast = if kept then atLeast else []
    }
  where
    nonNegative = maybe False (>= 0) (rLow r)
    -- Made unsigned with fewer bits, a number of at least 0 is what's left
    -- of it modulo a power of 2: no more than it was.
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

-- | What's known of the bounds of an integer path: what its type holds, if
-- nothing else.
pathRange :: IntType -> Text -> Facts -> Range
pathRange _ _ Unreached = unknownRange
pathRange t n facts = intersectRange (itCanHold t) (Map.findWithDefault unknownRange n (fInts facts))

-- | An integer expression as a sum of variables, if it's right.
formOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Lin
formOf ctx facts = exactForm . intValue ctx facts

rangeOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Range
rangeOf ctx facts = ivRange . intValue ctx facts

-- | An integer expression converted to a type, as a sum of variables.
convertedForm :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Lin
convertedForm ctx facts to = exactForm . convertValue ctx facts to . intValue ctx facts

-- | An integer expression converted to a type, as sums of variables it's
-- at most.
convertedUpper :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> [Lin]
convertedUpper ctx facts to = upperForms facts . convertValue ctx facts to . intValue ctx facts

-- | Bounds of an integer expression converted to a type.
convertedRange :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Range
convertedRange ctx facts to = ivRange . convertValue ctx facts to . intValue ctx facts

-- | The most an integer expression converted to a type can be, if something
-- other than the types bounds it: a need made from what only the types give
-- would ask callers for more than any buffer has.
boundedMost :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Integer
boundedMost ctx facts to e = do
    most <- rHigh (convertedRange ctx facts to e)
    guard (and [ most < limit | Just t <- [ivType (intValue ctx facts e), to], Just limit <- [rHigh (itHolds t)] ])
    return most

------------------------------------------------------------------------------
-- Places
------------------------------------------------------------------------------

-- | A path the function follows, by name.
trackedPath :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, PathInfo)
trackedPath ctx e = do
    p <- canonical ctx <$> pathOf e
    guard (not (null (pathSteps p)))
    let n = pathName p
    (,) n <$> Map.lookup n (fcPaths ctx)

-- | A place followed like a variable: a variable, or a path.
placeOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
placeOf ctx e = pathOf e >>= placeName ctx

placeName :: FunctionCtx Text -> Path -> Maybe Text
placeName ctx p0
    | null (pathSteps p) = Just (pathRoot p)
    | otherwise = let n = pathName p in n <$ guard (Map.member n (fcPaths ctx))
  where
    p = canonical ctx p0

-- | A path through a pointer variable that only points to one place, as a
-- path to that place.
canonical :: FunctionCtx Text -> Path -> Path
canonical ctx p = case (Map.lookup (pathRoot p) (fcAliases ctx), pathSteps p) of
    (Just place, Deref : rest) -> place { pathSteps = pathSteps place ++ rest }
    _                          -> p

-- | A name the source gives a place through a pointer to one place, as
-- the place is named.
placeNamed :: FunctionCtx Text -> Text -> Text
placeNamed ctx v = fromMaybe v $ listToMaybe
    [ pathName place <> "." <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (p <> "->") v]
    ]

-- | A place's name as the source gives it, through a pointer to one place.
sourceNamed :: FunctionCtx Text -> Text -> Text
sourceNamed ctx v = fromMaybe v $ listToMaybe
    [ p <> "->" <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (pathName place <> ".") v]
    ]

-- | Pointer variables declared with what a call returns, where it returns
-- the address of a place in what it's given ('envReturnsPlace'), and which
-- point there wherever they're used: nothing changes them or what the place
-- is in, or has their address.
aliasesIn :: Env -> Set.Set Text -> Set.Set Text -> C.Node (Lexeme Text) -> Map Text Path
aliasesIn env escaped params body = Map.fromList $
    -- A pointer made the address of a place, and never changed.
    [ (v, place)
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopAddress e)))) <- subnodes body
    , Just place <- [pathOf e]
    , not (null (pathSteps place))
    , all fixed (v : pathVars place)
    , Set.notMember v params
    , length [ () | Fix (VarDecl _ (L _ _ w) _) <- subnodes body, w == v ] == 1
    ] ++
    [ (v, Path r steps')
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)))) <- subnodes body
    , Just (ParamPlace k steps) <- [Map.lookup f (envReturnsPlace env)]
    , Fix (VarExpr (L _ _ r)) <- take 1 (drop k args)
    , all fixed [v, r]
    , Set.notMember v params
    , length [ () | Fix (VarDecl _ (L _ _ w) _) <- subnodes body, w == v ] == 1
    , Just steps' <- [argSteps (\j -> case drop j args of
                                       Fix (VarExpr (L _ _ i)) : _ | fixed i -> Just i
                                       _                                   -> Nothing) steps]
    ]
  where
    assigned = assignedVars body
    fixed x = Set.notMember x assigned && Set.notMember x escaped

-- | A place's elements at parameters (@#k@) at what the function names them.
argSteps :: (Int -> Maybe Text) -> [Step] -> Maybe [Step]
argSteps arg = traverse $ \case
    Index i True | Just k <- T.stripPrefix "#" i >>= readMaybe . T.unpack -> (`Index` True) <$> arg k
    Index _ True -> Nothing
    st -> Just st

-- | A place's elements at parameters, by their positions (@#k@): if all its
-- elements at variables are.
paramSteps :: Map Text Int -> [Step] -> Maybe [Step]
paramSteps params = traverse $ \case
    Index i True -> (\k -> Index ("#" <> T.pack (show k)) True) <$> Map.lookup i params
    st -> Just st

-- | What each function returning a pointer returns the address of where it
-- doesn't return nullptr: a place in what a parameter points to, at
-- elements at parameters, none of which it changes.
returnedPlaces :: [C.Node (Lexeme Text)] -> Map Text ParamPlace
returnedPlaces nodes = Map.mapMaybe id $ Map.fromListWith (\a b -> if a == b then a else Nothing)
    [ (name, place)
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap subnodes nodes
    , let names = Map.fromList (zip [ p | Fix (VarDecl _ (L _ _ p) _) <- params ] [0 ..])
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

-- | Paths whose place depends on a variable: those from it, and those with
-- it as an index.
pathsWith :: FunctionCtx Text -> Text -> [Text]
pathsWith ctx v = Map.findWithDefault [] v (ixWith (fcIndex ctx))

pairsTouching :: FunctionCtx Text -> [Text] -> [Pair]
pairsTouching ctx ns = nub (concatMap (\n -> Map.findWithDefault [] n (ixPairsOf (fcIndex ctx))) ns)

isPairMember :: FunctionCtx Text -> Text -> Bool
isPairMember ctx n = Map.member n (ixPairsOf (fcIndex ctx))

-- | Forgets places outright.
forgetPlaces :: [Text] -> Facts -> Facts
forgetPlaces ns facts = foldl' (flip forgetVar) facts ns

-- | What's known of the bounds of a place: for an integer path, what its
-- type holds if nothing else.
placeRange :: FunctionCtx Text -> Text -> Facts -> Range
placeRange ctx v facts = case Map.lookup v (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx) of
    Just t  -> pathRange t v facts
    Nothing -> case facts of
        Unreached -> unknownRange
        _         -> Map.findWithDefault unknownRange v (fInts facts)

-- | A place with its bounds written down, for what's worked out from them.
withRange :: FunctionCtx Text -> Text -> Facts -> Facts
withRange ctx v facts = setRange v (placeRange ctx v facts) facts

-- | Forgets paths something else may have changed. A pair they're in still
-- holds: it's checked wherever it changes.
forgetPaths :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetPaths ctx ns = trust ctx (`elem` ns) (pairsTouching ctx ns) . forgetTyped ctx ns

-- | Places that may be anything now: an integer variable still holds what
-- its type does.
forgetTyped :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetTyped ctx ns facts = foldl' (flip (typeRanged ctx)) (forgetPlaces ns facts) ns

-- | A pair's buffer has as many elements as its length says, and its count
-- is at most that. What's known of a length or count that didn't change
-- stays.
trust :: FunctionCtx Text -> (Text -> Bool) -> [Pair] -> Facts -> Facts
trust ctx changed prs facts = foldl' one (foldl' forgotten facts prs) prs
  where
    -- Forgets all of them first: pairs may share a length.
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

-- | What a pair's length or count field is ever given ('envFieldRanges'),
-- of a struct whose makings are all followed ('envFollowed'), but in one
-- the function is still filling in ('fcFresh').
everGiven :: FunctionCtx Text -> Text -> Maybe (Text, Text) -> Range
everGiven ctx n key = case key of
    Just k@(st, _) | Set.member st (envFollowed env), not filling -> Map.findWithDefault unknownRange k (envFieldRanges env)
    _ -> unknownRange
  where
    env = fcEnv ctx
    filling = maybe True ((`Map.member` fcFresh ctx) . pathRoot . piPath) (Map.lookup n (fcPaths ctx))

-- | What a pointer may have as many elements as after a join: a buffer
-- field's length field.
sizeHints :: FunctionCtx Text -> Text -> [Lin]
sizeHints ctx p = [ linVar (prLength pr) | pr <- fcPairs ctx, prBuffer pr == p, isNothing (prElements pr) ]

-- | Where the pointers and addresses an argument is made from point.
pointsInto :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Path, Bool)]
pointsInto ctx (Fix node) = case node of
    ParenExpr e                -> pointsInto ctx e
    CastExpr _ e               -> pointsInto ctx e
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> pointsInto ctx a ++ pointsInto ctx b
    TernaryExpr _ a b          -> pointsInto ctx a ++ pointsInto ctx b
    UnaryExpr C.UopAddress x   -> [ (canonical ctx p, True) | Just p <- [pathOf x] ]
    -- A pointer to one place is that place's address.
    VarExpr (L _ _ v) | Just place <- Map.lookup v (fcAliases ctx) -> [(place, True)]
    _                          -> [ (canonical ctx p, False) | Just p <- [pathOf (Fix node)] ]

type Call = (C.Node (Lexeme Text), [C.Node (Lexeme Text)])

-- | The calls among a statement's expressions.
callsIn :: [C.Node (Lexeme Text)] -> [Call]
callsIn exprs = [ (f, args) | Fix (FunctionCall f args) <- exprs, not (isAssume f) ]

-- | Paths the calls in a statement may change: those in memory their
-- arguments point to, and those from variables any code may have the
-- address of.
callsReach :: FunctionCtx Text -> [Call] -> [Text]
callsReach ctx = nub . concatMap (callReach ctx)

-- | Whether a variable is the function's own, and nothing it calls can
-- change it.
unchangeable :: FunctionCtx Text -> Text -> Bool
unchangeable ctx v = Map.member v (fcTypes ctx) && not (reachedVar ctx v)

-- | Whether something else than the function can reach a variable: one a
-- call or a store through a pointer may change, an array's elements too,
-- and what a parameter written as an array points to.
reachedVar :: FunctionCtx Text -> Text -> Bool
reachedVar ctx v = Set.member v (fcEscaped ctx)
    || Set.member v (fcParams ctx) && maybe False (not . null . ctDims . resolveType (fcEnv ctx)) (Map.lookup v (fcTypes ctx))

-- | Paths stores may change.
changedBy :: FunctionCtx Text -> Effects -> [Text]
changedBy ctx effects = [ n | (n, info) <- Map.toList (fcPaths ctx), mayChange (fcSummaries ctx) effects (piFoot info) ]

-- | Paths one call may change.
callReach :: FunctionCtx Text -> Call -> [Text]
callReach ctx (_, args) = nub $ ixEscaped (fcIndex ctx) ++
    [ n
    | (p, address) <- concatMap (pointsInto ctx) args
    , (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx))
    , if address then q `isPartOf` p else q `isThrough` p
    ]

-- | Pair members a call is given a pointer to, which it may change to
-- anything: through an address, or a pointer to it.
writtenThrough :: FunctionCtx Text -> [Call] -> [Text]
writtenThrough ctx calls =
    [ n
    | (_, args) <- calls
    , (p, address) <- concatMap (pointsInto ctx) args
    , Just n <- [placeName ctx (if address then p else p { pathSteps = pathSteps p ++ [Deref] })]
    , isPairMember ctx n
    ]

-- | A statement of what holds, which is no call: the CFG's for a branch,
-- or an assert.
isAssume :: C.Node (Lexeme Text) -> Bool
isAssume (Fix (VarExpr (L _ _ f))) = "__tokstyle_" `T.isPrefixOf` f || f == "assert"
isAssume _                         = False

------------------------------------------------------------------------------
-- Transfer
------------------------------------------------------------------------------

-- | What a statement leaves the facts at: the same everywhere they're
-- worked out, so what's checked is what the fixpoint found.
stepFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
stepFacts ctx facts stmt = divided ctx (slotGiven ctx facts stmt (elementsGiven ctx facts stmt (heldGiven ctx stmt (transferStmt ctx facts stmt))))

-- | The index a local pointer to a table element was made with ('fcSlots').
-- It stays the same as the index while nothing changes either.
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
transferStmt ctx facts stmt = transferOne ctx (keptPlaces ctx stmt) facts stmt

-- | A statement's effects, but for the places its call leaves as they were
-- where it fails, which the branches after it forget where it doesn't
-- ('settled').
transferOne :: FunctionCtx Text -> [Text] -> Facts -> C.Node (Lexeme Text) -> Facts
transferOne _ _ Unreached _ = Unreached
transferOne ctx spared facts stmt@(Fix node) = case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [cond])) ->
        narrow ctx True cond facts
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_false"))) [cond])) ->
        narrow ctx False cond facts
    -- What an assert says holds after it: where it can't be shown, that's
    -- reported ('assertFailures').
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond])) ->
        narrow ctx True cond (transferStmt ctx facts (Fix (ExprStmt cond)))
    VLA _ (L _ _ name) size ->
        let facts' = changed
        in case lengthSize ctx facts' size of
            Just sz -> setNewPointer name (arrayOrigin name) sz facts'
            Nothing -> forgetVar name facts'
    VarDeclStmt d mInit -> case declType (fcEnv ctx) d of
        -- A copy of a parameter keeps the sums given over places through
        -- the parameter ('fcParamCopies').
        Just (name, ty) -> zeroed (sized d name (declare ctx name ty mInit ((if name `elem` fcParamCopies ctx then id else fresh name mInit) (forgetVar name changed))))
        Nothing         -> changed
    _ -> changed
  where
    -- What its calls may have changed, then what the statement assigns,
    -- then what its calls and stores through pointers may have changed of
    -- variables, and what out-parameters were given.
    exprs = statementExprs stmt
    calls = callsIn exprs
    effectsOf (f, args) = callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f args
    effects = foldMap effectsOf calls
    -- A call that may do anything changes the function's own arrays it's
    -- given.
    ownGiven = [ v | call@(_, args) <- calls, anything (effectsOf call), a <- args, Just v <- [ownArrayIn (fcEnv ctx) (fcTypes ctx) (reachedVar ctx) a] ]
    anything = \case
        Anything      -> True
        AnythingBut _ -> True
        Only _        -> False
    called = forgetTyped ctx (unspared (writtenThrough ctx calls)) (forgetPaths ctx (unspared (changedBy ctx effects ++ concatMap (pathsWith ctx) ownGiven)) marked)
    unspared = filter (`notElem` spared)
    marked = foldl' (\fs n -> setRange (sparedMark n) (exactly 1) fs) snapshotted spared
    -- What the places calls say how they change were before them.
    snapshotted = foldl' (\fs n -> setIntLin (beforeVar n) (linVar n) (forgetInt (beforeVar n) fs)) facts
        ([ n
         | (f, args) <- calls
         , Just (name, _) <- [signatureOf ctx f]
         , (pl, _, _, _) <- Map.findWithDefault [] name (envMadeChanges (fcEnv ctx))
         , Just n <- [argPlace ctx args pl]
         ] ++ inOut)
    -- The lengths of the operating system's structs given to a function
    -- the program doesn't declare, which it gives back no more of
    -- ('Libraries.inOutLengths').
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
    -- The address of a struct is the same place, also when the fields in it
    -- change.
    lengthIn args k arg field = case arg of
        Fix (UnaryExpr C.UopAddress x) -> do
            p <- canonical ctx <$> pathOf x
            placeName ctx p { pathSteps = pathSteps p ++ [Field field] }
        _ -> argPlace ctx args (ParamPlace k [Deref, Field field])
    givenNoMore fs = foldl' (flip addIneq) fs (concat [ [linVar (beforeVar n) `linMinus` linVar n, linVar n] | n <- inOut ])
    -- What a call that is the statement leaves places it's given at.
    leftBy fs = case statementCall of
        Just (fe, f, args) ->
            let ranged = foldl' (leaveAt args) fs (Map.toList (Map.findWithDefault Map.empty f (envLeaves (fcEnv ctx))))
            in foldl' (leftSum fe f args) ranged (Map.findWithDefault [] f (envLeavesSums (fcEnv ctx)))
        Nothing -> fs
    statementCall = case unFix stmt of
        ExprStmt e             -> callOf e
        VarDeclStmt _ (Just e) -> callOf e
        -- A branch's condition, before where it goes.
        _                      -> callOf stmt
    callOf (Fix e) = case e of
        ParenExpr x                                    -> callOf x
        CastExpr _ x                                   -> callOf x
        UnaryExpr C.UopNot x                           -> callOf x
        AssignExpr _ C.AopEq x                         -> callOf x
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> Just (fe, f, args)
        _                                              -> Nothing
    -- A sum it leaves, in the caller's terms ('madeSum').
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
            _ -> Nothing
        name <- placeName ctx path
        return (setRange name (intersectRange r (placeRange ctx name fs)) fs)
    -- What a call leaves is known once what it was given the address of
    -- is forgotten.
    assigned = assignments ctx (leftBy (givenNoMore (givenBack ctx facts calls exprs (addressTaken ctx spared [ (call, effectsOf call) | call <- calls ] taken called)))) stmt
    -- A pointer made a place's address, which is followed as that place
    -- ('fcAliases'), doesn't give it away.
    taken = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _ | Map.member v (fcAliases ctx) -> []
        _ -> exprs
    stored
        | not (null calls) = forgetTyped ctx
            [ v | v <- Set.toList (fcEscaped ctx), mayChange (fcSummaries ctx) effects (footprint (fcEnv ctx) (fcTypes ctx) (reachedVar ctx) (Path v [])) ] assigned
        | otherwise = forgetTyped ctx (filter (storedTo ctx exprs) (Set.toList (fcEscaped ctx))) assigned
    changed = assignedZeros (givenOut ctx spared calls stored)
    -- What a function that gives back memory all zeros gives is in one
    -- object: its numbers start at 0.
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
    -- A struct given zeros: its numbers, in it and the structs in it, are 0.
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
    -- An array as long as a sum of the sizes of types has that many
    -- elements, whatever the sizes are.
    sized (Fix (VarDecl _ _ (Fix (DeclSpecArray _ (Just dim)) : _))) name fs
        | Just l <- formOf ctx fs dim, not (Map.null (linVars l)) = setNewPointer name (arrayOrigin name) (Size l) fs
    sized _ _ fs = fs
    -- A new variable's paths: a pair holds in it, but not in what an
    -- initialiser gives it.
    fresh name mInit fs =
        let ps = pathsWith ctx name
        in if maybe True given mInit
           then forgetPaths ctx ps fs
           else forgetPlaces (ps ++ concat [ [prBuffer pr, prLength pr] | pr <- pairsTouching ctx ps ]) fs
    given (Fix (InitialiserList es)) = all isZero es
    given _                          = True
    isZero (Fix e) = case e of
        InitialiserList es                      -> all isZero es
        LiteralExpr C.Int (L _ _ "0")           -> True
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        LiteralExpr C.ConstId (L _ _ "false")   -> True
        _                                       -> False

-- | Whether a store in a statement may change a variable whose address is
-- taken: through a pointer to something of its size or type that isn't
-- given its own value.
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
    mayAlias lhs = case (resolveType env <$> exprType ctx lhs, varType) of
        (Just t, Just u)
            | t == u -> True
            | Just a <- integerType env t, Just b <- integerType env u -> itBytes a == itBytes b
            | isPointerType t /= isPointerType u -> False
            | isStruct t || isStruct u -> False
        _ -> True
    isStruct t = ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs env)

-- | The size of a buffer with as many elements as an integer expression.
lengthSize :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
lengthSize ctx facts e = case formOf ctx facts e of
    Just l  -> Just (Size l)
    Nothing -> elements <$> rLow (rangeOf ctx facts e)

-- | A place whose address is taken may change wherever it goes. A pair's
-- buffer or length is then whatever it's given.
addressTaken :: FunctionCtx Text -> [Text] -> [(Call, Effects)] -> [C.Node (Lexeme Text)] -> Facts -> Facts
addressTaken ctx spared calls exprs facts = foldl' forget facts
    [ p | Fix (UnaryExpr C.UopAddress x) <- exprs, Just p <- [canonical ctx <$> pathOf x], maybe True (`notElem` spared) (placeName ctx p) ]
  where
    forget fs p = case placeName ctx p of
        _ | Just effects <- givenTo p ->
            forgetPaths ctx [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p
                                , any (\e -> mayChange (fcSummaries ctx) e (through p q)) effects ] fs
        Just v | null (pathSteps p) -> forgetPaths ctx (pathsWith ctx v) (forgetTyped ctx [v] fs)
        Just v -> forgetPlaces [v] (forgetPaths ctx [ n | n <- partsOf p, n /= v ] fs)
        Nothing -> forgetPaths ctx (partsOf p) fs
    partsOf p = [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p ]
    -- Get the effects of the calls given the address of a struct
    -- variable. Nothing else in the statement may take the address, and
    -- the stores of each call must be known. Such a call changes only
    -- the fields it stores to, as in any struct it's given.
    givenTo p = do
        guard (null (pathSteps p))
        t <- resolveType (fcEnv ctx) <$> Map.lookup (pathRoot p) (fcTypes ctx)
        guard (ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (fcEnv ctx)))
        let given = [ e | ((_, args), e) <- calls, Fix (UnaryExpr C.UopAddress x) <- args, (canonical ctx <$> pathOf x) == Just p ]
            every = [ () | Fix (UnaryExpr C.UopAddress x) <- exprs, (canonical ctx <$> pathOf x) == Just p ]
        guard (length given == length every && all (\case Only _ -> True; _ -> False) given)
        return given
    -- Get the footprint of a part of the variable in a function given
    -- its address.
    through p q = footprint (fcEnv ctx) (Map.insert given (pointerTo p) (fcTypes ctx)) (reachedVar ctx) (Path given (Deref : pathSteps q))
    pointerTo p = maybe (CType "void" 1 []) (\t -> t { ctPointers = ctPointers t + 1 }) (Map.lookup (pathRoot p) (fcTypes ctx))
    given = "#given"

-- | Out-parameters for a buffer and its length are given a buffer with that
-- many elements.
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

-- | The place a pointer given to a call points to.
outTarget :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
outTarget ctx arg = case unFix arg of
    ParenExpr x              -> outTarget ctx x
    UnaryExpr C.UopAddress x -> placeOf ctx x
    _                        -> pathOf arg >>= \p -> placeName ctx p { pathSteps = pathSteps p ++ [Deref] }

-- | An integer variable that may be anything: what its type holds.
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

-- | A pointer variable given a value: into the same buffer if it's a place
-- in one, else at a new origin with what's known of its size.
assignPointer :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts
assignPointer ctx p e facts0 = nonNullGiven ctx p e facts0 $ case cursorOf ctx facts e of
    _ | maybe False (\t -> seenAnew ctx t e) (Map.lookup p (fcTypes ctx)) -> forgetVar p facts
    Just (o, off, base) -> setPointer p o off base facts
    Nothing -> case sizeOf ctx facts e of
        Just sz -> setNewPointer p (newOrigin p e) sz facts
        Nothing -> forgetVar p facts
  where
    facts = forgetInt (nullVar p) facts0

-- | A pointer variable given what a call returns that's made sure of its
-- arguments where it isn't nullptr ('envNonNull'): 'nullVar' says whether
-- it's nullptr, and each argument that's a variable plus a constant is in
-- its range unless it is, as long as the variable is what it was. Every
-- function a call through a pointer may be to must say so.
nonNullGiven :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
nonNullGiven ctx p e before after = case unParen e of
    Fix (CastExpr _ x) -> nonNullGiven ctx p x before after
    Fix (FunctionCall fe args)
        | gs@(_ : _) <- calleesOf ctx fe
        , Just (sig : _) <- traverse (`Map.lookup` envFunctions env) gs ->
            let z = nullVar p
                ranges = maybe Map.empty (foldl1 (Map.intersectionWith hull)) (traverse (`Map.lookup` envNonNull env) gs)
                -- What every function it may call made sure of, each sum
                -- at least the least of what they say.
                sums = Map.toList $ foldl1 (Map.intersectionWith min)
                    [ Map.fromListWith max (Map.findWithDefault [] g (envMadeSums env)) | g <- gs ]
                -- Each holds unless it's nullptr: s - b + m * z >= 0, with
                -- m what it can be short by at most.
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

-- | A sum of what a call is given ('envMadeSums'), in the caller's terms
-- where they're the same after the call as what the function was given:
-- an integer argument of variables the call can't change, or what fields
-- and pointers lead to from such a variable.
madeSum :: FunctionCtx Text -> C.Node (Lexeme Text) -> Signature -> [C.Node (Lexeme Text)] -> Facts -> Map ParamPlace Integer -> Maybe Lin
madeSum ctx fe sig args fs g = foldl' linPlus (linConstant 0) <$> traverse (madeTerm ctx untouched sig args fs) (Map.toList g)
  where
    changed = changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
    untouched w = if Map.member w (fcTypes ctx) then unchangeable ctx w else w `notElem` changed

-- | One place of such a sum, so many times over.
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
            -- What's at a local's address is the local.
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) | Deref : rest <- steps -> do
                steps' <- argSteps fixedArg rest
                linVar <$> placeName ctx (Path v steps')
            _ -> Nothing
  where
    env = fcEnv ctx
    fixedArg j = case drop j args of
        Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
        _                                                -> Nothing

-- | What all of a local array's elements are between.
elementVar :: Text -> Text
elementVar a = a <> "[*]"

-- | Local arrays of numbers, of one dimension, whose elements are only read
-- and given with @=@, and never their address: what they hold is what they
-- were given. An array without an initialiser, or of a length only known at
-- run time, holds nothing until a store: a read is taken to come after a
-- store. One that's given what's read of one given
-- what's read of it, maybe through others, isn't: what it holds wouldn't
-- settle without widening.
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

-- | What a statement gives a local array's elements, on top of what they
-- already are: its initialiser (and 0 for those it leaves out), or what's
-- stored.
elementsGiven :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts -> Facts
elementsGiven ctx before stmt after
    | Set.null (fcElements ctx) = after
    | otherwise = case (unFix stmt, after) of
        (_, Unreached) -> Unreached
        (VarDeclStmt (Fix (VarDecl _ (L _ _ a) _)) (Just (Fix (InitialiserList es))), _) | Set.member a (fcElements ctx) ->
            setRange (elementVar a) (foldl' hull (exactly 0) (map (given a) es)) after
        _ -> foldl' store after
            [ (a, given a rhs)
            | Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ a))) _)) C.AopEq rhs) <- concatMap subnodes (statementExprs stmt)
            , Set.member a (fcElements ctx) ]
  where
    -- The first store to an array that had nothing is all it holds.
    store fs (a, r) = case fs of
        Facts{fInts = is} -> setRange (elementVar a) (maybe r (hull r) (Map.lookup (elementVar a) is)) fs
        _ -> fs
    -- The value stored, converted to the type of the elements.
    given a e = ivRange (convertValue ctx before (Map.lookup a (fcTypes ctx) >>= \t -> integerType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) t))) (intValue ctx before e))

-- | After a join, a local array given something on one side only holds the
-- values from that side: the other side stored nothing ('elementsIn').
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

-- | What local arrays' elements are isn't widened: it's what they're given,
-- which is.
keepElements :: FunctionCtx Text -> Facts -> Facts -> Facts
keepElements ctx new widened = case (new, widened) of
    (Facts{fInts = is}, Facts{}) ->
        foldl' (\fs a -> maybe fs (\r -> setRange (elementVar a) r fs) (Map.lookup (elementVar a) is)) widened (Set.toList (fcElements ctx))
    _ -> widened

-- | A division of a sum of at least 0 by a number of at least 1, as a
-- variable q with k * q <= a <= k * q + k - 1: the variable, what it's of,
-- and the number. 'divided' says it of each of a function's divisions
-- after every statement, where it doesn't still hold; a division is that
-- variable only while both sums are there as they were said.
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

-- | The two sums a division's variable is said with.
divisionSums :: Text -> Lin -> Integer -> [Lin]
divisionSums q la k = [la `linMinus` linScale k (linVar q), linScale k (linVar q) `linPlus` linConstant (k - 1) `linMinus` la]

division :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Integer)
division _ Unreached _ = Nothing
division ctx facts e = do
    d@(q, la, k) <- divisionOf ctx facts e
    d <$ guard (all (\(Lin vars c) -> maybe False (>= negate c) (Map.lookup vars (fIneqs facts))) (divisionSums q la k))

-- | What each of a function's divisions is, said again where it doesn't
-- still hold ('divisionOf').
divided :: FunctionCtx Text -> Facts -> Facts
divided ctx facts0 = foldl' one facts0 (fcDivisions ctx)
  where
    one Unreached _ = Unreached
    one facts e = case (division ctx facts e, divisionOf ctx facts e) of
        (Just _, _) -> facts
        (Nothing, Just (q, la, k)) ->
            let r = rangeArith C.BopDiv (rangeOfLin facts la) (exactly k)
            in foldl' (flip addIneq) (setRange q r (forgetVar q facts)) (divisionSums q la k)
        (Nothing, Nothing) -> facts

-- | An origin for a buffer a pointer is given at a place in the code.
newOrigin :: Text -> C.Node (Lexeme Text) -> Text
newOrigin p e = p <> "#" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn e)

-- | An integer variable given a value: what's known of the value holds only
-- if the variable's type keeps it, else the sums it's at most do
-- ('upperForms').
setInt :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
setInt ctx v ty e facts = case unParen e of
    -- What it's worked out as, and what's known of what it returns.
    -- A call that's a choice of two is what's known of the call, with how
    -- far each side puts it from what it's of and what that's known
    -- against.
    e' | Just (Fix (TernaryExpr c a b)) <- unParen <$> inlinedCall ctx e', all changesNothing [c, a, b] ->
        fromSides v (related [c, a, b]) (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts)) plain
    -- A choice of two is each where its condition says, then both.
    Fix (TernaryExpr c a b) | all changesNothing [c, a, b], isNothing (formOf ctx facts e) ->
        choice ctx v (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts))
    _ -> plain
  where
    plain = strung (named (countedBuffers ctx v ty e (returned (unlessNone ctx v ty e facts (givenNone ctx v ty e facts (setIntValue ctx v ty e facts))))))
    -- A variable given the length of the string a pointer points to, or
    -- that plus a number: the string has that many characters and its
    -- terminator from there on, so the pointer has at least as many
    -- elements left. Only where the size is the pointer's own unknown:
    -- a size that's a number or another variable is the least the buffer
    -- has, and the string may be longer.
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
    -- A truth value given a comparison of sums: where it's 1 the comparison
    -- holds, and where it's 0 it doesn't, as far as the sums' bounds let
    -- that be said as sums (each so much off where it isn't the case).
    named fs = case (unFix (unParen e), fs) of
        (BinaryExpr a op b, Facts{})
            | resolveType (fcEnv ctx) ty == CType "bool" 0 []
            , Just cmp <- comparison op
            , cmp `notElem` [CEq, CNe]
            , Just la <- formOf ctx facts a
            , Just lb <- formOf ctx facts b
            , not (linMentions v la || linMentions v lb) ->
                let d = la `linMinus` lb
                    -- At least 0 where it compares so.
                    holdsWhere k = case k of
                        CLt -> linConstant (-1) `linMinus` d
                        CLe -> linScale (-1) d
                        CGt -> d `linMinus` linConstant 1
                        _   -> d
                    -- So much more, where the truth value is the other one.
                    offBy l = max 0 . negate <$> lowerLin (typedFacts ctx facts l) l
                    yes = holdsWhere cmp
                    no = holdsWhere (negateCmp cmp)
                    withYes gs = maybe gs (\m -> addIneq (yes `linPlus` linConstant m `linMinus` linScale m (linVar v)) gs) (offBy yes)
                    withNo gs = maybe gs (\m -> addIneq (no `linPlus` linScale m (linVar v)) gs) (offBy no)
                in withNo (withYes fs)
        _ -> fs
    -- The variables in some expressions, and those the facts know them
    -- against.
    related es = case facts of
        Facts{} ->
            let vs = Set.fromList [ w | x <- es, Fix (VarExpr (L _ _ w)) <- subnodes x ]
            in Set.toList (vs <> Set.fromList [ w | g <- Map.keys (fIneqs facts), any (`Map.member` g) vs, w <- Map.keys g ])
        Unreached -> []
    returned fs = foldl' (\gs u -> addIneq (u `linMinus` linVar v) gs) fs
        [ u | (u, rt) <- placesReturnedAtMost ctx e, rt == integerType (fcEnv ctx) ty, isJust rt ]

-- | A call of a function that only returns an expression of its
-- parameters ('envReturnsExpr'), as that expression of what it's given:
-- where what it's given changes nothing and is of its parameters' types. An
-- argument of another integer type goes in converted to the type of the
-- parameter, like the call converts it.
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
    -- What changes nothing, but for calls of functions like this one.
    pureArg a = changesNothing a || case unParen a of
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) as) -> Map.notMember g (fcTypes ctx) && Map.member g (envReturnsExpr env) && all pureArg as
        _ -> False
    -- An argument of the parameter's type, or of an integer type that
    -- holds the same numbers.
    fits t a = case (integerType env t, argInt a) of
        (Just i, _) | Just r <- number a -> r `within` itCanHold i
        (Just i, Just j) -> itRank i == itRank j && itSigned i == itSigned j
        _                -> (resolveType env <$> exprType ctx a) == Just t
    -- A number as written, of literals and named constants.
    number a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> exactly <$> parseIntLiteral n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> mfilter (\r -> isJust (rLow r) && rLow r == rHigh r) (Map.lookup v (envConstants env))
        _                                     -> Nothing
    argInt a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> literalType n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> Map.lookup v (envConstTypes env)
        _                                     -> exprType ctx a >>= integerType env
    -- A variable needs no brackets, and is a path as it is.
    bracketed a@(Fix VarExpr{}) = a
    bracketed a                 = Fix (ParenExpr a)
inlinedCall _ _ = Nothing

-- | What's known of a variable given one of two, put in what's known
-- otherwise: its bounds either side, and how far it is from each of some
-- variables (and those either side knows it against), where both know.
fromSides :: Text -> [Text] -> Facts -> Facts -> Facts -> Facts
fromSides v ws a b base = case ([ s | s@Facts{} <- [a, b] ], base) of
    ([], _) -> Unreached
    (sides, Facts{}) ->
        let r = foldr1 hull [ Map.findWithDefault unknownRange v (fInts s) | s <- sides ]
            against fs = [ w | g <- Map.keys (fIneqs fs), Map.member v g, w <- Map.keys g ]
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

-- | Both of what a variable may have been given: also how far it is from
-- each variable either side knows it against, where both sides know that.
choice :: FunctionCtx Text -> Text -> Facts -> Facts -> Facts
choice ctx v a b = case joinFacts (sizeHints ctx) a b of
    joined@Facts{} | Facts{} <- a, Facts{} <- b ->
        let against fs = [ w | g <- Map.keys (fIneqs fs), Map.member v g, w <- Map.keys g, w /= v ]
                ++ [ w | (u, (w, _)) <- Map.toList (fLinear fs), u == v ] ++ [ u | (u, (w, _)) <- Map.toList (fLinear fs), w == v ]
            apart = Map.fromList
                [ (g, min x y)
                | w <- nubOrd (against a ++ against b)
                , g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]]
                , Map.notMember g (fIneqs joined)
                , Just x <- [lowerLin a (Lin g 0)]
                , Just y <- [lowerLinUpTo b x (Lin g 0)]
                ]
        in addSums apart joined
    joined -> joined

-- | A variable given what a call returns, of the type it returns, that
-- buffers it puts in places it's given have at least as many elements as
-- ('envCounted'): each has as many as the variable says, which holds
-- where the call returned 0 or less too, as no buffer has fewer. A pair's
-- buffer has what its length says instead.
countedBuffers :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
countedBuffers ctx v ty e facts = case unParen e of
    Fix (FunctionCall fe args) ->
        foldl' give facts (countedBy ctx (\t -> isJust t && t == integerType (fcEnv ctx) ty) fe args)
    _ -> facts
  where
    give fs name
        | isPairMember ctx name = fs
        | otherwise             = setNewPointer name (newOrigin name e) (Size (linVar v)) fs

-- | The places a call puts buffers in that have at least as many elements
-- as it returns ('envCounted'), in the caller's terms, where each function
-- it may call returns a type that's right.
countedBy :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Text]
countedBy ctx right fe args = mapMaybe (argPlace ctx args) (countedPlaces ctx right fe)

-- | The same, as the places of the parameters of every function the call
-- may call.
countedPlaces :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [ParamPlace]
countedPlaces ctx right fe = case calleesOf ctx fe of
    gs@(_ : _)
        | Just sigs <- traverse (`Map.lookup` envFunctions env) gs
        , all (right . integerType env . sigReturn) sigs ->
            foldl1 intersect [ Map.findWithDefault [] g (envCounted env) | g <- gs ]
    _ -> []
  where
    env = fcEnv ctx

-- | The functions a call may call: the one it names, or what a pointer it's
-- made through may be to ('targetsOf').
calleesOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
calleesOf ctx fe = case fe of
    Fix (VarExpr (L _ _ name)) | not (Map.member name (fcTypes ctx)) -> [name]
    _ -> maybe [] (targetsOf (fcSummaries ctx) . ctName . resolveType (fcEnv ctx)) (exprType ctx fe)

-- | Sums of places given to a call (or to each of a choice of calls) that
-- what it returns is at most ('envAtMostPlaces'), as they are once it has
-- returned, whether it changed them or not; with the type it returns.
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

-- | An unsigned variable given the most its type holds, which stands for
-- none, has its 'noneVar' 1; one that had one, given less, has it 0, and
-- given what may be either, may be either.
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

-- | Variables a function compares with a constant by @==@ or @!=@.
comparedWithConstants :: C.Node (Lexeme Text) -> Set.Set Text
comparedWithConstants body = Set.fromList
    [ v
    | Fix (BinaryExpr a op b) <- subnodes body
    , op `elem` [C.BopEq, C.BopNe]
    , (Fix (VarExpr (L _ _ v)), Fix LiteralExpr{}) <- [(a, b), (b, a)]
    ]

-- | A variable given what a call returns that's at most sums of what it's
-- given unless it's a number for none ('envAtMostUnless'): z, 1 where the
-- variable is that number, else 0, has v >= k * z, v <= k - 1 + z, and
-- v <= u + (k + 1) * z for each sum u of at least -1. Where v is found not
-- to be k, z is 0, and v is at most each sum. What v changes to moves or
-- drops these with it.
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
                   , maybe False (>= -1) (lowerLin before (u `linPlus` linConstant d))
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
        -- The places it's the same as keep their bounds where it's linked.
        Just l | not (linMentions v l) ->
            let known = foldl' (\acc w -> if Map.member w (fcPaths ctx) then withRange ctx w acc else acc) facts (Map.keys (linVars l))
                fs = setIntLin v l known
            in setRange v (intersectRange r (placeRange ctx v fs)) fs
        -- A sum that may have wrapped round once: it, or it less the type's
        -- size, which a check against what it's of can tell apart.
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

-- | The assignments in a statement, in order.
assignments :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
assignments ctx facts0 stmt = foldl' apply facts0 (collect stmt)
  where
    collect (Fix node) = case node of
        AssignExpr lhs op rhs -> collect rhs ++ [Left (lhs, op, rhs)]
        UnaryExpr C.UopIncr x -> collect x ++ [Right (x, 1)]
        UnaryExpr C.UopDecr x -> collect x ++ [Right (x, -1)]
        -- Statements inside are their own CFG nodes.
        IfStmt c _ _          -> collect c
        WhileStmt c _         -> collect c
        DoWhileStmt _ c       -> collect c
        ForStmt i _ _ _       -> collect i
        SwitchStmt c _        -> collect c
        CompoundStmt _        -> []
        _                     -> concatMap collect (toList node)
    typeOfVar = typeOfPlace ctx
    apply before = \case
        Left (lhs, op, rhs) -> case placeOf ctx lhs of
            Nothing -> unknownStore lhs before
            Just v -> let facts = beforeStore v before in case (typeOfVar v, op) of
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
                    | isPointerType ty -> forgetVar v facts
                    | Just l <- formOf ctx facts rhs, not (linMentions v l) ->
                        moveIntFitting v ty (ivType (intValue ctx facts rhs)) (linScale (-1) l) facts
                    | otherwise -> fromItself v ty (Fix (BinaryExpr (var v) C.BopMinus rhs)) facts (forgetVar v facts)
                _ -> forgetVar v facts
        Right (x, k) -> case placeOf ctx x of
            Nothing -> unknownStore x before
            Just v -> let facts = beforeStore v before in case typeOfVar v of
                Just ty
                    | isPointerType ty -> if k > 0 then movePointer v (Just (linConstant k)) (exactly k) facts else forgetVar v facts
                    | otherwise        -> moveIntFitting v ty (Just intType) (linConstant k) facts
                Nothing -> forgetVar v facts
    -- A variable given what's worked out from itself is in the bounds that
    -- has where it's worked out. It also keeps the sums the value is
    -- bounded by that don't include the variable: after @n += f(m - n)@,
    -- where @f@ returns at most its argument, @n@ is at most @m@.
    fromItself v ty e before after
        | v `elem` [ w | Fix (VarExpr (L _ _ w)) <- subnodes e ], Just t <- integerType (fcEnv ctx) ty =
            let iv = convertValue ctx before (Just t) (intValue ctx before e)
                inRange = setRange v (intersectRange (ivRange iv) (Map.findWithDefault (itCanHold t) v (intsOf after))) after
            in foldl' (flip addIneq) inRange
                ([ u `linMinus` linVar v | u <- ivAtMost iv, not (linMentions v u) ]
                 ++ [ linVar v `linMinus` l | l <- ivAtLeast iv, not (linMentions v l) ])
        | otherwise = after
    -- v = v + e and v = v - e are v += e and v -= e: C works both out in the
    -- same type and converts back the same way.
    selfMove fs v (Fix (ParenExpr e)) = selfMove fs v e
    selfMove fs v (Fix (BinaryExpr a op b))
        | placeOf ctx a == Just v, op == C.BopPlus, keeps b  = Just (C.AopPlus, b)
        | placeOf ctx a == Just v, op == C.BopMinus, keeps b = Just (C.AopMinus, b)
        | placeOf ctx b == Just v, op == C.BopPlus, keeps a  = Just (C.AopPlus, a)
      where keeps e = maybe False (not . linMentions v) (formOf ctx fs e)
    selfMove _ _ _ = Nothing
    -- A variable given a value moves the paths from it. A path given one
    -- may be what others with its last step are, but for those in another
    -- variable when both are in their variables' own memory, and moves the
    -- paths from it; a pair in another stays as it is, and is checked where
    -- it is.
    beforeStore v fs = case Map.lookup v (fcPaths ctx) of
        Nothing -> forgetPaths ctx (pathsWith ctx v) fs
        Just info ->
            let p = piPath info
                lastStep = take 1 (reverse (pathSteps p))
                apart q = pathRoot q /= pathRoot p && inOwnMemory ctx p && inOwnMemory ctx q
                aliases = [ i | (n, i) <- Map.toList (fcPaths ctx), n /= v
                              , take 1 (reverse (pathSteps (piPath i))) == lastStep, piType i == piType info
                              , not (apart (piPath i)) ]
                from q = [ n | (n, i) <- Map.toList (fcPaths ctx), piPath i `isPartOf` piPath q, n /= pathName (piPath q) ]
            in forgetPaths ctx (concatMap from (info : aliases))
                (forgetPlaces [ n | i <- aliases, let n = pathName (piPath i), not (isPairMember ctx n) ] fs)
    -- A store through a pointer may change any path of its type, but not a
    -- pair: only a path, or what its address was given to, changes those.
    -- One in a variable's own memory changes only paths in that variable.
    unknownStore lhs fs =
        let t = resolveType (fcEnv ctx) <$> exprType ctx lhs
            inside = [ pathRoot q | Just q <- [pathOf lhs], inOwnMemory ctx q ]
            mayBe i = fromMaybe True ((==) <$> t <*> piType i) && all (== pathRoot (piPath i)) inside
        in forgetPlaces [ n | (n, i) <- Map.toList (fcPaths ctx), mayBe i, not (isPairMember ctx n) ] fs
    -- A pointer moved forward within its buffer: by a sum, its offset moves;
    -- by an amount of which only the bounds are known, it starts again at a
    -- new origin with what's left.
    movePointer p mForm r fs = case Map.lookup p (pointersOf fs) of
        Nothing
            | Just sz <- typeOfVar p >>= arrayElements ->
                movePointer p mForm r (setNewPointer p (arrayOrigin p) sz fs)
            | otherwise -> forgetVar p fs
        Just _ -> case mForm of
            Just l | not (linMentions (offsetVar p) l), let fs' = ranged l fs, maybe False (>= 0) (rLow (rangeOfLin fs' l)) ->
                moveInt (offsetVar p) l fs'
            _ -> case sizeOf ctx fs (var p) >>= advance r of
                Just sz -> setNewPointer p (p <> "#moved") sz fs
                Nothing -> forgetVar p fs
    -- Moved past what its type holds, a variable wraps: nothing is known,
    -- but that an unsigned one moved up by a number is at most what it was
    -- (named for it, with all that's known of it) and that number. As
    -- v - (-l), it can't have passed the end it moved away from. Signed
    -- arithmetic in the variable's own type doesn't go past it: that's
    -- undefined, and reported where it's done.
    moveIntFitting v ty other l fs0 =
        let fs = ranged l (withRange ctx v fs0)
            moved0 = moveInt v l fs
            -- What the sum is, from what's known of how they relate.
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
    -- A variable given something else, with what was known of it kept
    -- under another name: a buffer at least as long as a count stays so
    -- when the count is made no bigger than it was.
    oldOf v = v <> "#before"
    keepingOld v fs = forgetInt v (setIntLin (oldOf v) (linVar v) (forgetInt (oldOf v) fs))
    -- A variable nothing else is known of, as one given to an
    -- out-parameter, holds what its type can.
    ranged l fs = foldl' typeRange fs (Map.keys (linVars l))
    typeRange fs v = case typeOfVar v >>= integerType (fcEnv ctx) of
        Just t | Map.notMember v (intsOf fs) -> setRange v (itCanHold t) fs
        _                                    -> fs
    pointersOf Unreached = Map.empty
    pointersOf fs        = fPointers fs
    intsOf Unreached = Map.empty
    intsOf fs        = fInts fs
    var p = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))

-- | Whether arithmetic on a variable of a type and a value of another (if
-- known) is done in the variable's type, and that's signed: going past
-- what it holds is undefined.
undefinedIn :: IntType -> Maybe IntType -> Bool
undefinedIn t other = itSigned t && promote t == t && maybe False (\o -> commonType t (promote o) == t) other

-- | What a branch tells about integer variables.
narrow :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrow _ _ _ Unreached   = Unreached
narrow ctx truth e facts
    -- A comparison of constants is what it is everywhere.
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

-- | Whether each sum that may have wrapped round did, as far as what's
-- known now shows: a check against what it's of tells.
unwrapped :: Facts -> Facts
unwrapped Unreached = Unreached
unwrapped facts = foldl' settleWrap facts [ w | w <- Map.keys (fInts facts), wrapVar "" `T.isSuffixOf` w ]
  where
    settleWrap fs w = case fs of
        Unreached -> Unreached
        Facts{}   -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts fs)) (rangeOfLin fs (linVar w))) fs

-- | The caller's place a call's parameter place is ('envMadeSizes',
-- 'envKeptOnFail'): fields and pointers from a variable the call can't
-- change, or from the address of a place.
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

-- | Where a place a branch's call may change is still what it was before
-- it, until the branch says whether the call failed.
sparedMark :: Text -> Text
sparedMark n = n <> "#spared"

-- | A branch's condition that is a call, or compares what one returning an
-- integer returns with a number: the call, and whether it says the call
-- failed, each way the branch goes.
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
        -- It failed where 0 can't be what it returned.
        return (fe, f, args, \truth -> not (holds (if truth then cmp' else negateCmp cmp') c))
    _ -> Nothing
  where
    env = fcEnv ctx
    number :: C.Node (Lexeme Text) -> Maybe Integer
    number (Fix x) = case x of
        LiteralExpr C.Int (L _ _ t) -> readMaybe (T.unpack t)
        UnaryExpr C.UopMinus y      -> negate <$> number y
        _                           -> Nothing
    holds cmp c = case cmp of
        CLt -> 0 < c
        CLe -> 0 <= c
        CGt -> 0 > c
        CGe -> 0 >= c
        CEq -> 0 == c
        CNe -> 0 /= c

-- | The places a branch's condition (the CFG's statement for it) gives its
-- call, which the call leaves as they were where it fails, but for those
-- it keeps a pointer to.
keptPlaces :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
keptPlaces ctx stmt = fromMaybe [] $ do
    pls <- calledIn stmt >>= (`Map.lookup` envKeptOnFail (fcEnv ctx))
    (_, f, args, _) <- checkedCall ctx stmt
    let kept = Map.findWithDefault Set.empty f (envKeeps (fcEnv ctx))
    return (mapMaybe (argPlace ctx args) [ pl | pl@(ParamPlace k _) <- pls, Set.notMember k kept ])
  where
    -- Only what a call's name can tell, before anything else is looked at.
    calledIn (Fix e) = case e of
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Just f
        BinaryExpr a _ b                         -> calledIn a <|> calledIn b
        _                                        -> Nothing

-- | A branch after a call that spared places ('keptPlaces'): where it says
-- the call failed, they're as they were; else they're forgotten as the
-- call would have them.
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

-- | Where a condition says a call did what it was asked, the buffers it
-- made have as many elements as it says ('envMadeSizes'), what it made
-- sure of holds ('envMadeSums'), and what it stored through pointers is
-- what it says ('envMadeStores'): in the caller's terms, where the call
-- can't have changed them.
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
    -- The sums kept of the places the call changed, as tight as what it's
    -- now known to have made of them shows.
    tightened changed fs = case fs of
        Facts{} ->
            let low = lowerLin fs
            in foldl' (flip addIneq) fs
                [ Lin g (negate b')
                | (g, b) <- Map.toList (fIneqs fs)
                , any (`elem` changed) (Map.keys g)
                , Just b' <- [low (Lin g 0)]
                , b' > b ]
        Unreached -> Unreached
    -- A place the call changes, against what it was before ('beforeVar'):
    -- by so much more than its integer arguments.
    changedTo untouched sig args fs (pl, lin, lo, hi) = fromMaybe fs $ do
        name <- argPlace ctx args pl
        terms <- traverse (\(v, n) -> do
                    k <- T.stripPrefix "#" v >>= readMaybe . T.unpack
                    madeTerm ctx untouched sig args fs (ParamPlace k [], n)) (Map.toList (linVars lin))
        let d = linVar name `linMinus` linVar (beforeVar name) `linMinus` foldl' linPlus (linConstant (linConst lin)) terms
        return $ foldl' (flip addIneq) fs
            ([ d `linMinus` linConstant l | Just l <- [lo] ] ++ [ linConstant h `linMinus` d | Just h <- [hi] ])
    summed fe sig args fs (g, b) = case madeSum ctx fe sig args fs g of
        Just l  -> addIneq (l `linMinus` linConstant b) fs
        Nothing -> fs
    -- What a pointer argument points to: a variable whose address it is,
    -- or what a variable the call can't change points to.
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
                    j <- T.stripPrefix "#" p >>= readMaybe . T.unpack
                    arg <- listToMaybe (drop j args)
                    Just param <- listToMaybe (drop j (sigParams sig))
                    let iv = intValue ctx fs arg
                    guard (keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv))
                    form <- exactForm iv
                    guard (all untouched (Map.keys (linVars form)))
                    return (linScale n form)) (Map.toList (linVars l))
        let size = foldl' linPlus (linConstant (linConst l)) terms
        -- What was known of it stays, unless this is known to be no less.
        case fs of
            Facts{fPointers = ps, fInts = is}
                | Just (Pointer _ (Size known)) <- Map.lookup name ps
                , Map.lookup (offsetVar name) is == Just (exactly 0)
                , not (maybe False (>= 0) (lowerLin fs (size `linMinus` known))) -> Nothing
            _ -> return (setNewPointer name (newOrigin name fe) (Size size) fs)

narrowed :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrowed _ _ _ Unreached = Unreached
narrowed ctx truth (Fix node) facts = case node of
    ParenExpr e -> narrow ctx truth e facts
    UnaryExpr C.UopNot e -> narrow ctx (not truth) e facts
    BinaryExpr a C.BopAnd b
        -- Numbers something isn't: each may only leave out an end once
        -- another has (@x != -1 && x != -2@ where x is at least -2), so
        -- round until nothing changes.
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
    -- A buffer that's nullptr has no elements, and so a length kept with
    -- it says it has none.
    BinaryExpr a op b
        | op `elem` [C.BopEq, C.BopNe], isNullptr b -> nullAs (truth == (op == C.BopEq)) a
        | op `elem` [C.BopEq, C.BopNe], isNullptr a -> nullAs (truth == (op == C.BopEq)) b
    -- Both sides are compared in their common type: what's known of them
    -- says something only if neither changes on the way, or, for equal
    -- ones, if they can't be all the type's numbers apart.
    BinaryExpr a op b
        | Just op' <- comparison op
        , let op'' = if truth then op' else negateCmp op'
        , let ia = intValue ctx facts a
        , let ib = intValue ctx facts b
        , let t = commonType <$> ivType ia <*> ivType ib
        , all (\iv -> keepsValue (ivType iv) t (ivRange iv)) [ia, ib] || op'' == CEq && closer t [ia, ib] ->
        let -- A variable on one side gets bounds (and so do those made from
            -- it); the whole comparison is kept as a sum too.
            withBounds = case (exactForm ia >>= single, exactForm ib >>= single) of
                (Just (v, k), _) -> boundWithRelated v (shiftRange (negate k) (ivRange ib)) op'' facts
                (_, Just (v, k)) -> boundWithRelated v (shiftRange (negate k) (ivRange ia)) (flipCmp op'') facts
                _                -> facts
        in case (exactForm ia, exactForm ib) of
            (Just fa, Just fb) -> equated op'' fa fb (none op'' fa fb (foldl' (flip addIneq) withBounds (compared op'' (fa `linMinus` fb) ++ unequal op'' (fa `linMinus` fb))))
            _                  -> withBounds
    -- What a function has made sure of where it returns true holds of what
    -- it was given.
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | truth, Just checked <- Map.lookup f (envTrue (fcEnv ctx)), Just sig <- Map.lookup f (envFunctions (fcEnv ctx)) ->
            foldl' (given sig args) facts (Map.toList checked)
    _ | maybe False isPointerType (exprType ctx (Fix node)) -> nullAs (not truth) (Fix node)
    -- A number as a condition: whether it isn't 0. Fields count too.
    _ | isJust (readPathOf (Fix node)), isJust (exprType ctx (Fix node) >>= integerType (fcEnv ctx)) ->
        narrow ctx truth (Fix (BinaryExpr (Fix node) C.BopNe (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.IdVar "0"))))) facts
    _ -> facts
  where
    -- Only a buffer still as it was given with its length (a parameter, a
    -- field): nullptr from an allocation says nothing of the size asked for.
    nullAs isNull p = marked isNull p (lengthless isNull p)
    -- A pointer given what a call returns is or isn't nullptr: what the
    -- call made sure of where it isn't holds, or doesn't ('nonNullGiven').
    marked isNull p fs = case (placeOf ctx p, fs) of
        (Just v, Facts{fInts = is, fIneqs = ineqs}) | Map.member (nullVar v) is ->
            let z = nullVar v
                fs' = setRange z (exactly (if isNull then 1 else 0)) fs
                related = nub [ w | g <- Map.keys ineqs, Map.member z g, w <- Map.keys g, w /= z ]
            in foldl' (\acc w -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts acc)) (rangeOfLin acc (linVar w))) acc) fs' related
        _ -> fs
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
    -- Numbers converted to a type of w bits are equal there only if they
    -- were, when they're less than 2^w apart.
    closer t ivs =
        let ranges = [ maybe id (intersectRange . itCanHold) (ivType iv) (ivRange iv) | iv <- ivs ]
        in case (traverse rLow ranges, traverse rHigh ranges) of
            (Just los, Just his) -> maximum his - minimum los < 2 ^ fewestBits t
            _                    -> False
    -- An argument that's a variable plus a constant, unchanged by the
    -- conversion to its parameter's type, is so much less than the range.
    given sig args fs (k, r)
        | Just arg <- lookup k (zip [0 ..] args)
        , Just (Just param) <- lookup k (zip [0 ..] (sigParams sig))
        , let iv = intValue ctx fs arg
        , keepsValue (ivType iv) (integerType (fcEnv ctx) (paramType param)) (ivRange iv)
        , Just (v, c) <- exactForm iv >>= single
        = boundWithRelated v (shiftRange (negate c) r) CEq fs
        | otherwise = fs
    -- A variable plus a constant.
    single (Lin vars c) = case Map.toList vars of
        [(v, 1)] -> Just (v, c)
        _        -> Nothing
    shiftRange k (Range lo hi) = Range ((+ k) <$> lo) ((+ k) <$> hi)
    -- Two variables found equal, each with a constant.
    equated cmp (Lin va ca) (Lin vb cb) fs
        | cmp == CEq, [(v, 1)] <- Map.toList va, [(w, 1)] <- Map.toList vb, v /= w = equate v w (cb - ca) fs
    equated _ _ _ fs = fs
    -- A variable found to be the number for none or not ('unlessNone').
    none cmp fa fb fs
        | cmp `elem` [CEq, CNe]
        , Just (v, k) <- case (Map.toList (linVars fa), Map.toList (linVars fb)) of
            ([(x, 1)], []) | linConst fa == 0 -> Just (x, linConst fb)
            ([], [(x, 1)]) | linConst fb == 0 -> Just (x, linConst fa)
            _                                 -> Nothing
        , let z = noneVar v k
        , Facts{fIneqs = ineqs} <- fs
        , Map.lookup (Map.fromList [(v, 1), (z, negate k)]) ineqs == Just 0 =
            settle z (if cmp == CEq then 1 else 0) fs
        | otherwise = fs
    -- A sum known to be at least 0, or at most, and not 0, is past it.
    unequal cmp f
        | cmp /= CNe = []
        | lowerLin facts f == Just 0 = [f `linMinus` linConstant 1]
        | upperLin facts f == Just 0 = [linScale (-1) f `linMinus` linConstant 1]
        | otherwise = []
    -- What f `cmp` 0 says, as sums at least 0.
    compared cmp f = case cmp of
        CGe -> [f]
        CGt -> [f `linMinus` linConstant 1]
        CLe -> [linScale (-1) f]
        CLt -> [linScale (-1) f `linMinus` linConstant 1]
        CEq -> [f, linScale (-1) f]
        CNe -> []
    -- A bound on v is one on the variable it is made from (v = root + c),
    -- and on everything else made from that (u = root + d, so u = v - c + d).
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
            -- Not one value: not it at either end.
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

-- | A call whose argument can't be shown to be big enough.
data Failure = Failure
    { flLoc         :: Maybe (Lexeme Text)
    , flKind        :: FailureKind
    , flKnown       :: Maybe Integer
    , flRequirement :: Maybe (Text, Integer)
      -- ^ The variable whose lower bound it depends on, and the least that
      -- variable would need to be.
    , flDeficit     :: Maybe (Lin, Lin)
      -- ^ The buffer's size and what it needs, as sums: what a function needs
      -- of a buffer it's given, if the size is the buffer's ('sizeName').
    }

-- | What an argument can't be shown to be.
data FailureKind
    = TooShort Text Int Integer
      -- ^ An argument (from 1) with at least so many elements
      -- ('ArgumentTooShort').
    | TooSmall Text Int Integer
      -- ^ An integer argument at least so big ('ArgumentTooSmall').
    | TooBig Text Int Integer
      -- ^ An integer argument at most so big ('ArgumentTooBig').
    | PointsTooHigh Text Int Integer
      -- ^ An argument pointing to an integer at most so big
      -- ('PointeeTooBig').
    | Unbalanced Text [(Integer, Int)] Integer
      -- ^ Integer arguments (from 1) so many times each, and a number, that
      -- make at least 0 ('ArgumentsUnbalanced').
    | ShorterThanLength Text Int Int (Maybe Integer)
      -- ^ An argument with the elements the length argument says, which
      -- can be up to so many ('ArgumentShorterThanLength').
    | ShorterThanNeeded Text Int (Maybe Integer)
      -- ^ An argument with as many elements as the function needs, which
      -- can be up to so many ('ArgumentShorterThanNeeded').
    | PairShorterThanLength Pair (Maybe Integer)
      -- ^ A buffer with the elements its length says, which can be up to
      -- so many ('BufferShorterThanLength').
    | CountOverCapacity Text Text
      -- ^ A count and the capacity it must be at most ('CountAboveCapacity').
    | AssertFails Text
      -- ^ A comparison an assert says holds ('AssertMayFail').
    | PreconditionFails Text Text
      -- ^ A comparison an assert a function starts with says holds, with
      -- the arguments of a call put in ('PreconditionMayFail').
    | ToUnsigned Text Text Range
      -- ^ A signed number converted to an unsigned type, as written, the
      -- type, and what it can be ('NegativeToUnsigned').
    | ToSigned Text Text Range
      -- ^ An unsigned number converted to a signed type, as written, the
      -- type, and what it can be ('TooBigForSigned').
    | OutOfBounds Text Text Range
      -- ^ An index into an array or through a pointer, as written, and what
      -- it can be ('IndexOutOfBounds').
    | MovedPast Text Text Range
      -- ^ A pointer moved forward, and by what, as written, and what that
      -- can be ('PointerPastEnd').
    | Overflows (Maybe Integer) (Maybe Integer) Integer Integer
      -- ^ Signed arithmetic the numbers of which can be more than its type
      -- holds ('SignedOverflow').
    | HeldOutOfBounds Text Text Text Range
      -- ^ A number put in a lookup table, the table and the buffer it holds
      -- indices into, as written, and what the number can be
      -- ('HeldIndexOutOfBounds').
    | HeldUnfollowed Text Text Text
      -- ^ What a lookup table was given to, the table and the buffer
      -- ('HeldNotFollowed').
    | HeldShrinks Text Text Text
      -- ^ A buffer's length, a lookup table holding indices into it, and
      -- the buffer ('HeldBufferShrinks').

failureError :: FilePath -> Failure -> ErrorInfo p
failureError file fl =
    ErrorInfo (flLoc fl) [InFile file] err []
  where
    err = case flKind fl of
        TooShort f i needed            -> ArgumentTooShort f i needed (flKnown fl)
        TooSmall f i needed            -> ArgumentTooSmall f i needed (flKnown fl)
        TooBig f i most                -> ArgumentTooBig f i most (flKnown fl)
        PointsTooHigh f i most         -> PointeeTooBig f i most (flKnown fl)
        Unbalanced f terms c           -> ArgumentsUnbalanced f terms c (flKnown fl)
        ShorterThanLength f i j most   -> ArgumentShorterThanLength f i j (flKnown fl) most
        ShorterThanNeeded f i most     -> ArgumentShorterThanNeeded f i (flKnown fl) most
        PairShorterThanLength pr most  -> BufferShorterThanLength (prBuffer pr) (prLength pr) (flKnown fl) most
        CountOverCapacity c capacity   -> CountAboveCapacity c capacity
        HeldOutOfBounds v t b r        -> HeldIndexOutOfBounds v t b (rLow r) (rHigh r)
        HeldUnfollowed f t b           -> HeldNotFollowed f t b
        HeldShrinks l t b              -> HeldBufferShrinks l t b
        Overflows lo hi least most     -> SignedOverflow lo hi least most
        AssertFails cond               -> AssertMayFail cond
        PreconditionFails f cond       -> PreconditionMayFail f cond
        OutOfBounds arr ix r           -> IndexOutOfBounds arr ix (flKnown fl) (rLow r) (rHigh r)
        MovedPast ptr by r             -> PointerPastEnd ptr by (flKnown fl) (rLow r) (rHigh r)
        ToUnsigned what ty r           -> NegativeToUnsigned what ty (rLow r)
        ToSigned what ty r             -> TooBigForSigned what ty (rHigh r)

-- | The calls in a statement whose arguments can't be shown to be big enough.
checkStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
checkStmt _ Unreached _ = []
checkStmt _ _ (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ assume))) _))))
    -- The condition is checked where it's evaluated, not in each branch.
    | "__tokstyle_assume_" `T.isPrefixOf` assume = []
checkStmt ctx facts stmt =
    assertFailures ctx facts stmt
    ++ heldFailures ctx facts stmt
    ++ concat [ callFailures ctx fs call | (fs, call) <- callsWithFacts ctx facts stmt ]
    ++ concat [ indexFailures ctx fs a i addr | (fs, addr, Fix (ArrayAccess a i)) <- evaluated ]
    -- A pointer moved forward is where an element is, as with @&a[i]@:
    -- in its buffer, or just past its end.
    ++ concat [ map moved (indexFailures ctx fs p i True)
              | (fs, _, Fix (BinaryExpr a C.BopPlus b)) <- evaluated
              , (p, i) <- [ (a, b) | pointerSide ctx fs a ] ++ [ (b, a) | not (pointerSide ctx fs a), pointerSide ctx fs b ] ]
    ++ concat [ conversionFailures ctx fs (typeOfDecl ty) (showNodePlain ty) e | (fs, _, Fix (CastExpr ty e)) <- evaluated, not (modularDifference ctx (typeOfDecl ty) e) ]
    -- Conversions without a cast: what's assigned, given for a parameter,
    -- returned, or a variable starts as.
    ++ concat [ conversionFailures ctx fs t (ctName t) rhs | (fs, _, Fix (AssignExpr lhs C.AopEq rhs)) <- evaluated, Just t <- [exprType ctx lhs] ]
    ++ concat [ conversionFailures ctx fs (paramType param) (ctName (paramType param)) arg
              | (fs, _, Fix (FunctionCall f args)) <- evaluated
              , Just (_, sig) <- [signatureOf ctx f]
              , (Just param, arg) <- zip (sigParams sig) args ]
    ++ case unFix stmt of
        Return (Just e) | Just (L _ _ name) <- fcLoc ctx, Just sig <- Map.lookup name (envFunctions (fcEnv ctx)) ->
            conversionFailures ctx facts (sigReturn sig) (ctName (sigReturn sig)) e
        VarDeclStmt (Fix (VarDecl ty _ [])) (Just e) -> conversionFailures ctx facts (typeOfDecl ty) (ctName (typeOfDecl ty)) e
        _ -> []
    -- Pairs something else can see: what calls are given, what a variable
    -- pointed to before it's given something else, and everything that
    -- outlives the function where it returns.
    ++ concat [ checkPairs ctx facts (getLexeme f) prs | (f, prs) <- called ]
    ++ concat [ checkPairs ctx facts (Just l) (unseen (filter prOutlives (pairsTouching ctx (pathsWith ctx v))))
              | l@(L _ _ v) <- concatMap assigned exprs ]
    ++ case unFix stmt of
        Return mExpr -> checkPairs ctx facts ((mExpr >>= getLexeme) <|> fcLoc ctx) (unseen (filter prOutlives (fcPairs ctx)))
        _            -> []
  where
    evaluated = evaluatedWithFacts ctx facts stmt
    exprs = statementExprs stmt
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

-- | A field of a struct with lookup tables ('envHeldIndexes'), through a
-- pointer or not: the field, and the tables.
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

-- | Another field of the same struct, the same way as a field of it is
-- written.
sibling :: C.Node (Lexeme Text) -> Text -> C.Node (Lexeme Text)
sibling n g = case unFix (unParen n) of
    PointerAccess q _ -> Fix (PointerAccess q l)
    MemberAccess q _  -> Fix (MemberAccess q l)
    _                 -> n
  where
    l = L (C.AlexPn 0 0 0) C.IdVar g

-- | A table's buffer's length, as a place, from a field of its struct.
heldLength :: FunctionCtx Text -> C.Node (Lexeme Text) -> HeldIndex -> Maybe Text
heldLength ctx n hi = placeOf ctx (sibling n (hiLength hi))

-- | A number a lookup table gave back: one of the numbers below 0 it gives
-- for none, or an index into every buffer it holds indices into. What a
-- table holds was in bounds where it was put there ('heldFailures'), and
-- those buffers don't get smaller.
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

-- | What may break a lookup table's indices: a number put in it that can't
-- be shown to be in bounds of the buffer, the table given where what it
-- holds can't be followed, and the buffer's length getting smaller.
heldFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
heldFailures ctx facts stmt =
    concat [ puts fs fe args | (fs, (fe, args)) <- callsWithFacts ctx facts stmt ]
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
       , not grows ]
  where
    evaluated = evaluatedWithFacts ctx facts stmt
    given = [ a | (_, _, Fix (FunctionCall _ args)) <- evaluated, a <- args ]
    failure loc kind = Failure loc kind Nothing Nothing Nothing
    buffer x hi = showNodePlain (sibling x (hiBuffer hi))
    -- A place given a new value, and whether it's known not to be less.
    changedLength fs (Fix n) = case n of
        AssignExpr lhs C.AopEq rhs -> Just (lhs, maybe False (\r -> maybe False (\l -> provedNonNegative fs (r `linMinus` linVar l)) (placeOf ctx lhs)) (formOf ctx fs rhs))
        AssignExpr lhs C.AopPlus rhs -> Just (lhs, maybe False (>= 0) (rLow (rangeOf ctx fs rhs)))
        AssignExpr lhs _ _ -> Just (lhs, False)
        UnaryExpr C.UopIncr x -> Just (x, True)
        UnaryExpr C.UopDecr x -> Just (x, False)
        UnaryExpr C.UopAddress x -> Just (x, False)
        _ -> Nothing
    -- A call given a table: what it puts there must be in bounds of each
    -- buffer, and a function not known to put only what it's given may put
    -- anything.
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

-- | The calls in a statement's expressions, with what's known where each
-- is made: past the left of @&&@ and @||@, and in the side of @?:@ it's in.
callsWithFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(Facts, Call)]
callsWithFacts ctx = go
  where
    go Unreached _ = []
    go facts (Fix node) = case node of
        IfStmt c _ _              -> go facts c
        WhileStmt c _             -> go facts c
        DoWhileStmt _ c           -> go facts c
        ForStmt i _ _ _           -> go facts i
        SwitchStmt c _            -> go facts c
        CompoundStmt _            -> []
        TernaryExpr c a b         -> go facts c ++ go (narrow ctx True c facts) a ++ go (narrow ctx False c facts) b
        BinaryExpr a C.BopAnd b   -> go facts a ++ go (narrow ctx True a facts) b
        BinaryExpr a C.BopOr b    -> go facts a ++ go (narrow ctx False a facts) b
        FunctionCall f args       -> (facts, (f, args)) : concatMap (go facts) (f : args)
        _                         -> concatMap (go facts) (toList node)

-- | The expressions a statement evaluates, with what's known where each
-- is, and whether it's only where something is (under @&@, so an element
-- may be one past the last). Not what @sizeof@ is of, which isn't
-- evaluated.
evaluatedWithFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(Facts, Bool, C.Node (Lexeme Text))]
evaluatedWithFacts ctx = go False
  where
    go _ Unreached _ = []
    go addr facts e@(Fix node) = case node of
        IfStmt c _ _              -> go False facts c
        WhileStmt c _             -> go False facts c
        DoWhileStmt _ c           -> go False facts c
        ForStmt i _ _ _           -> go False facts i
        SwitchStmt c _            -> go False facts c
        CompoundStmt _            -> []
        SizeofExpr _              -> []
        TernaryExpr c a b         -> here ++ go False facts c ++ go addr (narrow ctx True c facts) a ++ go addr (narrow ctx False c facts) b
        BinaryExpr a C.BopAnd b   -> here ++ go False facts a ++ go False (narrow ctx True a facts) b
        BinaryExpr a C.BopOr b    -> here ++ go False facts a ++ go False (narrow ctx False a facts) b
        UnaryExpr C.UopAddress x  -> here ++ go True facts x
        ParenExpr x               -> here ++ go addr facts x
        _                         -> here ++ concatMap (go False facts) (toList node)
      where
        here = [(facts, addr, e)]

-- | An index that can't be shown to be in bounds: at least 0, and less than
-- how many elements there are (or as many, for where one is).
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
    fits = holdsLength facts size needed (rangeArith C.BopPlus r (exactly past)) || stridesFit
    -- Where one is, so many strides on: no further than its strides.
    stridesFit = case size of
        Just (Strided s l) | addr, Just (n, _) <- stridesOf ctx facts s i -> provedNonNegative facts (l `linMinus` n)
        _ -> False
    -- A pointer parameter of unknown size, indexed below the integer
    -- parameter after it: it needs as many elements as that says. Else as
    -- many as the index (or what it's at most) says, where that's a sum
    -- of the parameters.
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
        , maybe False (>= 0) (lowerLin facts (linVar n `linPlus` rest `linMinus` need))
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

-- | A sum at least as big, of the function's parameters ('boundsIn'): the
-- one the facts show least, where they show one. A number isn't one: the
-- numbers a need may be are put in where it's passed on only if something
-- other than the types bounds them.
inArgs :: FunctionCtx Text -> Facts -> Lin -> [Lin]
inArgs ctx facts l
    | all own (Map.keys (linVars l)) = []
    | otherwise = take 1 (filter (not . Map.null . linVars) (boundsIn own facts (throughParams ctx facts l)))
  where
    own = (`elem` fcArgs ctx)

-- | What a variable is known to be, where that's a sum of the function's
-- parameters.
paramsSum :: FunctionCtx Text -> Facts -> Text -> Maybe Lin
paramsSum _ Unreached _ = Nothing
paramsSum ctx facts v = mfilter (all (`elem` fcArgs ctx) . Map.keys . linVars) (Map.lookup v (fDefs facts))

-- | A sum with each variable known to be a sum of the function's
-- parameters put as that.
throughParams :: FunctionCtx Text -> Facts -> Lin -> Lin
throughParams ctx facts = substitute (\v -> fromMaybe (linVar v) (paramsSum ctx facts v)) . normalise facts

-- | Replace the parameters of a function in an expression with the
-- arguments of a call. @(&x)->f@ becomes @x.f@ and @*&x@ becomes @x@.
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

-- | An expression without the parentheses around it.
unParen :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unParen (Fix (ParenExpr x)) = unParen x
unParen x                   = x

-- | @(uintN_t)(a - b)@ of numbers of that unsigned type (or constants it
-- holds): the difference as that type's arithmetic does it, which wraps
-- round on purpose (as sequence numbers do).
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

-- | A signed number converted to an unsigned type (as written) where it
-- can't be shown not to be negative, which the conversion would change.
conversionFailures :: FunctionCtx Text -> Facts -> CType -> Text -> C.Node (Lexeme Text) -> [Failure]
conversionFailures ctx facts ty written e =
    [ Failure (getLexeme e) (ToUnsigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , not (itSigned to)
    , Just from <- [ivType iv]
    , itSigned from
    , not (maybe False (>= 0) (rLow r))
    ] ++
    -- An unsigned number made signed must fit, or it comes out negative;
    -- unless it's a sum that comes out right there (done unsigned from
    -- signed numbers, and back).
    [ Failure (getLexeme e) (ToSigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , itSigned to
    , Just from <- [ivType iv]
    , not (itSigned from)
    , Just most <- [rHigh (itCanHold to)]
    , not (maybe False (<= most) (rHigh r))
    , isNothing (exactForm (convertValue ctx facts (Just to) iv))
    ]
  where
    env = fcEnv ctx
    iv = intValue ctx facts e
    -- Also what's known of how it relates to others.
    r = maybe (ivRange iv) (\l -> intersectRange (ivRange iv) (rangeOfLin (typedFacts ctx facts l) l)) (exactForm iv)

-- | What a call needs of its arguments that can't be shown where it's made.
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
               -- What a parameter needs is its most: a lower bound would ask
               -- too little.
               , Just needed <- [case ctDims (paramType param) of
                                     (Range _ (Just n) : _) -> Just n
                                     _                      -> Nothing]
               -- Whether nullptr may be passed is the nullability check's.
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , let known = max 0 <$> (size >>= lowerBound facts)
               , maybe True (< needed) known
               ]
            -- What the function needs of its integer parameters: as a sum
            -- the argument is, or one it's at most, put against the bound.
            ++ [ Failure (getLexeme f) (TooSmall name (k + 1) needed) known (form >>= single needed) ((\l -> (normalise facts l, linConstant needed)) <$> form)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just needed <- [Map.lookup k requires >>= rLow]
               , let paramInt = param >>= integerType env . paramType
               , let known = rLow (convertedRange ctx facts paramInt arg)
               , let form = convertedForm ctx facts paramInt arg
               , maybe True (< needed) known
               , not (maybe False (\l -> maybe False (>= 0) (lowerLin facts (l `linMinus` linConstant needed))) form)
               ]
            ++ [ Failure (getLexeme f) (TooBig name (k + 1) most) known Nothing ((\l -> (linConstant most, normalise facts l)) <$> listToMaybe uppers)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just most <- [Map.lookup k requires >>= rHigh]
               , let paramInt = param >>= integerType env . paramType
               , let known = rHigh (convertedRange ctx facts paramInt arg)
               , let uppers = convertedUpper ctx facts paramInt arg
               , maybe True (> most) known
               , not (any (\l -> maybe False (>= 0) (lowerLin facts (linConstant most `linMinus` l))) uppers)
               ]
            -- What the function needs of what it's given pointers to.
            ++ [ Failure (getLexeme f) (PointsTooHigh name (k + 1) most) known Nothing Nothing
               | (k, most) <- Map.toList (obliged envPointsAtMost (Map.unionWith min) Map.empty name)
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let iv = intValue ctx facts (pointee arg)
                     known = rHigh (ivRange iv)
               , maybe True (> most) known
               , not (any (\l -> maybe False (>= 0) (lowerLin facts (linConstant most `linMinus` l))) (upperForms facts iv))
               ]
            -- What the function needs of how its integer arguments relate.
            ++ [ Failure (getLexeme f) (Unbalanced name terms c) (made >>= lowerLin facts) Nothing Nothing
               | Lin vars c <- obliged envRelations (\a b -> nub (a ++ b)) [] name
               , let made = leastOf sig args (Lin vars c)
               , not (maybe False (>= 0) (made >>= lowerLin facts))
               , let terms = [ (n, k + 1) | (v, n) <- Map.toList vars, Just k <- [T.stripPrefix "#" v >>= readMaybe . T.unpack] ]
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
            -- What the function needs of the buffers it's given, with the
            -- arguments put in.
            -- A need is passed on only if something other than the types
            -- bounds it.
            ++ [ Failure (getLexeme f) (ShorterThanNeeded name (k + 1) most) (max 0 <$> (size >>= lowerBound facts)) Nothing
                     (deficit size =<< inParams [instantiate (boundedMost ctx facts) sig args need, instantiateUpper sig args need])
               | (k, needs) <- Map.toList (obliged envNeeds (Map.unionWith (\a b -> pruneNeeds (a ++ b))) Map.empty name)
               , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , let holds = maybe False (\n -> holdsLength facts size (Just n) (rangeOfLin facts n))
               , let unmet = [ (need, needed) | need <- needs, let needed = instantiate (\t -> rHigh . convertedRange ctx facts t) sig args need
                                              , not (holds needed || holds (instantiateUpper sig args need)) ]
               , (need, _) : _ <- [unmet]
               , let most = maximum (map ((>>= \l -> upperLin (typedFacts ctx facts l) l) . snd) unmet)
               ]
            -- The asserts at the start of the called function, with the
            -- arguments in place of the parameters, checked where the
            -- conditions of the ifs around them hold. An argument with side
            -- effects can't be substituted.
            ++ [ Failure (getLexeme f) (PreconditionFails name (showNodePlain c)) Nothing Nothing short
               | (target, pc) <- case Map.lookup name (envThrough env) of
                     Just gs -> [ (Just g, pc) | g <- gs, pc <- Map.findWithDefault [] g (envPreconditions env) ]
                     Nothing -> [ (Nothing, pc) | pc <- Map.findWithDefault [] name (envPreconditions env) ]
               , let given = zip (pcParams pc) args
                     used = [ a | (p, a) <- given, any (mentions p) (pcCond pc : pcGuards pc) ]
                     fs = foldl' (flip guarded) (atSlot f target) (map (putIn given) (pcGuards pc))
               , (c, short) <- if all changesNothing' used
                                   then unheld ctx fs (putIn given (pcCond pc))
                                   else [ (putIn given (pcCond pc), Nothing) ]
               ]
    -- A call of a callback in a table at an index: each function is only
    -- called at the slots it was stored at ('callbackSlots').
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
    mentions p e = not (null [ () | Fix (VarExpr (L _ _ v)) <- subnodes e, v == p ])
    -- The nullability check decides whether a pointer is null, but some
    -- arguments can never be.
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
    -- Calls count as their return value.
    changesNothing' e = null [ () | Fix n <- subnodes e, case n of
                                      AssignExpr{}  -> True
                                      UnaryExpr o _ -> o `elem` [C.UopIncr, C.UopDecr]
                                      _             -> False ]
    -- What a call needs: of the function it names, or of every function
    -- a call through a pointer of the type may be to ('envThrough').
    obliged :: (Env -> Map Text v) -> (v -> v -> v) -> v -> Text -> v
    obliged field both none name = case Map.lookup name (envThrough env) of
        Just gs -> foldl' both none [ Map.findWithDefault none g (field env) | g <- gs ]
        Nothing -> Map.findWithDefault none name (field env)
    -- A sum of integer arguments put in: their values, or what makes it
    -- least if those aren't sums.
    leastOf sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- T.stripPrefix "#" v >>= readMaybe . T.unpack
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
                r = convertedRange ctx facts t arg
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then rLow r else rHigh r)
            return (sumSoFar `linPlus` term)
    -- A need with the arguments put in: their values, or the most they can
    -- be if those aren't sums.
    instantiate mostOf sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- T.stripPrefix "#" v >>= readMaybe . T.unpack
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then mostOf t arg else rLow (convertedRange ctx facts t arg))
            return (sumSoFar `linPlus` term)
    -- The same with what's put in for an argument that isn't a sum a sum
    -- it's at most, where it's needed more of a bigger one.
    instantiateUpper sig args (Lin vars c) = foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- T.stripPrefix "#" v >>= readMaybe . T.unpack
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case (convertedForm ctx facts t arg, convertedUpper ctx facts t arg) of
                (Just l, _)        -> Just (linScale n l)
                (_, u : _) | n > 0 -> Just (linScale n u)
                _                  -> Nothing
            return (sumSoFar `linPlus` term)
    -- The first sum that's of the function's parameters, else the first.
    inParams ls0 =
        let given = map (throughParams ctx facts) (catMaybes ls0)
            ls = given ++ concatMap (inArgs ctx facts) given
        in listToMaybe ([ l | l <- ls, all (`elem` fcArgs ctx) (Map.keys (linVars l)) ] ++ ls)
    deficit size needed = case size of
        Just (Size l) -> Just (throughParams ctx facts l, throughParams ctx facts needed)
        _             -> Nothing
    -- How much a buffer is known to have and the most its length can be,
    -- if it can't be shown to have that many: on each side of a choice of
    -- length under its condition, and in elements of what it holds for a
    -- count of them times their size.
    shorterThan fs param lenInt arg lenArg = case unFix lenArg of
        _ | Unreached <- fs -> Nothing
        ParenExpr x -> shorterThan fs param lenInt arg x
        TernaryExpr c a b -> case catMaybes [ shorterThan (narrow ctx True c fs) param lenInt arg a
                                            , shorterThan (narrow ctx False c fs) param lenInt arg b ] of
            []    -> Nothing
            sides -> Just (minimum [ k | (k, _, _) <- sides ], maximum [ m | (_, m, _) <- sides ], Nothing)
        -- So many strides of a buffer in strides.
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
            Just (Size l) -> (,) (normalise fs l) . normalise fs <$> (listToMaybe lenForms <|> linConstant <$> lenMost)
            _             -> Nothing
    -- A length in bytes that is a count times the size of what the buffer
    -- holds: the count.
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
    -- A size measured from a variable needs that variable to be at least
    -- what's needed plus what was taken off it.
    requirement (Just (Size l)) needed = single needed l
    requirement _ _                    = Nothing
    -- A sum that is 1 variable (the one everything is made from) plus a
    -- constant needs that variable to be at least what's needed less the
    -- constant.
    single needed l = case normalise facts l of
        Lin vars c | [(v, 1)] <- Map.toList vars -> Just (v, needed - c)
        _                                        -> Nothing

-- | The comparisons of integers an assert says hold that can't be shown to
-- here. Each is reported, with what's short of it as for a call: what a
-- function asserts of its parameters, its callers are held to. Those of a
-- precondition are checked where it's called instead ('callFailures').
assertFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
assertFailures ctx facts (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond]))))
    | Just (L _ _ name) <- fcLoc ctx
    , any ((== cond) . pcCond) (Map.findWithDefault [] name (envPreconditions (fcEnv ctx))) = []
    | otherwise = [ Failure (getLexeme c) (AssertFails (showNodePlain c)) Nothing Nothing short | (c, short) <- unheld ctx facts cond ]
assertFailures _ _ _ = []

-- | The comparisons of integers in a condition that can't be shown to hold
-- (that they don't would leave nothing to go on with, or what they need is
-- at least 0), and what's short of each.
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
    -- Check whether the ranges of the two sides settle a comparison. The
    -- range of a field comes from its stores.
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
    -- A variable or field taken as a truth value, also negated. An assert
    -- on one is checked like a comparison with 0.
    isFlag (Fix n) = case n of
        ParenExpr e          -> isFlag e
        UnaryExpr C.UopNot e -> isFlag e
        _                    -> integer (Fix n) && isJust (readPathOf (stripped (Fix n)))
    -- The sums at least 0 if a comparison holds, in the type it's done in:
    -- b - (a + 1) for a < b.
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
    atLeast0 l = maybe False (>= 0) (lowerLin (typedFacts ctx facts l) l)
    -- What's short of it, as for a call: only one sum.
    short c = case holding c of
        Just [l] -> Just (normalise facts l, linConstant 0)
        _        -> Nothing

-- | Signed arithmetic in a statement whose numbers can be more than its
-- type holds: undefined, so it's reported here and assumed not to happen
-- everywhere else. Each side of a choice, @&&@ or @||@ is seen under what's
-- known where it's evaluated. A result that's a sum is also bounded by how
-- its variables relate, each within what its type holds.
overflowFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
overflowFailures ctx = go
  where
    env = fcEnv ctx
    go Unreached _ = []
    go facts e@(Fix node) = case node of
        IfStmt c _ _ -> go facts c
        WhileStmt c _ -> go facts c
        DoWhileStmt _ c -> go facts c
        ForStmt i _ _ _ -> go facts i
        SwitchStmt c _ -> go facts c
        CompoundStmt _ -> []
        TernaryExpr c a b -> go facts c ++ go (narrow ctx True c facts) a ++ go (narrow ctx False c facts) b
        BinaryExpr a C.BopAnd b -> go facts a ++ go (narrow ctx True a facts) b
        BinaryExpr a C.BopOr b -> go facts a ++ go (narrow ctx False a facts) b
        BinaryExpr a op b
            | op `elem` [C.BopPlus, C.BopMinus, C.BopMul]
            , not (pointerSide ctx facts a || pointerSide ctx facts b) ->
                let ia = intValue ctx facts a
                    ib = intValue ctx facts b
                    t = binaryType op (ivType ia) (ivType ib)
                in past facts e t (rangeArith op (converted facts t ia) (converted facts t ib)) (exactForm (intValue ctx facts e))
                    ++ go facts a ++ go facts b
        UnaryExpr C.UopMinus x ->
            let ix = intValue ctx facts x
                t = promote <$> ivType ix
            in past facts e t (rangeArith C.BopMinus (exactly 0) (converted facts t ix)) (exactForm (intValue ctx facts e)) ++ go facts x
        AssignExpr lhs op rhs
            | Just bop <- lookup op [(C.AopPlus, C.BopPlus), (C.AopMinus, C.BopMinus), (C.AopMul, C.BopMul)]
            , Just t <- exprType ctx lhs >>= integerType env
            , let ir = intValue ctx facts rhs
            , undefinedIn t (ivType ir) ->
                let sumForm = guard (bop /= C.BopMul) >> (if bop == C.BopPlus then linPlus else linMinus) <$> formOf ctx facts lhs <*> exactForm ir
                in past facts e (Just t) (rangeArith bop (rangeOf ctx facts lhs) (converted facts (Just t) ir)) sumForm
                    ++ go facts lhs ++ go facts rhs
        UnaryExpr op x
            | Just k <- lookup op [(C.UopIncr, 1), (C.UopDecr, -1)]
            , Just t <- exprType ctx x >>= integerType env
            , undefinedIn t (Just intType) ->
                past facts e (Just t) (rangeArith C.BopPlus (rangeOf ctx facts x) (exactly k)) ((`linPlus` linConstant k) <$> formOf ctx facts x)
                    ++ go facts x
        _ -> concatMap (go facts) (toList node)
    converted facts t = ivRange . convertValue ctx facts t
    past facts e t numbers form =
        [ Failure (getLexeme e) (Overflows (rLow r) (rHigh r) least most) Nothing Nothing Nothing
        | Just it <- [t]
        , itSigned it
        , Range (Just least) (Just most) <- [itHolds it]
        , not (numbers `within` itHolds it)
        , let r = maybe numbers (\l -> intersectRange numbers (rangeOfLin (typedFacts ctx facts l) l)) form
        , not (r `within` itHolds it)
        ]

-- | Facts with every variable a sum and the known sums are in bounded by
-- what its type holds, for working out bounds from how variables relate.
typedFacts :: FunctionCtx Text -> Facts -> Lin -> Facts
typedFacts _ Unreached _ = Unreached
typedFacts ctx facts l =
    foldl' bound facts (Set.toList (Map.keysSet (linVars l) <> foldMap Map.keysSet (Map.keys (fIneqs facts)) <> Map.keysSet (fLinear facts)))
  where
    bound fs v = case typeOfPlace ctx v >>= integerType (fcEnv ctx) of
        Just it -> setRange v (intersectRange (itCanHold it) (Map.findWithDefault unknownRange v (fInts fs))) fs
        Nothing -> fs

-- | A buffer has the elements a length says if its size less the length is
-- known to be at least 0, or its least size is at least the most the
-- length can be.
holdsLength :: Facts -> Maybe Size -> Maybe Lin -> Range -> Bool
holdsLength facts size lenForm lenRange = case size of
    Just (Size s) ->
        maybe False (provedNonNegative facts . linMinus s) lenForm
        || maybe False (\most -> maybe False (>= most) (lowerLin facts s)) (rHigh lenRange)
    _ -> False

-- | Pairs whose buffer can't be shown to have the elements their length
-- says, or whose count may be more than that. Here nullptr has none.
checkPairs :: FunctionCtx Text -> Facts -> Maybe (Lexeme Text) -> [Pair] -> [Failure]
checkPairs _ Unreached _ _ = []
checkPairs ctx facts loc prs =
    [ Failure loc (CountOverCapacity (sourceNamed ctx c) (sourceNamed ctx (prLength pr))) Nothing Nothing
        (Just (normalise facts (linVar (prLength pr)), normalise facts (linVar c)))
    | pr <- prs
    , Just c <- [prCount pr]
    , let room = linVar (prLength pr) `linMinus` linVar c
    , not (maybe False (>= 0) (lowerLin (typedFacts ctx facts room) room))
    ] ++
    [ Failure loc (PairShorterThanLength pr { prBuffer = sourceNamed ctx (prBuffer pr), prLength = sourceNamed ctx (prLength pr) } (rHigh lenRange)) (max 0 <$> (size >>= lowerBound facts)) Nothing Nothing
    | pr <- prs
    , let lenRange = maybe unknownRange (\t -> pathRange t (prLength pr) facts) (prLengthType pr)
          size = case prElements pr of
              Just n  -> Just (elements n)
              Nothing -> case Map.lookup (prBuffer pr) (fPointers facts) of
                  Just (Pointer _ (Size base)) | isNothing (prStride pr) -> Just (Size (base `linMinus` linVar (offsetVar (prBuffer pr))))
                  -- In strides, as the length is.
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
      -- ^ What's known where it starts, from its parameters.
    , fnInit        :: Facts
      -- ^ That and what callers are checked to give it.
    , fnArgs        :: [Text]
      -- ^ Its parameters, in order.
    , fnDirect      :: Bool
      -- ^ Called by its name, and never used as a value: every call to it
      -- is one the program makes by its name.
    , fnClosed      :: Bool
      -- ^ Static and never used as a value: every caller is in the program.
    , fnParams      :: Map Text Int
      -- ^ The parameters it never changes, by position.
    , fnStores      :: Map Text Int
      -- ^ Pointers to integers among its parameters it only stores to,
      -- reads through and compares with nullptr, by position.
    , fnCopies      :: Map Text Int
      -- ^ Locals it starts as what one of those points to, by the
      -- pointer's position.
    , fnSelfCalling :: Bool
      -- ^ Whether it calls itself by its name.
    , fnKey         :: Text
      -- ^ The name, or for a copy ('planCopies') a key of its own. Given
      -- values are looked up by this key.
    , fnCallees     :: Map Int Text
      -- ^ For a copy, the copies of callees that its calls at these offsets
      -- give values to.
    , fnSuperseded  :: Bool
      -- ^ Not run: the copies of the function are analysed instead.
    }

functionsOf :: Env -> Summaries -> World -> (Set.Set Text, Map FilePath (Set.Set Text)) -> Set.Set Text -> Set.Set Text -> FilePath -> C.Node (Lexeme Text) -> [Function]
functionsOf env summaries world asValues called through file n@(Fix node) = case node of
    FunctionDefn scope proto body -> case unFix proto of
        FunctionPrototype _ nameLexeme@(L _ _ name) params ->
            let own = [ x | Just x <- map (declType env) params ]
                -- The prototype says what each parameter is; the definition
                -- names them.
                declared = maybe [] sigParams (Map.lookup name (envFunctions env))
                params' = [ (pname, maybe ty paramType d, d >>= paramLength >>= nameAt)
                          | ((pname, ty), d) <- zip own (declared ++ repeat Nothing) ]
                nameAt i = fst <$> lookup i (zip [0 ..] own)
                locals = Map.fromList (localsOf env (Map.fromList own <> envGlobals env) body)
                types = Map.unions [locals, Map.fromList [ (p, ty) | (p, ty, _) <- params' ], envGlobals env]
                own' = Set.fromList (Map.keys locals ++ [ p | (p, _, _) <- params' ])
                isPointer v = maybe False ((\t -> ctPointers t > 0 && null (ctDims t)) . resolveType env) (Map.lookup v types)
                -- A parameter written as an array is a pointer.
                isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v locals)
                escaped = addressesKept isPointer isArray (envKeeps env) (throughWith env (targetsOf summaries) types) body <> (envMutable env `Set.difference` own')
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
                    , fcSummaries = summaries
                    , fcAliases = aliasesIn env escaped (Set.fromList (map fst own)) body
                    , fcHeldIn = heldLocals body
                    , fcCompared = comparedWithConstants body
                    , fcElements = Set.empty
                    , fcDivisions = []
                    , fcFresh = Map.empty
                    , fcNonnull = Set.empty
                    , fcSlots = Map.empty
                    , fcParamCopies = Map.empty
                    }
                    & \c -> c { fcFresh = Map.fromList [ (v, st) | (v, st, _) <- freshObjects c body ]
                               , fcNonnull = Set.fromList [ pname | ((pname, _), Just d) <- zip own declared, paramNonnull d, pname `notElem` given ]
                               , fcElements = elementsIn env escaped body
                               , fcSlots = Map.fromList
                                    [ (v, ix)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- subnodes body
                                    , v `notElem` given
                                    , Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess t ix))) <- [unParen ini]
                                    , case unFix (unParen t) of
                                        PointerAccess{} -> True
                                        MemberAccess{}  -> True
                                        _               -> False ]
                               , fcDivisions = nub [ d | d@(Fix (BinaryExpr _ C.BopDiv _)) <- subnodes body ]
                               , fcParamCopies = Map.fromList
                                    [ (p, v)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- leading body
                                    , Fix (VarExpr (L _ _ p)) <- [stripped ini]
                                    , p `elem` [ q | (q, _, _) <- params' ]
                                    , all isPointer [v, p]
                                    , all (`notElem` given) [v, p]
                                    , all (`Set.notMember` escaped) [v, p]
                                    , length [ () | Fix (VarDecl _ (L _ _ w) _) <- subnodes body, w == v ] == 1 ] }
                (paths, pairs) = placesOf ctx0 own' outs body
                -- The declarations at the start of a function, up to the
                -- first call.
                leading b = case unFix b of
                    CompoundStmt ss -> takeWhile (\st -> isDecl st && null [ () | Fix FunctionCall{} <- subnodes st ]) ss
                    _               -> []
                isDecl st = case unFix st of
                    VarDeclStmt{} -> True
                    _             -> False
                given = [ v | Fix e <- subnodes body, v <- case e of
                            AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> [v]
                            UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [v]
                            _ -> [] ]
                ctx = ctx0 { fcPaths = paths, fcPairs = pairs, fcIndex = pathIndex escaped paths pairs }
                -- Every pair holds where the function starts. A local's
                -- holds from where it's declared.
                -- What qsort gives a comparator: elements of its size.
                compared fs = case Map.lookup name (envComparators env) of
                    Just k -> foldl' (\acc (p, _, _) -> setPointer p (arrayOrigin p) (linConstant 0) (elements k) acc) fs
                        [ x | x@(_, ty, _) <- take 2 params', resolveType env ty == CType "void" 1 [] ]
                    Nothing -> fs
                start = trust ctx (const True) pairs (compared (foldl' (\fs (p, ty, mLen) -> paramFacts p ty mLen fs) noFacts params'))
                    & \fs -> foldl' (\acc (sym, r) -> setRange sym r acc) fs (sizeSymbols ctx body)
                    & \facts -> foldl' (\acc place -> setIntLin (entryVar place) (linVar place) acc) facts (storedPlaces ctx body)
                    -- What an integer parameter it changes was given.
                    & \placed -> foldl' (\acc p -> setIntLin (entryVar p) (linVar p) acc) placed
                        [ p | (p, ty, _) <- params', Set.member p changed, isJust (integerType env ty) ]
                    & divided ctx
                changed = assignedVars body
                unchanged = Map.fromList [ (p, k) | (k, (p, _, _)) <- zip [0 ..] params', not (Set.member p changed) ]
                -- A static function in a source file is named only in it.
                inFile = scope == C.Static && ".c" `isSuffixOf` file
                usedAsValue = Set.member name (if inFile then Map.findWithDefault Set.empty file (snd asValues) else fst asValues)
                -- Every call of it is seen: it's static, or nothing else
                -- may call it.
                seenEverywhere = case world of
                    OpenWorld        -> scope == C.Static
                    ClosedExcept out -> scope == C.Static || not (Set.member name out)
                -- One used as a value may be called only through pointers
                -- the program calls ('throughOnly').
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
                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ p))))))) <- subnodes body
                    , Just k <- [Map.lookup p stores]
                    ]
                selfCalling = or [ f == name | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes body ]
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
    _ -> concatMap (functionsOf env summaries world asValues called through file) (toList node)
  where
    -- A buffer parameter is the start of its buffer: of the size in its
    -- type, or as long as its length parameter.
    paramFacts p ty mLen fs = case (arrayElements ty, mLen) of
        (Just sz, _)      -> setPointer p (arrayOrigin p) (linConstant 0) sz fs
        (Nothing, Just len) -> setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar len)) fs
        -- Any other buffer has a size that's its own, of at least what it
        -- points to.
        _ | ctPointers ty > 0 && null (ctDims ty) ->
            setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar (sizeName p))) (setRange (sizeName p) (Range (Just 1) Nothing) fs)
        _ | Just t <- integerType env ty -> setRange p (itCanHold t) fs
        _ -> fs

-- | The paths a function names, and the pairs among them: a buffer field
-- and its length field (both, if it names one), and what out-parameters
-- for a buffer and its length point to.
placesOf :: FunctionCtx Text -> Set.Set Text -> [(Text, Text)] -> C.Node (Lexeme Text) -> (Map Text PathInfo, [Pair])
placesOf ctx own outs body = (Map.fromList infos, nub (fieldPairs ++ outPairs))
  where
    env = fcEnv ctx
    named = [ (e, canonical ctx p) | e <- subnodes body ++ givenPairs ++ calledPlaces ++ zeroedFields, Just p <- [pathOf e], isPlace p ]
    -- The lengths and counts a call names in what it's given
    -- ('envCallPlaces'), where they're in the variables it's given.
    calledPlaces =
        [ e
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes body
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
                | Just j <- T.stripPrefix "#" i >>= readMaybe . T.unpack
                , i'@(Fix (VarExpr _)) : _ <- drop j args -> go (Fix (ArrayAccess acc i')) rest
            Index i False : rest -> go (Fix (ArrayAccess acc (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger i))))) rest
            [] -> Just acc
            _ -> Nothing
    -- The numbers of a struct given a constant of zeros, which are 0 then.
    zeroedFields =
        [ Fix (MemberAccess lhs (L (C.AlexPn 0 0 0) C.IdVar f))
        | Fix (AssignExpr lhs C.AopEq (Fix (VarExpr (L _ _ c)))) <- subnodes body
        , Set.member c (envZeroConsts env)
        , Just t <- [resolveType env <$> exprType ctx lhs]
        , ctPointers t == 0 && null (ctDims t)
        , (f, ft) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
        , isJust (integerType env (resolveType env ft))
        ]
    -- What a variable pointing to a struct with pairs is given to a call
    -- for: the lengths, which what's known of the call may be about.
    givenPairs =
        [ Fix (PointerAccess a (L (C.AlexPn 0 0 0) C.IdVar l))
        | Fix (FunctionCall _ args) <- subnodes body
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
    -- Through a pointer, or in a global.
    outlives (Fix n) = case n of
        PointerAccess{}        -> True
        UnaryExpr C.UopDeref _ -> True
        MemberAccess b _       -> outlives b
        ParenExpr b            -> outlives b
        ArrayAccess b _        -> maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (resolveType env <$> exprType ctx b) || outlives b
        VarExpr (L _ _ v)      -> not (Set.member v own)
        _                      -> False

-- | The sizes of types a function may count bytes in that aren't one
-- number, with what they can be.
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
    -- What the @#define@s it uses are made of, and those they use.
    formsIn _ [] = []
    formsIn seen (v : vs)
        | Set.member v seen = formsIn seen vs
        | Just e <- Map.lookup v (envConstForms env) = e : formsIn (Set.insert v seen) (namesIn e ++ vs)
        | otherwise = formsIn (Set.insert v seen) vs
    namesIn n = [ v | Fix m <- subnodes n, v <- case m of
                    VarExpr (L _ _ v)               -> [v]
                    LiteralExpr C.ConstId (L _ _ v) -> [v]
                    _                               -> [] ]

-- | A function as what's known of other functions so far sees it. What it
-- needs of its parameters is assumed: every call is checked against it.
-- One no call to which is reached starts where nothing is.
withSummaries :: Env -> Function -> Function
withSummaries env fn = fn
    { fnCtx = (fnCtx fn) { fcEnv = env }
    -- One no call to which is reached isn't run.
    , fnInit = if fnSuperseded fn || Set.member (fnKey fn) (envUnreached env) then Unreached else foldl' (flip addIneq) (foldl' narrowTo (fnStart fn)
        ([ (p, r) | (k, p) <- zip [0 ..] (fnArgs fn), Just r <- [Map.lookup k requires, Map.lookup k given] ]
         ++ [ (place, Range Nothing (Just most))
            | (k, most) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envPointsAtMost env))
            , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
            , Just place <- [placeName (fnCtx fn) (Path p [Deref])] ]
         -- A pair's length and count are what their fields are ever given.
         ++ [ (n, everGiven ctx n key)
            | pr <- fcPairs ctx
            , (n, key) <- (prLength pr, prLengthKey pr) : [ (c, prCountKey pr) | c <- toList (prCount pr) ] ]))
        ([ linVar (sizeName p) `linMinus` substitute named need
         | (k, needs) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envNeeds env))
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
    -- A place given as the function names it.
    own (ParamPlace k steps, n) = do
        p <- lookup k (zip [0 ..] (fnArgs fn))
        steps' <- argSteps (\j -> lookup j (zip [0 ..] (fnArgs fn))) steps
        linScale n . linVar <$> if null steps then Just p else throughCopy p steps' <|> placeName (fnCtx fn) (Path p steps')
    -- A place the parameter leads to, named through the local copy.
    throughCopy p steps = do
        Deref : _ <- Just steps
        v <- Map.lookup p (fcParamCopies (fnCtx fn))
        placeName (fnCtx fn) (Path v steps)
    named v = maybe (linVar v) linVar (T.stripPrefix "#" v >>= readMaybe . T.unpack >>= \k -> lookup k (zip [0 :: Int ..] (fnArgs fn)))
    narrowTo fs (p, r) = case fs of
        Unreached -> Unreached
        _         -> setRange p (intersectRange r (Map.findWithDefault unknownRange p (fInts fs))) fs

-- | Whether a function does nothing with a pointer but store through it in
-- statements of their own, read through it and compare it with nullptr.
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

-- | Variables a function assigns to, or passes the address of.
assignedVars :: C.Node (Lexeme Text) -> Set.Set Text
assignedVars (Fix node) = case node of
    AssignExpr (Fix (VarExpr (L _ _ v))) _ rhs       -> Set.insert v (assignedVars rhs)
    UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ v)))    -> Set.singleton v
    UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ v)))    -> Set.singleton v
    UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))) -> Set.singleton v
    _                                                -> foldMap assignedVars node

-- | Names used other than as the function of a call: functions whose
-- callers can't all be seen.
usedAsValues :: C.Node (Lexeme Text) -> Set.Set Text
usedAsValues (Fix node) = case node of
    FunctionCall (Fix (VarExpr _)) args -> foldMap usedAsValues args
    VarExpr (L _ _ v)                   -> Set.singleton v
    _                                   -> foldMap usedAsValues node

analyse :: Function -> CFG Text Facts
analyse fn =
    let cfg = runIdentity (buildCFG (fnCtx fn) (fnDefn fn) (fnInit fn))
    in fst (runIdentity (fixpoint (fnCtx fn) (fnName fn) cfg))

-- | Facts before each statement of each block.
statementFacts :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))]
statementFacts fn cfg = concatMap block (Map.elems cfg)
  where
    block node = zip (scanl (stepFacts (fnCtx fn)) (cfgInFacts node) (cfgStmts node)) (cfgStmts node)

-- | How many elements a function's result has, from its return statements.
returnSize :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Integer
returnSize fn stmts =
    let sizes = [ size >>= lowerBound facts
                | (facts, Fix (Return (Just e))) <- stmts
                , facts /= Unreached
                , let size = sizeOf (fnCtx fn) facts e
                , size /= Just NullPointer ]
    in if null sizes then Nothing else minimum <$> sequence sizes

-- | A sum of a function's integer parameters it doesn't change that what it
-- returns has at least as many elements as, wherever it doesn't return
-- nullptr: one of the sums its returns are, that they all are at least.
returnSized :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Lin
returnSized fn stmts = listToMaybe
    [ l
    | complete
    , l <- nub (mapMaybe (\(fs, base) -> byPosition fn (normalise fs base)) sized)
    , not (Map.null (linVars l))
    , Just named <- [traverse nameOf (Map.toList (linVars l))]
    , let here = Lin (Map.fromList named) (linConst l)
    , all (\(fs, base) -> maybe False (>= 0) (lowerLin fs (base `linMinus` here))) sized
    ]
  where
    returns = [ (facts, sizeOf (fnCtx fn) facts e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached ]
    sized = [ (fs, base) | (fs, Just (Size base)) <- returns ]
    -- Every return that isn't nullptr has a size.
    complete = all (\(_, sz) -> isJust sz) returns
    nameOf (v, n) = do
        k <- T.stripPrefix "#" v >>= readMaybe . T.unpack
        p <- listToMaybe (drop k (fnArgs fn))
        return (p, n)

-- | The pointer parameter a function returns a place in what it points to
-- the address of, wherever it doesn't return nullptr, and how far on (a
-- sum of its integer parameters): the same at every return.
returnInto :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Int, Lin)
returnInto fn stmts = case nub <$> traverse into returns of
    Just [r] -> Just r
    _        -> Nothing
  where
    ctx = fnCtx fn
    returns = [ (facts, e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached, sizeOf ctx facts e /= Just NullPointer ]
    into (fs, e) = do
        (o, off, _) <- cursorOf ctx fs e
        -- The buffer a parameter came in with, however far it's moved
        -- since.
        k <- listToMaybe [ k | (k, p) <- zip [0 ..] (fnArgs fn), arrayOrigin p == o ]
        l <- byPosition fn (normalise fs off)
        return (k, l)

-- | Bounds of what a function returning an integer returns.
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
    -- Also what's known of how it relates to others (a count at most a
    -- loop's index).
    returned facts t e =
        let r = convertedRange ctx facts (Just t) e
        in maybe r (\l -> intersectRange r (rangeOfLin (typedFacts ctx facts l) l)) (convertedForm ctx facts (Just t) e)

-- | The integer parameters a function returning an integer returns at most
-- so much more than, when it doesn't return less than 0: the most over
-- every return that may not be. A parameter at its least plus so much
-- that's still all the type can hold says nothing.
returnAtMost :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMost fn = returnAtMostBut fn (const False)

-- | The parameter (by position, one it doesn't change) a function returns
-- less than where it's at least 1, else 0: every return is a call that does
-- that of it ('callBelow').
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

-- | The least elements what a call through a pointer gives back has: of
-- every function the program gives as the pointer's type, if there are any
-- and each is known.
returnedThrough :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Integer
returnedThrough ctx f = do
    t <- exprType ctx f
    case targetsOf (fcSummaries ctx) (ctName (resolveType env t)) of
        [] -> Nothing
        gs -> minimum <$> traverse (`Map.lookup` envReturns env) gs
  where
    env = fcEnv ctx

-- | The argument (by position) a call returns less than where it's at
-- least 1, else 0 ('envBelow'): of a function, one the program doesn't
-- declare ('Platform.returnsBelow'), or every function a pointer it's made
-- through may be to.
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

-- | The untouched of a function returning an unsigned integer, unless it
-- returns the most its type holds, if it may: what it returns for none.
returnAtMostUnless :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe (Integer, Map Int Integer)
returnAtMostUnless fn values0 = do
    (t, values) <- values0
    guard (not (itSigned t))
    k <- rHigh (itHolds t)
    guard (any (\(_, iv, _) -> ivRange iv == exactly k) values)
    let most = returnAtMostBut fn (== exactly k) values0
    (k, most) <$ guard (not (Map.null most))

-- | What 'returnAtMost' says, but of the returns of numbers in a range
-- that's left out.
returnAtMostBut :: Function -> (Range -> Bool) -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMostBut fn but values0 = case values0 of
    Just (t, values) ->
        let returns = [ r | r@(_, iv, _) <- values, maybe True (>= 0) (rHigh (ivRange iv)), not (but (ivRange iv)) ]
            -- A number of at least 0 is at most what it was in any type.
            uppers facts iv v = upperForms facts iv ++ (if maybe False (>= 0) (rLow (ivRange v)) then upperForms facts v else [])
            more p (facts, iv, v) = case catMaybes [ upperLin facts (u `linMinus` linVar p) | u <- uppers facts iv v ] of
                [] -> Nothing
                ds -> Just (minimum ds)
        in if null returns then Map.empty else Map.fromList
            [ (k, d)
            | (k, p) <- zip [0 ..] (fnArgs fn)
            , Just pt <- [Map.lookup p (fcTypes ctx) >>= integerType env]
            -- One it changes, as it was given.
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

-- | Integer places fields and pointers lead to from the pointer parameters
-- a function doesn't change, and how much more than each it returns at
-- most, at every return.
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

-- | The buffers a function returning an integer puts where fields and
-- pointers lead to from its pointer parameters, itself or by a call that
-- does, that have at least as many elements as it returns, at every
-- return: or it returns at most 0 there, or what such a call returns.
returnCounted :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> [ParamPlace]
returnCounted fn stmts values0 = case values0 of
    Just (t, values@(_ : _)) ->
        let returns = zip [ e | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached ] values
        in [ pl | pl <- nubOrd (Map.keys named ++ concat [ forwarded (const True) fe args | Fix (FunctionCall fe args) <- body ])
                , all (counts t pl) returns ]
    _ -> []
  where
    ctx = fnCtx fn
    body = subnodes (fnDefn fn)
    -- The places it assigns, or gives a call that puts a buffer there.
    named = Map.fromList
        [ (pl, n)
        | n <- [ n | Fix (AssignExpr lhs C.AopEq _) <- body, Just n <- [placeOf ctx lhs] ]
            ++ concat [ countedBy ctx (const True) fe args | Fix (FunctionCall fe args) <- body ]
        , Just pl <- [paramPlace fn n]
        ]
    -- What a call puts a buffer in, where that's a place from a parameter
    -- it gives the call.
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
    -- What's returned, or what it was before it's converted, if that's at
    -- least 0, which it's then at most.
    forms iv v = maybeToList (exactForm iv) ++ [ l | maybe False (>= 0) (rLow (ivRange v)), Just l <- [exactForm v] ]
    room fs n l = case fs of
        Facts{fPointers = ps}
            | Just (Pointer _ (Size base)) <- Map.lookup n ps ->
                maybe False (>= 0) (lowerLin fs (base `linMinus` linVar (offsetVar n) `linMinus` l))
        _ -> False

-- | What a function returns below 0, if it otherwise returns only numbers
-- of at least 0 converted to its type.
returnFailures :: Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe [Range]
returnFailures values0 = do
    (_, values) <- values0
    let failure (_, iv, v)
            | maybe False (< 0) (rHigh (ivRange iv)) = Just [ivRange iv]
            | maybe False (>= 0) (rLow (ivRange v)) = Just []
            | otherwise = Nothing
    nub . concat <$> traverse failure values

-- | What each return of a function returning an integer gives: in the
-- function's type, and before it's converted to it, by a cast to it too.
returnValues :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)])
returnValues fn stmts = do
    t <- Map.lookup (fnName fn) (envFunctions env) >>= integerType env . sigReturn
    return (t, [ (facts', convertValue ctx facts' (Just t) v, v)
               | (facts, Fix (Return (Just e))) <- stmts
               , facts /= Unreached
               , let (facts', v) = returned t facts (uncast t e) ])
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- A call's value is what it returns once it has: with what it changed,
    -- and the places it returns at most as they are then, as a variable
    -- given it would be ('setInt').
    returned t facts e = case unParen e of
        call@(Fix FunctionCall{}) ->
            let after = transferStmt ctx facts (Fix (ExprStmt call))
                v = intValue ctx after call
            in (after, v { ivAtMost = ivAtMost v ++ [ u | (u, rt) <- placesReturnedAtMost ctx call, rt == Just t ] })
        _ -> (facts, intValue ctx facts e)
    uncast t e = case unParen e of
        Fix (CastExpr ty x) | integerType env (typeOfDecl ty) == Just t -> x
        _                                                               -> e

-- | What is put in each pointer field, and how many elements it has: of
-- unknown size if it's changed some other way, or through its address.
-- Also what initialisers give them.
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
    -- An array's initialiser isn't followed.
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

-- | Bounds for integer fields, from the constants a function compares a
-- field with where it also adds to the field. A check that stops a field
-- going past a constant keeps the field at that constant (@f >= k@ or
-- @f < k@ keeps @f@ at @k@, @f > k@ or @f <= k@ at @k + 1@). hic only takes
-- a bound as true once every function keeps it ('boundFields').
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

-- | Check the bounds from 'comparedBounds' that are tighter than what's
-- known: analyse the functions using the fields with the bounds assumed, and
-- keep the bounds every store stays within, until none drops. Structs start
-- as zeros, so a bound of at least 0 holds there. The result is 'Nothing'
-- if no bound is left, else the analyses with the bounds assumed.
boundFields :: Set.Set Text -> [Function] -> [(Set.Set Text, Set.Set (Text, Text))] -> Map (Text, Text) Integer
            -> (Map Int (Analysed, [Named]), Env) -> Maybe (Env, Map Int (Analysed, [Named]))
boundFields withBytes functions0 mentions bounds (done, env) = go candidates
  where
    current k = Map.findWithDefault unknownRange k (envFieldRanges env)
    candidates = Map.filterWithKey (\k b -> Set.notMember (fst k) withBytes && maybe True (> b) (rHigh (current k))) bounds
    go caps
        | Map.null caps = Nothing
        | Map.size held == Map.size caps = Just (env', done')
        | otherwise = go held
      where
        assumed = env { envFieldRanges = Map.union (Map.mapWithKey (\k b -> intersectRange (current k) (Range Nothing (Just b))) caps) (envFieldRanges env) }
        using = Map.keysSet caps
        changedFor = (Map.fromList (zip [0 ..] [ not (Set.disjoint using used) | (_, used) <- mentions ]) Map.!)
        (done', env') = calleesFirst assumed (zip functions0 (map fst mentions)) changedFor done
        given = Map.fromListWith hull [ (k, r) | (a, _) <- Map.elems done', (k, r, _) <- suFields (anSummary a), Map.member k caps ]
        held = Map.filterWithKey (\k b -> maybe True (maybe False (<= b) . rHigh) (Map.lookup k given)) caps

-- | What each integer field a function changes is given: what's stored,
-- or what it was moved from by a sum, else anything its type holds. What's
-- no more than the field already was (and doesn't wrap round), such as a
-- count taken down where it isn't 0, keeps it in what it's given anyway:
-- only how low it goes counts. With each, what it's hoped to be: an
-- unsigned field taken down from itself, as if that doesn't wrap round.
fieldRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Range, Range)]
fieldRanges fn stmts =
    [ (key, actual, if takenDown facts lhs value && rLow (itCanHold t) == Just 0 then exactly 0 else actual)
    | (facts, stmt) <- stmts
    , facts /= Unreached
    , (lhs, value) <- concatMap stored (statementExprs stmt)
    , not (leftToCallers (fnName fn) lhs value)
    , Just key <- [heldKey ctx lhs]
    , Just t <- [exprType ctx lhs >>= integerType (fcEnv ctx)]
    , let actual = maybe (itCanHold t) (given facts lhs . convertValue ctx facts (Just t) . intValue ctx facts) value
    ]
    -- Add the stores a callee makes for this caller. The callee stores an
    -- argument to a field through another argument ('envParamStores').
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
    -- Add the fields of a struct stored whole to an element of a held array.
    -- Each number gets the range of the same field in the source. A source
    -- of all zeros gives 0, and a source with the same key gives nothing.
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
       , let given = from >>= (`Map.lookup` envFieldRanges env)
             known = zeros rhs || isJust given
             r | zeros rhs = exactly 0
               | otherwise = fromMaybe (itCanHold it) given
       ]
  where
    env = fcEnv ctx
    through = Set.fromList (concat (Map.elems (envThrough env)))
    -- Check that every call of a function is seen and is by name. Each call
    -- then gives the stores of the function.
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
        , maybe False (>= 0) (lowerLin facts (linVar n `linMinus` l))
        , Just lo <- rLow (ivRange iv) = exactly lo
        | otherwise = ivRange iv

-- | The structs and field names where every field of the name holding
-- the struct holds an array of its own ('envHeld').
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

-- | Find the fields each function stores a parameter to through another
-- parameter ('envParamStores'). Only functions given elements of two or
-- more held arrays count. Every call must give the pointer such an
-- element.
paramStores :: [C.Node (Lexeme Text)] -> Map Text [(Text, Int, Int)]
paramStores nodes = Map.filter (not . null) $ Map.mapWithKey (\name -> filter (apart name)) direct
  where
    defs = [ (name, params, body) | n <- nodes, Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- subnodes n ]
    direct = Map.fromList
        [ (name, nub
            [ (f, j, k)
            | Fix (AssignExpr (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f))) C.AopEq rhs) <- subnodes body
            , Fix (VarExpr (L _ _ q)) <- [unParen rhs]
            , Just j <- [lookup p (zip names [0 ..])]
            , Just k <- [lookup q (zip names [0 ..])]
            , Set.notMember p changed, Set.notMember q changed
            ])
        | (name, params, body) <- defs
        , let names = [ v | param <- params, Fix (VarDecl _ (L _ _ v) _) <- take 1 [ d | d@(Fix VarDecl{}) <- subnodes param ] ]
              changed = assignedVars body <> Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
        ]
    -- Get the field of the array for each call. Nothing means a call gave
    -- something else.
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
    -- @&x->h[i]@ or @&x.h[i]@: h.
    element x = case unParen x of
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess a _))) -> case unParen a of
            Fix (PointerAccess _ (L _ _ h)) -> Just h
            Fix (MemberAccess _ (L _ _ h))  -> Just h
            _                               -> Nothing
        _ -> Nothing

-- | A pointer to a struct: the struct.
structPointee :: Env -> CType -> Maybe Text
structPointee env ty =
    let t = resolveType env ty
    in ctName t <$ guard (ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (envStructs env))

-- | A call to a function that allocates memory ('envAllocSizes') or gives
-- back memory all zeros ('envZeroed').
isAllocation :: Env -> C.Node (Lexeme Text) -> Bool
isAllocation env e = case stripped e of
    Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) -> Map.member g (envAllocSizes env) || Set.member g (envZeroed env)
    _                                              -> False

-- | The pointer variables a function gives memory it allocates for one
-- struct (of the struct's size), with the struct: what's in its fields is
-- followed until it's let go ('madeFields').
freshObjects :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Text, Text, C.Node (Lexeme Text))]
freshObjects ctx body =
    [ (v, st, call)
    | (v, rhs) <- [ (v, rhs) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- subnodes body ]
               ++ [ (v, rhs) | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq rhs) <- subnodes body ]
    , Just st <- [Map.lookup v (fcTypes ctx) >>= structPointee env]
    , let call = stripped rhs
    , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- [call]
    , Just positions <- [Map.lookup g (envAllocSizes env)]
    , let sizes = [ a | (i, a) <- zip [1 ..] args, i `elem` positions ]
    , length sizes == length positions
    , [Fix (SizeofType t)] <- [filter (not . isOne) sizes]
    , resolveType env (typeOfDecl t) == CType st 0 []
    ]
  where
    env = fcEnv ctx
    isOne (Fix (LiteralExpr C.Int (L _ _ "1"))) = True
    isOne _                                     = False

-- | The structs a function may make with their fields as memory starts, or
-- as a call writes them, other than those 'freshObjects' follows: memory
-- allocated for one (or many) that isn't followed, and one given where a
-- call may write to it as bytes or zeros. A call given it as its own type
-- does what its body does with it; one only giving it back does nothing.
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

-- | The structs declared as themselves (not pointers to them), anywhere
-- but as parameters: variables, arrays, constants, fields of other structs
-- and compound literals. Each may start as zeros.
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

-- | What the integer fields of each struct a function makes and follows
-- ('freshObjects') are where it's let go: returned, kept, or given to a
-- call other than one that only gives it back ('releasedAt'). A field it
-- doesn't mention is as memory starts: taken as zeros, as structs start.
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
    -- A condition that is the variable says only whether it's nullptr.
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

-- | Unions, and the structs given something but zeros where they're made:
-- what any of their fields is may be anything.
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

-- | A statement's expressions, all the way down, but not the statements
-- inside it: those are their own CFG nodes.
statementExprs :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
statementExprs n@(Fix node) = n : case node of
    IfStmt c _ _    -> statementExprs c
    WhileStmt c _   -> statementExprs c
    DoWhileStmt _ c -> statementExprs c
    ForStmt i _ _ _ -> statementExprs i
    SwitchStmt c _  -> statementExprs c
    CompoundStmt _  -> []
    _               -> concatMap statementExprs (toList node)

-- | Struct fields given values by initialisers outside functions, which
-- aren't followed: the pointer fields of the struct and of the structs in
-- it.
initialisedFields :: Env -> C.Node (Lexeme Text) -> [(Text, Text)]
initialisedFields env (Fix node) = case node of
    FunctionDefn{} -> []
    VarDeclStmt (Fix (VarDecl ty _ _)) (Just ini@(Fix InitialiserList{})) -> given (typeOfDecl ty) ini ++ rest
    CompoundLiteral ty ini -> given (typeOfDecl ty) ini ++ rest
    _ -> rest
  where
    rest = concatMap (initialisedFields env) (toList node)
    given ty ini = [ key | not (zeroInitialiser ini), (key, _) <- initialiserFields env ty Nothing ]

-- | The pointer fields of a struct an initialiser gives values, by struct
-- and field, with what each is given where that can be told: by the order
-- the fields are declared in, through the structs in it given their own.
-- Zeros make a pointer nullptr, which says nothing of a size. Fields not
-- given anything are zeros.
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

-- | Pairs that outlive a function and can't be shown to hold where it ends
-- without a return statement.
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

-- | Needs without those another one covers: the untouched sum with a bigger
-- number.
pruneNeeds :: [Lin] -> [Lin]
pruneNeeds needs = nub [ n | n <- needs, not (any (covers n) needs) ]
  where
    covers n m = linVars m == linVars n && linConst m > linConst n

-- | What fails in a function where something can't be shown, if anything is
-- worked out from it: what it needs of its callers.
summaryFailures :: Function -> [(Facts, C.Node (Lexeme Text))] -> [Failure]
summaryFailures fn stmts
    | fnClosed fn || fnDirect fn = concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ]
    | otherwise = []

-- | The symbol for how many elements a buffer parameter has.
sizeName :: Text -> Text
sizeName p = "size(" <> p <> ")"

-- | What a function every call to which is by its name needs of the buffers
-- it's given: what its calls need of one, less what it's taken off it, in
-- the parameters it doesn't change.
needsOf :: Function -> [Failure] -> Map Int [Lin]
needsOf fn failures
    | not (fnDirect fn) = Map.empty
    | otherwise = Map.map pruneNeeds $ Map.fromListWith (++)
        [ (k, [need'])
        | fl <- failures
        , Just (size, needed) <- [flDeficit fl]
        , (k, p) <- zip [0 ..] (fnArgs fn)
        , Map.lookup (sizeName p) (linVars size) == Just 1
        , let need = needed `linMinus` (size `linMinus` linVar (sizeName p))
        , Just need' <- [byPosition fn need]
        ]

-- | A sum of a function's parameters, by their positions (@#k@).
byPosition :: Function -> Lin -> Maybe Lin
byPosition fn (Lin vars c) = (`Lin` c) . Map.fromList <$> traverse (\(v, n) -> (\k -> ("#" <> T.pack (show k), n)) <$> Map.lookup v (fnParams fn)) (Map.toList vars)

-- | Where a function returning @bool@ may return true, what its integer
-- parameters it doesn't change are: of each, what all those places allow.
trueRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Map Int Range)
trueRanges fn stmts = do
    trues <- trueFacts fn stmts
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange (fnCtx fn) p fs | fs <- trues ])
        | (p, k) <- Map.toList (fnParams fn) ]

-- | Where a function returning a pointer may return what isn't nullptr,
-- what its integer parameters it doesn't change are: of each, what all
-- those places allow.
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

-- | What's known where a function returning @bool@ returns true, if it
-- may: what it returns holds there.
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

-- | Sums of what a function is given that it has made sure of where it
-- says it did what it was asked ('succeededFacts'): of the integer
-- parameters it doesn't change, and of places fields and pointers lead to
-- from the pointer parameters it doesn't change, as they are when it
-- returns. Each with the least it is at all those places.
madeSums :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [(Map ParamPlace Integer, Integer)]
madeSums fn stmts = placeSums fn (const True) <$> succeededFacts fn stmts

-- | Sums of places a function leaves wherever it ends ('endFacts'), as
-- 'madeSums' finds them: those with a place it stores to, as the others
-- are as they were.
leavesSums :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> [(Map ParamPlace Integer, Integer)]
leavesSums fn cfg stmts = case endFacts fn cfg stmts of
    []   -> []
    ends -> placeSums fn (any (`elem` storedPlaces (fnCtx fn) (fnDefn fn)) . Map.keys) ends

-- | Sums of places fields and pointers lead to from a function's
-- parameters, and of the integer parameters it doesn't change, that hold
-- in all of some facts: what's said of them, what one is made from
-- another, and how far a place it stores to is from the others, which may
-- follow only from its locals: those wanted, each with the least it is in
-- all of them.
placeSums :: Function -> (Map Text Integer -> Bool) -> [Facts] -> [(Map ParamPlace Integer, Integer)]
placeSums fn wanted facts =
    [ (placed, minimum bounds)
    | (g, apart) <- Map.toList sums
    , wanted g
    -- How far apart two places are may need all that's known together.
    , let least = if apart then provedLower else lowerLin
    , Just bounds <- [traverse (\fs -> least fs (Lin g 0)) facts]
    , Just placed <- [Map.fromList <$> traverse (\(v, n) -> (\pl -> (pl, n)) <$> paramPlace fn v) (Map.toList g)]
    ]
  where
    places = Set.toList $ Set.fromList
        [ v
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , v <- concatMap Map.keys (Map.keys ineqs) ++ concat [ [v, w] | (v, (w, _)) <- Map.toList linear ]
        , isJust (paramPlace fn v) ]
    sums = Map.fromListWith (&&) $
        [ (g, False)
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , g <- Map.keys ineqs ++ concat [ [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] | (v, (w, _)) <- Map.toList linear, v /= w ]
        , all (isJust . paramPlace fn) (Map.keys g) ]
        ++ [ (g, True) | v <- places, v `elem` stored, w <- places, v /= w, g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] ]
    stored = storedPlaces (fnCtx fn) (fnDefn fn)

-- | How a function changes the integer places it stores to where it says
-- it did what it was asked ('envMadeChanges'): the new value less what it
-- was where it started, less nothing or one integer parameter, at least
-- and at most what all those places allow.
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

-- | The integer places from a function's pointer parameters that it
-- stores to: what 'entryVar' keeps where it starts.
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

-- | What a function leaves the integer places fields and pointers lead to
-- from the pointer parameters it doesn't change at, wherever it ends (past
-- what a return evaluates): of each, what all those places allow.
leavesOf :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> Map ParamPlace Range
leavesOf fn cfg stmts = Map.fromList
    [ (pl, r)
    | not (null ends)
    , (n, info) <- Map.toList (fcPaths ctx)
    , Just t <- [piType info >>= integerType env]
    , Just pl@(ParamPlace _ (_ : _)) <- [paramPlace fn n]
    , let r = foldr1 hull [ placeRange ctx n fs | fs <- ends ]
    , r /= itCanHold t
    , r /= unknownRange
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    ends = endFacts fn cfg stmts

-- | What's known wherever a function ends: past what each return
-- evaluates, and at the end of a block it falls off.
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

-- | What the integers the pointers a function only stores to point to are
-- where it says it did what it was asked ('succeededFacts'): of each, what
-- all those places allow.
madeStores :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Int Range
madeStores fn stmts = fromMaybe Map.empty $ do
    succeeded <- succeededFacts fn stmts
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange (fnCtx fn) name fs | fs <- succeeded ])
        | (p, k) <- Map.toList (fnStores fn)
        , Just name <- [placeName (fnCtx fn) (Path p [Deref])]
        ]

-- | A parameter the function doesn't change, or a place fields and
-- pointers lead to from one, by the parameter's position.
paramPlace :: Function -> Text -> Maybe ParamPlace
paramPlace fn v = case Map.lookup v (fnParams fn) of
    Just k -> Just (ParamPlace k [])
    Nothing -> do
        Path root steps <- piPath <$> Map.lookup v (fcPaths (fnCtx fn))
        k <- Map.lookup root (fnParams fn)
        ParamPlace k <$> paramSteps (fnParams fn) steps

-- | What's known where a function says it did what it was asked: where it
-- returns true, for one returning @bool@, 0, for one returning an
-- integer, or what isn't nullptr, for one returning a pointer.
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

-- | The pointers a function is given the addresses of (@T **@ parameters)
-- that it leaves as they were wherever it may say it failed: where it may
-- return false, for one returning @bool@, or what isn't 0, for one
-- returning an integer. Nothing on a way to such a return may store to
-- one, take an address in what it's in, or call what may change it.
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
        -- The statements are the nodes' in order ('statementFacts').
        nodeIds = concatMap (\nd -> cfgNodeId nd <$ cfgStmts nd) (Map.elems cfg)
        ends = nubOrd [ i | (i, (fs, Fix (Return (Just e)))) <- zip nodeIds stmts, fs /= Unreached, mayFail fs e ]
        candidates =
            [ (pl, info)
            | (n, info) <- Map.toList (fcPaths ctx)
            , Just pl@(ParamPlace k [Deref]) <- [paramPlace fn n]
            , k `elem` addresses
            ]
    guard (not (null ends) && not (null candidates))
    -- Everything on a way to a failing return, in the nodes that reach one:
    -- what's stored to, what addresses are taken of, and what calls do.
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
    -- A store to the place, or to what may be it: a path of its type.
    mayBe info (path, ty) = case path of
        Just q | q == piPath info -> True
        Just (Path _ [])          -> False
        _                         -> fromMaybe True ((==) <$> ty <*> piType info)

-- | The buffers fields and pointers lead to from the pointer parameters a
-- function doesn't change, and how many elements it has made each have
-- where it says it did ('succeededFacts'): a sum of the integer parameters
-- it doesn't change that each has at least everywhere it says so, or is at
-- most 0 where it's nullptr.
madeSizes :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map ParamPlace Lin
madeSizes fn stmts = fromMaybe Map.empty $ do
    succeeded <- succeededFacts fn stmts
    let candidates = Map.fromListWith (++)
            [ (n, [base])
            | fs <- succeeded
            , n <- Map.keys (fcPaths (fnCtx fn))
            , Just (Size base) <- [sizeAt fs n]
            , isJust (byPosition fn base)
            -- None says nothing.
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
    -- A buffer from where it starts.
    sizeAt fs n = case fs of
        Facts{fPointers = ps, fInts = is}
            | Just (Pointer _ size) <- Map.lookup n ps
            , Map.lookup (offsetVar n) is == Just (exactly 0) -> Just size
        _ -> Nothing
    holds n l fs = case sizeAt fs n of
        Just (Size s)    -> maybe False (>= 0) (lowerLin fs (s `linMinus` l))
        Just NullPointer -> maybe False (<= 0) (upperLin fs l)
        _                -> False

-- | What a function every call to which is by its name needs of how its
-- integer parameters relate: what's short, when it's a sum of more than one
-- of them (or one so many times), must be at least 0.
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

-- | What a function needs of the integer parameters it doesn't change: of
-- a closed one, the least each must be for its calls to be big enough; of
-- one every call to which is by its name, the bounds on one parameter that
-- what's short comes to.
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
    -- What's short is at least 0: n * v + c >= 0.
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

-- | What a function every call to which is by its name needs of what the
-- pointers to integers it only stores to point to where it starts: of one
-- it starts a local as, the most that local can be where it's first used
-- for what a buffer of a fixed size has room for.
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

-- | What a function's calls to static functions whose every caller can be
-- seen give their integer parameters (by position).
givenTo :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Text (Map Int Range)
givenTo fn stmts = Map.fromListWith (Map.unionWith hull)
    [ (callee, Map.fromList [ (k, fromMaybe (convertedRange ctx fs (Just t) arg) (mfilter (`within` itCanHold t) (stored arg)))
                            | (k, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
                            , Just t <- [integerType env (paramType param)] ])
    | (facts, stmt) <- stmts
    -- The condition was evaluated where it's made, not in each branch.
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
    -- For an argument reading a value field of the same object: the values
    -- stored with this function, and those stored with any callback.
    -- Otherwise the facts at the call decide.
    storedWith b st g arg = do
        (b', st', v) <- fieldAt env (fcTypes ctx) arg
        guard (st' == st && showNodePlain (unParen b) == showNodePlain (unParen b'))
        guard (Set.notMember g (rdNamed (envRegistered env)))
        values <- Map.map (foldl1 hull . Map.elems) <$> Map.lookup (st, v) (envStored env)
        r <- Map.lookup (Just g) values
        return (maybe r (hull r) (Map.lookup Nothing values))
    -- For a copy of a callback ('planCopies'): the values from the place of
    -- the copy, together with values from places the plan doesn't know. If
    -- the place doesn't store the field, the values from all places.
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

-- | A call through a callback field of an object ('envRegistered'). Gives
-- the object and the struct.
dispatchedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text)
dispatchedCall ctx f = do
    (b, st, cb) <- fieldAt env (fcTypes ctx) f
    guard (maybe False (Set.member cb) (Map.lookup st (rdStructs (envRegistered env))))
    _ <- pathOf (unParen b)
    return (b, st)
  where
    env = fcEnv ctx

-- | The function a call by name goes to. A copy calls the copy of the
-- callee planned for the call.
routedCall :: Function -> C.Node (Lexeme Text) -> Text -> Text
routedCall fn f name = case f of
    Fix (VarExpr (L (C.AlexPn offset _ _) _ _)) | Just key <- Map.lookup offset (fnCallees fn) -> key
    _ -> name

-- | A branch condition put in at the start of the branch. The condition was
-- already worked out where it is.
isAssumed :: C.Node (Lexeme Text) -> Bool
isAssumed (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _)))) = "__tokstyle_assume_" `T.isPrefixOf` f
isAssumed _ = False

-- | The sums stored with a callback ('envStoredSums') given to each function
-- a call through an object may be, over the parameters given fields of that
-- object. A sum holds if every place storing a value field in the sum knows
-- the sum. A copy ('planCopies') counts the place of the copy and the places
-- the plan doesn't know, if the place of the copy stores the fields.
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
    -- The places storing any of the fields with this function, or with any.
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

-- | Sums known where a function stores a callback ('envStoredSums'), by
-- struct and place: of the value fields stored, and of fields of the object
-- stored that only grow ('envGrowing'), where the value is below them. Each
-- has a value field: a sum over the object alone isn't stored. They
-- still hold where the callback is called if every function storing a
-- callback in the struct stores those value fields, and the object field is
-- only stored with a callback ('rdKept').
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
    -- Growing fields don't wrap round if stores stay below the top of the
    -- type. Without stores, a field keeps the value it starts with.
    growing st f = Set.member (st, f) (envGrowing env) && fromMaybe False (do
        t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
        top <- rHigh (itCanHold t)
        return (maybe True (maybe False (< top) . rHigh) (Map.lookup (st, f) (envFieldRanges env))))

-- | The values a function stores in the integer value fields of objects
-- holding a callback ('envRegistered'). A call to a function that stores a
-- callback records the arguments under that callback, and a field the call
-- doesn't store as unknown. A value stored alone, or stored directly in this
-- function, counts for any callback ('Nothing'). Stores from the parameters
-- of this function are left to its callers, where a registration covers
-- them.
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
    -- The callers record the stores from parameters.
    fromParams = Set.fromList $
        [ (st, v, j) | (st, _, vals, _) <- Map.findWithDefault [] own (rdRegisters reg), (v, j) <- Map.toList vals ]
        ++ [ (st, v, j) | ((st, v), j) <- Map.findWithDefault [] own (rdAlone reg) ]
    fromStores =
        [ ((st, v), Nothing, storeSite own l, range)
        | (facts, stmt) <- stmts
        , facts /= Unreached
        , e <- concatMap subnodes (statementExprs stmt)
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

-- | The copies of callbacks, and of the functions they pass stored values
-- on to ('doc/project/callbacks.md'). A callback stored with values at two to
-- four places gets a copy per place. A closed function called by name from a
-- copy, with an argument made from the parameters of the callback, gets a
-- copy per such call, if that makes four or fewer. The places come from the
-- values the functions store ('callbackValues'). The callbacks with copies are
-- superseded: the copies are analysed instead.
planCopies :: Env -> Map (Text, Text) (Map (Maybe Text) (Map Text Range)) -> [Function] -> (Map Text [(Text, Text)], [Function], [Function])
planCopies env stored fns = (callbackCopies, map supersede fns, concat (Map.elems copiesOf) ++ calleeCopies)
  where
    reg = envRegistered env
    targets = Set.fromList (concat (Map.elems (envThrough env)))
    defs = Map.fromListWith (flip (++)) [ (fnName fn, [fn]) | fn <- fns ]
    -- Map each callback called through a pointer to the places that store a
    -- field passed to it, with it or with any callback.
    sitesOf = Map.fromListWith Set.union
        [ (g, Set.fromList (Map.keys sitesG ++ maybe [] Map.keys (Map.lookup Nothing byCb)))
        | (k, byCb) <- Map.toList stored
        , Set.member k passed
        , (Just g, sitesG) <- Map.toList byCb
        , Set.member g targets
        , Set.notMember g (rdNamed reg)
        ]
    -- Value fields read from the object of the callback at its calls.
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
    -- The calls in a callback to closed functions by name, with an
    -- argument made from its parameters: offset and callee.
    passing fn =
        [ (offset, h)
        | Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn offset _ _) _ h))) args) <- subnodes (fnDefn fn)
        , h /= fnName fn
        , Set.member h (envClosed env)
        , Map.member h defs
        , any (\a -> isJust (exprType (fnCtx fn) a >>= integerType env) && any (`Set.member` tainted fn) (valueVars a)) args
        ]
    -- The integer parameters, and locals given numbers made from them.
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
    -- The variables a number is made from by arithmetic: not those it's
    -- looked up with or a call is given.
    valueVars (Fix e) = case e of
        VarExpr (L _ _ v) -> [v]
        ParenExpr x       -> valueVars x
        CastExpr _ x      -> valueVars x
        UnaryExpr _ x     -> valueVars x
        BinaryExpr x _ y  -> valueVars x ++ valueVars y
        TernaryExpr _ x y -> valueVars x ++ valueVars y
        _                 -> []
    -- Calls from the copies to each callee, kept if there are four or
    -- fewer.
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

-- | A place that stores values with callbacks ('callbackValues'): the
-- function, and where in it the call or the store is.
storeSite :: Text -> C.Node (Lexeme Text) -> Text
storeSite fn n = fn <> "@" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn n)

-- | The table slots that callbacks are stored at, per struct of the table
-- ('rdRegisters'), from the calls this function makes to functions storing
-- callbacks. A function value without a name goes in 'Nothing': it may be
-- any callback. A callback stored without a slot may be at any slot.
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

-- | Sums of what the calls a function makes to each of those give it,
-- known to be at least a bound where all of them are made ('callSums'). A
-- call through an object holding a callback also gives each possible callee
-- the sums stored with the callback ('storedSumsAt'). A call from a copy
-- goes to the copy planned for the call.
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

-- | Sums the facts at a call know of the caller's variables and places, at
-- least a bound, over the parameters (an integer argument that's a variable
-- plus a constant) and places fields and pointers lead to from them (a
-- pointer argument with a path).
callSums :: FunctionCtx Text -> Facts -> Signature -> [C.Node (Lexeme Text)] -> Map (Map ParamPlace Integer) Integer
callSums ctx fs sig args =
    let given = concat (zipWith3 placesGiven [0 ..] (sigParams sig ++ repeat Nothing) args)
        places = Map.fromList given
        -- Places given the same variable are the same.
        alike =
            [ (Map.fromList [(pa, 1), (pb, -1)], db - da)
            | ps <- Map.elems (Map.fromListWith (++) [ (v, [p]) | (v, p) <- given ])
            , (pa, da) <- ps
            , (pb, db) <- ps
            , pa /= pb
            ]
        -- What each is at least and at most.
        bounds =
            [ sumOf
            | (v, (pl, d)) <- given
            , let r = intersectRange (Map.findWithDefault unknownRange v (fInts fs)) (rangeOfLin fs (linVar v))
            , sumOf <- [ (Map.singleton pl 1, lo - d) | Just lo <- [rLow r] ] ++ [ (Map.singleton pl (-1), d - hi) | Just hi <- [rHigh r] ]
            ]
        -- How integer arguments relate to each other and to the places
        -- given, where the facts show it without saying it.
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
        -- Two integer arguments, or one and a place said in a sum with
        -- it or known to be one number.
        related va vb = Map.member vb integerArgs || isJust (fixed' vb) || Set.member (va, vb) together
        integerArgs = Map.fromList [ (v, ()) | (v, (ParamPlace _ [], _)) <- given ]
        together = Set.fromList [ (x, y) | g <- Map.keys (fIneqs fs), x <- Map.keys g, y <- Map.keys g, x /= y ]
        fixed' v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
            _                                           -> Nothing
        -- A variable known to be one number is that number.
        fixed v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi, Map.notMember v places -> Just lo
            _                                                                  -> Nothing
    in Map.fromListWith max $ alike ++ bounds ++ apart ++
        [ (placed, b - sum [ n * d | (v, n) <- Map.toList g, Just (_, d) <- [Map.lookup v places] ] - sum [ n * k | (v, n) <- Map.toList g, Just k <- [fixed v] ])
        | (g, b) <- Map.toList (fIneqs fs)
        , let unfixed = [ vn | vn@(v, _) <- Map.toList g, isNothing (fixed v) ]
        , Just placed <- [Map.filter (/= 0) . Map.fromListWith (+) <$> traverse (\(v, n) -> (\(pl, _) -> (pl, n)) <$> Map.lookup v places) unfixed]
        , not (Map.null placed)
        ]
  where
    env = fcEnv ctx
    -- The caller's variables and places an argument is, with how much more
    -- than the parameter each is.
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
    -- What an argument is a path to, and what's added to go through it: a
    -- pointer to one place goes to that place.
    pointedAt arg = case arg of
        Fix (VarExpr (L _ _ v)) | Just place <- Map.lookup v (fcAliases ctx) -> Just (place, [Deref])
        _ -> (\q -> (q, [])) <$> pathOf arg

-- | What a function stores through the pointers to integers it only stores
-- to: the bounds of the values, and how much more than each integer
-- parameter it doesn't change they are at most.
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

-- | What calls store through pointers to integers they're given, of ones
-- that do nothing else with them: what was there, or what they store. Only
-- for a place nothing else in the statement may change, with bounds in
-- terms of what the calls don't change.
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
    -- What the calls may change through their other arguments.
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
                       , maybe False (>= 0) (lowerLin before (u `linMinus` linVar n)) ]
        in foldl' (\acc u -> addIneq (u `linMinus` linVar n) acc) (setRange n (intersectRange (hull old r) (placeRange ctx n fs)) fs) kept

-- | Functions called where not every call can be seen: in a macro (made
-- wherever it's used), or outside a function.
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

-- | Functions a function calls in statements its graph doesn't have.
calledOffGraph :: Analysed -> Set.Set Text
calledOffGraph Analysed{anFunction = fn, anCfg = cfg} = Set.fromList [ f | (pos, f) <- callsOf [fnDefn fn], not (Set.member (pos, f) inGraph) ]
  where
    inGraph = Set.fromList (callsOf (concatMap cfgStmts (Map.elems cfg)))
    callsOf nodes = [ (pos, f) | n <- nodes, Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn pos _ _) _ f))) _) <- subnodes n ]

-- | The functions used as values that are called only through pointers
-- the program calls, or by their names, and the function types every call
-- through which it makes, with the functions given as each. Only where
-- nothing else may call: what may call a function or a pointer of a type
-- isn't named elsewhere, and a function is never cast or given to one the
-- program doesn't define, which may call it with anything. C has no other
-- way to put a function where a pointer of another type is.
throughOnly :: Env -> World -> Map Text [Text] -> [(FilePath, [C.Node (Lexeme Text)])] -> (Set.Set Text, Map Text [Text])
throughOnly env world targets files = case world of
    ClosedExcept out | not unseenThrough ->
        let open t = Set.member t out || Set.member t leaked || any (`Set.member` out) (holders t)
            typesOf g = [ t | (t, gs) <- Map.toList targets, g `elem` gs ]
            only = Set.fromList
                [ g
                | g <- concat (Map.elems targets)
                , Set.notMember g out, Set.notMember g escaping
                , all (not . open) (typesOf g) ]
        in (only, Map.filter (\gs -> not (null gs) && all (`Set.member` only) gs) targets)
    _ -> (Set.empty, Map.empty)
  where
    nodes = concatMap snd files
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap subnodes nodes ]
    -- Structs other files may see the fields of.
    shared = Set.fromList [ name | (file, ns) <- files, ".h" `isSuffixOf` file, Fix (Struct (L _ _ name) _) <- concatMap subnodes ns ]
    -- Types values of which are put where a pointer of no function type
    -- goes, or given to a function that isn't known.
    leaked = Set.fromList [ t | (Right t, Nothing) <- slotFlows env nodes ]
    -- Names in a cast, or in what's given to a function the program
    -- doesn't define.
    escaping = foldMap escapes nodes
    escapes (Fix node) = case node of
        CastExpr _ x -> names x <> escapes x
        FunctionCall (Fix (VarExpr (L _ _ f))) args | Set.notMember f defined -> foldMap names args <> foldMap escapes args
        _ -> foldMap escapes node
    names x = Set.fromList [ v | Fix (VarExpr (L _ _ v)) <- subnodes x ]
    -- The fields (of structs other files see), globals and functions a
    -- pointer of a type is had from.
    holders t =
        [ f | (st, fields) <- Map.toList (envStructs env), Set.member st shared, (f, ft) <- Map.toList fields, isPointerTo t ft ]
        ++ [ v | (v, vt) <- Map.toList (envGlobals env), isPointerTo t vt ]
        ++ [ f | (f, sig) <- Map.toList (envFunctions env), isPointerTo t (sigReturn sig) ]
    isPointerTo t ty = let u = resolveType env ty in ctName u == t && ctPointers u >= 1
    -- A call through anything but a name in a macro (or one of its
    -- parameters), or outside a function, may be through any pointer.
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

-- | What every call gives each function, with what calls through a pointer
-- of a type give it ('envThrough'): what all of them give, or nothing
-- where one gives nothing.
givenThrough :: Map Text [Text] -> (v -> v -> v) -> Map Text v -> Map Text v
givenThrough types both given = Map.union (Map.mapMaybe id (Map.fromList [ (g, combined g) | g <- concat (Map.elems types) ])) given
  where
    combined g = case mapMaybe (`Map.lookup` given) (g : [ t | (t, gs) <- Map.toList types, g `elem` gs ]) of
        []     -> Nothing
        v : vs -> Just (foldl' both v vs)

-- | The same of calls through pointers: the types of the pointers.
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

-- | One report for each place signed arithmetic may overflow, of the most
-- it may be: a statement can be in the graph more than once.
overflowsOnce :: [Failure] -> [Failure]
overflowsOnce fls = Map.elems (Map.fromListWith widest [ (flLoc fl, fl) | fl <- fls ])
  where
    widest a b = case (flKind a, flKind b) of
        (Overflows alo ahi least most, Overflows blo bhi _ _) ->
            a { flKind = Overflows (min <$> alo <*> blo) (max <$> ahi <*> bhi) least most }
        _ -> a

-- | A function worked out with the summaries as they were: the graph with
-- its facts, the facts before each statement, and what it tells of the
-- function.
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

-- | What the analyses of functions say of them by name, on top of what was
-- known: a function defined more than once (for each platform) is what all
-- its definitions are. Requirements, relations and needs only grow: one
-- found stays assumed.
namedSummaries :: Env -> [Analysed] -> Env
namedSummaries env analysed = env
    { envReturns = Map.mapMaybe id $ Map.fromListWith (\a b -> min <$> a <*> b) (byName suSize)
    , envReturnsSized = Map.mapMaybe id $ Map.fromListWith (\a b -> a <* guard (a == b)) (byName suSized)
    , envReturnsInto = Map.mapMaybe id $ Map.fromListWith (\a b -> a <* guard (a == b)) (byName suInto)
    , envIntReturns = Map.filter (/= unknownRange) $ Map.mapMaybe id $ Map.fromListWith (\a b -> hull <$> a <*> b) (byName suRange)
    , envAtMost = Map.filter (not . Map.null) $ Map.fromListWith (Map.intersectionWith max) (byName suAtMost)
    , envAtMostUnless = Map.mapMaybe id $ Map.fromListWith bothUnless (byName suAtMostUnless)
    , envBelow = Map.mapMaybe id $ Map.fromListWith (\a b -> a <* guard (a == b)) (byName suBelow)
    , envAtMostPlaces = Map.filter (not . Map.null) $ Map.fromListWith (Map.intersectionWith max) (byName suAtMostPlaces)
    , envFailures = Map.mapMaybe id $ Map.fromListWith (\a b -> (\x y -> nub (x ++ y)) <$> a <*> b) (byName suFailures)
    , envRequires = Map.filter (not . Map.null) $ Map.unionWith (Map.unionWith intersectRange) (envRequires env)
        (Map.fromListWith (Map.unionWith intersectRange) (byName suRequires))
    -- A function defined more than once makes sure of what all its
    -- definitions do.
    , envPointsAtMost = Map.filter (not . Map.null) $ Map.unionWith (Map.unionWith min) (envPointsAtMost env)
        (Map.fromListWith (Map.unionWith min) (byName suPointsAtMost))
    , envTrue = Map.mapMaybe id $ Map.fromListWith (\a b -> Map.intersectionWith hull <$> a <*> b) (byName suTrue)
    , envNonNull = Map.filter (not . Map.null) $ Map.mapMaybe id $ Map.fromListWith (\a b -> Map.intersectionWith hull <$> a <*> b) (byName suNonNull)
    , envMadeSums = Map.filter (not . null) $ Map.mapMaybe id $ Map.fromListWith (\a b -> bothSums <$> a <*> b) (byName suMadeSums)
    -- A function defined more than once changes places as all its
    -- definitions do.
    , envMadeChanges = Map.filter (not . null) $ Map.mapMaybe id $ Map.fromListWith (\a b -> intersect <$> a <*> b) (byName suMadeChanges)
    , envMadeStores = Map.filter (not . Map.null) $ Map.fromListWith (Map.intersectionWith hull) (byName suMadeStores)
    , envLeaves = Map.filter (not . Map.null) $ Map.fromListWith (Map.intersectionWith hull) (byName suLeaves)
    , envLeavesSums = Map.filter (not . null) $ Map.fromListWith bothSums (byName suLeavesSums)
    , envKeptOnFail = Map.filter (not . null) $ Map.fromListWith intersect (byName suKeptOnFail)
    , envCounted = Map.filter (not . null) $ Map.fromListWith intersect (byName suCounted)
    , envMadeSizes = Map.filter (not . Map.null) $ Map.fromListWith (\a b -> Map.mapMaybe id (Map.intersectionWith (\x y -> x <$ guard (x == y)) a b)) (byName suMadeSizes)
    , envRelations = Map.filter (not . null) $ Map.unionWith (\a b -> nub (a ++ b)) (envRelations env)
        (Map.fromListWith (++) (byName suRelations))
    , envNeeds = Map.filter (not . Map.null) $ Map.unionWith (Map.unionWith (\a b -> pruneNeeds (a ++ b))) (envNeeds env)
        (Map.fromListWith (Map.unionWith (\a b -> pruneNeeds (a ++ b))) (byName suNeeds))
    -- What every definition may store.
    , envStores = Map.filter (not . Map.null) $ Map.fromListWith (Map.intersectionWith (\(r1, m1) (r2, m2) -> (hull r1 r2, Map.intersectionWith max m1 m2)))
        (byName suOut)
    }
  where
    -- A superseded function says nothing: its copies say it ('planCopies').
    -- Nor does one no call to which is reached.
    byName f = [ (fnName fn, f (anSummary a)) | a <- analysed, let fn = anFunction a, not (fnSuperseded fn), Set.notMember (fnKey fn) (envUnreached env) ]
    bothSums a b = Map.toList (Map.intersectionWith min (Map.fromList a) (Map.fromList b))
    bothUnless a b = do
        (k, m) <- a
        (k', m') <- b
        guard (k == k')
        let both = Map.intersectionWith max m m'
        (k, both) <$ guard (not (Map.null both))

-- | The names whose summaries differ.
namedChanges :: Env -> Env -> Set.Set Text
namedChanges a b = Set.unions
    [ changedKeys (envReturns a) (envReturns b)
    , changedKeys (envReturnsSized a) (envReturnsSized b)
    , changedKeys (envReturnsInto a) (envReturnsInto b)
    , changedKeys (envIntReturns a) (envIntReturns b)
    , changedKeys (envAtMost a) (envAtMost b)
    , changedKeys (envAtMostUnless a) (envAtMostUnless b)
    , changedKeys (envBelow a) (envBelow b)
    , changedKeys (envAtMostPlaces a) (envAtMostPlaces b)
    , changedKeys (envMadeSizes a) (envMadeSizes b)
    , changedKeys (envKeptOnFail a) (envKeptOnFail b)
    , changedKeys (envMadeStores a) (envMadeStores b)
    , changedKeys (envLeaves a) (envLeaves b)
    , changedKeys (envLeavesSums a) (envLeavesSums b)
    , changedKeys (envFailures a) (envFailures b)
    , changedKeys (envRequires a) (envRequires b)
    , changedKeys (envPointsAtMost a) (envPointsAtMost b)
    , changedKeys (envRelations a) (envRelations b)
    , changedKeys (envTrue a) (envTrue b)
    , changedKeys (envMadeSums a) (envMadeSums b)
    , changedKeys (envNeeds a) (envNeeds b)
    , changedKeys (envStores a) (envStores b)
    ]

changedKeys :: (Ord k, Eq v) => Map k v -> Map k v -> Set.Set k
changedKeys a b = Set.filter (\k -> Map.lookup k a /= Map.lookup k b) (Map.keysSet a <> Map.keysSet b)

-- | Works out functions callees first, so that most are worked out with
-- what's known of what they call; each name's summaries are put in as soon
-- as its definitions so far are worked out. A function worked out before
-- something it uses was known (its own needs, or what it calls round a
-- cycle) is worked out again at the end. One worked out before, with what
-- it took from the summaries then, is kept if that's the same and nothing
-- else it uses has changed.
calleesFirst :: Env -> [(Function, Set.Set Text)] -> (Int -> Bool) -> Map Int (Analysed, [Named]) -> (Map Int (Analysed, [Named]), Env)
calleesFirst env0 functionsUsing changedFor before = (Map.mapWithKey again done, envDone)
  where
    functions = map fst functionsUsing
    -- Summaries change for functions of the program only.
    uses = Map.fromList (zip [0 :: Int ..] (map (Set.filter (`Map.member` byName) . snd) functionsUsing))
    fnAt = Map.fromList (zip [0 :: Int ..] functions)
    again i (a, seen)
        | seen /= now = (analysedWith envDone (fnAt Map.! i), now)
        | otherwise = (a, seen)
      where
        now = inputs envDone i
    -- What a function's analysis takes from the summaries: those of what it
    -- names, but of its own only what it assumes of itself (unless it calls
    -- itself).
    inputs env i =
        let fn = fnAt Map.! i
            own = fnName fn
            others = [ namedOf env n | n <- Set.toList (Map.findWithDefault Set.empty i uses), n /= own || fnSelfCalling fn ]
        in assumedOf env own : others
    indexed = zip [0 :: Int ..] functions
    byName = Map.fromListWith (++) [ (fnName fn, [i]) | (i, fn) <- indexed ]
    -- Everything a function names that's a function, called or not.
    callees i = concat [ Map.findWithDefault [] f byName | f <- Set.toList (Map.findWithDefault Set.empty i uses), f /= fnName (fnAt Map.! i) ]
    order = Graph.flattenSCCs (Graph.stronglyConnComp [ ((i, fn), i, callees i) | (i, fn) <- indexed ])
    (done, envDone) = foldl' step (Map.empty, env0) order
    step (soFar, env) (i, fn) =
        let seen = inputs env i
            a = case Map.lookup i before of
                Just (b, seen') | not (changedFor i), seen' == seen -> b
                _ -> analysedWith env fn
            soFar' = Map.insert i (a, seen) soFar
            name = fnName fn
            defs = [ d | j <- Map.findWithDefault [] name byName, Just (d, _) <- [Map.lookup j soFar' <|> Map.lookup j before] ]
            named = namedSummaries env defs
            put field = Map.union (field named) (Map.delete name (field env))
        in ( soFar'
           , env { envReturns      = put envReturns
                 , envReturnsSized = put envReturnsSized
                 , envReturnsInto  = put envReturnsInto
                 , envIntReturns   = put envIntReturns
                 , envAtMost       = put envAtMost
                 , envAtMostUnless = put envAtMostUnless
                 , envBelow        = put envBelow
                 , envFailures     = put envFailures
                 , envRequires     = put envRequires
                 , envPointsAtMost = put envPointsAtMost
                 , envTrue         = put envTrue
                 , envNonNull      = put envNonNull
                 , envMadeSums     = put envMadeSums
                 , envMadeChanges  = put envMadeChanges
                 , envAtMostPlaces = put envAtMostPlaces
                 , envMadeSizes    = put envMadeSizes
                 , envKeptOnFail   = put envKeptOnFail
                 , envCounted      = put envCounted
                 , envMadeStores   = put envMadeStores
                 , envLeaves       = put envLeaves
                 , envLeavesSums   = put envLeavesSums
                 , envRelations    = put envRelations
                 , envNeeds        = put envNeeds
                 , envStores       = put envStores
                 }
           )

-- | Everything known of a name's summaries, to tell whether it changed.
data Named = Named
    (Maybe Integer) (Maybe Range) (Maybe (Map Int Integer)) (Maybe [Range]) (Maybe (Map Int Range))
    (Maybe [Lin]) (Maybe (Map Int Range)) (Maybe (Map Int [Lin])) (Maybe (Map Int (Range, Map Int Integer)))
    (Maybe [(Map ParamPlace Integer, Integer)]) (Maybe (Map ParamPlace Integer)) (Maybe (Map ParamPlace Lin))
    (Maybe (Integer, Map Int Integer)) (Maybe Int) (Maybe (Map Int Integer)) (Maybe (Map Int Range))
    (Maybe (Map ParamPlace Range)) (Maybe [ParamPlace]) (Maybe [ParamPlace]) (Maybe (Map Int Range))
    (Maybe [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]) (Maybe Lin) (Maybe (Int, Lin))
    (Maybe [(Map ParamPlace Integer, Integer)])
    deriving (Eq)

-- | What a function assumes of itself where it starts.
assumedOf :: Env -> Text -> Named
assumedOf env name = Named Nothing Nothing Nothing Nothing (Map.lookup name (envRequires env))
    (Map.lookup name (envRelations env)) Nothing (Map.lookup name (envNeeds env)) Nothing Nothing Nothing Nothing Nothing Nothing
    (Map.lookup name (envPointsAtMost env)) Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing

namedOf :: Env -> Text -> Named
namedOf env name = Named
    (get envReturns) (get envIntReturns) (get envAtMost) (get envFailures) (get envRequires)
    (get envRelations) (get envTrue) (get envNeeds) (get envStores) (get envMadeSums) (get envAtMostPlaces) (get envMadeSizes)
    (get envAtMostUnless) (get envBelow) (get envPointsAtMost) (get envMadeStores) (get envLeaves) (get envKeptOnFail) (get envCounted) (get envNonNull)
    (get envMadeChanges) (get envReturnsSized) (get envReturnsInto) (get envLeavesSums)
  where
    get :: (Env -> Map Text v) -> Maybe v
    get field = Map.lookup name (field env)

-- | Checks every call to a function with array parameters that have a size.
checkBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizes = checkBufferSizesWith OpenWorld

checkBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizesWith world = sizeErrors . analyseBufferSizesWith world

-- | How many times round the summary loop goes before what it hoped of
-- fields is given up on: what calls give goes down a chain of calls one
-- function a time round.
summaryRounds :: Int
summaryRounds = 30

-- | Where the summary loop is with integer fields' ranges: hoping, checking
-- them each time round with what to fall back on, falling back on that, or
-- as they're known.
data FieldPhase
    = FirstRound
    | Checking (Map (Text, Text) Range) (Set.Set (Text, Text)) (Map (Text, Text) Integer)
      -- ^ What's known from the first time round, and the fields taken to
      -- be what they're given since, each once.
    | FallingBack (Map (Text, Text) Range)
    | Safe

-- | Every function's analysis.
data Sizes = Sizes
    { szAnalysed  :: [Analysed]
    , szSummaries :: Summaries
    , szClosed    :: Set.Set Text
      -- ^ The functions every call to which is seen.
    }

-- | The functions every call to which is seen.
sizeClosed :: Sizes -> Set.Set Text
sizeClosed = szClosed

-- | Where each function may store, worked out once for every check.
sizeSummaries :: Sizes -> Summaries
sizeSummaries = szSummaries

sizeErrors :: Sizes -> [ErrorInfo p]
sizeErrors Sizes{szAnalysed = analysed} = nubOrdOn (\e -> show (errLoc e, errContext e, errType e))
    -- The same report from code checked more than once (a loop written
    -- out, a copy of a function) is one report.
    [ failureError (fnFile fn) fl
    | Analysed{anFunction = fn, anCfg = cfg, anFacts = stmts} <- analysed
    , fl <- concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ] ++ endFailures fn cfg
         ++ overflowsOnce (concat [ overflowFailures (fnCtx fn) facts stmt | (facts, stmt) <- stmts ])
    ]

-- | What's known in a statement: the least and the most an integer
-- variable or path is, where an expression starts (past what's checked
-- before it there: the left of @&&@, @||@ and @?:@), or else before the
-- statement; and the least elements a pointer expression in it has.
data Known = Known
    { knownLeast    :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownMost     :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownElements :: C.Node (Lexeme Text) -> Maybe Integer
    }

-- | What's known in each statement of each function: by the function's
-- file and where its name is, then the statement's block and place in it.
leastBefore :: Sizes -> Map (FilePath, C.AlexPosn) (Map (Int, Int) Known)
leastBefore Sizes{szAnalysed = analysed} = Map.fromListWith (Map.unionWith eitherCopy)
    [ ((fnFile fn, pos), Map.fromList [ (key, knownIn (fnCtx fn) facts stmt) | (key, (facts, stmt)) <- zip keys stmts, facts /= Unreached ])
    | Analysed{anFunction = fn, anCfg = cfg, anFacts = stmts} <- analysed
    -- A superseded function isn't analysed. The copies ('planCopies') are.
    , not (fnSuperseded fn)
    , Just (L pos _ _) <- [fcLoc (fnCtx fn)]
    , let keys = [ (cfgNodeId n, i) | n <- Map.elems cfg, i <- [0 .. length (cfgStmts n) - 1] ]
    ]
  where
    -- Facts from one copy don't hold in the others. Bounds every copy
    -- reaching a statement knows hold there.
    eitherCopy a b = Known
        { knownLeast = \pos v -> min <$> knownLeast a pos v <*> knownLeast b pos v
        , knownMost = \pos v -> max <$> knownMost a pos v <*> knownMost b pos v
        , knownElements = \e -> min <$> knownElements a e <*> knownElements b e
        }
    knownIn ctx facts stmt =
        let evaluated = evaluatedWithFacts ctx facts stmt
            at = Map.fromListWith both
                [ (p, least ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            atMost = Map.fromListWith (\f g v -> max <$> f v <*> g v)
                [ (p, most ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            factsAt e = fromMaybe facts (listToMaybe [ fs | (fs, _, e') <- evaluated, e' == e ])
        in Known
            { knownLeast = \pos -> fromMaybe (least ctx facts) (pos >>= (`Map.lookup` at))
            , knownMost = \pos -> fromMaybe (most ctx facts) (pos >>= (`Map.lookup` atMost))
            , knownElements = \e -> let fs = factsAt e in sizeOf ctx fs e >>= lowerBound fs
            }
    -- Expressions from one place in a macro, where it's used more than once.
    both f g v = min <$> f v <*> g v
    least _ Unreached _ = Nothing
    least ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rLow (placeRange ctx v facts), lowerLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (maximum ks)
    most _ Unreached _ = Nothing
    most ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rHigh (placeRange ctx v facts), upperLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (minimum ks)

-- | How many calls deep what a call names in what it's given is followed.
callPlaceRounds :: Int
callPlaceRounds = 4

-- | The lengths and counts of pairs each function names in what its
-- parameters it doesn't change lead to ('envCallPlaces').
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

-- | What calls there are that the program doesn't show.
data World
    = OpenWorld
      -- ^ Any function that isn't static may be called from elsewhere.
    | ClosedExcept (Set.Set Text)
      -- ^ Only these may be: every call of every other function is in it.
    deriving (Show, Eq)

analyseBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizes = analyseBufferSizesWith OpenWorld

analyseBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizesWith world parsed =
    let files = scopeMacros (copiesPerTable (desugar parsed))
        env0 = withKeeps (withHeld (concatMap snd files) (collectEnv (concatMap snd files)))
        withKeeps e = e { envKeeps = keptParams e (functionTargets e (concatMap snd files)) (concatMap snd files), envReturnsPlace = returnedPlaces (concatMap snd files)
                        , envHeld = heldArrays e, envParamStores = paramStores (concatMap snd files) }
        initialised = [ (key, Nothing) | node <- concatMap snd files, key <- initialisedFields env0 node ]
        valuesIn = Map.fromListWith (<>) [ (file, foldMap usedAsValues nodes) | (file, nodes) <- files ]
        asValues = (fold valuesIn, valuesIn)
        called = Set.fromList [ f | (_, nodes) <- files, node <- nodes, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes node ]
        storeSummaries = summarise env0 (case world of { ClosedExcept out -> Just out; OpenWorld -> Nothing }) (concatMap snd files)
        functionTypes = functionTargets env0 (concatMap snd files)
        (through, closedTypes) = throughOnly env0 world functionTypes files
        functionsWith e = concat [ concatMap (functionsOf e storeSummaries world asValues called through file) nodes | (file, nodes) <- files ]
        -- What calls name in what they're given ('envCallPlaces') takes in
        -- what their callees' calls name: so many times round.
        settlePlaces e fns n
            | n <= (0 :: Int) || places == envCallPlaces e = (e, fns)
            | otherwise = let e' = e { envCallPlaces = places } in settlePlaces e' (functionsWith e') (n - 1)
          where
            places = callPlaces fns
        (env1, functions0) = settlePlaces env0 (functionsWith env0) callPlaceRounds
        -- All a function's analysis takes from the summaries is under the
        -- names in it (what it calls, its own) and the fields it uses.
        mentions =
            [ (Set.fromList ([ t | L _ _ t <- foldFix C.lexemes (fnDefn fn) ] ++ calledThrough fn), fieldsUsed fn)
            | fn <- functions0 ]
        -- The functions a call through a pointer may be to, also one a
        -- variable holds.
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
        -- A static function never used as a value, defined only so, is
        -- given only what the program's calls to it give it, if they can all
        -- be seen.
        closed = Set.fromList [ fnName fn | fn <- functions0, fnClosed fn ]
            `Set.difference` Set.fromList [ fnName fn | fn <- functions0, not (fnClosed fn) ]
            `Set.difference` foldMap (foldMap calledUnseen . snd) files
        (first, known) = calleesFirst env1 { envClosed = closed <> Map.keysSet closedTypes, envThrough = closedTypes } (zip functions0 (map fst mentions)) (const True) Map.empty
        closed' = (closed <> Map.keysSet closedTypes)
            `Set.difference` foldMap (calledOffGraph . fst) first
            `Set.difference` foldMap (\t -> Set.insert t (Set.fromList (Map.findWithDefault [] t closedTypes))) (foldMap (calledOffGraphThrough . fst) first)
        -- Unions, structs given something but zeros where they're made,
        -- those given bytes, and the structs in them: any of their fields
        -- may be anything.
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
        -- The structs defined only in a .c file, so made only there, that
        -- are made only where they're followed ('freshObjects'): their
        -- fields are what they're given, or what they are where one is let
        -- go, but not zeros as other structs start.
        defined suffix = Set.fromList [ n | (file, nodes) <- files, suffix file, node <- nodes, Fix (Struct (L _ _ n) _) <- subnodes node ]
        opaque = defined (".c" `isSuffixOf`) `Set.difference` defined (not . (".c" `isSuffixOf`))
        followed = Set.fromList (concatMap (Map.elems . fcFresh . fnCtx) functions0)
        started = Set.fromList (concatMap (concatMap (declaredStructs env0) . snd) files ++ concat [ startedIn (fnCtx fn) (fnDefn fn) | fn <- functions0 ])
        fresh = (opaque `Set.intersection` followed) `Set.difference` (started <> withBytes)
        -- Registrations need to know which functions have all their calls
        -- seen. Once that's known, the functions that store or call
        -- callbacks are analysed again with them, before the rest.
        withClosed = known { envClosed = closed', envFollowed = fresh, envGrowing = growingFields known withBytes (concatMap snd files) }
        registered = registeredIn withClosed withBytes (concatMap snd files)
        registeredFields = Set.fromList [ (st, f) | (st, _) <- Map.toList (rdStructs registered), f <- maybe [] Map.keys (Map.lookup st (envStructs env0)) ]
        storing = Map.keysSet (rdRegisters registered) <> Map.keysSet (rdAlone registered)
        mentionsAt = Map.fromList (zip [0 ..] mentions)
        reRegistered i = maybe False (\(names, used) -> not (Set.disjoint registeredFields used && Set.disjoint storing names)) (Map.lookup i mentionsAt)
        (firstRegistered, knownRegistered)
            | Map.null (rdStructs registered) = (first, withClosed)
            | otherwise = calleesFirst withClosed { envRegistered = registered } (zip functions0 (map fst mentions)) reRegistered first
        -- Plan the copies ('planCopies') from the values the first pass found
        -- stored with callbacks.
        storedFirst = Map.unionsWith (Map.unionWith (Map.unionWith hull)) [ suStored (anSummary a) | (a, _) <- Map.elems firstRegistered ]
        (callbackCopies, marked, copies) = planCopies knownRegistered storedFirst functions0
        functions1 = marked ++ copies
        mentionsByName = Map.fromList (reverse [ (fnName fn, m) | (fn, m) <- zip functions0 mentions ])
        mentions1 = mentions ++ [ Map.findWithDefault (Set.empty, Set.empty) (fnName c) mentionsByName | c <- copies ]
        withCopies = knownRegistered { envCopies = callbackCopies, envClosed = envClosed knownRegistered <> Set.fromList (map fnKey copies) }
        supersededAt = Set.fromList [ i | (i, fn) <- zip [0 ..] marked, fnSuperseded fn ]
        reCopied i = i >= length functions0 || Set.member i supersededAt || reRegistered i
        (firstCopied, knownCopied)
            | null copies = (firstRegistered, knownRegistered)
            | otherwise = calleesFirst withCopies (zip functions1 (map fst mentions1)) reCopied firstRegistered
        settledFirst = summaries initialised withBytes functions1 mentions1 FirstRound knownCopied summaryRounds firstCopied
        -- Check the bounds from 'comparedBounds' after the rest has
        -- settled, so nothing else builds on a bound before it holds. Then
        -- settle again with the bounds that hold.
        bounds = Map.fromListWith max (concatMap comparedBounds functions1)
        bounded' = boundFields withBytes functions1 mentions1 bounds settledFirst
        settledAll = maybe (fst settledFirst) (\(env', done') -> fst (summaries initialised withBytes functions1 mentions1 Safe env' summaryRounds done')) bounded'
        analysed = filter (not . fnSuperseded . anFunction) (map fst (Map.elems settledAll))
    in Sizes analysed storeSummaries closed'
  where
    -- What functions return, fields hold and static functions need depends
    -- on the same of other functions: go round until nothing changes,
    -- working out again only the functions that use a summary that did. A
    -- field that is ever given something of unknown size has none.
    summaries initialised withBytes functions0 mentions phase env n done
        | not changed = (done, env)
        | n <= 1, Checking safe _ _ <- phase = summaries initialised withBytes functions0 mentions (FallingBack safe) env' summaryRounds done'
        | n <= 1 = (done', env')
        | otherwise = summaries initialised withBytes functions0 mentions phase' env' (n - 1) done'
      where
        analysed = filter (not . fnSuperseded . anFunction) (map fst (Map.elems done))
        named = namedSummaries env analysed
        fields = Map.mapMaybe id $ Map.fromListWith (\a b -> min <$> a <*> b)
            (initialised ++ concatMap (suStores . anSummary) analysed)
        -- An integer field is what it's given, or zero, as structs start
        -- (but for those followed where they're made: what it is where
        -- one is let go), but for the structs given bytes. The first time
        -- round, it's hoped to be what it's given if counts taken down
        -- don't wrap round. Once all else stays the same, a field given
        -- more than hoped is given up on, so that where nothing changes,
        -- what's left holds. What it's known to be from the first time
        -- round alone is what's left if that doesn't come.
        ranges pick = Map.filterWithKey (\(st, _) _ -> Set.notMember (T.takeWhile (/= '@') st) withBytes) $ everyHolder $
            Map.fromListWith hull $
                [ (k, if Set.member (fst k) followed then pick (r, h) else hull (exactly 0) (pick (r, h))) | a <- analysed, (k, r, h) <- suFields (anSummary a) ]
                ++ [ (k, r) | a <- analysed, (k, r) <- suMadeFields (anSummary a), Set.member (fst k) followed ]
        -- A field given through a pointer that may be to an element of any
        -- array ('heldKey') is given so in each, and read through one it's
        -- what it's given in all.
        everyHolder m =
            let name = T.takeWhile (/= '@')
                held = Map.fromListWith hull [ ((name st, f), r) | ((st, f), r) <- Map.toList m, T.any (== '@') st ]
                plain k = Map.lookup k m
            in Map.mapWithKey (\(st, f) r ->
                    if T.any (== '@') st then maybe r (hull r) (plain (name st, f))
                    else maybe r (hull r) (Map.lookup (st, f) held)) m
               `Map.union` held
        followed = envFollowed env
        -- Watch a field that some function stores a parameter to, if the
        -- range given to the field stops one value short of the type.
        -- Gives the top of that range.
        watch k@(st, f) g = do
            t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
            top <- rHigh (itCanHold t)
            hi <- rHigh g
            guard (hi == top - 1)
            guard (any (storesParam k . anFunction) analysed)
            return hi
        -- A caller taking the field down by one gives such a function what
        -- the field was, less one, so each round would take one value off.
        -- The field is hoped to be what the other functions give it, and
        -- no more than the most it's compared with. The rounds after this
        -- one give it up if some place then gives it more.
        below k hi g = do
            guard (rHigh g == Just (hi - 1))
            let rest = givenBy k (not . storesParam k) ++ [ Range (Just 0) (Just (maximum cs)) | let cs = comparedWith k, not (null cs) ]
            guard (not (null rest))
            return (foldr1 hull rest)
        -- The numbers a field is compared with.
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
            -- What a field is given where it's taken to be no more than
            -- what it was is what it's given where it's taken to be that,
            -- so it may be taken to be that: once, so that it settles.
            Checking safe tightened watched
                | Set.null changedNames && Set.null changedGiven && envFields env == fields ->
                    let given' = ranges fst
                        kept = Map.filterWithKey (\k r -> maybe True (`within` r) (Map.lookup k given')) (envFieldRanges env)
                        tighter = Map.filterWithKey (\k g -> Set.notMember k tightened && g /= unknownRange && maybe False (\r -> g `within` r && g /= r) (Map.lookup k kept)) given'
                        -- A field watched that's given one value less again
                        -- is given itself, less one.
                        lower = Map.mapMaybeWithKey (\k hi -> below k hi =<< Map.lookup k given') (Map.intersection watched kept)
                        early = Map.mapMaybeWithKey (\k g -> watch k g >>= \hi -> guard (any (< hi) (comparedWith k)) >> below k (hi + 1) g) tighter
                    in (Map.unions [lower, early, tighter, kept], Checking safe (tightened <> Map.keysSet tighter) (Map.mapMaybeWithKey watch (tighter `Map.difference` early)))
                | otherwise -> (envFieldRanges env, Checking safe tightened watched)
            FallingBack safe -> (safe, Safe)
            Safe -> (envFieldRanges env, Safe)
        -- What every call gives, worked out again each time round from
        -- what was known before, which held.
        given = Map.filter (not . Map.null) $ Map.map (Map.filter (/= unknownRange)) $ (`Map.restrictKeys` envClosed env) $
            givenThrough (envThrough env) (Map.intersectionWith hull) (Map.unionsWith (Map.unionWith hull) (map (suGives . anSummary) analysed))
        givenSums = Map.map Map.toList $ Map.filter (not . Map.null) $ (`Map.restrictKeys` envClosed env) $
            givenThrough (envThrough env) (Map.intersectionWith min) (Map.unionsWith (Map.intersectionWith min) (map (suGivesSums . anSummary) analysed))
        -- Those every call to which can be seen that are called, but at
        -- no call that's reached.
        unreached = (envClosed env `Set.intersection` (calledByName <> copyKeys)) `Set.difference` foldMap (Map.keysSet . suGives . anSummary) analysed
        calledByName = Set.fromList [ f | fn <- functions0, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
        -- The copies of callers call copies ('planCopies').
        copyKeys = Set.fromList [ fnKey fn | fn <- functions0, fnKey fn /= fnName fn ]
        stored = Map.unionsWith (Map.unionWith (Map.unionWith hull)) (map (suStored . anSummary) analysed)
        storedSums = Map.unionsWith Map.union (map (suStoredSums . anSummary) analysed)
        slots = Map.unionsWith hull (map (suSlots . anSummary) analysed)
        env' = named { envFields = fields, envFieldRanges = fieldRanges', envGiven = given, envGivenSums = givenSums, envUnreached = unreached, envStored = stored, envStoredSums = storedSums, envSlots = slots }
        -- Changes to stored values or slots mean the calls of the callbacks
        -- need checking again.
        changedStored = Set.fromList
            [ (st, f)
            | st <- map fst (Set.toList (changedKeys (envStored env) stored)) ++ map fst (Set.toList (changedKeys (envSlots env) slots))
                 ++ Set.toList (changedKeys (envStoredSums env) storedSums)
            , f <- maybe [] Set.toList (Map.lookup st (rdStructs (envRegistered env))) ]
        changedNames = namedChanges env named
        -- Only a function itself takes what its calls give it.
        changedGiven = changedKeys (envGiven env) given <> changedKeys (envGivenSums env) givenSums
            <> ((envUnreached env `Set.difference` unreached) <> (unreached `Set.difference` envUnreached env))
        changedFields = changedKeys (envFields env) fields <> changedKeys (envFieldRanges env) fieldRanges' <> changedStored
        changed = not (Set.null changedNames && Set.null changedGiven && Set.null changedFields)
        -- Worked out again callees first: what a function takes from the
        -- summaries is compared there, so only what else it uses is here.
        changedFor = (Map.fromList (zip [0 ..] (zipWith changedIn functions0 mentions)) Map.!)
        changedIn fn0 (_, used) = Set.member (fnName fn0) changedGiven || Set.member (fnKey fn0) changedGiven || not (Set.disjoint changedFields used)
        done' = fst (calleesFirst env' (zip functions0 (map fst mentions)) changedFor done)

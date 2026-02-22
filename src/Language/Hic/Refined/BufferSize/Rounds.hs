{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE MagicHash         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Analyse all functions until their summaries don't change.
module Language.Hic.Refined.BufferSize.Rounds
    ( smallerNeeds
    , changedKeys
    , PassState (..)
    , emptyPass
    , CallGraph
    , mkCallGraph
    , calleesFirstWith
    , summaryRounds
    ) where

import           Control.Applicative                       ((<|>))
import           Control.Concurrent                        (forkIO,
                                                            getNumCapabilities,
                                                            killThread,
                                                            modifyMVar_,
                                                            newEmptyMVar,
                                                            newMVar, putMVar,
                                                            takeMVar,
                                                            tryPutMVar)
import           Control.Exception                         (SomeException,
                                                            bracket, catch,
                                                            evaluate, finally,
                                                            mask, throwIO, try)
import           Control.Monad                             (guard, mfilter,
                                                            replicateM, void,
                                                            when)
import           Control.Parallel.Strategies               (parMap, rseq)
import           Data.Containers.ListUtils                 (nubOrd)
import qualified Data.Graph                                as Graph
import qualified Data.IntMap.Strict                        as IntMap
import           Data.List                                 (intersect, nub)
import qualified Data.List                                 as List
import qualified Data.Map.Merge.Strict                     as Merge
import           Data.Map.Strict                           (Map)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (isJust)
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import           GHC.Exts                                  (isTrue#,
                                                            reallyUnsafePtrEquality#)
import           System.IO.Unsafe                          (unsafePerformIO)
import           Language.Hic.Refined.BufferSize.Checks
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Functions
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Summaries

-- | Update one function's summary fields in 'Env', growing requirements from
-- @growBase@ and comparing tracked fields against @env@ and @cmpBase@. Returns
-- @(changedAny, changedCur, changedBase, changedAssumed, env')@.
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
    (c14, b14, m14) = setMaybeIf (not . Map.null) (combine (\a b -> Map.intersectionWith hull <$> a <*> b) suNonNull) (envNonNull cmpBase) (envNonNull env)
    (c15, b15, m15) = setMaybeIf (not . null) (combine (\a b -> bothSums <$> a <*> b) suMadeSums) (envMadeSums cmpBase) (envMadeSums env)
    (c16, b16, m16) = setMaybeIf (not . null) (combine (\a b -> intersect <$> a <*> b) suMadeChanges) (envMadeChanges cmpBase) (envMadeChanges env)
    (c17, b17, m17) = setIf (not . Map.null) (combine (Map.intersectionWith hull) suMadeStores) (envMadeStores cmpBase) (envMadeStores env)
    (c18, b18, m18) = setIf (not . Map.null) (combine (Map.intersectionWith hull) suLeaves) (envLeaves cmpBase) (envLeaves env)
    (c19, b19, m19) = setIf (not . null) (combine bothSums suLeavesSums) (envLeavesSums cmpBase) (envLeavesSums env)
    (c20, b20, m20) = setIf (not . null) (combine intersect suKeptOnFail) (envKeptOnFail cmpBase) (envKeptOnFail env)
    (c21, b21, m21) = setIf (not . null) (combine intersect suCounted) (envCounted cmpBase) (envCounted env)
    (c22, b22, m22) = setIf (not . Map.null) (combine (\a b -> Map.mapMaybe id (Map.intersectionWith (\x y -> x <$ guard (x == y)) a b)) suMadeSizes) (envMadeSizes cmpBase) (envMadeSizes env)
    (c23, b23, m23) = growIf (not . null) (\a b -> nub (a ++ b)) (combine (++) suRelations) (envRelations growBase) (envRelations cmpBase) (envRelations env)
    (c24, b24, m24) = growIf (not . Map.null) (Map.unionWith (\a b -> pruneNeeds (a ++ b))) (combine (Map.unionWith (\a b -> pruneNeeds (a ++ b))) suNeeds) (envNeeds growBase) (envNeeds cmpBase) (envNeeds env)
    (c25, b25, m25) = setIf (not . Map.null) (combine (Map.intersectionWith (\(r1, s1) (r2, s2) -> (hull r1 r2, Map.intersectionWith max s1 s2))) suOut) (envStores cmpBase) (envStores env)
    (c26, b26, m26) = growIf (not . Map.null) (Map.unionWith Set.intersection) (combine (Map.unionWith Set.intersection) suUsesFirst) (envUsesFirst growBase) (envUsesFirst cmpBase) (envUsesFirst env)
    (c27, b27, m27) = setMaybe (combine (<|>) suReturnsEnd) (envReturnsEnd cmpBase) (envReturnsEnd env)
    (c28, b28, m28) = setMaybeIf (not . null) (combine (\a b -> bothKept <$> a <*> b) suKeptSums) (envKeptSums cmpBase) (envKeptSums env)
    changedAssumed = c11 || c12 || c23 || c24
    changedCurTracked = c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8 || c9 || c10 || c11 || c12 || c13 || c14 || c15 || c16 || c17 || c18 || c19 || c20 || c21 || c22 || c23 || c24 || c25 || c26 || c27 || c28
    changedBaseTracked = b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11 || b12 || b13 || b14 || b15 || b16 || b17 || b18 || b19 || b20 || b21 || b22 || b23 || b24 || b25 || b26 || b27 || b28
    changedAny = changedCurTracked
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
        , envUsesFirst    = m26
        , envReturnsEnd   = m27
        , envKeptSums     = m28
        }
    active = [ anSummary d | d <- defs, let fn = anFunction d, not (fnSuperseded fn), Set.notMember (fnKey fn) (envUnreached env) ]
    -- Match 'Map.fromListWith f' fold argument order (@f new old@).
    combine f g = case active of
        []     -> Nothing
        s : ss -> Just (List.foldl' (\old x -> f (g x) old) (g s) ss)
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
    bothKept a b = [ (pl, g, min x y) | (pl, g, x) <- a, (pl', g', y) <- b, pl == pl', g == g' ]
    bothUnless a b = do
        (k, m) <- a
        (k', m') <- b
        guard (k == k')
        let both = Map.intersectionWith max m m'
        (k, both) <$ guard (not (Map.null both))

-- | Compute the needed buffer sizes of a function again ('envNeeds') if a
-- caller passes a smaller buffer. The first rounds don't know the arguments of
-- the callers, so a size from those rounds can be too large. We start with the
-- called functions because a needed size can come from a callee. We only
-- replace the old size if the new one is provably no larger and there are no
-- new failures in the function. Returns 'Nothing' if there is no smaller size.
smallerNeeds :: [(Function, Set.Set Text)] -> (PassState, Env, Set.Set Text) -> Maybe (Env, PassState, Set.Set Text)
smallerNeeds functionsUsing (pass, env, _)
    | Set.null smaller = Nothing
    | otherwise = Just (env', pass', smaller)
  where
    needing = Map.keysSet (envNeeds env)
    uses = Map.fromListWith (<>) [ (fnName fn, used) | (fn, used) <- functionsUsing ]
    defs = Map.fromListWith (++) [ (fnName fn, [fn]) | (fn, _) <- functionsUsing, not (fnSuperseded fn), Set.notMember (fnKey fn) (envUnreached env) ]
    unmet = Set.unions $ parMap rseq (\chunk ->
        let !s = Set.fromList
                [ f
                | (i, (a, _)) <- chunk
                , not (fnSuperseded (anFunction a))
                , not (Set.disjoint needing (Map.findWithDefault Set.empty i usesAt))
                , (facts, stmt) <- anFacts a
                , fl <- checkStmt (fnCtx (anFunction a)) facts stmt
                , f <- case flKind fl of
                    ShorterThanNeeded g _ _     -> [g]
                    EachShorterThanNeeded g _ _ -> [g]
                    _                           -> []
                ]
        in s) (chunksOf 32 (Map.toList (psDone pass)))
    chunksOf _ [] = []
    chunksOf k xs = let (h, t) = splitAt k xs in h : chunksOf k t
    usesAt = Map.fromList (zip [0 ..] (map snd functionsUsing))
    called done todo
        | Set.null todo = done
        | otherwise =
            let done' = done <> todo
            in called done' (foldMap (\f -> Map.findWithDefault Set.empty f uses) todo `Set.difference` done')
    wanted = called Set.empty unmet `Set.intersection` needing
    order = Graph.flattenSCCs (Graph.stronglyConnComp [ (f, f, Set.toList (Map.findWithDefault Set.empty f uses)) | f <- Set.toList (called Set.empty unmet) ])
    (env', smaller) = List.foldl' again (env, Set.empty) (filter (`Set.member` wanted) order)
    again (e, names) f = case derived (summaryRounds `div` 10) Map.empty of
        Just (needs, now)
            | needs /= old
            , and [ any (covers fn need) (Map.findWithDefault [] k old) | (k, ns) <- Map.toList needs, need <- ns, fn <- fns ]
            , failing now <= failing (map (analysedWith e) fns) -> (withNeeds needs, Set.insert f names)
        _ -> (e, names)
      where
        fns = Map.findWithDefault [] f defs
        old = Map.findWithDefault Map.empty f (envNeeds e)
        withNeeds needs = e { envNeeds = if Map.null needs then Map.delete f (envNeeds e) else Map.insert f needs (envNeeds e) }
        failing as = length [ () | a <- as, _ <- summaryFailures (anFunction a) (anFacts a) ]
        derived :: Int -> Map Int [Lin] -> Maybe (Map Int [Lin], [Analysed])
        derived n needs
            | needs' == needs = Just (needs, now)
            | n <= 0 = Nothing
            | otherwise = derived (n - 1) needs'
          where
            now = map (analysedWith (withNeeds needs)) fns
            needs' = Map.unionsWith (\a b -> pruneNeeds (a ++ b)) (needs : map (suNeeds . anSummary) now)
        -- Whether one need is at most another, whatever the callers pass.
        covers fn need by = upperLinAtMost (fnInit (withSummaries (withNeeds Map.empty) fn)) 0 (named need `linMinus` named by)
          where
            named = substitute (\v -> maybe (linVar v) linVar (parseParamIndex v >>= \k -> lookup k (zip [0 ..] (fnArgs fn))))
    -- Each of these functions and its callers have to be analysed again.
    pass' = pass
        { psNamedVer = renewed <> psNamedVer pass
        , psAssumedVer = renewed <> psAssumedVer pass
        , psNextVer = psNextVer pass + 1
        }
    renewed = Map.fromSet (const (psNextVer pass)) smaller

changedKeys :: (Ord k, Eq v) => Map k v -> Map k v -> Set.Set k
changedKeys a b = Map.keysSet $ Merge.merge
    (Merge.mapMissing (\_ _ -> ()))
    (Merge.mapMissing (\_ _ -> ()))
    (Merge.zipWithMaybeMatched (\_ x y -> if x == y then Nothing else Just ()))
    a b

-- | Cached analysis state across 'calleesFirstWith' passes. Per-name version
-- counters avoid comparing full function summaries at every call edge.
data PassState = PassState
    { psDone       :: Map Int (Analysed, (Int, [Int]))
    , psNamedVer   :: Map Text Int
    , psAssumedVer :: Map Text Int
    , psNextVer    :: {-# UNPACK #-} !Int
    }

emptyPass :: PassState
emptyPass = PassState Map.empty Map.empty Map.empty 1

-- | Precomputed call-graph SCC DAG for a fixed function list, reused across
-- 'calleesFirstWith' rounds in 'summaries'.
data CallGraph = CallGraph
    { cgByName      :: Map Text [Int]
    , cgFnAt        :: IntMap.IntMap Function
    , cgCalleeNames :: IntMap.IntMap [Text]
    , cgSccCount    :: {-# UNPACK #-} !Int
    , cgSccAt       :: IntMap.IntMap (Graph.SCC Text)
    , cgInitInDeg   :: IntMap.IntMap Int
    , cgInitReady   :: Set.Set (Int, Int)
    , cgSccRevDeps  :: IntMap.IntMap [Int]
    , cgSccHeight   :: IntMap.IntMap Int
    }

mkCallGraph :: [(Function, Set.Set Text)] -> CallGraph
mkCallGraph functionsUsing = CallGraph byName fnAt calleeNamesAt sccCount sccAt initInDeg initReady sccRevDeps sccHeight
  where
    functions = map fst functionsUsing
    indexed = zip [0 :: Int ..] functions
    byName = Map.fromListWith (++) [ (fnName fn, [i]) | (i, fn) <- indexed ]
    uses = IntMap.fromList (zip [0 :: Int ..] (map (Set.toList . Set.filter (`Map.member` byName) . snd) functionsUsing))
    fnAt = IntMap.fromList indexed
    calleeNamesAt = IntMap.fromList
        [ (i, [ n | n <- IntMap.findWithDefault [] i uses, n /= fnName fn || fnSelfCalling fn ])
        | (i, fn) <- indexed
        ]
    nameCallees = Map.fromListWith (++)
        [ (fnName fn, [ f | f <- IntMap.findWithDefault [] i uses, f /= fnName fn ])
        | (i, fn) <- indexed ]
    nameSccs = Graph.stronglyConnComp [ (name, name, Map.findWithDefault [] name nameCallees) | name <- Map.keys byName ]
    sccCount = length nameSccs
    sccIndexed = zip [0 :: Int ..] nameSccs
    sccAt = IntMap.fromList sccIndexed
    sccOfName = Map.fromList [ (name, sid) | (sid, scc) <- sccIndexed, name <- Graph.flattenSCC scc ]
    sccDeps = IntMap.fromList
        [ (sid, nubOrd [ depId | name <- Graph.flattenSCC scc, dep <- Map.findWithDefault [] name nameCallees, Just depId <- [Map.lookup dep sccOfName], depId /= sid ])
        | (sid, scc) <- sccIndexed ]
    sccRevDeps = IntMap.fromListWith (++)
        [ (depId, [sid]) | (sid, deps) <- IntMap.toList sccDeps, depId <- deps ]
    -- Longest chain upward to a root (for bottom-up scheduling).
    sccHeight = List.foldl' (\hMap (sid, _) ->
        let h = (1 :: Int) + maximum (0 : [ IntMap.findWithDefault 0 p hMap | p <- IntMap.findWithDefault [] sid sccRevDeps ])
        in IntMap.insert sid h hMap) IntMap.empty (reverse sccIndexed)
    initInDeg = IntMap.mapWithKey (\sid _ -> length (IntMap.findWithDefault [] sid sccDeps)) sccAt
    initReady = Set.fromList
        [ (negate (IntMap.findWithDefault 1 sid sccHeight), sid)
        | (sid, d) <- IntMap.toList initInDeg, d == 0 ]

-- | Check whether a cached function can skip full re-analysis when only its
-- own entry facts ('envGiven', 'envGivenSums', 'envUnreached', or its own
-- assumed requirements) changed: returns 'True' when 'fnInit' and reachability
-- are unchanged, so the cached 'Analysed' result is identical.
sameEntry :: Env -> Function -> Analysed -> Bool
sameEntry env fn prevA =
    Set.member (fnKey fn) (envUnreached env) == Set.member (fnKey fn) (envUnreached (fcEnv (fnCtx (anFunction prevA))))
    && fnInit fn == fnInit (anFunction prevA)

-- | Outcome of checking one function instance against its cached inputs.
data EvalResult
    = EvalClean
      -- ^ Inputs unchanged; no state update needed.
    | EvalReused Analysed
      -- ^ Entry facts unchanged ('sameEntry'); update recorded version only.
    | EvalUpdated Analysed
      -- ^ Re-analysed; update cached result and recompute function summary.

forceAnalysed :: Analysed -> Analysed
forceAnalysed a = length (anFacts a) `seq` anSummary a `seq` a

-- | Working summary state threaded through a bottom-up SCC DAG pass.
data NameState = NameState
    { nsDone    :: Map Int (Analysed, (Int, [Int]))
    , nsEnv     :: Env
    , nsNamed   :: Map Text Int
    , nsAssumed :: Map Text Int
    , nsNextVer :: {-# UNPACK #-} !Int
    , nsChanged :: Set.Set Text
    }

-- | Current @(assumedVer, calleeVers)@ version signature for function index
-- @i@, used to skip re-analysing functions whose inputs did not change.
fnInputs :: CallGraph -> Map Text Int -> Map Text Int -> Int -> (Int, [Int])
fnInputs cg nv av i =
    ( Map.findWithDefault 0 (fnName (cgFnAt cg IntMap.! i)) av
    , [ Map.findWithDefault 0 n nv | n <- IntMap.findWithDefault [] i (cgCalleeNames cg) ]
    )

-- | Recompute @name@'s summary in 'nsEnv' from 'nsDone', bumping version
-- counters and tracking whether the summary differs from @env0@.
commitName :: Map Text [Int] -> Env -> Text -> NameState -> NameState
commitName byName env0 name ns = ns
    { nsEnv     = env'
    , nsNamed   = if chgAny then Map.insert name v (nsNamed ns) else nsNamed ns
    , nsAssumed = if chgAsm then Map.insert name v (nsAssumed ns) else nsAssumed ns
    , nsNextVer = if chgAny || chgAsm then v + 1 else v
    , nsChanged = if chgBaseTrk then Set.insert name (nsChanged ns) else Set.delete name (nsChanged ns)
    }
  where
    v = nsNextVer ns
    defs = [ d | j <- Map.findWithDefault [] name byName, Just (d, _) <- [Map.lookup j (nsDone ns)] ]
    (chgAny, _, chgBaseTrk, chgAsm, env') = updateNameSummary (nsEnv ns) env0 name defs (nsEnv ns)

-- | Re-analyse one function instance if its inputs changed, reusing the cached
-- result when only entry facts changed and 'fnInit' is unchanged.
evalOne
    :: Map Int (Analysed, (Int, [Int]))
    -> Env
    -> Bool
    -> Bool
    -> (Int, [Int])
    -> Int
    -> Function
    -> EvalResult
evalOne before envSnap fieldHit givenHit seen i fn = case Map.lookup i before of
    Nothing -> let !a = forceAnalysed (analysedFn (withSummaries envSnap fn)) in EvalUpdated a
    Just (prevA, seen')
        | fieldHit || snd seen' /= snd seen ->
            let !a = forceAnalysed (analysedFn (withSummaries envSnap fn)) in EvalUpdated a
        | givenHit || fst seen' /= fst seen ->
            let fn' = withSummaries envSnap fn
            in if sameEntry envSnap fn' prevA
               then if seen' /= seen then EvalReused prevA else EvalClean
               else let !a = forceAnalysed (analysedFn fn') in EvalUpdated a
        | otherwise -> EvalClean

-- | Dynamic work-stealing bottom-up DAG scheduler over call-graph SCCs: each
-- SCC runs as soon as its callee SCCs finish (no wave barriers), skipping clean
-- SCCs in-place without worker dispatch. Falls back to a pure sequential loop
-- when running single-threaded or on a single SCC.
{-# NOINLINE runSccDag #-}
runSccDag
    :: CallGraph
    -> st
    -> (Int -> st -> Maybe task)
    -> (task -> res)
    -> (st -> res -> st)
    -> st
runSccDag CallGraph{cgSccCount = sccCount, cgInitInDeg = initInDeg, cgInitReady = initReady, cgSccRevDeps = sccRevDeps, cgSccHeight = sccHeight} initSt prepare eval merge
    | sccCount == 0 = initSt
    | otherwise = unsafePerformIO $ do
        numCaps <- getNumCapabilities
        let workers = max 1 (min numCaps sccCount)
        if workers <= 1
            then return (runSeq initInDeg initReady initSt)
            else runPar workers
  where
    unlockAll (!idMap, !rSet) sid =
        List.foldl' unlock (idMap, rSet) (IntMap.findWithDefault [] sid sccRevDeps)
      where
        unlock (!im, !rs) parent =
            let !d' = IntMap.findWithDefault 1 parent im - 1
                !im' = IntMap.insert parent d' im
                !rs' = if d' == 0 then Set.insert (negate (IntMap.findWithDefault 1 parent sccHeight), parent) rs else rs
            in (im', rs')
    runSeq !inDeg !ready !st = case Set.minView ready of
        Nothing -> st
        Just ((_, sid), ready') ->
            let !st' = case prepare sid st of
                    Nothing   -> st
                    Just task -> let !computed = eval task in merge st computed
                (!inDeg', !ready'') = unlockAll (inDeg, ready') sid
            in runSeq inDeg' ready'' st'
    runPar workers = do
        stateVar <- newMVar (initInDeg, initReady, initSt, sccCount, Nothing :: Maybe SomeException)
        wakeVar <- newEmptyMVar
        doneVars <- replicateM workers newEmptyMVar
        let claimNext (!inDeg, !ready, !st, !left, err)
                | isJust err || left == 0 = ((inDeg, ready, st, left, err), Nothing)
                | otherwise = case Set.minView ready of
                    Nothing -> ((inDeg, ready, st, left, err), Just Nothing)
                    Just ((_, sid), ready') -> case prepare sid st of
                        Nothing ->
                            let (!inDeg', !ready'') = unlockAll (inDeg, ready') sid
                                !left' = left - 1
                            in claimNext (inDeg', ready'', st, left', err)
                        Just task -> ((inDeg, ready', st, left, err), Just (Just (sid, task)))
            recordErr ex = do
                modifyMVar_ stateVar $ \(!inDeg, !ready, !st, !left, err) ->
                    return (inDeg, ready, st, left, err <|> Just ex)
                void (tryPutMVar wakeVar ())
            worker myDone = (`finally` putMVar myDone ()) $ mask $ \restore ->
                let loop = do
                        dag <- takeMVar stateVar
                        eClaim <- try (restore (evaluate (let (dag'@(!_, !_, !_, !_, _), res) = claimNext dag in res `seq` (dag', res))))
                        case eClaim of
                            Left ex -> do
                                let (inDeg, ready, st, left, err) = dag
                                putMVar stateVar (inDeg, ready, st, left, err <|> Just ex)
                                void (tryPutMVar wakeVar ())
                            Right (dag'@(_, ready', _, left', err'), mTask) -> do
                                putMVar stateVar dag'
                                when (isJust err' || left' == 0 || not (Set.null ready')) $
                                    void (tryPutMVar wakeVar ())
                                case mTask of
                                    Nothing -> return ()
                                    Just Nothing -> restore (takeMVar wakeVar) >> loop
                                    Just (Just (sid, task)) -> do
                                        r <- try (restore (evaluate (eval task)))
                                        case r of
                                            Left ex -> recordErr ex
                                            Right computed -> do
                                                dag2@(inDeg, ready, st, left, err) <- takeMVar stateVar
                                                case err of
                                                    Just _ -> do
                                                        putMVar stateVar dag2
                                                        void (tryPutMVar wakeVar ())
                                                    Nothing -> do
                                                        eSt <- try (restore (evaluate (merge st computed)))
                                                        case eSt of
                                                            Left ex -> do
                                                                putMVar stateVar (inDeg, ready, st, left, Just ex)
                                                                void (tryPutMVar wakeVar ())
                                                            Right !st' -> do
                                                                let (!inDeg2, !ready2) = unlockAll (inDeg, ready) sid
                                                                    !left2 = left - 1
                                                                putMVar stateVar (inDeg2, ready2, st', left2, Nothing)
                                                                when (left2 == 0 || not (Set.null ready2)) $
                                                                    void (tryPutMVar wakeVar ())
                                                                loop
                in loop `catch` \ex -> recordErr ex
        bracket
            (mapM (forkIO . worker) doneVars)
            (mapM_ killThread)
            (\_ -> mapM_ takeMVar doneVars)
        (_, _, finalSt, _, finalErr) <- takeMVar stateVar
        case finalErr of
            Just ex -> throwIO ex
            Nothing -> return finalSt

-- | Analyse functions bottom-up (callees before callers) via 'runSccDag',
-- reusing cached results whose inputs haven't changed, then re-analyse in
-- parallel any function whose inputs changed later in the pass (e.g. recursion
-- cycles). The first analysis can find a requirement that the second one
-- doesn't, because it already assumes it; we keep all of them. Returns
-- @(state', env', changedAgain, changedFromEnv0)@.
calleesFirstWith
    :: Env
    -> CallGraph
    -> (Int -> Bool)
    -> (Int -> Bool)
    -> PassState
    -> (PassState, Env, Set.Set Text, Set.Set Text)
calleesFirstWith env0 cg changedFieldFor changedGivenFor pass
    | sccCount == 0 = (pass, env0, Set.empty, Set.empty)
    | otherwise = (PassState done1 nv2 av2 nextV2, envAfter, chgAgain, chgAll)
  where
    CallGraph{cgByName = byName, cgFnAt = fnAt, cgSccCount = sccCount, cgSccAt = sccAt} = cg
    PassState{psDone = before, psNamedVer = nv0, psAssumedVer = av0, psNextVer = nextV0} = pass
    inputs = fnInputs cg
    isClean nv av i = case Map.lookup i before of
        Just (_, seen') -> not (changedFieldFor i) && not (changedGivenFor i) && seen' == inputs nv av i
        Nothing         -> False
    prepare sid ns =
        let scc = sccAt IntMap.! sid
            is = [ i | name <- Graph.flattenSCC scc, i <- Map.findWithDefault [] name byName ]
        in if all (isClean (nsNamed ns) (nsAssumed ns)) is then Nothing
           else
            let localSoFar = case scc of
                    Graph.AcyclicSCC _ -> Map.empty
                    Graph.CyclicSCC _  -> Map.fromList [ (i, v) | i <- is, Just v <- [Map.lookup i (nsDone ns)] ]
            in Just (scc, nsEnv ns, nsNamed ns, nsAssumed ns, nsNextVer ns, localSoFar)
    evalScc (scc, envSnap, nvSnap, avSnap, nextVSnap, localSoFar) = case scc of
        Graph.AcyclicSCC name ->
            let items = [ (i, fnAt IntMap.! i) | i <- Map.findWithDefault [] name byName ]
                stepAcyclic (i, fn) =
                    let seen = inputs nvSnap avSnap i
                    in case evalOne before envSnap (changedFieldFor i) (changedGivenFor i) seen i fn of
                        EvalClean -> []
                        ev        -> [(i, ev, seen)]
                res = concatMap stepAcyclic items
            in length res `seq` Left (name, res)
        Graph.CyclicSCC names ->
            let items = [ (i, fnAt IntMap.! i) | name <- names, i <- Map.findWithDefault [] name byName ]
                initLocal = NameState localSoFar envSnap nvSnap avSnap nextVSnap Set.empty
                stepLocal (!nsL, !outAcc) (i, fn) =
                    let seen = inputs (nsNamed nsL) (nsAssumed nsL) i
                    in case evalOne before (nsEnv nsL) (changedFieldFor i) (changedGivenFor i) seen i fn of
                        EvalClean -> (nsL, outAcc)
                        res@(EvalReused prevA) ->
                            (nsL { nsDone = Map.insert i (prevA, seen) (nsDone nsL) }, (i, fnName fn, res) : outAcc)
                        res@(EvalUpdated a) ->
                            (commitName byName env0 (fnName fn) nsL { nsDone = Map.insert i (a, seen) (nsDone nsL) }, (i, fnName fn, res) : outAcc)
                (_, outRev) = List.foldl' stepLocal (initLocal, []) items
                !out = reverse outRev
            in Right out
    mergeScc ns (Left (name, items)) =
        let (!soFar', !hasNew) = List.foldl' (\(!m, !hn) (i, res, seen) -> case res of
                EvalReused prevA -> (Map.insert i (prevA, seen) m, hn)
                EvalUpdated a    -> (Map.insert i (a, seen) m, True)
                EvalClean        -> (m, hn)) (nsDone ns, False) items
            ns' = ns { nsDone = soFar' }
        in if hasNew then commitName byName env0 name ns' else ns'
    mergeScc ns (Right items) = List.foldl' applyOne ns items
      where
        applyOne ns' (i, name, res) =
            let seen = inputs (nsNamed ns') (nsAssumed ns') i
            in case res of
                EvalReused prevA -> ns' { nsDone = Map.insert i (prevA, seen) (nsDone ns') }
                EvalUpdated a    -> commitName byName env0 name ns' { nsDone = Map.insert i (a, seen) (nsDone ns') }
                EvalClean        -> ns'
    NameState{nsDone = done0, nsEnv = envStep, nsNamed = nv1, nsAssumed = av1, nsNextVer = nextV1, nsChanged = chgStep} =
        runSccDag cg (NameState before env0 nv0 av0 nextV0 Set.empty) prepare evalScc mergeScc
    classifyRerun (!toRun, !verAcc) (i, (prevA, seen)) =
        let now = inputs nv1 av1 i
        in if seen == now then (toRun, verAcc)
           else if snd seen == snd now then
               let fn' = withSummaries envStep (fnAt IntMap.! i)
               in if sameEntry envStep fn' prevA
                  then (toRun, (i, prevA, now) : verAcc)
                  else ((i, fn', now) : toRun, verAcc)
           else ((i, withSummaries envStep (fnAt IntMap.! i), now) : toRun, verAcc)
    (toRerunRev, rerunVerOnly) = if nextV1 == nextV0 then ([], []) else List.foldl' classifyRerun ([], []) (Map.toList done0)
    toRerun = reverse toRerunRev
    rerunComputed = case toRerun of
        [] -> []
        _  -> parMap rseq (\(i, fn', now) -> let !a' = forceAnalysed (analysedFn fn') in (i, fnName fn', now, a')) toRerun
    done0' = List.foldl' (\m (i, prevA, now) -> Map.insert i (prevA, now) m) done0 rerunVerOnly
    (done1, reanalysed) = List.foldl' (\(!m, !names) (i, name, now, a') -> (Map.insert i (a', now) m, Set.insert name names)) (done0', Set.empty) rerunComputed
    (envAfter, nv2, av2, nextV2, chgAgain, chgAll) = Set.foldl' applyAgain (envStep, nv1, av1, nextV1, Set.empty, chgStep) reanalysed
    applyAgain (!env, !nv, !av, !nextV, !againChg, !allChg) name =
        let defs = [ d | j <- Map.findWithDefault [] name byName, Just (d, _) <- [Map.lookup j done1] ]
            (chgAny, chgCurTrk, chgBaseTrk, chgAsm, env') = updateNameSummary envStep env0 name defs env
            nv' = if chgAny then Map.insert name nextV nv else nv
            av' = if chgAsm then Map.insert name nextV av else av
            nextV' = if chgAny || chgAsm then nextV + 1 else nextV
            againChg' = if chgCurTrk then Set.insert name againChg else againChg
            allChg' = if chgBaseTrk then Set.insert name allChg else Set.delete name allChg
        in (env', nv', av', nextV', againChg', allChg')

-- | Maximum fixpoint rounds for the interprocedural summary loop before
-- falling back from optimistic field ranges (top-down caller facts propagate
-- one call-chain hop per round).
summaryRounds :: Int
summaryRounds = 30

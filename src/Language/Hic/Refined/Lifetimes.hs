{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Lifetime and use-after-free analysis.
--
-- An object is variable storage, a pointee stored in another object, or memory
-- returned by a call; a place is a variable, field, or array element inside an
-- object. Freeing through a pointer marks all pointers into its target objects
-- dangling, so they can't be dereferenced, called, passed, returned, stored,
-- or left reachable on exit. Reallocation frees the old memory unless it
-- returns null.
module Language.Hic.Refined.Lifetimes
    ( checkLifetimes
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Parallel.Strategies              (parList, parMap,
                                                           rpar, rseq, runEval,
                                                           using)
import           Data.Containers.ListUtils                (nubOrd, nubOrdOn)
import           Data.Fix                                 (Fix (..))
import           Data.Graph                               (SCC (..), flattenSCC,
                                                           stronglyConnComp)
import qualified Data.IntMap.Lazy                         as IntMap
import           Data.List                                (sortOn)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isNothing, mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           CountBreak (..),
                                                           ErrorInfo (..),
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Counted (..), Sizes,
                                                           leastBefore,
                                                           returnedPlaces,
                                                           sizeClosed,
                                                           sizeCounted,
                                                           sizeExternal,
                                                           sizeOutside,
                                                           sizeUnreached,
                                                           usedAsValues)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Signature (..),
                                                           declType,
                                                           isFreshAlloc,
                                                           resolveType,
                                                           stripped,
                                                           structsWithin,
                                                           subnodes,
                                                           topSubnodes)
import           Language.Hic.Refined.BufferSize.Paths    (Step (..))
import           Language.Hic.Refined.Chains              (Broken (..),
                                                           Chain (..),
                                                           Program (..), chains)
import           Language.Hic.Refined.Counted             (safePopPairs,
                                                           trimCalls, trims)
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.Effects             (IndirectTargets (..),
                                                           OutsideCallback (..),
                                                           callEffects,
                                                           expandIn, footprint,
                                                           indirectTargets,
                                                           mayChange,
                                                           notFromCallbacks,
                                                           releasedAt, storeAt,
                                                           summarise)
import           Language.Hic.Refined.Lifetimes.Changes   (mergeFreed,
                                                           reachedFrom)
import           Language.Hic.Refined.Lifetimes.Holders
import           Language.Hic.Refined.Lifetimes.Lost
import           Language.Hic.Refined.Lifetimes.Program
import           Language.Hic.Refined.Lifetimes.Summaries
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.Lifetimes.Walk
import           Language.Hic.Refined.Linked              (Flagged (..),
                                                           Linked (..), breaks,
                                                           flagged, linkedLists,
                                                           sweptIn)
import           Language.Hic.Refined.Nullability         (Nulls, notNullAt,
                                                           notNullReturned,
                                                           nullEnv, nullFiles)
import           Language.Hic.Refined.Owners              (ownerBreaks)
import           Language.Hic.Refined.SameObjects         (Fn (..), Same (..),
                                                           SameFacts (..),
                                                           Stores (..),
                                                           byteCopiers,
                                                           functions, sameFacts,
                                                           storesOf, zeroIn)

-- | Strip both callback-specialisation and static file suffixes for
-- user-facing diagnostics.
unscopeName :: Text -> Text
unscopeName = unscopeStatic . baseName

cleanUse :: NullUse -> NullUse
cleanUse = \case
    ArgumentOf f i -> ArgumentOf (unscopeName f) i
    StoredIn p     -> StoredIn (unscopeName p)
    ReturnedFrom f -> ReturnedFrom (unscopeName f)
    UsedBy f       -> UsedBy (unscopeName f)
    u              -> u

-- | Free effects of a call, resolving direct names, 'builtinFrees' (including
-- @memory_dealloc_cb@ / @memory_realloc_cb@), and internal indirect call
-- targets via 'Effects.indirectTargets'.
calleeFrees :: Ctx Text -> C.Node (Lexeme Text) -> [Frees]
calleeFrees ctx f = calleeFreesAt ctx f []

failuresOf :: [(Facts, C.Node (Lexeme Text), [Event])] -> [Failure]
failuresOf stmts = Set.toList (Set.fromList [ fl | (_, _, evs) <- stmts, Failed fl <- evs ])

-- | The results for a group of functions that call each other.
data Settled error = Settled
    { seNames     :: [Text]
    , seErrors    :: error
    , seFreed     :: [(Text, [(Ctx Text, Map Target Dangling)])]
      -- ^ The objects freed by the functions.
    , seHolders   :: Set Holder
    , seEquals    :: Equals
    , seSummaries :: [(Text, Summary)]
    }

-- | Evaluate groups of functions with the summaries of their callees. The groups
-- are in order, callees first.
--
-- Each result is a lazy value, and needs those of its callees. So we can start
-- them all at once. A group waits for its callees, and the results don't depend
-- on which one is ready first.
bottomUp :: (Text -> [Text]) -> (a -> [(Text, Summary)]) -> (Map Text Summary -> SCC Text -> a) -> [SCC Text] -> [a]
bottomUp callees summaries evaluated groups = IntMap.elems results `using` parList rseq
  where
    numbered = zip [0 ..] groups
    results = IntMap.fromList [ (i, evaluated (known i group) group) | (i, group) <- numbered ]
    groupOf = Map.fromList [ (name, i) | (i, group) <- numbered, name <- flattenSCC group ]
    known i group = Map.fromList
        [ entry
        | j <- nubOrd [ j | name <- flattenSCC group, callee <- callees name, Just j <- [Map.lookup callee groupOf], j /= i ]
        , Just result <- [IntMap.lookup j results]
        , entry <- summaries result ]

-- | Run the inter-procedural use-after-free and lifetime-invariant checker
-- over all parsed translation units. Functions are analysed bottom-up by
-- call-graph SCC so callee summaries feed into callers. Externally
-- callable or address-taken functions report their own leftover dangling
-- places directly, and every function reports leftovers that no caller can
-- name.
checkLifetimes :: Sizes -> Nulls -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkLifetimes sizes nulls parsed =
    let files = nullFiles nulls
        nodes = concatMap snd files
        env = nullEnv nulls
        -- Summarise the un-specialised AST matching @files@; 'sizeSummaries'
        -- comes from 'copiesPerTable', which strips @static const@ handler
        -- tables and leaves non-static originals with empty callback targets.
        retPlaces = returnedPlaces nodes
        (effects, same, fns, stores) = runEval $ do
            eff <- rpar (let !e = summarise env (sizeOutside sizes) retPlaces files in e)
            (sm, fs, st) <- rpar (let fs' = concat $ parMap rseq (\(_, ns) -> let xs = functions env ns in List.foldl' (\() x -> x `seq` ()) () xs `seq` xs) files
                                      sm' = sameFacts env retPlaces nodes
                                      st' = storesOf env fs' nodes
                                  in Set.size (sfKept sm') `seq` Map.size (stByField st') `seq` (sm', fs', st'))
            return (eff, sm, fs, st)
        -- Discover linked lists, flagged lists, and array trims
        -- across the program.
        copiers = byteCopiers fns
        (lists, fls, (inOrder, queueEnds), broken, trimmed, asks, uncounted, popPairs) = runEval $ do
            ch <- rpar (let r@(io, qe) = chains Program
                                { pgEnv = env, pgFns = fns, pgStores = stores, pgReleases = releasedAt effects, pgExpand = expandIn effects, pgOnce = onces
                                , pgTargets = \fn f -> let targets = indirectTargets effects (fnName fn) (fnTypes fn) f in (itInternal targets, itOutside targets `notElem` [Nothing, Just StoresOnly])
                                , pgMoves = \fn shared e path ->
                                    let types = fnTypes fn <> envGlobals env
                                        places = footprint env types shared path
                                        changes = case e of
                                            Fix (FunctionCall f args) -> Just (callEffects effects types shared (const Nothing) f args)
                                            _                         -> storeAt effects types shared e
                                    in not (null places) && maybe False (\effect -> mayChange effects effect places) changes
                                }
                        in length io `seq` length qe `seq` r)
            ls <- rpar (let r = linkedLists env (releasedAt effects) fns stores in length r `seq` r)
            fl <- rpar (let r = flagged env fns in length r `seq` r)
            tr <- rpar (let r = trimCalls env (trims env effects fns stores) fns in Map.size r `seq` r)
            ak <- rpar (let r = lookups env nodes in Map.size r `seq` r)
            uc <- rpar (let r = ownerBreaks env (sfKept same) onces byNameOnly fns stores counted in Map.size r `seq` r)
            pp <- rpar (let r = safePopPairs env (sizeExternal sizes) effects fns nodes stores in Map.size r `seq` r)
            br <- rseq (let r = breaks env fns nodes stores fl in Map.size r `seq` r)
            return (ls, fl, ch, br, tr, ak, uc, pp)
        links = Set.fromList ([ (chNode ch, chNext ch) | ch <- inOrder ] ++ [ (flNode fl, flNext fl) | fl <- fls ] ++ [ (lkNode lk, lkNext lk) | lk <- lists ]) <> plainLinks env stores
        listEnds = Set.fromList $ concatMap (\ch -> Set.toList (chFirsts ch) ++ Map.keys (chLasts ch)) inOrder ++ concat [ [end, first] | (end, first) <- queueEnds ]
            ++ [ (flHolder fl, flFirst fl) | fl <- fls ] ++ [ (lkHolder lk, lkFirst lk) | lk <- lists ]
        nodeFields = Map.fromList
            [ (flNode fl, Set.fromList
                [ f
                | fields <- Map.elems (envStructs env), (f, t) <- Map.toList fields
                , let t' = resolveType env t
                , ctPointers t' > 0, ctName t' == flNode fl
                ])
            | fl <- fls
            ]
        -- Filter to this definition's AST because a function name may have
        -- multiple definitions (e.g. per platform).
        breaksIn bs name defn =
            [ (getLexeme n, showNodePlain n, flHolder fl <> "." <> flFirst fl, how)
            | (n, fl, how) <- Map.findWithDefault [] (Just name) bs
            , n `elem` subnodes defn
            ]
        held = heldTypes env
        asValues = foldMap usedAsValues nodes
        counted = sizeCounted sizes
        countedPlaces = countedIn env fns counted
        -- Extract the final call of a counted-object releaser when it
        -- passes the object parameter directly.
        letGoIn name defn =
            [ (f, i, showNodePlain x, cn)
            | cn <- counted, cnReleaser cn == name
            , Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) (Fix (CompoundStmt stmts@(_ : _)))) <- [defn]
            , Fix (ExprStmt (Fix (FunctionCall f args))) <- [last stmts]
            , Just (object, _) <- [lookup (cnObjectAt cn) (zip [0 ..] (mapMaybe (declType env) params))]
            , (i, x@(Fix (VarExpr (L _ _ v)))) <- zip [0 ..] (map stripped args)
            , v == object
            ]
        byNameOnly name = Set.member name (sizeClosed sizes) && Set.notMember name asValues
        onces = onceFields env fns stores
        insides = insideFields env fns stores onces
        selves = Map.fromList
            [ (f, if length (filter (Map.member f) (Map.elems (envStructs env))) == 1 then Nothing else Just st)
            | (st, f) <- selfPointers, Set.notMember st (Set.fromList [ st' | (_, _, st', _) <- movedSelves ]) ]
        selfPointers = Set.toList (selfFields env byNameOnly fns stores)
        -- Pointers to their own object that a reallocation leaves in the memory.
        -- We don't follow them to where they may be set again.
        movedSelves =
            [ (file, unscopeStatic (fnName fn), st, (arg, f))
            | not (null selfPointers)
            , (file, ns) <- files, fn <- functions env ns, (arg, inside) <- movedIn env fn
            , (st, f) <- selfPointers, maybe True (Set.member st) inside
            ]
        least = leastBefore sizes
        constPs = constParamsOf nodes
        uniqueFields = Map.mapMaybe (\case { [x] -> Just x; _ -> Nothing }) $ Map.fromListWith (++)
            [ (fld, [(st, ty)]) | (st, fields) <- Map.toList (envStructs env), (fld, ty) <- Map.toList fields ]
        popCounts = Set.fromList [ (st, cnt) | ((st, _), cnt) <- Map.toList popPairs ]
        fnsWith done = concat $ parMap rseq (\(file, ns) ->
            let fileLeast = Map.findWithDefault Map.empty file least
                fileNotNull = notNullAt nulls file
                fileReturned = notNullReturned nulls file
                ds =
                    [ (file, ctx { cxLeast = Map.findWithDefault Map.empty pos fileLeast, cxNotNull = fileNotNull, cxReturned = fileReturned, cxEnds = listEnds, cxCounted = counted, cxLinks = links, cxLinked = lists, cxOnce = onces, cxInside = insides, cxSelf = selves, cxReports = not (byNameOnly (cxName ctx)), cxFlagged = fls, cxHolding = nodeFields, cxSwept = sweptIn env fls (cxTypes ctx) defn, cxBreaks = breaksIn broken (cxName ctx) defn, cxCopiers = copiers, cxUncounted = [ (getLexeme n, what, cn, how) | (n, what, cn, how) <- Map.findWithDefault [] (Just (cxName ctx)) uncounted, n `elem` defnNodes ], cxLetGo = letGoIn (cxName ctx) defn, cxAsks = asks, cxChains = inOrder, cxUniqueFields = uniqueFields, cxTrims = [ (position call, tr) | (call, tr) <- Map.findWithDefault [] (cxName ctx) trimmed, call `elem` defnNodes ], cxExternal = sizeExternal sizes, cxConstPs = constPs, cxPopPairs = popPairs, cxPopCounts = popCounts }, defn)
                    | (ctx, defn) <- concatMap (functionsIn env same stores lists held effects done) ns
                    , let L pos _ _ = cxLoc ctx
                          defnNodes = subnodes defn
                    ]
            in List.foldl' (\() (_, c, _) -> c `seq` ()) () ds `seq` ds) files
        defs = fnsWith Map.empty
        -- Group multiple definitions of the same function (such as platform
        -- variants) to merge summaries via 'eitherSummary'.
        baseByName = Map.fromListWith (flip (++)) [ (cxName ctx, [(k, def)]) | (k, def@(_, ctx, _)) <- zip [0 :: Int ..] defs ]
        knownFns = Map.keysSet baseByName
        funcTypedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- concatMap topSubnodes nodes ]
        cbCandidates = Map.fromList
            [ (name, [ (i, p) | (i, p) <- zip [0 ..] (cxParams ctx), Set.member p (cxFixed ctx), Set.notMember p (cxEscaped ctx), isFuncPtr ctx p ])
            | (name, [(_, (_, ctx, _))]) <- Map.toList baseByName
            ]
        isFuncPtr ctx p = case Map.lookup p (cxTypes ctx) of
            Just ty -> let t = resolveType env ty in ctPointers t == 1 && null (ctDims t) && Set.member (ctName t) funcTypedefs
            Nothing -> False
        -- Keep only callback parameters that are directly called or forwarded
        -- into another function's callback parameter.
        cbParams0 = Map.mapWithKey directCb cbCandidates
        directCb name ps = case Map.lookup name baseByName of
            Just [(_, (_, _, defn))] ->
                let invoked = Set.fromList [ v | Fix (FunctionCall (Fix (VarExpr (L _ _ v))) _) <- subnodes defn ]
                in filter (\(_, p) -> Set.member p invoked) ps
            _ -> []
        cbParams = growCb cbParams0
        growCb cur =
            let next = Map.mapWithKey stepCb cur
                stepCb name curPs = case Map.lookup name baseByName of
                    Just [(_, (_, ctx, defn))] ->
                        let cands = Map.findWithDefault [] name cbCandidates
                            forwarded = Set.fromList
                                [ p
                                | Fix (FunctionCall fe args) <- subnodes defn
                                , Just target <- [calleeName ctx fe]
                                , (j, _) <- Map.findWithDefault [] target cur
                                , Just (Fix (VarExpr (L _ _ p))) <- [stripped <$> lookup j (zip [0 ..] args)]
                                ]
                        in filter (\ip@(_, p) -> ip `elem` curPs || Set.member p forwarded) cands
                    _ -> curPs
            in if next == cur then Map.filter (not . null) cur else growCb next
        -- Discover reachable callback specialisations (bounded to twice the
        -- base function count) so higher-order helpers like @state_load@ do
        -- not merge unrelated callbacks into a spurious SCC.
        maxSpecs = 2 * Map.size baseByName
        specMap = discoverSpecs Map.empty (concatMap (\(_, (_, ctx, defn)) -> callsBinds (cxTypes ctx) Map.empty defn) (concat (Map.elems baseByName)))
        callsBinds types bound defn =
            [ (target, binds)
            | Fix (FunctionCall fe args) <- subnodes defn
            , Just target <- [case fe of
                Fix (VarExpr (L _ _ v)) -> Map.lookup v bound <|> if Map.notMember v types then Just v else Nothing
                _                       -> Nothing]
            , let ps = Map.findWithDefault [] target cbParams
            , not (null ps)
            , let binds = Map.fromList
                    [ (p, g)
                    | (i, p) <- ps
                    , Just arg <- [lookup i (zip [0 ..] args)]
                    , Just g <- [boundArgOf knownFns types bound arg]
                    ]
            , not (Map.null binds), Map.size binds <= 4
            ]
        discoverSpecs acc [] = acc
        discoverSpecs acc ((target, binds) : rest)
            | Map.size acc >= maxSpecs = acc
            | key <- specKey target binds
            , Map.member key acc = discoverSpecs acc rest
            | Just [(_, (file, ctx, defn))] <- Map.lookup target baseByName =
                let key = specKey target binds
                    acc' = Map.insert key (file, ctx { cxName = key, cxBound = binds, cxReports = False }, defn) acc
                    more = callsBinds (cxTypes ctx) binds defn
                in discoverSpecs acc' (rest ++ more)
            | otherwise = discoverSpecs acc rest
        activeSpecs = Map.keysSet specMap
        enrichCtx (file, ctx, defn) = (file, ctx { cxSpecs = activeSpecs, cxCbParams = cbParams, cxKnownFns = knownFns }, defn)
        specEntries = Map.fromList [ (key, [(k, enrichCtx def)]) | (k, (key, def)) <- zip [length defs ..] (Map.toList specMap) ]
        byName = Map.map (map (\(k, def) -> (k, enrichCtx def))) baseByName <> specEntries
        callsOf ds = nubOrd
            [ g
            | (_, (_, ctx, defn)) <- ds
            , Fix (FunctionCall fe args) <- subnodes defn
            , g <- maybe (if isBuiltinIndirect ctx fe then [] else indirectCallees ctx fe) pure (resolvedCallee ctx fe args)
            ]
        analyse (shared, names, others, client) done (file, ctx0, defn) =
            let (ctx, cfg, stmts) = analysed ctx0 { cxDone = done, cxHolders = shared, cxOthers = others, cxClient = client, cxSameEnds = Map.unionWith (++) (cxSameEnds ctx0) names } defn
                ends = endsOf ctx cfg stmts
            in (file, ctx, ends, stmts, summaryOfWith ctx ends stmts)
        analyseOne known done name =
            let ds = [ let r@(_, _, _, stmts, !su) = analyse known done def
                       in length stmts `seq` su `seq` (k, r)
                     | (k, def) <- Map.findWithDefault [] name byName ]
            in length ds `seq` (name, ds)
        analyseAll known done names = case names of
            [name] -> [analyseOne known done name]
            _      -> parMap rseq (analyseOne known done) names
        summarised done as = List.foldl' (\acc (name, ds) -> Map.insert name (foldr1 eitherSummary [ su | (_, (_, _, _, _, su)) <- ds ]) acc) done as
        -- Extract and strictly force per-function diagnostics immediately when
        -- an SCC settles so CFGs and dataflow facts are not retained across
        -- the remaining SCCs.
        extractErrors (file, ctx, ends, stmts, _)
            | not (Map.null (cxBound ctx)) || Set.member (cxName ctx) (sizeUnreached sizes) = []
            | otherwise =
                [ ErrorInfo (flLoc fl) [InFile file] (MayBeFreed (unscopeName (flWhat fl)) (cleanUse (flUse fl))) [] | fl <- failuresOf stmts ]
                ++ [ ErrorInfo loc [InFile file] (FreedInside (unscopeName what)) [] | (loc, what) <- nubOrd [ (loc, what) | (_, _, evs) <- stmts, Inside loc what <- evs ] ]
                ++ [ ErrorInfo loc [InFile file] (FreedOnList (unscopeName what) flag) [] | (loc, what, flag) <- nubOrd [ (loc, what, flag) | (_, _, evs) <- stmts, Unshown loc what flag <- evs ] ]
                ++ [ ErrorInfo loc [InFile file] (BreaksList (unscopeName what) list how) [] | (loc, what, list, how) <- nubOrd (cxBreaks ctx) ]
                ++ [ ErrorInfo (Just (cxLoc ctx)) [InFile file] (BreaksList (unscopeName (brWhat br)) (chNode ch) (brHow br)) []
                   | ch <- cxChains ctx, (name, br) <- chBreaks ch, name == cxName ctx ]
                ++ [ ErrorInfo loc [InFile file] (BreaksCount (unscopeName what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeName (cnMaker cn)) (unscopeName (cnReleaser cn)) how) []
                   | (loc, what, cn, how) <- nubOrdOn (\(loc, what, cn, how) -> (loc, what, cnCount cn, how)) (cxUncounted ctx) ]
                ++ [ ErrorInfo loc [InFile file] (BreaksCount (unscopeName what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeName (cnMaker cn)) (unscopeName (cnReleaser cn)) Lost) []
                   | (loc, what, cn) <- lostAt ctx countedPlaces [ (facts, n) | (facts, n, _) <- stmts ] [ (facts, Set.map placeObject returned) | (facts, returned, _, _) <- snd ends ] ]
                -- Verify that the final call of a counted-object releaser
                -- unconditionally frees the object regardless of return value.
                ++ [ ErrorInfo (getLexeme f) [InFile file] (BreaksCount (unscopeName what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeName (cnMaker cn)) (unscopeName (cnReleaser cn)) NotLetGo) []
                   | (f, i, what, cn) <- cxLetGo ctx
                   , not (any (\fr -> fsRoot fr == Param i && null (fsSteps fr) && not (fsUnlessNull fr) && fsSure fr) (calleeFrees ctx f)) ]
                ++ [ ErrorInfo (Just (cxLoc ctx)) [InFile file] (LeftFreed (unscopeName what) (unscopeName (cxName ctx))) []
                   | what <- nubOrd
                       [ what
                       | (facts, returned, _, _) <- snd ends
                       , let lefts = leftoversAt ctx facts (Set.map placeObject returned)
                             unnamed = Set.fromList [ anyIndex pl | (_, Nothing, _, pl) <- lefts ]
                       , (what, lv, told, pl) <- lefts
                       , not told
                       , isNothing lv || not (byNameOnly (cxName ctx))
                       -- Avoid duplicate wildcard reports when a concrete-index
                       -- leftover was already reported locally.
                       , isNothing lv || Set.notMember pl unnamed
                       ]
                   ]
        forceErrs [] = []
        forceErrs (e : es) =
            let !es' = forceErrs es
            in errLoc e `seq` errContext e `seq` errType e `seq` (e : es')
        emitResults as = concatMap (\(_, ds) ->
            [ (k, errs)
            | (k, res) <- ds
            , let !errs = forceErrs (extractErrors res)
            , not (null errs) ]) as
        -- The places that hold the same object when one of the functions ends, and
        -- the paths that lead to the same struct wherever another function sees it.
        learnt as =
            ( Set.unions [ holdersIn cleared ctx facts | (_, ctx, ends, _, _) <- own, facts <- endFacts ends ]
            , List.foldl' bothEqual Map.empty
                [ equalsIn cleared visible stored ctx facts
                | (_, ctx, ends, stmts, _) <- own
                , let stored = storedBy ctx stmts
                , (facts, visible) <- [ (fs, const True) | fs <- endFacts ends ]
                    ++ [ (fs, seenBy ctx fs args) | (fs, n, _) <- stmts, Fix (FunctionCall _ args) <- subnodes n ] ]
            )
          where
            own = [ a | (_, ds) <- as, (_, a@(_, ctx, _, _, _)) <- ds, Map.null (cxBound ctx) ]
            -- A call can only use a struct that was made here if there's a way to it
            -- from an argument or a global variable.
            seenBy ctx fs args =
                let reached = reachedFrom fs (foldMap (objectsOf . valueOf ctx fs) args <> globals fs)
                in \o -> case o of
                    Made _  -> Set.member o reached
                    Given{} -> Set.member o reached
                    _       -> True
            globals fs = Set.fromList [ t | Facts{ fPoints = pts } <- [fs], t@(Frame g) <- pmObjects pts, Map.member g (envGlobals env) ]
            -- Check whether the constructor of a struct stored a parameter in a field.
            storedBy ctx stmts =
                let calls = Map.fromList
                        [ (position e, Set.fromList (map fst (Map.findWithDefault [] g (cxKeeps ctx))))
                        | (_, n, _) <- stmts, e@(Fix (FunctionCall f _)) <- subnodes n, Just g <- [calleeName ctx f] ]
                in \o f -> case o of
                    Made pos -> Set.member f (Map.findWithDefault Set.empty pos calls)
                    _        -> False
            endFacts ends = [ facts | (facts, _, _, _) <- snd ends ]
        -- We don't know any more what these fields have. They're set to null somewhere.
        cleared = Map.keysSet (Map.filter (any (\(_, _, rhs) -> zeroIn (stZeros stores) rhs)) (stByField stores))
            <> Set.fromList [ (st, f) | st <- Set.toList (structsWithin env (Map.keysSet (stWhole stores))), Just fields <- [Map.lookup st (envStructs env)], f <- Map.keys fields ]
        -- Analyse a group of functions with the summaries of its callees.
        evalScc known done scc = case scc of
            AcyclicSCC name  -> let as = analyseAll known done [name] in finish as (summarised done as)
            CyclicSCC names' -> rounds (6 :: Int) names' done
          where
            names = flattenSCC scc
            finish as done' =
                let !es = emitResults as
                    firstRun = known == nothingKnown
                    !freedEntries = if firstRun
                        then [ let !objs = freedIn ds in length objs `seq` (name, objs) | (name, ds) <- as ]
                        else []
                    (!holders, !equals) = if firstRun then learnt as else (Set.empty, Map.empty)
                    !sumEntries = [ (name, su) | name <- names, Just su <- [Map.lookup name done'] ]
                    !forceSums = List.foldl' (\() (n, su) -> n `seq` su `seq` ()) () sumEntries
                    !forceFreed = List.foldl' (\() (n, os) -> n `seq` length os `seq` ()) () freedEntries
                in forceSums `seq` forceFreed `seq` Set.size holders `seq` Map.size equals `seq`
                    Settled names es freedEntries holders equals sumEntries
            rounds n ns before =
                let as = analyseAll known before ns
                    !done' = summarised before as
                in if all (\name -> Map.lookup name before == Map.lookup name done') ns
                   then finish as done'
                   else if n <= 1 then
                       grown (6 :: Int) ns (List.foldl' (flip (Map.adjust widenSummary)) done' ns)
                   else rounds (n - 1) ns done'
            -- Collect the faults of a group that didn't settle until there are no
            -- new ones, as each round only takes them one call further. If the
            -- SCC still doesn't settle within @n@ rounds, soundly collapse
            -- per-field paths to root-level @*Along = True@ summaries.
            grown n ns before =
                let as = analyseAll known before ns
                    new = summarised before as
                    next = List.foldl' (\acc name -> Map.adjust (\su -> maybe su (addFaults su) (Map.lookup name new)) name acc) before ns
                in if all (\name -> Map.lookup name before == Map.lookup name next) ns
                   then finish as before
                   else if n <= 1 then
                       widenedFaults ns (List.foldl' (flip (Map.adjust widenFaults)) next ns)
                   else grown (n - 1) ns next
            -- Once faults are collapsed to root-level @*Along = True@ entries,
            -- only finitely many roots exist; iterate to a fixpoint so widened
            -- faults propagate to all callers in the SCC.
            widenedFaults ns before =
                let as = analyseAll known before ns
                    new = summarised before as
                    next = List.foldl' (\acc name -> Map.adjust (\su -> maybe su (widenFaults . addFaults su) (Map.lookup name new)) name acc) before ns
                in if all (\name -> Map.lookup name before == Map.lookup name next) ns
                   then finish as before
                   else widenedFaults ns next
            widenFaults su = su
                { suFrees = eitherFrees [] [ f { fsSteps = [], fsAlong = True, fsLast = Nothing } | f <- suFrees su ]
                , suLeaves = collapseLeaves [ l { lvSteps = [], lvAlong = True } | l <- suLeaves su ]
                , suUses = collapseUses [ u { usSteps = [], usAlong = True } | u <- suUses su ]
                , suApart = nubOrd [ ap { apFreed = (apFreed ap) { fsSteps = [], fsSure = False, fsLeft = False, fsAlong = True, fsLast = Nothing } } | ap <- suApart su ]
                , suMoves = nubOrd [ (r, [], True) | (r, _, _) <- suMoves su ]
                }
        -- Get all objects that a function frees.
        freedIn ds =
            [ (ctx, freed)
            | (_, (_, ctx, ends, stmts, _)) <- ds
            , let !freed = Map.unionsWith mergeFreed [ fd | Facts{ fFreed = fd } <- [ fs | (fs, _, _) <- stmts ] ++ [ fs | (fs, _, _, _) <- snd ends ] ]
            , not (Map.null freed) ]
        addFaults a b = a
            { suFrees = eitherFrees (suFrees a) (suFrees b)
            , suLeaves = collapseLeaves (suLeaves a ++ suLeaves b)
            , suUses = collapseUses (suUses a ++ suUses b)
            , suApart = nubOrd (suApart a ++ suApart b)
            , suMoves = nubOrd (suMoves a ++ suMoves b)
            }
        widenSummary su = su
            { suGives = []
            , suTypes = Map.empty
            , suWhole = []
            , suReturns = Nothing
            , suUnlinks = []
            , suDetaches = []
            , suSpared = []
            , suPopped = []
            , suWays = []
            }
        nothingKnown = (Map.empty, Map.empty, [], ClientFrees Set.empty Set.empty)
        callsByName = Map.map callsOf byName
        groups = stronglyConnComp [ (name, name, Map.findWithDefault [] name callsByName) | name <- Map.keys byName ]
        settled = bottomUp callees seSummaries (evalScc nothingKnown) groups
        alone = Map.fromList [ (seNames se, seErrors se) | se <- settled ]
        holdersSeen = Set.unions (map seHolders settled)
        equalsSeen = List.foldl' bothEqual Map.empty (map seEquals settled)
        freedAlone = Map.fromList (concatMap seFreed settled)
        summaries = Map.fromList (concatMap seSummaries settled)
        callees name = Map.findWithDefault [] name callsByName
        -- A free may leave a pointer in another struct. We only know these
        -- places after we looked at all functions, so we look again at those that
        -- free one of these objects.
        results' = Map.fromList [ (seNames se, seErrors se) | se <- bottomUp callees seSummaries again groups ]
        againKnown = (sharedBetween, twoNames, filter (not . owned) (samePaths equalsSeen), clientFrees)
        again done scc
            | any (changed done) names = evalScc againKnown done scc
            | otherwise = Settled names (Map.findWithDefault [] names alone) [] Set.empty Map.empty [ (n, su) | n <- names, Just su <- [Map.lookup n summaries] ]
          where
            names = flattenSCC scc
        -- A callee may use another name for a place now. This only matters to
        -- callers that free something with two names.
        withoutUses = fmap (\su -> su { suUses = [] })
        changed done name = or
            [ any (\g -> withoutUses (Map.lookup g done) /= withoutUses (Map.lookup g summaries)) (filter (/= name) (Map.findWithDefault [] name callsByName))
              || meetsIn ds && not (Set.null (clTypes clientFrees))
              || or [ freesShared ctx { cxHolders = sharedBetween } twoNamed objects | (ctx, objects) <- Map.findWithDefault [] name freedAlone ]
            | Just ds <- [Map.lookup name byName] ]
        -- The functions that may call a client callback, and the types of the objects
        -- that it may free with a public function.
        clientFrees = ClientFrees meeting $ Set.fromList
            [ fsType fr
            | (name, ds) <- Map.toList publicFns, name `notElem` notFromCallbacks
            , or [ Set.member ty handles | (_, (_, ctx, _)) <- ds, ty <- paramStructs ctx ]
            , Just su <- [Map.lookup name summaries], not (any destroysArg (suFrees su)), fr <- suFrees su, fsType fr /= "" ]
        -- Callbacks may not destroy their arguments.
        destroysArg fr = case fsRoot fr of
            Param _ -> null (fsSteps fr) && Set.member (fsType fr) handles
            _       -> False
        publicFns = Map.filterWithKey (\name _ -> maybe False (Set.member name) (sizeOutside sizes)) byName
        -- Structs that client callbacks can get. They have no objects for the other
        -- public functions.
        handles = getting $ Set.fromList
            [ st | (_, ds) <- Map.toList byName, (_, (_, ctx, defn)) <- ds, Fix (FunctionCall f args) <- subnodes defn, st <- handedTo ctx f args ]
        getting hs =
            let hs' = hs <> Set.fromList
                    [ st
                    | (name, ds) <- Map.toList publicFns, name `notElem` notFromCallbacks
                    , or [ Set.member ty hs | (_, (_, ctx, _)) <- ds, ty <- paramStructs ctx ]
                    , maybe False (\ret -> Set.null (rsNew ret) && ret /= mempty) (Map.lookup name summaries >>= suReturns)
                    , Just st <- [Map.lookup name (envFunctions env) >>= structOf . resolveType env . sigReturn] ]
            in if Set.size hs' == Set.size hs then hs else getting hs'
        paramStructs ctx = mapMaybe (\v -> Map.lookup v (cxTypes ctx) >>= structOf . resolveType env) (cxParams ctx)
        structOf t = if ctPointers t == 1 && Map.member (ctName t) (envStructs env) then Just (ctName t) else Nothing
        meeting = growing (Map.keysSet (Map.filter (callsMeeting Set.empty) byName))
        growing ms =
            let ms' = ms <> Map.keysSet (Map.filter (any (`Set.member` ms)) callsByName)
            in if Set.size ms' == Set.size ms then ms else growing ms'
        callsMeeting ms ds = or [ meetsClient ctx ms f args | (_, (_, ctx, defn)) <- ds, Fix (FunctionCall f args) <- subnodes defn ]
        meetsIn = callsMeeting meeting
        twoNames = Map.fromListWith (++) [ (last (saLong sm), [sm]) | sm <- samePaths equalsSeen, owned sm ]
        -- We only take these pairs if the struct owns the other one. In a pointer back
        -- to an owner, the other struct may have a callback that leads here again.
        owned sm = case saLong sm of
            Field f : _ -> Set.member (saStruct sm, f) homes
            _           -> False
        twoNamed = Map.fromListWith (++) [ (f, [sm]) | sm <- concat (Map.elems twoNames), Field f <- nubOrd [last (saLong sm), last (saShort sm)] ]
        sharedBetween = holdersByField (Set.filter (\h -> not (null (hoObject h)) || Set.notMember (hoField h) homes) holdersSeen <> Set.fromList lastNodes)
        -- If a list may not be in order, the last node may be gone while there's
        -- still a pointer to it.
        lastNodes = [ Holder st [Field first] [Field end] (st, end) | ((st, end), (_, first)) <- queueEnds ]
        -- Fields that only get new objects. Such a field is where the object lives
        -- and not a second holder.
        homes = Set.fromList
            [ field
            | (field, ss) <- Map.toList (stByField stores)
            , Set.notMember field (stAddressed stores), Map.notMember field (stInitialised stores)
            , all (\(fn, _, rhs) -> zeroIn (stZeros stores) rhs || isNew fn (stripped rhs)) ss
            ]
        isNew fn = \case
            Fix (VarExpr (L _ _ v))
                | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores)) -> True
                | v `notElem` fnParams fn, values@(_ : _) <- valuesOf fn v -> all (\e -> zeroIn (stZeros stores) e || isCall e && isNew fn (stripped e)) values
            e@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _)) -> isFreshAlloc env e || (suReturns =<< Map.lookup g summaries) == Just mempty { rsNew = Set.singleton [] }
            _ -> False
        isCall e = case stripped e of { Fix FunctionCall{} -> True; _ -> False }
        -- All RHS values assigned or initialised to local v, or none if its
        -- address is taken (note: doesn't filter compound assignments like +=).
        valuesOf fn v
            | or [ True | Fix (UnaryExpr C.UopAddress x) <- subnodes (fnBody fn), Fix (VarExpr (L _ _ w)) <- [stripped x], w == v ] = []
            | otherwise = [ e | Fix (AssignExpr x _ e) <- subnodes (fnBody fn), Fix (VarExpr (L _ _ w)) <- [stripped x], w == v ]
                ++ [ e | Fix (VarDeclStmt d (Just e)) <- subnodes (fnBody fn), Just (w, _) <- [declType env d], w == v ]
        fnErrors = concatMap snd (sortOn fst (concat (Map.elems (if Map.null sharedBetween && Map.null twoNames && Set.null (clTypes clientFrees) then alone else results'))))
    in [ ErrorInfo (Just l) [InFile file] (FreesAsValue f) []
       | (file, ns) <- parsed, l@(L _ _ f) <- concatMap (freeingValues (Set.fromList (map fnName fns))) ns ]
       ++ [ ErrorInfo (getLexeme n) [InFile file] (BreaksList (unscopeStatic (showNodePlain n)) (flHolder fl <> "." <> flFirst fl) how) []
       | (file, ns) <- files
       , let tops = concatMap topSubnodes ns
       , (n, fl, how) <- nubOrd (Map.findWithDefault [] Nothing broken)
       , n `elem` tops
       ]
       ++ [ ErrorInfo (getLexeme n) [InFile file] (BreaksCount (unscopeStatic what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeStatic (cnMaker cn)) (unscopeStatic (cnReleaser cn)) how) []
          | (file, ns) <- files
          , let tops = concatMap topSubnodes ns
          , (n, what, cn, how) <- nubOrdOn (\(n, what, cn, how) -> (n, what, cnCount cn, how)) (Map.findWithDefault [] Nothing uncounted)
          , n `elem` tops
          ]
       ++ [ ErrorInfo (getLexeme arg) [InFile file] (LeftFreed (showNodePlain arg <> "->" <> f) name) [] | (file, name, _, (arg, f)) <- movedSelves ]
       ++ fnErrors

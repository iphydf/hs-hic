{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE StrictData            #-}

-- | Walk the statements of a function and find uses of freed memory.
module Language.Hic.Refined.Lifetimes.Walk
    ( storeChanges
    , assignChanges
    , Event (..)
    , fromNewer
    , isBuiltinIndirect
    , meetsClient
    , handedTo
    , walk
    , nodeGiven
    , Ways (..)
    , Stepped (..)
    , callerNumber
    , lastStepsOf
    , popCountPlaces
    , describePlace
    , fromRoot
    , fromRootAlongWith
    , freedFromRoot
    , scopeEnd
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (foldM)
import           Control.Monad.Identity                   (Identity (..))
import           Data.Containers.ListUtils                (nubOrd, nubOrdOn)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import qualified Data.IntMap.Strict                       as IntMap
import           Data.List                                (elemIndex, inits,
                                                           isPrefixOf, tails)
import qualified Data.List                                as List
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (catMaybes, fromMaybe,
                                                           isJust, isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Data.Text.Read                           as TR
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Core.DataFlow               (DataFlow (..))
import           Language.Hic.Core.Errors                 (NullUse (..))
import           Language.Hic.Refined.BufferSize          (Counted (..),
                                                           Known (..))
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           Param (paramType),
                                                           Signature (..),
                                                           changesNothing,
                                                           integerType,
                                                           isNullptr,
                                                           resolveType,
                                                           stripped, subnodes,
                                                           typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (Range (..),
                                                           keepsValue)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Chains              (Chain (..))
import           Language.Hic.Refined.Counted             (Trim (..))
import           Language.Hic.Refined.Effects             (Effects, Loc (..),
                                                           OutsideCallback (..),
                                                           callEffects,
                                                           expandIn, footprint,
                                                           keepsObjects,
                                                           mayChange, storeAt)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import           Language.Hic.Refined.Lifetimes.Changes
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.Linked              (Flagged (..),
                                                           Linked (..))
import           Language.Hic.Refined.SameObjects         (copiedArgs, pathStep,
                                                           structName, zeroIn)

-- | Check whether a conjunction of comparisons is satisfiable (each
-- constrained value or value difference has at least one satisfying integer).
possible :: Set Taken -> Bool
possible taken = ok && all meets (Map.elems grouped)
  where
    items = mapMaybe constraintOf (Set.toList taken)
    ok = and [ b | Left b <- items ]
    grouped = Map.fromListWith (++) [ (k, [c]) | Right (k, c) <- items ]

-- | Record that newly allocated target @t@ is a copy of @sources@.
copiedTo :: Target -> Set Target -> Facts -> Facts
copiedTo _ _ Unreached = Unreached
copiedTo t sources facts
    | Set.null sources = facts
    | otherwise = facts { fCopied = Map.insertWith (<>) t sources (fCopied facts) }

-- | Demote an existing target to 'Older' before reusing its name for a
-- newly created or modified object.
retire :: Target -> Facts -> Facts
retire t = retireAll [t]

-- | Path of the pointer to the enclosing object for a field access (e.g.
-- @p@ for @p->data@). Returns 'Nothing' for variables or array elements.
holderPath :: Path -> Maybe Path
holderPath (Path root steps) = case dropWhile isField (reverse steps) of
    Deref : rest -> Just (Path root (reverse rest))
    _            -> Nothing
  where
    isField = \case
        Field _ -> True
        _       -> False

-- | Check whether a place is a list-head field ('lkFirst') on one of
-- @holders@, or a @next@/@prev@ link field on a node reached from @holders@
-- via list links.
inList :: Ctx Text -> Linked -> Set Target -> Place -> Bool
inList ctx lk holders (Place t s) = case s of
    [Field f] | f == lkFirst lk -> holder t
              | f `elem` [lkNext lk, lkPrev lk] -> node t
    _ -> False
  where
    holder = \case
        Older u -> holder u
        u       -> Set.member u holders
    node u = targetType ctx u == Just (lkNode lk) && case u of
        Stored v [Field f] _ -> f == lkFirst lk && holder v || f `elem` [lkNext lk, lkPrev lk] && node v
        Within _ (Just steps) v -> all linkStep steps && (holder v || node v)
        Older v -> node v
        _ -> False
    linkStep = \case
        Field f -> f `elem` [lkFirst lk, lkNext lk, lkPrev lk]
        Deref -> True
        _ -> False

-- | Change the facts of a call. The places stay the same if only 'fGuards'
-- changed.
withFacts :: Ctx Text -> Facts -> AtCall -> AtCall
withFacts ctx facts at
    | guarded Set.empty facts == guarded Set.empty (atFacts at) = at { atFacts = facts }
    | otherwise = atCall ctx facts (atArgs at)

-- | Substitute parameter index placeholders (@"#k"@) in callee steps using
-- the caller's argument expressions, replacing @"#ret"@
-- with @"*"@.
indicesIn :: Ctx Text -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
indicesIn ctx args = map (indexIn ctx args)

-- | Place overwritten whole by @memset(..., 0, n)@, @crypto_memzero@, or
-- @sodium_memzero@: a single non-array target in a strong object whose
-- pointee type matches @sizeof@.
zeroed :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> Maybe Place
zeroed ctx f args facts = do
    (dst, size) <- case (calleeName ctx f, args) of
        (Just "memset", [d, Fix (LiteralExpr _ (L _ _ "0")), n]) -> Just (d, n)
        (Just name, [d, n]) | name `elem` ["crypto_memzero", "sodium_memzero"] -> Just (d, n)
        _ -> Nothing
    pointed <- typeOfExpr env (cxTypes ctx) dst >>= derefType env
    sized <- case stripped size of
        Fix (SizeofType t) -> Just (resolveType env (typeOfDecl t))
        Fix (SizeofExpr x) -> typeOfExpr env (cxTypes ctx) x
        _                  -> Nothing
    [pl] <- Just (Set.toList (ptTargets (valueOf ctx facts dst)))
    if pointed == sized && null (ctDims pointed) && strongPlace pl then Just pl else Nothing
  where
    env = cxEnv ctx

-- | Attach a 'Dangling' mark to a place unless its enclosing object is
-- already freed for good or the place is a self-referential field.
markPlace :: Ctx Text -> Place -> Dangling -> Facts -> Facts
markPlace _ _ _ Unreached = Unreached
markPlace ctx pl d facts
    | goneAt facts (placeObject pl) || selfPlace ctx pl = facts
    | otherwise = facts { fPoints = pmInsert pl value { ptDangling = Set.insert d (ptDangling value) } (fPoints facts) }
  where
    value = ownValueAt ctx facts pl

-- | Make a pointer that may point into any argument of a call. We use this for
-- pointers in a returned struct if there is no summary for them.
givenAny :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Text -> Pointer
givenAny ctx facts args ty = pointingTo (Set.fromList [ Place (within ty t) [] | t <- if null given then [Frame ""] else given ])
  where
    given = concatMap reached args
    reached arg
        | isStruct ctx arg = concat [ Set.toList (objectsOf (valueAt ctx facts (Place t (s ++ rel)))) | (Place t s, t') <- lvalues ctx facts arg, rel <- maybe [] (pointerSteps (cxEnv ctx) . resolveType (cxEnv ctx)) t' ]
        | isPointerLike ctx arg = Set.toList (objectsOf (valueOf ctx facts arg))
        | otherwise = []

-- | Clear all recorded 'fPoints' and 'fWhole' entries for local variable @v@
-- (e.g. on re-declaration of a local struct inside a loop).
forget :: Text -> Facts -> Facts
forget _ Unreached = Unreached
forget v facts = facts
    { fPoints = pmDeleteObject frame (fPoints facts)
    , fWhole = pmDeleteObject frame (fWhole facts)
    , fDetached = if Set.null (fDetached facts) then fDetached facts else Set.filter (\case { (_, Right (Place t _), _) -> t /= frame; _ -> True }) (fDetached facts)
    }
  where
    frame = Frame v

-- | Update 'fFrom' and 'fLoose' after assigning @rhs@ to @v@, propagating
-- link provenance from copied variables or recording @v@ as read from a
-- singly-owned list link (e.g. @p = pp->next@). Uses the pre-assignment facts
-- @before@ for @pp@'s prior copies and updates the post-assignment @facts@.
readLink :: Ctx Text -> Facts -> Text -> C.Node (Lexeme Text) -> Facts -> Facts
readLink _ _ _ _ Unreached = Unreached
readLink ctx before v rhs facts = case (copyOf ctx rhs, link) of
    (Just x, _) | x /= v -> facts
        { fFrom = maybe id (Map.insert v) (Map.lookup x (fFrom facts)) (fFrom facts)
        , fLoose = maybe id (\(f, ls, _) -> Map.insert v (f, ls, Path v [])) (Map.lookup x (fLoose facts)) (fLoose facts)
        }
    (_, Just (names, f)) | not (Set.null names) -> facts { fFrom = Map.insert v (names, f) (fFrom facts) }
    _ -> facts
  where
    env = cxEnv ctx
    link = do
        p <- readPathOf (stripped rhs)
        h <- throughOf ctx p
        [Deref, Field f] <- Just (drop (length (pathSteps h)) (pathSteps p))
        ty <- resolveType env <$> typeOfExpr env (cxTypes ctx) rhs
        if ctPointers ty == 1 && Set.member (ctName ty, f) (cxLinks ctx)
            then Just (Set.delete v (cursorNames before h), f)
            else Nothing

-- | Propagate 'fLoose' when a variable pointing to a loose node is stored
-- into a single strong place (e.g. @ev->deleted = next@), updating the
-- post-store facts.
storeLink :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Facts -> Facts
storeLink _ _ _ Unreached = Unreached
storeLink ctx lhs rhs facts = case (readPathOf (stripped lhs), copyOf ctx rhs >>= (`Map.lookup` fLoose facts)) of
    (Just q, Just (f, ls, _)) | [(Place t _, _)] <- placesOf ctx facts q, strongTarget t -> facts { fLoose = Map.insert (pathName q) (f, ls, q) (fLoose facts) }
    _ -> facts

-- | Assign pointer @value@ (optionally copied from @source@) to @v@, first
-- retiring any places indexed by @v@ via 'retireIndexVar'.
assignVar :: Ctx Text -> Text -> Maybe Text -> Pointer -> Facts -> Facts
assignVar ctx v source value facts = assignVarWith True ctx v source value facts

-- | Find the objects freed by a call from its 'Frees' list, narrowing untyped
-- 'Within' targets to 'fsType'. Each entry has its 'Dangling' mark, cursor
-- names (for direct argument or global frees), and @(root, steps)@ key.
freedBy :: Ctx Text -> C.Node (Lexeme Text) -> ((Root, [Step]) -> Bool) -> [Frees] -> AtCall -> [(Target, Dangling, Set Text, (Root, [Step]))]
freedBy ctx e leaving frees at@(AtCall facts args _) =
    [ (t', Dangling (Just t') (if fsUnlessNull fr then Just (Made (position e)) else Nothing) False (not (fsAlong fr) && (fsLeft fr || leaving (fsRoot fr, fsSteps fr))) (fsAlong fr) (fsType fr) False, names, (fsRoot fr, fsSteps fr))
    | fr <- frees
    , let names
            | fsAlong fr = Set.empty
            | otherwise = case (fsSteps fr, fsRoot fr) of
                ([], Param k) | Just p <- lookup k (zip [0 ..] args) >>= readPathOf . stripped -> cursorNames facts p
                ([], Global g) -> cursorNames facts (Path g [])
                _ -> Set.empty
    , t <- Set.toList (rootObjects at (fsRoot fr) (fsSteps fr))
    , let t' = if fsAlong fr then Within (fsType fr) (callerIndices ctx args <$> fsLast fr) (withinBase t) else retype (fsType fr) t
    ]

-- | Targets unconditionally freed by a call on every exit path: 'fsSure'
-- entries that resolve to a single concrete object ('oneObject').
sureFrees :: Ctx Text -> [Frees] -> AtCall -> Set Target
sureFrees ctx frees at = Set.fromList
    [ t
    | fr <- frees, fsSure fr, not (fsAlong fr)
    , [t] <- [Set.toList (rootObjects at (fsRoot fr) (fsSteps fr))]
    , oneObject t
    -- If the pointer is null, the object may still be in another place.
    , case fsSteps fr of
        [] -> case fsRoot fr of
            Param k | Just arg <- lookup k (zip [0 ..] (atArgs at)) ->
                not (ptNull (valueOf ctx (atFacts at) arg))
                || any (\(Place o s, _) -> t == storedAt ctx o s 0) (lvalues ctx (atFacts at) arg)
            _ -> True
        _ -> and [ not (ptNull (valueAt ctx (atFacts at) pl)) || t == storedAt ctx o s 0 | pl@(Place o s) <- holdersOf at (fsRoot fr) (fsSteps fr) ]
    ]

-- | Add a cast to each integer argument that doesn't fit into the parameter
-- type. Without it, we would think that the callee uses the original number as
-- an index or in a comparison. Remove the casts that change nothing.
convertedArgs :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [C.Node (Lexeme Text)]
convertedArgs ctx facts f args = zipWith given args (maybe [] sigParams (signatureOf ctx f) ++ repeat Nothing)
  where
    env = cxEnv ctx
    given arg mp = case mp of
        Just p | let ty = paramType p, Just it <- integerType env ty ->
            let arg' = unconvertedHere ctx facts arg
            in if keepsValue (numberType env (cxTypes ctx) arg') (Just it) (rangeHere ctx facts arg') then arg' else Fix (CastExpr (Fix (TyStd (L (C.AlexPn 0 0 0) C.IdStdType (ctName ty)))) arg')
        _ -> arg

-- | Strip synthetic call-result comparisons ('isResult') from 'fGuards', and
-- the pointers the calls returned.
withoutResults :: Facts -> Facts
withoutResults told = case dropped told of
    Unreached -> Unreached
    facts | not (any (any result) (fGuards facts)) -> facts
          | otherwise -> facts { fGuards = Set.map (Set.filter (not . result)) (fGuards facts) }
  where
    dropped = \case
        facts@Facts{} | not (Set.null (fResults facts)) -> facts
            { fPoints = List.foldl' (\m pos -> pmDeleteObject (placeObject (resultPlace pos)) m) (fPoints facts) (Set.toList (fResults facts))
            , fResults = Set.empty
            }
        facts -> facts
    result t = maybe False isResult (tkNow t) || case tkRhs t of
        Right (Just p, _) -> isResult p
        _                 -> False

-- | Copy comparisons on @rhs@'s synthetic call-result path onto destination
-- path @p@ of type @ty@ (with 'tkStart' cleared). Leave out those on a value
-- that the type can't hold.
resultIn :: Ctx Text -> C.Node (Lexeme Text) -> Maybe CType -> Path -> Facts -> Facts
resultIn _ _ _ _ Unreached = Unreached
resultIn ctx rhs ty p facts = case unconverted (cxEnv ctx) (cxTypes ctx) rhs of
    call@(Fix FunctionCall{}) ->
        let r = Just (resultPath (position call))
        in facts { fGuards = Set.map (\way -> way <> Set.fromList [ t { tkNow = Just p, tkStart = Nothing } | t <- Set.toList way, tkNow t == r, Left k <- [tkRhs t], held call (tkOp t) k ]) (fGuards facts) }
    Fix (TernaryExpr _ a b) -> resultIn ctx b ty p (resultIn ctx a ty p facts)
    _ -> facts
  where
    held call op k = case (op, ty >>= integerType (cxEnv ctx)) of
        (Equal, Just it) -> keepsValue Nothing (Just it) (Range (Just k) (Just k))
        _                -> keepsAll (cxEnv ctx) (valueType ctx call) ty

-- | Check whether a write to @lhs@ may modify path @q@ (with footprint
-- @foot@), checking direct variable writes, overlapping paths, non-escaping
-- local arrays, and general effect footprints.
storeChanges :: Ctx Text -> C.Node (Lexeme Text) -> Path -> [Loc] -> Bool
storeChanges ctx lhs q foot = case readPathOf (stripped lhs) of
    Just p | null (pathSteps p) -> pathRoot p == pathRoot q || pathRoot p `elem` pathVars q || isJust (askedOf q) && reached (pathRoot p) && stores
           | pathName p `nameThrough` pathName q -> True
           | ownArray p -> LOwn (pathRoot p) `elem` foot
    _ -> stores
  where
    stores = maybe True (\eff -> mayChange (cxEffects ctx) eff foot) (storeAt (cxEffects ctx) (cxTypes ctx) reached lhs)
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))
    ownArray p = not (reached (pathRoot p)) && Deref `notElem` pathSteps p
        && maybe False (not . null . ctDims . resolveType (cxEnv ctx)) (Map.lookup (pathRoot p) (cxTypes ctx))

-- | Check whether assigning @rhs@ to @lhs@ may modify path @q@. A zero
-- store only zeroes pointers inside @lhs@ without modifying pointed-to
-- objects, so paths dereferencing through @lhs@ are unaffected.
assignChanges :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Path -> [Loc] -> Bool
assignChanges ctx lhs rhs q foot = storeChanges ctx lhs q foot && (not (zeroIn (cxZeros ctx) rhs) || inPlace)
  where
    inPlace = case readPathOf (stripped lhs) of
        Just p | pathRoot p == pathRoot q, pathSteps p `isPrefixOf` pathSteps q -> Deref `notElem` drop (length (pathSteps p)) (pathSteps q)
        _ -> True

-- | Check whether buffer-size ('cxKnown') or nullability ('cxNotNull') facts
-- at call @e@ rule out a callee 'Guard'.
ruledOut :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Guard -> Bool
ruledOut ctx e args (Guard root steps cmp rhs) = case rhs of
    Const k -> case rangeOf root steps of
        Just (lo, hi) -> case cmp of
            Equal    -> maybe False (> k) lo || maybe False (< k) hi
            NotEqual -> lo == Just k && hi == Just k
            Below    -> maybe False (>= k) lo
            AtMost   -> maybe False (> k) lo
            Above    -> maybe False (<= k) hi
            AtLeast  -> maybe False (< k) hi
        Nothing -> False
    At r2 s2 ->
        let r1 = rangeOf root steps
            r2' = rangeOf r2 s2
            p1 = callerPath root steps
            p2 = callerPath r2 s2
            namesOf p = nubOrd [pathName p, pathName (cxCanonical ctx p)]
            rel pred' = fromMaybe False $ do
                kn <- cxKnown ctx
                a <- p1
                b <- p2
                Just (any (\(na, nb) -> pred' kn Nothing na nb) [ (na, nb) | na <- namesOf a, nb <- namesOf b ])
            sameP = isJust p1 && p1 == p2
            lt = rel knownBelow || fromMaybe False ((\(_, hi1) (lo2, _) -> hi1 < lo2) <$> (r1 >>= \(a, b) -> (,) <$> Just a <*> b) <*> (r2' >>= \(a, b) -> (,) <$> a <*> Just b))
            gt = rel (\kn pos a b -> knownBelow kn pos b a) || fromMaybe False ((\(lo1, _) (_, hi2) -> lo1 > hi2) <$> (r1 >>= \(a, b) -> (,) <$> a <*> Just b) <*> (r2' >>= \(a, b) -> (,) <$> Just a <*> b))
            le = lt || sameP || rel knownAtMost || fromMaybe False ((\(_, hi1) (lo2, _) -> hi1 <= lo2) <$> (r1 >>= \(a, b) -> (,) <$> Just a <*> b) <*> (r2' >>= \(a, b) -> (,) <$> a <*> Just b))
            ge = gt || sameP || rel (\kn pos a b -> knownAtMost kn pos b a) || fromMaybe False ((\(lo1, _) (_, hi2) -> lo1 >= hi2) <$> (r1 >>= \(a, b) -> (,) <$> a <*> Just b) <*> (r2' >>= \(a, b) -> (,) <$> Just a <*> b))
        in case cmp of
            Equal    -> lt || gt
            NotEqual -> le && ge
            Below    -> ge
            AtMost   -> gt
            Above    -> le
            AtLeast  -> lt
  where
    env = cxEnv ctx
    callerPath (Param i) s = lookup i (zip [0 ..] args) >>= readPathOf . unconverted env (cxTypes ctx) >>= \p -> Just p { pathSteps = pathSteps p ++ callerIndices ctx args s }
    callerPath (Global g) s = Just (Path g (callerIndices ctx args s))
    callerPath Asked{} _ = Nothing
    callerPath Result _ = Nothing
    rangeOf r s = case (r, s) of
        (Param i, []) -> lookup i (zip [0 ..] args) >>= \arg -> case constantOf env arg of
            Just v -> Just (Just v, Just v)
            -- Treat pointer arguments as @0@ when null and @>= 1@ when
            -- proven non-null.
            Nothing | isPointer ctx arg -> if isNullptr arg then Just (Just 0, Just 0) else if Set.member i (cxNotNull ctx e) then Just (Just 1, Nothing) else Nothing
                    | otherwise -> readPathOf (unconverted env (cxTypes ctx) arg) >>= known
        _ -> callerPath r s >>= \p -> pairedNonNull p <|> known p
    pairedNonNull p = do
        kn <- cxKnown ctx
        Field fld : revPre <- Just (reverse (pathSteps p))
        let pre = reverse revPre
        st <- Map.lookup (pathRoot p) (cxTypes ctx) >>= \ty -> foldM (pathStep env) ty pre >>= structName env
        let lens = [ len | fp <- Map.findWithDefault [] st (envPairs env), fpBuffer fp == fld, len <- fpLength fp : toList (fpCount fp) ++ toList (fpOffset fp) ]
            positive len = any (\q -> maybe False (>= 1) (knownLeast kn Nothing q)) [pathName lp, pathName (cxCanonical ctx lp)]
              where lp = p { pathSteps = pre ++ [Field len] }
        if any positive lens then Just (Just 1, Nothing) else Nothing
    known p = cxKnown ctx >>= \kn -> Just (knownLeast kn Nothing (pathName p), knownMost kn Nothing (pathName p))

-- | Diagnostic or summary event recorded while stepping a statement.
data Event
    = Failed Failure
    | Follows Uses
    | Assumes Apart
    | Inside (Maybe (Lexeme Text)) Text
      -- ^ Free through a pointer into an object or to a variable: call location
      -- and pointer expression text.
    | Unshown (Maybe (Lexeme Text)) Text Text
      -- ^ Free of a flagged-list node without a known clear flag: call
      -- location, pointer expression text, and flag expression text.
    deriving (Eq, Ord)

-- | Per-path post-statement facts paired with the events emitted on each
-- path.
type Walked = [(Facts, [Event])]

-- | Lift a single 'Facts' state with no events.
alone :: Facts -> Walked
alone facts = [(facts, [])]

-- | Lift multiple 'Facts' states with no events.
onWays :: [Facts] -> Walked
onWays = map (\fs -> (fs, []))

-- | Sequence a 'Walked' computation, preserving events from paths that
-- become unreachable (@[]@). Events from @walked@ are attached only to the
-- first resulting path to avoid duplicating them across every callee way.
andThen :: Walked -> (Facts -> Walked) -> Walked
andThen walked k = concat
    [ case fs of
        Unreached -> [(Unreached, evs)]
        Facts{} -> case k fs of
            []                 -> [(Unreached, evs)]
            (fs1, evs1) : rest -> (fs1, evs ++ evs1) : rest
    | (fs, evs) <- walked
    ]

-- | Replace 'fGuards' in a reachable 'Facts' state.
guarded :: Set (Set Taken) -> Facts -> Facts
guarded _ Unreached = Unreached
guarded ways facts  = facts { fGuards = ways }

-- | Balanced pairwise reduction of 'joinFacts' so joining @K@ post-call paths
-- has @O(log K)@ depth rather than an @O(K^2)@ linear chain of 'defaultAt'
-- lookups.
joinAll :: Ctx Text -> [Facts] -> Facts
joinAll _ []      = Unreached
joinAll _ [x]     = x
joinAll ctx xs    = joinAll ctx (pair xs)
  where
    pair (a : b : rest) = joinFacts ctx a b : pair rest
    pair rest           = rest

-- | Merge paths sharing identical 'fGuards' or identical non-guard facts
-- (combining their guards), widening to a single joined path if more than
-- 'maxWays' remain.
gather :: Ctx Text -> Walked -> Walked
gather = gatherBy id

-- | Like 'gather', projecting each guard conjunction through @key@ when
-- grouping paths. Keeps event lists lazy so intermediate 'fixpoint' iterations
-- never force event construction.
gatherBy :: (Set Taken -> Set Taken) -> Ctx Text -> Walked -> Walked
gatherBy _ _ walked@[(Facts{ fGuards = ways }, _)] | not (Set.null ways) = walked
gatherBy key ctx walked = capped (foldr same [] byKey)
    ++ [ (Unreached, concat unreached) | not (null unreached) ]
  where
    unreached = [ e | (Unreached, e) <- walked ]
    byKey =
        [ (joinAll ctx (reverse fss), concat (reverse evss))
        | (fss, evss) <- Map.elems $ Map.fromListWith (\(f1, e1) (f0, e0) -> (f1 ++ f0, e1 ++ e0))
            [ (Set.map key ways, ([fs], [evs])) | (fs@Facts{ fGuards = ways }, evs) <- walked, not (Set.null ways) ]
        ]
    same (fs, evs) acc = case break (\(g, _) -> bare g == bare fs) acc of
        (before, (g, eg) : after) -> before ++ (mergeGuards g fs, eg ++ evs) : after
        _                         -> (fs, evs) : acc
    mergeGuards g@Facts{} fs@Facts{} = g { fGuards = eitherWay (fGuards g <> fGuards fs) }
    mergeGuards g fs                 = joinFacts ctx g fs
    bare = guarded Set.empty
    capped ws
        | length ws > maxWays = [(joinAll ctx (map fst ws), concatMap snd ws)]
        | otherwise = ws

-- | Merge incoming paths at a CFG join point, keeping paths separated by
-- comparisons on unmodified ('cxSteady') values (after stripping transient
-- call-result guards), up to 'maxWays'.
gatherWays :: Ctx Text -> [Facts] -> [Facts]
gatherWays ctx fss
    | length byKey <= maxWays = byKey
    | not (Set.null (cxPopCounts ctx)), length popOnly <= maxWays = popOnly
    | otherwise = [joinAll ctx byKey]
  where
    reached = [ (fs, ways) | fs@Facts{ fGuards = ways } <- map withoutResults fss, not (Set.null ways) ]
    groupBy pred' = map (fewest . joinAll ctx . reverse) $ Map.elems $ Map.fromListWith (++)
        [ (key, [guarded sets fs]) | (fs, ways) <- reached, (key, sets) <- Map.toList (keyed pred' ways) ]
    byKey
        -- Fast path: with no steady compared values and no counted pop pairs,
        -- join all reachable paths.
        | Set.null (cxSteady ctx) && Set.null (cxPopCounts ctx) = [ fewest (joinAll ctx (map fst reached)) | not (null reached) ]
        | otherwise = groupBy (keepsApart ctx)
    popOnly = groupBy (isPopGuard ctx)
    -- Partition the guard disjunction by the chosen projection.
    keyed pred' sets = Map.fromListWith (<>) [ (Set.filter pred' way, Set.singleton way) | way <- Set.toList sets ]
    fewest fs@Facts{ fGuards = ways } = guarded (eitherWay ways) fs
    fewest Unreached = Unreached

-- | Merge the ways that reach a loop header into those from before. Once there
-- were too many ways to keep them apart, they stay merged, or the fixpoint could
-- go back and forth.
widenWays :: Ctx Text -> [Facts] -> [Facts] -> [Facts]
widenWays ctx old new = case gatherWays ctx (old ++ map unmarked new) of
    ways@(_ : _ : _) | any merged old -> [joinAll ctx ways]
    [way] | any merged old || length old > 1 -> [marked way]
    ways -> ways
  where
    merged = \case
        Facts{ fStale = names } -> Set.member mark names
        Unreached               -> False
    marked   = onStale (Set.insert mark)
    unmarked = onStale (Set.delete mark)
    onStale f = \case
        fs@Facts{} -> fs { fStale = f (fStale fs) }
        Unreached  -> Unreached
    -- Not the name of a path.
    mark = "#merged"

-- | True if a guard keeps paths apart after a statement: a call-result
-- guard, a comparison on 'cxSteady' paths, or a comparison between a
-- @safePopPairs@ count field and a 'cxSteady' path.
keepsApart :: Ctx Text -> Taken -> Bool
keepsApart ctx t = case (tkNow t, tkRhs t) of
    (Just p, Left _)              -> isResult p || isSteadyPath ctx p
    (Just lp, Right (Just rp, _)) -> isResult lp || isResult rp || (isSteadyPath ctx lp && isSteadyPath ctx rp) || isPopGuard ctx t
    _                             -> False

isSteadyPath :: Ctx Text -> Path -> Bool
isSteadyPath ctx p = not (Set.null (cxSteady ctx)) && Set.member (pathName p) (cxSteady ctx)

isPopGuard :: Ctx Text -> Taken -> Bool
isPopGuard ctx t = case (tkNow t, tkRhs t) of
    (Just lp, Right (Just rp, _)) -> (isPopCount ctx lp && isSteadyPath ctx rp) || (isPopCount ctx rp && isSteadyPath ctx lp)
    _                             -> False

isPopCount :: Ctx Text -> Path -> Bool
isPopCount ctx p
    | Set.null (cxPopCounts ctx) = False
    | otherwise = case reverse (pathSteps p) of
        Field fld : revPre -> case Map.lookup (pathRoot p) (cxTypes ctx) >>= \ty -> foldM (pathStep (cxEnv ctx)) ty (reverse revPre) >>= structName (cxEnv ctx) of
            Just st -> Set.member (st, fld) (cxPopCounts ctx)
            Nothing -> False
        _ -> False

-- | Check whether a place never points to a freed node of a list, or to freed
-- memory in one, while this function runs ('Chain').
keptInOrder :: Ctx Text -> Place -> Bool
keptInOrder ctx pl = case provedChains of
    [] -> False
    cs ->
        let pt = placeType ctx pl >>= pointee (cxEnv ctx)
            fa = chainFieldAt ctx pl
        in or [ pt == Just (chNode ch) || maybe False (\(st, f) -> st == chNode ch && Set.member f (chData ch)) fa | ch <- cs ]
  where
    provedChains = [ ch | ch <- cxChains ctx, Set.member (baseName (cxName ctx)) (chProved ch) ]

used :: Ctx Text -> NullUse -> C.Node (Lexeme Text) -> Walked -> Walked
used ctx use e = map $ \(facts, evs) -> case facts of
    Facts{} | isPointer ctx e ->
        let value = valueOf ctx facts e
        in (facts, evs ++ [ Failed (Failure (getLexeme e) (showNodePlain e) use) | not (Set.null (ptDangling value)) ] ++ map Follows (followed ctx False (objectsOf value))
            ++ [ Assumes ap | isJust (copyOf ctx e), ap <- takenApart ctx facts (objectsOf value) ])
    _ -> (facts, evs)

-- | Find what was freed so far through other parameters or globals than the
-- objects are reached from. After a reallocation, the new memory has the name
-- of the array and the old memory has the name of an older object.
takenApart :: Ctx Text -> Facts -> Set Target -> [Apart]
takenApart _ Unreached _ = []
takenApart ctx facts objects
    | Map.null (fFreed facts) || null objRoots = []
    | otherwise = nubOrd
        [ Apart root steps (Frees root' steps' ty False False False along lastSt)
        | (o, root, steps) <- objRoots
        , (root', steps', along, ty, lastSt) <- freedRoots
        , root' /= root
        , maybeFreed ctx (if ty == "" then Nothing else Just ty) o
        ]
  where
    objRoots = [ (o, root, steps) | o <- Set.toList objects, Just (root, steps) <- [fromRoot ctx o] ]
    onlyRootFrame = case nubOrd [ root | (_, root, _) <- objRoots ] of
        [Param k]  -> lookup k (zip [0 ..] (cxParams ctx))
        [Global g] -> Just g
        _          -> Nothing
    -- Fast base-frame check matching 'freedFromRoot' so targets rooted at the
    -- same parameter or at non-entry/allocated targets skip 'freedFromRoot'.
    baseFrame = \case
        Stored (Frame v) _ 0 -> Just v
        Stored u _ 0         -> baseFrame u
        Within _ _ u         -> baseFrame u
        Older u              -> baseFrame u
        _                    -> Nothing
    freedRoots =
        [ (root', steps', along, ty, if along then lastStepsOf ctx t else Nothing)
        | (t0, d) <- Map.toList (fFreed facts)
        , let t = case t0 of { Older u | Set.member u (fRelocated facts) -> u; _ -> t0 }
        , Just bf <- [baseFrame t]
        , onlyRootFrame /= Just bf
        , Just (root', steps', along) <- [freedFromRoot (dgAlong d) ctx t]
        -- Something of an unknown type anywhere below a parameter could be all
        -- that it leads to.
        , not along || dgType d /= ""
        , let ty = if dgType d == "" then fromMaybe "" (targetType ctx t) else dgType d
        ]

-- | Check whether a target may be a freed object of the given type, or in it.
maybeFreed :: Ctx Text -> Maybe Text -> Target -> Bool
maybeFreed ctx freed o = case (freed, targetType ctx o) of
    (Just outer, Just inner) | outer /= "", inner /= "" -> outer == inner || inner `Set.member` Map.findWithDefault Set.empty outer (cxHolds ctx)
    _ -> True

-- | Resolved callee exit path: optional returned constant constraint, summary
-- group index, optional specialised summary, and open guard disjunctions.
type CalleeWay = (Maybe (Comparison, Integer), Int, Maybe Summary, [[Guard]])

-- | Check at call @e@ that what the callee frees isn't what it uses afterwards,
-- and pass on to the callers what this function can't tell apart either.
calleeApart :: Ctx Text -> AtCall -> [CalleeWay] -> Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [Event]
calleeApart _ AtCall{ atFacts = Unreached } _ _ _ _ = []
calleeApart ctx at@(AtCall facts args _) ways name e f
    | null summaries = []
    | otherwise = nubOrd $ concat
        [ [ Failed (Failure (getLexeme e) (shown ap) (UsedBy name)) | or [ overlaps ctx t o && maybeFreed ctx (Just (fsType fr)) o && not (distinctAt ctx facts t o) | o <- Set.toList used', t <- freed ] ]
            ++ [ Assumes (Apart root steps fr { fsRoot = root', fsSteps = steps', fsAlong = fsAlong fr || cut })
               | (root, steps) <- usedRoots
               , (root', steps', cut) <- frRoots
               , root' /= root ]
        | ap@(Apart r ss fr) <- summaries
        , let used' = rootObjects at r ss
        , not (Set.null used')
        , Just (freed, frRoots) <- [Map.lookup fr frCache]
        , let usedRoots = [ (root, steps) | o <- Set.toList used', Just (root, steps) <- [fromRoot ctx o] ]
        ]
  where
    relevant (Apart _ _ fr) = fsAlong fr || hasAlong || Set.member (fsRoot fr, fsSteps fr) freedKeys
    summaries = case resolvedCallee ctx f args of
        Just g -> filter relevant (maybe [] suApart (Map.lookup g (cxDone ctx)))
        Nothing -> case indirectCallees ctx f of
            []  -> []
            [g] -> filter relevant (maybe [] suApart (Map.lookup g (cxDone ctx)))
            gs  -> nubOrd [ ap | g <- gs, ap <- maybe [] suApart (Map.lookup g (cxDone ctx)), relevant ap ]
    -- Precompute freed targets and caller roots once per distinct 'Frees' entry
    -- shared across 'summaries'.
    frCache = Map.fromList
        [ (fr, (freed, frRoots))
        | fr <- nubOrd (map apFreed summaries)
        , let frObjs = rootObjects at (fsRoot fr) (fsSteps fr)
        , not (Set.null frObjs)
        , let freed = concat [ t : backNames ctx t | (t, _, _, _) <- freedBy ctx e (const False) [fr] at ]
              frRoots =
                  [ (root', steps', cut)
                  | t <- Set.toList frObjs
                  , Just (root', steps', cut) <- [freedFromRoot (fsAlong fr) ctx t]
                  , not (fsAlong fr || cut) || fsType fr /= ""
                  ]
        ]
    waySummaries = [ su | (_, _, Just su, _) <- ways ]
    hasAlong = any (\su -> any fsAlong (suFrees su) || any (\(_, _, along) -> along) (suMoves su)) waySummaries
    freedKeys = Set.fromList $
        [ (fsRoot x, fsSteps x) | su <- waySummaries, x <- suFrees su ]
        ++ [ (root, steps) | su <- waySummaries, (root, steps, _) <- suMoves su ]
    shown (Apart r ss _) = case r of
        Param k | null ss, Just arg <- lookup k (zip [0 ..] args) -> showNodePlain arg
        _ -> maybe "" (describePlace ctx) (listToMaybe (holdersOf at r ss))

-- | Convert dereferenced targets into caller-visible 'Uses' for the
-- function summary. Direct parameter dereferences are omitted (checked at
-- the call site) unless @along@ is 'True'; 'Within' targets emit @usAlong =
-- True@ from their base object.
followed :: Ctx Text -> Bool -> Set Target -> [Uses]
followed ctx along objects = nubOrd $
    [ Uses root steps (along || cut) | o <- Set.toList objects, Just (root, steps, cut) <- [fromRootAlongWith callerStep ctx o], along || cut || not (argument root steps) ]
    ++ [ Uses root steps True | Within _ _ base <- Set.toList objects, Just (root, steps, _) <- [fromRootAlongWith callerStep ctx base] ]
  where
    -- Bare parameters are checked as arguments at call sites rather than in
    -- 'suUses'.
    argument root steps = case root of
        Param _  -> null steps
        Global _ -> False
        Asked{}  -> False
        Result   -> False

-- | Check all 'Uses' from a callee at call @e@: report dangling places
-- (including 'fMoved' entries, 'fLeftAlong' hits, and for @usAlong = True@
-- entries places reachable through 'reachedFrom') and pass on 'Follows' events.
-- Batching all uses lets @usAlong = True@ entries share a single reachability
-- walk and 'fPoints'/'fMoved' scan.
calleeFollows :: Ctx Text -> AtCall -> Text -> C.Node (Lexeme Text) -> [Uses] -> [Event]
calleeFollows _ AtCall{ atFacts = Unreached } _ _ _ = []
calleeFollows _ _ _ _ [] = []
calleeFollows ctx at@AtCall{ atFacts = facts@Facts{} } name e uses =
    [ Failed (Failure (getLexeme e) (describePlace ctx pl) (UsedBy name)) | pl <- failedPlaces ]
    ++ alongFails
    ++ map Follows (followed ctx False followedObjs)
    ++ map Follows (if Set.null alongStarts then [] else followed ctx True alongStarts)
  where
    each = nubOrd [ pl | Uses root steps _ <- uses, h <- holdersOf at root steps, pl <- eachElement facts h, not (poppedPlace pl) ]
    eachVals = [ (pl, valueAt ctx facts pl) | pl <- each ]
    eachSet = Set.fromList each
    alongStarts = Set.unions [ rootObjects at root steps | Uses root steps True <- uses ]
    reached = if Set.null alongStarts then Set.empty else reachedFrom facts alongStarts
    poppedPlace = \case
        Place o (ix : _) -> Set.member (o, ix) (fPopped facts)
        _                -> False
    movedFails
        | null each || pmNull (fMoved facts) = []
        | otherwise =
            [ pl | (k, pt) <- pmToList (fMoved facts), not (Set.null (ptDangling pt)), let pl = anyPast k, Set.member pl eachSet ]
    reachedEntries
        | Set.null reached = []
        | otherwise =
            [ (mkPlace t sk, pt)
            | (t, obj) <- Map.toList (pmByObject (fPoints facts))
            , any (`Set.member` reached) (ledFrom t)
            , (sk, pt) <- Map.toList obj
            ]
    failedPlaces = nubOrd $
        [ pl | (pl, pt) <- eachVals, not (Set.null (ptDangling pt)) ]
        ++ movedFails
        ++ [ pl | (pl, pt) <- reachedEntries, any (not . fromNewer pl pt) (ptDangling pt) ]
    followedObjs = Set.unions $
        [ objectsOf pt | (_, pt) <- eachVals ]
        ++ [ objectsOf (valueAt ctx facts pl) | (pl, _) <- reachedEntries, Set.notMember pl eachSet ]
    alongFails
        | Map.null (fLeftAlong facts) = []
        | otherwise =
            let startAncs = Set.fromList [ a | o <- Set.toList alongStarts, a <- ledFrom o ]
                eachAncs = Set.fromList [ a | pl <- each, a <- ledFrom (placeObject pl) ]
                hits t = (not (Set.null reached) && any (`Set.member` reached) (ledFrom t))
                    || Set.member t startAncs
                    || Set.member t eachAncs
            in [ Failed (Failure (getLexeme e) (describePlace ctx (Place t [])) (UsedBy name)) | t <- Map.keys (fLeftAlong facts), hits t ]

-- | Check whether a place in an older object only has a mark because some
-- element may hold the same object now. The place in that element then has the
-- same mark until something clears it. This only works for pointers from
-- function entry and for objects that we reach through them. It doesn't work if
-- the freed memory was in the older object.
fromNewer :: Place -> Pointer -> Dangling -> Bool
fromNewer (Place t s) pt d = aged t && maybe False (notElem t . ledFrom) (dgFreed d) && all (any ownStart . ledFrom) (objectsOf pt)
  where
    ownStart = \case
        Stored h s' _ -> h == t && s' == s
        _             -> False
    aged = \case
        Older u      -> heldAtIndex u || aged u
        Stored u _ _ -> aged u
        _            -> False

-- | True when @f@ is an indirect call with a function-pointer typedef in
-- 'builtinFrees' (such as @memory_dealloc_cb@ or @memory_realloc_cb@).
isBuiltinIndirect :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isBuiltinIndirect ctx f = isNothing (calleeName ctx f)
    && isJust (typeOfExpr (cxEnv ctx) (cxTypes ctx) f >>= (`Map.lookup` builtinFrees) . ctName . resolveType (cxEnv ctx))

-- | Look up 'suUses' for a direct callee or across all resolved internal
-- indirect call targets in 'cxDone'.
calleeUses :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Uses]
calleeUses ctx f args = case resolvedCallee ctx f args of
    Just name -> maybe [] suUses (Map.lookup name (cxDone ctx))
    Nothing -> case indirectCallees ctx f of
        []  -> []
        [g] -> maybe [] suUses (Map.lookup g (cxDone ctx))
        gs  -> Set.toList . Set.fromList $ concatMap (\g -> maybe [] suUses (Map.lookup g (cxDone ctx))) gs

-- | Evaluate a callee 'Source' in the caller's pre-call facts (returns
-- 'mempty' for new memory, which is named separately, and for 'Other').
startValue :: Ctx Text -> AtCall -> Source -> Pointer
startValue ctx at@(AtCall facts args _) = \case
    New{} -> mempty
    CopyOf{} -> mempty
    AddressOf g steps -> pointingTo (Set.singleton (Place (Frame g) (callerIndices ctx args steps)))
    Other -> mempty
    Beyond root steps ty st off -> pointingTo $
        Set.map (\t -> Place (Within ty (callerIndices ctx args <$> st) (withinBase t)) (callerIndices ctx args off)) (rootObjects at root steps)
    FromPopped root steps off -> startValue ctx at (FromStart root steps off)
    FromStart root steps off ->
        let value = case (root, steps) of
                (Param k, []) -> maybe mempty (valueOf ctx facts) (lookup k (zip [0 ..] args))
                _ -> mconcat [ valueAt ctx facts pl | pl0 <- holdersOf at root steps, pl <- eachElement facts pl0 ]
        in Pointer (Set.map (\(Place o _) -> Place o (callerIndices ctx args off)) (ptTargets value)) (ptDangling value) Set.empty (ptNull value)

walkAll :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Walked
walkAll ctx facts = List.foldl' (\walked x -> gather ctx (walked `andThen` \fs -> walk ctx fs x)) (alone facts)

walk :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
walk _ Unreached _ = alone Unreached
walk ctx facts e@(Fix node) = case node of
    SizeofExpr _ -> alone facts
    UnaryExpr C.UopDeref x -> used ctx Dereferenced x (walk ctx facts x)
    PointerAccess x _ -> used ctx Dereferenced x (walk ctx facts x)
    ArrayAccess x i -> used ctx Dereferenced x (alongside (outOfOrder ctx [ (x, Dereferenced) | isPointer ctx x ] [(x, walked x), (i, walked i)] facts) (walkAll ctx facts [x, i]))
    UnaryExpr C.UopAddress x -> place facts x
    -- Pointer increment and decrement preserve the target object set, but shift
    -- away from element 0 so a later whole-element clear cannot wipe it.
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case unFix x of
        VarExpr (L _ _ v) | Map.member v (cxTypes ctx) ->
            let passed' = retireIndexVar ctx (cxOnward ctx) v facts
                v' = if isPointer ctx x then shiftPointer (valueOf ctx passed' x) Nothing else valueOf ctx passed' x
            in alone (movedOn ctx v (staleBy ctx (storeChanges ctx x) (assignVarWith False ctx v Nothing v' passed')))
        _ -> place facts x `andThen` (alone . staleBy ctx (storeChanges ctx x))
    AssignExpr lhs op rhs -> assigned lhs op rhs `andThen` \fs ->
        let fs' = staleBy ctx (assignChanges ctx lhs rhs) fs
        in alone $ case (op, readPathOf lhs) of
            (C.AopEq, Just p) -> resultIn ctx rhs (typeOfExpr (cxEnv ctx) (cxTypes ctx) lhs) p fs'
            _                 -> fs'
    BinaryExpr a op b | op `elem` [C.BopAnd, C.BopOr] -> walk ctx facts a `andThen` \fa ->
        onWays (narrow ctx (op /= C.BopAnd) a fa) ++ (onWays (narrow ctx (op == C.BopAnd) a fa) `andThen` \fb -> walk ctx fb b)
    BinaryExpr a _ b -> alongside (outOfOrder ctx [] [(a, walked a), (b, walked b)] facts) (walkAll ctx facts [a, b])
    TernaryExpr c a b -> walk ctx facts c `andThen` \fc ->
        (onWays (narrow ctx True c fc) `andThen` \fa -> walk ctx fa a) ++ (onWays (narrow ctx False c fc) `andThen` \fb -> walk ctx fb b)
    FunctionCall (Fix (VarExpr (L _ _ f))) args | isStatement f -> walkAll ctx facts args
    FunctionCall f args ->
        let callee = case calleeName ctx f of
                Just _  -> alone facts
                Nothing -> used ctx Called f (walk ctx facts f)
            name = fromMaybe (showNodePlain f) (calleeName ctx f)
            operands = [ (f, walked f) | isNothing (calleeName ctx f) ] ++ [ (arg, walked arg) | arg <- args ]
            pointers = [ (arg, ArgumentOf name k) | (k, arg) <- zip [1 ..] args, isPointer ctx arg ]
        in gather ctx $ alongside (outOfOrder ctx pointers operands facts) (callee `andThen` \fs0 -> walkAll ctx fs0 args) `andThen` \fs ->
            let given = concatMap snd (List.foldl' (\acc (k, arg) -> used ctx (ArgumentOf name k) arg acc) (alone fs) (zip [1 ..] args))
                called = ctx { cxCalled = Just (position e) }
                at = atCall called fs (convertedArgs ctx fs f args)
                ways = calleeWays called e f (atArgs at)
                errs = given ++ calleeFollows called at name e (calleeUses ctx f args) ++ calleeApart called at ways name e f ++ freedOnList ctx e f args ++ freedInside called at ways e f
            in case calledWays called e f at ways of
                []         -> []
                fs1 : rest -> (fs1, errs) : [ (fs', []) | fs' <- rest ]
    _ -> walkAll ctx facts (toList node)
  where
    walked x fs = walk ctx fs x
    -- Get the pointer that an lvalue is reached through.
    base (Fix n) = case n of
        ParenExpr y            -> base y
        MemberAccess y _       -> base y
        PointerAccess y _      -> Just y
        UnaryExpr C.UopDeref y -> Just y
        ArrayAccess y _        -> if isPointer ctx y then Just y else base y
        _                      -> Nothing
    reordered lhs rhs = case base lhs of
        Just p  -> outOfOrder ctx [(p, Dereferenced)] [(lhs, (`place` lhs)), (rhs, walked rhs)] facts
        Nothing -> []
    -- Handle assignment to a whole struct, a local/parameter variable, or a
    -- memory place.
    assigned lhs op rhs = alongside (reordered lhs rhs) (place facts lhs) `andThen` \fs' -> walk ctx fs' rhs `andThen` \fs ->
        let -- Compound assignments (e.g. @p += n@) keep the pointer in its
            -- existing target objects.
            value
                | op == C.AopEq = valueOf ctx fs rhs
                | op `elem` [C.AopPlus, C.AopMinus], isPointer ctx lhs = shiftPointer (valueOf ctx fs lhs) Nothing
                | otherwise = valueOf ctx fs lhs
            pos = position e
            writeStruct dsts =
                let mTy = typeOfExpr (cxEnv ctx) (cxTypes ctx) lhs
                in case (op, unFix (stripped rhs)) of
                    (C.AopEq, CompoundLiteral{}) | Just ty <- mTy ->
                        List.foldl' (\fs1 pl -> initPlace ctx (case dsts of { [_] -> strongPlace pl; _ -> False }) fs1 pl ty rhs)
                            (case dsts of { [pl] | strongPlace pl -> changeWhole pos pl fs; _ -> fs }) dsts
                    (C.AopEq, InitialiserList{}) | Just ty <- mTy ->
                        List.foldl' (\fs1 pl -> initPlace ctx (case dsts of { [_] -> strongPlace pl; _ -> False }) fs1 pl ty rhs)
                            (case dsts of { [pl] | strongPlace pl -> changeWhole pos pl fs; _ -> fs }) dsts
                    _ ->
                        let given = if op == C.AopEq then structPlaces ctx fs rhs else []
                        in copyWhole ctx pos mTy dsts given fs
        in case unFix lhs of
            _ | isStruct ctx lhs -> case placePathOf (cxEnv ctx) (cxTypes ctx) lhs of
                Just p  -> alone (unrelate False [pathName p] (writeStruct (map fst (placesOf ctx fs p))))
                Nothing -> case map fst (lvalues ctx fs lhs) of
                    dsts@(_ : _) -> alone (writeStruct dsts)
                    [] ->
                        let at = storeAt (cxEffects ctx) (cxTypes ctx) (\v -> Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))) lhs
                            mayBe foot = maybe True (\ef -> mayChange (cxEffects ctx) ef foot) at
                            pls = nubOrd [ pl | (p, foot) <- cxPlaces ctx, mayBe foot, (pl, ty) <- placesOf ctx fs p, holdsPointer ty ]
                        in alone (unrelate False [ pathName p | (p, foot) <- cxPlaces ctx, mayBe foot ] (changePlaces ctx pos pls fs))
            VarExpr (L _ _ v) | Map.member v (cxTypes ctx) -> alone ((if op == C.AopEq then readLink ctx fs v rhs else id) (assignVar ctx v (if op == C.AopEq then copyOf ctx rhs else Nothing) value fs))
            _ -> (if op == C.AopEq then used ctx (StoredIn (showNodePlain lhs)) rhs (alone fs) else alone fs) `andThen` \fs2 -> alone ((if op == C.AopEq then storeLink ctx lhs rhs else id) (stored ctx pos lhs value fs2))
    -- Evaluate subexpressions of an lvalue (LHS of assignment or operand of
    -- @&@) without reading the final place as a pointer use.
    place fs x@(Fix n) = case n of
        ParenExpr y      -> place fs y
        MemberAccess y _ -> place fs y
        VarExpr _        -> alone fs
        _                -> walk ctx fs x

-- | Find what goes wrong in operands that aren't evaluated from left to right, as
-- C doesn't say in which order that happens. One that may free or move memory may
-- come first, or right after one of the @kept@ pointers was read. Those are only
-- used once all operands are known.
outOfOrder :: Ctx Text -> [(C.Node (Lexeme Text), NullUse)] -> [(C.Node (Lexeme Text), Facts -> Walked)] -> Facts -> [Event]
outOfOrder ctx kept operands facts = case operands of
    _ : _ : _ -> concat
        [ [ ev | (_, evs) <- List.foldl' (\walked (_, go) -> gather ctx (walked `andThen` go)) (first facts) (before ++ after), ev@Failed{} <- evs ]
          ++ [ Failed (Failure (getLexeme p) (showNodePlain p) use)
             | (p, use) <- kept, x `notElem` subnodes p
             , or [ not (Set.null (ptDangling (valueAt ctx fs held))) | (fs@Facts{}, _) <- first (holding p facts) ] ]
        | (before, (x, first) : after) <- zip (inits operands) (tails operands), releases x ]
    _ -> []
  where
    held = Place (Frame "@held") []
    holding p = \case
        Unreached  -> Unreached
        fs@Facts{} -> fs { fPoints = pmInsert held ((valueOf ctx fs p) { ptDangling = Set.empty }) (fPoints fs) }
    releases x = or
        [ not (null (calleeFreesAt ctx f args)) || isNothing (calleeName ctx f) && isJust (outsideCallee ctx f)
          || any (maybe False (not . null . suMoves) . (`Map.lookup` cxDone ctx)) (maybe (indirectCallees ctx f) pure (resolvedCallee ctx f args))
        | Fix (FunctionCall f args) <- subnodes x ]

-- | Add events lazily to the first of the ways walked, without forcing @evs@
-- during intermediate 'fixpoint' iterations.
alongside :: [Event] -> Walked -> Walked
alongside evs walked = case walked of
    (fs, evs') : rest -> (fs, evs' ++ evs) : rest
    []                -> [(Unreached, evs)]

-- | Report calls that may free something other than the start of allocated
-- memory: a pointer past the start of an object, or one to a variable.
freedInside :: Ctx Text -> AtCall -> [CalleeWay] -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [Event]
freedInside _ AtCall{ atFacts = Unreached } _ _ _ = []
freedInside ctx at@(AtCall facts args _) ways e f = nubOrd
    [ Inside (getLexeme e) (if null (fsSteps fr) then argText (fsRoot fr) else describePlace ctx pl)
    | not (null (calleeFreesAt ctx f args))
    , (_, _, su, _) <- ways
    , fr <- maybe (calleeFreesAt ctx f args) suFrees su, not (fsAlong fr)
    , (pl, value) <- held (fsRoot fr) (fsSteps fr)
    , any inside (ptTargets value)
    ]
  where
    held root steps = case (root, steps) of
        (Param k, []) -> [ (Place (Frame "") [], valueOf ctx facts arg) | Just arg <- [lookup k (zip [0 ..] args)] ]
        _             -> [ (pl, valueAt ctx facts pl) | pl <- holdersOf at root steps ]
    argText = \case
        Param k | Just arg <- lookup k (zip [0 ..] args) -> showNodePlain arg
        Global g -> g
        _ -> ""
    inside (Place o off) = any (/= Index "0" False) off || case o of
        Frame v -> Map.member v (cxTypes ctx)
        _       -> False

-- | Report calls that free a flagged-list node when the flag upper bound may
-- exceed @0@, because other calls assume freed nodes are off-list ('callWith').
-- Skip sweep calls ('cxSwept'), nodes proven off-list ('cxOffList'), and typed
-- destructors where 'fsType' matches the node struct (we check those inside the
-- destructor body).
freedOnList :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Event]
freedOnList ctx e f args =
    [ Unshown (getLexeme e) (showNodePlain arg) (fromMaybe (showNodePlain arg <> "->" <> flFlag fl) flag)
    | fl <- cxNodes ctx
    , (k, arg) <- zip [0 ..] args
    , (fl, e, k) `notElem` cxSwept ctx
    , nodeGiven ctx arg == Just (flNode fl)
    , or [ fsRoot fr == Param k && null (fsSteps fr) && not (fsAlong fr) && fsType fr /= flNode fl | (_, _, su, _) <- calleeWays ctx e f args, fr <- maybe (calleeFreesAt ctx f args) suFrees su ]
    , maybe True (`Set.notMember` cxOffList ctx) (copyOf ctx arg)
    , let flag = (\p -> pathName p { pathSteps = pathSteps p ++ [Deref, Field (flFlag fl)] }) <$> readPathOf (stripped arg)
    , (flag >>= \name -> cxKnown ctx >>= \kn -> knownMost kn Nothing name) /= Just 0
    ]

-- | Struct name that a single-indirection argument expression points to, if
-- any.
nodeGiven :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
nodeGiven ctx arg = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped arg) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | Check whether a call goes to a client callback that may call a function of the
-- program with one of the structs it gets.
meetsDirectly :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Bool
meetsDirectly ctx f = not . null . handedTo ctx f

-- | Get the structs that a client callback gets in a call and may pass on to a
-- function that frees something. It can't do that with a pointer to a constant.
handedTo :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Text]
handedTo ctx f args
    | isBuiltinIndirect ctx f || maybe False (`elem` keepsObjects) callback = []
    | Just (MayCallBack spared) <- outsideCallee ctx f =
        [ ctName t
        | (k, arg) <- zip [0 ..] args, Set.notMember k constPs
        , Just t <- [resolveType (cxEnv ctx) <$> valueType ctx arg]
        , ctPointers t == 1, Map.member (ctName t) (envStructs (cxEnv ctx)), Set.notMember (ctName t) spared ]
    | otherwise = []
  where
    callback = ctName . resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
    constPs = maybe Set.empty (\n -> Map.findWithDefault Set.empty n (cxConstPs ctx)) callback

-- | Check whether a call may run a client callback that may call back into the
-- program.
meetsClient :: Ctx Text -> Set Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Bool
meetsClient ctx meeting f args = case resolvedCallee ctx f args of
    Just g -> Set.member g meeting
    Nothing
        | Fix (LiteralExpr C.ConstId (L _ _ macro)) <- f ->
            or [ meetsClient ctx meeting f' args' | Just body <- [expandIn (cxEffects ctx) macro args], Fix (FunctionCall f' args') <- subnodes body ]
        | meetsDirectly ctx f args -> True
        | otherwise -> any (`Set.member` meeting) (indirectCallees ctx f)

-- | Mark the variables that point to objects that a client callback may have
-- freed. The public function that freed one left no pointer to it in any other
-- object. We check that when we look at the public function.
freedByClient :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> Facts
freedByClient _ _ _ Unreached = Unreached
freedByClient ctx f args facts
    | null gone = facts
    | otherwise = case freeing ctx answered (\_ _ _ -> False) (Set.empty, Set.empty) [] [] gone facts of
        after@Facts{} -> after { fFreed = fFreed facts }
        Unreached     -> Unreached
  where
    key = (Global "#client", [])
    isLocal v = Map.notMember v (envGlobals (cxEnv ctx))
    -- Only direct non-const arguments to an indirect client callback can hand
    -- a detached node straight to external code; internal helpers (e.g.
    -- @invoke_callback_inner@) are analysed separately and may take non-const
    -- internal node pointers without exposing them to clients.
    escapedArgs = case calleeName ctx f of
        Just _  -> Set.empty
        Nothing ->
            let constPs = maybe Set.empty (\n -> Map.findWithDefault Set.empty n (cxConstPs ctx))
                    (ctName . resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f)
            in Set.unions
                [ objectsOf (valueOf ctx facts arg)
                | (k, arg) <- zip [0 ..] args
                , Set.notMember k constPs
                ]
    answered pl@(Place o _) = case o of
        Frame v | isLocal v ->
            if any (\(_, dn, _) -> dn == Right pl) (Set.toList (fDetached facts))
                && Set.disjoint (objectsOf (valueAt ctx facts pl)) escapedArgs
            then Set.singleton key
            else Set.empty
        _                   -> Set.singleton key
    gone =
        [ (o, Dangling (Just o) Nothing False False False ty False, Set.empty, key)
        | o <- nubOrd [ o | v <- cxParams ctx ++ Set.toList (cxLocals ctx), o <- Set.toList (objectsOf (valueAt ctx facts (Place (Frame v) []))) ]
        , Just ty <- [targetType ctx o], Set.member ty (clTypes (cxClient ctx))
        , not (isNewHere o) || Set.member o published
        , not (isDetached ty o) ]
    isDetached ty o = Set.notMember o escapedArgs && any (\(_, dn, lk) -> dn == Left o && lkNode lk == ty) (Set.toList (fDetached facts))
    isNewHere = \case
        Made _  -> True
        Given{} -> True
        Older o -> isNewHere o
        _       -> False
    -- New objects that the client can't get to are still there.
    published = reachedFrom facts (foldMap (objectsOf . valueOf ctx facts) args <> Set.unions
        [ objectsOf pt | (o, obj) <- Map.toList (pmByObject (fPoints facts)), not (isNewHere o), case o of { Frame v -> not (isLocal v); _ -> True }, pt <- Map.elems obj ])

-- | Step 'Facts' across a call along all non-ruled-out callee exit paths,
-- translating callee guards into caller terms, attaching returned-constant
-- guards on the call's 'resultPath', and invalidating paths modified by the
-- callee.
calledWays :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> AtCall -> [CalleeWay] -> [Facts]
calledWays _ _ _ AtCall{ atFacts = Unreached } _ = []
calledWays ctx e f at0@(AtCall fs args _) ways = (if meetsClient ctx (clMeets (cxClient ctx)) f args then map (freedByClient ctx f args) else id)
    [ applyStale (guarded taken (withoutNew value k (IntMap.findWithDefault Unreached k after)))
    | (value, k, _, conjs) <- ways
    , let carriedConjs = mapMaybe carried conjs
          -- Existing path guards in @made@ are already satisfiable, and
          -- @returned value@ only constrains the freshly cleared @resultPath pos@.
          taken = case carriedConjs of
              [conj] | Set.null conj -> case made of
                  Facts{ fGuards = madeWays } ->
                      let ret = returned value
                      in if Set.null ret then madeWays else Set.map (<> ret) madeWays
                  Unreached -> Set.empty
              _ -> Set.filter possible $ Set.fromList
                  [ way <> conj <> returned value | Facts{ fGuards = madeWays } <- [made], way <- Set.toList madeWays, conj <- carriedConjs ]
    , not (Set.null taken)
    ]
  where
    pos = position e
    baseChanged = changedBy ctx f args made
    writes = callEffects (cxEffects ctx) (cxTypes ctx) (const True) (const Nothing) f args
    base = mkCallBase ctx f pos at baseChanged
    applyStale = if effects == mempty then id else staleBy ctx (\_ foot -> mayChange (cxEffects ctx) effects foot)
    -- 'callWith' depends only on the effect fields of @su@ (not guards, return
    -- values, 'suUses', 'suApart', 'suTypes', 'suReturns', or 'suWays'), so
    -- ways with identical call effects share one 'callWith' evaluation and
    -- identical post-call 'Facts' pointers.
    callKey = fmap (\s -> (suFrees s, suLeaves s, suGives s, suWhole s, suUnlinks s, suDetaches s, suSpared s, suMoves s, suPopped s))
    evalSu su = detaching su (handing (withoutFreed (keeping (callWith ctx e f pos at base writes su))))
    uniqueWays = nubOrdOn fst [ (k, su) | (_, k, su, _) <- ways ]
    after = case uniqueWays of
        [(k, su)] -> IntMap.singleton k (evalSu su)
        _ ->
            let keyed = [ (k, callKey su, su) | (k, su) <- uniqueWays ]
                byKey = Map.map evalSu (Map.fromList [ (ck, su) | (_, ck, su) <- keyed ])
            in IntMap.fromList [ (k, byKey Map.! ck) | (k, ck, _) <- keyed ]
    -- If the callee returned null, there's no new object, unless it's stored elsewhere.
    withoutNew value k fs1 = case fs1 of
        Facts{} | value == Just (Equal, 0), not (storesNew k) -> fs1 { fAbsent = Set.insert (Made pos) (fAbsent fs1) }
        _ -> fs1
    storesNew k = or [ any isNewResult (gvFrom g) | (_, k', Just su, _) <- ways, k' == k, g <- suGives su ]
    isNewResult = \case
        New Nothing _        -> True
        CopyOf Nothing _ _ _ -> True
        _                    -> False
    -- A callee frees nothing if it gets a null pointer. The object isn't there then,
    -- so it's gone either way.
    withoutFreed fs1 = case fs1 of
        Facts{} | not (Set.null freedByAll) -> fs1 { fGone = fGone fs1 <> freedByAll }
        _ -> fs1
    freedByAll
        | length ways > 1, Just su <- resolvedCallee ctx f args >>= (`Map.lookup` cxDone ctx) = sureFrees ctx (suFrees su) at
        | otherwise = Set.empty
    -- The call may release a counted object.
    handedObjs
        | null (cxCounted ctx) = Set.empty
        | otherwise = Set.fromList
            [ o
            | (root, steps) <- [ (Param (cnObjectAt cn), []) | cn <- cxCounted ctx, calleeName ctx f == Just (cnReleaser cn) ]
                ++ [ (fsRoot fr, fsSteps fr) | fr <- calleeFreesAt ctx f args, not (fsAlong fr) ]
            , o <- Set.toList (rootObjects at root steps), targetType ctx o `elem` map (Just . cnStruct) (cxCounted ctx) ]
    handing fs1 = case fs1 of
        Facts{} | not (Set.null handedObjs) -> fs1 { fHanded = fHanded fs1 <> handedObjs }
        _ -> fs1
    detaching su fs1 = case (su, fs1) of
        (Just s, Facts{}) | not (null (suDetaches s)) ->
            let ds = Set.fromList
                    [ (h, key, lk)
                    | (j, k, lk) <- suDetaches s
                    , [h] <- [Set.toList (rootObjects at (Param j) [])]
                    , strongTarget h
                    , Just key <-
                        [ case Set.toList (rootObjects at (Param k) []) of
                            [n] | strongTarget n -> Just (Left n)
                            _ -> case lookup k (zip [0 ..] args) >>= readPathOf . stripped of
                                Just p | [pl] <- map fst (placesOf ctx made p), strongPlace pl -> Just (Right pl)
                                _ -> Nothing
                        ]
                    ]
            in if Set.null ds then fs1 else fs1 { fDetached = fDetached fs1 <> ds }
        _ -> fs1
    -- Record constructor parameter stores ('cxKeeps') into the newly
    -- allocated object.
    keeping fs1 = case fs1 of
        Facts{} -> List.foldl' (\acc (fld, i) -> maybe acc (\arg -> giveValue ctx True (Place (Made pos) [Field fld]) (valueOf ctx made arg) acc) (lookup i (zip [0 ..] args))) fs1 keeps
        Unreached -> Unreached
    keeps = case calleeName ctx f of
        Just c  -> Map.findWithDefault [] c (cxKeeps ctx)
        Nothing -> case indirectCallees ctx f of
            [g] -> Map.findWithDefault [] g (cxKeeps ctx)
            _   -> []
    -- Retire popped-slot and taken-element names from earlier calls here.
    popIxCall = Index ("#pop" <> T.pack (show pos)) True
    retirePop fs0 = case fs0 of
        Facts{} | any ((== popIxCall) . snd) (fPopped fs0) || takes ->
            renaming (\case { t@(Stored _ (ix : _) _) | ix == popIxCall -> older t; t@(Stored _ s _) | takenStep pos `elem` s -> older t; t -> t }) fs0
        _ -> fs0
    takes = maybe False (not . Set.null . rsTaken) (returnsOf ctx f args <|> besideReturns ctx f)
    -- The call may find another element than the last time.
    retireFound fs0
        | any (any (any isAnyIndex . callerIndices ctx args)) found = retireIndexVar ctx { cxIndices = Set.insert ix (cxIndices ctx) } Set.empty ix fs0
        | otherwise = fs0
      where
        ix = foundIndex pos
        found = (\r -> Set.toList (rsNew r) ++ [ off | (_, _, off) <- Set.toList (rsPlaces r) ]) <$> (returnsOf ctx f args <|> besideReturns ctx f)
    at = withFacts ctx made at0
    made = copying (retireFound (retirePop (retire (Made pos) fs { fGuards = Set.map (Set.filter ((/= Just (resultPath pos)) . tkNow)) (fGuards fs) })))
    -- Record reallocation copy sources from 'rsCopies' on the new
    -- allocation.
    copying fs0 = case returnsOf ctx f args of
        Just r | not (Set.null (rsNew r)) -> asResult r (copiedTo (Made pos) (Set.unions [ rootObjects (atCall ctx fs0 args) root steps | (root, steps) <- Set.toList (rsCopies r) ]) fs0)
        _ -> fs0
    -- Record a reallocation result in 'fCopied' even with an empty source set.
    -- Joining with a path that had a source then leaves the move unsettled
    -- until the code tests the result.
    asResult r = \case
        fs1@Facts{} | not (Set.null (rsCopies r)) -> fs1 { fCopied = Map.insertWith (<>) (Made pos) Set.empty (fCopied fs1) }
        fs1 -> fs1
    returned = maybe Set.empty (\(cmp, k) -> Set.fromList (takenConst (Just (resultPath pos)) Nothing cmp k : [ takenConst (Just q) (atStart ctx made q) cmp k | Just q <- [askedBy ctx f args] ]))
    -- Translate a callee guard conjunction into caller 'Taken' guards,
    -- returning 'Nothing' if constant arguments contradict any guard.
    carried conj = Set.fromList . catMaybes <$> traverse carriedOne conj
    carriedOne (Guard root steps cmp rhs) = case rhs of
        Const k -> case constArg root steps of
            Just v  -> if comparesTo cmp v k then Just Nothing else Nothing
            Nothing -> Just ((\p -> takenConst (Just p) (atStart ctx made p) cmp k) <$> callerNumber ctx args root steps)
        At r2 s2 -> case (constArg root steps, constArg r2 s2) of
            (Just v1, Just v2) -> if comparesTo cmp v1 v2 then Just Nothing else Nothing
            (Just v1, Nothing) -> Just ((\p2 -> takenConst (Just p2) (atStart ctx made p2) (flipped cmp) v1) <$> callerNumber ctx args r2 s2)
            (Nothing, Just v2) -> Just ((\p1 -> takenConst (Just p1) (atStart ctx made p1) cmp v2) <$> callerNumber ctx args root steps)
            (Nothing, Nothing) -> Just ((\p1 p2 -> takenRel (Just p1) (atStart ctx made p1) cmp (Just p2) (atStart ctx made p2)) <$> callerNumber ctx args root steps <*> callerNumber ctx args r2 s2)
    constArg (Param i) [] = lookup i (zip [0 ..] args) >>= known
    constArg _ _          = Nothing
    known arg = constantOf (cxEnv ctx) arg <|> (if isNullptr arg then Just 0 else Nothing)
    -- Write effects of the callee, used to mark modified compared paths
    -- stale.
    effects = callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Translate a callee @(Root, [Step])@ into a caller 'Path'.
calleeNumber :: Ctx Text -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
calleeNumber ctx args root steps = case root of
    Global g -> Just (Path g (indicesIn ctx args steps))
    Asked{} -> Nothing
    Result -> Nothing
    Param i -> lookup i (zip [0 ..] args) >>= \arg -> case unconverted (cxEnv ctx) (cxTypes ctx) arg of
        -- Strip a leading 'Deref' when the caller passes @&x@.
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x >>= own (dropDeref steps)
        arg'                           -> readPathOf arg' >>= own steps
  where
    own steps' p
        | Map.member (pathRoot p) (cxTypes ctx) = Just p { pathSteps = pathSteps p ++ indicesIn ctx args steps' }
        | otherwise = Nothing
    dropDeref = \case
        Deref : rest -> rest
        rest         -> rest

-- | Per-call-site state shared across all distinct callee exit ways evaluated
-- by 'callWith' (retirement of 'baseChanged' targets, rebuilt 'AtCall',
-- 'changePlace' pass, post-change zeroing/copying, and unwritten pointers).
-- Fields are lazy so unused parts are never forced on single-way calls.
data CallBase = CallBase
    { cbChanged       :: ~[(Place, Text)]
    , cbMadePlaces    :: ~(Set Place)
    , cbMadeTargets   :: ~(Set Target)
    , cbRetired       :: ~(Maybe Facts)
    , cbAt            :: ~AtCall
    , cbBefore        :: ~Facts
    , cbChanges       :: ~[(Place, Text)]
    , cbChangedNames  :: ~[Text]
    , cbChangedSet    :: ~(Set Place)
    , cbAfterChange   :: ~Facts
    , cbBaseCleared   :: ~Facts
    , cbBaseUnwritten :: ~[(Place, Pointer)]
    }

-- | Build lazy shared per-call-site state for 'callWith'.
mkCallBase :: Ctx Text -> C.Node (Lexeme Text) -> Int -> AtCall -> [(Place, Text)] -> CallBase
mkCallBase ctx f pos atMade@(AtCall made args _) baseChanged = CallBase
    { cbChanged = baseChanged
    , cbMadePlaces = Set.fromList basePlaces
    , cbMadeTargets = Set.fromList baseTargets
    , cbRetired = baseRetired
    , cbAt = baseAt
    , cbBefore = baseBefore
    , cbChanges = baseChanges
    , cbChangedNames = filter (/= "") (map snd baseChanges)
    , cbChangedSet = Set.fromList baseChangedPlaces
    , cbAfterChange = baseAfterChange
    , cbBaseCleared = baseCleared
    , cbBaseUnwritten = unwrittenPointers ctx baseCleared
    }
  where
    basePlaces = nubOrd (map fst baseChanged)
    baseTargets = [ changedName ctx pos pl | pl <- basePlaces ]
    baseRetired = retiredIn baseTargets made
    baseAt = maybe atMade (\fs -> atCall ctx fs args) baseRetired
    baseBefore = atFacts baseAt
    baseChanges = nubOrd (maybe baseChanged (const (changedBy ctx f args baseBefore)) baseRetired)
    baseChangedPlaces = nubOrd (map fst baseChanges)
    baseAfterChange = List.foldl' (flip (changePlace ctx pos)) baseBefore baseChangedPlaces
    baseCleared = clearAfterCall ctx f args pos baseAfterChange

-- | Apply whole-object zeroing (@memset@/@sodium_memzero@), @qsort@ element
-- mixing, and @memcpy@/@memmove@ pointer propagation after a call's updates.
clearAfterCall :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Int -> Facts -> Facts
clearAfterCall ctx f args pos after = case zeroed ctx f args after of
    Just pl -> changeWhole pos pl after
    Nothing -> sorted (List.foldl' copied after (maybe [] (copiedArgs (cxCopiers ctx)) (calleeName ctx f)))
  where
    -- Sorting may move each element to any other place in the array.
    sorted fs0 = case args of
        array : _
            | calleeName ctx f == Just "qsort", Just ty <- elementType array, not (null (pointerSteps (cxEnv ctx) ty)) ->
                let places = nubOrd (concatMap elements (Set.toList (ptTargets (valueOf ctx after array))))
                in copyWhole ctx pos (Just ty) (places ++ places) places fs0
        _ -> fs0
    -- Copy the pointers in the structs or arrays of pointers that the bytes are
    -- copied from. A function around memcpy may not always copy. Unless one of
    -- them is copied, any element may be copied to any other.
    copied fs0 (to, from) = fromMaybe fs0 $ do
        dst <- lookup to (zip [0 ..] args)
        src <- lookup from (zip [0 ..] args)
        ty <- listToMaybe [ t | Just t <- map elementType [dst, src], not (null (pointerSteps (cxEnv ctx) t)) ]
        let dsts = Set.toList (ptTargets (valueOf ctx after dst))
            srcs = Set.toList (ptTargets (valueOf ctx after src))
            sure = isJust (calleeName ctx f >>= Platform.copiesBytes)
        Just $ case (dsts, srcs) of
            _ | Just ty `elem` map sizeType args -> copyWhole ctx pos (Just ty) (if sure then dsts else dsts ++ dsts) srcs fs0
            ([Place new@(Made _) []], [Place old []]) | sure, Facts{} <- fs0, pmObjectNull new (fPoints fs0) -> copiedTo new (Set.singleton old) fs0
            _ -> copyWhole ctx pos (Just ty) (concatMap elements dsts) (concatMap elements srcs) fs0
    elements pl
        | maybe False (not . null . ctDims) (placeType ctx pl) = [elementAt ctx pl wildIndex]
        | otherwise = nubOrd [pl, elementAt ctx pl wildIndex]
    elementType x = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped x) >>= \t -> case ctDims t of
        _ : ds -> Just t { ctDims = ds }
        []     -> derefType (cxEnv ctx) t
    sizeType x = case stripped x of
        Fix (SizeofType t) -> Just (resolveType (cxEnv ctx) (typeOfDecl t))
        Fix (SizeofExpr y) -> resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) y
        _                  -> Nothing

-- | Apply a single callee exit summary (or unknown-callee effects when @su@ is
-- 'Nothing'): retire reused target names, apply unknown/whole/explicit updates
-- ('suWhole', 'suGives'), handle zeroing calls, apply frees ('freeing') and
-- leftover dangling marks ('suLeaves'), and settle callee relocations and
-- array trims ('relocating').
callWith :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Int -> AtCall -> CallBase -> Effects -> Maybe Summary -> Facts
callWith ctx e f pos atMade@(AtCall made args _) base writes su = returning $ relocating ctx at (map fst gives >>= givenPlaces) (maybe [] suMoves su ++ shrunk) withLeft
  where
    -- The summary names the returned objects by the places that held them
    -- before the call.
    returning = \case
        fs0@Facts{} | returnsPointer -> fs0
            { fPoints = pmInsert (resultPlace pos) (pointingTo (callTargets ctx at e f <> alsoNew <> alsoMoved)) (fPoints fs0)
            , fResults = Set.insert pos (fResults fs0)
            }
                     | Just ty <- structTypeOf ctx e, rels@(_ : _) <- pointerSteps (cxEnv ctx) ty -> fs0
            { fPoints = pmUnionWith (<>) (pmFromList
                [ (Place (placeObject (resultPlace pos)) rel, givenAny ctx before args (fromMaybe "" (foldM (stepType (cxEnv ctx)) ty rel >>= pointee (cxEnv ctx))))
                | rel <- rels, rel `notElem` [ gvSteps g | (g, _) <- gives, gvRoot g == Result, Other `notElem` gvFrom g ] ]) (fPoints fs0)
            , fResults = Set.insert pos (fResults fs0)
            }
        fs0 -> fs0
    -- New memory that the callee put elsewhere, too, where it isn't known what
    -- else it may return.
    alsoNew = Set.fromList [ Place (Made pos) [] | Nothing <- names, maybe True (Set.null . rsNew) (returnsOf ctx f args) ]
    alsoMoved = Set.fromList
        [ Place (freshObject (Just (root, steps))) (callerIndices ctx args off)
        | Just ret <- [returnsOf ctx f args], (root, steps, off) <- Set.toList (rsPlaces ret), Set.member (root, steps) movedNull ]
    -- Places that were null when the callee reallocated them. The summary uses
    -- the old pointer as the name of the new memory.
    movedNull = Set.fromList [ key | key@(root, steps) <- movedHere, Set.null (ptTargets (startValue ctx at (FromStart root steps []))) ]
    movedHere = [ (root, steps) | (root, steps, False) <- maybe [] suMoves su ]
    names = nubOrd (concat [ case from of { New name _ -> [name]; CopyOf name _ _ _ -> [name]; _ -> [] } | g <- maybe [] suGives su, from <- gvFrom g ])
    freshObject = maybe (Made pos) (uncurry (Given pos))
    returnsPointer = maybe True ((> 0) . ctPointers . resolveType (cxEnv ctx)) (valueType ctx e)
    -- Array trim call: frees memory owned by entries leaving the array.
    -- Once the count drops, remaining array slots no longer hold that
    -- memory, while pre-call pointers into the array may refer to trimmed
    -- entries, so the array is treated as relocated (@shrunk@).
    trim = lookup pos (cxTrims ctx)
    owned root steps = case (trim, root, steps) of
        (Just tr, Param k, [Deref, Field a, ix, Field p]) -> k == trHolderAt tr && a == trArray tr && isIndexStep ix && p == trOwned tr
        _                                                 -> False
    shrunk = [ (Param (trHolderAt tr), [Deref, Field (trArray tr)], False) | Just tr <- [trim] ]
    past (Place _ s') = Set.fromList
        [ (fsRoot fr, fsSteps fr)
        | Just tr <- [trim]
        , Field p : ix : _ <- [reverse s']
        , p == trOwned tr, isIndexStep ix
        , fr <- frees
        , owned (fsRoot fr) (fsSteps fr)
        ]
    -- A field in an array entry that only points into memory owned by a
    -- sibling field of the same entry ('cxInside') cannot dangle from a
    -- trimmed entry's free: either the field left with the entry or the
    -- memory stayed.
    ownEntry (Place h sp) d (root, steps) = case (root, reverse steps) of
        (Param k, Field p : ix : arr)
            | dgLeft d, isIndexStep ix
            , (rest, entry@(_ : _)) <- break isIndexStep (reverse sp)
            , Just fields <- traverse (\case { Field fld -> Just fld; _ -> Nothing }) (reverse rest)
            , Just st <- ctName <$> placeType ctx (Place h (reverse entry))
            , Map.lookup (st, fields) (cxInside ctx) == Just p
            -> Set.member h (rootObjects at (Param k) (reverse arr))
        _ -> False
    -- A 'Within' target has the same name for objects that are reached through
    -- different fields. If the callee freed one, we compare the objects that
    -- both were stored in at function entry. Different objects don't hold the
    -- same pointer.
    inOtherObject pl@(Place h _) d key = case dgFreed d of
        Just Within{} | not (dgAlong d), asAtEntry cleared pl -> apartFrom h (Map.findWithDefault [] key freedIn)
        _                                                     -> False
    apartFrom h = \case
        (hs@(_ : _), True) : outer -> not (any (overlaps ctx h) hs) || case h of
            Stored h' s' 0 | asAtEntry before (Place h' s') -> apartFrom h' outer
            _                                               -> False
        _ -> False
    asAtEntry fs pl = objectsOf (valueAt ctx fs pl) == objectsOf (defaultAt ctx fs pl)
    -- Get the objects that the callee followed to a freed object. The last one
    -- comes first. We also say whether it still holds the next one.
    freedIn = Map.fromList [ ((fsRoot fr, fsSteps fr), objectsAlong (fsRoot fr) (fsSteps fr)) | fr <- frees, not (fsAlong fr) ]
    objectsAlong root steps = case break (== Deref) (reverse steps) of
        (field, Deref : outer) ->
            let hs = Set.toList (rootObjects at root (reverse outer))
            in (hs, and [ asAtEntry before (Place h (callerIndices ctx args (reverse field))) | h <- hs ]) : objectsAlong root (reverse outer)
        _ -> []
    -- Retire targets from earlier calls here (in 'changesMade' or 'Given')
    -- before working out the places and values after the call, reusing the
    -- shared 'CallBase' whenever extra targets do not trigger new retirements.
    popIx = Index ("#pop" <> T.pack (show pos)) True
    extraMadePlaces = nubOrd [ pl | g <- given, pl <- holdersOf atMade (gvRoot g) (gvSteps g), Set.notMember pl (cbMadePlaces base) ]
    extraTargets = [ changedName ctx pos pl | pl <- extraMadePlaces ] ++ [ Given pos root steps | (root, steps) <- movedHere ++ catMaybes names ]
    extraTargetSet = Set.fromList extraTargets Set.\\ cbMadeTargets base
    isGiven = \case { Given{} -> True; _ -> False }
    useBaseRetire = Set.null extraTargetSet
        || (not (mentionsAny extraTargetSet made) && (isNothing (cbRetired base) || all isGiven (Set.toList extraTargetSet)))
    (at, before, baseChgs)
        | useBaseRetire = (cbAt base, cbBefore base, cbChanges base)
        | otherwise =
            let r = retiredIn (Set.toList (cbMadeTargets base <> extraTargetSet)) made
                a = maybe atMade (\fs -> atCall ctx fs args) r
                b = atFacts a
                c = nubOrd (maybe (cbChanged base) (const (changedBy ctx f args b)) r)
            in (a, b, c)
    givenPlaces g = case (gvRoot g, callerIndices ctx args (gvSteps g)) of
        (Result, Deref : steps)       -> [Place (Made pos) steps]
        (Result, steps@(Field _ : _)) -> [Place (placeObject (resultPlace pos)) steps]
        (Result, steps)               -> [Place (Made pos) steps]
        (root, _)                     -> holdersOf at root (gvSteps g)
    gives = [ (g, givenPlaces g) | g <- given ]
    -- A callee with many ways may not know any more that it never changed a place. We
    -- know which places it can write at all.
    given = filter (not . unwritten) (maybe [] suGives su)
    unwritten g = isJust (calleeName ctx f) && gvFrom g == [FromStart (gvRoot g) (gvSteps g) []]
        && not (any written (holdersOf atMade (gvRoot g) (gvSteps g)))
    written (Place o steps) = case targetType ctx o of
        Just st | st /= "" -> mayChange (cxEffects ctx) writes (footprint (cxEnv ctx) (Map.insert "$h" (CType st 1 []) (cxTypes ctx)) (const True) (Path "$h" (Deref : steps)))
        _                  -> True
    fieldOf (Place o steps) = case dropWhile isIndexStep (reverse steps) of
        Field fld : pre -> (\st -> (st, fld)) <$> structAt o pre
        _               -> Nothing
    extraChanges = [ (pl, holderName g) | g <- given, pl <- holdersOf at (gvRoot g) (gvSteps g) ]
    changes = if null extraChanges then baseChgs else nubOrd (baseChgs ++ extraChanges)
    -- Objects in 'suSpared' were either freed or left untouched by the
    -- callee.
    spared = Set.unions [ rootObjects at root steps | (root, steps) <- maybe [] suSpared su ]
    afterChange
        | useBaseRetire && Set.null spared =
            if null extraChanges then cbAfterChange base
            else List.foldl' (flip (changePlace ctx pos)) (cbAfterChange base)
                    (nubOrd [ pl | (pl, _) <- extraChanges, Set.notMember pl (cbChangedSet base) ])
        | otherwise =
            let changed = filter (\pl -> Set.notMember (placeObject pl) spared) (nubOrd (map fst changes))
            in List.foldl' (flip (changePlace ctx pos)) before changed
    -- Overwrite 'suWhole' places completely and apply explicit 'suGives'
    -- afterwards.
    wholeTargets = [ pl | (root, steps) <- maybe [] suWhole su, [pl] <- [holdersOf at root steps], strongPlace pl ]
    wholes = if null wholeTargets then afterChange else List.foldl' (flip (changeWhole pos)) afterChange wholeTargets
    after = if null gives then wholes else List.foldl' give (List.foldl' copies wholes gives) gives
    isBaseCleared = useBaseRetire && Set.null spared && null extraChanges && null wholeTargets && null gives && Set.null newPopped
    give fs0 (g, pls) = List.foldl' (\fs1 pl -> giveValue ctx (length pls == 1 && Other `notElem` gvFrom g) pl (givenValue g) fs1) fs0 pls
    givenValue g = mconcat [ sourceValue from | from <- gvFrom g ]
    poppedFromSrc root steps =
        [ (arrObj, popIx)
        | Place arrObj (ix : _) <- holdersOf at root steps
        , isAnyIndex ix
        , not (null (popCountPlaces ctx before arrObj))
        ]
    sourceValue = \case
        FromPopped root steps off ->
            let valFor pl0 = case pl0 of
                    Place arrObj (ix : rest) | isAnyIndex ix, not (null (popCountPlaces ctx before arrObj)) ->
                        let explicit = mconcat [ pt | pl <- eachElement before pl0, Just pt <- [case before of { Facts{} -> pmLookup pl (fPoints before); _ -> Nothing }] ]
                        in defaultAt ctx before (Place arrObj (popIx : rest)) <> explicit
                    _ -> mconcat [ valueAt ctx before pl | pl <- eachElement before pl0 ]
                value = mconcat [ valFor pl0 | pl0 <- holdersOf at root steps ]
            in Pointer (Set.map (\(Place o _) -> Place o (callerIndices ctx args off)) (ptTargets value)) (ptDangling value) Set.empty (ptNull value)
        FromStart root steps off | Set.member (root, steps) movedNull -> freshValue (Just (root, steps)) off
        New name off -> freshValue name off
        CopyOf name off _ _ -> freshValue name off
        from -> startValue ctx at from
    freshValue name off = pointingTo (Set.singleton (Place (freshObject name) (callerIndices ctx args off)))
    -- Record reallocation copy sources for fresh memory written via
    -- 'suGives'.
    copies fs0 (g, _) = List.foldl' (\fs1 (name, r, st) -> copiedTo (freshObject name) (objectsOf (startValue ctx at (FromStart r st []))) fs1) fs0
        [ (name, r, st) | CopyOf name _ r st <- gvFrom g ]
    holderName g = case (gvRoot g, gvSteps g) of
        (Param k, steps) | Just p <- lookup k (zip [0 ..] args) >>= readPathOf . stripped -> pathName p { pathSteps = pathSteps p ++ callerIndices ctx args steps }
        (Global g', steps) -> pathName (Path g' (callerIndices ctx args steps))
        _ -> ""
    frees = maybe (ownFrees ++ clientFrees) suFrees su
    ownFrees
        | isNothing (calleeName ctx f), not (isBuiltinIndirect ctx f), isJust (besideClient ctx f) = []
        | otherwise = calleeFreesAt ctx f args
    -- For a client callback (not in @storesOnlyThrough@), treat non-const
    -- pointers to structs in 'cxExternal' (unless spared by the callback) as
    -- possibly freed, skipping @&x@.
    clientFrees = case calleeName ctx f of
        Just _ -> []
        Nothing | isBuiltinIndirect ctx f -> []
        Nothing -> case outsideCallee ctx f of
            Just (MayCallBack sparedCb) ->
                let cbName = ctName . resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
                    constPs = maybe Set.empty (\n -> Map.findWithDefault Set.empty n (cxConstPs ctx)) cbName
                    isAddr x = case stripped x of
                        Fix (UnaryExpr C.UopAddress _) -> True
                        _                              -> False
                in [ Frees (Param k) [] st False False False False Nothing
                   | (k, arg) <- zip [0 ..] args
                   , Set.notMember k constPs
                   , not (isAddr arg)
                   , Just ty <- [typeOfExpr (cxEnv ctx) (cxTypes ctx) arg]
                   , Just st <- [pointee (cxEnv ctx) ty]
                   , st /= "", not ("*" `T.isPrefixOf` st)
                   , Set.member st (cxExternal ctx)
                   , Set.notMember st sparedCb
                   ]
            _ -> []
    -- Frees already handled at a place: frees of a source copied here
    -- ('FromStart' or 'FromPopped') and frees through the place itself
    -- (already in 'suLeaves').
    known = Map.fromListWith (<>) $
        [ (pl, Set.fromList [ (r, steps) | s <- gvFrom g, (r, steps) <- case s of { FromStart r steps _ -> [(r, steps)]; FromPopped r steps _ -> [(r, steps)]; _ -> [] } ])
        | (g, pls) <- gives, pl <- pls
        ]
        ++ [ (pl, Set.singleton (fsRoot fr, fsSteps fr)) | isJust su, fr <- frees, not (fsAlong fr), pl <- holdersOf at (fsRoot fr) (fsSteps fr)
             , not (passedByValue ctx at (fsRoot fr) (fsSteps fr) pl) ]
    -- Leftover dangling places reported by the callee's 'suLeaves'
    -- (excluding trimmed array entries). Truncated @lvAlong@ entries mark all
    -- recorded places reachable below the prefix and record the reachable
    -- prefix targets in 'fLeftAlong' so unwritten places and intermediate
    -- wrappers preserve them.
    reachAfter = reachedFrom after
    lvStarts lv = rootObjects atEnd (lvRoot lv) (lvSteps lv)
    atEnd = atCall ctx after args
    leftPlaces lv
        | lvAlong lv =
            let reached = reachAfter (lvStarts lv)
                recorded = case freed of
                    Facts{}   -> pmKeys (fPoints freed)
                    Unreached -> []
            in nubOrd [ pl | pl@(Place t _) <- recorded, any (`Set.member` reached) (ledFrom t) ]
        | otherwise = holdersOf atEnd (lvRoot lv) (lvSteps lv)
    left =
        [ (pl, Dangling Nothing (if lvUnlessNull lv then Just (Made pos) else Nothing) (lvTold lv) False False "" (lvHeld lv))
        | lv <- maybe [] suLeaves su
        , lvAlong lv || not (owned (lvRoot lv) (lvSteps lv))
        , pl <- leftPlaces lv
        , not (inTrimmed pl)
        ]
    -- Skip pointers from an entry that left the array to memory of the same entry.
    inTrimmed pl = isJust trim && or [ ownEntry pl trimmed (fsRoot fr, fsSteps fr) | fr <- frees, owned (fsRoot fr) (fsSteps fr) ]
    trimmed = Dangling Nothing Nothing False True False "" False
    leftAlong =
        [ (normLeft t, Dangling Nothing (if lvUnlessNull lv then Just (Made pos) else Nothing) (lvTold lv) False True "" (lvHeld lv))
        | lv <- maybe [] suLeaves su
        , lvAlong lv
        , t <- Set.toList (reachAfter (lvStarts lv))
        ]
    normLeft = \case
        Within _ Nothing x -> x
        t                  -> t
    newPopped = Set.fromList $
        [ (arrObj, ix)
        | (root, steps) <- maybe [] suPopped su
        , Place arrObj [ix] <- holdersOf at root steps
        , not (isAnyIndex ix)
        , not (null (popCountPlaces ctx before arrObj))
        ]
        ++ [ slot
           | (g, pls) <- gives, not (null pls)
           , FromPopped root steps _ <- gvFrom g
           , slot <- poppedFromSrc root steps
           ]
    withLeft = case List.foldl' (\fs0 (pl, d) -> markPlace ctx pl d fs0) freed left of
        fs0@Facts{} | not (null leftAlong) -> fs0 { fLeftAlong = List.foldl' (\m (t, d) -> Map.insertWith mergeLeftAlong t d m) (fLeftAlong fs0) leftAlong }
        fs0 -> fs0
    -- Treat a whole-object zeroing call as a whole-place overwrite, and
    -- propagate struct pointer fields across @memcpy@/@memmove@.
    cleared = if isBaseCleared then cbBaseCleared base else withPopped (clearAfterCall ctx f args pos after)
    withPopped = \case
        fs0@Facts{} | not (Set.null newPopped) -> fs0 { fPopped = fPopped fs0 <> newPopped }
        fs0 -> fs0
    changedNames = if useBaseRetire && null extraChanges then cbChangedNames base else filter (/= "") (map snd changes)
    freed = unrelateBut False changedNames inFreed $ freeingWith
        (if isBaseCleared then Just (cbBaseUnwritten base) else Nothing)
        ctx
        answered
        (\pl d key -> ownEntry pl d key || inOtherObject pl d key)
        (sureFrees ctx frees at, sureNames)
        [ pl | p <- freedPaths False, (pl, _) <- placesOf ctx before p ]
        holders
        (freedBy ctx e (uncurry owned) frees at)
        cleared
    freedPaths sureOnly =
        [ p
        | fr <- frees, null (fsSteps fr), not sureOnly || fsSure fr
        , Just p <- [case fsRoot fr of
            Param k  -> lookup k (zip [0 ..] args) >>= readPathOf . stripped
            Global g -> Just (Path g [])
            Asked{}  -> Nothing
            Result   -> Nothing]
        ]
    -- Built-in unconditional frees (C library / memory callbacks) only
    -- modify the memory they free; summarised or unknown callees may modify
    -- live memory outside @sureNames@.
    inFreed n
        | isNothing su, not (null frees), all fsSure frees = True
        | otherwise = any (`nameThrough` n) sureNames
    -- Cursor names of direct arguments unconditionally freed by the call.
    sureNames = Set.unions (map (cursorNames before) (freedPaths True))
    -- Cursor names paired with the places that hold directly freed objects.
    holders = [ (cursorNames before q, map fst (placesOf ctx before p)) | p <- freedPaths False, Just q <- [holderPath p] ]
    -- Get the 'known' places in an object. It may be the same as the object in
    -- another element.
    knownFor t = Map.findWithDefault [] t knownIn
        ++ [ k | Just shape <- [shapeOf t], k@(t', _, _) <- Map.findWithDefault [] shape knownLike, t' /= t, overlaps ctx t' t ]
    knownIn = Map.fromListWith (++) [ (t', [(t', s', ks)]) | (Place t' s', ks) <- Map.toList known ]
    knownLike = Map.fromListWith (++) [ (shape, [(t', s', ks)]) | (Place t' s', ks) <- Map.toList known, Just shape <- [shapeOf t'] ]
    -- Frees answered for at @pl@: matches 'known' entries on equal or
    -- overlapping array-element objects (with matching/aliasing steps),
    -- plus list unlinks, queue pops, flagged-list frees, and array trims.
    allFreeKeys = Set.fromList [ (fsRoot fr, fsSteps fr) | fr <- frees ]
    answered pl@(Place t s)
        -- A function of the program leaves the links of a list in order.
        | keptInOrder ctx pl || isJust su && listLink ctx pl = allFreeKeys
        | otherwise = Set.unions
        [ if t' == t && (sameSteps s' s || separate) then ks else Set.filter (not . aliasedFrom pl) ks
        | (t', s', ks) <- knownFor t
        -- No two elements of the array have the same object.
        , let separate
                  | Set.null (cxOnce ctx) = False
                  | otherwise = case fieldOf pl of
                      Just fp | Set.member fp (cxOnce ctx) -> fieldOf (Place t' s') == Just fp
                      _                                    -> False
        , sameSteps s' s || maySame s' s || separate
        ] <> answeredAlong pl <> unlinked pl <> cutOut pl <> listed pl <> past pl
    -- For a truncated @fsAlong@ free from a summarised callee, the callee
    -- already checked every unmodified place inside the truncated prefix and
    -- reported any leftover in 'suLeaves'. Keep separate aliases and explicitly
    -- written foreign pointers ('isForeignTarget') dangling.
    -- Precompute truncated @fsAlong@ bases once per call and index by
    -- 'withinBase' so 'answeredAlong' stays O(depth) per place.
    alongByBase = Map.fromListWith (++)
        [ (x, [((fsRoot fr, fsSteps fr), fsType fr, bs)])
        | isJust su, fr <- frees, fsAlong fr
        , let bs = Set.toList (rootObjects at (fsRoot fr) (fsSteps fr))
        , not (null bs)
        , x <- nubOrd (map withinBase bs)
        ]
    answeredAlong pl@(Place t _)
        | Map.null alongByBase = Set.empty
        | otherwise = Set.fromList
            [ key
            | x <- ledFrom t
            , (key, ty, bases) <- Map.findWithDefault [] x alongByBase
            , not (aliasedFromAlong pl bases ty)
            ]
    aliasedFromAlong pl bases ty = case before of
        Facts{} | Just pt <- pmLookup pl (fPoints before) ->
            any (\o -> isForeignTarget ctx pl o && any (\b -> overlaps ctx (within ty b) o) bases) (Set.toList (objectsOf pt))
        _ -> False
    -- True if @pl@ was written with a foreign pointer overlapping what
    -- @(root, steps)@ frees (like @items[i].data = items[j].data@). If it's
    -- the only copy left of a popped @safePopPairs@ slot, it's only freed
    -- when @pl@ itself goes.
    aliasedFrom pl@(Place t s) (root, steps) = case before of
        Facts{} | Just pt <- pmLookup pl (fPoints before) ->
            let freedObjs = Set.toList (rootObjects at root steps)
                solePopped o = case unwrapOlder o of
                    Stored h (ix : _) _
                        | Set.member (h, ix) (fPopped before) ->
                            let holdersO = [ pl' | (pl', pt') <- pmToList (fPoints before), Set.member o (objectsOf pt') ]
                                outside = [ pl' | pl'@(Place t' s') <- holdersO, t' /= t || not (sameSteps s s') ]
                                concrete = [ pl' | pl'@(Place t' s') <- holdersO, t' == t, sameSteps s s', not (any isAnyIndex s') ]
                            in null outside && length concrete <= 1
                    _ -> False
                unwrapOlder = \case
                    Older u -> unwrapOlder u
                    u       -> u
            in any (\o -> isForeignTarget ctx pl o && not (solePopped o) && any (overlaps ctx o) freedObjs) (Set.toList (objectsOf pt))
        _ -> False
    -- We only allow freeing a flagged-list node when it's off-list
    -- ('freedOnList'), so freeing one doesn't leave list links dangling.
    activeListed =
        [ (fl, ks)
        | fl <- cxFlagged ctx
        , let ks =
                [ (fsRoot fr, fsSteps fr)
                | fr <- frees
                , fsType fr == flNode fl || (null (fsSteps fr) && case fsRoot fr of { Param k -> (lookup k (zip [0 ..] args) >>= nodeGiven ctx) == Just (flNode fl); _ -> False })
                ]
        , not (null ks)
        ]
    listed (Place t' s')
        | null activeListed = Set.empty
        | otherwise = Set.fromList
            [ k
            | Field fld : rest <- [reverse s']
            , (fl, ks) <- activeListed
            , fld == flFirst fl && (flOnly fl || structAt t' rest == Just (flHolder fl))
              || fld == flNext fl && (flOnly fl || structAt t' rest == Just (flNode fl))
            , k <- ks
            ]
    structAt t' rest = if null rest then targetType ctx t' else ctName <$> placeType ctx (Place t' (reverse rest))
    -- Check whether the callee says that it leaves one of the fields dangling in an
    -- object, by name or somewhere below a truncated path.
    leaves fields t = any (\lv -> not (lvAlong lv) && any (`elem` fields) (lvSteps lv)) (maybe [] suLeaves su)
        || any (\below -> any (`Set.member` below) (ledFrom t)) leftBelow
    leftBelow = [ reachAfter (lvStarts lv) | lv <- maybe [] suLeaves su, lvAlong lv ]
    -- No link of a doubly linked list points to a node that a callee found in the
    -- list and freed, unless 'suLeaves' has the link.
    activeCutOut =
        [ (lk, ks)
        | isJust su
        , lk <- cxLinked ctx
        , let ks = [ (fsRoot fr, fsSteps fr) | fr <- frees, fsType fr == lkNode lk, Field (lkFirst lk) `elem` fsSteps fr ]
        , not (null ks)
        ]
    cutOut (Place t' s')
        | null activeCutOut = Set.empty
        | otherwise = Set.fromList
            [ k
            | Field g : rest <- [reverse s']
            , (lk, ks) <- activeCutOut
            , (g == lkNext lk || g == lkPrev lk) && structAt t' rest == Just (lkNode lk)
              || g == lkFirst lk && structAt t' rest == Just (lkHolder lk)
            , not (leaves [Field (lkFirst lk), Field (lkNext lk), Field (lkPrev lk)] t')
            , k <- ks
            ]
    -- A node unlinked from a list by the callee ('suUnlinks'), or already
    -- detached earlier in this function ('fDetached'), is no longer held in
    -- any link place reachable from that list.
    unlinked pl = Set.fromList
        ([ (Param k, [])
         | (j, k, lk) <- maybe [] suUnlinks su
         , inList ctx lk (rootObjects at (Param j) []) pl
         ]
         ++ case before of
             Facts{ fDetached = detached } | not (Set.null detached) ->
                 [ (fsRoot fr, fsSteps fr)
                 | fr <- frees
                 , let objs = Set.toList (rootObjects at (fsRoot fr) (fsSteps fr))
                       hs = case (fsRoot fr, fsSteps fr) of
                           (Param k, []) -> maybe [] (map fst . placesOf ctx before) (lookup k (zip [0 ..] args) >>= readPathOf . stripped)
                           _             -> holdersOf at (fsRoot fr) (fsSteps fr)
                 , any (\(h, dn, lk) ->
                     (case (dn, objs) of
                         (Left n, [n']) -> n == n'
                         (Right dpl, _) -> hs == [dpl]
                         _              -> False)
                     && inList ctx lk (Set.singleton h) pl) (Set.toList detached)
                 ]
             _ -> [])

-- | Synthetic CFG assumption calls and @assert@, which only narrow facts.
isStatement :: Text -> Bool
isStatement f = "__tokstyle_" `T.isPrefixOf` f || f == "assert"

-- | The function that "Language.Hic.Refined.Lifetimes.Summaries" calls with each
-- local variable of a block where the block ends.
scopeEnd :: Text
scopeEnd = "__tokstyle_scope_end"

-- | Mark the pointers to a local variable where its block ends. The variable is
-- a new one if we get to its declaration again, so it's not freed for good.
endScope :: Ctx Text -> Text -> Facts -> Facts
endScope _ _ Unreached = Unreached
endScope ctx v facts = case freeing ctx (const Set.empty) (\_ _ _ -> False) (Set.empty, Set.empty) [] [] [gone] facts of
    after@Facts{} -> after { fFreed = fFreed facts }
    Unreached     -> Unreached
  where
    gone = (Frame v, Dangling (Just (Frame v)) Nothing False False False "" False, Set.empty, (Global "#scope", []))

-- | Extract the underlying variable name from an expression through casts
-- and parentheses.
copyOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
copyOf ctx = \case
    Fix (ParenExpr x)                                    -> copyOf ctx x
    Fix (CastExpr _ x)                                   -> copyOf ctx x
    Fix (VarExpr (L _ _ x)) | Map.member x (cxTypes ctx) -> Just x
    _                                                    -> Nothing

-- | Check whether an expression has a direct (non-pointer, non-array)
-- struct type.
isStruct :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isStruct ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (cxEnv ctx))
    Nothing -> False

step :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
step _ Unreached _ = alone Unreached
step ctx0 told stmt = gather ctx $ case eitherPointer stmt of
    Just (c, yes, no) -> walk ctx (withoutResults told) c `andThen` \fs ->
        (onWays (narrow ctx True c fs) `andThen` \f -> stepOne ctx f yes) ++ (onWays (narrow ctx False c fs) `andThen` \f -> stepOne ctx f no)
    Nothing -> stepOne ctx told stmt
  where
    ctx = ctx0 { cxKnown = Map.lookup stmt (cxKnownAt ctx0) }
    -- Take @p = c ? a : b@ as two statements, so we know which of the two pointers
    -- @p@ has.
    eitherPointer (Fix node) = case node of
        VarDeclStmt d@(Fix (VarDecl _ l [])) (Just e) | isPointer ctx (Fix (VarExpr l)) -> choice (Fix . VarDeclStmt d . Just) e
        ExprStmt (Fix (AssignExpr x C.AopEq e)) | isPointer ctx x -> inOrder x =<< choice (Fix . ExprStmt . Fix . AssignExpr x C.AopEq) e
        AssignExpr x C.AopEq e | isPointer ctx x -> inOrder x =<< choice (Fix . AssignExpr x C.AopEq) e
        _ -> Nothing
    choice with e = case stripped e of
        Fix (TernaryExpr c a b) -> Just (c, with a, with b)
        _                       -> Nothing
    -- C may evaluate the left side before or after the condition. If one of them
    -- changes something, we don't know what the other one sees.
    inOrder x (c, a, b) = case x of
        Fix VarExpr{}                          -> Just (c, a, b)
        _ | changesNothing x, changesNothing c -> Just (c, a, b)
        _                                      -> Nothing

stepOne :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
stepOne _ Unreached _ = alone Unreached
stepOne ctx told (Fix node) = case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) [c]))
        | f == "__tokstyle_assume_true" -> onWays (narrow ctx True c told)
        | f == "__tokstyle_assume_false" -> onWays (narrow ctx False c told)
        | f == "assert" -> walk ctx facts c `andThen` (onWays . narrow ctx True c)
        | f == scopeEnd, Fix (VarExpr (L _ _ v)) <- c -> alone (endScope ctx v facts)
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))
        | Platform.neverReturns f || (Set.member f (envNeverReturns (cxEnv ctx)) && Map.notMember f (cxTypes ctx)) -> [ (Unreached, evs) | (_, evs) <- walkAll ctx facts args ]
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) (_ : _))) mInit -> case mInit of
        Nothing -> alone (forget v facts)
        -- Not only the elements in the list are null.
        Just ini | zeroIn (cxZeros ctx) ini -> alone (forget v facts)
        Just ini -> walk ctx (forget v facts) ini `andThen` \fs ->
            alone (maybe fs (\ty -> initPlace ctx True fs (Place (Frame v) []) ty ini) (Map.lookup v (cxTypes ctx)))
    VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) _)) mInit
        | isStruct ctx var -> case mInit of
            Nothing -> alone (forget v facts)
            Just ini -> walk ctx (forget v facts) ini `andThen` \fs ->
                alone (maybe fs (\ty -> initPlace ctx True fs (Place (Frame v) []) ty ini) (Map.lookup v (cxTypes ctx)))
        | otherwise -> case mInit of
            Nothing  -> alone (staleBy ctx (storeChanges ctx var) (assignVar ctx v Nothing (pointingTo Set.empty) facts))
            Just ini -> walk ctx (retireIndexVar ctx (if nextRound ini then cxOnward ctx else Set.empty) v facts) ini `andThen` \fs ->
                alone (resultIn ctx ini (Map.lookup v (cxTypes ctx)) (cxCanonical ctx (Path v [])) (staleBy ctx (storeChanges ctx var) (readLink ctx fs v ini (assignVarWith False ctx v (copyOf ctx ini) (valueOf ctx fs ini) fs))))
      where
        var = Fix (VarExpr l)
    Return (Just e) -> map (structReturned e) (used ctx (ReturnedFrom (cxName ctx)) e (walk ctx facts e))
    _ -> walk ctx facts (Fix node)
  where
    -- A small loop is unrolled into a declaration of its variable for each round
    -- ('Language.Hic.Refined.Desugar.unrollSmallLoops'), with a number that has no
    -- position. Only the first one starts again.
    nextRound = \case
        Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) _ k)) -> k /= "0"
        _                                                -> False
    structReturned e (fs, evs) =
        ( fs
        , evs ++
            [ Failed (Failure (getLexeme e) (describePlace ctx pl) (ReturnedFrom (cxName ctx)))
            | Facts{} <- [fs], isStruct ctx e
            , (Place t s, ty) <- lvalues ctx fs e
            , rel <- maybe [] (pointerSteps (cxEnv ctx)) ty
            , let pl = Place t (s ++ rel)
            , not (Set.null (ptDangling (valueAt ctx fs pl)))
            ]
        )
    -- Drop transient call-result guards from prior statements (kept only
    -- for immediate assumption statements).
    facts = withoutResults told

-- | Per-path 'Facts' kept side by side across branches.
newtype Ways = Ways [Facts]
    deriving (Show, Eq)

-- | Post-statement paths ('stWays') together with the events emitted while
-- stepping each incoming path ('stEvents'). 'stEvents' is lazy so intermediate
-- 'fixpoint' iterations never force event generation; only the final converged
-- CFG evaluates it via 'statements'.
data Stepped = Stepped
    { stWays   :: Ways
    , stEvents :: ~[[Event]]
    }

instance Eq Stepped where
    a == b = stWays a == stWays b

instance Show Stepped where
    show = show . stWays

instance DataFlow Identity Ctx Text Stepped () where
    emptyFacts _ = return (Stepped (Ways []) [])
    -- Drop places inside discarded objects before joining. Dangling marks in a
    -- freed and discarded object then will not bleed into other paths.
    join _ (Stepped (Ways []) _) b = return b
    join _ a (Stepped (Ways []) _) = return a
    join ctx (Stepped (Ways a) _) (Stepped (Ways b) _) = return (Stepped (Ways (gatherWays ctx (map (letGo ctx) (a ++ b)))) [])
    -- At a loop header, accumulate old and new facts so values only grow
    -- and the fixpoint terminates.
    widen ctx (Stepped (Ways old) _) (Stepped (Ways new) _) = return (Stepped (Ways (widenWays ctx old new)) [])
    transfer ctx _ _ (Stepped (Ways ws) _) stmt = let (evs, after) = stepEach ctx ws stmt in return (Stepped after evs, Set.empty)
    pureTransfer _ = True

-- | Step every incoming path through @stmt@, returning per-path events and
-- merged outgoing paths.
stepEach :: Ctx Text -> [Facts] -> C.Node (Lexeme Text) -> ([[Event]], Ways)
stepEach ctx ws stmt = (map (concatMap snd) walked, Ways (map fst (gatherBy (Set.filter (keepsApart ctx)) ctx [ (fs, []) | (fs@Facts{}, _) <- concat walked ])))
  where
    walked = map (\w -> step ctx w stmt) ws

-- | Translate a callee guard @(Root, [Step])@ into a canonical caller
-- 'Path', instantiating pure lookup roots ('Asked') when all arguments are
-- 'settledVar's.
callerNumber :: Ctx Text -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
callerNumber ctx args root steps = case root of
    Asked g is -> asked g <$> traverse (\i -> lookup i (zip [0 ..] args) >>= settledVar ctx) is
    _          -> cxCanonical ctx <$> calleeNumber ctx args root steps

-- | Exit paths of the callee at @e@ that aren't ruled out by size or
-- non-null facts. Falls back to the whole summary, or an unknown-callee
-- entry if there isn't one.
calleeWays :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [CalleeWay]
calleeWays ctx e f args = case resolvedCallee ctx f args of
    Just name -> forSummary (Map.lookup name (cxDone ctx))
    Nothing
        | isBuiltinIndirect ctx f -> [(Nothing, 0, Nothing, [[]])]
        | Just sus <- besideClient ctx f ->
            (Nothing, -1, Nothing, [[]]) : eachOf sus
        | [g] <- indirectCallees ctx f -> forSummary (Map.lookup g (cxDone ctx))
        | gs@(_ : _) <- indirectCallees ctx f
        , Just sus <- traverse (`Map.lookup` cxDone ctx) gs ->
            eachOf sus
        | otherwise -> [(Nothing, 0, Nothing, [[]])]
  where
    forSummary = \case
        Nothing -> [(Nothing, 0, Nothing, [[]])]
        Just su -> case [ (value, k, Just way, open) | (taken, value, k, way) <- suWays su, let open = filter (not . any (ruledOut ctx e args)) taken, not (null open) ] of
            []    -> [(Nothing, 0, Just su, [[]])]
            found -> found
    -- Keep indirect target summaries separate so 'suFrees' stays paired with the
    -- matching 'suGives'/'suUnlinks' before joining post-call facts. Each target
    -- keeps its own ways, so we know what it did if we know what it returned.
    eachOf sus = [ (value, i * maxWays + k, su, open) | (i, target) <- zip [0 ..] sus, (value, k, su, open) <- forSummary (Just target) ]

-- | Get the steps to the last pointer followed to reach a target, if known.
lastStepsOf :: Ctx Text -> Target -> Maybe [Step]
lastStepsOf ctx = \case
    Stored _ s _ -> Just (map (callerStep ctx) s)
    Within _ s _ -> map (callerStep ctx) <$> s
    Older t      -> lastStepsOf ctx t
    _            -> Nothing

-- | Count-field places for a @safePopPairs@ array @arrObj@, including
-- reallocation copy sources.
popCountPlaces :: Ctx Text -> Facts -> Target -> [Place]
popCountPlaces ctx facts arrObj
    | Map.null (cxPopPairs ctx) = []
    | otherwise = nubOrd
        [ Place h (pre ++ [Field cnt])
        | Stored h st _ <- sources
        , Field arr : revPre <- [reverse st]
        , let pre = reverse revPre
        , Just structNm <- [structAt' h pre]
        , Just cnt <- [Map.lookup (structNm, arr) (cxPopPairs ctx)]
        ]
  where
    latest = \case
        Older u -> latest u
        u       -> u
    sources = nubOrd (latest arrObj : [ latest o | o <- Set.toList (copiesOf facts arrObj) ])
    structAt' h []  = targetType ctx h
    structAt' h pre = ctName <$> placeType ctx (Place h pre)

-- | Format a 'Place' as a human-readable C-like path for diagnostics,
-- tracing objects back to their origin variable, caller-written place
-- ('Given'), or allocating call site ('Made').
describePlace :: Ctx Text -> Place -> Text
describePlace ctx pl = maybe "a place in memory a call made" (pathName . shown) (pathOf' pl)
  where
    shown p = p { pathSteps = map shownStep (pathSteps p) }
    shownStep st
        | isTakenStep st = wildIndex
        | Index v True <- st, "#" `T.isPrefixOf` v = wildIndex
        | Just (q, k) <- offsetOf st, k /= 0 = Index (pathName q <> (if k < 0 then " - " else " + ") <> T.pack (show (abs k))) False
        | otherwise = st
    pathOf' (Place t s) = case t of
        Frame v | Right (pos, "") <- TR.decimal (T.drop 1 v), isResultName v, Just (f, _, _) <- Map.lookup pos (cxCalls ctx) -> Just (Path (f <> "(...)") s)
        Frame v       -> Just (Path v s)
        Stored u s0 _ -> (\p -> p { pathSteps = pathSteps p ++ through s }) <$> pathOf' (Place u s0)
        Older u       -> pathOf' (Place u s)
        Within _ _ u  -> (\p -> p { pathSteps = pathSteps p ++ through s }) <$> pathOf' (Place u [])
        Made pos      -> made pos s
        Given pos root steps -> case given pos root steps of
            Just p  -> Just p { pathSteps = pathSteps p ++ through s }
            Nothing -> made pos s
    made pos s = do
        (f, line, _) <- Map.lookup pos (cxCalls ctx)
        let memory = "memory from " <> f <> ", line " <> T.pack (show line)
        Just (if null s then Path memory [] else Path ("(" <> memory <> ")") (through s))
    -- Format the destination place for 'Given' memory using the call arguments.
    given pos root steps = do
        (_, _, args) <- Map.lookup pos (cxCalls ctx)
        calleeNumber ctx args root steps

-- | Turn an entry-time target into caller terms, or 'Nothing' if it has more
-- than 'maxSummaryFields' fields (for facts that are safe to drop, like
-- 'suGives', 'suWhole', 'suSpared', @sure@, and guards).
fromRoot :: Ctx Text -> Target -> Maybe (Root, [Step])
fromRoot = fromRootWith callerStep

-- | Like 'fromRoot', parameterised by the step-translation function.
fromRootWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Target -> Maybe (Root, [Step])
fromRootWith mapStep ctx target = case fromRootRaw mapStep ctx target of
    Just res@(_, steps) | fieldCount steps <= maxSummaryFields -> Just res
    _                                                          -> Nothing

-- | Like 'fromRootWith', but paths deeper than 'maxSummaryFields' are cut at
-- the last pointer step within the limit (or @[]@ at the root), with the
-- flag set to 'True' to cover everything below.
fromRootAlongWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Target -> Maybe (Root, [Step], Bool)
fromRootAlongWith mapStep ctx = \case
    Stored (Frame v) s 0
        | Just k <- elemIndex v (cxParams ctx) ->
            let s' = map (mapStep ctx) s
            in Just $ if fieldCount s' <= maxSummaryFields then (Param k, s', False) else (Param k, [], True)
        | isGlobal ctx v ->
            let s' = map (mapStep ctx) s
            in Just $ if fieldCount s' <= maxSummaryFields then (Global v, s', False) else (Global v, [], True)
    Stored t s 0 -> do
        (root, pre, cut) <- fromRootAlongWith mapStep ctx t
        let ext = pre ++ through (map (mapStep ctx) s)
        if cut || fieldCount ext > maxSummaryFields
            then Just (root, pre, True)
            else Just (root, ext, False)
    Older t@(Stored _ s 0) | any heldIndex s -> fromRootAlongWith mapStep ctx t
    _ -> Nothing

-- | Like 'fromRootAlongWith', and when @propagateWithin@ is 'True' (for
-- truncated 'fsAlong' frees, relocated targets, and 'fLeftAlong' prefixes),
-- also exports 'Within' targets from the base so truncated summaries spread
-- through callers without treating unsummarised call results as frees of
-- arguments. A target reached by known steps, such as the third node of a
-- list, is always exported.
freedFromRoot :: Bool -> Ctx Text -> Target -> Maybe (Root, [Step], Bool)
freedFromRoot propagateWithin ctx = \case
    Within _ s base | propagateWithin || isJust s -> (\(root, steps, _) -> (root, steps, True)) <$> freedFromRoot True ctx base
    t -> fromRootAlongWith callerStep ctx t

-- | Retire 'Given' targets to 'Older' when an index variable ('cxIndices')
-- is incremented or decremented so the next iteration's element gets fresh
-- names.
movedOn :: Ctx Text -> Text -> Facts -> Facts
movedOn ctx v facts
    | Set.member v (cxIndices ctx) = renaming (\case { t@Given{} -> Older t; t -> t }) facts
    | otherwise = facts

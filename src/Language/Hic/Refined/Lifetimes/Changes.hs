{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE MagicHash         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Update the facts when a statement stores, frees or moves something.
module Language.Hic.Refined.Lifetimes.Changes
    ( older
    , overlaps
    , absentAt
    , backNames
    , heldAtIndex
    , shapeOf
    , holdsPointer
    , mergeLeftAlong
    , goneAt
    , flipped
    , comparisonOf
    , eitherWay
    , takenConst
    , takenRel
    , returnedStruct
    , isResult
    , constraintOf
    , meets
    , exported
    , settleMovesBut
    , retireAll
    , retiredIn
    , mentionsAny
    , renaming
    , joinFacts
    , letGo
    , lineages
    , isTakenStep
    , withoutOffsets
    , nameThrough
    , unrelate
    , unrelateBut
    , substCallee
    , changePlace
    , changedName
    , changePlaces
    , changeWhole
    , copyWhole
    , structPlaces
    , pointerSteps
    , strongTarget
    , strongPlace
    , retireIndexVar
    , assignVarWith
    , changedBy
    , reachedFrom
    , stored
    , unwrittenPointers
    , freeing
    , freeingWith
    , narrow
    , comparesTo
    , numberType
    , rangeHere
    , unconvertedHere
    , atStart
    , staleBy
    , distinctAt
    , numberFoot
    , footprintOf
    , isForeignTarget
    , relocating
    , passedByValue
    , giveValue
    , initPlace
    , askedBy
    , settledVar
    , asked
    , askedOf
    , maxWays
    , mergeFreed
    , through
    , maxSummaryFields
    , fieldCount
    , fromRootRaw
    , placeFromRoot
    , placeFromRootWith
    , isGlobal
    , heldIndex
    , callerStep
    ) where

import           Data.Char                                (isAlphaNum)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (fold, toList)
import           Data.Function                            (on)
import qualified Data.IntSet                              as IntSet
import           Data.List                                (elemIndex,
                                                           isPrefixOf)
import qualified Data.List                                as List
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing, mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize          (Known (..))
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           changesNothing,
                                                           integerType,
                                                           isFloatType,
                                                           isNullptr,
                                                           resolveType,
                                                           stripped, typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           arithType,
                                                           commonType, intType,
                                                           intersectRange,
                                                           keepsValue, promote)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Chains              (Chain (..))
import           Language.Hic.Refined.Effects             (Loc (..),
                                                           callEffects,
                                                           footprint, mayChange,
                                                           storeAt)
import           Language.Hic.Refined.Lifetimes.Holders   (sharedPlaces)
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.SameObjects         (Same (..), keptSteps,
                                                           zeroIn)

-- | Retire a target into its 'Older' summary. 'Older' and 'Within' targets
-- are unchanged because they already summarise multiple objects.
older :: Target -> Target
older = \case
    t@Older{}  -> t
    t@Within{} -> t
    t          -> Older t

-- | Check whether two abstract targets may refer to the same object. An
-- unsummarised call result ('Within' with 'Nothing') may alias the base object
-- or any nested object when C types are compatible. Compatible types are the
-- same type, a struct containing that type by value, or byte/@void@ storage. A
-- 'Within' with known steps ('Just') lies strictly beyond the base object and
-- only overlaps targets with matching steps.
overlaps :: Ctx Text -> Target -> Target -> Bool
overlaps ctx a b = case (a, b) of
    (Within ty s x, _) -> (leadsTo x b || (isNothing s && overlaps ctx x b)) && fits ty b && lastThrough s b
    (_, Within ty s y) -> (leadsTo y a || (isNothing s && overlaps ctx a y)) && fits ty a && lastThrough s a
    (Stored x s k, Stored y s' k')
        | k == k', maySame s s' -> overlaps ctx x y
    _ | a == b -> True
    (Older (Stored x s k), _) | (Stored y s' k', isOld) <- latest b -> k == k' && elsewhere isOld s s' && overlaps ctx x y
    (_, Older (Stored y s' k')) | Stored x s k <- a -> k == k' && elsewhere False s' s && overlaps ctx x y
    _ -> False
  where
    -- An index changed since the older object was read, so it may be in any
    -- element by now, but not at an index that only moved on.
    elsewhere isOld old now = any heldIndex old && not (any (\st -> isTakenStep st || isPopStep st) old) && maySame old now && (isOld || not (movedPast old now))
    movedPast old now = let (as, bs) = aligned old now in or (zipWith (\x y -> heldIndex x && x == y) as bs)
    latest = \case
        Older u -> (u, True)
        u       -> (u, False)
    fits ty t = case (ty, targetType ctx t) of
        ("", _)       -> True
        (_, Nothing)  -> True
        (_, Just "")  -> True
        (_, Just ty') -> ty == ty' || holds ty' ty
    -- Check whether struct @outer@ contains @inner@ by value.
    holds outer inner = inner `Set.member` Map.findWithDefault Set.empty outer (cxHolds ctx)
    -- Targets reached via different fields are disjoint.
    lastThrough s t = case (s, t) of
        (Just steps, Stored _ steps' _)        -> sameSteps steps steps'
        (Just steps, Within _ (Just steps') _) -> sameSteps steps steps'
        (_, Older u)                           -> lastThrough s u
        _                                      -> True

-- | Placeholder index of an element after its index variable got another value.
beforeIndex :: Step
beforeIndex = Index "#before" True

-- | Make a target 'Older' if one of its indices changes. The index keeps its
-- name if it only moves on, and then isn't the same again.
passedBy :: Set Text -> (Step -> Bool) -> Target -> Target
passedBy onward changes = \case
    t@(Stored x s k) | any changes s -> older (if any forgotten s then Stored x (map (\st -> if forgotten st then beforeIndex else st) s) k else t)
    t -> t
  where
    forgotten st = changes st && case offsetOf st of
        Just (Path v [], _) -> Set.notMember v onward
        _                   -> True

-- | Check whether a target is an object that an element held at an index with a
-- name, which is 'Older' once that index changes.
heldAtIndex :: Target -> Bool
heldAtIndex = \case
    Stored _ s _ -> any heldIndex s
    _            -> False

-- | Replace array indices in outer 'Stored' layers with @*@, or return
-- 'Nothing' if the target or any ancestor is 'Within'. Two targets with a
-- shape can only 'overlaps' if their shapes match, so this keys candidate
-- freed objects. Changed indices and the first index ('aligned') don't matter.
shapeOf :: Target -> Maybe Target
shapeOf = \case
    orig@(Stored# _ x s k) -> do
        x' <- shapeOf x
        let rest = if indexed s then drop 1 s else s
            hasIdx = any isIndexStep s
        if not hasIdx && ptrEq x' x
            then Just orig
            else Just (Stored x' (if hasIdx then map open rest else s) k)
    Older t@Stored{} -> shapeOf t
    Within{} -> Nothing
    t        -> Just t
  where
    open st = if isIndexStep st then wildIndex else st

-- | Check whether the second target is reached from the first through one
-- or more pointer dereferences.
leadsTo :: Target -> Target -> Bool
leadsTo x = \case
    Stored u _ _ -> u == x || leadsTo x u
    Within _ _ u -> u == x || leadsTo x u
    Older u      -> leadsTo x u
    _            -> False

-- | Get the other names of an object if one that it's reached through may be one
-- further up. For example, a callback's object may point back to the struct that
-- holds the callback, so @f->object->owner->items@ may be @f->items@. An object
-- pointing directly to another of its type is a list or tree instead.
backNames :: Ctx Text -> Target -> [Target]
backNames ctx = go []
  where
    go below = \case
        Older u -> go below u
        x@(Stored u s k) -> [ List.foldl' (\o (s', k') -> Stored o s' k') y below | y <- drop 1 (ledFrom u), sameType below x y ] ++ go ((s, k) : below) u
        _ -> []
    sameType below x y = case (targetType ctx x, targetType ctx y) of
        (Just tx, Just ty) | tx /= "", ty /= "" -> tx == ty && not (null below)
        (_, Just ty) | (Field f : _, _) : _ <- below -> maybe False (Map.member f) (Map.lookup ty (envStructs (cxEnv ctx)))
        _ -> False

-- | Check whether a place is in a variable of this function. A callee that reaches
-- an object by a longer way can't update such a place, and doesn't know of it.
ownPlace :: Ctx Text -> Place -> Bool
ownPlace ctx (Place t _) = case t of
    Frame v -> not (isGlobal ctx v)
    _       -> False

-- | Check whether a place may store a pointer. We assume an unknown type
-- ('Nothing') may store a pointer.
holdsPointer :: Maybe CType -> Bool
holdsPointer = maybe True (\ty -> ctPointers ty > 0 && null (ctDims ty))

-- | Promote a 'Dangling' mark to an unconditional, non-trimmed free
-- (clearing 'dgUnless' and 'dgLeft'), used when merging conflicting free
-- conditions across paths.
forGood :: Dangling -> Dangling
forGood d = d { dgUnless = Nothing, dgLeft = False }

-- | Merge two 'Dangling' marks for the same freed target, promoting differing
-- conditions to unconditional via 'forGood' and preserving 'dgAlong'.
mergeFreed :: Dangling -> Dangling -> Dangling
mergeFreed x y
    | x == y    = x
    | otherwise = (forGood x) { dgAlong = dgAlong x || dgAlong y, dgType = if dgType x == dgType y then dgType x else "" }

-- | Merge two truncated 'lvAlong' leftover marks for the same prefix target,
-- keeping 'dgTold' only when both paths already reported it and clearing
-- conflicting 'dgUnless' conditions.
mergeLeftAlong :: Dangling -> Dangling -> Dangling
mergeLeftAlong x y = Dangling Nothing unless (dgTold x && dgTold y) False True "" (dgHeld x || dgHeld y)
  where
    unless
        | dgUnless x == dgUnless y = dgUnless x
        | otherwise                = Nothing

-- | Check whether a target is unconditionally freed on every path reaching
-- these facts.
goneAt :: Facts -> Target -> Bool
goneAt facts t = case facts of
    Facts{}   -> Set.member t (fGone facts)
    Unreached -> False

-- | Check whether an object wasn't there when the function started, because a pointer on
-- the way to it was null.
absentAt :: Facts -> Target -> Bool
absentAt facts t = case facts of
    Facts{}   -> not (Set.null (fAbsent facts)) && any (`Set.member` fAbsent facts) (ledFrom t)
    Unreached -> False

-- | Reverse the operands of a 'Comparison' (@a op b@ iff @b (flipped op) a@).
flipped :: Comparison -> Comparison
flipped = \case
    Below   -> Above
    AtMost  -> AtLeast
    Above   -> Below
    AtLeast -> AtMost
    o       -> o

-- | Map a C relational binary operator to a 'Comparison'.
comparisonOf :: C.BinaryOp -> Maybe Comparison
comparisonOf = \case
    C.BopEq -> Just Equal
    C.BopNe -> Just NotEqual
    C.BopLt -> Just Below
    C.BopLe -> Just AtMost
    C.BopGt -> Just Above
    C.BopGe -> Just AtLeast
    _       -> Nothing

-- | Simplify a disjunction of path-condition sets. Drops subsumed
-- conjunctions (supersets of another conjunction), merges pairs differing
-- only in a single negated comparison, and widens to unconstrained
-- (@singleton empty@) if more than 'maxWays' conjunctions remain.
eitherWay :: Set (Set Taken) -> Set (Set Taken)
eitherWay ways
    | Set.member Set.empty ways = Set.singleton Set.empty
    | Set.size ways == 1 = ways
    | otherwise = case [ (v, w) | v <- Set.toList fewest, w <- Set.toList fewest, v < w, opposite v w ] of
        (v, w) : _ -> eitherWay (Set.insert (Set.intersection v w) (Set.delete v (Set.delete w fewest)))
        [] | Set.size fewest > maxWays -> Set.singleton Set.empty
           | otherwise -> fewest
  where
    fewest = Set.filter (\w -> not (any (`Set.isProperSubsetOf` w) (Set.toList ways))) ways
    opposite v w = Set.size v == Set.size w && case (Set.toList (Set.difference v w), Set.toList (Set.difference w v)) of
        ([t], [t']) -> t' == t { tkOp = negation (tkOp t) }
        _           -> False

-- | Logical negation of a 'Comparison'.
negation :: Comparison -> Comparison
negation = \case
    Equal    -> NotEqual
    NotEqual -> Equal
    Below    -> AtLeast
    AtMost   -> Above
    Above    -> AtMost
    AtLeast  -> Below

-- | Construct a constant 'Taken' comparison.
takenConst :: Maybe Path -> Maybe (Root, [Step]) -> Comparison -> Integer -> Taken
takenConst now start op k = Taken now start op (Left k)

-- | Make a relational 'Taken' comparison with the smaller key first so
-- equivalent ones (like @a == b@ and @b == a@, or @a < b@ and @b > a@) match.
takenRel :: Maybe Path -> Maybe (Root, [Step]) -> Comparison -> Maybe Path -> Maybe (Root, [Step]) -> Taken
takenRel ln ls op rn rs
    | valueKey ln ls > valueKey rn rs = Taken rn rs (flipped op) (Right (ln, ls))
    | otherwise                       = Taken ln ls op (Right (rn, rs))

-- | Object for the struct that a function returns.
returnedStruct :: Target
returnedStruct = Frame "@"

isResult :: Path -> Bool
isResult = isResultName . pathRoot

-- | Canonical key for a single operand of a 'Taken' comparison. Prefers the
-- entry-time caller name so aliases compare equal, except for pure lookup
-- results ('askedOf'), which always use their lookup path.
valueKey :: Maybe Path -> Maybe (Root, [Step]) -> Maybe (Either Path (Root, [Step]))
valueKey now start = case (now, start) of
    (Just p, _) | isJust (askedOf p) -> Just (Left p)
    (_, Just st)                     -> Just (Right st)
    (n, Nothing)                     -> Left <$> n

data GuardKey
    = ConstKey (Either Path (Root, [Step]))
    | RelKey (Either Path (Root, [Step])) (Either Path (Root, [Step]))
    deriving (Eq, Ord)

-- | Classify a 'Taken' comparison into a canonical grouping key and a
-- @(Comparison, Integer)@ constraint (@a - b op 0@ for relational guards), or
-- @Left ok@ for a self-comparison @a op a@.
constraintOf :: Taken -> Maybe (Either Bool (GuardKey, (Comparison, Integer)))
constraintOf t = do
    kl <- valueKey (tkNow t) (tkStart t)
    case tkRhs t of
        Left k -> Just (Right (ConstKey kl, (tkOp t, k)))
        Right (rn, rs) -> do
            kr <- valueKey rn rs
            Just $ case compare kl kr of
                EQ -> Left (comparesTo (tkOp t) 0 0)
                LT -> Right (RelKey kl kr, (tkOp t, 0))
                GT -> Right (RelKey kr kl, (flipped (tkOp t), 0))

-- | Check whether a conjunction (already containing @t@) remains
-- satisfiable; only constraints on the same key as @t@ need to be checked.
possibleWith :: Taken -> Set Taken -> Bool
possibleWith t way = case constraintOf t of
    Nothing          -> True
    Just (Left b)    -> b
    Just (Right (k, _)) -> meets [ c | u <- Set.toList way, Just (Right (k', c)) <- [constraintOf u], k' == k ]

-- | Check whether at least one integer satisfies all @(Comparison, Integer)@
-- constraints on a single value (or difference).
meets :: [(Comparison, Integer)] -> Bool
meets ts = case (lows, highs) of
    (_ : _, _ : _) ->
        let lo = maximum lows
            hi = minimum highs
        in lo <= hi && (hi - lo >= fromIntegral (Set.size out) || any (`Set.notMember` out) [lo .. hi])
    _ -> True
  where
    lows = mapMaybe leastOf ts
    highs = mapMaybe mostOf ts
    out = Set.fromList [ k | (NotEqual, k) <- ts ]

-- | Get the smallest integer that a constraint allows, if there is one.
leastOf :: (Comparison, Integer) -> Maybe Integer
leastOf (op, k) = case op of
    Equal   -> Just k
    Above   -> Just (k + 1)
    AtLeast -> Just k
    _       -> Nothing

-- | Get the largest integer that a constraint allows, if there is one.
mostOf :: (Comparison, Integer) -> Maybe Integer
mostOf (op, k) = case op of
    Equal  -> Just k
    Below  -> Just (k - 1)
    AtMost -> Just k
    _      -> Nothing

-- | Convert a 'Taken' comparison to a caller-visible 'Guard' if every operand
-- has an entry-time name.
exported :: Taken -> Maybe Guard
exported t = do
    (root, steps) <- tkStart t
    rhs <- case tkRhs t of
        Left k                   -> Just (Const k)
        Right (_, Just (r2, s2)) -> Just (At r2 s2)
        Right (_, Nothing)       -> Nothing
    Just (Guard root steps (tkOp t) rhs)

-- | Settle pending reallocations whose conditional free still stands, leaving
-- targets in @kept@ alone. The new block takes over the old object name and
-- places; old pointers move to 'Older', and marks conditioned on a moved
-- result lose 'dgUnless' since we stop tracking that result. Returns 'Nothing'
-- if nothing moved, otherwise the updated facts and a pointer renamer.
settleMovesBut :: Set Target -> Facts -> Maybe (Facts, Pointer -> Pointer)
settleMovesBut _ Unreached = Nothing
settleMovesBut kept facts
    | Map.null moves = Nothing
    | otherwise = Just (settled, move)
  where
    -- Map each unsettled reallocation result to the single source object it
    -- moved.
    moves = Map.fromList
        [ (m, o)
        | (m@Made{}, srcs) <- Map.toList (fCopied facts)
        , Set.notMember m kept
        , [o] <- [Set.toList srcs], movable o
        , fmap (\d -> d { dgType = "" }) (Map.lookup o (fFreed facts)) == Just (Dangling (Just o) (Just m) False False False "" False)
        ]
    olds = Set.fromList (Map.elems moves)
    toOlder t = if Set.member t olds then Older t else t
    toMoved = deeply (\t -> Map.findWithDefault t t moves)
    move pt = renamePointer toMoved pt
        { ptTargets = Set.map (\(Place t s) -> Place (toOlder t) s) (ptTargets pt)
        , ptDangling = Set.map mark (ptDangling pt)
        }
    mark (Dangling t u told left along ty h)
        | maybe False (`Map.member` moves) u = Dangling (toOlder <$> t) Nothing told left along ty h
        | otherwise = Dangling (toOlder <$> t) u told left along ty h
    -- Places written in the new memory overwrite the corresponding places
    -- in the old.
    inNew :: PlaceMap a -> PlaceMap a
    inNew (PlaceMap m) =
        let (new, rest) = Map.partitionWithKey (\t _ -> Map.member t moves) m
        in PlaceMap (Map.unionWith Map.union (Map.mapKeysWith Map.union toMoved new) (Map.mapKeysWith (Map.unionWith const) toMoved rest))
    settled = facts
        { fPoints = pmMap move (inNew (fPoints facts))
        , fWhole = inNew (fWhole facts)
        , fFreed = Map.mapKeysWith mergeFreed (toMoved . toOlder) (Map.map (renameDangling toMoved . mark) (fFreed facts))
        , fMoved = pmMap move (inNew (fMoved facts))
        , fBehind = Map.map (Set.map (toMoved . toOlder)) (fBehind facts)
        , fCopied = Map.filter (not . Set.null) $ Map.mapWithKey Set.delete $
            Map.mapKeysWith (<>) toMoved (Map.map (Set.map toMoved) (Map.withoutKeys (fCopied facts) (Map.keysSet moves)))
        , fRelocated = Set.map toMoved (fRelocated facts) <> olds
        , fGone = Set.filter (\t -> toMoved (toOlder t) == t) (fGone facts)
        , fVia = Map.empty
        , fFrom = Map.empty
        , fLoose = Map.empty
        , fLeftAlong = Map.mapKeysWith mergeLeftAlong (toMoved . toOlder) (Map.map (renameDangling toMoved . mark) (fLeftAlong facts))
        , fPopped = Set.map (\(t, ix) -> (toMoved t, ix)) (fPopped facts)
        }

-- | Demote a batch of targets to 'Older' at once, leaving facts unchanged
-- when none of the targets appear in them.
retireAll :: [Target] -> Facts -> Facts
retireAll ts facts = fromMaybe facts (retiredIn ts facts)

-- | Like 'retireAll', returning 'Nothing' if none of the targets appear in
-- the facts.
retiredIn :: [Target] -> Facts -> Maybe Facts
retiredIn [] _ = Nothing
retiredIn ts facts
    | mentionsAny set facts = Just (renaming (\x -> if among x then older x else x) facts)
    | otherwise = Nothing
  where
    set = Set.fromList ts
    among = memberOf set

-- | Fast membership test for a 'Target' set. Pre-filters by constructor and
-- source position using 'IntSet's to avoid full recursive 'Target'
-- comparisons on misses.
memberOf :: Set Target -> Target -> Bool
memberOf set = \t -> likely t && Set.member t set
  where
    likely = \case
        Stored _ _ k -> IntSet.member k storedIds
        Given k _ _  -> IntSet.member k given
        Made k       -> IntSet.member k made
        Frame _      -> frames
        Older _      -> olders
        Within{}     -> withins
    names = Set.toList set
    storedIds = IntSet.fromList [ k | Stored _ _ k <- names ]
    given = IntSet.fromList [ k | Given k _ _ <- names ]
    made = IntSet.fromList [ k | Made k <- names ]
    frames = not (null [ () | Frame _ <- names ])
    olders = not (null [ () | Older _ <- names ])
    withins = not (null [ () | Within{} <- names ])

-- | Check whether the facts reference any target in @set@ (directly or as
-- an ancestor of a derived target) in the fields updated on retirement.
mentionsAny :: Set Target -> Facts -> Bool
mentionsAny _ Unreached = False
mentionsAny set (Facts points whole freed moved _ behind _ _ copied relocated _ gone _ _ _ leftAlong popped _ handed detached) =
    any inTarget (pmObjects points) || pmAny inPointer points
    || any inTarget (pmObjects whole)
    || any inTarget (Map.keys freed) || any inDangling freed
    || any inTarget (pmObjects moved) || pmAny inPointer moved
    || any (any inTarget) behind
    || any inTarget (Map.keys copied) || any (any inTarget) copied
    || any inTarget relocated || any inTarget gone
    || any inTarget (Map.keys leftAlong) || any inDangling leftAlong
    || any (inTarget . fst) popped || any inTarget handed
    || any (\(h, n, _) -> inTarget h || either inTarget (inTarget . placeObject) n) detached
  where
    among = memberOf set
    inTarget t = among t || case t of
        Stored u _ _ -> inTarget u
        Within _ _ u -> inTarget u
        Older u      -> inTarget u
        _            -> False
    inPlace = inTarget . placeObject
    inPointer pt = any inPlace (ptTargets pt) || any inDangling (ptDangling pt)
    inDangling (Dangling t u _ _ _ _ _) = any inTarget t || any inTarget u

-- | Rename targets throughout 'Facts', including inside ancestor chains of
-- derived targets.
renaming :: (Target -> Target) -> Facts -> Facts
renaming _ Unreached = Unreached
renaming rename (Facts points whole freed moved same behind guards stale copied relocated absent gone via from loose leftAlong popped results handed detached) = Facts
    { fPoints = if pmNull points then points
        else if null renamedPoints then pmMap (renamePointer deep) points
        else pmMapObjects deep (<>) (renamePointer deep) points
    , fWhole = if pmNull whole || not (any (\t -> let !t' = deep t in t' /= t) (pmObjects whole))
        then whole
        else pmMapObjects deep (<>) id whole
    , fFreed = if Map.null freed then freed else Map.map (renameDangling deep) (Map.mapKeysWith mergeFreed deep freed)
    , fMoved = if pmNull moved then moved
        else if any (\t -> let !t' = deep t in t' /= t) (pmObjects moved)
        then pmMapObjects deep (<>) (renamePointer deep) moved
        else pmMap (renamePointer deep) moved
    , fSame = same
    , fBehind = if Map.null behind then behind else Map.map (Set.map deep) behind
    , fGuards = guards
    , fStale = stale
    -- Drop self-references produced when a copy and its source collapse to
    -- the same 'Older' name.
    , fCopied = if Map.null copied then copied else Map.filter (not . Set.null) (Map.mapWithKey Set.delete (Map.mapKeysWith (<>) deep (Map.map (Set.map deep) copied)))
    , fRelocated = if Set.null relocated then relocated else Set.map deep relocated
    -- Drop renamed targets: other objects sharing the new name may exist.
    , fAbsent = if Set.null absent then absent else Set.filter (\o -> deep o == o) absent
    -- Drop renamed targets: other objects sharing the new name may be live.
    , fGone = if Set.null gone then gone else Set.filter (\o -> deep o == o) gone
    -- Keep only places whose name didn't change or merge, and marks that don't
    -- collide with an existing mark.
    , fVia = if Map.null via then via else Map.filter (not . Map.null) (Map.map (Map.filter (not . Set.null) . Map.mapMaybeWithKey renamedMarks) via)
    , fFrom = from
    , fLoose = if Map.null loose then loose
        else Map.mapMaybe (\(f, ls, q) ->
            let ls' = Set.filter (\o -> deep o == o) ls
            in if Set.null ls' then Nothing else Just (f, ls', q)) loose
    , fLeftAlong = if Map.null leftAlong then leftAlong else Map.map (renameDangling deep) (Map.mapKeysWith mergeLeftAlong deep leftAlong)
    , fPopped = if Set.null popped then popped else Set.map (\(t, ix) -> (deep t, ix)) popped
    , fResults = results
    -- Drop renamed targets, as for 'fAbsent'.
    , fHanded = if Set.null handed then handed else Set.filter (\o -> deep o == o) handed
    , fDetached = if Set.null detached then detached else Set.filter (\case { (h, Left n, _) -> deep h == h && deep n == n; (h, Right (Place t _), _) -> deep h == h && deep t == t }) detached
    }
  where
    deep = deeply rename
    renamedPoints = [ (t, t') | t <- pmObjects points, let !t' = deep t, t' /= t ]
    merged = Set.fromList
        [ mkPlace t' sk
        | (t, t') <- renamedPoints
        , sk <- Map.keys (pmInObject t points)
        ]
    renamedMarks pl ds
        | renamePlace deep pl /= pl || Set.member pl merged = Nothing
        | otherwise =
            let had = maybe Set.empty ptDangling (pmLookup pl points)
            in Just (Set.fromList [ d' | d <- Set.toList ds, let d' = renameDangling deep d, d' == d || Set.notMember d' had ])

-- | Apply a target renaming bottom-up to a target and all its ancestor
-- targets.
deeply :: (Target -> Target) -> Target -> Target
deeply rename = go
  where
    go orig = case orig of
        Stored t s k  -> let !t' = go t in rename (if ptrEq t' t then orig else Stored t' s k)
        Within ty s t -> let !t' = go t in rename (if ptrEq t' t then orig else Within ty s t')
        Older t       -> let !t' = go t in rename (if ptrEq t' t then orig else older t')
        t             -> rename t

renamePlace :: (Target -> Target) -> Place -> Place
renamePlace rename pl@(Place t s) =
    let !t' = rename t
    in if ptrEq t' t then pl else Place t' s

renameSet :: Ord a => (a -> a) -> Set a -> Set a
renameSet f s
    | Set.null s = s
    | all (\x -> let !x' = f x in ptrEq x' x) (Set.toList s) = s
    | otherwise = Set.map f s

renamePointer :: (Target -> Target) -> Pointer -> Pointer
renamePointer rename pt@(Pointer ts ds _ _) =
    let !ts' = renameSet (renamePlace rename) ts
        !ds' = renameSet (renameDangling rename) ds
    in if ptrEq ts' ts && ptrEq ds' ds
       then pt
       else pt { ptTargets = ts', ptDangling = ds' }

renameDangling :: (Target -> Target) -> Dangling -> Dangling
renameDangling rename d@(Dangling t u told left along ty h) =
    let t' = rename <$> t
        u' = rename <$> u
    in if t' == t && u' == u then d else Dangling t' u' told left along ty h

joinFacts :: Ctx Text -> Facts -> Facts -> Facts
joinFacts _ Unreached b = b
joinFacts _ a Unreached = a
joinFacts _ a b
    | ptrEq a b = a
joinFacts ctx a b
    | Just (a', _) <- settleMovesBut (pending b) a = joinFacts ctx a' b
    | Just (b', _) <- settleMovesBut (pending a) b = joinFacts ctx a b'
  where
    -- Reallocation targets known to a path. Moves present on both paths
    -- remain unsettled because neither path has tested the result yet (e.g.
    -- when joining callee exit paths right after a call).
    pending = \case
        Unreached -> Set.empty
        fs        -> Map.keysSet (fCopied fs)
joinFacts ctx a b = Facts
    { fPoints = joinPoints (withUntouched a) (withUntouched b)
    , fWhole = joinWhole (fWhole a) (fWhole b)
    , fFreed = if ptrEq (fFreed a) (fFreed b) then fFreed a else Map.unionWith mergeFreed (fFreed a) (fFreed b)
    , fMoved = if ptrEq (fMoved a) (fMoved b) then fMoved a else pmUnionWith (<>) (fMoved a) (fMoved b)
    , fSame = if ptrEq (fSame a) (fSame b) then fSame a else Map.intersectionWith Set.intersection (fSame a) (fSame b)
    -- Keep targets that are behind the cursor on every path that freed them.
    , fBehind = if Map.null (fBehind a) && Map.null (fBehind b) then Map.empty
        else if ptrEq (fBehind a) (fBehind b) then fBehind a
        else Map.filter (not . Set.null) $ Map.fromList
        [ (k, Set.filter (\t -> behind a k t && behind b k t) (Map.findWithDefault Set.empty k (fBehind a) <> Map.findWithDefault Set.empty k (fBehind b)))
        | k <- Map.keys (fBehind a <> fBehind b) ]
    , fGuards = eitherWay (fGuards a <> fGuards b)
    , fStale = if ptrEq (fStale a) (fStale b) then fStale a else fStale a <> fStale b
    , fCopied = if ptrEq (fCopied a) (fCopied b) then fCopied a else Map.unionWith (<>) (fCopied a) (fCopied b)
    , fRelocated = if ptrEq (fRelocated a) (fRelocated b) then fRelocated a else fRelocated a <> fRelocated b
    , fAbsent = if ptrEq (fAbsent a) (fAbsent b) then fAbsent a else Set.intersection (fAbsent a) (fAbsent b)
    , fGone = if ptrEq (fGone a) (fGone b) then fGone a else eitherAbsent (fGone a) (fGone b)
    -- Keep a cursor-attributed mark only if each path either attributes it
    -- to the same cursor or does not have that mark at the place.
    , fVia = if Map.null (fVia a) && Map.null (fVia b) then Map.empty
        else if ptrEq (fVia a) (fVia b) then fVia a
        else Map.filter (not . Map.null) $ Map.fromList
        [ (k, Map.filter (not . Set.null) $ Map.fromList
            [ (pl, Set.filter (\d -> viaOn a k pl d && viaOn b k pl d) (at a k pl <> at b k pl))
            | pl <- Map.keys (Map.findWithDefault Map.empty k (fVia a) <> Map.findWithDefault Map.empty k (fVia b)) ])
        | k <- Map.keys (fVia a <> fVia b) ]
    , fFrom = if Map.null (fFrom a) || Map.null (fFrom b) then Map.empty
        else Map.mapMaybe id $ Map.intersectionWith
            (\(hs, f) (hs', f') ->
                let both = Set.intersection hs hs'
                in if f == f' && not (Set.null both) then Just (both, f) else Nothing)
            (fFrom a) (fFrom b)
    -- Keep a target as loose under @v@ only if each path either marks it
    -- loose or does not have @v@ pointing to it.
    , fLoose = if Map.null (fLoose a) && Map.null (fLoose b) then Map.empty
        else if ptrEq (fLoose a) (fLoose b) then fLoose a
        else Map.mapMaybe id $ Map.fromList
        [ (v, case (Map.lookup v (fLoose a), Map.lookup v (fLoose b)) of
            (Just (f, la, q), Just (f', lb, _)) | f == f' -> looseIn q f la lb
            (Just (f, la, q), Nothing) -> looseIn q f la Set.empty
            (Nothing, Just (f, lb, q)) -> looseIn q f Set.empty lb
            _ -> Nothing)
        | v <- Map.keys (fLoose a <> fLoose b) ]
    , fLeftAlong = if ptrEq (fLeftAlong a) (fLeftAlong b) then fLeftAlong a else Map.unionWith mergeLeftAlong (fLeftAlong a) (fLeftAlong b)
    , fPopped = if Set.null (fPopped a) && Set.null (fPopped b) then Set.empty
        else if ptrEq (fPopped a) (fPopped b) then fPopped a
        else
        let poppedIn fs@Facts{} = Set.fromList
                [ (h, ix)
                | pt <- pmElems (fPoints fs) ++ pmElems (fMoved fs)
                , Stored h (ix : _) _ <- Set.toList (objectsOf pt)
                , isPopStep ix
                ]
            poppedIn Unreached = Set.empty
            inA = poppedIn a
            inB = poppedIn b
            keep other@Facts{} seen p = Set.member p (fPopped other) || (isPopStep (snd p) && Set.notMember p seen)
            keep Unreached _ _ = False
        in Set.filter (keep b inB) (fPopped a) <> Set.filter (keep a inA) (fPopped b)
    , fResults = if ptrEq (fResults a) (fResults b) then fResults a else fResults a <> fResults b
    , fHanded = if ptrEq (fHanded a) (fHanded b) then fHanded a else eitherAbsent (fHanded a) (fHanded b)
    , fDetached = if ptrEq (fDetached a) (fDetached b) then fDetached a else Set.intersection (fDetached a) (fDetached b)
    }
  where
    joinPoints pa@(PlaceMap ma) (PlaceMap mb)
        | ptrEq ma mb = pa
        | otherwise = PlaceMap $ Merge.merge
            (Merge.mapMissing (\t m -> if absentObj b t then m else Map.mapWithKey (\sk x -> x <> defaultAt ctx b (mkPlace t sk)) m))
            (Merge.mapMissing (\t m -> if absentObj a t then m else Map.mapWithKey (\sk y -> y <> defaultAt ctx a (mkPlace t sk)) m))
            (Merge.zipWithMatched (\t m1 m2 ->
                if absentObj b t then m1
                else if absentObj a t then m2
                else if ptrEq m1 m2 then m1
                else Merge.merge
                    (Merge.mapMissing (\sk x -> x <> defaultAt ctx b (mkPlace t sk)))
                    (Merge.mapMissing (\sk y -> y <> defaultAt ctx a (mkPlace t sk)))
                    (Merge.zipWithMatched (const (<>)))
                    m1 m2))
            ma mb
    joinWhole wa@(PlaceMap ma) (PlaceMap mb)
        | ptrEq ma mb = wa
        | otherwise = PlaceMap $ Merge.merge
            (Merge.mapMissing (\t m -> Map.mapWithKey (\sk x -> x <> wholeAt b (mkPlace t sk)) m))
            (Merge.mapMissing (\t m -> Map.mapWithKey (\sk y -> y <> wholeAt a (mkPlace t sk)) m))
            (Merge.zipWithMatched (\t m1 m2 ->
                if ptrEq m1 m2 then m1
                else Merge.merge
                    (Merge.mapMissing (\sk x -> x <> wholeAt b (mkPlace t sk)))
                    (Merge.mapMissing (\sk y -> y <> wholeAt a (mkPlace t sk)))
                    (Merge.zipWithMatched (const (<>)))
                    m1 m2))
            ma mb
    -- If an object isn't there on one of the paths, we only need the other one.
    eitherAbsent sa sb
        | Set.null sa && Set.null sb = Set.empty
        | otherwise = Set.filter (\o -> (Set.member o sa || absentAt a o) && (Set.member o sb || absentAt b o)) (sa <> sb)
    looseIn q f la lb =
        let pointed fs = Set.unions [ objectsOf (valueAt ctx fs pl) | (pl, _) <- placesOf ctx fs q ]
            ta = pointed a
            tb = pointed b
            ls = Set.filter (\t -> (Set.member t la || Set.notMember t ta) && (Set.member t lb || Set.notMember t tb)) (la <> lb)
        in if Set.null ls then Nothing else Just (f, ls, q)
    at fs@Facts{} k pl = Map.findWithDefault Set.empty pl (Map.findWithDefault Map.empty k (fVia fs))
    at Unreached _ _ = Set.empty
    viaOn fs@Facts{} k pl d = Set.member d (at fs k pl) || case pmLookup pl (fPoints fs) of
        Just pt -> Set.notMember d (ptDangling pt)
        -- If @pl@ has no explicit entry on path @fs@, it lacks mark @d@ iff
        -- @dgFreed d@ is known and was not freed on @fs@.
        Nothing -> maybe False (`Map.notMember` fFreed fs) (dgFreed d)
    viaOn Unreached _ _ _ = False
    behind fs@Facts{} k t = Set.member t (Map.findWithDefault Set.empty k (fBehind fs)) || Map.notMember t (fFreed fs)
    behind Unreached _ _ = False
    -- If an object is absent (null) or unconditionally freed on one path, use
    -- the value from the other path.
    absentObj fs@Facts{} o = Set.member o (fGone fs) || not (Set.null (fAbsent fs)) && gone o
      where
        gone t = Set.member t (fAbsent fs) || case t of
            Stored u _ _ -> gone u
            Within _ _ u -> gone u
            _            -> False
    absentObj Unreached _ = False
    -- Add default values for untouched entry places when only one path freed
    -- the target, so both paths stay intact after unioning 'fFreed'.
    withUntouched fs@Facts{}
        | null freedOnOne = fPoints fs
        | otherwise = pmUnion (fPoints fs) (pmFromList [ (pl, defaultAt ctx fs pl) | pl <- freedOnOne ])
    withUntouched Unreached = pmEmpty
    freedOnOne
        | ptrEq (fFreed a) (fFreed b) = []
        | Map.null (fFreed a) && Map.null (fFreed b) = []
        | otherwise =
            let diff = Merge.merge
                    (Merge.mapMissing (\_ _ -> ()))
                    (Merge.mapMissing (\_ _ -> ()))
                    (Merge.zipWithMaybeMatched (\_ x y -> if x == y then Nothing else Just ()))
                    (fFreed a) (fFreed b)
            in nubOrd
                [ pl
                | Stored t s _ <- Map.keys diff
                , not (case s of { ix : _ -> isPopStep ix || Set.member (t, ix) (fPopped a) || Set.member (t, ix) (fPopped b); [] -> False })
                , let pl = Place t s
                , pmNotMember pl (fPoints a), pmNotMember pl (fPoints b)
                ]

-- | Prune places belonging to unreachable objects. Skips the reachability
-- walk when no non-frame place carries a dangling mark, since only dangling
-- marks in dead objects affect joins.
letGo :: Ctx Text -> Facts -> Facts
letGo _ Unreached = Unreached
letGo ctx facts
    | not marked = facts
    | otherwise = facts
        { fPoints = kept (fPoints facts)
        , fWhole = kept (fWhole facts)
        , fMoved = kept (fMoved facts)
        , fLeftAlong = Map.filterWithKey (\t _ -> Set.member t held) (fLeftAlong facts)
        , fPopped = Set.filter (\(t, _) -> Set.member t held) (fPopped facts)
        }
  where
    marked = anyMarked (fPoints facts) || anyMarked (fMoved facts) || not (Map.null (fLeftAlong facts))
    anyMarked (PlaceMap m) = Map.foldrWithKey (\o inner ok -> (not (isFrame o) && any (not . Set.null . ptDangling) inner) || ok) False m
    isFrame = \case
        Frame _ -> True
        _ -> False
    held = heldObjects ctx facts
    kept :: PlaceMap a -> PlaceMap a
    kept = pmFilterObjects (`Set.member` held)

-- | Compute the set of objects in 'Facts' that are still reachable from
-- variable/global frames or live caller-nameable roots, following pointers
-- in 'fPoints', 'fMoved', 'fCopied', and unwritten default places (at the
-- current 'wholeAt' version), as well as any 'Within' children.
heldObjects :: Ctx Text -> Facts -> Set Target
heldObjects _ Unreached = Set.empty
heldObjects ctx facts = go Set.empty roots
  where
    names = lineages (pmObjects (fPoints facts) ++ pmObjects (fWhole facts) ++ pmObjects (fMoved facts) ++ Map.keys (fLeftAlong facts))
    beyond = Map.fromListWith (++) [ (h, [t]) | t <- Set.toList names, Just h <- [holderOf t] ]
    -- Reallocated copies preserve source object liveness.
    pointed = Map.unionWith (<>) (fCopied facts) $ Map.fromListWith (<>)
        [ (t, foldMap objectsOf inner)
        | m <- [pmByObject (fPoints facts), pmByObject (fMoved facts)]
        , (t, inner) <- Map.toList m ]
    roots = filter root (Set.toList names)
    root = \case
        Frame _ -> True
        t -> isJust (fromRootRaw callerStep ctx t) && not (goneAt facts t)
    go seen [] = seen
    go seen (t : rest)
        | Set.member t seen = go seen rest
        | otherwise = go (Set.insert t seen) $
            Set.toList (Map.findWithDefault Set.empty t pointed)
            ++ filter (byDefault t) (Map.findWithDefault [] t beyond)
            ++ rest
    byDefault h = \case
        Stored _ s k -> pmNotMember (Place h s) (fPoints facts) && Set.member k (wholeAt facts (Place h s))
        Within{} -> True
        _ -> False

-- | Collect all objects mentioned in 'Facts' along with their enclosing
-- ancestor objects.
namesIn :: Facts -> Set Target
namesIn Unreached = Set.empty
namesIn facts = lineages $
    pmObjects (fPoints facts) ++ pmObjects (fWhole facts) ++ pmObjects (fMoved facts)
    ++ [ placeObject pl | pt <- pmElems (fPoints facts) ++ pmElems (fMoved facts), pl <- Set.toList (ptTargets pt) ]
    ++ Map.keys (fFreed facts)
    ++ Map.keys (fLeftAlong facts)
    ++ map fst (Set.toList (fPopped facts))
    ++ concatMap (\(t, os) -> t : Set.toList os) (Map.toList (fCopied facts))

-- | Close a list of targets under 'holderOf' to include all ancestor
-- objects.
lineages :: [Target] -> Set Target
lineages = foldr lineage Set.empty
  where
    lineage t seen
        | Set.member t seen = seen
        | otherwise = maybe id lineage (holderOf t) (Set.insert t seen)

-- | Return the immediate enclosing object for this target.
holderOf :: Target -> Maybe Target
holderOf = \case
    Stored t _ _ -> Just t
    Within _ _ t -> Just t
    Older t -> holderOf t
    _ -> Nothing

isTakenStep :: Step -> Bool
isTakenStep = \case
    Index v True -> "#take" `T.isPrefixOf` v
    _            -> False

isPopStep :: Step -> Bool
isPopStep = \case
    Index v True -> "#pop" `T.isPrefixOf` v
    _            -> False

-- | Leave out the constants added to indices, which nothing can change.
withoutOffsets :: Path -> Path
withoutOffsets p = p { pathSteps = map plain (pathSteps p) }
  where
    plain st@IndexAt{} = maybe st (IndexAt . withoutOffsets . fst) (offsetOf st)
    plain st           = st

-- | Check whether cursor key @k0@ (stripping any leading @"~"@ from
-- 'passed') matches @name@, a field/index beneath it, or an element indexed
-- by it.
nameThrough :: Text -> Text -> Bool
nameThrough name k0 = case T.stripPrefix name k of
    Just rest | T.null rest || T.isPrefixOf "->" rest || T.isPrefixOf "." rest || T.isPrefixOf "[" rest -> True
    _ -> containsIndex k
  where
    k = fromMaybe k0 (T.stripPrefix "~" k0)
    containsIndex s = case T.breakOn "[" s of
        (_, rest)
            | T.null rest -> False
            | Just after <- T.stripPrefix name (T.drop 1 rest)
            , T.isPrefixOf "]" after -> True
            | otherwise -> containsIndex (T.drop 1 rest)

-- | Drop cursor-ordering relationships ('ptAhead', 'fVia', 'fFrom',
-- 'fLoose') affected by modifications to @names@. Also drops 'fBehind'
-- entries unless @onward@ is 'True' (the cursor only advanced forward).
unrelate :: Bool -> [Text] -> Facts -> Facts
unrelate onward names = unrelateBut onward names (const False)

-- | Like 'unrelate', taking a predicate @freed@ identifying changed paths
-- inside objects freed for good. Writes to link fields inside freed nodes
-- are ignored so they do not invalidate 'fFrom' or 'fLoose' for live list
-- links.
unrelateBut :: Bool -> [Text] -> (Text -> Bool) -> Facts -> Facts
unrelateBut _ _ _ Unreached = Unreached
unrelateBut _ [] _ facts = facts
unrelateBut onward names freed facts = facts
    { fPoints = pmMap (\pt -> if Set.null (ptAhead pt) then pt else pt { ptAhead = Set.filter keep (ptAhead pt) }) (fPoints facts)
    , fBehind = if onward || Map.null (fBehind facts) then fBehind facts else Map.filterWithKey (\k _ -> keep k) (fBehind facts)
    , fVia = if Map.null (fVia facts) then fVia facts else Map.filterWithKey (\k _ -> keep k) (fVia facts)
    , fFrom = if Map.null (fFrom facts) then fFrom facts else Map.mapMaybeWithKey (\k (hs, f) -> let hs' = Set.filter keep hs in if keep k && f `notElem` links && not (Set.null hs') then Just (hs', f) else Nothing) (fFrom facts)
    , fLoose = if Map.null (fLoose facts) then fLoose facts else Map.filterWithKey (\k (f, _, _) -> keep k && f `notElem` links) (fLoose facts)
    }
  where
    keep k = not (any (`nameThrough` k) names)
    -- Trailing field names of modified places in live objects.
    links = [ f | n <- names, not (freed n), let f = T.takeWhileEnd (\c -> c == '_' || isAlphaNum c) n, f /= n ]

-- | Replace a bound callback parameter in a callee expression with its concrete
-- target function for 'callEffects'.
substCallee :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
substCallee ctx fe = case fe of
    Fix (VarExpr (L pos _ v)) | Just g <- Map.lookup v (cxBound ctx) -> Fix (VarExpr (L pos C.IdVar g))
    _ -> fe

-- | Drop any weak-target detached-place entry for @pl@ when @pl@ is modified.
dropDetachedPlace :: Place -> Set (Target, Either Target Place, a) -> Set (Target, Either Target Place, a)
dropDetachedPlace pl ds
    | Set.null ds = ds
    | otherwise = Set.filter (\case { (_, Right pl', _) -> pl' /= pl; _ -> True }) ds

-- | Record that a place may have been modified at @pos@ to hold an unknown
-- object ('changedName'). Retains prior targets and dangling marks unless
-- the enclosing object is already freed for good. Callers must retire prior
-- objects at @changedName ctx pos pl@ first (see 'changePlaces').
changePlace :: Ctx Text -> Int -> Place -> Facts -> Facts
changePlace _ _ _ Unreached = Unreached
changePlace ctx pos pl@(Place t _) facts =
    facts
        { fPoints = pmInsert pl (pointingTo (Set.insert (Place (changedName ctx pos pl) []) kept)) { ptDangling = left } (fPoints facts)
        , fDetached = dropDetachedPlace pl (fDetached facts)
        }
  where
    old = ownValueAt ctx facts pl
    (kept, left)
        | goneAt facts t = (Set.empty, Set.empty)
        | otherwise = (ptTargets old, ptDangling old)

-- | Target name for the unknown object stored in @pl@ after a modification
-- at @pos@.
changedName :: Ctx Text -> Int -> Place -> Target
changedName ctx pos (Place t s) = storedAt ctx t s pos

-- | Retire prior targets for @pls@ at @pos@ and apply 'changePlace' to
-- each.
changePlaces :: Ctx Text -> Int -> [Place] -> Facts -> Facts
changePlaces ctx pos pls facts = List.foldl' (flip (changePlace ctx pos)) (retireAll (map (changedName ctx pos) pls) facts) pls

-- | Overwrite a whole place (e.g. a struct assignment or zeroing) at @pos@,
-- retiring prior objects from @pos@ under that prefix, clearing nested
-- 'fPoints'/'fWhole' entries, and recording @pos@ in 'fWhole'.
changeWhole :: Int -> Place -> Facts -> Facts
changeWhole pos (Place t s) facts = case renaming retired facts of
    Unreached -> Unreached
    facts' -> facts'
        { fPoints = deleteUnder (fPoints facts')
        , fWhole = pmInsert (Place t s) (Set.singleton pos) (deleteUnder (fWhole facts'))
        , fDetached = if Set.null (fDetached facts') then fDetached facts' else Set.filter (\case { (_, Right (Place t' s'), _) -> t' /= t || not (withinElement s s'); _ -> True }) (fDetached facts')
        }
  where
    deleteUnder = pmAdjustObject (Map.filterWithKey (\sk _ -> not (withinElement s (stepKeySteps sk)))) t
    retired = \case
        x@(Stored t' s' k) | t' == t, withinElement s s', k == pos -> older x
        x -> x

-- | Assign a struct value as a whole at @pos@ from @srcs@ into @dsts@,
-- copying direct (non-dereferenced) pointer fields from @srcs@. If @srcs@
-- is empty, destination pointer fields remain unknown (after 'changeWhole'
-- for a single strong target).
copyWhole :: Ctx Text -> Int -> Maybe CType -> [Place] -> [Place] -> Facts -> Facts
copyWhole _ _ _ _ _ Unreached = Unreached
copyWhole ctx pos ty dsts srcs facts = List.foldl' copy (if one then List.foldl' (flip (changeWhole pos)) facts dsts else facts) (if null srcs then [] else dsts)
  where
    -- Strong update only when writing a single concrete target; otherwise
    -- merge with prior values.
    one = case dsts of
        [pl] -> strongPlace pl
        _    -> False
    -- Relative steps to direct pointer fields of @ty@, plus any sub-places
    -- explicitly recorded in @srcs@.
    rels = nubOrd $ maybe [] (pointerSteps (cxEnv ctx) . resolveType (cxEnv ctx)) ty
        ++ [ drop (length sb) s' | Facts{} <- [facts], Place tb sb <- srcs, sk <- Map.keys (pmInObject tb (fPoints facts)), let s' = stepKeySteps sk, sb `isPrefixOf` s', s' /= sb ]
    copy fs (Place t s) = List.foldl' (\fs' rel -> put fs' (Place t (s ++ rel)) (given rel)) fs rels
    given rel = mconcat [ valueAt ctx facts q | Place tb sb <- srcs, q <- eachElement facts (Place tb (sb ++ rel)) ]
    put Unreached _ _ = Unreached
    put fs pl v = alsoIn ctx pl v fs { fPoints = pmInsert pl (if one then v else v <> valueNow ctx fs Set.empty pl) (fPoints fs), fDetached = dropDetachedPlace pl (fDetached fs) }

-- | Resolve the source places of a struct-valued expression; returns @[]@
-- for zero-valued expressions (including zero-only globals).
structPlaces :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [Place]
structPlaces ctx facts e
    | zeroIn (cxZeros ctx) e = []
    | otherwise = map fst (lvalues ctx facts (stripped e))

-- | Relative step sequences to every direct pointer field inside a value of
-- type @ty@ (stopping at pointers, using wildcard @"*"@ for inline arrays).
pointerSteps :: Env -> CType -> [[Step]]
pointerSteps env = go
  where
    go ty
        | not (null (ctDims ty)) = map (Index "*" False :) (go ty { ctDims = drop 1 (ctDims ty) })
        | ctPointers ty > 0 = [[]]
        | otherwise =
            [ Field f : rest
            | (f, fty) <- maybe [] Map.toList (Map.lookup (ctName ty) (envStructs env))
            , rest <- go (resolveType env fty)
            ]

-- | Check whether a target is not an 'Older' or 'Within' summary (allowing
-- strong updates on places inside it).
strongTarget :: Target -> Bool
strongTarget = \case
    Older{}  -> False
    Within{} -> False
    _        -> True

-- | Check whether a 'Place' denotes a single concrete element (concrete target
-- object and no wildcard array index).
strongPlace :: Place -> Bool
strongPlace (Place t s) = strongTarget t && all (not . isAnyIndex) s

-- | Retire places and targets indexed by @v@ into 'fMoved' (when @v@ is in
-- 'cxIndices') before @v@ takes a new value, narrowing pointers into those
-- elements back to the enclosing array. @onward@ has @v@ if that's only a step.
retireIndexVar :: Ctx Text -> Set Text -> Text -> Facts -> Facts
retireIndexVar _ _ _ Unreached = Unreached
retireIndexVar ctx onward v facts
    | Set.notMember v (cxIndices ctx) = facts
    | otherwise = case renaming rename facts of
        Unreached -> Unreached
        facts'@Facts{} -> facts'
            { fPoints = pmMap movePointer (pmFilterWithKey (\(Place _ s) _ -> not (mentions s)) (fPoints facts'))
            , fWhole = pmFilterWithKey (\(Place _ s) _ -> not (mentions s)) (fWhole facts')
            , fMoved = pmUnionWith (<>) (if movesOn then fMoved facts' else pmFromListWith (<>) [ (restarted pl, pt) | (pl, pt) <- pmToList (fMoved facts') ]) (pmFromListWith (<>) left)
            , fPopped = Set.filter (\(_, ix) -> not (mentions [ix])) (fPopped facts')
            , fDetached = if Set.null (fDetached facts') then fDetached facts' else Set.filter (\case { (_, Right (Place _ s), _) -> not (mentions s); _ -> True }) (fDetached facts')
            }
  where
    movesOn = Set.member v onward
    past (Place t s) = Place t (map (\st -> if movesOn && st == Index v True then pastIndex v else anyElement st) s)
    restarted (Place t s) = Place t (map (\st -> if st == pastIndex v then wildIndex else st) s)
    mentions = any (indexedBy v)
    rename = passedBy onward (indexedBy v)
    cut (Place o s) = Place o (takeWhile (not . indexedBy v) s)
    movePointer pt = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
    left =
        [ (past pl, renamePointer (deeply rename) pt)
        | (pl@(Place _ s), pt) <- pmToList (fPoints facts), mentions s, not (Set.null (ptTargets pt) && Set.null (ptDangling pt)) ]
        ++ [ (past (Place t s), renamePointer (deeply rename) (Pointer (Set.singleton (Place o [])) (maybe Set.empty Set.singleton (Map.lookup o (fFreed facts))) Set.empty False))
           | o@(Stored t s k) <- Set.toList (namesIn facts), mentions s
           , pmNotMember (Place t s) (fPoints facts), Set.member k (wholeAt facts (Place t s)) ]

-- | Check whether a step is an index that depends on a variable.
indexedBy :: Text -> Step -> Bool
indexedBy v = \case
    Index i True -> i == v
    IndexAt q    -> v `elem` pathVars q
    _            -> False

assignVarWith :: Bool -> Ctx Text -> Text -> Maybe Text -> Pointer -> Facts -> Facts
assignVarWith retireIdx ctx v source value facts = case unrelate onward [v] moved of
    Unreached -> Unreached
    facts'
        | isPointerVar -> copied facts' { fPoints = pmInsert (Place (Frame v) []) (unahead (movePointer value)) (fPoints facts'), fDetached = dropDetachedPlace (Place (Frame v) []) (fDetached facts') }
        | otherwise -> copied facts'
  where
    same = case facts of
        Facts{}   -> Map.findWithDefault Set.empty v (fSame facts)
        Unreached -> Set.empty
    -- True when @v@ advances to a pointer known to be ahead of @v@ or one
    -- of its copies.
    onward = not (Set.disjoint (ptAhead value) (Set.insert v same))
    unahead pt = pt { ptAhead = Set.filter (not . nameThrough v) (ptAhead pt) }
    copied Unreached = Unreached
    copied fs@Facts{} =
        let others = Map.map (Set.delete v) (Map.delete v (fSame fs))
            group = case source of
                Just x | x /= v -> Set.insert x (Map.findWithDefault Set.empty x others)
                _ -> Set.empty
        in fs
            { fSame = Map.insert v group (List.foldl' (\m u -> Map.insertWith (<>) u (Set.singleton v) m) others (Set.toList group))
            , fBehind = List.foldl' (\m (k, ts) -> Map.insertWith (<>) k ts m) (fBehind fs)
                [ (k', ts) | Just x <- [source], x /= v, (k, ts) <- Map.toList (fBehind fs), Just k' <- [behindCopy x k] ]
            }
    -- Copies inherit objects freed behind @source@ so they retain them
    -- after @source@ advances.
    behindCopy x k
        | k == x = Just v
        | Just rest <- T.stripPrefix (passed x) k, not (T.null rest), not (isAlphaNum (T.head rest)), T.head rest /= '_' = Just (passed v <> rest)
        | otherwise = Nothing
    isPointerVar = maybe False (\t -> let t' = resolveType (cxEnv ctx) t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v (cxTypes ctx))
    isIndex = retireIdx && Set.member v (cxIndices ctx)
    rename = passedBy Set.empty (indexedBy v)
    cut (Place o s) = Place o (takeWhile (not . indexedBy v) s)
    movePointer pt
        | isIndex = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
        | otherwise = pt
    moved
        | not isIndex = facts
        | otherwise = retireIndexVar ctx Set.empty v facts

-- | Pointer places (with path names) that a call may modify. A place qualifies
-- if the footprint overlaps callee write effects and pointer arguments or
-- globals can access the enclosing object.
changedBy :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> [(Place, Text)]
changedBy ctx f args facts
    | effects == mempty = []
    | otherwise = nubOrd $
        [ (pl, pathName p)
        | (p, foot) <- cxPlaces ctx
        , changes foot
        , (pl, ty) <- placesOf ctx facts p
        , holdsPointer ty
        , reachable (placeObject pl)
        ] ++
        [ (pl, "")
        | (x, foot) <- cxUnnamed ctx
        , changes foot
        , (pl, _) <- lvalues ctx facts x
        , reachable (placeObject pl)
        ]
  where
    reachable t = any (`Set.member` given) (ledFrom t) || global t
    given = reachedFrom facts starts
    starts = Set.unions [ objectsOf (valueOf ctx facts a) | a <- args, isPointer ctx a ]
    global = \case
        Frame v      -> Map.member v (envGlobals (cxEnv ctx))
        Stored t _ _ -> global t
        Within _ _ t -> global t
        Older t      -> global t
        Made _       -> False
        Given{}      -> False
    effects = callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args
    changes = mayChange (cxEffects ctx) effects
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Compute targets reachable from a starting set via pointers in 'fPoints'
-- and 'fCopied' (including pointers stored inside objects reachable by name
-- via 'ledFrom'). Partially applying @facts@ precomputes the adjacency map
-- so repeated queries share the work.
reachedFrom :: Facts -> Set Target -> Set Target
reachedFrom Unreached = id
reachedFrom facts = \ts0 -> go ts0 (Set.toList ts0)
  where
    -- Map an object and 'ledFrom' ancestors to targets referenced from
    -- 'fPoints'.
    inside = Map.fromListWith (<>)
        [ (h, os)
        | m <- [pmByObject (fPoints facts), pmByObject (fMoved facts)]
        , (t, inner) <- Map.toList m
        , let os = foldMap objectsOf inner
        , not (Set.null os)
        , h <- ledFrom t ]
    go seen [] = seen
    go seen (t : rest) =
        let next = Set.difference (Map.findWithDefault Set.empty t inside <> Map.findWithDefault Set.empty t (fCopied facts)) seen
        in go (seen <> next) (Set.toList next ++ rest)

-- | Add a stored pointer to the other elements with a known value that the
-- written place may be.
alsoIn :: Ctx Text -> Place -> Pointer -> Facts -> Facts
alsoIn _ _ _ Unreached = Unreached
alsoIn ctx pl@(Place t s) value facts
    | null (wildPlaces pl) || Map.null others = facts
    | otherwise = facts
        { fPoints = pmAdjustObject (Map.union (Map.map (<> value) others)) t (fPoints facts)
        , fDetached = if Set.null (fDetached facts) then fDetached facts else Set.filter (\case { (_, Right (Place t' s'), _) -> t' /= t || Map.notMember (mkStepKey s') others; _ -> True }) (fDetached facts)
        }
  where
    others = Map.filterWithKey (\sk _ -> let s' = stepKeySteps sk in s' /= s && not (any isAnyIndex s') && maySame s s' && not (apartSteps ctx facts s s')) (pmInObject t (fPoints facts))

-- | Record a pointer store through @lhs@. Performs a strong update when
-- @lhs@ resolves to a single place in a concrete object, a weak update when
-- it resolves to multiple or summary places, and falls back to
-- 'changePlaces' over all effect-compatible places when @lhs@ cannot be
-- resolved to a path.
stored :: Ctx Text -> Int -> C.Node (Lexeme Text) -> Pointer -> Facts -> Facts
stored _ _ _ _ Unreached = Unreached
stored ctx pos lhs value facts = case map fst (lvalues ctx facts lhs) of
    [pl] | strongPlace pl -> unrelate onward named (alsoIn ctx pl value facts { fPoints = pmInsert pl value (fPoints facts), fDetached = dropDetachedPlace pl (fDetached facts) })
    pls@(_ : _) -> unrelate onward named (List.foldl' (\fs pl -> alsoIn ctx pl value fs) facts { fPoints = List.foldl' (\m pl -> pmInsert pl (value <> ownValueAt ctx facts pl) m) (fPoints facts) pls, fDetached = List.foldl' (flip dropDetachedPlace) (fDetached facts) pls } pls)
    [] -> unrelate False others $
        changePlaces ctx pos (nubOrd [ pl | (p, foot) <- cxPlaces ctx, mayBe foot, (pl, ty) <- placesOf ctx facts p, holdsPointer ty ]) facts
  where
    named = maybe others (pure . pathName) (placePathOf (cxEnv ctx) (cxTypes ctx) lhs)
    others = [ pathName p | (p, foot) <- cxPlaces ctx, mayBe foot ]
    onward = any (`Set.member` ptAhead value) named
    at = storeAt (cxEffects ctx) (cxTypes ctx) reached lhs
    mayBe foot = maybe True (\e -> mayChange (cxEffects ctx) e foot) at
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Get the other names of an object that a struct reaches by two paths ('cxOthers').
otherNames :: Ctx Text -> Target -> [Target]
otherNames ctx o =
    [ Stored (Stored u [Field f] 0) [Field g] 0
    | Stored u [Field h] 0 <- [o], not (null (cxOthers ctx)), Just st <- [targetType ctx u]
    , Same st' [Field f, Deref, Field g] [Field h'] <- cxOthers ctx, st' == st, h' == h ]

-- | Unwritten pointer places in @facts@ paired with their 'ownValueAt' values.
-- Precomputable once when 'freeingWith' runs multiple callee ways on the same
-- base 'Facts'.
unwrittenPointers :: Ctx Text -> Facts -> [(Place, Pointer)]
unwrittenPointers _ Unreached = []
unwrittenPointers ctx facts =
    [ (pl, ownValueAt ctx facts pl)
    | pl <- nubOrd
        [ pl
        | (pl, ty) <- [ (Place (Frame v) [], resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) | v <- cxParams ctx ++ Set.toList (cxLocals ctx) ]
            ++ [ x | (p, _) <- cxPlaces ctx, x <- placesOf ctx facts p ]
            ++ [ x | (e, _) <- cxUnnamed ctx, x <- lvalues ctx facts e ]
        , holdsPointer ty
        , pmNotMember pl (fPoints facts)
        ]
    ]

-- | Mark freed objects in 'Facts' and mark pointers overlapping them dangling
-- (unless ahead of the freed cursor, covered by @answered@ or @spares@,
-- self-referential, or inside an already 'fGone' object). Adds named places
-- pointing into a freed object to 'fPoints' first so their marks survive
-- joins. @held@ are the places that held the pointers being freed.
freeing :: Ctx Text -> (Place -> Set (Root, [Step])) -> (Place -> Dangling -> (Root, [Step]) -> Bool) -> (Set Target, Set Text) -> [Place] -> [(Set Text, [Place])] -> [(Target, Dangling, Set Text, (Root, [Step]))] -> Facts -> Facts
freeing = freeingWith Nothing

-- | Like 'freeing', reusing precomputed 'unwrittenPointers' when provided.
freeingWith :: Maybe [(Place, Pointer)] -> Ctx Text -> (Place -> Set (Root, [Step])) -> (Place -> Dangling -> (Root, [Step]) -> Bool) -> (Set Target, Set Text) -> [Place] -> [(Set Text, [Place])] -> [(Target, Dangling, Set Text, (Root, [Step]))] -> Facts -> Facts
freeingWith _ _ _ _ _ _ _ _ Unreached = Unreached
freeingWith mUnwritten ctx answered spares (sure, sureNames) held holders gone facts
    | null gone = facts
    | otherwise = facts
        { fPoints = unmarked unlifted
        , fMoved = if pmNull (fMoved facts) then fMoved facts else unmarked (pmMapWithKey markMoved (fMoved facts))
        , fGone = allGone
        , fVia = Map.filter (not . Map.null) (List.foldl' (\m (names, pl, ds) -> List.foldl' (\m' n -> Map.insertWith (Map.unionWith (<>)) n (Map.singleton pl ds) m') m (Set.toList names)) (Map.withoutKeys kept sureNames) fresh)
        , fFrom = Map.withoutKeys (fFrom facts) loosenedKeys
        , fLoose = Map.union loosened (Map.withoutKeys (fLoose facts) loosenedKeys)
        , fFreed = List.foldl' (\m (t, d) -> Map.insertWith mergeFreed t d m) (fFreed facts) goneTD
        , fBehind = List.foldl' (\m (t, _, names, _, _) ->
            List.foldl' (\m' n -> Map.insertWith (<>) n (Set.singleton t) m')
                (List.foldl' (\m' n -> Map.update (dropTarget t) n m') m (heldBy names))
                (Set.toList (behindOf names)))
            (fBehind facts) goneTyped
        }
  where
    -- Group entries by @(target, dangling, cursor names)@ so duplicate targets
    -- coming from many summary paths are checked once per place.
    goneGrouped = Map.toList $ Map.fromListWith (<>)
        [ ((t, d, names), Set.singleton key) | (t, d, names, key) <- gone ]
    goneTD = nubOrd [ (t, d) | ((t, d, _), _) <- goneGrouped ]
    allGone = fGone facts <> sure
    dropTarget t s = let s' = Set.delete t s in if Set.null s' then Nothing else Just s'
    -- Variables read from a link field of a node being freed for good now
    -- point to loose nodes.
    loosenedVars = [ (v, f) | (v, (hs, f)) <- Map.toList (fFrom facts), not (Set.disjoint hs sureNames) ]
    loosenedKeys = Set.fromList (map fst loosenedVars)
    loosened = Map.fromList
        [ (v, (f, objs, Path v []))
        | (v, f) <- loosenedVars
        , let objs = objectsOf (valueAt ctx facts (Place (Frame v) []))
        , not (Set.null objs)
        ]
    -- Link fields of freed loose nodes; no live link field can still point
    -- to a loose node.
    looseFreed = Map.fromListWith (<>)
        [ ((t, names), Set.singleton f)
        | (t, _, names, _, _) <- goneTyped, n <- Set.toList names
        , Just (f, ls, _) <- [Map.lookup n (fLoose facts)]
        , Set.member (untyped t) (Set.map untyped ls)
        ]
    untyped = \case
        Within _ st x -> Within "" st x
        t            -> t
    linkOf (Place _ st) = case reverse st of
        Field f : _ -> Just f
        _           -> Nothing
    -- Skip marking a wildcard-index place when the freed target originated in
    -- an already overwritten or popped element. No element still stores that
    -- pointer.
    elsewhere pl t0 = case unwrapOlder t0 of
        t@(Stored h st _)
            | Place h st /= pl, pl `elem` wildPlaces (Place h st)
            , case st of { ix : _ -> Set.member (h, ix) (fPopped facts); [] -> False }
              || maybe False (Set.notMember t . objectsOf) (pmLookup (Place h st) (fPoints facts)) -> True
        _ -> False
    -- The object was in an element that holds something else by now. Another
    -- element that still holds the object from function entry can't be the same
    -- one, so we don't mark it. We only skip the pointers inside such an object
    -- if no older pointer may point to it.
    leftElement pl o t = case (unwrapOlder o, unwrapOlder t) of
        (Stored h s k, Stored h' s' k')
            | k == k', h == h', any isIndexStep s', maySame s s', s /= s', left h' s' (Stored h' s' k') -> Place h s == pl
            | k == k', s == s' -> leftIn h h'
        _ -> False
      where
        leftIn a b = case (unwrapOlder a, unwrapOlder b) of
            (Stored h s k, Stored h' s' k')
                | k == k', h == h', any isIndexStep s', maySame s s', s /= s', left h' s' (Stored h' s' k') -> not (keptOutside h s k)
                | k == k', s == s' -> leftIn h h'
            _ -> False
    left h st t = any isTakenStep st || maybe False (Set.notMember t . objectsOf) (pmLookup (Place h st) (fPoints facts))
    keptByOrigin = Map.fromListWith (++)
        [ ((u, ku), [(h', s', su)])
        | (Place h' s', pt) <- pmToList (fPoints facts)
        , Stored u su ku <- map unwrapOlder (Set.toList (objectsOf pt))
        , not (any isTakenStep su)
        ]
    keptOutside h s k = any (\(h', s', su) -> (h' /= h || not (maySame s s')) && maySame su s)
        (Map.findWithDefault [] (h, k) keptByOrigin)
    unwrapOlder = \case
        Older u -> unwrapOlder u
        u       -> u
    -- Skip marking a single-owner field ('cxOnce') on an object disjoint from
    -- the freed field owner.
    another pl@(Place h' _) = \case
        Stored h st _
            | Just f <- linkOf pl, linkOf (Place h st) == Just f
            , Just ty <- structOf pl, Set.member (ty, f) (cxOnce ctx), structOf (Place h st) == Just ty
            -> h' /= h && not (overlaps ctx h' h)
        _ -> False
    -- Struct type containing the final field of a place.
    structOf (Place o st) = case init st of
        []  -> targetType ctx o
        pre -> ctName <$> placeType ctx (Place o pre)
    -- Dangling marks to add to each live, non-self place.
    marks = PlaceMap $ Map.mapMaybeWithKey (\o inner ->
        if Set.member o allGone then Nothing
        else let m = Map.mapMaybeWithKey (\sk pt -> let pl = mkPlace o sk in if selfPlace ctx pl then Nothing else asHeld pl <$> dangle pl (answered pl) pt) inner
             in if Map.null m then Nothing else Just m) (pmByObject points)
    markedPoints = List.foldl' (\m (pl, ds) -> pmAdjustPlace (\pt -> pt { ptDangling = ptDangling pt <> ds }) pl m) points (pmToList marks)
    unlifted = if Map.null lifted then markedPoints else List.foldl' (\m (pl, ds) -> pmAdjustPlace (\pt -> pt { ptDangling = ptDangling pt Set.\\ ds }) pl m) markedPoints (Map.toList lifted)
    asHeld pl ds
        | Set.member pl sharedAt = Set.map (\d -> d { dgHeld = True }) ds
        | otherwise = ds
    -- An object that was stored in an element also dangles there after the
    -- index changed.
    markMoved pl pt
        | Set.member (placeObject pl) allGone = pt
        | otherwise = pt { ptDangling = ptDangling pt <> fold (dangle pl (answered pl) pt { ptTargets = Set.filter ((\o -> single pt o && not (startedIn pl o)) . placeObject) (ptTargets pt) }) }
    -- Drop marks from 'fVia' if they are also produced here, unless freed
    -- through the same pointer again.
    kept = Map.mapWithKey (\n -> Map.filter (not . Set.null) . Map.mapWithKey (\pl ds -> if again n pl then ds else maybe ds (ds Set.\\) (pmLookup pl marks))) (fVia facts)
    again n pl = or [ Set.member n names && pl `elem` pls | (names, pls) <- holders ]
    -- Cursor-attributed marks to lift because the enclosing object is
    -- permanently freed.
    lifted = Map.unionsWith (<>) [ m | (n, m) <- Map.toList kept, Set.member n sureNames ]
    -- Newly added marks on places that held the freed objects, attributed
    -- to their holder cursors.
    fresh =
        [ (names, pl, new)
        | (names, pls) <- holders, not (Set.null names), pl <- pls
        , Just ds <- [pmLookup pl marks]
        , let new = ds Set.\\ maybe Set.empty ptDangling (pmLookup pl points)
        , not (Set.null new)
        ]
    -- Clear dangling marks on places inside newly @sure@-freed objects.
    unmarked m = List.foldl' (\m' t -> pmAdjustObject (Map.map (\pt -> if Set.null (ptDangling pt) then pt else pt { ptDangling = Set.empty })) t m') m (Set.toList sure)
    points = if null shared then own else pmMap addTwins (pmUnionWith (<>) own (pmFromListWith (<>) [ (pl, heldThere pl t) | (pl, start, t) <- shared, atPlace pl start t ]))
    own = if pmNull named then fPoints facts else pmUnion (fPoints facts) named
    -- Places in other structs that had the object before the function started.
    -- Everything that got the pointer from one of them points to it as well.
    shared = [ (pl, start, t) | (t, d) <- goneTD, (pl@(Place o _), start) <- sharedPlaces ctx (t, d), Set.notMember o allGone, not (any (`Set.member` fAbsent facts) (start : ledFrom o)) ]
    atPlace pl start t = any (`Set.member` objectsOf (ownValueAt ctx facts pl)) [start, t] && not (emptied pl)
    -- The place may have been emptied by its other name. If it was written by this
    -- one as well, we don't know which came last.
    emptied pl@(Place o steps) = pmNotMember pl (fPoints facts) && or
        [ Set.null (ptTargets value) && Set.null (ptDangling value) | o' <- otherNames ctx o, Just value <- [pmLookup (Place o' steps) (fPoints facts)] ]
    heldThere pl t = ownValueAt ctx facts pl <> pointingTo (Set.singleton (Place t []))
    twins = Map.fromListWith (++) [ (start, [Place t []]) | (_, start, t) <- shared ]
    addTwins pt = pt { ptTargets = ptTargets pt <> Set.fromList (concat (Map.elems (Map.restrictKeys twins (objectsOf pt)))) }
    sharedAt = Set.fromList [ pl | (pl, start, t) <- shared, atPlace pl start t ]
    -- Add unwritten variables, named places, and concrete holder places that
    -- point into any newly freed object to 'fPoints'.
    gonePlaces =
        [ (pl, ownValueAt ctx facts pl)
        | t0 <- nubOrd (map fst goneTD)
        , Stored h s _ <- [case t0 of { Older u -> u; u -> u }]
        , strongTarget h, not (any isTakenStep s)
        , not (case s of { ix : _ -> Set.member (h, ix) (fPopped facts); [] -> False })
        , let pl = Place h s
        , pmNotMember pl (fPoints facts)
        ]
    heldSet = Set.fromList held
    named = pmFromList
        [ (pl, value)
        | (pl, baseVal) <- fromMaybe (unwrittenPointers ctx facts) mUnwritten ++ gonePlaces
        , let value = if not (Set.null heldSet) && Set.member pl heldSet then baseVal <> heldBefore facts pl else baseVal
        , any (\o -> any (\(t, _, _, _, _) -> overlaps ctx t o) (mayBe o)) (Set.toList (objectsOf value))
        ]
    -- Precompute each freed target's resolved type once per grouped 'gone'
    -- entry (lazy until 'sameType' checks a matching overlap).
    goneTyped = [ (t, d, names, keys, freedType t d) | ((t, d, names), keys) <- goneGrouped ]
    -- Index freed targets by normalised 'shapeOf', 'Within' base, and
    -- 'ledFrom' ancestor so @mayBe@ narrows overlap candidates without
    -- scanning all of @gone@. An open @Within _ Nothing x@ can overlap via
    -- @leadsTo x o@ ('reachedBy') or @overlaps ctx x o@ ('byShape' on @x@).
    byShape = Map.fromListWith (flip (++))
        [ (sh, [g])
        | g@(t, _, _, _, _) <- goneTyped
        , case t of { Within _ (Just _) _ -> False; _ -> True }
        , Just sh <- [shapeOf (withinBase t)]
        ]
    reachedBy = Map.fromListWith (flip (++)) [ (x, [g]) | g@(Within _ _ x, _, _, _, _) <- goneTyped ]
    under = Map.fromListWith (flip (++)) [ (h, [g]) | g@(t, _, _, _, _) <- goneTyped, h <- drop 1 (ledFrom t) ]
    always =
        [ g
        | g@(t, _, _, _, _) <- goneTyped
        , case t of
            Within _ Nothing x -> isNothing (shapeOf x)
            Within{}           -> False
            _                  -> isNothing (shapeOf t)
        ]
    mayBe o = case o of
        Within _ s y -> always ++ ledTo ++ Map.findWithDefault [] y under ++ (if isNothing s then mayBe y else [])
        _ | Just sh <- shapeOf o -> Map.findWithDefault [] sh byShape ++ always ++ ledTo
          | otherwise -> goneTyped
      where
        ledTo = concat [ Map.findWithDefault [] h reachedBy | h <- drop 1 (ledFrom o) ]
    aheadOf names = Set.fromList
        [ v | (Frame v, obj) <- Map.toList (pmByObject (fPoints facts)), Just pt <- [Map.lookup (mkStepKey []) obj], not (Set.disjoint names (ptAhead pt)) ]
    -- Freeing through a cursor puts the freed object behind that cursor and all
    -- variables ahead of it, along with matching 'passed' paths through them.
    behindOf names = names <> aheadOf names <> Set.fromList
        [ passed (v <> rest)
        | n <- Set.toList names
        , let (root, rest) = T.span (\c -> c == '_' || isAlphaNum c) n
        , not (T.null rest)
        , v <- Set.toList (aheadOf (Set.singleton root))
        ]
    -- Remove a freed target from the path 'passed' set because that path still
    -- stores the pointer.
    heldBy names =
        [ passed (v <> rest)
        | n <- Set.toList names
        , let (root, rest) = T.span (\c -> c == '_' || isAlphaNum c) n
        , not (T.null rest)
        , v <- root : Set.toList (Map.findWithDefault Set.empty root (fSame facts))
        ]
    backs = [ (t', d) | (t, d) <- goneTD, t' <- backNames ctx t ]
    -- We may only reach an object through a @void *@ and not know its type. If a
    -- callee frees it, that callee knows the type. If the caller has a type for
    -- it, we use that one, as the callee may see a part of the object.
    freedType t d = typeFrom (dgType d) t
    typeFrom ty t = case targetType ctx t of
        Just known | known /= "" -> known
        _                        -> ty
    sameType freed o = freed == "" || seen == "" || freed == seen || holds freed seen || holds seen freed
      where seen = typeFrom (Map.findWithDefault "" o toldTypes) o
    holds outer inner = inner `Set.member` Map.findWithDefault Set.empty outer (cxHolds ctx)
    toldTypes = Map.fromListWith (\a b -> if a == b then a else "")
        [ (t, dgType d) | (t, d) <- goneTD ++ Map.toList (fFreed facts), oneObject t, not (dgAlong d), dgType d /= "" ]
    -- Compute new dangling marks for place @pl@, or 'Nothing' if none apply.
    dangle pl answers pt =
        let ds = [ d | o <- Set.toList (objectsOf pt), (t, d, names, keys, fty) <- mayBe o, overlaps ctx t o, sameType fty o, not (distinctAt ctx facts t o), case t of { Within _ _ x | dgAlong d -> o /= x; _ -> True }, Set.disjoint names (ptAhead pt)
                 , maybe True (\f -> maybe True (Set.notMember f) (Map.lookup (t, names) looseFreed)) (linkOf pl)
                 , not (elsewhere pl t)
                 , not (leftElement pl o t)
                 , not (another pl t)
                 , any (\key -> Set.notMember key answers && not (spares pl d key)) (Set.toList keys) ]
                ++ [ d | ownPlace ctx pl, o <- Set.toList (objectsOf pt), (t, d) <- backs, overlaps ctx t o, not (distinctAt ctx facts t o) ]
        in if null ds then Nothing else Just (Set.fromList ds)

-- | Narrow facts when expression @x@ is known to be null: cancels
-- conditional frees and copy records tied to @x@'s targets, sets a single
-- resolved place to empty, and records unmodified fixed-path targets in
-- 'fAbsent'.
nullAt :: Ctx Text -> C.Node (Lexeme Text) -> Facts -> Facts
nullAt _ _ Unreached = Unreached
nullAt ctx x facts@Facts{} =
    let value = valueOf ctx facts x
        -- We need the result of this call to know whether the memory moved.
        ts = case Set.toList (objectsOf value) of
            [t] | not (ptNull value) -> Set.singleton t
            _                        -> Set.empty
        kept = maybe True (`Set.notMember` ts) . dgUnless
        points = if Set.null ts then fPoints facts else pmMap (\pt -> if Set.null (ptDangling pt) then pt else pt { ptDangling = Set.filter kept (ptDangling pt) }) (fPoints facts)
        places = map fst . placesOf ctx facts <$> placePathOf (cxEnv ctx) (cxTypes ctx) x
        points' = case places of
            Just [pl@(Place _ s)] | not (any isAnyIndex s) -> pmInsert pl nullPointer points
            _         -> points
        -- A null unmodified non-indexed pointer proves the entry-time target
        -- does not exist. We exclude indexed elements because the index
        -- variable may later change.
        absent = case places of
            Just [pl] | pmNotMember pl (fPoints facts), [Place o []] <- Set.toList (ptTargets (defaultAt ctx facts pl)), fixed o -> Set.singleton o
            _ -> Set.empty
        fixed = \case
            Frame _      -> True
            Stored t s _ -> not (any isIndexStep s) && fixed t
            _            -> False
    in facts { fCopied = Map.withoutKeys (fCopied facts) ts, fFreed = Map.filter kept (fFreed facts), fLeftAlong = Map.filter kept (fLeftAlong facts), fPoints = points', fMoved = if Set.null ts || pmNull (fMoved facts) then fMoved facts else pmMap (\pt -> if Set.null (ptDangling pt) then pt else pt { ptDangling = Set.filter kept (ptDangling pt) }) (fMoved facts), fAbsent = fAbsent facts <> absent }

-- | Narrow facts assuming @c@ is 'True' or 'False', splitting on @&&@/@||@ and
-- dropping impossible paths.
narrow :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> [Facts]
narrow _ _ _ Unreached = []
narrow ctx positive c@(Fix node) facts = case node of
    ParenExpr x -> narrow ctx positive x facts
    UnaryExpr C.UopNot x -> narrow ctx (not positive) x facts
    BinaryExpr a C.BopEq b | isNullptr b -> nullIf positive a
                           | isNullptr a -> nullIf positive b
    BinaryExpr a C.BopNe b | isNullptr b -> nullIf (not positive) a
                           | isNullptr a -> nullIf (not positive) b
    BinaryExpr a op b
        | (op == C.BopNe && positive) || (op == C.BopEq && not positive)
        , isPointer ctx a, isPointer ctx b -> apartPointers ctx (position c) a b facts
    BinaryExpr a C.BopAnd b | positive -> concatMap (narrow ctx True b) (narrow ctx True a facts)
                            | otherwise -> narrow ctx False a facts ++ concatMap (narrow ctx False b) (narrow ctx True a facts)
    BinaryExpr a C.BopOr b | positive -> narrow ctx True a facts ++ concatMap (narrow ctx True b) (narrow ctx False a facts)
                           | otherwise -> concatMap (narrow ctx False b) (narrow ctx False a facts)
    BinaryExpr a op b | Just cmp <- comparisonOf op, Just t <- takenOf ctx facts positive a cmp b -> taking t facts
    -- Non-pointer expressions tested directly are compared as @!= 0@.
    _ | not (isPointer ctx c), Just t <- takenAt ctx facts positive c NotEqual 0 -> taking t facts
    _ | isPointer ctx c -> nullIf (not positive) c
    _ -> [facts]
  where
    -- Record a null/non-null test as both 'nullAt' (when null) and a
    -- comparison against @0@.
    nullIf nulled x = case stripped x of
        Fix (VarExpr (L _ _ v)) | Map.member v (cxBound ctx) -> if nulled then [] else [facts]
        _ ->
            let fs = if nulled then nullAt ctx x facts else facts
            in maybe [fs] (`taking` fs) (takenAt ctx facts True x (if nulled then Equal else NotEqual) 0)

-- | Narrow facts when two non-null pointer expressions @a@ and @b@ are known
-- to be unequal (@a != b@). Prunes provably identical pointers; otherwise
-- excludes a concrete non-null target of one side from the other place, or
-- assigns a fresh unknown target to a place when both sides held only the same
-- start-of-object target (e.g. a field modified by a re-entrant callback).
apartPointers :: Ctx Text -> Int -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Facts -> [Facts]
apartPointers _ _ _ _ Unreached = []
apartPointers ctx pos a b facts
    | samePointer = []
    | otherwise = case (refine a b, refine b a) of
        (Just fs, _) -> [fs]
        (_, Just fs) -> [fs]
        (Nothing, Nothing) -> case (freshFor a b, freshFor b a) of
            -- Prefer giving a local variable a fresh target over a heap/global
            -- field so the field keeps its canonical entry-time target (and
            -- SameObjects / inOtherObject precision) when both held the same
            -- object (e.g. a saved local compared against a field after a
            -- re-entrant callback).
            (Just (plA, True), _) -> [freshAt plA]
            (_, Just (plB, True)) -> [freshAt plB]
            (Just (plA, _), _)    -> [freshAt plA]
            (_, Just (plB, _))    -> [freshAt plB]
            _                     -> [facts]
  where
    samePointer = case (copyOf' a, copyOf' b) of
        (Just u, Just v) -> u == v || Set.member v (Map.findWithDefault Set.empty u (fSame facts))
        _ -> case (readPathOf (stripped a), readPathOf (stripped b)) of
            (Just pa, Just pb) -> pa == pb && changesNothing a
            _                  -> False
    copyOf' x = case stripped x of
        Fix (VarExpr (L _ _ v)) | Map.member v (cxTypes ctx) -> Just v
        _                                                    -> Nothing
    placeOf x =
        let x' = stripped x
        in if isPointer ctx x'
           then case placePathOf (cxEnv ctx) (cxTypes ctx) x' of
               Just p | [(pl, _)] <- placesOf ctx facts p, strongPlace pl -> Just pl
               _                                                          -> Nothing
           else Nothing
    singleTarget x =
        let v = valueOf ctx facts x
        in case Set.toList (ptTargets v) of
            [pl@(Place t off)] | not (ptNull v), oneObject t, not (any (\s -> isAnyIndex s || heldIndex s) off) -> Just pl
            _ -> Nothing
    unshare (Place (Frame v) []) same = Map.map (Set.delete v) (Map.delete v same)
    unshare _ same                    = same
    -- Exclude @y@'s sole concrete target from @x@'s place when @x@ has another
    -- target or may be null.
    refine x y = do
        plX <- placeOf x
        pY@(Place tY _) <- singleTarget y
        let ownX = ownValueAt ctx facts plX
        if Set.notMember pY (ptTargets ownX) then Nothing
        else let restX = Set.delete pY (ptTargets ownX)
             in if not (Set.null restX)
                then let objs = Set.map placeObject restX
                         keepD d = dgFreed d /= Just tY || Set.member tY objs
                         pt' = ownX { ptTargets = restX, ptDangling = Set.filter keepD (ptDangling ownX) }
                     in Just facts
                         { fPoints = pmInsert plX pt' (fPoints facts)
                         , fSame = unshare plX (fSame facts)
                         , fDetached = dropDetachedPlace plX (fDetached facts)
                         }
                else if ptNull ownX
                then Just (nullAt ctx x facts)
                else Nothing
    -- Both @x@ and @y@ hold only the same start-of-object target (no interior
    -- offset). Mark whether @plX@ is a local variable frame.
    freshFor x y = do
        plX@(Place tX _) <- placeOf x
        pY@(Place _ offY) <- singleTarget y
        if not (null offY) then Nothing
        else let ownX = ownValueAt ctx facts plX
             in if ptTargets ownX == Set.singleton pY && not (ptNull ownX)
                then Just (plX, isLocalFrame tX)
                else Nothing
    isLocalFrame = \case
        Frame v -> not (isGlobal ctx v)
        _       -> False
    freshAt pl =
        let t = changedName ctx pos pl
        in case retireAll [t] facts of
            Unreached -> Unreached
            facts'@Facts{} -> facts'
                { fPoints = pmInsert pl (pointingTo (Set.singleton (Place t []))) (fPoints facts')
                , fSame = unshare pl (fSame facts')
                , fDetached = dropDetachedPlace pl (fDetached facts')
                }

-- | Conjoin comparison @t@ onto every path in 'fGuards', dropping paths
-- that become unsatisfiable.
taking :: Taken -> Facts -> [Facts]
taking _ Unreached = []
taking t facts = case Set.filter (possibleWith t) (Set.map (Set.insert t) (fGuards facts)) of
    ways | Set.null ways -> []
         | otherwise -> [facts { fGuards = ways }]

-- | Evaluate a 'Comparison' between two concrete integers.
comparesTo :: Comparison -> Integer -> Integer -> Bool
comparesTo cmp x k = case cmp of
    Equal    -> x == k
    NotEqual -> x /= k
    Below    -> x < k
    AtMost   -> x <= k
    Above    -> x > k
    AtLeast  -> x >= k

-- | Build a 'Taken' comparison from a relational branch expression when
-- either operand is a known constant or both are tracked non-pointer paths.
takenOf :: Ctx Text -> Facts -> Bool -> C.Node (Lexeme Text) -> Comparison -> C.Node (Lexeme Text) -> Maybe Taken
takenOf ctx facts positive a cmp b = case (constantOf env b, constantOf env a) of
    (Just k, _) | comparedAsIs (operand a) (operand b) -> takenAt ctx facts positive a cmp k
    (_, Just k) | comparedAsIs (operand a) (operand b) -> takenAt ctx facts positive b (flipped cmp) k
    (Nothing, Nothing) | not (isPointerLike ctx a), not (isPointerLike ctx b), comparedAsIs (operand a) (operand b) -> do
        pa <- numberAt ctx facts a
        pb <- numberAt ctx facts b
        let op = if positive then cmp else negation cmp
        Just (takenRel (Just pa) (atStart ctx facts pa) op (Just pb) (atStart ctx facts pb))
    _ -> Nothing
  where
    env = cxEnv ctx
    operand x = (numberType env (cxTypes ctx) x, rLow (rangeHere ctx facts (unconvertedHere ctx facts x)))

-- | Build a 'Taken' comparison for expression @x@ against constant @k@,
-- negating @cmp@ when @positive@ is 'False'.
takenAt :: Ctx Text -> Facts -> Bool -> C.Node (Lexeme Text) -> Comparison -> Integer -> Maybe Taken
takenAt ctx facts positive x cmp k = do
    p <- numberAt ctx facts x
    Just (takenConst (Just p) (atStart ctx facts p) (if positive then cmp else negation cmp) k)

-- | Get the integer type of an expression.
numberType :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe IntType
numberType env types = arithType $ \e -> case unFix e of
    LiteralExpr C.Bool _            -> Just intType
    LiteralExpr C.ConstId (L _ _ c) -> Map.lookup c (envConstTypes env)
    VarExpr (L _ _ v) | Map.notMember v types -> Map.lookup v (envConstTypes env)
    _                               -> typeOfExpr env types e >>= integerType env

-- | Get the range a number has here, from the size check and from the comparisons
-- made on every way.
rangeHere :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Range
rangeHere ctx facts e
    | Just k <- constantOf (cxEnv ctx) e = Range (Just k) (Just k)
    | otherwise = case readPathOf e of
        Just p  -> Range (known knownLeast p) (known knownMost p) `intersectRange` Range (every leastOf maximum minimum p) (every mostOf minimum maximum p)
        Nothing -> Range Nothing Nothing
  where
    known bound p = cxKnown ctx >>= \kn -> bound kn Nothing (pathName p)
    every bound within' across p = case facts of
        Facts{} | ways <- Set.toList (fGuards facts), not (null ways) -> across <$> traverse (tightest within' . mapMaybe bound . here p) ways
        _ -> Nothing
    here p way = [ (tkOp t, k) | t <- Set.toList way, tkNow t == Just (cxCanonical ctx p), Left k <- [tkRhs t] ]
    tightest pick = \case
        [] -> Nothing
        bs -> Just (pick bs)

-- | Like 'unconverted', also strips casts that keep the value the number has
-- here.
unconvertedHere :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unconvertedHere ctx facts e = case unFix e of
    ParenExpr x -> unconvertedHere ctx facts x
    CastExpr ty x
        | keepsAll env (typeOfExpr env (cxTypes ctx) x) (Just (typeOfDecl ty)) -> x'
        | Just it <- integerType env (typeOfDecl ty), not (any (isFloatType env) (valueType ctx x')), keepsValue Nothing (Just it) (rangeHere ctx facts x') -> x'
      where x' = unconvertedHere ctx facts x
    _ -> e
  where
    env = cxEnv ctx

-- | Check whether two operands keep their values when C converts them to a
-- common type for a comparison. Takes the smallest value of each operand if we
-- know it. A negative number becomes a large one if the other operand is
-- unsigned.
comparedAsIs :: (Maybe IntType, Maybe Integer) -> (Maybe IntType, Maybe Integer) -> Bool
comparedAsIs (ta, ka) (tb, kb) = fromMaybe True $ do
    common <- commonType <$> ta <*> tb
    let same t k = itSigned common || maybe (not (any (itSigned . promote) t)) (>= 0) k
    Just (same ta ka && same tb kb)

-- | Extract the tracked path for a compared expression: a pure lookup key
-- ('askedBy'), a synthetic call-result path, or a canonical variable/field
-- path.
numberAt :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Path
numberAt ctx facts x = case unconvertedHere ctx facts x of
    x' | any (isFloatType (cxEnv ctx)) (valueType ctx x') -> Nothing
    call@(Fix (FunctionCall f args)) -> Just (fromMaybe (resultPath (position call)) (askedBy ctx f args))
    x' -> readPathOf x' >>= \p -> if Map.member (pathRoot p) (cxTypes ctx) then Just (cxCanonical ctx p) else Nothing

-- | Express path @p@ as a caller-visible @(Root, [Step])@ at function entry
-- if it's in 'cxCompared' and not yet in 'fStale'.
atStart :: Ctx Text -> Facts -> Path -> Maybe (Root, [Step])
atStart _ Unreached _ = Nothing
atStart ctx facts p
    -- Pure parameter lookup. Valid while all read locations remain unmodified.
    | Just (g, vs) <- askedOf p =
        if any ((== pathName p) . pathName . fst) (cxCompared ctx) && Set.notMember (pathName p) (fStale facts)
            then (\is -> (Asked g is, [])) <$> traverse (`elemIndex` cxParams ctx) vs
            else Nothing
    | any ((== pathName p) . pathName . fst) (cxCompared ctx), Set.notMember (pathName p) (fStale facts) = case placesOf ctx facts p of
        [(Place (Frame v) [], _)] | Just i <- elemIndex v (cxParams ctx) -> Just (Param i, [])
        [(pl, _)] -> placeFromRoot ctx pl
        _ -> Nothing
    | otherwise = Nothing

-- | Mark compared paths invalidated by @changes@ as stale in 'fStale', and
-- clear their 'tkNow' in 'fGuards' (retaining 'tkStart' for the summary, or
-- dropping guards with no entry-time name).
staleBy :: Ctx Text -> (Path -> [Loc] -> Bool) -> Facts -> Facts
staleBy _ _ Unreached = Unreached
staleBy ctx changes facts =
    let facts'
            | Set.null changed && null fromStart = facts
            | otherwise = facts
                { fStale = fStale facts <> Set.fromList fromStart
                , fGuards = if Set.null changed then fGuards facts else Set.map (Set.fromList . mapMaybe ended . Set.toList) (fGuards facts)
                }
    in retireIndices ctx changes facts'
  where
    fromStart = [ pathName p | (p, foot) <- cxCompared ctx, changes p foot ]
    changed = Set.fromList
        [ p
        | p <- nubOrd
            [ q
            | way <- Set.toList (fGuards facts)
            , t <- Set.toList way
            , q <- toList (tkNow t) ++ case tkRhs t of { Right (Just rp, _) -> [rp]; _ -> [] }
            , not (isResult q)
            ]
        , changes p (footprintOf ctx p)
        ]
    ended t =
        let ln = if maybe False (`Set.member` changed) (tkNow t) then Nothing else tkNow t
            rhs' = case tkRhs t of
                Left k -> Left k
                Right (rn, rs) -> Right (if maybe False (`Set.member` changed) rn then Nothing else rn, rs)
            t' = t { tkNow = ln, tkRhs = rhs' }
            liveNow = isJust ln && case rhs' of
                Left _        -> True
                Right (rn, _) -> isJust rn
        in if liveNow || isJust (exported t') then Just t' else Nothing

-- | Retire any 'IndexAt' step with an index path modified by @changes@ so
-- targets indexed by a field (such as @g->peers[g->num_peers]@) cannot be
-- treated as distinct from or equal to accesses taken after the field changes.
retireIndices :: Ctx Text -> (Path -> [Loc] -> Bool) -> Facts -> Facts
retireIndices _ _ Unreached = Unreached
retireIndices ctx changes facts
    | not (cxMoving ctx) = facts
    | null staleIdx = facts
    | otherwise = case renaming rename facts of
        Unreached -> Unreached
        facts'@Facts{} -> facts'
            { fPoints = pmMap movePointer (pmFilterWithKey (\(Place _ s) _ -> not (mentions s)) (fPoints facts'))
            , fWhole = pmFilterWithKey (\(Place _ s) _ -> not (mentions s)) (fWhole facts')
            , fMoved = pmUnionWith (<>) (fMoved facts') (pmFromListWith (<>) left)
            , fPopped = Set.filter (\(_, ix) -> not (mentions [ix])) (fPopped facts')
            , fDetached = if Set.null (fDetached facts') then fDetached facts' else Set.filter (\case { (_, Right (Place _ s), _) -> not (mentions s); _ -> True }) (fDetached facts')
            }
  where
    allIdx = nubOrd $
        [ q | Place _ s <- pmKeys (fPoints facts) ++ pmKeys (fWhole facts), IndexAt q <- s ]
        ++ [ q | Stored _ s _ <- Set.toList (namesIn facts), IndexAt q <- s ]
    staleIdx = [ q | q <- allIdx, changes q (footprintOf ctx q) ]
    staleSet = Set.fromList staleIdx
    changedIndex = \case { IndexAt q -> Set.member q staleSet; _ -> False }
    mentions = any changedIndex
    rename = passedBy Set.empty changedIndex
    cut (Place o s) = Place o (takeWhile (not . mentions . pure) s)
    movePointer pt = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
    left =
        [ (Place t (map anyElement s), renamePointer (deeply rename) pt)
        | (Place t s, pt) <- pmToList (fPoints facts), mentions s, not (Set.null (ptTargets pt) && Set.null (ptDangling pt)) ]
        ++ [ (Place t (map anyElement s), renamePointer (deeply rename) (Pointer (Set.singleton (Place o [])) (maybe Set.empty Set.singleton (Map.lookup o (fFreed facts))) Set.empty False))
           | o@(Stored t s k) <- Set.toList (namesIn facts), mentions s
           , pmNotMember (Place t s) (fPoints facts), Set.member k (wholeAt facts (Place t s)) ]

-- | True when two concrete (non-'Older') 'Stored' targets share an object
-- chain and version and have provably distinct indices at some position.
distinctAt :: Ctx Text -> Facts -> Target -> Target -> Bool
distinctAt ctx facts = go
  where
    go (Stored x s k) (Stored y s' k')
        | k == k', uncurry ((==) `on` length) (aligned s s') =
            (x == y && apartSteps ctx facts s s') || go x y
    go _ _ = False

-- | Compute the memory footprint of path @p@, removing pointer fields in
-- @kept@ ('keptSteps') that never point to a different object (they can
-- only become null on zeroing, after which dereferencing them is invalid).
numberFoot :: Env -> Map Text CType -> (Text -> Bool) -> Set (Text, Text) -> Path -> [Loc]
numberFoot env types reached kept p0 = List.foldl' dropKept (footprint env types reached p) (keptSteps env types kept p)
  where
    p = withoutOffsets p0
    dropKept foot (toObject, toField) =
        let field = footprint env types reached p { pathSteps = take toField (pathSteps p) }
            object = footprint env types reached p { pathSteps = take toObject (pathSteps p) }
        in filter (\l -> l `notElem` field || l `elem` object) foot

-- | Look up or compute the memory footprint of a tracked path (using
-- 'cxAsks' for pure lookup results).
footprintOf :: Ctx Text -> Path -> [Loc]
footprintOf ctx p0
    | Just (g, _) <- askedOf p = Map.findWithDefault [] g (cxAsks ctx)
    | otherwise = fromMaybe (numberFoot (cxEnv ctx) (cxTypes ctx) reached (cxKept ctx) p) (Map.lookup p (cxFeet ctx))
  where
    p = maybe p0 fst (offsetOf (IndexAt p0))
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | True when @o@ differs from the entry-time target for @pl@. The target of a
-- list link further along the list has the name of all later nodes, so it may be
-- another one that was written there.
isForeignTarget :: Ctx Text -> Place -> Target -> Bool
isForeignTarget ctx pl@(Place t s) = \case
    Stored h sh _ -> h /= t || sh /= s
    Within _ (Just sh) h | h == withinBase t, sh == s -> or
        [ n `elem` ["", st]
        | Field f : _ <- [reverse s], (st, fields) <- Map.toList (envStructs (cxEnv ctx)), Just ty <- [Map.lookup f fields], Just n <- [pointee (cxEnv ctx) ty] ]
    Older u       -> isForeignTarget ctx pl u
    _             -> True

-- | Apply callee reallocations ('suMoves') and array trims in caller facts.
-- Pre-call pointers into a relocated object are redirected to 'Older' and
-- marked dangling, except in places holding the relocated array itself or
-- places assigned by the callee (@given@). Arguments are resolved in
-- pre-call facts (@before@).
relocating :: Ctx Text -> AtCall -> [Place] -> [(Root, [Step], Bool)] -> Facts -> Facts
relocating _ _ _ _ Unreached = Unreached
relocating ctx at@AtCall{ atFacts = before } given moves facts
    | Set.null moved && Set.null movedAlong = facts
    | otherwise = facts
        { fPoints = pmMapWithKey (\pl pt -> if mayHold pl then pt else move pl pt) (pmUnion (fPoints facts) untold)
        , fMoved = if pmNull (fMoved facts) then fMoved facts else pmMapWithKey (\pl pt -> if mayHold pl then pt else move pl pt) (fMoved facts)
        , fFreed = Map.union (Map.fromList [ (Older o, gone (Older o)) | o <- Set.toList moved ]) (fFreed facts)
        , fRelocated = fRelocated facts <> moved <> Set.map (within "") movedAlong
        }
  where
    moved = Set.fromList [ o | (root, steps, False) <- moves, o <- Set.toList (rootObjects at root steps), movable o ]
    -- Places that have pointed to a moved object since the start.
    untold = pmFromList
        [ (pl, value)
        | Stored h s _ <- Set.toList moved, strongTarget h
        , let pl = Place h s
        , pmNotMember pl (fPoints facts), not (mayHold pl)
        , let value = ownValueAt ctx facts pl
        , not (Set.disjoint moved (objectsOf value))
        ]
    movedAlong = Set.fromList [ o | (root, steps, True) <- moves, o <- Set.toList (rootObjects at root steps) ]
    movedAlongList = Set.toList movedAlong
    movedAlongBases = Set.fromList (map withinBase movedAlongList)
    mayHoldAlong pl@(Place t _) = not (Set.null movedAlongBases) && any (`Set.member` movedAlongBases) (ledFrom t) && not (writtenForeignAlong pl)
    writtenForeignAlong p = case before of
        Facts{} | Just pt <- pmLookup p (fPoints before) ->
            any (\o -> isForeignTarget ctx p o && any (\b -> overlaps ctx (within "" b) o) movedAlongList) (Set.toList (objectsOf pt))
        _ -> False
    -- An argument passed by value still points to the old memory.
    holders = Set.fromList $ given ++ concat
        [ filter (not . passedByValue ctx at root steps) (holdersOf at root steps) | (root, steps, False) <- moves ]
    -- Match any place that may alias a holder (same or overlapping object,
    -- ignoring 'Older', and matching index steps), unless a non-exact match
    -- was explicitly written with a foreign pointer overlapping @moved@.
    mayHold pl@(Place t s) = Set.member pl holders || inChainData pl || any aliasesHolder holders
      where
        inChainData p = case chainFieldAt ctx p of
            Just (st, fld) ->
                any (\ch -> chNode ch == st && Set.member fld (chData ch) && Set.member (baseName (cxName ctx)) (chProved ch)) (cxChains ctx)
                && (any (\h -> chainFieldAt ctx h == Just (st, fld)) holders || not (Set.null movedAlong))
            Nothing        -> False
        aliasesHolder (Place u s') = maySame s s' && overlaps ctx (latest t) (latest u) && not (writtenForeign pl)
        writtenForeign p = case before of
            Facts{} | Just pt <- pmLookup p (fPoints before) ->
                any (\o -> isForeignTarget ctx p o && any (overlaps ctx o) (Set.toList moved)) (Set.toList (objectsOf pt))
            _ -> False
    latest = \case
        Older u -> latest u
        u       -> u
    gone t = Dangling (Just t) Nothing False False False "" False
    movedBack = concatMap (backNames ctx) (Set.toList moved)
    move pl pt
        | Set.null into && Set.null near = pt
        | otherwise = pt { ptTargets = rest <> Set.map (\(Place t s) -> Place (Older t) s) into, ptDangling = ptDangling pt <> Set.map (\(Place t _) -> gone (Older t)) into <> near }
      where
        (into, rest) = Set.partition (\(Place t _) -> Set.member t moved) (ptTargets pt)
        -- Also mark pointers overlapping a moved object (such as 'Within') or
        -- reachable strictly below a truncated 'movedAlong' base as dangling
        -- (unless the place is an unmodified slot inside the callee's prefix).
        near = Set.fromList $
            [ gone (Older o) | Place t _ <- Set.toList rest, o <- Set.toList moved, overlaps ctx t o ]
            ++ [ gone (Older t) | not (mayHoldAlong pl), Place t _ <- Set.toList rest, any (`Set.member` movedAlong) (drop 1 (ledFrom t)) ]
            ++ [ gone (Older o) | Place t _ <- Set.toList rest, ownPlace ctx pl, o <- movedBack, overlaps ctx t o ]

-- | Check whether a target can be wrapped in 'Older' on relocation (false
-- for 'Older' and 'Within' summaries).
movable :: Target -> Bool
movable = \case
    Older{}  -> False
    Within{} -> False
    _        -> True

-- | Check whether a @(Root, [Step])@ of a callee is in a copy of an argument. A
-- store to the copy doesn't change the place in the caller.
passedByValue :: Ctx Text -> AtCall -> Root -> [Step] -> Place -> Bool
passedByValue ctx (AtCall facts args _) root steps (Place t s) = case (root, steps) of
    (Param k, Field _ : _) | Just arg <- lookup k (zip [0 ..] args) -> or [ u == t && s' `isPrefixOf` s | (Place u s', _) <- lvalues ctx facts arg ]
    _ -> False

-- | Write @value@ into @pl@. Performs a strong update only when @one@ is
-- 'True', the target is concrete ('strongTarget'), and @pl@ has no wildcard
-- index; otherwise merges with the existing value.
giveValue :: Ctx Text -> Bool -> Place -> Pointer -> Facts -> Facts
giveValue _ _ _ _ Unreached = Unreached
giveValue ctx one pl@(Place t s) value facts = alsoIn ctx pl value facts { fPoints = pmInsert pl value' (fPoints facts), fPopped = popped', fDetached = dropDetachedPlace pl (fDetached facts) }
  where
    value'
        | one && strongTarget t && not (any isAnyIndex s) = value
        | otherwise = value <> valueNow ctx facts Set.empty pl
    popped'
        | Set.null (fPopped facts) = fPopped facts
        | otherwise =
            let written = Set.fromList [ (h, ix) | Stored h (ix : _) _ <- Set.toList (objectsOf value'), h == t ]
            in Set.difference (fPopped facts) written

-- | Recursively populate @pl@ of type @ty@ from an initialiser expression,
-- handling compound literals (including single-element @hs-cimple@ forms),
-- nested initialiser lists, local arrays, and scalar/pointer/struct values.
initPlace :: Ctx Text -> Bool -> Facts -> Place -> CType -> C.Node (Lexeme Text) -> Facts
initPlace _ _ Unreached _ _ _ = Unreached
initPlace ctx strong facts pl@(Place o s) ty e = case unFix (stripped e) of
    CompoundLiteral _ inner -> case unFix (stripped inner) of
        InitialiserList{} -> initPlace ctx strong facts pl ty inner
        _ | not (null (ctDims t)) || isStructType -> initList [inner]
          | otherwise -> initPlace ctx strong facts pl ty inner
    InitialiserList es -> initList es
    _ | isStructType ->
            let srcs = structPlaces ctx facts e
                pl' = if strong then pl else Place o (s ++ [Index "*" False])
            in copyWhole ctx (position e) (Just t) [pl'] srcs facts
      | ctPointers t > 0 -> giveValue ctx strong pl (valueOf ctx facts e) facts
      | otherwise -> facts
  where
    env = cxEnv ctx
    t = resolveType env ty
    isStructType = ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs env)
    initList es
        | not (null (ctDims t)) =
            let elemTy = t { ctDims = drop 1 (ctDims t) }
            in List.foldl' (\fs (i, x) -> initPlace ctx strong fs (Place o (s ++ [Index (T.pack (show (i :: Int))) False])) elemTy x) facts (zip [0 ..] es)
        | isStructType
        , Just order <- Map.lookup (ctName t) (envFieldOrder env)
        , Just fields <- Map.lookup (ctName t) (envStructs env)
        , length es <= length order =
            List.foldl' (\fs (f, x) -> maybe fs (\ft -> initPlace ctx strong fs (Place o (s ++ [Field f])) ft x) (Map.lookup f fields)) facts (zip order es)
        | ctPointers t > 0 = giveValue ctx strong pl (foldMap (valueOf ctx facts) es) facts
        | otherwise = facts

-- | Encode a call to a pure lookup function ('cxAsks') with 'settledVar'
-- arguments as a synthetic lookup 'Path'.
askedBy :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Path
askedBy ctx f args = case f of
    Fix (VarExpr (L _ _ g)) | Map.member g (cxAsks ctx), Map.notMember g (cxTypes ctx) -> asked g <$> traverse (settledVar ctx) args
    _ -> Nothing

-- | Extract the variable name if expression @a@ is an unmodified, non-loop
-- variable ('cxSettled').
settledVar :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
settledVar ctx a = case unconverted (cxEnv ctx) (cxTypes ctx) a of
    Fix (VarExpr (L _ _ v)) | Set.member v (cxSettled ctx) -> Just v
    _                                                      -> Nothing

-- | Construct the synthetic path key @"?g(v1,v2,...)"@ for a pure lookup
-- call.
asked :: Text -> [Text] -> Path
asked g vs = Path ("?" <> g <> "(" <> T.intercalate "," vs <> ")") []

-- | Parse a synthetic pure-lookup path key back into @(calleeName,
-- argVars)@.
askedOf :: Path -> Maybe (Text, [Text])
askedOf = \case
    Path name [] | Just call <- T.stripPrefix "?" name, (g, rest) <- T.breakOn "(" call, Just vs <- T.stripSuffix ")" (T.drop 1 rest) ->
        Just (g, filter (not . T.null) (T.splitOn "," vs))
    _ -> Nothing

-- | Maximum number of distinct guarded paths kept apart in joins and
-- summaries before widening.
maxWays :: Int
maxWays = 8

-- | Prepend 'Deref' before non-index steps when stepping through a pointer
-- into its pointed-to object.
through :: [Step] -> [Step]
through = \case
    s@(Index{} : _)   -> s
    s@(IndexAt{} : _) -> s
    s                 -> Deref : s

-- | Most field steps kept in 'placeFromRoot' / 'placeFromRootWith' paths so
-- mutually recursive indirect calls stop growing.
maxSummaryFields :: Int
maxSummaryFields = 8

-- | Count 'Field' steps in a path.
fieldCount :: [Step] -> Int
fieldCount steps = length [ () | Field _ <- steps ]

-- | Entry-time target as @(root, steps)@ for parameters and globals, with no
-- depth cap. Unwraps 'Older' elements at named indices; @mapStep@ translates
-- each step (e.g. 'callerStep').
fromRootRaw :: (Ctx Text -> Step -> Step) -> Ctx Text -> Target -> Maybe (Root, [Step])
fromRootRaw mapStep ctx = \case
    Stored (Frame v) s 0
        | Just k <- elemIndex v (cxParams ctx) -> Just (Param k, map (mapStep ctx) s)
        | isGlobal ctx v -> Just (Global v, map (mapStep ctx) s)
    Stored t s 0 -> (\(root, steps) -> (root, steps ++ through (map (mapStep ctx) s))) <$> fromRootRaw mapStep ctx t
    Older t@(Stored _ s 0) | any heldIndex s -> fromRootRaw mapStep ctx t
    _ -> Nothing

-- | Caller-visible name for a 'Place' (parameters, globals and 'Result' from
-- 'returnedStruct'; excludes local and parameter frames).
placeFromRoot :: Ctx Text -> Place -> Maybe (Root, [Step])
placeFromRoot = placeFromRootWith callerStep

-- | Like 'placeFromRoot', parameterised by the step-translation function.
placeFromRootWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Place -> Maybe (Root, [Step])
placeFromRootWith mapStep ctx (Place t s) = do
    res@(_, steps) <- case t of
        Frame v | isGlobal ctx v -> Just (Global v, map (mapStep ctx) s)
                | t == returnedStruct -> Just (Result, map (mapStep ctx) s)
        Frame _ -> Nothing
        _ -> (\(root, steps) -> (root, steps ++ through (map (mapStep ctx) s))) <$> fromRootRaw mapStep ctx t
    if fieldCount steps <= maxSummaryFields then Just res else Nothing

-- | Check whether @v@ refers to a global not shadowed by a parameter or
-- local.
isGlobal :: Ctx Text -> Text -> Bool
isGlobal ctx v = Map.member v (envGlobals (cxEnv ctx)) && Set.notMember v (cxLocals ctx) && v `notElem` cxParams ctx

-- | Check whether a step is indexed by a local variable or dynamic path.
heldIndex :: Step -> Bool
heldIndex = \case
    Index _ True -> True
    IndexAt{}    -> True
    _            -> False

-- | Translate a step for a summary: unmodified parameter indices become
-- @"#k"@, and other dynamic indices become wildcard @"*"@.
callerStep :: Ctx Text -> Step -> Step
callerStep ctx = \case
    Index v True | Set.member v (cxFixed ctx), Just k <- elemIndex v (cxParams ctx) -> Index ("#" <> T.pack (show k)) False
    x | heldIndex x -> Index "*" False
      | otherwise -> x

{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Find places in other structs that hold the same object.
--
-- hic takes two pointers with different names for two objects. Here we collect
-- the pairs of places that hold one object at the end of a function. When a
-- function frees the object through one of them, the other one has to be cleared
-- as well.
module Language.Hic.Refined.Lifetimes.Holders
    ( Equals
    , equalsIn
    , bothEqual
    , samePaths
    , holdersIn
    , holdersByField
    , sharedPlaces
    , freesShared
    ) where

import           Data.List                             (stripPrefix)
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import           Data.Maybe                            (isJust, listToMaybe,
                                                        mapMaybe)
import           Data.Set                              (Set)
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Hic.Refined.BufferSize.Env   (CType (..), Env (..),
                                                        resolveType)
import           Language.Hic.Refined.BufferSize.Paths (Step (..))
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.SameObjects      (Same (..))

-- | Get all pairs of places that hold the same object at the end of a function.
-- We only take those that are true in every other function as well: the pointers
-- on both paths never change, and an index is a constant.
holdersIn :: Set (Text, Text) -> Ctx Text -> Facts -> Set Holder
holdersIn _ _ Unreached = Set.empty
holdersIn cleared ctx facts@Facts{} = Set.fromList (concatMap related (Map.toList held))
  where
    env = cxEnv ctx
    -- The places that hold each object, except for those with a dangling pointer.
    held = Map.fromListWith Set.union
        [ (o, Set.singleton pl)
        | pl <- Set.toList (Set.map anyPast (pmKeysSet (fPoints facts)) <> atStart)
        , let value = ownValueAt ctx facts pl
        , Set.null (ptDangling value)
        , o <- Set.toList (objectsOf value)
        , Set.notMember o (fGone facts), Set.notMember o (fAbsent facts)
        ]
    -- Places that a pointer was read from may still hold it.
    atStart = Set.fromList [ Place t s | pt <- pmElems (fPoints facts), Stored t s 0 <- Set.toList (objectsOf pt) ]
    related (o, pls) = case sharables of
        [] -> []
        _ | Set.size pls == 1 -> concat [ itself (waysTo pl) f o | (pl, f) <- sharables ]
          | otherwise ->
              let ways = Map.fromSet waysTo pls
              in concat
                  [ itself ws f o ++ mapMaybe (beside ws f . (ways Map.!)) (Set.toList (Set.delete pl pls))
                  | (pl, f) <- sharables, let ws = ways Map.! pl ]
      where
        -- The object may point to itself. Such a pointer goes away with it.
        sharables = [ (pl, f) | pl <- Set.toList pls, placeObject pl /= o, Just f <- [fieldAt ctx pl], sharable pl f ]
    -- The nearest way to the holder that starts at the object. If each of them has
    -- a pointer that's null at some point, we need them all.
    itself ways f o = case [ x | x@(t, steps, _) <- ways, t == o, all constant steps ] of
        found | whole : _ <- [ x | x@(_, _, True) <- found ] -> mapMaybe holder [whole]
              | otherwise -> mapMaybe holder found
      where
        holder (t, steps, _) = (\st -> Holder st [] steps f) <$> structOf t
    -- A struct that leads to both places. It may be an element of an array. The way
    -- to them has to differ in a field. We think that two elements of an array have
    -- different objects.
    beside ways f otherWays = listToMaybe
        [ Holder st from' steps' f
        | (t, steps, _) <- ways, (t', from, _) <- otherWays, t' == t
        , let (element, steps', from') = inElement steps from
        , fields steps' /= fields from', all constant (steps' ++ from'), Just st <- [if null element then structOf t else structIn (Place t element)] ]
    fields steps = [ x | Field x <- steps ]
    -- Leave out the steps to an array element if both places are in the same one.
    inElement steps from = case break (not . constant . fst) common of
        (pre, (Index i _, _) : _) | i /= "*" ->
            let k = length pre + 1
                (element, more, more') = inElement (drop k steps) (drop k from)
            in (take k steps ++ element, more, more')
        _ -> ([], steps, from)
      where
        common = takeWhile (uncurry (==)) (zip (takeWhile (/= Deref) steps) from)
    -- We leave out fields that only constructors set. The objects of both
    -- structs go away together. A field that holds the only pointer to an object
    -- has no other holder. Links between nodes and the ends of a list have rules of
    -- their own.
    sharable pl f = Set.notMember f (cxKept ctx) && Set.notMember f (cxOnce ctx) && not (ofList pl f)
    ofList pl f = Set.member f (cxLinks ctx) || Set.member f (cxEnds ctx) || (placeType ctx pl >>= pointee env) == Just (fst f)
    constant = \case
        Index i v -> not v && i /= "*"
        IndexAt _ -> False
        _         -> True
    structOf t = case t of
        Frame _ -> Nothing
        _       -> targetType ctx t >>= known
    structIn pl = placeType ctx pl >>= \ty -> if ctPointers ty == 0 && null (ctDims ty) then known (ctName ty) else Nothing
    known st = if Map.member st (envStructs env) then Just st else Nothing
    -- Each object on the way to a place with the steps from there, nearest
    -- first, following only constructor-kept ('cxKept') pointers so the path
    -- holds in every function. Also tracks whether none of them is ever null.
    -- The object tells us its type, even if the pointer is a @void *@.
    waysTo pl = go (4 :: Int) Set.empty [(pl, [], True)]
      where
        go n seen from
            | n <= 0 || null from = []
            | otherwise = [ (t, s ++ rest, whole) | (Place t s, rest, whole) <- from ] ++ go (n - 1) (seen <> Set.fromList [ t | (Place t _, _, _) <- from ])
                [ (next, Deref : s ++ rest, whole && maybe False (`Set.notMember` cleared) fld)
                | (Place t s, rest, whole) <- from, Set.notMember t seen
                , next <- Set.toList (Map.findWithDefault Set.empty t held <> named t)
                , let fld = fieldAt ctx next
                , maybe False (`Set.member` cxKept ctx) fld ]
        -- The place that an object is named after. Another object may be there now. If
        -- the name can mean several objects, we don't know which of them changed.
        named t = case t of
            Stored u@(Frame _) s _ -> Set.singleton (Place u s)
            Stored u s 0 | oneObject t, Set.member t (objectsOf (ownValueAt ctx facts (Place u s))) -> Set.singleton (Place u s)
            _ -> Set.empty

-- | Paths of two pointers that lead to the pointer at the end, such as
-- @ping->net@ in a @DHT@. Each of them has the fields of the first struct that
-- have the same pointer.
type Equals = Map (Text, [Step]) (Set [Step])

-- | Find the fields that have the same pointer as the struct behind another field.
-- We ask this wherever another function may see the struct. The pointers have to be
-- the same everywhere, so we only take what we know for sure. We leave out the
-- fields in @cleared@, which are null at some point, and structs that aren't
-- @visible@ to the other function.
--
-- If a constructor made the struct and stored the pointer (@given@), we already
-- looked at it there. The caller may not know the other fields of the struct. They
-- only matter if they changed since.
equalsIn :: Set (Text, Text) -> (Target -> Bool) -> (Target -> Text -> Bool) -> Ctx Text -> Facts -> Equals
equalsIn _ _ _ _ Unreached = Map.empty
equalsIn cleared visible given ctx facts@Facts{}
    | pmNull (fPoints facts) = Map.empty
    | otherwise = Map.fromListWith Set.intersection
        [ ((st, [Field f, Deref, Field g]), equal)
        | (o, obj) <- Map.toList (pmByObject (fPoints facts))
        , Set.notMember o (fGone facts)
        , Just st <- [structOf o]
        , let outerPtrs = pointers st
        , (StepKey [Field f], value) <- Map.toList obj
        , Set.null (ptDangling value)
        , Set.member (st, f) (cxKept ctx)
        , not (Set.null (ptTargets value)), objectsOf value /= Set.singleton (storedAt ctx o [Field f] 0)
        , visible o
        , Just inner <- [placeType ctx (Place o [Field f]) >>= pointee env]
        , let mv = sure value
        , g <- pointers inner
        , let there = mv >>= \p -> sure (ownValueAt ctx facts (Place (placeObject p) [Field g]))
              equal = Set.fromList
                [ [Field h]
                | h <- outerPtrs, h /= f
                , given o f && Map.notMember (mkStepKey [Field h]) obj || isJust there && sure (ownValueAt ctx facts (Place o [Field h])) == there ]
        ]
  where
    env = cxEnv ctx
    structOf o = case o of
        Frame _ -> Nothing
        _       -> targetType ctx o
    pointers st = [ f | Just fields <- [Map.lookup st (envStructs env)], (f, ty) <- Map.toList fields, Set.member (st, f) (cxKept ctx), Set.notMember (st, f) cleared, ctPointers (resolveType env ty) > 0, null (ctDims (resolveType env ty)) ]
    sure value = case Set.toList (ptTargets value) of
        [pl@(Place o _)] | one o, Set.null (ptDangling value) -> Just pl
        _                                                     -> Nothing
    one o = case o of
        Older _  -> False
        Within{} -> False
        _        -> True

-- | Combine equalities, intersecting target sets where both maps have the key.
bothEqual :: Equals -> Equals -> Equals
bothEqual = Map.unionWith Set.intersection

-- | Get the pairs of paths that have one name.
samePaths :: Equals -> [Same]
samePaths equals = [ Same st long short | ((st, long), shorts) <- Map.toList equals, Just short <- [Set.lookupMin shorts] ]

-- | Index the holders by the last field on the path to the object, which is
-- 'Nothing' for those that start at the object itself.
holdersByField :: Set Holder -> Map (Maybe Text) [Holder]
holdersByField hs = Map.fromListWith (++) [ (listToMaybe [ f | Field f <- reverse (hoObject h) ], [h]) | h <- Set.toList hs ]

-- | Get the places that held an object before the function started, with the
-- name of the object there. Some of them have another value by now.
sharedPlaces :: Ctx Text -> (Target, Dangling) -> [(Place, Target)]
sharedPlaces ctx (t0, d)
    | Map.null (cxHolders ctx) = []
    | otherwise =
        [ (Place o steps, storedAt ctx o steps 0)
        -- A callee that knows the type looked at the first ones itself.
        | (u, pre, h) <- [ (t, [], h) | atStart t, dgType d == "", h <- having Nothing ]
            -- Another node may have been the first one when a list node was stored in the
            -- other place.
            ++ [ x | t' <- t : nodesTo, atStart t', Stored u s _ <- [t'], f : _ <- [[ f | Field f <- reverse s ]], h <- having (Just f), x <- startOf u s h ]
        , structAt u pre == Just (hoStruct h)
        , let (o, steps) = follow u pre (hoPlace h)
        ]
  where
    t = case t0 of
        Older x -> x
        x       -> x
    -- The nodes before this one.
    nodesTo = case targetType ctx t of
        Just n | n /= "" -> takeWhile ((== Just n) . targetType ctx) (drop 1 (ledFrom t))
        _                -> []
    -- Nothing had an object that was made here.
    atStart = \case
        Stored u _ 0 -> atStart u
        Frame _      -> True
        _            -> False
    having f = Map.findWithDefault [] f (cxHolders ctx)
    structAt u pre
        | null pre  = targetType ctx u
        | otherwise = ctName . resolveType (cxEnv ctx) <$> placeType ctx (Place u pre)
    -- Go back from the object to the struct that the path starts at.
    startOf u s h = case break (== Deref) (reverse (hoObject h)) of
        (end, rest) -> case stripPrefix end (reverse s) of
            Just pre | null rest -> [(u, reverse pre, h)]
            Just []  | Stored u' s' _ <- u -> startOf u' s' h { hoObject = reverse (drop 1 rest) } >>= \(x, pre, _) -> [(x, pre, h)]
            _ -> []
    follow o pre steps = case break (== Deref) steps of
        (seg, _ : rest) -> follow (storedAt ctx o (pre ++ seg) 0) [] rest
        (seg, [])       -> (o, pre ++ seg)

-- | Check whether a function that freed these objects has to know which objects
-- another place holds, or which of them have two names ('samePaths', by the last
-- field of either name).
freesShared :: Ctx Text -> Map Text [Same] -> Map Target Dangling -> Bool
freesShared ctx twoNames freed = or
    [ twoNamed t || not (null (sharedPlaces ctx (t, d))) | (t, d) <- Map.toList freed ]
  where
    -- Look at each field on the path to the object. Either name may be the one that
    -- the function uses.
    twoNamed = \case
        Stored t steps _
            | Field g : pre <- reverse steps
            , any (\sm -> named t (reverse pre) sm (Field g)) (Map.findWithDefault [] g twoNames) -> True
            | otherwise -> twoNamed t
        Within _ _ t     -> twoNamed t
        Older t          -> twoNamed t
        _                -> False
    named t pre sm g = saShort sm == [g] && structAt t pre == Just (saStruct sm) || case (t, saLong sm) of
        (Stored u steps _, [f, Deref, g']) | g' == g, null pre, f' : pre' <- reverse steps, f' == f -> structAt u (reverse pre') == Just (saStruct sm)
        _                                                                                          -> False
    structAt u pre
        | null pre  = targetType ctx u
        | otherwise = ctName . resolveType (cxEnv ctx) <$> placeType ctx (Place u pre)

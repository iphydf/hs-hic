{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE MagicHash         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE StrictData        #-}

-- | Objects, places and facts of the lifetimes check, and the summaries of functions.
module Language.Hic.Refined.Lifetimes.Types
    ( ptrEq
    , Target (.., Frame, Stored, Made, Given, Older, Within)
    , Place (.., Place)
    , StepKey (StepKey)
    , mkStepKey
    , stepKeySteps
    , placeStepKey
    , mkPlace
    , PlaceMap (..)
    , pmEmpty
    , pmNull
    , pmLookup
    , pmMember
    , pmNotMember
    , pmInsert
    , pmDeleteObject
    , pmAdjustObject
    , pmAdjustPlace
    , pmInObject
    , pmObjectNull
    , pmObjects
    , pmKeys
    , pmKeysSet
    , pmElems
    , pmToList
    , pmFromList
    , pmFromListWith
    , pmMap
    , pmMapWithKey
    , pmFilterWithKey
    , pmFilterObjects
    , pmUnion
    , pmUnionWith
    , pmAny
    , pmMapObjects
    , placeObject
    , Dangling (..)
    , Pointer (..)
    , pointingTo
    , Facts (..)
    , GuardRhs (..)
    , Guard (..)
    , Comparison (..)
    , Taken (..)
    , Frees (..)
    , Leaves (..)
    , Holder (..)
    , Root (..)
    , Fresh
    , Uses (..)
    , Apart (..)
    , Source (..)
    , Gives (..)
    , Summary (..)
    , ClientFrees (..)
    , Returns (..)
    , builtinFrees
    , builtinCreates
    , Ctx (..)
    , Steps (..)
    , Failure (..)
    ) where

import           Data.Hashable                         (hashWithSalt)
import qualified Data.List                             as List
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import           Data.Set                              (Set)
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           GHC.Exts                              (isTrue#,
                                                        reallyUnsafePtrEquality#)
import           Language.Cimple                       (Lexeme (..))
import qualified Language.Cimple                       as C
import           Language.Hic.Core.Errors              (CountBreak (..),
                                                        ListBreak, NullUse (..))
import           Language.Hic.Refined.BufferSize       (Counted (..),
                                                        Known (..))
import           Language.Hic.Refined.BufferSize.Env   (CType (..), Env (..))
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Chains           (Chain (..))
import           Language.Hic.Refined.Counted          (Trim (..))
import           Language.Hic.Refined.Effects          (Loc (..), Summaries)
import           Language.Hic.Refined.Linked           (Flagged (..),
                                                        Linked (..))
import           Language.Hic.Refined.SameObjects      (Same (..))


-- | Fast strict pointer-equality test. Only valid as a positive short-circuit
-- (returning 'True' implies structural equality; 'False' is conservative).
ptrEq :: a -> a -> Bool
ptrEq !a !b = isTrue# (reallyUnsafePtrEquality# a b)
{-# INLINE ptrEq #-}

-- | Abstract name for an object a pointer may point into, identifying its
-- origin (the allocating call or the place holding a pointer to it). Each
-- base name denotes the most recent object from that origin, while 'Older'
-- summarises all earlier ones, keeping the set of names bounded in loops.
-- Each constructor carries an unpacked structural hash so 'Eq' and 'Ord'
-- reject unequal targets in O(1) without walking deep 'Stored' chains.
data Target
    = Frame# {-# UNPACK #-} !Int Text
      -- ^ Storage of a local variable, parameter, or global.
    | Stored# {-# UNPACK #-} !Int Target [Step] {-# UNPACK #-} !Int
      -- ^ Object pointed to by the pointer at the given steps inside another
      -- object, either at function entry (@0@) or after a modification at
      -- the given source position.
    | Made# {-# UNPACK #-} !Int {-# UNPACK #-} !Int
      -- ^ Memory allocated at a call, identified from the call source position.
    | Given# {-# UNPACK #-} !Int {-# UNPACK #-} !Int Root [Step]
      -- ^ New memory stored into a place at a call, identified from the call
      -- source position and the callee place name.
    | Older# {-# UNPACK #-} !Int Target
      -- ^ Summary of all objects from the same origin prior to the latest.
    | Within# {-# UNPACK #-} !Int Text (Maybe [Step]) Target
      -- ^ Object reached from another (the result of an unsummarised call,
      -- or a node further along a recursive structure such as a list),
      -- optionally recording the steps to the last followed pointer. The
      -- 'Text' is the pointee type name (@""@ for byte/@void@ or unknown);
      -- the object either has that type or contains it by value.

tgHash :: Target -> Int
tgHash = \case
    Frame# h _      -> h
    Stored# h _ _ _ -> h
    Made# h _       -> h
    Given# h _ _ _  -> h
    Older# h _      -> h
    Within# h _ _ _ -> h
{-# INLINE tgHash #-}

hashMaybeSteps :: Int -> Maybe [Step] -> Int
hashMaybeSteps h Nothing   = hashWithSalt h (0 :: Int)
hashMaybeSteps h (Just ss) = stepsHash (hashWithSalt h (1 :: Int)) ss

rootHash :: Root -> Int
rootHash = \case
    Param k    -> hashWithSalt 21 k
    Global g   -> hashWithSalt 22 g
    Asked g ks -> List.foldl' hashWithSalt (hashWithSalt 23 g) ks
    Result     -> hashWithSalt (24 :: Int) ()

pattern Frame :: Text -> Target
pattern Frame v <- Frame# _ v
  where Frame v = Frame# (hashWithSalt 1 v) v

pattern Stored :: Target -> [Step] -> Int -> Target
pattern Stored t s k <- Stored# _ t s k
  where Stored t s k = Stored# (hashWithSalt (stepsHash (hashWithSalt 2 (tgHash t)) s) k) t s k

pattern Made :: Int -> Target
pattern Made k <- Made# _ k
  where Made k = Made# (hashWithSalt 3 k) k

pattern Given :: Int -> Root -> [Step] -> Target
pattern Given k r s <- Given# _ k r s
  where Given k r s = Given# (stepsHash (hashWithSalt (hashWithSalt 4 k) (rootHash r)) s) k r s

pattern Older :: Target -> Target
pattern Older t <- Older# _ t
  where Older t = Older# (hashWithSalt 5 (tgHash t)) t

pattern Within :: Text -> Maybe [Step] -> Target -> Target
pattern Within ty ms t <- Within# _ ty ms t
  where Within ty ms t = Within# (hashWithSalt (hashMaybeSteps (hashWithSalt 6 ty) ms) (tgHash t)) ty ms t

{-# COMPLETE Frame, Stored, Made, Given, Older, Within #-}

instance Show Target where
    showsPrec d = \case
        Frame# _ v        -> showParen (d > 10) $ showString "Frame " . showsPrec 11 v
        Stored# _ t s k   -> showParen (d > 10) $ showString "Stored " . showsPrec 11 t . showChar ' ' . showsPrec 11 s . showChar ' ' . showsPrec 11 k
        Made# _ k         -> showParen (d > 10) $ showString "Made " . showsPrec 11 k
        Given# _ k r s    -> showParen (d > 10) $ showString "Given " . showsPrec 11 k . showChar ' ' . showsPrec 11 r . showChar ' ' . showsPrec 11 s
        Older# _ t        -> showParen (d > 10) $ showString "Older " . showsPrec 11 t
        Within# _ ty ms t -> showParen (d > 10) $ showString "Within " . showsPrec 11 ty . showChar ' ' . showsPrec 11 ms . showChar ' ' . showsPrec 11 t

instance Eq Target where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | tgHash a /= tgHash b = False
        | otherwise = eqTarget a b
    {-# INLINE (==) #-}

eqTarget :: Target -> Target -> Bool
eqTarget (Frame# _ a) (Frame# _ b)             = a == b
eqTarget (Stored# _ t s k) (Stored# _ t' s' k') = k == k' && eqSteps s s' && t == t'
eqTarget (Made# _ a) (Made# _ b)               = a == b
eqTarget (Given# _ k r s) (Given# _ k' r' s')  = k == k' && r == r' && eqSteps s s'
eqTarget (Older# _ a) (Older# _ b)             = a == b
eqTarget (Within# _ ty ms t) (Within# _ ty' ms' t') = ty == ty' && ms == ms' && t == t'
eqTarget _ _                                   = False

instance Ord Target where
    compare a b
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = case compare (tgHash a) (tgHash b) of
            EQ -> cmpTarget a b
            o  -> o
    {-# INLINE compare #-}

cmpTarget :: Target -> Target -> Ordering
cmpTarget (Frame# _ a) (Frame# _ b)             = compare a b
cmpTarget (Stored# _ t s k) (Stored# _ t' s' k') = compare k k' <> cmpSteps s s' <> compare t t'
cmpTarget (Made# _ a) (Made# _ b)               = compare a b
cmpTarget (Given# _ k r s) (Given# _ k' r' s')  = compare k k' <> compare r r' <> cmpSteps s s'
cmpTarget (Older# _ a) (Older# _ b)             = compare a b
cmpTarget (Within# _ ty ms t) (Within# _ ty' ms' t') = compare ty ty' <> compare ms ms' <> compare t t'
cmpTarget a b = compare (tgTag a) (tgTag b)
  where
    tgTag :: Target -> Int
    tgTag = \case
        Frame#{}  -> 0
        Stored#{} -> 1
        Made#{}   -> 2
        Given#{}  -> 3
        Older#{}  -> 4
        Within#{} -> 5

-- | A memory location within an object, addressed by steps from its start.
-- A variable itself is the place with an empty step list in its 'Frame'.
-- Ordered by 'Target' first and then by unpacked step-list hash (matching
-- 'Ord StepKey'), so distinct places in the same object reject in O(1) and
-- 'PlaceMap' keys ('pmKeys') are strictly ascending for 'pmKeysSet'.
data Place = Place# {-# UNPACK #-} !Int Target [Step]

pattern Place :: Target -> [Step] -> Place
pattern Place t s <- Place# _ t s
  where Place t s = Place# (stepsHash 7 s) t s

{-# COMPLETE Place #-}

instance Show Place where
    showsPrec d (Place# _ t s) = showParen (d > 10) $ showString "Place " . showsPrec 11 t . showChar ' ' . showsPrec 11 s

instance Eq Place where
    a@(Place# h t s) == b@(Place# h' t' s')
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | h /= h' = False
        | otherwise = t == t' && eqSteps s s'
    {-# INLINE (==) #-}

instance Ord Place where
    compare a@(Place# h t s) b@(Place# h' t' s')
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = case compare t t' of
            EQ -> case compare h h' of
                EQ -> cmpSteps s s'
                o  -> o
            o  -> o
    {-# INLINE compare #-}

-- | Hashed step list used as the inner key of 'PlaceMap' so distinct fields
-- within the same object reject in O(1) without walking @[Step]@.
data StepKey = StepKey# {-# UNPACK #-} !Int [Step]

pattern StepKey :: [Step] -> StepKey
pattern StepKey s <- StepKey# _ s
  where StepKey s = StepKey# (stepsHash 7 s) s

{-# COMPLETE StepKey #-}

instance Show StepKey where
    showsPrec d (StepKey# _ s) = showParen (d > 10) $ showString "StepKey " . showsPrec 11 s

mkStepKey :: [Step] -> StepKey
mkStepKey = StepKey
{-# INLINE mkStepKey #-}

stepKeySteps :: StepKey -> [Step]
stepKeySteps (StepKey# _ s) = s
{-# INLINE stepKeySteps #-}

placeStepKey :: Place -> StepKey
placeStepKey (Place# h _ s) = StepKey# h s
{-# INLINE placeStepKey #-}

mkPlace :: Target -> StepKey -> Place
mkPlace t (StepKey# h s) = Place# h t s
{-# INLINE mkPlace #-}

instance Eq StepKey where
    a@(StepKey# h s) == b@(StepKey# h' s')
        | ptrEq a b = True
        | h /= h' = False
        | otherwise = eqSteps s s'
    {-# INLINE (==) #-}

instance Ord StepKey where
    compare a@(StepKey# h s) b@(StepKey# h' s')
        | ptrEq a b = EQ
        | otherwise = case compare h h' of
            EQ -> cmpSteps s s'
            o  -> o
    {-# INLINE compare #-}

-- | Two-level map from 'Place' to @a@, indexed by 'Target' first and then by
-- hashed step list ('StepKey'). Each 'Target' is stored once so lookups compare
-- equal targets at most once, 'pmInObject' is a single O(log N) lookup, and
-- joins short-circuit unmodified objects in O(1) via pointer equality.
-- Invariant: every inner map is non-empty.
newtype PlaceMap a = PlaceMap { pmByObject :: Map Target (Map StepKey a) }
    deriving (Show)

instance Eq a => Eq (PlaceMap a) where
    PlaceMap a == PlaceMap b
        | ptrEq a b = True
        | Map.size a /= Map.size b = False
        | otherwise = Map.isSubmapOfBy eqInner a b
      where
        eqInner m1 m2
            | ptrEq m1 m2 = True
            | otherwise = m1 == m2
    {-# INLINE (==) #-}

pmEmpty :: PlaceMap a
pmEmpty = PlaceMap Map.empty

pmNull :: PlaceMap a -> Bool
pmNull (PlaceMap m) = Map.null m
{-# INLINE pmNull #-}

pmLookup :: Place -> PlaceMap a -> Maybe a
pmLookup (Place# h t s) (PlaceMap m) = Map.lookup t m >>= Map.lookup (StepKey# h s)
{-# INLINE pmLookup #-}

pmMember :: Place -> PlaceMap a -> Bool
pmMember (Place# h t s) (PlaceMap m) = maybe False (Map.member (StepKey# h s)) (Map.lookup t m)
{-# INLINE pmMember #-}

pmNotMember :: Place -> PlaceMap a -> Bool
pmNotMember pl pm = not (pmMember pl pm)
{-# INLINE pmNotMember #-}

pmInsert :: Place -> a -> PlaceMap a -> PlaceMap a
pmInsert (Place# h t s) v (PlaceMap m) = PlaceMap (Map.alter ins t m)
  where
    sk = StepKey# h s
    ins Nothing      = Just (Map.singleton sk v)
    ins (Just inner) = Just (Map.insert sk v inner)
{-# INLINE pmInsert #-}

pmDeleteObject :: Target -> PlaceMap a -> PlaceMap a
pmDeleteObject t (PlaceMap m) = PlaceMap (Map.delete t m)
{-# INLINE pmDeleteObject #-}

pmAdjustObject :: (Map StepKey a -> Map StepKey a) -> Target -> PlaceMap a -> PlaceMap a
pmAdjustObject f t (PlaceMap m) = PlaceMap (Map.update upd t m)
  where
    upd inner = let inner' = f inner in if Map.null inner' then Nothing else Just inner'
{-# INLINE pmAdjustObject #-}

pmAdjustPlace :: (a -> a) -> Place -> PlaceMap a -> PlaceMap a
pmAdjustPlace f (Place# h t s) (PlaceMap m) = PlaceMap (Map.adjust (Map.adjust f (StepKey# h s)) t m)
{-# INLINE pmAdjustPlace #-}

pmInObject :: Target -> PlaceMap a -> Map StepKey a
pmInObject t (PlaceMap m) = Map.findWithDefault Map.empty t m
{-# INLINE pmInObject #-}

pmObjectNull :: Target -> PlaceMap a -> Bool
pmObjectNull t (PlaceMap m) = Map.notMember t m
{-# INLINE pmObjectNull #-}

pmObjects :: PlaceMap a -> [Target]
pmObjects (PlaceMap m) = Map.keys m
{-# INLINE pmObjects #-}

pmKeys :: PlaceMap a -> [Place]
pmKeys (PlaceMap m) = [ Place# h t s | (t, inner) <- Map.toList m, StepKey# h s <- Map.keys inner ]

pmKeysSet :: PlaceMap a -> Set Place
pmKeysSet pm = Set.fromDistinctAscList (pmKeys pm)

pmElems :: PlaceMap a -> [a]
pmElems (PlaceMap m) = [ v | inner <- Map.elems m, v <- Map.elems inner ]

pmToList :: PlaceMap a -> [(Place, a)]
pmToList (PlaceMap m) = [ (Place# h t s, v) | (t, inner) <- Map.toList m, (StepKey# h s, v) <- Map.toList inner ]

pmFromList :: [(Place, a)] -> PlaceMap a
pmFromList = List.foldl' (\acc (pl, v) -> pmInsert pl v acc) pmEmpty

pmFromListWith :: (a -> a -> a) -> [(Place, a)] -> PlaceMap a
pmFromListWith f = List.foldl' (\acc (Place# h t s, v) -> PlaceMap (Map.alter (ins (StepKey# h s) v) t (pmByObject acc))) pmEmpty
  where
    ins sk v Nothing      = Just (Map.singleton sk v)
    ins sk v (Just inner) = Just (Map.insertWith f sk v inner)

pmMap :: (a -> b) -> PlaceMap a -> PlaceMap b
pmMap f (PlaceMap m) = PlaceMap (Map.map (Map.map f) m)

pmMapWithKey :: (Place -> a -> b) -> PlaceMap a -> PlaceMap b
pmMapWithKey f (PlaceMap m) = PlaceMap (Map.mapWithKey (\t -> Map.mapWithKey (f . mkPlace t)) m)

pmFilterWithKey :: (Place -> a -> Bool) -> PlaceMap a -> PlaceMap a
pmFilterWithKey p (PlaceMap m) = PlaceMap (Map.mapMaybeWithKey go m)
  where
    go t inner =
        let inner' = Map.filterWithKey (p . mkPlace t) inner
        in if Map.null inner' then Nothing else Just inner'

pmFilterObjects :: (Target -> Bool) -> PlaceMap a -> PlaceMap a
pmFilterObjects p (PlaceMap m) = PlaceMap (Map.filterWithKey (\t _ -> p t) m)

pmUnion :: PlaceMap a -> PlaceMap a -> PlaceMap a
pmUnion pa@(PlaceMap a) pb@(PlaceMap b)
    | ptrEq a b = pa
    | Map.null a = pb
    | Map.null b = pa
    | otherwise = PlaceMap (Map.unionWith innerUnion a b)
  where
    innerUnion ma mb
        | ptrEq ma mb = ma
        | otherwise = Map.union ma mb

pmUnionWith :: (a -> a -> a) -> PlaceMap a -> PlaceMap a -> PlaceMap a
pmUnionWith f pa@(PlaceMap a) pb@(PlaceMap b)
    | Map.null a = pb
    | Map.null b = pa
    | otherwise = PlaceMap (Map.unionWith (Map.unionWith f) a b)

pmAny :: (a -> Bool) -> PlaceMap a -> Bool
pmAny p (PlaceMap m) = any (any p) m

pmMapObjects :: (Target -> Target) -> (a -> a -> a) -> (a -> a) -> PlaceMap a -> PlaceMap a
pmMapObjects fObj combine fVal pm@(PlaceMap m)
    | Map.null m = pm
    | otherwise = PlaceMap (Map.foldlWithKey' step Map.empty m)
  where
    step acc t inner =
        let t' = fObj t
            inner' = Map.map fVal inner
        in Map.insertWith (Map.unionWith combine) t' inner' acc

placeObject :: Place -> Target
placeObject (Place t _) = t

-- | Provenance of a dangling-pointer mark. Records the freed object when
-- known, and whether the free is unconditional or contingent on a
-- reallocation returning non-null (a failed reallocation keeps the old
-- memory).
data Dangling = Dangling
    { dgFreed  :: Maybe Target
      -- ^ Freed object or 'Nothing' when imported from callee 'suLeaves'.
    , dgUnless :: Maybe Target
      -- ^ Reallocation result target if the free only occurs when that
      -- result is non-null; 'Nothing' for an unconditional free.
    , dgTold   :: Bool
      -- ^ Whether a callee has already reported this place as left
      -- dangling.
    , dgLeft   :: Bool
      -- ^ Whether the array entry owning the freed object was trimmed from
      -- the array.
    , dgAlong  :: Bool
      -- ^ Whether this free came from a truncated @fsAlong@ summary (so
      -- 'Within' targets must propagate transitively to callers).
    , dgType   :: Text
      -- ^ Type of the freed object as reported by the callee, or @""@ if
      -- unknown. The target itself has no type if it's reached through a
      -- @void *@.
    , dgHeld   :: Bool
      -- ^ Whether the place held the object since before the function started
      -- ('Holder'). The path to it may go through an object that was freed.
    }
    deriving (Show)

instance Eq Dangling where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise = dgTold a == dgTold b && dgLeft a == dgLeft b && dgAlong a == dgAlong b
            && dgHeld a == dgHeld b && dgType a == dgType b && dgFreed a == dgFreed b && dgUnless a == dgUnless b
    {-# INLINE (==) #-}

instance Ord Dangling where
    compare a b
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = compare (dgTold a) (dgTold b)
            <> compare (dgLeft a) (dgLeft b)
            <> compare (dgAlong a) (dgAlong b)
            <> compare (dgHeld a) (dgHeld b)
            <> compare (dgType a) (dgType b)
            <> compare (dgFreed a) (dgFreed b)
            <> compare (dgUnless a) (dgUnless b)
    {-# INLINE compare #-}

-- | Abstract pointer value: target places, dangling reasons, and cursor names
-- known to trail this pointer. A pointer read from an object field stays ahead
-- of variables and places pointing to that object until those variables or
-- places change.
data Pointer = Pointer
    { ptTargets  :: Set Place
    , ptDangling :: Set Dangling
    , ptAhead    :: Set Text
    , ptNull     :: Bool
      -- ^ Whether it may also be null because null was stored in it.
    }
    deriving (Show)

instance Eq Pointer where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise = ptNull a == ptNull b
            && eqPtr (ptTargets a) (ptTargets b)
            && eqPtr (ptDangling a) (ptDangling b)
            && eqPtr (ptAhead a) (ptAhead b)
    {-# INLINE (==) #-}

-- | Union of two pointer values; an empty target set (e.g. null) is the
-- identity for 'ptAhead'.
instance Semigroup Pointer where
    a@(Pointer ta da aa na) <> b@(Pointer tb db ab nb)
        | ptrEq a b = a
        | otherwise = Pointer
            (if ptrEq ta tb then ta else ta <> tb)
            (if ptrEq da db then da else da <> db)
            ahead
            (na || nb)
      where
        ahead
            | ptrEq aa ab = aa
            | Set.null ta && Set.null tb =
                if Set.null aa then ab
                else if Set.null ab then aa
                else Set.intersection aa ab
            | Set.null ta = ab
            | Set.null tb = aa
            | otherwise = Set.intersection aa ab

-- | Empty pointer value (pointing nowhere, e.g. null).
instance Monoid Pointer where
    mempty = pointingTo Set.empty

pointingTo :: Set Place -> Pointer
pointingTo ts = Pointer ts Set.empty Set.empty False

data Facts
    = Unreached
    | Facts
        { fPoints    :: PlaceMap Pointer
          -- ^ Places explicitly assigned a value or marked dangling.
        , fWhole     :: PlaceMap (Set Int)
          -- ^ Places overwritten as a whole (e.g. whole-struct assignment or
          -- zeroing), mapped to the modification positions (@0@ for entry).
        , fFreed     :: Map Target Dangling
          -- ^ Objects freed on some path here, used for summaries, path
          -- joins, reallocation settlement, and indexed element retirement.
        , fMoved     :: PlaceMap Pointer
          -- ^ Values of indexed elements from before the index variable
          -- changed, keyed at wildcard indices (@*@), or at 'pastIndex' if it
          -- only moved on. Consulted by 'leftoversAt', 'heldObjects',
          -- 'calleeFollows', 'eachElement', and 'heldBefore'.
        , fSame      :: Map Text (Set Text)
          -- ^ Equivalence classes (excluding self) of variables that hold
          -- copies of one another.
        , fBehind    :: Map Text (Set Target)
          -- ^ Objects freed through a cursor (variable or path) while it
          -- only advanced forward. Reads through pointers ahead of that
          -- cursor exclude these objects.
        , fGuards    :: Set (Set Taken)
          -- ^ Disjunction of path-condition conjunctions reaching this
          -- point. Current-value comparisons stay active until modified;
          -- entry-value comparisons are retained for the function summary.
        , fStale     :: Set Text
          -- ^ Compared path names ('cxCompared') with values that may have
          -- changed along some path.
        , fCopied    :: Map Target (Set Target)
          -- ^ Newly allocated memory from a reallocation mapped to the
          -- source object(s) it copied. Unwritten places in the copy inherit
          -- values from the corresponding places in the source(s).
        , fRelocated :: Set Target
          -- ^ Set of objects a reallocation moved on some path. The new memory
          -- retains the old object name and places. Pre-move pointers now point
          -- to the 'Older' object.
        , fAbsent    :: Set Target
          -- ^ Objects proven absent on every path here because the
          -- unmodified pointer naming each was observed to be null.
        , fGone      :: Set Target
          -- ^ Objects unconditionally freed on every path here. Places
          -- inside these objects are not marked dangling.
        , fVia       :: Map Text (Map Place (Set Dangling))
          -- ^ Dangling marks placed on fields of an object by a free through
          -- a cursor pointing to it, excluding marks also produced another
          -- way. Removed when that enclosing object is freed for good.
        , fFrom      :: Map Text (Set Text, Text)
          -- ^ Variables read from a list link (e.g. @p = pp->next@), mapped
          -- to the cursor names of the node pointer (@pp@) and the link
          -- field name. Cleared when either variable or any link of that
          -- field changes.
        , fLoose     :: Map Text (Text, Set Target, Path)
          -- ^ Map from loose-node pointers to link field name, target node(s),
          -- and path. A loose node had an incoming link in a permanently freed
          -- node.
        , fLeftAlong :: Map Target Dangling
          -- ^ Prefix targets from truncated @lvAlong@ callee summaries where
          -- reachable descendants may hold a dangling pointer. Carried across
          -- intermediate wrappers that never name places below the prefix.
        , fPopped    :: Set (Target, Step)
          -- ^ @(arrayObject, indexStep)@ slots of a 'safePopPairs' array where
          -- the entry-time element has been removed from the live prefix on
          -- every path reaching these facts (and not written back into the
          -- array).
        , fResults   :: Set Int
          -- ^ Calls with a 'resultPlace' here.
        , fHanded    :: Set Target
          -- ^ Counted objects that we gave to the releaser or to a function that may
          -- free them, on every path to here. The releaser may keep it for later.
        , fDetached  :: Set (Target, Either Target Place, Linked)
          -- ^ @(holder, node, list)@ triples where @node@ has been detached
          -- from @holder@'s doubly linked list on every path to here.
        }
    deriving (Show)

eqPtr :: Eq a => a -> a -> Bool
eqPtr !a !b = ptrEq a b || a == b
{-# INLINE eqPtr #-}

instance Eq Facts where
    Unreached == Unreached = True
    a@Facts{} == b@Facts{}
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise =
            eqPtr (fPoints a) (fPoints b)
            && eqPtr (fGuards a) (fGuards b)
            && eqPtr (fFreed a) (fFreed b)
            && eqPtr (fWhole a) (fWhole b)
            && eqPtr (fMoved a) (fMoved b)
            && eqPtr (fGone a) (fGone b)
            && eqPtr (fBehind a) (fBehind b)
            && eqPtr (fSame a) (fSame b)
            && eqPtr (fStale a) (fStale b)
            && eqPtr (fAbsent a) (fAbsent b)
            && eqPtr (fPopped a) (fPopped b)
            && eqPtr (fCopied a) (fCopied b)
            && eqPtr (fRelocated a) (fRelocated b)
            && eqPtr (fVia a) (fVia b)
            && eqPtr (fFrom a) (fFrom b)
            && eqPtr (fLoose a) (fLoose b)
            && eqPtr (fLeftAlong a) (fLeftAlong b)
            && eqPtr (fResults a) (fResults b)
            && eqPtr (fHanded a) (fHanded b)
            && eqPtr (fDetached a) (fDetached b)
    _ == _ = False

-- | Right-hand side of a caller-visible 'Guard': either an integer constant or
-- another caller-visible value.
data GuardRhs
    = Const Integer
    | At Root [Step]
    deriving (Show, Eq, Ord)

-- | A comparison of a caller-visible value against a constant or another
-- caller-visible value, identified by 'Root' and access steps (empty for a
-- direct parameter value).
data Guard = Guard
    { gdRoot  :: Root
    , gdSteps :: [Step]
    , gdOp    :: Comparison
    , gdValue :: GuardRhs
    }
    deriving (Show, Eq, Ord)

-- | Relational operators for comparing two values (or a value and a constant).
data Comparison = Equal | NotEqual | Below | AtMost | Above | AtLeast
    deriving (Show, Eq, Ord)

-- | A comparison along a path against either an integer constant or another
-- path. Each operand records up to two names: the local path (valid until
-- modified, including synthetic call-result paths) and the caller-visible
-- entry name (if any).
data Taken = Taken
    { tkNow   :: Maybe Path
    , tkStart :: Maybe (Root, [Step])
    , tkOp    :: Comparison
    , tkRhs   :: Either Integer (Maybe Path, Maybe (Root, [Step]))
    }
    deriving (Show, Eq, Ord)

-- | An object freed by a function, identified by its 'Root' and the access
-- steps to the pointer holding it.
data Frees = Frees
    { fsRoot       :: Root
    , fsSteps      :: [Step]
    , fsType       :: Text
      -- ^ Pointee type of the freed object (@""@ for byte/@void@ or
      -- unknown).
    , fsUnlessNull :: Bool
      -- ^ 'True' if the free occurs only when the return value is non-null
      -- (e.g. reallocation).
    , fsSure       :: Bool
      -- ^ 'True' if every exit path unconditionally frees the object.
    , fsLeft       :: Bool
      -- ^ 'True' if the array entry holding the object was trimmed from the
      -- array.
    , fsAlong      :: Bool
      -- ^ 'True' if the path was truncated at 'maxSummaryFields' or came from
      -- a 'Within' target, so the free may cover any object of compatible
      -- 'fsType' reachable at or below @(fsRoot, fsSteps)@.
    , fsLast       :: Maybe [Step]
      -- ^ Steps to the last followed pointer of an 'fsAlong' free, if known.
    }
    deriving (Show, Eq, Ord)

-- | A caller-visible place that a function leaves pointing into an object it
-- freed, identified by its 'Root' and access steps (with wildcard index @"*"@
-- for arbitrary array elements).
data Leaves = Leaves
    { lvRoot       :: Root
    , lvSteps      :: [Step]
    , lvUnlessNull :: Bool
      -- ^ 'True' if the place dangles only when the return value is
      -- non-null.
    , lvTold       :: Bool
      -- ^ 'True' if this leftover dangling place has already been reported.
    , lvAlong      :: Bool
      -- ^ 'True' if the path was truncated at 'maxSummaryFields', covering all
      -- pointer places reachable below @(lvRoot, lvSteps)@.
    , lvHeld       :: Bool
      -- ^ See 'dgHeld'.
    }
    deriving (Show, Eq, Ord)

-- | Roots of caller-visible places: 0-based parameter indices, globals, pure
-- lookup calls on parameters, or the returned value.
data Root
    = Param Int
    | Global Text
    | Asked Text [Int]
      -- ^ Result of a pure lookup function ('lookups') applied to the given
      -- parameter indices.
    | Result
      -- ^ The value a call returns. Only 'Gives' have it.
    deriving (Show, Eq, Ord)

-- | Name of an object that a function allocated: 'Nothing' if it's what the
-- function returns, or else one of the places that hold it. Places given the
-- same object have the same name.
type Fresh = Maybe (Root, [Step])

-- | A caller-visible place that a function dereferences before overwriting.
-- When 'usAlong' is 'True' (such as linked-list traversal), we also follow all
-- places in target objects.
data Uses = Uses
    { usRoot  :: Root
    , usSteps :: [Step]
    , usAlong :: Bool
    }
    deriving (Show, Eq, Ord)

-- | A pointer that a function uses from a variable after it freed something
-- reached from another parameter or global. The function takes them to be two
-- objects, so callers have to check that they are.
data Apart = Apart
    { apRoot  :: Root
    , apSteps :: [Step]
      -- ^ Steps from 'apRoot' to the place of the pointer.
    , apFreed :: Frees
    }
    deriving (Show, Eq, Ord)

-- | Value stored into a caller-visible place by function exit, expressed in
-- caller terms.
data Source
    = FromStart Root [Step] [Step]
      -- ^ Value another place held at function entry: its root, steps to
      -- that place, and offset steps into the pointed-to object.
    | FromPopped Root [Step] [Step]
      -- ^ Like 'FromStart', but copied from a 'safePopPairs' array slot that
      -- was removed from the array's live prefix on every exit path.
    | New Fresh [Step]
      -- ^ Fresh memory allocated by the callee with offset steps into it.
    | CopyOf Fresh [Step] Root [Step]
      -- ^ Like 'New', for memory copied (via reallocation) from the object the
      -- given place pointed to at function entry.
    | Beyond Root [Step] Text (Maybe [Step]) [Step]
      -- ^ Object further along a structure such as a list. We start from the
      -- object that a place pointed to at function entry. The fields are the
      -- place, the type of the object, the steps to the last followed pointer
      -- if we know them, and offset steps into the object.
    | AddressOf Text [Step]
      -- ^ Global variable with the steps to a place in it.
    | Other
      -- ^ Any object without a name in the summary.
    deriving (Show, Eq, Ord)

-- | Values a function may store into a caller-visible place.
data Gives = Gives
    { gvRoot  :: Root
    , gvSteps :: [Step]
    , gvFrom  :: [Source]
    }
    deriving (Show, Eq, Ord)

-- | Two places that hold the same object, as seen from a struct that leads to
-- both. For example, @r->peer.conn = r->main;@ gives a @Root@ with @main@ and
-- @peer.conn@.
data Holder = Holder
    { hoStruct :: Text
    , hoObject :: [Step]
      -- ^ Steps to the place that the object is freed through. Empty if the
      -- struct is the object itself, such as in @d->net->object = d;@.
    , hoPlace  :: [Step]
      -- ^ Steps to the other place.
    , hoField  :: (Text, Text)
      -- ^ The field that the other place is.
    }
    deriving (Show, Eq, Ord)

-- | Inter-procedural summary of a function's lifetime effects: freed memory,
-- places left dangling, places dereferenced, values written to
-- caller-visible places, whole-place overwrites on all exits, return-pointer
-- provenance, list unlinks, spared objects, relocations, and per-guard
-- specialised summaries.
data Summary = Summary
    { suFrees   :: [Frees]
    , suLeaves  :: [Leaves]
    , suUses    :: [Uses]
    , suApart   :: [Apart]
    , suGives   :: [Gives]
    , suTypes   :: Map (Root, [Step]) Text
      -- ^ Types of the new objects in 'suGives' and 'suMoves', by name. Callers may
      -- only see a @void *@ on the way to them.
    , suWhole   :: [(Root, [Step])]
    , suReturns :: Maybe Returns
    , suUnlinks :: [(Int, Int, Linked)]
      -- ^ Nodes unlinked from a list and freed: @(listParam, nodeParam,
      -- listDescriptor)@ ('Language.Hic.Refined.Linked').
    , suDetaches :: [(Int, Int, Linked)]
      -- ^ Nodes detached from a list without freeing: @(listParam, nodeParam,
      -- listDescriptor)@ ('Language.Hic.Refined.Linked').
    , suSpared  :: [(Root, [Step])]
      -- ^ Caller-visible objects freed on some exit paths and untouched on
      -- all others. Any write inside such an object dies with the freed
      -- path, so surviving callers see it unchanged.
    , suMoves   :: [(Root, [Step], Bool)]
      -- ^ Parameter-rooted places where a reallocation moved the memory. When
      -- the flag is 'True', the path was truncated at 'maxSummaryFields' and
      -- covers any object strictly below @(root, steps)@. Pre-call pointers
      -- into the old memory now dangle.
    , suPopped  :: [(Root, [Step])]
      -- ^ Concrete 'safePopPairs' array slots removed from the live prefix on
      -- every exit of this summary.
    , suWays    :: [([[Guard]], Maybe (Comparison, Integer), Int, Summary)]
      -- ^ Path-specialised summaries partitioned by guard disjunction and
      -- returned constant, when exit paths differ. Entries with identical
      -- summaries share the same group index ('Int').
    }
    deriving (Show, Eq)

-- | Objects that a client callback may free by calling a public function.
data ClientFrees = ClientFrees
    { clMeets :: Set Text
      -- ^ Functions that may call a client callback, directly or indirectly.
    , clTypes :: Set Text
      -- ^ Types of the objects that public functions free.
    }
    deriving (Show, Eq)

-- | Known provenance of a function's returned pointer. An empty 'Returns'
-- ('mempty') means the function returns only null.
data Returns = Returns
    { rsNew     :: Set [Step]
      -- ^ Offsets into freshly allocated memory that the return value may have.
      -- Empty if it doesn't point to any.
    , rsPlaces  :: Set (Root, [Step], [Step])
      -- ^ Caller objects the return value may point into: @(root,
      -- stepsToPointerPlace, offsetStepsInObject)@.
    , rsCopies  :: Set (Root, [Step])
      -- ^ Caller-visible places copied by the returned reallocation.
    , rsWithin  :: Set (Root, [Step], Maybe [Step])
      -- ^ Parameter-rooted objects from which the returned pointer is
      -- transitively reached (e.g. further along a linked list), with the
      -- steps to the last followed pointer if known.
    , rsGlobals :: Set (Text, [Step])
      -- ^ Global variables that the return value may point into, with steps to
      -- the place.
    , rsTaken   :: Set (Root, [Step], [Step])
      -- ^ Like 'rsPlaces' but for objects that the function took out of an
      -- array.
    }
    deriving (Show, Eq)

instance Semigroup Returns where
    Returns a b c d v t <> Returns e f g h w u = Returns (a <> e) (b <> f) (c <> g) (d <> h) (v <> w) (t <> u)

-- | Return summary for a function that only returns null.
instance Monoid Returns where
    mempty = Returns Set.empty Set.empty Set.empty Set.empty Set.empty Set.empty

-- | Library functions that return new memory or null. They keep none of their
-- arguments. The program frees the memory with one of 'builtinFrees'.
builtinCreates :: Set Text
builtinCreates = Set.fromList ["opus_decoder_create", "opus_encoder_create"]

-- | Built-in free and reallocation effects for C library functions and
-- memory callbacks, keyed by function name or function-pointer type name.
builtinFrees :: Map Text [Frees]
builtinFrees = Map.fromList
    [ ("free", [Frees (Param 0) [] "" False True False False Nothing])
    , ("sodium_free", [Frees (Param 0) [] "" False True False False Nothing])
    , ("opus_encoder_destroy", [Frees (Param 0) [] "" False True False False Nothing])
    , ("opus_decoder_destroy", [Frees (Param 0) [] "" False True False False Nothing])
    , ("realloc", [Frees (Param 0) [] "" True False False False Nothing])
    , ("reallocarray", [Frees (Param 0) [] "" True False False False Nothing])
    , ("memory_dealloc_cb", [Frees (Param 1) [] "" False True False False Nothing])
    , ("memory_realloc_cb", [Frees (Param 1) [] "" True False False False Nothing])
    ]

data Ctx l = Ctx
    { cxEnv       :: Env
    , cxTypes     :: Map Text CType
      -- ^ Map of in-scope parameter, local, and global types.
    , cxLocals    :: Set Text
    , cxParams    :: [Text]
    , cxOnward    :: Set Text
      -- ^ Index variables that are only incremented, or only decremented, until
      -- they are assigned again.
    , cxFixed     :: Set Text
      -- ^ Parameters never directly modified in the function.
    , cxResult    :: Set Text
      -- ^ Singleton holding the local variable returned on every
      -- non-constant @return@, if declared once with an initialiser outside
      -- loops and never modified.
    , cxResults   :: [(Int, Text)]
      -- ^ Call positions paired with the single-assignment non-loop local
      -- initialised with that call's result.
    , cxCalled    :: Maybe Int
      -- ^ Position of the call that we are applying a summary for.
    , cxIndices   :: Set Text
      -- ^ Variables used as array indices in named places or passed as call
      -- arguments (which a callee may use as indices).
    , cxName      :: Text
    , cxLoc       :: Lexeme Text
    , cxEffects   :: Summaries
    , cxDone      :: Map Text Summary
    , cxPlaces    :: [(Path, [Loc])]
      -- ^ Map from named places (plus addressed locals and globals) to effect
      -- footprints.
    , cxUnnamed   :: [(C.Node (Lexeme Text), [Loc])]
      -- ^ Lvalues that have no path and may hold a pointer, with their effect
      -- footprints.
    , cxMoving    :: Bool
      -- ^ Whether an index of a named place is a place itself ('IndexAt').
    , cxCopiers   :: Map Text [(Int, Int)]
      -- ^ Functions that copy bytes between parameters ('byteCopiers').
    , cxEscaped   :: Set Text
    , cxHolds     :: Map Text (Set Text)
      -- ^ Transitive map from each struct name to all types it contains by
      -- value.
    , cxMade      :: Map Int Text
      -- ^ Pointee type name of memory allocated by each call, keyed by call
      -- position (from the return type or an enclosing cast).
    , cxCalls     :: Map Int (Text, Int, [C.Node (Lexeme Text)])
      -- ^ Callee name, source line, and argument ASTs for each call, keyed
      -- by call position.
    , cxCallees   :: [(C.Node (Lexeme Text), [C.Node (Lexeme Text)])]
      -- ^ The callee and the arguments of each call.
    , cxGiven     :: Map Int [Map (Root, [Step]) Text]
      -- ^ Types of the new objects that each call may store, one map for each
      -- summary, keyed by call position.
    , cxSteps     :: Map Int (Map Root Steps)
      -- ^ Steps in the summaries of a call. The key is the call position.
    , cxCasts     :: Map Text Text
      -- ^ Byte or @void@ pointer variables cast to a single non-byte pointee
      -- type in the function, mapped to that pointee type.
    , cxCompared  :: [(Path, [Loc])]
      -- ^ Map from paths compared against constants or tested directly to
      -- effect footprints.
    , cxLeast     :: Map (Int, Int) Known
      -- ^ Buffer-size facts before each statement, keyed by @(cfgBlockId,
      -- stmtIndex)@.
    , cxKnownAt   :: Map (C.Node (Lexeme Text)) Known
      -- ^ Same buffer-size facts indexed by statement AST node.
    , cxKnown     :: Maybe Known
      -- ^ Buffer-size facts before the statement currently being stepped.
    , cxNotNull   :: C.Node (Lexeme Text) -> Set Int
      -- ^ 0-based indices of arguments known to be non-null at a call.
    , cxReturned  :: C.Node (Lexeme Text) -> Bool
      -- ^ Whether a returned pointer expression is known to be non-null
      -- ('notNullReturned').
    , cxSteady    :: Set Text
      -- ^ Path names from 'cxCompared' that no store or call in the function
      -- can modify.
    , cxFeet      :: Map Path [Loc]
      -- ^ Precomputed footprints ('numberFoot') for read paths in the
      -- function.
    , cxKept      :: Set (Text, Text)
      -- ^ Pointer fields that never change to point to a different object
      -- ('numberFoot').
    , cxZeros     :: Set Text
      -- ^ Globals that are only ever assigned zero ('assignChanges').
    , cxKeeps     :: Map Text [(Text, Int)]
      -- ^ Constructor fields that store a parameter ('sfKeeps').
    , cxSameEnds  :: Map Step [Same]
      -- ^ Aliasing path pairs ('Same'), indexed by the final step of the
      -- longer path.
    , cxOthers    :: [Same]
      -- ^ Like 'cxSameEnds', but the longer path goes through a pointer to another
      -- owner. We only use these to find out if a holder was emptied.
    , cxHolders   :: Map (Maybe Text) [Holder]
      -- ^ Places in other structs that may hold the same object, by the last
      -- field on the path to it ('holdersByField').
    , cxClient    :: ClientFrees
      -- ^ Objects that client callbacks may free. This is empty in the first run.
    , cxCanonical :: Path -> Path
      -- ^ Rewrite a path to a canonical equivalent
      -- ('Language.Hic.Refined.SameObjects') or a pure lookup key ('asking').
    , cxUnlinks   :: [(Int, Int, Linked)]
      -- ^ Lists from which this function unlinks a node parameter:
      -- @(listParam, nodeParam, listDescriptor)@.
    , cxDetaches  :: [(Int, Int, Linked)]
      -- ^ Lists from which this function detaches a node parameter without
      -- freeing it: @(listParam, nodeParam, listDescriptor)@.
    , cxCounted   :: [Counted]
      -- ^ Find the releaser of each kind of counted object here.
    , cxEnds      :: Set (Text, Text)
      -- ^ Fields that point to the first or last node of a known list.
    , cxSelf      :: Map Text (Maybe Text)
      -- ^ Self-referential fields ('selfFields') keyed by field name,
      -- mapping to 'Nothing' if the field name is unique across structs or
      -- @Just structName@ otherwise.
    , cxInside    :: Map (Text, [Text]) Text
      -- ^ Map from @(enclosingStruct, fieldPath)@ to the sibling pointer field
      -- owning its target memory ('insideFields').
    , cxOnce      :: Set (Text, Text)
      -- ^ @(structName, fieldName)@ pairs of single-owner pointer fields
      -- from 'onceFields'.
    , cxLinked    :: [Linked]
      -- ^ Doubly linked lists.
    , cxLinks     :: Set (Text, Text)
      -- ^ @(nodeStruct, nextField)@ pairs for singly-owned list links (no
      -- two links hold the same node).
    , cxFlagged   :: [Flagged]
      -- ^ Flagged list descriptors discovered across the program.
    , cxReports   :: Bool
      -- ^ Whether this function directly reports its own leftover dangling
      -- places (true if it may be called externally or via a function
      -- pointer).
    , cxBreaks    :: [(Maybe (Lexeme Text), Text, Text, ListBreak)]
      -- ^ Statements in this function that may break a flagged list
      -- invariant: @(location, stmtText, holderAndFirstField, breakKind)@.
    , cxUncounted :: [(Maybe (Lexeme Text), Text, Counted, CountBreak)]
      -- ^ Statements that may free an object outside the tracked count
      -- ('ownerBreaks').
    , cxLetGo     :: [(C.Node (Lexeme Text), Int, Text, Counted)]
      -- ^ Final releasing call of a counted-object releaser: @(calleeExpr,
      -- objectArgIndex, objectText, countedDescriptor)@.
    , cxAsks      :: Map Text [Loc]
      -- ^ Pure lookup functions mapped to the locations they read
      -- ('lookups').
    , cxSettled   :: Set Text
      -- ^ Parameters and locals declared outside loops that are never
      -- reassigned or address-taken.
    , cxChains    :: [Chain]
      -- ^ Lists and queues that every function keeps in order.
    , cxUniqueFields :: Map Text (Text, CType)
      -- ^ Struct fields that belong to a unique struct in 'envStructs',
      -- allowing type recovery across opaque @void *@ vtable pointers.
    , cxTrims     :: [(Int, Trim)]
      -- ^ Calls in this function that free entries trimmed from a counted
      -- array, keyed by call position ('Language.Hic.Refined.Counted').
    , cxSwept     :: [(Flagged, C.Node (Lexeme Text), Int)]
      -- ^ Calls in this function that free the head node of a flagged list
      -- during a sweep.
    , cxHolding   :: Map Text (Set Text)
      -- ^ Map from each flagged-list node struct to all struct field names
      -- across the program that hold a pointer to it.
    , cxNodes     :: [Flagged]
      -- ^ Flagged lists with a node type referenced here ('namesNode').
    , cxOffList   :: Set Text
      -- ^ Locals only ever assigned freshly allocated (or null) nodes of a
      -- flagged list in a function that cannot set its flag, proving the
      -- node is off-list.
    , cxExternal  :: Set Text
      -- ^ Structs and unions exposed to external code ('sizeExternal').
    , cxConstPs   :: Map Text (Set Int)
      -- ^ 0-based parameter indices with @const@-qualified pointee types,
      -- keyed by function or callback-typedef name.
    , cxPopPairs  :: Map (Text, Text) Text
      -- ^ Counted array pairs @(holderStruct, arrayField) -> countField@ where
      -- the live prefix only grows after overwriting the newly exposed element
      -- ('safePopPairs').
    , cxPopCounts :: Set (Text, Text)
      -- ^ @(holderStruct, countField)@ pairs belonging to 'cxPopPairs'.
    , cxBound     :: Map Text Text
      -- ^ Function-pointer parameters bound to concrete functions in this
      -- specialised copy.
    , cxSpecs     :: Set Text
      -- ^ Active callback-specialised function keys present in @byName@.
    , cxCbParams  :: Map Text [(Int, Text)]
      -- ^ 0-based @(paramIndex, paramName)@ pairs of unassigned
      -- function-pointer parameters that are invoked or forwarded, per
      -- function.
    , cxKnownFns  :: Set Text
      -- ^ Base function names defined in the program (targets eligible for
      -- callback specialisation).
    }

-- | A tree of steps. Paths with the same first steps share them.
newtype Steps = Steps (Map Step Steps)

instance Semigroup Steps where
    Steps a <> Steps b = Steps (Map.unionWith (<>) a b)

instance Monoid Steps where
    mempty = Steps Map.empty

data Failure = Failure
    { flLoc  :: Maybe (Lexeme Text)
    , flWhat :: Text
    , flUse  :: NullUse
    }
    deriving (Eq, Ord)

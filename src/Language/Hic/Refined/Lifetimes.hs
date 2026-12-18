{-# LANGUAGE BangPatterns          #-}
{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MagicHash             #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE PatternSynonyms       #-}
{-# LANGUAGE StrictData            #-}

-- | Intra- and inter-procedural use-after-free analysis
-- ('doc/project/lifetimes.md', design idea 1).
--
-- An object is variable storage, a pointee stored in another object or memory
-- returned by a call. A place is a variable, field or array element within an
-- object. We identify places by enclosing object so two pointers to the same
-- object share the same places. A pointer points to a set of places. When we
-- free through a pointer, we free the target objects and mark all pointers into
-- those objects dangling. A dangling pointer must not be dereferenced, called,
-- passed, returned or stored. A reallocation frees the old memory unless the
-- call returns null.
--
-- A function summary records parameter-freed objects, dangling places, followed
-- places, values written to caller-visible places and the returned pointer
-- kind. We treat a function returning only new memory or null as an allocator.
-- Objects with different names do not alias (design ideas 3 and 4).
module Language.Hic.Refined.Lifetimes
    ( checkLifetimes
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (foldM)
import           Control.Monad.Identity                   (Identity (..))
import           Data.Char                                (isAlphaNum)
import           Data.Containers.ListUtils                (nubOrd, nubOrdOn)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.Graph                               (SCC (..),
                                                           stronglyConnComp)
import           Data.Hashable                            (hashWithSalt)
import qualified Data.IntSet                              as IntSet
import           Data.List                                (dropWhileEnd,
                                                           elemIndex, foldl',
                                                           isPrefixOf, sortOn,
                                                           stripPrefix)
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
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
import           GHC.Exts                                 (isTrue#,
                                                           reallyUnsafePtrEquality#)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme,
                                                           unwrapParam)
import           Language.Hic.Core.DataFlow               (CFG, CFGNode (..),
                                                           DataFlow (..),
                                                           buildCFG, fixpoint)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           CountBreak (..),
                                                           ErrorInfo (..),
                                                           ListBreak,
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Counted (..),
                                                           Known (..), Sizes,
                                                           leastBefore,
                                                           returnedPlaces,
                                                           sizeClosed,
                                                           sizeCounted,
                                                           sizeExternal,
                                                           sizeOutside,
                                                           sizeUnreached,
                                                           usedAsValues)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           Signature (..),
                                                           addressedRoot,
                                                           declSubnodes,
                                                           declType,
                                                           envConstRange,
                                                           escapedVars,
                                                           integerType,
                                                           isFreshAlloc,
                                                           isIntegerType,
                                                           isNullptr,
                                                           isReallocOf,
                                                           localsOf,
                                                           resolveType,
                                                           stripped,
                                                           structsWithin,
                                                           subnodes,
                                                           topSubnodes,
                                                           typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           keepsValue)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Counted             (Trim (..),
                                                           safePopPairs,
                                                           trimCalls, trims)
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.Effects             (IndirectTargets (..),
                                                           Loc (..), Summaries,
                                                           callEffects,
                                                           footprint,
                                                           indirectTargets,
                                                           mayChange,
                                                           releasedAt, storeAt,
                                                           summarise, typeKey)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import           Language.Hic.Refined.Linked              (Flagged (..),
                                                           Linked (..),
                                                           Queue (..), breaks,
                                                           flagged, linkedLists,
                                                           queues, sweptIn,
                                                           unlinksIn)
import           Language.Hic.Refined.Nullability         (Nulls, notNullAt,
                                                           notNullReturned,
                                                           nullEnv, nullFiles)
import           Language.Hic.Refined.Owners              (ownerBreaks)
import           Language.Hic.Refined.SameObjects         (Fn (..), Same (..),
                                                           SameFacts (..),
                                                           Stores (..),
                                                           canonicalFor,
                                                           declCount, functions,
                                                           keptSteps, pathStep,
                                                           sameFacts,
                                                           smallerPath,
                                                           storesOf, structName,
                                                           zeroIn)

------------------------------------------------------------------------------
-- Objects and places
------------------------------------------------------------------------------

-- | Abstract name for an object a pointer may point into, identifying its
-- origin (the allocating call or the place holding a pointer to it). Each
-- base name denotes the most recent object from that origin, while 'Older'
-- summarizes all earlier ones, keeping the set of names bounded in loops.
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
      -- ^ Object reached from another (the result of an unsummarized call,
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
    Asked g ks -> foldl' hashWithSalt (hashWithSalt 23 g) ks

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
-- Ordered by 'Target' first so places in the same object stay contiguous in
-- 'Map Place' for 'inObject' range slicing, then by unpacked step-list hash
-- to reject distinct places in the same object in O(1).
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

inObject :: Target -> Map Place a -> Map Place a
inObject t = Map.takeWhileAntitone ((== t) . placeObject) . Map.dropWhileAntitone ((< t) . placeObject)

placeObject :: Place -> Target
placeObject (Place t _) = t

-- | Wrap a target as an object reached from it, collapsing nested 'Within'
-- layers to keep the same base object.
within :: Text -> Target -> Target
within ty = \case
    Within _ _ t -> Within ty Nothing t
    t            -> Within ty Nothing t

withinBase :: Target -> Target
withinBase = \case
    Within _ _ x -> x
    x            -> x

-- | Retire a target into its 'Older' summary. 'Older' and 'Within' targets
-- are unchanged because they already summarize multiple objects.
older :: Target -> Target
older = \case
    t@Older{}  -> t
    t@Within{} -> t
    t          -> Older t

-- | Check whether two abstract targets may refer to the same object. An
-- unsummarised call result ('Within' with 'Nothing') may alias the base object
-- or any nested object when C types are compatible. Compatible types are the
-- same type, a struct containing that type by value or byte/@void@ storage. A
-- 'Within' with known steps ('Just') lies strictly beyond the base object and
-- only overlaps targets with matching steps.
overlaps :: Ctx Text -> Target -> Target -> Bool
overlaps ctx a b = case (a, b) of
    (Within ty s x, _) -> (leadsTo x b || (isNothing s && overlaps ctx x b)) && fits ty b && lastThrough s b
    (_, Within ty s y) -> (leadsTo y a || (isNothing s && overlaps ctx a y)) && fits ty a && lastThrough s a
    (Stored x s k, Stored y s' k')
        | k == k', maySame s s' -> overlaps ctx x y
    _                -> a == b
  where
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

wildIndex :: Step
wildIndex = Index "*" False

-- | Normalize a target by replacing every array index step in outer
-- 'Stored' layers with a wildcard index (@*@), returning 'Nothing' if any
-- ancestor is 'Within'. Two targets with a 'Just' shape can 'overlaps' only
-- if their shapes are equal, making the shape a lookup key for candidate
-- freed objects.
shapeOf :: Target -> Maybe Target
shapeOf = \case
    orig@(Stored# _ x s k) -> do
        x' <- shapeOf x
        let hasIdx = any isIndexStep s
        if not hasIdx && isTrue# (reallyUnsafePtrEquality# x' x)
            then Just orig
            else Just (Stored x' (if hasIdx then map open s else s) k)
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

-- | Return a target together with all ancestor targets that lead to it
-- ('leadsTo').
ledFrom :: Target -> [Target]
ledFrom t = t : go t
  where
    go = \case
        Stored u _ _ -> u : go u
        Within _ _ u -> u : go u
        Older u      -> go u
        _            -> []

-- | Construct the target pointed to by the pointer at the given steps inside
-- object @t@ (at entry @0@ or modification position @k@). Collapses to a
-- 'Within' summary when @t@ is already 'Within', when the same @(type,
-- steps)@ pair repeats along the chain (e.g. traversing a linked list), or
-- when an ancestor pointer was modified after entry. At entry (@k == 0@),
-- canonicalizes aliased paths via 'sameAtWith' with a visited-pair guard.
storedAt :: Ctx Text -> Target -> [Step] -> Int -> Target
storedAt = storedAtWith Set.empty

storedAtWith :: Set (Target, [Step]) -> Ctx Text -> Target -> [Step] -> Int -> Target
storedAtWith seen ctx t s k = case t of
    Stored Stored{} _ 0
        | k == 0, not (null s), not (Map.null (cxSameEnds ctx))
        , Set.notMember (t, s) seen
        , Just o <- sameAtWith (Set.insert (t, s) seen) ctx t s -> o
    Within _ _ x -> Within ty (Just s) x
    _ | changed t || repeats -> Within ty (Just s) t
      | otherwise -> Stored t s k
  where
    changed = \case
        Stored _ _ pos -> pos /= 0
        Older u        -> changed u
        _              -> False
    ty = fromMaybe "" (placeType ctx (Place t s) >>= pointee (cxEnv ctx))
    -- Only compute 'targetType' when an ancestor step list actually matches
    -- @s@, avoiding O(depth^2) type walks along non-repeating chains.
    repeats = case matchingAncestors t of
        [] -> False
        us -> let tt = targetType ctx t in any (\u -> targetType ctx u == tt) us
    matchingAncestors = \case
        Stored Frame{} _ _ -> []
        Stored u s' _
            | s' == s   -> u : matchingAncestors u
            | otherwise -> matchingAncestors u
        Older u            -> matchingAncestors u
        _                  -> []

-- | Canonicalise an entry-time pointer target using an aliasing pair ('Same')
-- with the short side ordered before the long side ('smallerPath'), rewriting
-- the long path to the short path. Only entry-time ('Stored' with position @0@)
-- chains apply; for objects created within the function, aliasing pairs do not
-- hold until initialisation is complete.
sameAtWith :: Set (Target, [Step]) -> Ctx Text -> Target -> [Step] -> Maybe Target
sameAtWith seen ctx t0 s0 = case reverse s0 of
    end : _ | sames@(_ : _) <- Map.findWithDefault [] end (cxSameEnds ctx) -> listToMaybe
        [ foldl' (\o seg -> storedAtWith seen ctx o seg 0) u (segments (saShort sm))
        | (u@Stored{}, long) <- from t0 s0
        , sm <- sames
        , Path "" (saShort sm) `smallerPath` Path "" (saLong sm)
        , length (saLong sm) == length long
        , and (zipWith matchStep (saLong sm) long)
        , targetType ctx u == Just (saStruct sm)
        ]
    _ -> Nothing
  where
    from t acc = case t of
        Stored u s 0 -> let long = s ++ Deref : acc in (u, long) : from u long
        _            -> []
    matchStep a b = a == b || isIndexStep a && isIndexStep b
    segments steps = case break (== Deref) steps of
        (seg, _ : rest) -> seg : segments rest
        (seg, [])       -> [seg]

-- | Name of an object's C type, or 'Nothing' if unknown. @Just ""@ denotes
-- byte or @void@ storage.
targetType :: Ctx Text -> Target -> Maybe Text
targetType ctx = \case
    Frame v -> Map.lookup v (cxTypes ctx) >>= \t ->
        let t' = resolveType (cxEnv ctx) t in if ctPointers t' == 0 && null (ctDims t') then Just (ctName t') else Nothing
    Stored t s _ -> case placeType ctx (Place t s) >>= pointee (cxEnv ctx) of
        -- A byte or @void@ pointer variable cast to a single type in this
        -- function is treated as pointing to that type.
        Just "" | Frame v <- t, null s, Just c <- Map.lookup v (cxCasts ctx) -> Just c
        ty -> ty
    Made pos -> Map.lookup pos (cxMade ctx)
    Given{} -> Nothing
    Older t -> targetType ctx t
    Within ty _ _ -> Just ty

-- | Compute the C type of a 'Place' from the enclosing object type and access
-- steps.
placeType :: Ctx Text -> Place -> Maybe CType
placeType ctx (Place t steps) = start >>= \ty -> foldM (stepType env) ty steps
  where
    env = cxEnv ctx
    start = case t of
        Frame v -> resolveType env <$> Map.lookup v (cxTypes ctx)
        -- A pointer-typed target encodes its indirection depth as leading
        -- @"*"@ characters in the type name.
        _ -> case targetType ctx t of
            Just n | n /= "" -> let (stars, name) = T.span (== '*') n in Just (resolveType env (CType name (T.length stars) []))
            _                -> Nothing

-- | Advance a C type by one non-dereference step (a struct field or array
-- element). Returns 'Nothing' for 'Deref' or field access on a pointer type.
stepType :: Env -> CType -> Step -> Maybe CType
stepType env ty = \case
    Field f | ctPointers ty == 0 -> resolveType env <$> (Map.lookup (ctName ty) (envStructs env) >>= Map.lookup f)
    Field _ -> Nothing
    Deref -> Nothing
    _ | not (null (ctDims ty)) -> Just ty { ctDims = drop 1 (ctDims ty) }
      -- Index a heap-allocated array; the object type is the element type.
      | otherwise -> Just ty

-- | Check whether a place may store a pointer. We assume an unknown type
-- ('Nothing') may store a pointer.
holdsPointer :: Maybe CType -> Bool
holdsPointer = maybe True (\ty -> ctPointers ty > 0 && null (ctDims ty))

-- | Strip one level of pointer indirection and resolve typedefs.
derefType :: Env -> CType -> Maybe CType
derefType env ty
    | ctPointers ty > 0 = Just (resolveType env ty { ctPointers = ctPointers ty - 1 })
    | otherwise = Nothing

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
      -- @Within _ Nothing base@ must propagate transitively to callers).
    }
    deriving (Show)

instance Eq Dangling where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise = dgTold a == dgTold b && dgLeft a == dgLeft b && dgAlong a == dgAlong b
            && dgFreed a == dgFreed b && dgUnless a == dgUnless b
    {-# INLINE (==) #-}

instance Ord Dangling where
    compare a b
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = compare (dgTold a) (dgTold b)
            <> compare (dgLeft a) (dgLeft b)
            <> compare (dgAlong a) (dgAlong b)
            <> compare (dgFreed a) (dgFreed b)
            <> compare (dgUnless a) (dgUnless b)
    {-# INLINE compare #-}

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
    | otherwise = (forGood x) { dgAlong = dgAlong x || dgAlong y }

-- | Merge two truncated @lvAlong@ leftover marks for the same prefix target,
-- keeping 'dgTold' only when both paths already reported it and clearing
-- conflicting 'dgUnless' conditions.
mergeLeftAlong :: Dangling -> Dangling -> Dangling
mergeLeftAlong x y = Dangling Nothing unless (dgTold x && dgTold y) False True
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

-- | Check whether a target names a single concrete object (not 'Older',
-- 'Within' or wildcard-indexed @*@). Freeing a concrete target frees the entire
-- represented object.
oneObject :: Target -> Bool
oneObject = \case
    Frame _      -> True
    Made _       -> True
    Given _ _ s  -> not (any isAnyIndex s)
    Stored t s _ -> not (any isAnyIndex s) && oneObject t
    Older _      -> False
    Within{}     -> False

-- | Abstract pointer value: target places, dangling reasons and cursor names
-- known to trail this pointer. A pointer read from an object field stays ahead
-- of variables and places pointing to that object until those variables or
-- places change.
data Pointer = Pointer
    { ptTargets  :: Set Place
    , ptDangling :: Set Dangling
    , ptAhead    :: Set Text
    }
    deriving (Show, Eq)

-- | Union of two pointer values; an empty target set (e.g. null) acts as
-- the identity for 'ptAhead'.
instance Semigroup Pointer where
    a <> b = Pointer (ptTargets a <> ptTargets b) (ptDangling a <> ptDangling b) ahead
      where
        ahead
            | Set.null (ptTargets a) = ptAhead b
            | Set.null (ptTargets b) = ptAhead a
            | otherwise = Set.intersection (ptAhead a) (ptAhead b)

-- | Empty pointer value (pointing nowhere, e.g. null).
instance Monoid Pointer where
    mempty = pointingTo Set.empty

pointingTo :: Set Place -> Pointer
pointingTo ts = Pointer ts Set.empty Set.empty

objectsOf :: Pointer -> Set Target
objectsOf = Set.map placeObject . ptTargets

data Facts
    = Unreached
    | Facts
        { fPoints    :: Map Place Pointer
          -- ^ Places explicitly assigned a value or marked dangling.
        , fWhole     :: Map Place (Set Int)
          -- ^ Places overwritten as a whole (e.g. whole-struct assignment or
          -- zeroing), mapped to the modification positions (@0@ for entry).
        , fFreed     :: Map Target Dangling
          -- ^ Objects freed on some path here, used for summaries, path
          -- joins, reallocation settlement, and indexed element retirement.
        , fMoved     :: Map Place Pointer
          -- ^ Values held by indexed elements when their index variable
          -- changed, keyed at wildcard indices (@*@). Consulted by
          -- 'leftoversAt', 'heldObjects', 'calleeFollows', and
          -- 'eachElement'.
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
          -- ^ Map from loose-node pointers to link field name, target node(s)
          -- and path. A loose node had an incoming link in a permanently freed
          -- node.
        , fLeftAlong :: Map Target Dangling
          -- ^ Prefix targets from truncated @lvAlong@ callee summaries whose
          -- reachable descendants may hold a dangling pointer. Carried across
          -- intermediate wrappers that never name places below the prefix.
        , fPopped    :: Set (Target, Step)
          -- ^ @(arrayObject, indexStep)@ slots of a 'safePopPairs' array whose
          -- entry-time element has been removed from the live prefix on every
          -- path reaching these facts (and not written back into the array).
        }
    deriving (Show)

eqPtr :: Eq a => a -> a -> Bool
eqPtr a b = isTrue# (reallyUnsafePtrEquality# a b) || a == b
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

-- | Construct a constant 'Taken' comparison.
takenConst :: Maybe Path -> Maybe (Root, [Step]) -> Comparison -> Integer -> Taken
takenConst now start op k = Taken now start op (Left k)

-- | Construct a relational 'Taken' comparison, ordering the smaller canonical
-- key first so equivalent comparisons (such as @a == b@ and @b != a@) align.
takenRel :: Maybe Path -> Maybe (Root, [Step]) -> Comparison -> Maybe Path -> Maybe (Root, [Step]) -> Taken
takenRel ln ls op rn rs
    | valueKey ln ls > valueKey rn rs = Taken rn rs (flipped op) (Right (ln, ls))
    | otherwise                       = Taken ln ls op (Right (rn, rs))

-- | Synthetic path representing the return value of the call at the given
-- source position.
resultPath :: Int -> Path
resultPath pos = Path ("@" <> T.pack (show pos)) []

isResult :: Path -> Bool
isResult p = not (T.null (pathRoot p)) && T.head (pathRoot p) == '@'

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

-- | Check whether a conjunction of comparisons is satisfiable (each
-- constrained value or value difference has at least one satisfying integer).
possible :: Set Taken -> Bool
possible taken = ok && all meets (Map.elems grouped)
  where
    items = mapMaybe constraintOf (Set.toList taken)
    ok = and [ b | Left b <- items ]
    grouped = Map.fromListWith (++) [ (k, [c]) | Right (k, c) <- items ]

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
    lows = [ b | c <- ts, Just b <- [lower c] ]
    highs = [ b | c <- ts, Just b <- [upper c] ]
    out = Set.fromList [ k | (NotEqual, k) <- ts ]
    lower (op, k) = case op of
        Equal   -> Just k
        Above   -> Just (k + 1)
        AtLeast -> Just k
        _       -> Nothing
    upper (op, k) = case op of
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

startFacts :: Facts
startFacts = Facts Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty (Set.singleton Set.empty) Set.empty Map.empty Set.empty Set.empty Set.empty Map.empty Map.empty Map.empty Map.empty Set.empty

-- | Record that newly allocated target @t@ is a copy of @sources@.
copiedTo :: Target -> Set Target -> Facts -> Facts
copiedTo _ _ Unreached = Unreached
copiedTo t sources facts
    | Set.null sources = facts
    | otherwise = facts { fCopied = Map.insertWith (<>) t sources (fCopied facts) }

-- | Settle pending reallocations where the conditional free still stands,
-- leaving any reallocation target in @kept@ unsettled. The new allocation
-- inherits the old object name and places. Pre-move pointers redirect to
-- 'Older' and become unconditionally dangling because we no longer track the
-- reallocation result to cancel the free on null. Return 'Nothing' when no
-- moves are pending; otherwise return updated facts and a renaming function
-- for external pointers.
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
        , Map.lookup o (fFreed facts) == Just (Dangling (Just o) (Just m) False False False)
        ]
    olds = Set.fromList (Map.elems moves)
    toOlder t = if Set.member t olds then Older t else t
    toMoved = deeply (\t -> Map.findWithDefault t t moves)
    move pt = renamePointer toMoved pt
        { ptTargets = Set.map (\(Place t s) -> Place (toOlder t) s) (ptTargets pt)
        , ptDangling = Set.map mark (ptDangling pt)
        }
    mark (Dangling t u told left along)
        | maybe False (`Map.member` moves) u = Dangling (toOlder <$> t) Nothing told left along
        | otherwise = Dangling (toOlder <$> t) u told left along
    -- Places written in the new memory overwrite the corresponding places
    -- in the old.
    inNew :: Map Place a -> Map Place a
    inNew m = let (new, rest) = Map.partitionWithKey (\(Place t _) _ -> Map.member t moves) m
              in Map.union (Map.mapKeys (renamePlace toMoved) new) (Map.mapKeysWith const (renamePlace toMoved) rest)
    settled = facts
        { fPoints = Map.map move (inNew (fPoints facts))
        , fWhole = inNew (fWhole facts)
        , fFreed = Map.mapKeysWith mergeFreed (toMoved . toOlder) (Map.map (renameDangling toMoved . mark) (fFreed facts))
        , fMoved = Map.map move (inNew (fMoved facts))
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

-- | Demote an existing target to 'Older' before reusing its name for a
-- newly created or modified object.
retire :: Target -> Facts -> Facts
retire t = retireAll [t]

-- | Demote a batch of targets to 'Older' at once, leaving facts unchanged
-- when none of the targets appear in them.
retireAll :: [Target] -> Facts -> Facts
retireAll ts facts = fromMaybe facts (retiredIn ts facts)

-- | Like 'retireAll', returning 'Nothing' if none of the targets appear in
-- the facts.
retiredIn :: [Target] -> Facts -> Maybe Facts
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
mentionsAny set (Facts points whole freed moved _ behind _ _ copied relocated _ gone _ _ _ leftAlong popped) =
    any inPlace (Map.keys points) || any inPointer points
    || any inPlace (Map.keys whole)
    || any inTarget (Map.keys freed) || any inDangling freed
    || any inPlace (Map.keys moved) || any inPointer moved
    || any (any inTarget) behind
    || any inTarget (Map.keys copied) || any (any inTarget) copied
    || any inTarget relocated || any inTarget gone
    || any inTarget (Map.keys leftAlong) || any inDangling leftAlong
    || any (inTarget . fst) popped
  where
    among = memberOf set
    inTarget t = among t || case t of
        Stored u _ _ -> inTarget u
        Within _ _ u -> inTarget u
        Older u      -> inTarget u
        _            -> False
    inPlace = inTarget . placeObject
    inPointer pt = any inPlace (ptTargets pt) || any inDangling (ptDangling pt)
    inDangling (Dangling t u _ _ _) = any inTarget t || any inTarget u

-- | Rename targets throughout 'Facts', including inside ancestor chains of
-- derived targets.
renaming :: (Target -> Target) -> Facts -> Facts
renaming _ Unreached = Unreached
renaming rename (Facts points whole freed moved same behind guards stale copied relocated absent gone via from loose leftAlong popped) = Facts
    { fPoints = let points' = Map.map (renamePointer deep) points
                in if Set.null merged then points' else Map.mapKeysWith (<>) (renamePlace deep) points'
    , fWhole = if Map.null whole then whole else Map.mapKeysWith (<>) (renamePlace deep) whole
    , fFreed = if Map.null freed then freed else Map.map (renameDangling deep) (Map.mapKeysWith mergeFreed deep freed)
    , fMoved = if Map.null moved then moved else Map.mapKeysWith (<>) (renamePlace deep) (Map.map (renamePointer deep) moved)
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
    -- Retain places that preserve a distinct name without merging. Retain marks
    -- that do not collide with an existing mark.
    , fVia = if Map.null via then via else Map.filter (not . Map.null) (Map.map (Map.filter (not . Set.null) . Map.mapMaybeWithKey renamedMarks) via)
    , fFrom = from
    , fLoose = if Map.null loose then loose else Map.map (\(f, ls, q) -> (f, Set.filter (\o -> deep o == o) ls, q)) loose
    , fLeftAlong = if Map.null leftAlong then leftAlong else Map.map (renameDangling deep) (Map.mapKeysWith mergeLeftAlong deep leftAlong)
    , fPopped = if Set.null popped then popped else Set.map (\(t, ix) -> (deep t, ix)) popped
    }
  where
    deep = deeply rename
    merged = Set.fromList [ pl' | pl <- Map.keys points, let pl' = renamePlace deep pl, pl' /= pl ]
    renamedMarks pl ds
        | renamePlace deep pl /= pl || Set.member pl merged = Nothing
        | otherwise =
            let had = maybe Set.empty ptDangling (Map.lookup pl points)
            in Just (Set.fromList [ d' | d <- Set.toList ds, let d' = renameDangling deep d, d' == d || Set.notMember d' had ])

-- | Apply a target renaming bottom-up to a target and all ancestor targets
-- it is reached from.
deeply :: (Target -> Target) -> Target -> Target
deeply rename = go
  where
    go orig = case orig of
        Stored t s k  -> let t' = go t in rename (if isTrue# (reallyUnsafePtrEquality# t' t) then orig else Stored t' s k)
        Within ty s t -> let t' = go t in rename (if isTrue# (reallyUnsafePtrEquality# t' t) then orig else Within ty s t')
        Older t       -> let t' = go t in rename (if isTrue# (reallyUnsafePtrEquality# t' t) then orig else older t')
        t             -> rename t

renamePlace :: (Target -> Target) -> Place -> Place
renamePlace rename pl@(Place t s) =
    let t' = rename t
    in if isTrue# (reallyUnsafePtrEquality# t' t) then pl else Place t' s

renamePointer :: (Target -> Target) -> Pointer -> Pointer
renamePointer rename pt = pt
    { ptTargets = if Set.null (ptTargets pt) then Set.empty else Set.map (renamePlace rename) (ptTargets pt)
    , ptDangling = if Set.null (ptDangling pt) then Set.empty else Set.map (renameDangling rename) (ptDangling pt)
    }

renameDangling :: (Target -> Target) -> Dangling -> Dangling
renameDangling rename d@(Dangling t u told left along) =
    let t' = rename <$> t
        u' = rename <$> u
    in if t' == t && u' == u then d else Dangling t' u' told left along

------------------------------------------------------------------------------
-- Summaries
------------------------------------------------------------------------------

-- | An object freed by a function, identified by a parameter index and the
-- access steps to the pointer holding it.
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
    }
    deriving (Show, Eq, Ord)

-- | Merge two 'Frees' lists by @(fsRoot, fsSteps, fsType, fsUnlessNull,
-- fsAlong)@, combining matching entries with logical AND on 'fsSure' and
-- 'fsLeft', then dropping entries subsumed by a broader @fsAlong@ prefix.
eitherFrees :: [Frees] -> [Frees] -> [Frees]
eitherFrees as bs = collapseFrees $ Map.elems $ Map.unions
    [ Map.intersectionWith both ma mb
    , Map.map onlyOne (ma Map.\\ mb)
    , Map.map onlyOne (mb Map.\\ ma)
    ]
  where
    ma = byPlace as
    mb = byPlace bs
    byPlace frs = Map.fromListWith both [ ((fsRoot fr, fsSteps fr, fsType fr, fsUnlessNull fr, fsAlong fr), fr) | fr <- frs ]
    both x y = x { fsSure = fsSure x && fsSure y, fsLeft = fsLeft x && fsLeft y }
    onlyOne fr = fr { fsSure = False, fsLeft = False }

-- | Drop 'Frees' entries subsumed by a broader @fsAlong = True@ prefix with
-- the same root, conditional flag, and compatible type.
collapseFrees :: [Frees] -> [Frees]
collapseFrees frs = filter (not . covered) unique
  where
    unique = nubOrd frs
    broad = filter fsAlong unique
    covered x = any (\b -> b /= x
        && fsRoot b == fsRoot x
        && fsUnlessNull b == fsUnlessNull x
        && (fsType b == "" || fsType b == fsType x)
        && fsSteps b `isPrefixOf` fsSteps x) broad

-- | A caller-visible place that a function leaves pointing into an object it
-- freed, identified by parameter index and access steps (with wildcard index
-- @"*"@ for arbitrary array elements).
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
    }
    deriving (Show, Eq, Ord)

-- | Drop 'Leaves' entries subsumed by a broader @lvAlong = True@ prefix.
collapseLeaves :: [Leaves] -> [Leaves]
collapseLeaves lvs = filter (not . covered) unique
  where
    unique = nubOrd lvs
    broad = filter lvAlong unique
    covered x = any (\b -> b /= x
        && lvRoot b == lvRoot x
        && lvUnlessNull b == lvUnlessNull x
        && lvTold b == lvTold x
        && lvSteps b `isPrefixOf` lvSteps x) broad

-- | Roots of caller-visible places: 0-based parameter indices, globals, or
-- pure lookup calls on parameters.
data Root
    = Param Int
    | Global Text
    | Asked Text [Int]
      -- ^ Result of a pure lookup function ('lookups') applied to the given
      -- parameter indices.
    deriving (Show, Eq, Ord)

-- | A caller-visible place that a function dereferences before overwriting.
-- When 'usAlong' is 'True' (such as linked-list traversal), we also follow all
-- places in target objects.
data Uses = Uses
    { usRoot  :: Root
    , usSteps :: [Step]
    , usAlong :: Bool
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
      -- was removed from the array's live prefix on every exit of the way.
    | New
      -- ^ Fresh memory allocated by the callee.
    | CopyOf Root [Step]
      -- ^ Fresh memory copied (via reallocation) from the object the given
      -- place pointed to at function entry.
    deriving (Show, Eq, Ord)

-- | Values a function may store into a caller-visible place.
data Gives = Gives
    { gvRoot  :: Root
    , gvSteps :: [Step]
    , gvFrom  :: [Source]
    }
    deriving (Show, Eq, Ord)

-- | Inter-procedural summary of a function's lifetime effects: freed memory,
-- places left dangling, places dereferenced, values written to
-- caller-visible places, whole-place overwrites on all exits, return-pointer
-- provenance, list unlinks, spared objects, relocations, and per-guard
-- specialized summaries.
data Summary = Summary
    { suFrees   :: [Frees]
    , suLeaves  :: [Leaves]
    , suUses    :: [Uses]
    , suGives   :: [Gives]
    , suWhole   :: [(Root, [Step])]
    , suReturns :: Maybe Returns
    , suUnlinks :: [(Int, Int, Linked)]
      -- ^ Nodes unlinked from a list and freed: @(listParam, nodeParam,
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
      -- ^ Path-specialized summaries partitioned by guard disjunction and
      -- returned constant, when exit paths differ. Entries with identical
      -- summaries share the same group index ('Int').
    }
    deriving (Show, Eq)

-- | Known provenance of a function's returned pointer. An empty 'Returns'
-- ('mempty') means the function returns only null.
data Returns = Returns
    { rsNew    :: Bool
      -- ^ Whether the return value may be freshly allocated memory.
    , rsPlaces :: Set (Root, [Step], [Step])
      -- ^ Caller objects the return value may point into: @(root,
      -- stepsToPointerPlace, offsetStepsInObject)@.
    , rsCopies :: Set (Root, [Step])
      -- ^ Caller-visible places that the returned allocation may be a
      -- reallocated copy of.
    , rsWithin :: Set (Root, [Step])
      -- ^ Parameter-rooted objects from which the returned pointer is
      -- transitively reached (e.g. further along a linked list).
    }
    deriving (Show, Eq)

instance Semigroup Returns where
    Returns a b c d <> Returns e f g h = Returns (a || e) (b <> f) (c <> g) (d <> h)

-- | Return summary for a function that only returns null.
instance Monoid Returns where
    mempty = Returns False Set.empty Set.empty Set.empty

-- | Built-in free and reallocation effects for C library functions and
-- memory callbacks, keyed by function name or function-pointer type name.
builtinFrees :: Map Text [Frees]
builtinFrees = Map.fromList
    [ ("free", [Frees (Param 0) [] "" False True False False])
    , ("sodium_free", [Frees (Param 0) [] "" False True False False])
    , ("realloc", [Frees (Param 0) [] "" True False False False])
    , ("memory_dealloc_cb", [Frees (Param 1) [] "" False True False False])
    , ("memory_realloc_cb", [Frees (Param 1) [] "" True False False False])
    ]

------------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------------

data Ctx l = Ctx
    { cxEnv       :: Env
    , cxTypes     :: Map Text CType
      -- ^ Map of in-scope parameter, local and global types.
    , cxLocals    :: Set Text
    , cxParams    :: [Text]
    , cxFixed     :: Set Text
      -- ^ Parameters never directly modified in the function.
    , cxResult    :: Set Text
      -- ^ Singleton holding the local variable returned on every
      -- non-constant @return@, if declared once with an initializer outside
      -- loops and never modified.
    , cxResults   :: [([C.Node (Lexeme Text)], Text)]
      -- ^ Call argument lists paired with the single-assignment non-loop
      -- local initialized with that call's result.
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
    , cxCanonical :: Path -> Path
      -- ^ Rewrite a path to a canonical equivalent
      -- ('Language.Hic.Refined.SameObjects') or a pure lookup key ('asking').
    , cxUnlinks   :: [(Int, Int, Linked)]
      -- ^ Lists from which this function unlinks a node parameter:
      -- @(listParam, nodeParam, listDescriptor)@.
    , cxQueues    :: [Queue]
      -- ^ Queue descriptors discovered across the program.
    , cxSelf      :: Map Text (Maybe Text)
      -- ^ Self-referential fields ('selfFields') keyed by field name,
      -- mapping to 'Nothing' if the field name is unique across structs or
      -- @Just structName@ otherwise.
    , cxInside    :: Map (Text, [Text]) Text
      -- ^ Result of 'insideFields': maps @(enclosingStruct, fieldPath)@ to
      -- the sibling owning pointer field it always points into.
    , cxOnce      :: Set (Text, Text)
      -- ^ @(structName, fieldName)@ pairs of single-owner pointer fields
      -- from 'onceFields'.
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
      -- ^ Set of statements that may free an object outside the tracked count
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
      -- ^ Counted array pairs @(holderStruct, arrayField) -> countField@ whose
      -- live prefix only grows after overwriting the newly exposed element
      -- ('safePopPairs').
    , cxPopCounts :: Set (Text, Text)
      -- ^ @(holderStruct, countField)@ pairs belonging to 'cxPopPairs'.
    , cxBound     :: Map Text Text
      -- ^ Function-pointer parameters bound to concrete functions in this
      -- specialized copy.
    , cxSpecs     :: Set Text
      -- ^ Active callback-specialized function keys present in @byName@.
    , cxCbParams  :: Map Text [(Int, Text)]
      -- ^ 0-based @(paramIndex, paramName)@ pairs of unassigned, invoked or
      -- forwarded function-pointer parameters per function.
    , cxKnownFns  :: Set Text
      -- ^ Base function names defined in the program (targets eligible for
      -- callback specialization).
    }

instance DataFlow Identity Ctx Text Stepped () where
    emptyFacts _ = return (Stepped (Ways []) [])
    -- Drop places inside discarded objects before joining. Dangling marks in a
    -- freed and discarded object then will not bleed into other paths.
    join _ (Stepped (Ways []) _) b = return b
    join _ a (Stepped (Ways []) _) = return a
    join ctx (Stepped (Ways a) _) (Stepped (Ways b) _) = return (Stepped (Ways (gatherWays ctx (map (letGo ctx) (a ++ b)))) [])
    -- At a loop header, accumulate old and new facts so values only grow
    -- and the fixpoint terminates.
    widen ctx (Stepped (Ways old) _) (Stepped (Ways new) _) = return (Stepped (Ways (gatherWays ctx (old ++ new))) [])
    transfer ctx _ _ (Stepped (Ways ws) _) stmt = let (evs, after) = stepEach ctx ws stmt in return (Stepped after evs, Set.empty)
    pureTransfer _ = True

joinFacts :: Ctx Text -> Facts -> Facts -> Facts
joinFacts _ Unreached b = b
joinFacts _ a Unreached = a
joinFacts _ a b
    | isTrue# (reallyUnsafePtrEquality# a b) = a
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
    { fPoints = Merge.merge
        (Merge.mapMissing (\k x -> if absent b k then x else x <> defaultAt ctx b k))
        (Merge.mapMissing (\k y -> if absent a k then y else y <> defaultAt ctx a k))
        (Merge.zipWithMatched (\k x y -> if absent b k then x else if absent a k then y else x <> y))
        (withUntouched a) (withUntouched b)
    , fWhole = Merge.merge
        (Merge.mapMissing (\k x -> x <> wholeAt b k))
        (Merge.mapMissing (\k y -> y <> wholeAt a k))
        (Merge.zipWithMatched (const (<>)))
        (fWhole a) (fWhole b)
    , fFreed = Map.unionWith mergeFreed (fFreed a) (fFreed b)
    , fMoved = Map.unionWith (<>) (fMoved a) (fMoved b)
    , fSame = Map.intersectionWith Set.intersection (fSame a) (fSame b)
    -- Keep targets that are behind the cursor on every path that freed them.
    , fBehind = if Map.null (fBehind a) && Map.null (fBehind b) then Map.empty else Map.filter (not . Set.null) $ Map.fromList
        [ (k, Set.filter (\t -> behind a k t && behind b k t) (Map.findWithDefault Set.empty k (fBehind a) <> Map.findWithDefault Set.empty k (fBehind b)))
        | k <- Map.keys (fBehind a <> fBehind b) ]
    , fGuards = eitherWay (fGuards a <> fGuards b)
    , fStale = fStale a <> fStale b
    , fCopied = Map.unionWith (<>) (fCopied a) (fCopied b)
    , fRelocated = fRelocated a <> fRelocated b
    , fAbsent = Set.intersection (fAbsent a) (fAbsent b)
    , fGone = Set.intersection (fGone a) (fGone b)
    -- Keep a cursor-attributed mark only if each path either attributes it
    -- to the same cursor or does not have that mark at the place.
    , fVia = if Map.null (fVia a) && Map.null (fVia b) then Map.empty else Map.filter (not . Map.null) $ Map.fromList
        [ (k, Map.filter (not . Set.null) $ Map.fromList
            [ (pl, Set.filter (\d -> viaOn a k pl d && viaOn b k pl d) (at a k pl <> at b k pl))
            | pl <- Map.keys (Map.findWithDefault Map.empty k (fVia a) <> Map.findWithDefault Map.empty k (fVia b)) ])
        | k <- Map.keys (fVia a <> fVia b) ]
    , fFrom = Map.mapMaybe id (Map.intersectionWith (\(hs, f) (hs', f') -> let both = Set.intersection hs hs' in if f == f' && not (Set.null both) then Just (both, f) else Nothing) (fFrom a) (fFrom b))
    -- Keep a target as loose under @v@ only if each path either marks it
    -- loose or does not have @v@ pointing to it.
    , fLoose = if Map.null (fLoose a) && Map.null (fLoose b) then Map.empty else Map.mapMaybe id $ Map.fromList
        [ (v, case (Map.lookup v (fLoose a), Map.lookup v (fLoose b)) of
            (Just (f, la, q), Just (f', lb, _)) | f == f' -> looseIn q f la lb
            (Just (f, la, q), Nothing) -> looseIn q f la Set.empty
            (Nothing, Just (f, lb, q)) -> looseIn q f Set.empty lb
            _ -> Nothing)
        | v <- Map.keys (fLoose a <> fLoose b) ]
    , fLeftAlong = Map.unionWith mergeLeftAlong (fLeftAlong a) (fLeftAlong b)
    , fPopped = if Set.null (fPopped a) && Set.null (fPopped b) then Set.empty else
        let poppedIn fs = Set.fromList
                [ (h, ix)
                | (_, pt) <- Map.toList (fPoints fs) ++ Map.toList (fMoved fs)
                , Stored h (ix : _) _ <- Set.toList (objectsOf pt)
                , isPopStep ix
                ]
            inA = poppedIn a
            inB = poppedIn b
            keep other seen p = Set.member p (fPopped other) || (isPopStep (snd p) && Set.notMember p seen)
        in Set.filter (keep b inB) (fPopped a) <> Set.filter (keep a inA) (fPopped b)
    }
  where
    looseIn q f la lb =
        let pointed fs = Set.unions [ objectsOf (valueAt ctx fs pl) | (pl, _) <- placesOf ctx fs q ]
            ta = pointed a
            tb = pointed b
            ls = Set.filter (\t -> (Set.member t la || Set.notMember t ta) && (Set.member t lb || Set.notMember t tb)) (la <> lb)
        in if Set.null ls then Nothing else Just (f, ls, q)
    at fs k pl = Map.findWithDefault Set.empty pl (Map.findWithDefault Map.empty k (fVia fs))
    viaOn fs k pl d = Set.member d (at fs k pl) || case Map.lookup pl (fPoints fs) of
        Just pt -> Set.notMember d (ptDangling pt)
        -- If @pl@ has no explicit entry on path @fs@, it lacks mark @d@ iff
        -- @dgFreed d@ is known and was not freed on @fs@.
        Nothing -> maybe False (`Map.notMember` fFreed fs) (dgFreed d)
    behind fs k t = Set.member t (Map.findWithDefault Set.empty k (fBehind fs)) || Map.notMember t (fFreed fs)
    -- If an object is absent (null) or unconditionally freed on one path, use
    -- the value from the other path.
    absent fs (Place o _) = Set.member o (fGone fs) || not (Set.null (fAbsent fs)) && gone o
      where
        gone t = Set.member t (fAbsent fs) || case t of
            Stored u _ _ -> gone u
            Within _ _ u -> gone u
            _            -> False
    -- Materialise default values for untouched entry places when only one path
    -- freed the target. Both path values then remain intact after unioning
    -- fFreed.
    withUntouched fs
        | null freedOnOne = fPoints fs
        | otherwise = fPoints fs <> Map.fromList [ (pl, defaultAt ctx fs pl) | pl <- freedOnOne ]
    freedOnOne
        | isTrue# (reallyUnsafePtrEquality# (fFreed a) (fFreed b)) = []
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
                , Map.notMember pl (fPoints a), Map.notMember pl (fPoints b)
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
    anyMarked = Map.foldrWithKey (\pl pt ok -> markedIn pl pt || ok) False
    markedIn (Place o _) pt = not (isFrame o) && not (Set.null (ptDangling pt))
    isFrame = \case
        Frame _ -> True
        _ -> False
    held = heldObjects ctx facts
    kept :: Map Place a -> Map Place a
    kept = Map.filterWithKey (\pl _ -> Set.member (placeObject pl) held)

-- | Compute the set of objects in 'Facts' that are still reachable from
-- variable/global frames or live caller-nameable roots, following pointers
-- in 'fPoints', 'fMoved', 'fCopied', and unwritten default places (at the
-- current 'wholeAt' version), as well as any 'Within' children.
heldObjects :: Ctx Text -> Facts -> Set Target
heldObjects _ Unreached = Set.empty
heldObjects ctx facts = go Set.empty roots
  where
    names = lineages (map placeObject (Map.keys (fPoints facts) ++ Map.keys (fWhole facts) ++ Map.keys (fMoved facts)) ++ Map.keys (fLeftAlong facts))
    beyond = Map.fromListWith (++) [ (h, [t]) | t <- Set.toList names, Just h <- [holderOf t] ]
    -- Reallocated copies preserve source object liveness.
    pointed = Map.unionWith (<>) (fCopied facts) $ Map.fromListWith (<>)
        [ (placeObject pl, objectsOf pt) | (pl, pt) <- Map.toList (fPoints facts) ++ Map.toList (fMoved facts) ]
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
        Stored _ s k -> Map.notMember (Place h s) (fPoints facts) && Set.member k (wholeAt facts (Place h s))
        Within{} -> True
        _ -> False

-- | Collect all objects mentioned in 'Facts' along with their enclosing
-- ancestor objects.
namesIn :: Facts -> Set Target
namesIn Unreached = Set.empty
namesIn facts = lineages $
    map placeObject (Map.keys (fPoints facts) ++ Map.keys (fWhole facts) ++ Map.keys (fMoved facts))
    ++ [ placeObject pl | pt <- Map.elems (fPoints facts) ++ Map.elems (fMoved facts), pl <- Set.toList (ptTargets pt) ]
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

-- | True when @child@ lies inside the single value at @parent@: equal, a
-- direct field (or nested inside one), or element @0@ (since a pointer to an
-- array designates element @0@ rather than sibling elements).
withinElement :: [Step] -> [Step] -> Bool
withinElement parent child = case stripPrefix parent child of
    Just rest -> all (== Index "0" False) (takeWhile isIndexStep rest)
    Nothing   -> False

-- | Modification positions of the most specific enclosing whole-place
-- overwrite for a place (defaulting to @{0}@ for function entry).
wholeAt :: Facts -> Place -> Set Int
wholeAt Unreached _ = Set.empty
wholeAt facts (Place t s)
    | Map.null (fWhole facts) = Set.singleton 0
    | otherwise = case Map.foldlWithKey' pick Nothing (inObject t (fWhole facts)) of
        Just (_, ks) -> ks
        Nothing      -> Set.singleton 0
  where
    pick best (Place _ s') ks
        | withinElement s' s =
            let !len = length s'
            in case best of
                Just (bestLen, _) | bestLen >= len -> best
                _                                  -> Just (len, ks)
        | otherwise = best

-- | Default pointer value of a place with no explicit entry in 'fPoints':
-- empty for uninitialized locals and the @next@ link of a queue's tail node;
-- inherited from source objects for unwritten places in a reallocated copy;
-- otherwise pointing to the 'storedAt' object for each current 'wholeAt'
-- version. Dangling marks are materialized into 'fPoints' eagerly by
-- 'freeing'.
defaultAt :: Ctx Text -> Facts -> Place -> Pointer
defaultAt _ Unreached _ = pointingTo Set.empty
defaultAt ctx facts pl@(Place t s)
    | [Field f] <- s, not (null (cxQueues ctx)), any (\q -> quNext q == f && lastOf ctx q t) (cxQueues ctx) = pointingTo Set.empty
    | Map.member t (fCopied facts), Set.member 0 (wholeAt facts pl) =
        withAlong (startOf t <> mconcat [ fromMaybe (startOf o) (Map.lookup (Place o s) (fPoints facts)) <> each o | o <- Set.toList (copiesOf facts t) ])
    | otherwise = withAlong (startOf t)
  where
    withAlong pt
        | Map.null (fLeftAlong facts) = pt
        | otherwise = pt { ptDangling = ptDangling pt <> Set.fromList [ d | u <- ledFrom t, Just d <- [Map.lookup u (fLeftAlong facts)] ] }
    -- Entry-time targets for an object, excluding uninitialized locals and
    -- reallocated copies.
    startOf o = pointingTo $ Set.fromList
        [ Place (storedAt ctx o s k) []
        | k <- Set.toList (wholeAt facts (Place o s))
        , k /= 0 || (not (own o) && Map.notMember o (fCopied facts))
        ]
    each o
        | any isIndexStep s = fromMaybe mempty (Map.lookup (Place o (map anyElement s)) (fPoints facts))
        | otherwise = mempty
    own = \case
        Frame v -> Set.member v (cxLocals ctx)
        _       -> False

-- | Check whether @t@ is currently the tail node of queue @q@ (reached
-- directly via its @last@ field). 'Older' targets are excluded because a
-- former tail node may have acquired a successor.
lastOf :: Ctx Text -> Queue -> Target -> Bool
lastOf ctx q t = targetType ctx t == Just (quNode q) && case t of
    Stored h s _        -> lastIn h s
    Within _ (Just s) h -> lastIn h s
    _                   -> False
  where
    lastIn h s = case reverse s of
        Field f : rest -> f == quLast q && (ctName <$> placeType ctx (Place h (reverse rest))) == Just (quHolder q)
        _              -> False

-- | Current pointer value of a place, combining any explicit entry (or
-- 'defaultAt') with wildcard-index (@*@) targets, dangling marks, and (on
-- reads of unwritten indexed slots) other explicitly written @maySame@ slots
-- of the same object that are not proven distinct.
valueAt :: Ctx Text -> Facts -> Place -> Pointer
valueAt ctx facts = valueBeside ctx facts Set.empty

-- | Like 'valueAt', excluding cross-slot @maySame@ merging so writes, marks,
-- and 'freeing' materialisation do not freeze another index slot's value into
-- @fPoints@.
ownValueAt :: Ctx Text -> Facts -> Place -> Pointer
ownValueAt ctx facts pl@(Place t s) = case facts of
    Facts{} | selfPlace ctx pl -> pointingTo (Set.singleton (Place t []))
    Facts{} ->
        let own = Map.lookup pl (fPoints facts)
            value = fromMaybe (defaultAt ctx facts pl) own
            each
                | any isIndexStep s =
                    let wild = Place t (map anyElement s)
                    in if wild == pl then Nothing else Map.lookup wild (fPoints facts)
                | otherwise = Nothing
        in case each of
            Nothing -> value
            Just e ->
                let left = ptDangling e
                    others = if isNothing own then ptTargets e else Set.empty
                in value { ptTargets = ptTargets value <> others, ptDangling = ptDangling value <> left }
    Unreached -> pointingTo Set.empty

-- | Like 'valueAt', excluding dangling marks for objects in @behind@ (freed
-- behind an advancing cursor).
valueBeside :: Ctx Text -> Facts -> Set Target -> Place -> Pointer
valueBeside ctx facts behind pl@(Place t s) = case facts of
    Facts{} | selfPlace ctx pl -> pointingTo (Set.singleton (Place t []))
    Facts{} ->
        let own = Map.lookup pl (fPoints facts)
            value = fromMaybe (defaultAt ctx facts pl) own
            hasIdx = any isIndexStep s
            each
                | hasIdx =
                    let wild = Place t (map anyElement s)
                    in if wild == pl then Nothing else Map.lookup wild (fPoints facts)
                | otherwise = Nothing
            aliased
                | isNothing own, hasIdx =
                    [ pt'
                    | (Place _ s', pt') <- Map.toList (inObject t (fPoints facts))
                    , s' /= s, not (any isAnyIndex s'), maySame s' s
                    , not (apartSteps s' s)
                    ]
                | otherwise = []
            combined = case (each, aliased) of
                (Nothing, []) -> value
                _ ->
                    let left = maybe Set.empty ptDangling each <> foldMap ptDangling aliased
                        -- An unwritten concrete element inherits targets from the
                        -- wildcard-index entry and any written @maySame@ sibling slot.
                        others = (if isNothing own then maybe Set.empty ptTargets each else Set.empty) <> foldMap ptTargets aliased
                    in value { ptTargets = ptTargets value <> others, ptDangling = ptDangling value <> left }
        in if Set.null behind || Set.null (ptDangling combined)
           then combined
           else combined { ptDangling = Set.filter ahead (ptDangling combined) }
    Unreached -> pointingTo Set.empty
  where
    -- A pointer read ahead of a cursor cannot point to objects freed behind
    -- it.
    ahead d = maybe True (`Set.notMember` behind) (dgFreed d)
    apartSteps xs ys = length xs == length ys && any (uncurry (distinctIndex ctx facts)) (zip xs ys)

-- | Check whether a place is a self-referential field ('cxSelf'), which
-- points to its own enclosing object and therefore dies with that object
-- rather than dangling independently.
selfPlace :: Ctx Text -> Place -> Bool
selfPlace ctx (Place t s) = case s of
    [Field f] -> case Map.lookup f (cxSelf ctx) of
        Nothing        -> False
        Just Nothing   -> True
        Just (Just st) -> targetType ctx t == Just st
    _ -> False

-- | Pointer fields that own disjoint memory (no two instances alias the same
-- allocation). Valid when nothing copies the enclosing struct whole, nothing
-- addresses the field and every store passes 'freshOnce'.
onceFields :: Env -> Stores -> Set (Text, Text)
onceFields env stores = Set.fromList
    [ fld
    | (st, fields) <- Map.toList (envStructs env)
    , Set.notMember st copied
    , (f, ty) <- Map.toList fields
    , let ty' = resolveType env ty
    , ctPointers ty' >= 1, null (ctDims ty')
    , let fld = (st, f)
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let ss = Map.findWithDefault [] fld (stByField stores)
    , all (freshOnce env stores ss) ss
    ]
  where
    copied = structsWithin env (stCopied stores)

-- | Check that a store writes either zero/null, a fresh-allocation variable
-- stored into this field at most once in the function (not self-cyclic and not
-- reused across iterations of an enclosing loop), an in-place reallocation of
-- the same path, or the field's own saved value restored from an immutable local.
freshOnce :: Env -> Stores -> [(Fn, C.Node (Lexeme Text), C.Node (Lexeme Text))] -> (Fn, C.Node (Lexeme Text), C.Node (Lexeme Text)) -> Bool
freshOnce env stores ss (fn, lhs, rhs) =
    zeroIn (stZeros stores) rhs
    || directRealloc
    || case readPathOf (stripped rhs) of
        Just (Path v [])
            | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores)) ->
                notSelf v && declCount (fnBody fn) v == 1 && singleStore v && not (loopReused v)
            -- Restoring the field's prior value or storing an in-place
            -- reallocation from an unchanged local initialized from the same
            -- path (with unchanged path variables).
            | Just p <- readPathOf lhs, Set.notMember v (fnChanged fn), all (`Set.notMember` fnChanged fn) (pathVars p) ->
                case [ stripped e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ] of
                    [e] -> readPathOf e == Just p || (isReallocOf env p e && singleStore v)
                    _   -> False
        _ -> False
  where
    notSelf v = maybe True ((/= v) . pathRoot) (readPathOf lhs)
    singleStore v = length [ () | (fn', _, rhs') <- ss, fnName fn' == fnName fn, readPathOf (stripped rhs') == Just (Path v []) ] == 1
    loopReused v = or
        [ lhs `elem` bodyNodes && null [ () | Fix (VarDecl _ (L _ _ v') _) <- bodyNodes, v' == v ]
        | Fix n <- subnodes (fnBody fn)
        , body <- case n of
            WhileStmt _ b   -> [b]
            DoWhileStmt b _ -> [b]
            ForStmt _ _ _ b -> [b]
            _               -> []
        , let bodyNodes = subnodes body
        ]
    directRealloc = case readPathOf lhs of
        Just p -> all (`Set.notMember` fnChanged fn) (pathVars p) && isReallocOf env p rhs
        Nothing -> False

-- | Structurally disjoint singly-linked list fields: single-indirection
-- self-typed pointer fields. Nothing may copy the struct whole (or any
-- enclosing struct) or address the field. Every store must satisfy 'freshOnce'
-- (null, a single new allocation or a saved value).
plainLinks :: Env -> Stores -> Set (Text, Text)
plainLinks env stores = Set.fromList
    [ fld
    | (st, fields) <- Map.toList (envStructs env)
    , (f, ty) <- Map.toList fields
    , let ty' = resolveType env ty
    , ctPointers ty' == 1, null (ctDims ty'), ctName ty' == st
    , let fld = (st, f)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let ss = Map.findWithDefault [] fld (stByField stores)
    , all (freshOnce env stores ss) ss
    ]
  where
    copied = structsWithin env (stCopied stores)

-- | Struct fields that only ever hold null or a pointer to their own
-- enclosing object. Every store must be zero/null, @x->f = x@ (for an
-- unmodified @x@), or a store of one unmodified parameter through another
-- in a function called only by name with identical arguments for both. Neither
-- the struct nor any enclosing struct may be copied whole, and the field's
-- address is never taken.
selfFields :: Env -> (Text -> Bool) -> [Fn] -> Stores -> Set (Text, Text)
selfFields env byNameOnly fns stores = Set.fromList
    [ fld
    | (fld@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , any (\(_, _, rhs) -> not (zero rhs)) ss
    , all self ss
    ]
  where
    copied = structsWithin env (stCopied stores)
    zero = zeroIn (stZeros stores)
    pathOf' = readPathOf . stripped
    self (fn, lhs, rhs) = zero rhs || case (pathOf' lhs, pathOf' rhs) of
        (Just (Path x [Deref, Field _]), Just (Path y []))
            | x == y -> Set.notMember x (fnChanged fn)
            | Just i <- elemIndex x (fnParams fn), Just j <- elemIndex y (fnParams fn) ->
                Set.notMember x (fnChanged fn) && Set.notMember y (fnChanged fn) && byNameOnly (fnName fn) && all (sameArgs i j) (callsOf (fnName fn))
        _ -> False
    sameArgs i j args = case (lookup i (zip [0 ..] args) >>= pathOf', lookup j (zip [0 ..] args) >>= pathOf') of
        (Just a, Just b) -> a == b
        _                -> False
    callsByName = Map.fromListWith (++)
        [ (f, [args]) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn) ]
    callsOf name = Map.findWithDefault [] name callsByName

-- | Pointer fields that store only null or a pointer into memory owned by a
-- sibling field of an enclosing struct. Maps @(enclosingStruct, fieldPath)@ to
-- that sibling field name. Every non-zero store must place both paths in the
-- same object, for example:
--
-- > x->part.inner = &x->owned->key;
--
-- Valid RHS forms also include the sibling pointer, an array in that pointee or
-- a trivial accessor returning a pointer into the argument. The sibling field
-- must appear in 'onceFields'. Neither struct may be copied whole or have the
-- field addressed.
insideFields :: Env -> [Fn] -> Stores -> Set (Text, Text) -> Map (Text, [Text]) Text
insideFields env fns stores onces = Map.fromList
    [ (key, g)
    | (fld@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let shapes = [ shape s | s@(_, _, rhs) <- ss, not (zeroIn (stZeros stores) rhs) ]
    , Just ((key@(holder, _), g) : rest) <- [sequence shapes]
    , all (== (key, g)) rest
    , Set.notMember holder copied
    , Set.member (holder, g) onces
    ]
  where
    copied = structsWithin env (stCopied stores)
    shape (fn, lhs, rhs) = do
        Path x ls <- readPathOf lhs
        Path y rs <- into fn rhs
        let pre = map fst (takeWhile (uncurry (==)) (zip ls rs))
        fields <- traverse fieldName (drop (length pre) ls)
        Field g : _ <- Just (drop (length pre) rs)
        holder <- Map.lookup x (fnTypes fn) >>= \t -> foldM (pathStep env) t pre >>= structName env
        if x == y && not (null fields) then Just ((holder, fields), g) else Nothing
    fieldName = \case
        Field f -> Just f
        _       -> Nothing
    -- Extract the owning pointer field path for the pointee of @e@.
    into fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x >>= ownerPath
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) -> Map.lookup f accessors >>= \i -> lookup i (zip [0 ..] args) >>= into fn
        e' -> readPathOf e' >>= \p -> if isArray fn e' then ownerPath p else pointer p
    -- Peel off steps inside the pointed-to object, stopping at the last
    -- dereferenced field (requiring no further dereference afterward).
    ownerPath (Path x steps) = case break (== Deref) (reverse steps) of
        (_, Deref : Field g : outer) -> Just (Path x (reverse (Field g : outer)))
        _                            -> Nothing
    pointer p@(Path _ steps) = case reverse steps of
        Field _ : _ -> Just p
        _           -> Nothing
    isArray fn e = maybe False (not . null . ctDims) (typeOfExpr env (fnTypes fn) e)
    -- Single-statement accessor functions returning a pointer into one
    -- unmodified parameter, mapped to that parameter's 0-based index.
    accessors = Map.fromList
        [ (fnName fn, i)
        | fn <- fns
        , Fix (CompoundStmt [Fix (Return (Just e))]) <- [fnBody fn]
        , Just (Path v steps) <- [inside fn e]
        , Deref `notElem` drop 1 steps
        , Set.notMember v (fnChanged fn)
        , Just i <- [elemIndex v (fnParams fn)]
        ]
    inside fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x
        e' -> readPathOf e' >>= \p -> if isArray fn e' || null (pathSteps p) then Just p else Nothing

isAnyIndex :: Step -> Bool
isAnyIndex = (== Index "*" False)

isPopStep :: Step -> Bool
isPopStep = \case
    Index v True -> "#pop" `T.isPrefixOf` v
    _            -> False

isIndexStep :: Step -> Bool
isIndexStep = \case
    Index{}   -> True
    IndexAt{} -> True
    _         -> False

-- | Replace any array-index step with the wildcard index (@*@).
anyElement :: Step -> Step
anyElement = \case
    Index{}   -> Index "*" False
    IndexAt{} -> Index "*" False
    x         -> x

functionsIn :: Env -> SameFacts -> [Linked] -> Map Text (Set Text) -> Summaries -> Map Text Summary -> C.Node (Lexeme Text) -> [(Ctx Text, C.Node (Lexeme Text))]
functionsIn env same lists held effects done n@(Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ loc@(L _ _ name) params)) body ->
        let decayParam ty = case ctDims (resolveType env ty) of
                [_] -> let t' = resolveType env ty in t' { ctPointers = ctPointers t' + 1, ctDims = [] }
                _   -> ty
            own = [ (p, decayParam ty) | Just (p, ty) <- map (declType env) params ]
            ownTypes = Map.fromList own
            localTypes = Map.fromList (localsOf env (ownTypes <> envGlobals env) body)
            bodyNodes = subnodes body
            types = Map.unions [localTypes, ownTypes, envGlobals env]
            escaped = escapedVars env types body
            reached v = Set.member v escaped || Map.member v (envGlobals env)
            paths = Set.fromList [ p | e <- bodyNodes, Just p <- [readPathOf e], not (null (pathSteps p)) ]
                <> Set.fromList [ Path v [] | v <- Set.toList escaped <> [ g | Fix (VarExpr (L _ _ g)) <- bodyNodes, Map.member g (envGlobals env) ] ]
            places = [ (p, footprint env types reached p) | p <- Set.toList paths ]
            indices = Set.fromList [ i | p <- Set.toList paths, Index i True <- pathSteps p ]
                <> Set.fromList [ v | p <- Set.toList paths, IndexAt q <- pathSteps p, v <- pathVars q ]
                -- Arguments may serve as array indices inside callees.
                <> Set.fromList [ v | Fix (FunctionCall _ as) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- as, Map.member v types ]
            assigned = Set.fromList $
                [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- bodyNodes ]
                ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr] ]
            fixed = Set.fromList (map fst own) `Set.difference` assigned
            made = Map.fromList $
                [ (position e, ty) | e@(Fix FunctionCall{}) <- bodyNodes, Just t <- [typeOfExpr env types e], Just ty <- [pointee env t], ty /= "" ]
                ++ [ (position e, ty) | Fix (CastExpr cty e@(Fix FunctionCall{})) <- bodyNodes, Just ty <- [pointee env (typeOfDecl cty)], ty /= "" ]
            casts = Map.mapMaybe (\case { [c] -> Just c; _ -> Nothing }) $ Map.fromListWith (\a b -> nubOrd (a ++ b))
                [ (v, [c])
                | Fix (CastExpr cty (Fix (VarExpr (L _ _ v)))) <- bodyNodes
                , Just "" <- [Map.lookup v types >>= pointee env]
                , Just c <- [pointee env (typeOfDecl cty)], c /= ""
                ]
            withConstants =
                [ x
                | Fix (BinaryExpr a op b) <- bodyNodes, isJust (comparisonOf op)
                , (x, other) <- [(a, b), (b, a)]
                , isJust (constantOf env other) || isNullptr other
                ]
            nonPtr e = maybe True (\t -> let t' = resolveType env t in ctPointers t' == 0 && null (ctDims t')) (typeOfExpr env types e)
            withPaths =
                [ x
                | Fix (BinaryExpr a op b) <- bodyNodes, isJust (comparisonOf op)
                , nonPtr a, nonPtr b
                , x <- [a, b]
                ]
            -- Values compared against constants, other paths, or tested as
            -- conditions: non-pointer paths from parameters or globals, bare
            -- pointer parameters, paired buffer pointer fields (tested against
            -- null as @0@), and single-assignment call-result locals.
            pairedBuf q = case reverse (pathSteps q) of
                Field f : pre -> case Map.lookup (pathRoot q) types >>= \t -> foldM (pathStep env) t (reverse pre) >>= structName env of
                    Just st -> any ((== f) . fpBuffer) (Map.findWithDefault [] st (envPairs env))
                    Nothing -> False
                _ -> False
            compared = nubOrd
                [ (canonical q, numberFoot env types reached (sfKept same) (canonical q))
                | x <- withConstants ++ withPaths ++ concatMap tested (conditions body)
                , Just q <- [readPathOf (stripped x)]
                , Map.member (pathRoot q) ownTypes || Map.member (pathRoot q) (envGlobals env) || result q
                , maybe True (\t -> ctPointers (resolveType env t) == 0 || (null (pathSteps q) && Map.member (pathRoot q) ownTypes) || pairedBuf q || result q) (typeOfExpr env types x)
                ]
            declInits = Map.toList (Map.fromListWith (++) [ (v, [mInit]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) mInit) <- bodyNodes ])
            -- Single-assignment local holding the result of a single call
            -- (declared outside loops so iterations cannot overwrite it),
            -- keeping callee exit paths distinct by return value.
            result q = null (pathSteps q) && Set.member (pathRoot q) results
            results = Set.fromList
                [ v
                | (v, [Just ini]) <- declInits
                , Fix FunctionCall{} <- [stripped ini]
                , Set.notMember v changed
                , Set.notMember v looped
                ]
            -- Locals declared once with an initializer and never reassigned or
            -- address-taken; 'once' additionally excludes loop-local decls.
            onceAll =
                [ (v, ini)
                | (v, [Just ini]) <- declInits
                , Set.notMember v changed
                ]
            once = [ x | x@(v, _) <- onceAll, Set.notMember v looped ]
            looped = Set.fromList
                [ v
                | Fix nd <- bodyNodes
                , inner <- case nd of
                    WhileStmt _ b   -> [b]
                    DoWhileStmt b _ -> [b]
                    ForStmt _ _ _ b -> [b]
                    _               -> []
                , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- subnodes inner
                ]
            changed = Set.fromList $
                [ v | Fix (AssignExpr lhs _ _) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- [stripped lhs] ]
                ++ [ v | Fix (UnaryExpr o x) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
                ++ [ v | Fix (UnaryExpr C.UopAddress x) <- bodyNodes, Just v <- [addressedRoot isPtrVar x] ]
            isPtrVar v = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v types)
            callArgsOf e = case stripped e of
                Fix (FunctionCall _ args) -> [args]
                Fix (TernaryExpr _ a b)   -> callArgsOf a ++ callArgsOf b
                _                         -> []
            feet = Map.fromList [ (p, numberFoot env types reached (sfKept same) p) | e <- bodyNodes, Just p <- [readPathOf e] ]
            canonical = canonicalFor env same name types body
            ctx = Ctx
                { cxEnv = env
                , cxTypes = types
                , cxLocals = Map.keysSet localTypes
                , cxParams = map fst own
                , cxFixed = fixed
                , cxResult = Set.fromList
                    [ v
                    | Fix (Return (Just e)) <- bodyNodes
                    , isNothing (returnedValue env e)
                    , Fix (VarExpr (L _ _ v)) <- [stripped e]
                    , v `elem` map fst once
                    ]
                , cxResults = [ (args, v) | (v, ini) <- onceAll, Set.member v indices || Set.notMember v looped, args@(_ : _) <- callArgsOf ini ]
                , cxIndices = indices
                , cxName = name
                , cxLoc = loc
                , cxEffects = effects
                , cxDone = done
                , cxPlaces = places
                , cxEscaped = escaped
                , cxHolds = held
                , cxMade = made
                , cxCalls = Map.fromList
                    [ (position e, (showNodePlain f, line, args))
                    | e@(Fix (FunctionCall f args)) <- bodyNodes, Just (L (C.AlexPn _ line _) _ _) <- [getLexeme e] ]
                , cxCasts = casts
                , cxCompared = compared
                , cxLeast = Map.empty
                , cxKnownAt = Map.empty
                , cxKnown = Nothing
                , cxNotNull = const Set.empty
                , cxReturned = const False
                , cxSteady = Set.empty
                , cxFeet = feet
                , cxKept = sfKept same
                , cxZeros = sfZeros same
                , cxKeeps = sfKeeps same
                , cxSameEnds = sfSameEnds same
                , cxCanonical = canonical
                , cxUnlinks =
                    [ (j, k, lk)
                    | (lk, h, x) <- unlinksIn env lists types body
                    , Just j <- [elemIndex h (map fst own)], Just k <- [elemIndex x (map fst own)]
                    ]
                , cxQueues = []
                , cxLinks = Set.empty
                , cxOnce = Set.empty
                , cxInside = Map.empty
                , cxReports = True
                , cxSelf = Map.empty
                , cxFlagged = []
                , cxBreaks = []
                , cxUncounted = []
                , cxLetGo = []
                , cxTrims = []
                , cxAsks = Map.empty
                , cxSettled = (Set.fromList (map fst own) <> Map.keysSet localTypes) `Set.difference` changed `Set.difference` looped
                , cxSwept = []
                , cxHolding = Map.empty
                , cxNodes = []
                , cxOffList = Set.empty
                , cxExternal = Set.empty
                , cxConstPs = Map.empty
                , cxPopPairs = Map.empty
                , cxPopCounts = Set.empty
                , cxBound = Map.empty
                , cxSpecs = Set.empty
                , cxCbParams = Map.empty
                , cxKnownFns = Set.empty
                }
        in [(ctx, n)]
    FunctionDefn{} -> []
    _ -> concatMap (functionsIn env same lists held effects done) (toList node)

-- | Pointee type name of a pointer type, or 'Nothing' for non-pointers and
-- arrays. Returns @Just ""@ for byte/@void@ pointers (which may alias any
-- type), and prefixes remaining indirection levels with @"*"@ for pointers
-- to pointers.
pointee :: Env -> CType -> Maybe Text
pointee env t0 =
    let t = resolveType env t0
        bytes = ctName t `elem` ["void", "char", "uint8_t", "int8_t"]
    in if ctPointers t < 1 || not (null (ctDims t)) then Nothing
       else if ctPointers t == 1 then Just (if bytes then "" else ctName t)
       else Just (T.replicate (ctPointers t - 1) "*" <> ctName t)

-- | Map each struct name to all non-pointer field types it transitively
-- contains by value.
heldTypes :: Env -> Map Text (Set Text)
heldTypes env = Map.fromList [ (st, go Set.empty [st]) | st <- Map.keys (envStructs env) ]
  where
    go seen [] = seen
    go seen (s : rest) =
        let inner = [ ctName t | ft <- maybe [] Map.elems (Map.lookup s (envStructs env)), let t = resolveType env ft, ctPointers t == 0 ]
            new = filter (`Set.notMember` seen) inner
        in go (seen <> Set.fromList new) (new ++ rest)

------------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------------

isPointer :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isPointer ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> let t' = resolveType (cxEnv ctx) t in ctPointers t' > 0 && null (ctDims t')
    Nothing -> False

isPointerLike :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isPointerLike ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> let t' = resolveType (cxEnv ctx) t in ctPointers t' > 0 || not (null (ctDims t'))
    Nothing -> False

-- | Advance pointer-target offsets by an optional non-negative constant index
-- (or wildcard @*@ when the offset is unknown or already indexed).
shiftPointer :: Pointer -> Maybe Text -> Pointer
shiftPointer pt mIdx = pt { ptTargets = Set.map shift (ptTargets pt) }
  where
    step' = maybe (Index "*" False) (\c -> Index c False) mIdx
    shift (Place o off) = case reverse off of
        ix : rest | isIndexStep ix -> Place o (reverse rest ++ [if ix == Index "0" False then step' else Index "*" False])
        _                          -> Place o (off ++ [step'])

-- | Resolve a 'Path' to the concrete 'Place's it may denote and their C
-- types, following pointer targets at each dereference.
placesOf :: Ctx Text -> Facts -> Path -> [(Place, Maybe CType)]
placesOf ctx facts (Path root steps) = case Map.lookup root (cxTypes ctx) of
    Nothing -> []
    Just ty -> walkSteps ctx facts [(Place (Frame root) [], Just (resolveType (cxEnv ctx) ty))] steps

-- | Advance a list of typed places along a sequence of 'Step's. Struct
-- fields and inline array elements stay within the same object; pointer
-- dereferences and indexing through pointers continue in the pointed-to
-- objects.
walkSteps :: Ctx Text -> Facts -> [(Place, Maybe CType)] -> [Step] -> [(Place, Maybe CType)]
walkSteps ctx facts = foldl' (\ps s -> nubOrdOn fst (concatMap (next s) ps))
  where
    env = cxEnv ctx
    next s (pl@(Place t off), ty) = case s of
        Field f -> [(Place t (off ++ [Field f]), ty >>= \ty' -> stepType env ty' s)]
        _ | maybe False (not . null . ctDims) ty -> [(Place t (off ++ [element s]), ty >>= \ty' -> stepType env ty' (element s))]
        Deref -> [ (q, ty >>= derefType env) | q <- pointsTo pl ]
        _ -> [ (Place o (off' ++ [s]), ty >>= derefType env) | Place o off' <- pointsTo pl ]
    element = \case
        Deref -> Index "0" False
        x     -> x
    pointsTo pl = Set.toList (ptTargets (valueAt ctx facts pl))

-- | Evaluate the pointer value read from a path (or the place itself for an
-- array, via array-to-pointer decay). A pointer read through a cursor is
-- marked ahead of that cursor and excludes objects freed behind it.
pathValue :: Ctx Text -> Facts -> Path -> Pointer
pathValue ctx facts p = foldMap value (placesOf ctx facts p)
  where
    holder = throughOf ctx p
    names = maybe Set.empty (cursorNames facts) holder
    -- Include 'passed' keys for this path through the cursor or its copies,
    -- tracking objects already freed behind a matching path.
    keys = names <> case holder of
        Just h | null (pathSteps h) -> Set.map (\c -> passed (pathName p { pathRoot = c })) names
        _ -> Set.empty
    behind = Set.unions [ Map.findWithDefault Set.empty n (fBehind facts) | Facts{} <- [facts], n <- Set.toList keys ]
    value (pl, ty)
        | maybe False (not . null . ctDims) ty = pointingTo (Set.singleton pl)
        -- A self-referential field is not ahead of the pointer to its
        -- enclosing object, since freeing through that pointer frees the
        -- object itself.
        | selfPlace ctx pl = valueBeside ctx facts behind pl
        | otherwise = let v = valueBeside ctx facts (if apart pl then behind else Set.empty) pl in v { ptAhead = ptAhead v <> names }
    -- Check whether @pl@ cannot alias objects freed behind the cursor (true
    -- for singly-owned list links in 'cxLinks' and single-owner fields in
    -- 'cxOnce').
    apart pl@(Place o st) = case reverse st of
        Field f : pre -> case (if null pre then targetType ctx o else ctName <$> placeType ctx (Place o (reverse pre))) of
            Just ty -> Set.member (ty, f) (cxLinks ctx) || Set.member (ty, f) (cxOnce ctx)
            Nothing -> False
        _ -> selfPlace ctx pl

-- | Prefix of a path up to the last pointer dereference (or pointer-index
-- step), i.e. the pointer holding the object that contains the final place.
throughOf :: Ctx Text -> Path -> Maybe Path
throughOf ctx (Path root steps) = Map.lookup root (cxTypes ctx) >>= \ty ->
    (\k -> Path root (take k steps)) <$> go Nothing (Just (resolveType env ty)) (zip [0 ..] steps)
  where
    env = cxEnv ctx
    go hop _ [] = hop
    go hop ty ((k, st) : rest) = case st of
        Field _ -> go hop (ty >>= \t -> stepType env t st) rest
        _ | maybe False (not . null . ctDims) ty -> go hop (ty >>= \t -> stepType env t st) rest
          | otherwise -> go (Just k) (ty >>= derefType env) rest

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

-- | All cursor names aliasing @p@: for a bare variable, the variable itself
-- plus all current copies in 'fSame'; otherwise its formatted path name.
cursorNames :: Facts -> Path -> Set Text
cursorNames facts p
    | null (pathSteps p), Facts{} <- facts = Set.insert (pathRoot p) (Map.findWithDefault Set.empty (pathRoot p) (fSame facts))
    | otherwise = Set.singleton (pathName p)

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

-- | Prefix a path key with @"~"@ to record objects freed behind that path
-- after its base cursor advanced past them.
passed :: Text -> Text
passed = ("~" <>)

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
    { fPoints = Map.map (\pt -> if Set.null (ptAhead pt) then pt else pt { ptAhead = Set.filter keep (ptAhead pt) }) (fPoints facts)
    , fBehind = if onward || Map.null (fBehind facts) then fBehind facts else Map.filterWithKey (\k _ -> keep k) (fBehind facts)
    , fVia = if Map.null (fVia facts) then fVia facts else Map.filterWithKey (\k _ -> keep k) (fVia facts)
    , fFrom = if Map.null (fFrom facts) then fFrom facts else Map.mapMaybeWithKey (\k (hs, f) -> let hs' = Set.filter keep hs in if keep k && f `notElem` links && not (Set.null hs') then Just (hs', f) else Nothing) (fFrom facts)
    , fLoose = if Map.null (fLoose facts) then fLoose facts else Map.filterWithKey (\k (f, _, _) -> keep k && f `notElem` links) (fLoose facts)
    }
  where
    keep k = not (any (`nameThrough` k) names)
    -- Trailing field names of modified places in live objects.
    links = [ f | n <- names, not (freed n), let f = T.takeWhileEnd (\c -> c == '_' || isAlphaNum c) n, f /= n ]

-- | Abstract pointer value (target places and dangling marks) of a C
-- expression.
valueOf :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Pointer
valueOf _ Unreached _ = pointingTo Set.empty
valueOf ctx facts e@(Fix node) = case node of
    ParenExpr x -> valueOf ctx facts x
    -- Narrow an untyped 'Within' target using the cast pointee type.
    CastExpr ty x -> case pointee (cxEnv ctx) (typeOfDecl ty) of
        Just t -> retyped t (valueOf ctx facts x)
        _      -> valueOf ctx facts x
    LiteralExpr{} -> pointingTo Set.empty
    UnaryExpr C.UopAddress x -> addressOf ctx facts x
    BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] -> case (isPointerLike ctx a, isPointerLike ctx b) of
        (True, False)                   -> offset op a b
        (False, True) | op == C.BopPlus -> offset op b a
        _                               -> pointingTo Set.empty
    TernaryExpr _ a b -> valueOf ctx facts a <> valueOf ctx facts b
    AssignExpr _ C.AopEq rhs -> valueOf ctx facts rhs
    _ | number -> pointingTo Set.empty
    FunctionCall f args -> pointingTo (callTargets ctx facts e f args)
    _ | Just p <- readPathOf e -> pathValue ctx facts p
    _ -> pointingTo Set.empty
  where
    offset op base delta =
        let pt = valueOf ctx facts base
        in case constantOf (cxEnv ctx) delta of
            Just 0                  -> pt
            Just c | op == C.BopPlus, c > 0 -> shiftPointer pt (Just (T.pack (show c)))
            _                       -> shiftPointer pt Nothing
    -- Integer expressions cannot produce pointer targets.
    number = maybe False (isIntegerType (cxEnv ctx)) (typeOfExpr (cxEnv ctx) (cxTypes ctx) e)

-- | Refine untyped (@Within ""@) targets in a 'Pointer' to pointee type @t@.
retyped :: Text -> Pointer -> Pointer
retyped t pt = pt { ptTargets = Set.map (\(Place o s) -> Place (retype t o) s) (ptTargets pt) }

retype :: Text -> Target -> Target
retype t = \case
    Within "" s x | t /= "" -> Within t s x
    x -> x

-- | Evaluate an address-of expression (@&x@) as a pointer to its resolved
-- places.
addressOf :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Pointer
addressOf ctx facts x = case readPathOf x of
    Just p  -> pointingTo (Set.fromList (map fst (placesOf ctx facts p)))
    Nothing -> pointingTo Set.empty

-- | Compute target places for a call return value: new memory ('Made'),
-- argument-derived places from the callee 'Returns' summary or (for
-- unsummarised callees) 'Within' pointer argument targets. Fall back to 'Made'
-- when there are no pointer arguments.
callTargets :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Set Place
callTargets ctx facts e f args = case returnsOf ctx f args of
    Just (Returns new places _ reached) -> Set.unions ([ made | new ] ++
        [ Set.map (`Place` callerIndices ctx args off) (rootObjects ctx facts args root steps) | (root, steps, off) <- Set.toList places ] ++
        [ Set.map (\t -> Place (within ty t) []) (rootObjects ctx facts args root steps) | (root, steps) <- Set.toList reached ])
    Nothing -> case [ Place (within ty t) [] | a <- args, isPointerLike ctx a, t <- Set.toList (objectsOf (valueOf ctx facts a)) ] of
        [] -> Set.singleton (Place (Within ty Nothing (Frame "")) [])
        ts -> Set.fromList ts
  where
    made = Set.singleton (Place (Made (position e)) [])
    ty = fromMaybe "" (resultType >>= pointee (cxEnv ctx))
    -- Return type of the call, falling back to the function or
    -- function-pointer signature in 'envFunctions'.
    resultType = typeOfExpr (cxEnv ctx) (cxTypes ctx) e <|> do
        key <- case calleeName ctx f of
            Just name -> Just name
            Nothing   -> ctName <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
        sigReturn <$> Map.lookup key (envFunctions (cxEnv ctx))

-- | Known 'Returns' summary for a callee: reallocation (fresh copy of
-- conditionally freed arguments), known allocator ('envAllocSizes'), or
-- summarized function ('cxDone').
returnsOf :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Returns
returnsOf ctx f args
    | not (null reallocated) = Just (Returns True Set.empty (Set.fromList reallocated) Set.empty)
    | otherwise = case resolvedCallee ctx f args of
        Just name
            | Map.member name (envFreshAllocs (cxEnv ctx)) -> Just (Returns True Set.empty Set.empty Set.empty)
            | Just k <- Map.lookup name (envReallocs (cxEnv ctx)) -> Just (Returns True Set.empty (Set.singleton (Param k, [])) Set.empty)
            | otherwise -> Map.lookup name (cxDone ctx) >>= suReturns
        Nothing -> case indirectCallees ctx f of
            gs@(_ : _) -> foldr1 (<>) <$> traverse (\g -> Map.lookup g (cxDone ctx) >>= suReturns) gs
            []         -> Nothing
  where
    -- Arguments conditionally freed on non-null return are copied into the
    -- new allocation.
    reallocated = [ (fsRoot fr, fsSteps fr) | fr <- calleeFreesAt ctx f args, fsUnlessNull fr, not (fsAlong fr) ]

-- | Targets referenced by a callee's @(root, steps)@: the objects a parameter
-- points into when @steps@ is empty, or the targets stored at the resolved
-- 'holdersOf' places otherwise.
rootObjects :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Set Target
rootObjects ctx facts args root steps = case root of
    Param k  -> argObjects ctx facts args k steps
    Global g -> Set.unions [ objectsOf (valueAt ctx facts pl) | pl <- holdersOf ctx facts args (Global g) steps ]
    Asked{}  -> Set.empty

-- | Targets referenced by a callee's @(paramIndex, steps)@: the objects
-- argument @k@ points into when @steps@ is empty, or the targets stored at
-- the resolved 'argPlaces' otherwise.
argObjects :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Int -> [Step] -> Set Target
argObjects ctx facts args k steps = case lookup k (zip [0 ..] args) of
    Nothing -> Set.empty
    Just arg
        | null steps -> objectsOf (valueOf ctx facts arg)
        | otherwise -> Set.unions [ objectsOf (valueAt ctx facts pl) | (pl, _) <- argPlaces ctx facts args k steps ]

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

-- | Translate callee @(paramIndex, steps)@ into caller 'Place' values. Continue
-- from the argument path for direct struct fields or pointer targets for
-- dereference/index steps.
argPlaces :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Int -> [Step] -> [(Place, Maybe CType)]
argPlaces ctx facts args k steps0 = case (lookup k (zip [0 ..] args), callerIndices ctx args steps0) of
    (Nothing, _) -> []
    (_, []) -> []
    (Just arg, steps@(Field _ : _)) -> case readPathOf arg of
        Just p  -> placesOf ctx facts p { pathSteps = pathSteps p ++ steps }
        Nothing -> []
    (Just arg, s : rest) ->
        let ty = typeOfExpr (cxEnv ctx) (cxTypes ctx) arg >>= derefType (cxEnv ctx)
            first pl@(Place o off) = case s of
                Deref -> pl
                _     -> Place o (off ++ [s])
        in walkSteps ctx facts [ (first pl, ty) | pl <- Set.toList (ptTargets (valueOf ctx facts arg)) ] rest

-- | Instantiate callee index placeholders (@"#k"@ for parameters, @"#ret"@
-- for the returned index) with the caller's argument variables, constants,
-- result local, or wildcard @"*"@.
callerIndices :: Ctx Text -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
callerIndices ctx args = indicesIn (cxTypes ctx) args . map atResult
  where
    -- Map @"#ret"@ to the single-assignment local storing this call result.
    atResult st
        | st == resultIndex = maybe (Index "*" False) (`Index` True) (lookup args (cxResults ctx))
        | otherwise = st

-- | Substitute parameter index placeholders (@"#k"@) in callee steps using
-- the caller's argument expressions and variable table, replacing @"#ret"@
-- with @"*"@.
indicesIn :: Map Text CType -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
indicesIn types args = map $ \case
    st | st == resultIndex -> Index "*" False
    Index n False | Just k <- paramIndex n -> case stripped <$> lookup k (zip [0 ..] args) of
        Just (Fix (VarExpr (L _ _ v))) | Map.member v types -> Index v True
        Just (Fix (LiteralExpr _ (L _ _ c)))                -> Index c False
        _                                                   -> Index "*" False
    x -> x
  where
    paramIndex :: Text -> Maybe Int
    paramIndex n = case T.stripPrefix "#" n of
        Just k | Right (i, rest) <- TR.decimal k, T.null rest -> Just i
        _                                                     -> Nothing

-- | 1-based byte offset of an expression (always nonzero, reserving @0@ for
-- function entry), used to identify allocations and modification sites.
position :: C.Node (Lexeme Text) -> Int
position e = maybe 1 (\(L (C.AlexPn o _ _) _ _) -> o + 1) (getLexeme e)

calleeName :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
calleeName ctx = \case
    Fix (VarExpr (L _ _ v))
        | Just g <- Map.lookup v (cxBound ctx) -> Just g
        | Map.notMember v (cxTypes ctx)        -> Just v
    _ -> Nothing

-- | Strip any callback-specialisation suffix while keeping static file tags
-- (@#tuN@) needed to query 'Effects.Summaries' and 'envFunctions'.
baseName :: Text -> Text
baseName = fst . T.breakOn "#cb("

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

specKey :: Text -> Map Text Text -> Text
specKey f binds
    | Map.null binds = f
    | otherwise = f <> "#cb(" <> T.intercalate "," [ p <> "=" <> g | (p, g) <- Map.toAscList binds ] <> ")"

-- | Extract a concrete defined function name passed as a callback argument
-- (directly, via @&@, or forwarded through a 'cxBound' parameter).
boundArgOf :: Set Text -> Map Text CType -> Map Text Text -> C.Node (Lexeme Text) -> Maybe Text
boundArgOf knownFns types bound arg = case stripped arg of
    Fix (VarExpr (L _ _ v)) ->
        Map.lookup v bound <|> if Set.member v knownFns && Map.notMember v types then Just v else Nothing
    Fix (UnaryExpr C.UopAddress x) -> case stripped x of
        Fix (VarExpr (L _ _ v)) | Set.member v knownFns && Map.notMember v types -> Just v
        _ -> Nothing
    _ -> Nothing

-- | Resolve a call to its specialised function key when one exists in
-- 'cxSpecs', falling back to 'calleeName'.
resolvedCallee :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Text
resolvedCallee ctx fe args = do
    f <- calleeName ctx fe
    let binds = Map.fromList
            [ (p, g)
            | (i, p) <- Map.findWithDefault [] f (cxCbParams ctx)
            , Just arg <- [lookup i (zip [0 ..] args)]
            , Just g <- [boundArgOf (cxKnownFns ctx) (cxTypes ctx) (cxBound ctx) arg]
            ]
        key = specKey f binds
    Just (if not (Map.null binds) && Set.member key (cxSpecs ctx) then key else f)

-- | Replace a bound callback parameter in a callee expression with its concrete
-- target function for 'callEffects'.
substCallee :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
substCallee ctx fe = case fe of
    Fix (VarExpr (L pos _ v)) | Just g <- Map.lookup v (cxBound ctx) -> Fix (VarExpr (L pos C.IdVar g))
    _ -> fe

-- | Place overwritten whole by a zeroing call (@memset(..., 0, n)@,
-- @crypto_memzero@ or @sodium_memzero@). Requires a single non-array target in
-- a concrete ('strong') object where the pointee type matches @sizeof@.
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
    | otherwise = facts { fPoints = Map.insert pl value { ptDangling = Set.insert d (ptDangling value) } (fPoints facts) }
  where
    value = ownValueAt ctx facts pl

-- | Free effects of a call, resolving direct names, 'builtinFrees' (including
-- @memory_dealloc_cb@ / @memory_realloc_cb@), and internal indirect call
-- targets via 'Effects.indirectTargets'.
calleeFrees :: Ctx Text -> C.Node (Lexeme Text) -> [Frees]
calleeFrees ctx f = calleeFreesAt ctx f []

-- | Like 'calleeFrees', resolving callback-specialised callees using @args@.
calleeFreesAt :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Frees]
calleeFreesAt ctx f args = case resolvedCallee ctx f args of
    Just name -> frees name
    Nothing -> case typeOfExpr (cxEnv ctx) (cxTypes ctx) f >>= (`Map.lookup` builtinFrees) . ctName . resolveType (cxEnv ctx) of
        Just frs -> frs
        Nothing -> case indirectCallees ctx f of
            [g]        -> frees g
            gs@(_ : _) -> foldr1 eitherFrees (map frees gs)
            []         -> []
  where
    frees k = maybe (Map.findWithDefault [] k builtinFrees) suFrees (Map.lookup k (cxDone ctx))

------------------------------------------------------------------------------
-- Changes
------------------------------------------------------------------------------

-- | Record that a place may have been modified at @pos@ to hold an unknown
-- object ('changedName'). Retains prior targets and dangling marks unless
-- the enclosing object is already freed for good. Callers must retire prior
-- objects at @changedName ctx pos pl@ first (see 'changePlaces').
changePlace :: Ctx Text -> Int -> Place -> Facts -> Facts
changePlace _ _ _ Unreached = Unreached
changePlace ctx pos pl@(Place t _) facts =
    facts { fPoints = Map.insert pl (pointingTo (Set.insert (Place (changedName ctx pos pl) []) kept)) { ptDangling = left } (fPoints facts) }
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
changePlaces ctx pos pls facts = foldl' (flip (changePlace ctx pos)) (retireAll (map (changedName ctx pos) pls) facts) pls

-- | Overwrite a whole place (e.g. a struct assignment or zeroing) at @pos@,
-- retiring prior objects from @pos@ under that prefix, clearing nested
-- 'fPoints'/'fWhole' entries, and recording @pos@ in 'fWhole'.
changeWhole :: Int -> Place -> Facts -> Facts
changeWhole pos (Place t s) facts = case renaming retired facts of
    Unreached -> Unreached
    facts' -> facts'
        { fPoints = deleteUnder (fPoints facts')
        , fWhole = Map.insert (Place t s) (Set.singleton pos) (deleteUnder (fWhole facts'))
        }
  where
    deleteUnder m =
        let obj = inObject t m
        in if Map.null obj then m else Map.difference m (Map.filterWithKey (\(Place _ s') _ -> withinElement s s') obj)
    retired = \case
        x@(Stored t' s' k) | t' == t, withinElement s s', k == pos -> older x
        x -> x

-- | Assign a struct value as a whole at @pos@ from @srcs@ into @dsts@,
-- copying direct (non-dereferenced) pointer fields from @srcs@. If @srcs@
-- is empty, destination pointer fields remain unknown (after 'changeWhole'
-- for a single strong target).
copyWhole :: Ctx Text -> Int -> Maybe CType -> [Place] -> [Place] -> Facts -> Facts
copyWhole _ _ _ _ _ Unreached = Unreached
copyWhole ctx pos ty dsts srcs facts = foldl' copy (if one then foldl' (flip (changeWhole pos)) facts dsts else facts) (if null srcs then [] else dsts)
  where
    -- Strong update only when writing a single concrete target; otherwise
    -- merge with prior values.
    one = case dsts of
        [pl] -> strongPlace pl
        _    -> False
    -- Relative steps to direct pointer fields of @ty@, plus any sub-places
    -- explicitly recorded in @srcs@.
    rels = nubOrd $ maybe [] (pointerSteps (cxEnv ctx) . resolveType (cxEnv ctx)) ty
        ++ [ drop (length sb) s' | Facts{} <- [facts], Place tb sb <- srcs, Place _ s' <- Map.keys (inObject tb (fPoints facts)), sb `isPrefixOf` s', s' /= sb ]
    copy fs (Place t s) = foldl' (\fs' rel -> put fs' (Place t (s ++ rel)) (given rel)) fs rels
    given rel = mconcat [ valueAt ctx facts q | Place tb sb <- srcs, q <- eachElement facts (Place tb (sb ++ rel)) ]
    put Unreached _ _ = Unreached
    put fs pl v = fs { fPoints = Map.insert pl (if one then v else v <> valueAt ctx fs pl) (fPoints fs) }

-- | Resolve the source places of a struct-valued expression; returns @[]@
-- for zero-valued expressions (including zero-only globals).
structPlaces :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [Place]
structPlaces ctx facts e
    | zeroIn (cxZeros ctx) e = []
    | otherwise = maybe [] (map fst . placesOf ctx facts) (readPathOf (stripped e))

-- | Relative step sequences to every direct pointer field inside a value of
-- type @ty@ (stopping at pointers, using wildcard @"*"@ for inline arrays,
-- bounded to depth 8).
pointerSteps :: Env -> CType -> [[Step]]
pointerSteps env = go (8 :: Int)
  where
    go n ty
        | n <= 0 = []
        | not (null (ctDims ty)) = map (Index "*" False :) (go (n - 1) ty { ctDims = drop 1 (ctDims ty) })
        | ctPointers ty > 0 = [[]]
        | otherwise =
            [ Field f : rest
            | (f, fty) <- maybe [] Map.toList (Map.lookup (ctName ty) (envStructs env))
            , rest <- go (n - 1) (resolveType env fty)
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

-- | Clear all recorded 'fPoints' and 'fWhole' entries for local variable @v@
-- (e.g. on re-declaration of a local struct inside a loop).
forget :: Text -> Facts -> Facts
forget _ Unreached = Unreached
forget v facts = facts
    { fPoints = dropFrame (fPoints facts)
    , fWhole = dropFrame (fWhole facts)
    }
  where
    frame = Frame v
    dropFrame m =
        let obj = inObject frame m
        in if Map.null obj then m else Map.difference m obj

-- | Update 'fFrom' and 'fLoose' after assigning @rhs@ to variable @v@:
-- propagates link provenance from copied variables, or records @v@ as read
-- from a singly-owned list link (e.g. @p = pp->next@). Takes the facts
-- @before@ the assignment (for @pp@'s prior copies) and @facts@ after it.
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
-- into a single strong place (e.g. @ev->deleted = next@). Takes the facts
-- after the store.
storeLink :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Facts -> Facts
storeLink _ _ _ Unreached = Unreached
storeLink ctx lhs rhs facts = case (readPathOf (stripped lhs), copyOf ctx rhs >>= (`Map.lookup` fLoose facts)) of
    (Just q, Just (f, ls, _)) | [(Place t _, _)] <- placesOf ctx facts q, strongTarget t -> facts { fLoose = Map.insert (pathName q) (f, ls, q) (fLoose facts) }
    _ -> facts

-- | Assign pointer @value@ (optionally copied from @source@) to @v@. If @v@ is
-- an array index ('cxIndices'), retire objects under @v@-indexed places and
-- narrow pointers into those elements back to the enclosing array. Save retired
-- element values into 'fMoved' under wildcard indices.
-- | Retire existing places/targets indexed by @v@ into 'fMoved' (when @v@ is
-- in 'cxIndices') before @v@ takes a new value.
retireIndexVar :: Ctx Text -> Text -> Facts -> Facts
retireIndexVar _ _ Unreached = Unreached
retireIndexVar ctx v facts
    | Set.notMember v (cxIndices ctx) = facts
    | otherwise = case renaming rename facts of
        Unreached -> Unreached
        facts'@Facts{} -> facts'
            { fPoints = Map.map movePointer (Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fPoints facts'))
            , fWhole = Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fWhole facts')
            , fMoved = Map.unionWith (<>) (fMoved facts') (Map.fromListWith (<>) left)
            , fPopped = Set.filter (\(_, ix) -> not (mentions [ix])) (fPopped facts')
            }
  where
    mentions = any (\case
        Index i True -> i == v
        IndexAt q    -> v `elem` pathVars q
        _            -> False)
    rename = \case
        t@(Stored _ s _) | mentions s -> older t
        t -> t
    cut (Place o s) = Place o (takeWhile (not . mentions . pure) s)
    movePointer pt = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
    left =
        [ (Place t (map anyElement s), renamePointer (deeply rename) pt)
        | (Place t s, pt) <- Map.toList (fPoints facts), mentions s, not (Set.null (ptTargets pt) && Set.null (ptDangling pt)) ]
        ++ [ (Place t (map anyElement s), renamePointer (deeply rename) (Pointer (Set.singleton (Place o [])) (maybe Set.empty Set.singleton (Map.lookup o (fFreed facts))) Set.empty))
           | o@(Stored t s k) <- Set.toList (namesIn facts), mentions s
           , Map.notMember (Place t s) (fPoints facts), Set.member k (wholeAt facts (Place t s)) ]

assignVar :: Ctx Text -> Text -> Maybe Text -> Pointer -> Facts -> Facts
assignVar ctx v source value facts = assignVarWith True ctx v source value facts

assignVarWith :: Bool -> Ctx Text -> Text -> Maybe Text -> Pointer -> Facts -> Facts
assignVarWith retireIdx ctx v source value facts = case unrelate onward [v] moved of
    Unreached -> Unreached
    facts'
        | isPointerVar -> copied facts' { fPoints = Map.insert (Place (Frame v) []) (unahead (movePointer value)) (fPoints facts') }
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
            { fSame = Map.insert v group (foldl' (\m u -> Map.insertWith (<>) u (Set.singleton v) m) others (Set.toList group))
            , fBehind = foldl' (\m (k, ts) -> Map.insertWith (<>) k ts m) (fBehind fs)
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
    mentions = any (\case
        Index i True -> i == v
        IndexAt q    -> v `elem` pathVars q
        _            -> False)
    rename = \case
        t@(Stored _ s _) | mentions s -> older t
        t -> t
    cut (Place o s) = Place o (takeWhile (not . mentions . pure) s)
    movePointer pt
        | isIndex = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
        | otherwise = pt
    moved
        | not isIndex = facts
        | otherwise = retireIndexVar ctx v facts

-- | Pointer places (with path names) that a call may modify. A place qualifies
-- if the footprint overlaps callee write effects and pointer arguments or
-- globals can access the enclosing object.
changedBy :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> [(Place, Text)]
changedBy ctx f args facts = nubOrd
    [ (pl, pathName p)
    | (p, foot) <- cxPlaces ctx
    , changes foot
    , (pl, ty) <- placesOf ctx facts p
    , holdsPointer ty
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
    inside = Map.fromListWith (<>) [ (h, os) | (Place t _, pt) <- Map.toList (fPoints facts) ++ Map.toList (fMoved facts), let os = objectsOf pt, not (Set.null os), h <- ledFrom t ]
    go seen [] = seen
    go seen (t : rest) =
        let next = Set.difference (Map.findWithDefault Set.empty t inside <> Map.findWithDefault Set.empty t (fCopied facts)) seen
        in go (seen <> next) (Set.toList next ++ rest)

-- | Record a pointer store through @lhs@. Performs a strong update when
-- @lhs@ resolves to a single place in a concrete object, a weak update when
-- it resolves to multiple or summary places, and falls back to
-- 'changePlaces' over all effect-compatible places when @lhs@ cannot be
-- resolved to a path.
stored :: Ctx Text -> Int -> C.Node (Lexeme Text) -> Pointer -> Facts -> Facts
stored _ _ _ _ Unreached = Unreached
stored ctx pos lhs value facts = case map fst <$> (placesOf ctx facts <$> readPathOf lhs) of
    Just [pl] | strong pl -> unrelate onward named facts { fPoints = Map.insert pl value (fPoints facts) }
    Just pls@(_ : _) -> unrelate onward named facts { fPoints = foldl' (\m pl -> Map.insert pl (value <> ownValueAt ctx facts pl) m) (fPoints facts) pls }
    _ -> unrelate False [ pathName p | (p, foot) <- cxPlaces ctx, mayBe foot ] $
        changePlaces ctx pos (nubOrd [ pl | (p, foot) <- cxPlaces ctx, mayBe foot, (pl, ty) <- placesOf ctx facts p, holdsPointer ty ]) facts
  where
    named = maybe [] (pure . pathName) (readPathOf lhs)
    onward = any (`Set.member` ptAhead value) named
    at = storeAt (cxEffects ctx) (cxTypes ctx) reached lhs
    mayBe foot = maybe True (\e -> mayChange (cxEffects ctx) e foot) at
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))
    -- A place inside a concrete object rather than an 'Older' or 'Within'
    -- summary.
    strong (Place t _) = case t of
        Older{}  -> False
        Within{} -> False
        _        -> True

-- | Resolve objects freed by a call from the 'Frees' list in pre-call facts and
-- narrow untyped 'Within' targets to 'fsType'. Return every freed target with a
-- 'Dangling' mark, cursor names (for direct argument frees) and the callee
-- @(param, steps)@ key.
freedBy :: Ctx Text -> C.Node (Lexeme Text) -> ((Root, [Step]) -> Bool) -> [Frees] -> [C.Node (Lexeme Text)] -> Facts -> [(Target, Dangling, Set Text, (Root, [Step]))]
freedBy ctx e leaving frees args facts =
    [ (t', Dangling (Just t') (if fsUnlessNull fr then Just (Made (position e)) else Nothing) False (not (fsAlong fr) && (fsLeft fr || leaving (fsRoot fr, fsSteps fr))) (fsAlong fr), names, (fsRoot fr, fsSteps fr))
    | fr <- frees
    , let names
            | fsAlong fr = Set.empty
            | otherwise = case (fsSteps fr, fsRoot fr) of
                ([], Param k) | Just p <- lookup k (zip [0 ..] args) >>= readPathOf . stripped -> cursorNames facts p
                ([], Global g) -> cursorNames facts (Path g [])
                _ -> Set.empty
    , t <- Set.toList (rootObjects ctx facts args (fsRoot fr) (fsSteps fr))
    , let t' = if fsAlong fr then within (fsType fr) t else retype (fsType fr) t
    ]

-- | Targets unconditionally freed by a call on every exit path: 'fsSure'
-- entries that resolve to a single concrete object ('oneObject').
sureFrees :: Ctx Text -> [Frees] -> [C.Node (Lexeme Text)] -> Facts -> Set Target
sureFrees ctx frees args facts = Set.fromList
    [ t
    | fr <- frees, fsSure fr, not (fsAlong fr)
    , [t] <- [Set.toList (rootObjects ctx facts args (fsRoot fr) (fsSteps fr))]
    , oneObject t
    ]

-- | Mark freed objects in 'Facts'. Every pointer overlapping a freed object
-- becomes dangling unless it lies ahead of the freed cursor, is accounted
-- for by @answered@ or @spares@, is a self-referential field, or resides in
-- an object freed for good ('fGone'). Named places pointing into a freed
-- object are materialized into 'fPoints' first so their marks survive path
-- joins. Also updates 'fBehind', 'fVia', 'fFrom', 'fLoose', and 'fFreed'.
freeing :: Ctx Text -> (Place -> Set (Root, [Step])) -> (Place -> Dangling -> (Root, [Step]) -> Bool) -> (Set Target, Set Text) -> [(Set Text, [Place])] -> [(Target, Dangling, Set Text, (Root, [Step]))] -> Facts -> Facts
freeing _ _ _ _ _ _ Unreached = Unreached
freeing ctx answered spares (sure, sureNames) holders gone facts
    | null gone = facts
    | otherwise = facts
        { fPoints = unmarked (Map.differenceWith (\pt ds -> Just pt { ptDangling = ptDangling pt Set.\\ ds }) (Map.union (Map.mapWithKey (\pl ds -> let pt = points Map.! pl in pt { ptDangling = ptDangling pt <> ds }) marks) points) lifted)
        , fMoved = unmarked (fMoved facts)
        , fGone = allGone
        , fVia = Map.filter (not . Map.null) (foldl' (\m (names, pl, ds) -> foldl' (\m' n -> Map.insertWith (Map.unionWith (<>)) n (Map.singleton pl ds) m') m (Set.toList names)) (Map.withoutKeys kept sureNames) fresh)
        , fFrom = Map.withoutKeys (fFrom facts) (Map.keysSet loosened)
        , fLoose = Map.union loosened (fLoose facts)
        , fFreed = foldl' (\m (t, d, _, _) -> Map.insertWith mergeFreed t d m) (fFreed facts) gone
        , fBehind = foldl' (\m (t, _, names, _) -> foldl' (\m' n -> Map.insertWith (<>) n (Set.singleton t) m') (foldl' (flip (Map.adjust (Set.delete t))) m (heldBy names)) (Set.toList (behindOf names))) (fBehind facts) gone
        }
  where
    allGone = fGone facts <> sure
    -- Variables read from a link field of a node being freed for good now
    -- point to loose nodes.
    loosened = Map.fromList
        [ (v, (f, objectsOf (valueAt ctx facts (Place (Frame v) [])), Path v []))
        | (v, (hs, f)) <- Map.toList (fFrom facts), not (Set.disjoint hs sureNames) ]
    -- Link fields of freed loose nodes; no live link field can still point
    -- to a loose node.
    looseFreed = Map.fromListWith (<>)
        [ ((t, names), Set.singleton f)
        | (t, _, names, _) <- gone, n <- Set.toList names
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
            | Place h st /= pl, Place h (map anyElement st) == pl
            , case st of { ix : _ -> Set.member (h, ix) (fPopped facts); [] -> False }
              || maybe False (Set.notMember t . objectsOf) (Map.lookup (Place h st) (fPoints facts)) -> True
        _ -> False
      where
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
    marks = Map.mapMaybeWithKey (\pl pt -> if Set.member (placeObject pl) allGone || selfPlace ctx pl then Nothing else dangle pl (answered pl) pt) points
    -- Remove marks from 'fVia' if they are independently re-produced here,
    -- unless freed through the same pointer again.
    kept = Map.mapWithKey (\n -> Map.filter (not . Set.null) . Map.mapWithKey (\pl ds -> if again n pl then ds else maybe ds (ds Set.\\) (Map.lookup pl marks))) (fVia facts)
    again n pl = or [ Set.member n names && pl `elem` pls | (names, pls) <- holders ]
    -- Cursor-attributed marks to lift because the enclosing object is
    -- permanently freed.
    lifted = Map.unionsWith (<>) [ m | (n, m) <- Map.toList kept, Set.member n sureNames ]
    -- Newly added marks on places that held the freed objects, attributed
    -- to their holder cursors.
    fresh =
        [ (names, pl, new)
        | (names, pls) <- holders, not (Set.null names), pl <- pls
        , Just ds <- [Map.lookup pl marks]
        , let new = ds Set.\\ ptDangling (points Map.! pl)
        , not (Set.null new)
        ]
    -- Clear dangling marks on places inside newly @sure@-freed objects
    -- (grouped contiguously by 'placeObject' in the 'Map').
    unmarked m = foldl' (\m' t -> Map.union (Map.map (\pt -> pt { ptDangling = Set.empty }) (Map.filter (not . Set.null . ptDangling) (inObject t m'))) m') m (Set.toList sure)
    points = Map.union (fPoints facts) named
    -- Materialize unwritten variables, named places, and concrete holder
    -- places that point into any newly freed object.
    named = Map.fromList
        [ (pl, value)
        | (pl, ty) <- [ (Place (Frame v) [], resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) | v <- cxParams ctx ++ Set.toList (cxLocals ctx) ]
            ++ [ x | (p, _) <- cxPlaces ctx, x <- placesOf ctx facts p ]
            ++ [ (Place h s, Nothing) | (t0, _, _, _) <- gone, Stored h s _ <- [case t0 of { Older u -> u; u -> u }], strongTarget h, not (case s of { ix : _ -> Set.member (h, ix) (fPopped facts); [] -> False }) ]
        , holdsPointer ty
        , Map.notMember pl (fPoints facts)
        , let value = ownValueAt ctx facts pl
        , any (\o -> any (\(t, _, _, _) -> overlaps ctx t o) (mayBe o)) (Set.toList (objectsOf value))
        ]
    -- Index freed targets by normalized 'shapeOf', 'Within' base, and
    -- 'ledFrom' ancestor so @mayBe@ narrows overlap candidates without
    -- scanning all of @gone@.
    byShape = Map.fromListWith (flip (++)) [ (sh, [g]) | g@(t, _, _, _) <- gone, Just sh <- [shapeOf t] ]
    reachedBy = Map.fromListWith (flip (++)) [ (x, [g]) | g@(Within _ _ x, _, _, _) <- gone ]
    under = Map.fromListWith (flip (++)) [ (h, [g]) | g@(t, _, _, _) <- gone, h <- drop 1 (ledFrom t) ]
    always = [ g | g@(t, _, _, _) <- gone, isNothing (shapeOf t), anywhere t ]
    anywhere = \case
        Within _ s _ -> isNothing s
        _            -> True
    mayBe o = case o of
        Within _ s y -> always ++ ledTo ++ Map.findWithDefault [] y under ++ (if isNothing s then mayBe y else [])
        _ | Just sh <- shapeOf o -> Map.findWithDefault [] sh byShape ++ always ++ ledTo
          | otherwise -> gone
      where
        ledTo = concat [ Map.findWithDefault [] h reachedBy | h <- drop 1 (ledFrom o) ]
    aheadOf names = Set.fromList
        [ v | (Place (Frame v) [], pt) <- Map.toList (fPoints facts), not (Set.disjoint names (ptAhead pt)) ]
    -- Freeing through a cursor places the freed object behind that cursor and
    -- all ahead variables. Matching 'passed' paths through those ahead
    -- variables also trail the freed object.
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
    -- Compute new dangling marks for place @pl@, or 'Nothing' if none apply.
    dangle pl answers pt =
        let ds = [ d | o <- Set.toList (objectsOf pt), (t, d, names, key) <- mayBe o, overlaps ctx t o, not (distinctAt ctx facts t o), case t of { Within _ Nothing x | dgAlong d -> o /= x; _ -> True }, Set.disjoint names (ptAhead pt), Set.notMember key answers
                 , maybe True (\f -> maybe True (Set.notMember f) (Map.lookup (t, names) looseFreed)) (linkOf pl)
                 , not (elsewhere pl t)
                 , not (another pl t)
                 , not (spares pl d key) ]
        in if null ds then Nothing else Just (Set.fromList ds)

-- | Narrow facts when expression @x@ is known to be null: cancels
-- conditional frees and copy records tied to @x@'s targets, sets a single
-- resolved place to empty, and records unmodified fixed-path targets in
-- 'fAbsent'.
nullAt :: Ctx Text -> C.Node (Lexeme Text) -> Facts -> Facts
nullAt _ _ Unreached = Unreached
nullAt ctx x facts@Facts{} =
    let ts = objectsOf (valueOf ctx facts x)
        kept (Dangling _ (Just u) _ _ _) = Set.notMember u ts
        kept _                           = True
        points = Map.map (\pt -> pt { ptDangling = Set.filter kept (ptDangling pt) }) (fPoints facts)
        places = map fst . placesOf ctx facts <$> readPathOf x
        points' = case places of
            Just [pl] -> Map.insert pl (pointingTo Set.empty) points
            _         -> points
        -- A null unmodified non-indexed pointer proves the entry-time target
        -- does not exist. We exclude indexed elements because the index
        -- variable may later change.
        absent = case places of
            Just [pl] | Map.notMember pl (fPoints facts), [Place o []] <- Set.toList (ptTargets (defaultAt ctx facts pl)), fixed o -> Set.singleton o
            _ -> Set.empty
        fixed = \case
            Frame _      -> True
            Stored t s _ -> not (any isIndexStep s) && fixed t
            _            -> False
    in facts { fCopied = Map.withoutKeys (fCopied facts) ts, fFreed = Map.filter kept (fFreed facts), fLeftAlong = Map.filter kept (fLeftAlong facts), fPoints = points', fMoved = Map.map (\pt -> pt { ptDangling = Set.filter kept (ptDangling pt) }) (fMoved facts), fAbsent = fAbsent facts <> absent }

-- | Refine a 'Facts' state by assuming condition @c@ holds (@positive ==
-- True@) or fails (@False@), splitting on short-circuiting boolean
-- connectives and dropping paths contradicted by the condition.
narrow :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> [Facts]
narrow _ _ _ Unreached = []
narrow ctx positive c@(Fix node) facts = case node of
    ParenExpr x -> narrow ctx positive x facts
    UnaryExpr C.UopNot x -> narrow ctx (not positive) x facts
    BinaryExpr a C.BopEq b | isNullptr b -> nullIf positive a
                           | isNullptr a -> nullIf positive b
    BinaryExpr a C.BopNe b | isNullptr b -> nullIf (not positive) a
                           | isNullptr a -> nullIf (not positive) b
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
    (Just k, _) -> takenAt ctx facts positive a cmp k
    (_, Just k) -> takenAt ctx facts positive b (flipped cmp) k
    _ | not (isPointerLike ctx a), not (isPointerLike ctx b) -> do
        pa <- numberAt ctx a
        pb <- numberAt ctx b
        let op = if positive then cmp else negation cmp
        Just (takenRel (Just pa) (atStart ctx facts pa) op (Just pb) (atStart ctx facts pb))
      | otherwise -> Nothing
  where
    env = cxEnv ctx

-- | Build a 'Taken' comparison for expression @x@ against constant @k@,
-- negating @cmp@ when @positive@ is 'False'.
takenAt :: Ctx Text -> Facts -> Bool -> C.Node (Lexeme Text) -> Comparison -> Integer -> Maybe Taken
takenAt ctx facts positive x cmp k = do
    p <- numberAt ctx x
    Just (takenConst (Just p) (atStart ctx facts p) (if positive then cmp else negation cmp) k)

-- | Extract the tracked path for a compared expression: a pure lookup key
-- ('askedBy'), a synthetic call-result path, or a canonical variable/field
-- path.
numberAt :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Path
numberAt ctx x = case stripped x of
    call@(Fix (FunctionCall f args)) -> Just (fromMaybe (resultPath (position call)) (askedBy ctx f args))
    x' -> readPathOf x' >>= \p -> if Map.member (pathRoot p) (cxTypes ctx) then Just (cxCanonical ctx p) else Nothing

-- | Express path @p@ in caller-visible entry terms ('Root', '[Step]') if
-- it is tracked in 'cxCompared' and not yet in 'fStale'.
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

-- | Strip synthetic call-result comparisons ('isResult') from 'fGuards'.
withoutResults :: Facts -> Facts
withoutResults = \case
    Unreached -> Unreached
    facts | not (any (any result) (fGuards facts)) -> facts
          | otherwise -> facts { fGuards = Set.map (Set.filter (not . result)) (fGuards facts) }
  where
    result t = maybe False isResult (tkNow t) || case tkRhs t of
        Right (Just p, _) -> isResult p
        _                 -> False

-- | Copy comparisons on @rhs@'s synthetic call-result path onto destination
-- path @p@ (with 'tkStart' cleared).
resultIn :: C.Node (Lexeme Text) -> Path -> Facts -> Facts
resultIn _ _ Unreached = Unreached
resultIn rhs p facts = case stripped rhs of
    call@(Fix FunctionCall{}) ->
        let r = Just (resultPath (position call))
        in facts { fGuards = Set.map (\way -> way <> Set.fromList [ t { tkNow = Just p, tkStart = Nothing } | t <- Set.toList way, tkNow t == r, case tkRhs t of { Left _ -> True; _ -> False } ]) (fGuards facts) }
    Fix (TernaryExpr _ a b) -> resultIn b p (resultIn a p facts)
    _ -> facts

-- | Extract a constant (or non-zero for @&x@) comparison from a returned
-- expression.
returnedValue :: Env -> C.Node (Lexeme Text) -> Maybe (Comparison, Integer)
returnedValue env e = case stripped e of
    Fix (UnaryExpr C.UopAddress _) -> Just (NotEqual, 0)
    e' | isNullptr e' -> Just (Equal, 0)
       | otherwise -> (,) Equal <$> constantOf env e'

-- | Collect all branch, loop, and ternary condition expressions in @body@.
conditions :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
conditions body = concat
    [ case n of
        IfStmt c _ _      -> [c]
        WhileStmt c _     -> [c]
        DoWhileStmt _ c   -> [c]
        ForStmt _ c _ _   -> [c]
        TernaryExpr c _ _ -> [c]
        _                 -> []
    | Fix n <- subnodes body ]

-- | Collect atomic subexpressions tested directly (not via a relational
-- operator) within a condition.
tested :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
tested c@(Fix n) = case n of
    ParenExpr x                                  -> tested x
    UnaryExpr C.UopNot x                         -> tested x
    BinaryExpr a C.BopAnd b                      -> tested a ++ tested b
    BinaryExpr a C.BopOr b                       -> tested a ++ tested b
    BinaryExpr _ op _ | isJust (comparisonOf op) -> []
    _                                            -> [c]

-- | Evaluate an expression to a constant integer (@1@/@0@ for
-- @true@/@false@, or a singleton 'envConstRange').
constantOf :: Env -> C.Node (Lexeme Text) -> Maybe Integer
constantOf env e = case stripped e of
    Fix (LiteralExpr C.Bool (L _ _ "true"))  -> Just 1
    Fix (LiteralExpr C.Bool (L _ _ "false")) -> Just 0
    _ -> case envConstRange env e of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing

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

-- | Retire any 'IndexAt' step whose index path is modified by @changes@ so
-- targets indexed by a field (such as @g->peers[g->num_peers]@) cannot be
-- treated as distinct from or equal to accesses taken after the field changes.
retireIndices :: Ctx Text -> (Path -> [Loc] -> Bool) -> Facts -> Facts
retireIndices _ _ Unreached = Unreached
retireIndices ctx changes facts
    | not (any (\p -> any (\case { IndexAt{} -> True; _ -> False }) (pathSteps p)) (map fst (cxPlaces ctx))) = facts
    | null staleIdx = facts
    | otherwise = case renaming rename facts of
        Unreached -> Unreached
        facts'@Facts{} -> facts'
            { fPoints = Map.map movePointer (Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fPoints facts'))
            , fWhole = Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fWhole facts')
            , fMoved = Map.unionWith (<>) (fMoved facts') (Map.fromListWith (<>) left)
            , fPopped = Set.filter (\(_, ix) -> not (mentions [ix])) (fPopped facts')
            }
  where
    allIdx = nubOrd $
        [ q | Place _ s <- Map.keys (fPoints facts) ++ Map.keys (fWhole facts), IndexAt q <- s ]
        ++ [ q | Stored _ s _ <- Set.toList (namesIn facts), IndexAt q <- s ]
    staleIdx = [ q | q <- allIdx, changes q (footprintOf ctx q) ]
    staleSet = Set.fromList staleIdx
    mentions = any (\case { IndexAt q -> Set.member q staleSet; _ -> False })
    rename = \case
        t@(Stored _ s _) | mentions s -> older t
        t                             -> t
    cut (Place o s) = Place o (takeWhile (not . mentions . pure) s)
    movePointer pt = let pt' = renamePointer (deeply rename) pt in pt' { ptTargets = Set.map cut (ptTargets pt') }
    left =
        [ (Place t (map anyElement s), renamePointer (deeply rename) pt)
        | (Place t s, pt) <- Map.toList (fPoints facts), mentions s, not (Set.null (ptTargets pt) && Set.null (ptDangling pt)) ]
        ++ [ (Place t (map anyElement s), renamePointer (deeply rename) (Pointer (Set.singleton (Place o [])) (maybe Set.empty Set.singleton (Map.lookup o (fFreed facts))) Set.empty))
           | o@(Stored t s k) <- Set.toList (namesIn facts), mentions s
           , Map.notMember (Place t s) (fPoints facts), Set.member k (wholeAt facts (Place t s)) ]

-- | True when two concrete (non-'Older') 'Stored' targets share an object
-- chain and version and have provably distinct indices at some position.
distinctAt :: Ctx Text -> Facts -> Target -> Target -> Bool
distinctAt ctx facts = go
  where
    go (Stored x s k) (Stored y s' k')
        | k == k', length s == length s' =
            (x == y && any (uncurry (distinctIndex ctx facts)) (zip s s')) || go x y
    go _ _ = False

-- | True when two array-index steps are provably unequal under 'cxKnown' or
-- every guard conjunction in @facts@.
distinctIndex :: Ctx Text -> Facts -> Step -> Step -> Bool
distinctIndex _ Unreached _ _ = False
distinctIndex ctx facts a b = case (a, b) of
    (Index ca False, Index cb False) | ca /= "*", cb /= "*" -> ca /= cb
    (Index va True, Index vb True) ->
        let pa = cxCanonical ctx (Path va [])
            pb = cxCanonical ctx (Path vb [])
        in knownApart va vb || guardsApart pa pb
    (Index va True, IndexAt qb) ->
        let pa = cxCanonical ctx (Path va [])
            pb = cxCanonical ctx qb
        in knownApart va (pathName pb) || guardsApart pa pb
    (IndexAt qa, Index vb True) ->
        let pa = cxCanonical ctx qa
            pb = cxCanonical ctx (Path vb [])
        in knownApart (pathName pa) vb || guardsApart pa pb
    (IndexAt qa, IndexAt qb) ->
        let pa = cxCanonical ctx qa
            pb = cxCanonical ctx qb
        in knownApart (pathName pa) (pathName pb) || guardsApart pa pb
    (Index ca False, sb) | Just k <- parseSigned ca, Just pb <- indexPath sb -> guardsApartConst pb k
    (sa, Index cb False) | Just k <- parseSigned cb, Just pa <- indexPath sa -> guardsApartConst pa k
    _ -> False
  where
    parseSigned :: Text -> Maybe Integer
    parseSigned t = case TR.signed TR.decimal t of
        Right (n, rest) | T.null rest -> Just n
        _                             -> Nothing
    indexPath = \case
        Index v True -> Just (cxCanonical ctx (Path v []))
        IndexAt q    -> Just (cxCanonical ctx q)
        _            -> Nothing
    knownApart na nb = maybe False (\kn -> knownBelow kn Nothing na nb || knownBelow kn Nothing nb na) (cxKnown ctx)
    ways = Set.toList (fGuards facts)
    sameLoc p q = p == q || (not (null (pathSteps p)) && not (null (pathSteps q)) && case (placesOf ctx facts p, placesOf ctx facts q) of
        ([(_, _)], _) -> map fst (placesOf ctx facts p) == map fst (placesOf ctx facts q)
        _             -> False)
    guardsApart pa pb = not (null ways) && all (any (relNe pa pb) . Set.toList) ways
    relNe pa pb t = case (tkNow t, tkRhs t) of
        (Just lp, Right (Just rp, _))
            | tkOp t `elem` [NotEqual, Below, Above] ->
                (sameLoc lp pa && sameLoc rp pb) || (sameLoc lp pb && sameLoc rp pa)
        _ -> False
    guardsApartConst pa k = not (null ways) && all (any (constNe pa k) . Set.toList) ways
    constNe pa k t = case (tkNow t, tkRhs t) of
        (Just lp, Left bound) | sameLoc lp pa -> case tkOp t of
            NotEqual -> bound == k
            Equal    -> bound /= k
            Below    -> bound <= k
            AtMost   -> bound < k
            Above    -> bound >= k
            AtLeast  -> bound > k
        _ -> False

-- | Compute the memory footprint of path @p@, removing pointer fields in
-- @kept@ ('keptSteps') that never point to a different object (they can
-- only become null on zeroing, after which dereferencing them is invalid).
numberFoot :: Env -> Map Text CType -> (Text -> Bool) -> Set (Text, Text) -> Path -> [Loc]
numberFoot env types reached kept p = foldl' dropKept (footprint env types reached p) (keptSteps env types kept p)
  where
    dropKept foot (toObject, toField) =
        let field = footprint env types reached p { pathSteps = take toField (pathSteps p) }
            object = footprint env types reached p { pathSteps = take toObject (pathSteps p) }
        in filter (\l -> l `notElem` field || l `elem` object) foot

-- | Look up or compute the memory footprint of a tracked path (using
-- 'cxAsks' for pure lookup results).
footprintOf :: Ctx Text -> Path -> [Loc]
footprintOf ctx p
    | Just (g, _) <- askedOf p = Map.findWithDefault [] g (cxAsks ctx)
    | otherwise = fromMaybe (numberFoot (cxEnv ctx) (cxTypes ctx) reached (cxKept ctx) p) (Map.lookup p (cxFeet ctx))
  where
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Check whether a write to @lhs@ may modify path @q@ (with footprint
-- @foot@), checking direct variable writes, overlapping paths, non-escaping
-- local arrays, and general effect footprints.
storeChanges :: Ctx Text -> C.Node (Lexeme Text) -> Path -> [Loc] -> Bool
storeChanges ctx lhs q foot = case readPathOf (stripped lhs) of
    Just p | null (pathSteps p) -> pathRoot p == pathRoot q || pathRoot p `elem` pathVars q
           | pathName p `nameThrough` pathName q -> True
           | ownArray p -> LOwn (pathRoot p) `elem` foot
    _ -> maybe True (\eff -> mayChange (cxEffects ctx) eff foot) (storeAt (cxEffects ctx) (cxTypes ctx) reached lhs)
  where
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
    callerPath (Param i) s = lookup i (zip [0 ..] args) >>= readPathOf . stripped >>= \p -> Just p { pathSteps = pathSteps p ++ callerIndices ctx args s }
    callerPath (Global g) s = Just (Path g (callerIndices ctx args s))
    callerPath Asked{} _ = Nothing
    rangeOf r s = case (r, s) of
        (Param i, []) -> lookup i (zip [0 ..] args) >>= \arg -> case constantOf env arg of
            Just v -> Just (Just v, Just v)
            -- Treat pointer arguments as @0@ when null and @>= 1@ when
            -- proven non-null.
            Nothing | isPointer ctx arg -> if isNullptr arg then Just (Just 0, Just 0) else if Set.member i (cxNotNull ctx e) then Just (Just 1, Nothing) else Nothing
                    | otherwise -> readPathOf (stripped arg) >>= known
        _ -> callerPath r s >>= \p -> pairedNonNull p <|> known p
    pairedNonNull p = do
        kn <- cxKnown ctx
        Field fld : revPre <- Just (reverse (pathSteps p))
        let pre = reverse revPre
        st <- Map.lookup (pathRoot p) (cxTypes ctx) >>= \ty -> foldM (pathStep env) ty pre >>= structName env
        let lens = [ len | fp <- Map.findWithDefault [] st (envPairs env), fpBuffer fp == fld, len <- fpLength fp : toList (fpCount fp) ]
            positive len = any (\q -> maybe False (>= 1) (knownLeast kn Nothing q)) [pathName lp, pathName (cxCanonical ctx lp)]
              where lp = p { pathSteps = pre ++ [Field len] }
        if any positive lens then Just (Just 1, Nothing) else Nothing
    known p = cxKnown ctx >>= \kn -> Just (knownLeast kn Nothing (pathName p), knownMost kn Nothing (pathName p))

------------------------------------------------------------------------------
-- Checks
------------------------------------------------------------------------------

data Failure = Failure
    { flLoc  :: Maybe (Lexeme Text)
    , flWhat :: Text
    , flUse  :: NullUse
    }
    deriving (Eq, Ord)

-- | Diagnostic or summary event recorded while stepping a statement.
data Event
    = Failed Failure
    | Follows Uses
    | Unshown (Maybe (Lexeme Text)) Text Text
      -- ^ Free of a flagged-list node without a known clear flag: call
      -- location, pointer expression text and flag expression text.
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
-- become unreachable (@[]@).
andThen :: Walked -> (Facts -> Walked) -> Walked
andThen walked k = concat
    [ case k fs of
        []    -> [(Unreached, evs)]
        after -> [ (fs', evs ++ evs') | (fs', evs') <- after ]
    | (fs, evs) <- walked
    ]

-- | Replace 'fGuards' in a reachable 'Facts' state.
guarded :: Set (Set Taken) -> Facts -> Facts
guarded _ Unreached = Unreached
guarded ways facts  = facts { fGuards = ways }

-- | Merge paths sharing identical 'fGuards' or identical non-guard facts
-- (combining their guards), widening to a single joined path if more than
-- 'maxWays' remain.
gather :: Ctx Text -> Walked -> Walked
gather = gatherBy id

-- | Like 'gather', projecting each guard conjunction through @key@ when
-- grouping paths.
gatherBy :: (Set Taken -> Set Taken) -> Ctx Text -> Walked -> Walked
gatherBy _ _ walked@[(Facts{ fGuards = ways }, _)] | not (Set.null ways) = walked
gatherBy key ctx walked = capped (foldr same [] byKey) ++ [ (Unreached, evs) | let evs = concat [ e | (Unreached, e) <- walked ], not (null evs) ]
  where
    byKey = Map.elems $ Map.fromListWith (\(fs1, e1) (fs0, e0) -> (joinFacts ctx fs0 fs1, e0 ++ e1))
        [ (Set.map key (fGuards fs), (fs, evs)) | (fs@Facts{}, evs) <- walked, not (Set.null (fGuards fs)) ]
    same (fs, evs) acc = case break (\(g, _) -> bare g == bare fs) acc of
        (before, (g, eg) : after) -> before ++ (joinFacts ctx g fs, eg ++ evs) : after
        _                         -> (fs, evs) : acc
    bare = guarded Set.empty
    capped ws
        | length ws > maxWays = [(foldr1 (joinFacts ctx) (map fst ws), concatMap snd ws)]
        | otherwise = ws

-- | Merge incoming paths at a CFG join point, keeping paths separated by
-- comparisons on unmodified ('cxSteady') values (after stripping transient
-- call-result guards), up to 'maxWays'.
gatherWays :: Ctx Text -> [Facts] -> [Facts]
gatherWays ctx fss
    | length byKey <= maxWays = byKey
    | not (Set.null (cxPopCounts ctx)), length popOnly <= maxWays = popOnly
    | otherwise = [foldr1 (joinFacts ctx) byKey]
  where
    reached = [ fs | fs@Facts{} <- map withoutResults fss, not (Set.null (fGuards fs)) ]
    groupBy pred' = map fewest $ Map.elems $ Map.fromListWith (\b a -> joinFacts ctx a b)
        [ (key, guarded sets fs) | fs <- reached, (key, sets) <- Map.toList (keyed pred' (fGuards fs)) ]
    byKey
        -- Fast path: with no steady compared values and no counted pop pairs,
        -- join all reachable paths.
        | Set.null (cxSteady ctx) && Set.null (cxPopCounts ctx) = [ fewest (foldl1 (joinFacts ctx) reached) | not (null reached) ]
        | otherwise = groupBy (keepsApart ctx)
    popOnly = groupBy (isPopGuard ctx)
    -- Partition the guard disjunction by the chosen projection.
    keyed pred' sets = Map.fromListWith (<>) [ (Set.filter pred' way, Set.singleton way) | way <- Set.toList sets ]
    fewest fs = guarded (eitherWay (fGuards fs)) fs

-- | Check whether a 'Taken' guard distinguishes paths after a statement:
-- true for transient call-result guards, comparisons on 'cxSteady' paths, and
-- non-stale relational guards referencing a 'safePopPairs' count field.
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

used :: Ctx Text -> NullUse -> C.Node (Lexeme Text) -> Walked -> Walked
used ctx use e = map $ \(facts, evs) -> case facts of
    Facts{} | isPointer ctx e ->
        let value = valueOf ctx facts e
        in (facts, evs ++ [ Failed (Failure (getLexeme e) (showNodePlain e) use) | not (Set.null (ptDangling value)) ] ++ map Follows (followed ctx False (objectsOf value)))
    _ -> (facts, evs)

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

-- | Check one 'Uses' entry from a callee's summary at call @e@, reporting
-- any dangling places (including wildcard-retired 'fMoved' entries and,
-- when @along@ is 'True', places reachable via @reach@) and propagating
-- caller 'Follows' events. Takes a precomputed 'reachedFrom' function so
-- all uses of a call share its adjacency table.
calleeFollows :: Ctx Text -> Facts -> (Set Target -> Set Target) -> Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Uses -> [Event]
calleeFollows _ Unreached _ _ _ _ _ = []
calleeFollows ctx facts reach name e args (Uses root steps0 along) =
    [ Failed (Failure (getLexeme e) (describePlace ctx pl) (UsedBy name)) | (pl, ds) <- checked, not (Set.null ds) ]
    ++ alongFails
    ++ map Follows (followed ctx False (Set.unions [ objectsOf (valueAt ctx facts pl) | (pl, _) <- checked ]))
    ++ map Follows (if along then followed ctx True starts else [])
  where
    alongFails
        | Map.null (fLeftAlong facts) = []
        | otherwise =
            let hits t = (along && any (`Set.member` reached) (ledFrom t))
                    || (along && any (\o -> t `elem` ledFrom o) (Set.toList starts))
                    || any (\pl -> t `elem` ledFrom (placeObject pl)) each
            in [ Failed (Failure (getLexeme e) (describePlace ctx (Place t [])) (UsedBy name)) | t <- Map.keys (fLeftAlong facts), hits t ]
    steps = callerIndices ctx args steps0
    holders = holdersOf ctx facts args root steps
    starts = case (root, steps) of
        (Param k, []) -> maybe Set.empty (objectsOf . valueOf ctx facts) (lookup k (zip [0 ..] args))
        _             -> Set.unions [ objectsOf (valueAt ctx facts pl) | pl <- holders ]
    reached = reach starts
    each = filter (not . poppedPlace) (concatMap (eachElement facts) holders)
    poppedPlace = \case
        Place o (ix : _) -> Set.member (o, ix) (fPopped facts)
        _                -> False
    checked = nubOrd $
        [ (pl, ptDangling (valueAt ctx facts pl)) | pl <- each ]
        ++ [ (pl, ptDangling pt) | pl <- Set.toList (Set.fromList each), Just pt <- [Map.lookup pl (fMoved facts)] ]
        ++ [ (pl, ptDangling pt) | along, (pl@(Place t _), pt) <- Map.toList (fPoints facts), any (`Set.member` reached) (ledFrom t) ]

-- | Expand a wildcard-indexed place to include all matching places recorded
-- in 'fPoints' or 'fMoved' (including those in copied source objects).
eachElement :: Facts -> Place -> [Place]
eachElement facts pl@(Place t s)
    | any isAnyIndex s, Facts{} <- facts =
        pl : [ k
             | t' <- Set.toList sources
             , m <- [fPoints facts, fMoved facts]
             , k@(Place _ s') <- Map.keys (inObject t' m)
             , sameSteps s s'
             ]
    | otherwise = [pl]
  where
    -- Include elements recorded on source objects copied into @t@.
    sources = Set.insert t (copiesOf facts t)

-- | Check whether two step lists may address the same place (any two index
-- steps may alias unless both are distinct numeric constants).
maySame :: [Step] -> [Step] -> Bool
maySame [] []           = True
maySame (a : p) (b : q) = same a b && maySame p q
  where
    same x y = x == y || (isIndexStep x && isIndexStep y && not (constant x && constant y))
    constant = \case
        Index i False -> i /= "*"
        _             -> False
maySame _ _             = False

-- | Check whether two step lists match, with wildcard index @"*"@ matching
-- any index step.
sameSteps :: [Step] -> [Step] -> Bool
sameSteps [] []           = True
sameSteps (a : p) (b : q) = sameStep a b && sameSteps p q
  where
    sameStep x y = x == y || (isIndexStep x && isIndexStep y && (isAnyIndex x || isAnyIndex y))
sameSteps _ _             = False

-- | Internal candidate targets of an indirect call expression (empty for
-- direct calls, 'NoBackcall', or client callbacks with no internal targets).
indirectCallees :: Ctx Text -> C.Node (Lexeme Text) -> [Text]
indirectCallees ctx f = case indirectTargets (cxEffects ctx) (baseName (cxName ctx)) (cxTypes ctx) f of
    KnownTargets gs -> gs
    _               -> []

-- | True when @f@ is an indirect call with a function-pointer typedef in
-- 'builtinFrees' (such as @memory_dealloc_cb@ or @memory_realloc_cb@).
isBuiltinIndirect :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isBuiltinIndirect ctx f = isNothing (calleeName ctx f)
    && isJust (typeOfExpr (cxEnv ctx) (cxTypes ctx) f >>= (`Map.lookup` builtinFrees) . ctName . resolveType (cxEnv ctx))

-- | Look up 'suUses' for a direct callee or across all resolved internal
-- indirect call targets in 'cxDone'.
calleeUses :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Uses]
calleeUses ctx f args = Set.toList . Set.fromList $
    case resolvedCallee ctx f args of
        Just name -> maybe [] suUses (Map.lookup name (cxDone ctx))
        Nothing   -> concatMap (\g -> maybe [] suUses (Map.lookup g (cxDone ctx))) (indirectCallees ctx f)

-- | True when @o@ differs from the entry-time 'Stored' target for @pl@.
isForeignTarget :: Place -> Target -> Bool
isForeignTarget (Place t s) = \case
    Stored h sh _ -> h /= t || sh /= s
    Older u       -> isForeignTarget (Place t s) u
    _             -> True

-- | Apply callee reallocations ('suMoves') and array trims in caller facts.
-- Pre-call pointers into a relocated object are redirected to 'Older' and
-- marked dangling, except in places holding the relocated array itself or
-- places assigned by the callee (@given@). Arguments are resolved in
-- pre-call facts (@before@).
relocating :: Ctx Text -> [C.Node (Lexeme Text)] -> Facts -> [Place] -> [(Root, [Step], Bool)] -> Facts -> Facts
relocating _ _ _ _ _ Unreached = Unreached
relocating ctx args before given moves facts
    | Set.null moved && Set.null movedAlong = facts
    | otherwise = facts
        { fPoints = Map.mapWithKey (\pl pt -> if mayHold pl then pt else move (mayHoldAlong pl) pt) (fPoints facts)
        , fMoved = Map.mapWithKey (\pl pt -> if mayHold pl then pt else move (mayHoldAlong pl) pt) (fMoved facts)
        , fFreed = Map.union (Map.fromList [ (Older o, gone (Older o)) | o <- Set.toList moved ]) (fFreed facts)
        , fRelocated = fRelocated facts <> moved <> Set.map (within "") movedAlong
        }
  where
    moved = Set.fromList [ o | (root, steps, False) <- moves, o <- Set.toList (rootObjects ctx before args root steps), movable o ]
    movedAlong = Set.fromList [ o | (root, steps, True) <- moves, o <- Set.toList (rootObjects ctx before args root steps) ]
    movedAlongList = Set.toList movedAlong
    movedAlongBases = Set.fromList (map withinBase movedAlongList)
    mayHoldAlong pl@(Place t _) = not (Set.null movedAlongBases) && any (`Set.member` movedAlongBases) (ledFrom t) && not (writtenForeignAlong pl)
    writtenForeignAlong p = case before of
        Facts{} | Just pt <- Map.lookup p (fPoints before) ->
            any (\o -> isForeignTarget p o && any (\b -> overlaps ctx (within "" b) o) movedAlongList) (Set.toList (objectsOf pt))
        _ -> False
    holders = Set.fromList $ given ++ concat
        [ case (root, steps) of
            (Param k, []) -> maybe [] (map fst . placesOf ctx before) (lookup k (zip [0 ..] args) >>= readPathOf . stripped)
            _             -> holdersOf ctx before args root steps
        | (root, steps, False) <- moves
        ]
    -- Match any place that may alias a holder (same or overlapping object,
    -- ignoring 'Older', and matching index steps), unless a non-exact match
    -- was explicitly written with a foreign pointer overlapping @moved@.
    mayHold pl@(Place t s) = Set.member pl holders || any aliasesHolder holders
      where
        aliasesHolder (Place u s') = maySame s s' && overlaps ctx (latest t) (latest u) && not (writtenForeign pl)
        writtenForeign p = case before of
            Facts{} | Just pt <- Map.lookup p (fPoints before) ->
                any (\o -> isForeignTarget p o && any (overlaps ctx o) (Set.toList moved)) (Set.toList (objectsOf pt))
            _ -> False
    latest = \case
        Older u -> latest u
        u       -> u
    gone t = Dangling (Just t) Nothing False False False
    move skipAlong pt
        | Set.null into && Set.null near = pt
        | otherwise = pt { ptTargets = rest <> Set.map (\(Place t s) -> Place (Older t) s) into, ptDangling = ptDangling pt <> Set.map (\(Place t _) -> gone (Older t)) into <> near }
      where
        (into, rest) = Set.partition (\(Place t _) -> Set.member t moved) (ptTargets pt)
        -- Also mark pointers overlapping a moved object (such as 'Within') or
        -- reachable strictly below a truncated 'movedAlong' base as dangling
        -- (unless the place is an unmodified slot inside the callee's prefix).
        near = Set.fromList $
            [ gone (Older o) | Place t _ <- Set.toList rest, o <- Set.toList moved, overlaps ctx t o ]
            ++ [ gone (Older t) | not skipAlong, Place t _ <- Set.toList rest, any (`Set.member` movedAlong) (drop 1 (ledFrom t)) ]

-- | Check whether a target can be wrapped in 'Older' on relocation (false
-- for 'Older' and 'Within' summaries).
movable :: Target -> Bool
movable = \case
    Older{}  -> False
    Within{} -> False
    _        -> True

-- | Resolve a callee's @(Root, [Step])@ to caller 'Place's.
holdersOf :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Root -> [Step] -> [Place]
holdersOf ctx facts args root steps = case root of
    Param k  -> map fst (argPlaces ctx facts args k steps)
    Global g -> map fst (placesOf ctx facts (Path g (callerIndices ctx args steps)))
    Asked{}  -> []

-- | Evaluate a callee 'Source' in the caller's pre-call facts (returns
-- 'mempty' for 'New' and 'CopyOf', which are allocated separately).
startValue :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Source -> Pointer
startValue ctx facts args = \case
    New -> mempty
    CopyOf{} -> mempty
    FromPopped root steps off -> startValue ctx facts args (FromStart root steps off)
    FromStart root steps off ->
        let value = case (root, steps) of
                (Param k, []) -> maybe mempty (valueOf ctx facts) (lookup k (zip [0 ..] args))
                _ -> mconcat [ valueAt ctx facts pl | pl0 <- holdersOf ctx facts args root steps, pl <- eachElement facts pl0 ]
        in Pointer (Set.map (\(Place o _) -> Place o (callerIndices ctx args off)) (ptTargets value)) (ptDangling value) Set.empty

-- | Write @value@ into @pl@. Performs a strong update only when @one@ is
-- 'True', the target is concrete ('strongTarget'), and @pl@ has no wildcard
-- index; otherwise merges with the existing value.
giveValue :: Ctx Text -> Bool -> Place -> Pointer -> Facts -> Facts
giveValue _ _ _ _ Unreached = Unreached
giveValue ctx one pl@(Place t s) value facts = facts { fPoints = Map.insert pl value' (fPoints facts), fPopped = popped' }
  where
    value'
        | one && strongTarget t && not (any isAnyIndex s) = value
        | otherwise = value <> valueAt ctx facts pl
    popped'
        | Set.null (fPopped facts) = fPopped facts
        | otherwise =
            let written = Set.fromList [ (h, ix) | Stored h (ix : _) _ <- Set.toList (objectsOf value'), h == t ]
            in Set.difference (fPopped facts) written

walkAll :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Walked
walkAll ctx facts = foldl' (\walked x -> gather ctx (walked `andThen` \fs -> walk ctx fs x)) (alone facts)

walk :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
walk _ Unreached _ = alone Unreached
walk ctx facts e@(Fix node) = case node of
    SizeofExpr _ -> alone facts
    UnaryExpr C.UopDeref x -> used ctx Dereferenced x (walk ctx facts x)
    PointerAccess x _ -> used ctx Dereferenced x (walk ctx facts x)
    ArrayAccess x i -> used ctx Dereferenced x (walkAll ctx facts [x, i])
    UnaryExpr C.UopAddress x -> place facts x
    -- Pointer increment and decrement preserve the target object set, but shift
    -- away from element 0 so a later whole-element clear cannot wipe it.
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case unFix x of
        VarExpr (L _ _ v) | Map.member v (cxTypes ctx) ->
            let v' = if isPointer ctx x then shiftPointer (valueOf ctx facts x) Nothing else valueOf ctx facts x
            in alone (movedOn ctx v (staleBy ctx (storeChanges ctx x) (assignVar ctx v Nothing v' facts)))
        _ -> place facts x `andThen` (alone . staleBy ctx (storeChanges ctx x))
    AssignExpr lhs op rhs -> assigned lhs op rhs `andThen` \fs ->
        let fs' = staleBy ctx (assignChanges ctx lhs rhs) fs
        in alone $ case (op, readPathOf lhs) of
            (C.AopEq, Just p) -> resultIn rhs p fs'
            _                 -> fs'
    BinaryExpr a op b | op `elem` [C.BopAnd, C.BopOr] -> walk ctx facts a `andThen` \fa ->
        onWays (narrow ctx (op /= C.BopAnd) a fa) ++ (onWays (narrow ctx (op == C.BopAnd) a fa) `andThen` \fb -> walk ctx fb b)
    TernaryExpr c a b -> walk ctx facts c `andThen` \fc ->
        (onWays (narrow ctx True c fc) `andThen` \fa -> walk ctx fa a) ++ (onWays (narrow ctx False c fc) `andThen` \fb -> walk ctx fb b)
    FunctionCall (Fix (VarExpr (L _ _ f))) args | isStatement f -> walkAll ctx facts args
    FunctionCall f args ->
        let callee = case calleeName ctx f of
                Just _  -> alone facts
                Nothing -> used ctx Called f (walk ctx facts f)
            name = fromMaybe (showNodePlain f) (calleeName ctx f)
        in gather ctx $ (callee `andThen` \fs0 -> walkAll ctx fs0 args) `andThen` \fs ->
            let given = concatMap snd (foldl' (\acc (k, arg) -> used ctx (ArgumentOf name k) arg acc) (alone fs) (zip [1 ..] args))
                errs = given ++ concatMap (calleeFollows ctx fs (reachedFrom fs) name e args) (calleeUses ctx f args) ++ freedOnList ctx e f args
            in [ (fs', errs) | fs' <- calledWays ctx e f args fs ]
    _ -> walkAll ctx facts (toList node)
  where
    -- Handle assignment to a whole struct, a local/parameter variable, or a
    -- memory place.
    assigned lhs op rhs = place facts lhs `andThen` \fs' -> walk ctx fs' rhs `andThen` \fs ->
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
                        foldl' (\fs1 pl -> initPlace ctx (case dsts of { [_] -> strongPlace pl; _ -> False }) fs1 pl ty rhs)
                            (case dsts of { [pl] | strongPlace pl -> changeWhole pos pl fs; _ -> fs }) dsts
                    (C.AopEq, InitialiserList{}) | Just ty <- mTy ->
                        foldl' (\fs1 pl -> initPlace ctx (case dsts of { [_] -> strongPlace pl; _ -> False }) fs1 pl ty rhs)
                            (case dsts of { [pl] | strongPlace pl -> changeWhole pos pl fs; _ -> fs }) dsts
                    _ ->
                        let given = if op == C.AopEq then structPlaces ctx fs rhs else []
                        in copyWhole ctx pos mTy dsts given fs
        in case unFix lhs of
            _ | isStruct ctx lhs -> case readPathOf lhs of
                Just p  -> alone (unrelate False [pathName p] (writeStruct (map fst (placesOf ctx fs p))))
                Nothing -> case derefPlaces ctx fs lhs of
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

-- | Report calls that free a flagged-list node when the flag upper bound may
-- exceed @0@, because other calls assume freed nodes are off-list ('callWith').
-- Skip sweep calls ('cxSwept'), nodes proven off-list ('cxOffList') and typed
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

-- | Local node-pointer variables that are only ever assigned freshly
-- allocated memory ('envAllocSizes') or null, are never address-taken, and
-- belong to a function that cannot modify the list's flag field. Because
-- nodes are only linked with their flag set, such nodes cannot be on a list.
offList :: Ctx Text -> C.Node (Lexeme Text) -> Set Text
offList ctx defn = Set.fromList
    [ v
    | fl <- cxNodes ctx
    , Just flagType <- [Map.lookup (flNode fl) (envStructs env) >>= Map.lookup (flFlag fl)]
    , let foot = [LField (flNode fl) (flFlag fl) (typeKey env flagType)]
    , v <- Set.toList (cxLocals ctx)
    , nodeVar ctx v == Just (flNode fl)
    , not (or [ sets fl foot n | Fix n <- defnNodes ])
    , let values = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- defnNodes, v' == v ]
              ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- defnNodes, v' == v ]
    , not (null values)
    , all allocated values
    , null [ () | Fix (UnaryExpr C.UopAddress x) <- defnNodes, addressedRoot isPtrVar x == Just v ]
    ]
  where
    defnNodes = subnodes defn
    env = cxEnv ctx
    isPtrVar w = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup w (cxTypes ctx))
    sets fl foot = \case
        AssignExpr lhs _ _ -> named (flFlag fl) lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> named (flFlag fl) x
        FunctionCall f args -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args) foot
        _ -> False
    named name e = case unFix (stripped e) of
        PointerAccess _ (L _ _ f) -> f == name
        MemberAccess _ (L _ _ f)  -> f == name
        _                         -> False
    allocated e = isFreshAlloc env e || isNullptr (stripped e)
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals env)

-- | Check whether a function may reference nodes of flagged list @fl@,
-- either via a variable pointing to @flNode fl@ or by accessing any struct
-- field in 'cxHolding' that points to that node type.
namesNode :: Ctx Text -> Flagged -> C.Node (Lexeme Text) -> Bool
namesNode ctx fl defn =
    any ((== Just (flNode fl)) . nodeVar ctx) (cxParams ctx ++ Set.toList (cxLocals ctx))
    || or [ Set.member f holding | Fix n <- subnodes defn, f <- case n of
                PointerAccess _ (L _ _ f) -> [f]
                MemberAccess _ (L _ _ f)  -> [f]
                _                         -> [] ]
  where
    holding = Map.findWithDefault Set.empty (flNode fl) (cxHolding ctx)

-- | Struct name that a single-indirection variable points to, if any.
nodeVar :: Ctx Text -> Text -> Maybe Text
nodeVar ctx v = (resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | Struct name that a single-indirection argument expression points to, if
-- any.
nodeGiven :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
nodeGiven ctx arg = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped arg) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | Step 'Facts' across a call along all non-ruled-out callee exit paths,
-- translating callee guards into caller terms, attaching returned-constant
-- guards on the call's 'resultPath', and invalidating paths modified by the
-- callee.
calledWays :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> [Facts]
calledWays _ _ _ _ Unreached = []
calledWays ctx e f args fs =
    [ staleBy ctx (\_ foot -> mayChange (cxEffects ctx) effects foot) (guarded taken (fromMaybe Unreached (lookup k after)))
    | (value, k, _, conjs) <- ways
    , let taken = Set.filter possible $ Set.fromList
            [ way <> conj <> returned value | way <- Set.toList (fGuards made), Just conj <- map carried conjs ]
    , not (Set.null taken)
    ]
  where
    pos = position e
    ways = calleeWays ctx e f args
    -- 'callWith' does not depend on path guards or returned constants, so
    -- callee paths sharing a summary group @k@ share the computed post-call
    -- facts.
    after = [ (k, keeping (callWith ctx e f args pos made su)) | (k, su) <- nubOrdOn fst [ (k, su) | (_, k, su, _) <- ways ] ]
    -- Record constructor parameter stores ('cxKeeps') into the newly
    -- allocated object.
    keeping fs1 = case fs1 of
        Facts{} -> foldl' (\acc (fld, i) -> maybe acc (\arg -> giveValue ctx True (Place (Made pos) [Field fld]) (valueOf ctx made arg) acc) (lookup i (zip [0 ..] args))) fs1 keeps
        Unreached -> Unreached
    keeps = case calleeName ctx f of
        Just c  -> Map.findWithDefault [] c (cxKeeps ctx)
        Nothing -> case indirectCallees ctx f of
            [g] -> Map.findWithDefault [] g (cxKeeps ctx)
            _   -> []
    -- Retire any prior allocation or popped-slot token from this call site
    -- across all ways and clear stale guards on its 'resultPath'.
    popIxCall = Index ("#pop" <> T.pack (show pos)) True
    retirePop fs0 = case fs0 of
        Facts{} | any ((== popIxCall) . snd) (fPopped fs0) ->
            renaming (\case { t@(Stored _ (ix : _) _) | ix == popIxCall -> older t; t -> t }) fs0
        _ -> fs0
    made = copying (retirePop (retire (Made pos) fs { fGuards = Set.map (Set.filter ((/= Just (resultPath pos)) . tkNow)) (fGuards fs) }))
    -- Record reallocation copy sources from 'rsCopies' on the new
    -- allocation.
    copying fs0 = case returnsOf ctx f args of
        Just r | rsNew r -> asResult r (copiedTo (Made pos) (Set.unions [ rootObjects ctx fs0 args root steps | (root, steps) <- Set.toList (rsCopies r) ]) fs0)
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
calleeNumber :: Map Text CType -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
calleeNumber types args root steps = case root of
    Global g -> Just (Path g (indicesIn types args steps))
    Asked{} -> Nothing
    Param i -> lookup i (zip [0 ..] args) >>= \arg -> case stripped arg of
        -- Strip a leading 'Deref' when the caller passes @&x@.
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x >>= own (dropDeref steps)
        arg'                           -> readPathOf arg' >>= own steps
  where
    own steps' p
        | Map.member (pathRoot p) types = Just p { pathSteps = pathSteps p ++ indicesIn types args steps' }
        | otherwise = Nothing
    dropDeref = \case
        Deref : rest -> rest
        rest         -> rest

-- | Apply a single callee exit summary (or conservative unknown-callee
-- effects when @su@ is 'Nothing'): retire reused target names, apply
-- unknown/whole/explicit updates ('suWhole', 'suGives'), handle zeroing
-- calls, apply frees ('freeing') and leftover dangling marks ('suLeaves'),
-- and settle callee relocations and array trims ('relocating').
callWith :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Int -> Facts -> Maybe Summary -> Facts
callWith ctx e f args pos made su = relocating ctx args before (map fst gives >>= givenPlaces) (maybe [] suMoves su ++ shrunk) withLeft
  where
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
            -> Set.member h (argObjects ctx before args k (reverse arr))
        _ -> False
    -- Retire targets previously created by this call site (e.g. in earlier
    -- loop iterations) before evaluating post-call places and values.
    popIx = Index ("#pop" <> T.pack (show pos)) True
    retired = retiredIn ([ changedName ctx pos pl | pl <- nubOrd (map fst changesMade) ] ++ [ Given pos (gvRoot g) (gvSteps g) | g <- maybe [] suGives su ]) made
    before = fromMaybe made retired
    givenPlaces g = holdersOf ctx before args (gvRoot g) (gvSteps g)
    gives = [ (g, givenPlaces g) | g <- maybe [] suGives su ]
    changesIn fs = nubOrd (changedBy ctx f args fs ++ [ (pl, holderName g) | g <- maybe [] suGives su, pl <- holdersOf ctx fs args (gvRoot g) (gvSteps g) ])
    changesMade = changesIn made
    -- Recompute changed places only if retirement renamed an existing
    -- target.
    changes = maybe changesMade changesIn retired
    -- Objects in 'suSpared' were either freed or left untouched by the
    -- callee.
    spared = Set.unions [ rootObjects ctx before args root steps | (root, steps) <- maybe [] suSpared su ]
    changed = filter (\pl -> Set.notMember (placeObject pl) spared) (nubOrd (map fst changes))
    -- Overwrite 'suWhole' places completely and apply explicit 'suGives'
    -- afterward.
    wholes = foldl' (flip (changeWhole pos)) (foldl' (flip (changePlace ctx pos)) before changed)
        [ pl | (root, steps) <- maybe [] suWhole su, [pl] <- [holdersOf ctx before args root steps], strongPlace pl ]
    after = foldl' give (foldl' copies wholes gives) gives
    give fs0 (g, pls) = foldl' (\fs1 pl -> giveValue ctx (length pls == 1) pl (givenValue g) fs1) fs0 pls
    givenValue g = mconcat [ sourceValue from | from <- gvFrom g ]
        <> (if any isNew (gvFrom g) then pointingTo (Set.singleton (Place (Given pos (gvRoot g) (gvSteps g)) [])) else mempty)
    poppedFromSrc root steps =
        [ (arrObj, popIx)
        | Place arrObj (ix : _) <- holdersOf ctx before args root steps
        , isAnyIndex ix
        , not (null (popCountPlaces ctx before arrObj))
        ]
    sourceValue = \case
        FromPopped root steps off ->
            let valFor pl0 = case pl0 of
                    Place arrObj (ix : rest) | isAnyIndex ix, not (null (popCountPlaces ctx before arrObj)) ->
                        let explicit = mconcat [ pt | pl <- eachElement before pl0, Just pt <- [case before of { Facts{} -> Map.lookup pl (fPoints before); _ -> Nothing }] ]
                        in defaultAt ctx before (Place arrObj (popIx : rest)) <> explicit
                    _ -> mconcat [ valueAt ctx before pl | pl <- eachElement before pl0 ]
                value = mconcat [ valFor pl0 | pl0 <- holdersOf ctx before args root steps ]
            in Pointer (Set.map (\(Place o _) -> Place o (callerIndices ctx args off)) (ptTargets value)) (ptDangling value) Set.empty
        from -> startValue ctx before args from
    isNew = \case
        FromStart{}  -> False
        FromPopped{} -> False
        _            -> True
    -- Record reallocation copy sources for fresh memory written via
    -- 'suGives'.
    copies fs0 (g, _) = copiedTo (Given pos (gvRoot g) (gvSteps g)) (Set.unions [ objectsOf (startValue ctx before args (FromStart r st [])) | CopyOf r st <- gvFrom g ]) fs0
    holderName g = case (gvRoot g, gvSteps g) of
        (Param k, steps) | Just p <- lookup k (zip [0 ..] args) >>= readPathOf . stripped -> pathName p { pathSteps = pathSteps p ++ callerIndices ctx args steps }
        (Global g', steps) -> pathName (Path g' (callerIndices ctx args steps))
        _ -> ""
    -- Callee frees already handled at this place: frees of a source place
    -- copied here ('FromStart') and frees through this place itself (already in
    -- 'suLeaves').
    frees = maybe (calleeFreesAt ctx f args ++ clientFrees) suFrees su
    -- For client callbacks with no internal targets (and not in
    -- 'callsNothingBack'), conservatively mark non-const pointer arguments
    -- pointing to a public/external struct (not in 'callbackSpares') as
    -- possibly freed, sparing opaque structs and address-of sub-objects.
    clientFrees = case calleeName ctx f of
        Just _ -> []
        Nothing | isBuiltinIndirect ctx f -> []
        Nothing -> case indirectTargets (cxEffects ctx) (baseName (cxName ctx)) (cxTypes ctx) f of
            ClientCallback sparedCb _ ->
                let cbName = ctName . resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
                    constPs = maybe Set.empty (\n -> Map.findWithDefault Set.empty n (cxConstPs ctx)) cbName
                    isAddr x = case stripped x of
                        Fix (UnaryExpr C.UopAddress _) -> True
                        _                              -> False
                in [ Frees (Param k) [] st False False False False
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
    known = Map.fromListWith (<>) $
        [ (pl, Set.fromList [ (r, steps) | s <- gvFrom g, (r, steps) <- case s of { FromStart r steps _ -> [(r, steps)]; FromPopped r steps _ -> [(r, steps)]; _ -> [] } ])
        | (g, pls) <- gives, pl <- pls
        ]
        ++ [ (pl, Set.singleton (fsRoot fr, fsSteps fr)) | isJust su, fr <- frees, not (fsAlong fr), pl <- holdersOf ctx before args (fsRoot fr) (fsSteps fr) ]
    -- Leftover dangling places reported by the callee's 'suLeaves'
    -- (excluding trimmed array entries). Truncated @lvAlong@ entries mark all
    -- recorded places reachable below the prefix and record the reachable
    -- prefix targets in 'fLeftAlong' so unwritten places and intermediate
    -- wrappers preserve them.
    reachAfter = reachedFrom after
    lvStarts lv =
        let hs = holdersOf ctx after args (lvRoot lv) (lvSteps lv)
        in case (lvRoot lv, lvSteps lv) of
            (Param k, []) -> maybe Set.empty (objectsOf . valueOf ctx after) (lookup k (zip [0 ..] args))
            _             -> Set.unions [ objectsOf (valueAt ctx after pl) | pl <- hs ]
    leftPlaces lv
        | lvAlong lv =
            let reached = reachAfter (lvStarts lv)
                recorded = case freed of
                    Facts{}   -> Map.keys (fPoints freed)
                    Unreached -> []
            in nubOrd [ pl | pl@(Place t _) <- recorded, any (`Set.member` reached) (ledFrom t) ]
        | otherwise = holdersOf ctx after args (lvRoot lv) (lvSteps lv)
    left =
        [ (pl, Dangling Nothing (if lvUnlessNull lv then Just (Made pos) else Nothing) (lvTold lv) False False)
        | lv <- maybe [] suLeaves su
        , lvAlong lv || not (owned (lvRoot lv) (lvSteps lv))
        , pl <- leftPlaces lv
        ]
    leftAlong =
        [ (normLeft t, Dangling Nothing (if lvUnlessNull lv then Just (Made pos) else Nothing) (lvTold lv) False True)
        | lv <- maybe [] suLeaves su
        , lvAlong lv
        , t <- Set.toList (reachAfter (lvStarts lv))
        ]
    normLeft = \case
        Within _ Nothing base -> base
        t                     -> t
    newPopped = Set.fromList $
        [ (arrObj, ix)
        | (root, steps) <- maybe [] suPopped su
        , Place arrObj [ix] <- holdersOf ctx before args root steps
        , not (isAnyIndex ix)
        , not (null (popCountPlaces ctx before arrObj))
        ]
        ++ [ slot
           | (g, pls) <- gives, not (null pls)
           , FromPopped root steps _ <- gvFrom g
           , slot <- poppedFromSrc root steps
           ]
    withLeft = case foldl' (\fs0 (pl, d) -> markPlace ctx pl d fs0) freed left of
        fs0@Facts{} | not (null leftAlong) -> fs0 { fLeftAlong = foldl' (\m (t, d) -> Map.insertWith mergeLeftAlong t d m) (fLeftAlong fs0) leftAlong }
        fs0 -> fs0
    -- Treat a whole-object zeroing call as a whole-place overwrite, and
    -- propagate struct pointer fields across @memcpy@/@memmove@.
    cleared = withPopped $ case zeroed ctx f args after of
        Just pl -> changeWhole pos pl after
        Nothing -> case calleeName ctx f >>= Platform.copiesBytes of
            Just (to, from)
                | Just dst <- lookup to (zip [0 ..] args)
                , Just src <- lookup from (zip [0 ..] args)
                , Just dstTy <- typeOfExpr (cxEnv ctx) (cxTypes ctx) dst >>= derefType (cxEnv ctx)
                , ctPointers dstTy == 0, null (ctDims dstTy), Map.member (ctName dstTy) (envStructs (cxEnv ctx))
                , Just srcTy <- typeOfExpr (cxEnv ctx) (cxTypes ctx) src >>= derefType (cxEnv ctx)
                , srcTy == dstTy
                , dsts@(_ : _) <- Set.toList (ptTargets (valueOf ctx after dst))
                , srcs@(_ : _) <- Set.toList (ptTargets (valueOf ctx after src)) ->
                    let isOneStruct = case drop 2 args of
                            [sz] -> case stripped sz of
                                Fix (SizeofType t) -> resolveType (cxEnv ctx) (typeOfDecl t) == dstTy
                                Fix (SizeofExpr x) -> (resolveType (cxEnv ctx) <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) x) == Just dstTy
                                _                  -> False
                            _ -> False
                        dsts' = if isOneStruct then dsts else map (\(Place o s) -> Place o (s ++ [Index "*" False])) dsts
                    in copyWhole ctx pos (Just dstTy) dsts' srcs after
            _ -> after
    withPopped = \case
        fs0@Facts{} | not (Set.null newPopped) -> fs0 { fPopped = fPopped fs0 <> newPopped }
        fs0 -> fs0
    freed = unrelateBut False (filter (/= "") (map snd changes)) inFreed (freeing ctx answered ownEntry (sureFrees ctx frees args before, sureNames) holders (freedBy ctx e (uncurry owned) frees args before) cleared)
    freedPaths sureOnly =
        [ p
        | fr <- frees, null (fsSteps fr), not sureOnly || fsSure fr
        , Just p <- [case fsRoot fr of
            Param k  -> lookup k (zip [0 ..] args) >>= readPathOf . stripped
            Global g -> Just (Path g [])
            Asked{}  -> Nothing]
        ]
    -- Built-in unconditional frees (C library / memory callbacks) only
    -- modify the memory they free; summarized or unknown callees may modify
    -- live memory outside @sureNames@.
    inFreed n
        | isNothing su, not (null frees), all fsSure frees = True
        | otherwise = any (`nameThrough` n) sureNames
    -- Cursor names of direct arguments unconditionally freed by the call.
    sureNames = Set.unions (map (cursorNames before) (freedPaths True))
    -- Map from places storing directly freed objects to enclosing cursor names.
    holders = [ (cursorNames before q, map fst (placesOf ctx before p)) | p <- freedPaths False, Just q <- [holderPath p] ]
    -- Frees answered for at @pl@: matches 'known' entries on equal or
    -- overlapping array-element objects (with matching/aliasing steps),
    -- plus list unlinks, queue pops, flagged-list frees, and array trims.
    answered pl@(Place t s) = Set.unions
        [ if t' == t && sameSteps s' s then ks else Set.filter (not . aliasedFrom pl) ks
        | (Place t' s', ks) <- Map.toList known
        , t' == t || alike t' t
        , sameSteps s' s || maySame s' s
        ] <> answeredAlong pl <> unlinked pl <> popped pl <> listed pl <> past pl
    -- For a truncated @fsAlong@ free from a summarised callee, the callee
    -- already checked every unmodified place inside the truncated prefix and
    -- reported any leftover in 'suLeaves'. Keep separate aliases and explicitly
    -- written foreign pointers ('isForeignTarget') dangling.
    -- Precompute truncated @fsAlong@ bases once per call and index by
    -- 'withinBase' so 'answeredAlong' stays O(depth) per place.
    alongByBase = Map.fromListWith (++)
        [ (x, [((fsRoot fr, fsSteps fr), fsType fr, bs)])
        | isJust su, fr <- frees, fsAlong fr
        , let bs = Set.toList (rootObjects ctx before args (fsRoot fr) (fsSteps fr))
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
        Facts{} | Just pt <- Map.lookup pl (fPoints before) ->
            any (\o -> isForeignTarget pl o && any (\b -> overlaps ctx (within ty b) o) bases) (Set.toList (objectsOf pt))
        _ -> False
    -- True when @pl@ was explicitly written with a foreign pointer overlapping
    -- the object freed at @(root, steps)@ (e.g. @items[i].data = items[j].data@).
    -- A pointer moved out of a popped 'safePopPairs' slot and held nowhere else
    -- in 'fPoints' is the sole remaining copy, so freeing through a matching
    -- slot only frees it when @pl@ itself was removed.
    aliasedFrom pl@(Place t s) (root, steps) = case before of
        Facts{} | Just pt <- Map.lookup pl (fPoints before) ->
            let freedObjs = Set.toList (rootObjects ctx before args root steps)
                solePopped o = case unwrapOlder o of
                    Stored h (ix : _) _
                        | Set.member (h, ix) (fPopped before) ->
                            let holdersO = [ pl' | (pl', pt') <- Map.toList (fPoints before), Set.member o (objectsOf pt') ]
                                outside = [ pl' | pl'@(Place t' s') <- holdersO, t' /= t || not (sameSteps s s') ]
                                concrete = [ pl' | pl'@(Place t' s') <- holdersO, t' == t, sameSteps s s', not (any isAnyIndex s') ]
                            in null outside && length concrete <= 1
                    _ -> False
                unwrapOlder = \case
                    Older u -> unwrapOlder u
                    u       -> u
            in any (\o -> isForeignTarget pl o && not (solePopped o) && any (overlaps ctx o) freedObjs) (Set.toList (objectsOf pt))
        _ -> False
    -- Check whether two targets have the same concrete shape and overlap
    -- (e.g. aliasing array elements).
    alike a b = isJust (shapeOf a) && shapeOf a == shapeOf b && overlaps ctx a b
    -- We only allow freeing a flagged-list node when off-list ('freedOnList').
    -- Freeing a node therefore does not dangle list links.
    listed (Place t' s') = Set.fromList
        [ (fsRoot fr, fsSteps fr)
        | fl <- cxFlagged ctx
        , case reverse s' of
            Field fld : rest -> fld == flFirst fl && (flOnly fl || structAt t' rest == Just (flHolder fl)) || fld == flNext fl && (flOnly fl || structAt t' rest == Just (flNode fl))
            _                -> False
        , fr <- frees
        , fsType fr == flNode fl || (null (fsSteps fr) && case fsRoot fr of { Param k -> (lookup k (zip [0 ..] args) >>= nodeGiven ctx) == Just (flNode fl); _ -> False })
        ]
    structAt t' rest = if null rest then targetType ctx t' else ctName <$> placeType ctx (Place t' (reverse rest))
    -- We assume the callee unlinks a freed queue head before returning unless
    -- 'suLeaves' explicitly reports a dangling queue link.
    popped (Place t' s') = Set.fromList
        [ (fsRoot fr, fsSteps fr)
        | isJust su
        , q <- cxQueues ctx
        , let fields = [Field (quFirst q), Field (quLast q), Field (quNext q)]
        , case reverse s' of
            Field fld : _ -> fld `elem` [quFirst q, quLast q] || fld == quNext q && targetType ctx t' == Just (quNode q)
            _             -> False
        , not (any (\lv -> lvAlong lv || any (`elem` fields) (lvSteps lv)) (maybe [] suLeaves su))
        , fr <- frees
        , fsType fr == quNode q
        , Field (quFirst q) `elem` fsSteps fr
        ]
    -- A node unlinked from a list by the callee ('suUnlinks') is no longer
    -- held in any link place reachable from that list.
    unlinked pl = Set.fromList
        [ (Param k, [])
        | (j, k, lk) <- maybe [] suUnlinks su
        , inList ctx lk (argObjects ctx before args j []) pl
        ]

-- | Synthetic CFG assumption calls and @assert@, which only narrow facts.
isStatement :: Text -> Bool
isStatement f = "__tokstyle_" `T.isPrefixOf` f || f == "assert"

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

-- | Resolve the destination 'Place's of a struct lvalue that 'readPathOf'
-- cannot parse (such as @*(arr + 1)@ or @arr[old_size + i]@).
derefPlaces :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [Place]
derefPlaces ctx facts (Fix node) = case node of
    ParenExpr x            -> derefPlaces ctx facts x
    UnaryExpr C.UopDeref x -> Set.toList (ptTargets (valueOf ctx facts x))
    ArrayAccess a _        -> [ Place o (off ++ [Index "*" False]) | Place o off <- Set.toList (ptTargets (valueOf ctx facts a)) ]
    PointerAccess a (L _ _ f) -> [ Place o (off ++ [Field f]) | Place o off <- Set.toList (ptTargets (valueOf ctx facts a)) ]
    MemberAccess a (L _ _ f)  -> [ Place o (off ++ [Field f]) | Place o off <- derefPlaces ctx facts a ]
    _                      -> []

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
            in foldl' (\fs (i, x) -> initPlace ctx strong fs (Place o (s ++ [Index (T.pack (show (i :: Int))) False])) elemTy x) facts (zip [0 ..] es)
        | isStructType
        , Just order <- Map.lookup (ctName t) (envFieldOrder env)
        , Just fields <- Map.lookup (ctName t) (envStructs env)
        , length es <= length order =
            foldl' (\fs (f, x) -> maybe fs (\ft -> initPlace ctx strong fs (Place o (s ++ [Field f])) ft x) (Map.lookup f fields)) facts (zip order es)
        | ctPointers t > 0 = giveValue ctx strong pl (foldMap (valueOf ctx facts) es) facts
        | otherwise = facts

step :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
step _ Unreached _ = alone Unreached
step ctx0 told stmt@(Fix node) = gather ctx $ case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) [c]))
        | f == "__tokstyle_assume_true" -> onWays (narrow ctx True c told)
        | f == "__tokstyle_assume_false" -> onWays (narrow ctx False c told)
        | f == "assert" -> walk ctx facts c `andThen` (onWays . narrow ctx True c)
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))
        | Platform.neverReturns f -> [ (Unreached, evs) | (_, evs) <- walkAll ctx facts args ]
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) (_ : _))) mInit -> case mInit of
        Nothing -> alone (forget v facts)
        Just ini -> walk ctx (forget v facts) ini `andThen` \fs ->
            alone (maybe fs (\ty -> initPlace ctx True fs (Place (Frame v) []) ty ini) (Map.lookup v (cxTypes ctx)))
    VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) _)) mInit
        | isStruct ctx var -> case mInit of
            Nothing -> alone (forget v facts)
            Just ini -> walk ctx (forget v facts) ini `andThen` \fs ->
                alone (maybe fs (\ty -> initPlace ctx True fs (Place (Frame v) []) ty ini) (Map.lookup v (cxTypes ctx)))
        | otherwise -> case mInit of
            Nothing  -> alone (staleBy ctx (storeChanges ctx var) (assignVar ctx v Nothing (pointingTo Set.empty) facts))
            Just ini -> walk ctx (retireIndexVar ctx v facts) ini `andThen` \fs ->
                alone (resultIn ini (cxCanonical ctx (Path v [])) (staleBy ctx (storeChanges ctx var) (readLink ctx fs v ini (assignVarWith False ctx v (copyOf ctx ini) (valueOf ctx fs ini) fs))))
      where
        var = Fix (VarExpr l)
    Return (Just e) -> used ctx (ReturnedFrom (cxName ctx)) e (walk ctx facts e)
    _ -> walk ctx facts (Fix node)
  where
    ctx = ctx0 { cxKnown = Map.lookup stmt (cxKnownAt ctx0) }
    -- Drop transient call-result guards from prior statements (kept only
    -- for immediate assumption statements).
    facts = withoutResults told

-- | Disjoint per-path 'Facts' states maintained concurrently.
newtype Ways = Ways [Facts]
    deriving (Show, Eq)

-- | Post-statement paths ('stWays') together with the events emitted while
-- stepping each incoming path ('stEvents').
data Stepped = Stepped
    { stWays   :: Ways
    , stEvents :: [[Event]]
    }

instance Eq Stepped where
    a == b = stWays a == stWays b

instance Show Stepped where
    show = show . stWays

-- | Step every incoming path through @stmt@, returning per-path events and
-- merged outgoing paths.
stepEach :: Ctx Text -> [Facts] -> C.Node (Lexeme Text) -> ([[Event]], Ways)
stepEach ctx ws stmt = (map (concatMap snd) walked, Ways (map fst (gatherBy (Set.filter (keepsApart ctx)) ctx [ (fs, []) | (fs, _) <- concat walked ])))
  where
    walked = map (\w -> step ctx w stmt) ws

-- | Flatten a solved CFG into @(preFacts, stmt, events)@ triples across all
-- blocks and paths.
statements :: CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])]
statements cfg = concat
    [ zip3 ws (repeat s) (stEvents after)
    | n <- Map.elems cfg
    , (Stepped (Ways ws) _, s, after) <- zip3 (cfgInFacts n : cfgSteps n) (cfgStmts n) (cfgSteps n)
    ]

-- | Run the lifetime dataflow fixpoint on a single function definition,
-- returning the enriched context (with lookup canonicalization, steady
-- compared paths, flagged-list info, and per-statement buffer-size facts),
-- the solved CFG, and the flattened statement events.
analysed :: Ctx Text -> C.Node (Lexeme Text) -> (Ctx Text, CFG Text Stepped, [(Facts, C.Node (Lexeme Text), [Event])])
analysed ctx00 defn =
    let ctx0 = asking ctx00 defn
        cfg0 = runIdentity (buildCFG ctx0 defn (Stepped (Ways [startFacts]) []))
        compared = nubOrd (cxCompared ctx0 ++ carriedNumbers ctx0 defn)
        nodes = [ fl | fl <- cxFlagged ctx0, namesNode ctx0 fl defn ]
        ctx = ctx0 { cxCompared = compared, cxSteady = steadyNumbers ctx0 compared defn, cxNodes = nodes, cxOffList = offList ctx0 { cxNodes = nodes } defn, cxKnownAt = Map.fromList
            [ (stmt, known) | n <- Map.elems cfg0, (i, stmt) <- zip [0 ..] (cfgStmts n), Just known <- [Map.lookup (cfgNodeId n, i) (cxLeast ctx0)] ] }
        cfg = fst (runIdentity (fixpoint ctx (cxName ctx) cfg0))
    in (ctx, cfg, statements cfg)

-- | Subset of path names in @compared@ that no assignment,
-- increment/decrement, or call in @defn@ can modify.
steadyNumbers :: Ctx Text -> [(Path, [Loc])] -> C.Node (Lexeme Text) -> Set Text
steadyNumbers ctx compared defn = Set.fromList [ pathName p | (p, foot) <- compared, not (any (\changes -> changes p foot) changers) ]
  where
    changers = concat
        [ case n of
            AssignExpr lhs _ rhs -> [assignChanges ctx lhs rhs]
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> [storeChanges ctx x]
            FunctionCall f args -> [\_ foot -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args) foot]
            _ -> []
        | Fix n <- subnodes defn
        ]
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Caller-visible paths (parameters, globals or pure lookups) referenced by
-- direct callee summary guards, with footprints.
carriedNumbers :: Ctx Text -> C.Node (Lexeme Text) -> [(Path, [Loc])]
carriedNumbers ctx defn =
    [ (x, footprintOf ctx x)
    | Fix (FunctionCall fe as) <- subnodes defn
    , fn <- maybe (indirectCallees ctx fe) pure (resolvedCallee ctx fe as)
    , Just su <- [Map.lookup fn (cxDone ctx)]
    , (taken, _, _, _) <- suWays su, g <- concat taken
    , (r, s) <- (gdRoot g, gdSteps g) : case gdValue g of { At r2 s2 -> [(r2, s2)]; Const _ -> [] }
    , Just x <- [callerNumber ctx as r s]
    , isJust (askedOf x) || pathRoot x `elem` cxParams ctx || Map.member (pathRoot x) (envGlobals (cxEnv ctx))
    ]

-- | Translate a callee guard @(Root, [Step])@ into a canonical caller
-- 'Path', instantiating pure lookup roots ('Asked') when all arguments are
-- 'settledVar's.
callerNumber :: Ctx Text -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
callerNumber ctx args root steps = case root of
    Asked g is -> asked g <$> traverse (\i -> lookup i (zip [0 ..] args) >>= settledVar ctx) is
    _          -> cxCanonical ctx <$> calleeNumber (cxTypes ctx) args root steps

-- | Encode a call to a pure lookup function ('cxAsks') with 'settledVar'
-- arguments as a synthetic lookup 'Path'.
askedBy :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Path
askedBy ctx f args = case f of
    Fix (VarExpr (L _ _ g)) | Map.member g (cxAsks ctx), Map.notMember g (cxTypes ctx) -> asked g <$> traverse (settledVar ctx) args
    _ -> Nothing

-- | Extract the variable name if expression @a@ is an unmodified, non-loop
-- variable ('cxSettled').
settledVar :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
settledVar ctx a = case stripped a of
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

-- | Identify pure lookup functions and the transitive set of memory
-- locations they read. A lookup performs no assignments or
-- increments/decrements and calls only other lookups, so repeated calls
-- with the same arguments return the same value unless a read location is
-- modified in between.
lookups :: Env -> [C.Node (Lexeme Text)] -> Map Text [Loc]
lookups env nodes = Map.map nubOrd (reading (Map.map own pure'))
  where
    fns = functions env nodes
    -- Exclude duplicate function names (e.g. per-platform definitions).
    byName = Map.mapMaybe id (Map.fromListWith (\_ _ -> Nothing) [ (fnName fn, Just fn) | fn <- fns ])
    pure' = settle (Map.filter (\fn -> not (any stores (subnodes (fnBody fn)))) byName)
    stores (Fix n) = case n of
        AssignExpr{}                                    -> True
        UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
        _                                               -> False
    calls fn = [ case f of { Fix (VarExpr (L _ _ g)) | Map.notMember g (fnTypes fn) -> Just g; _ -> Nothing } | Fix (FunctionCall f _) <- subnodes (fnBody fn) ]
    settle set =
        let set' = Map.filter (all (maybe False (`Map.member` set)) . calls) set
        in if Map.size set' == Map.size set then set else settle set'
    own fn = concat [ footprint env (fnTypes fn) (const True) p | e <- subnodes (fnBody fn), Just p <- [readPathOf e], not (null (pathSteps p)) ]
    -- Propagate read footprints transitively across calls to other lookups.
    reading footprints =
        let footprints' = Map.mapWithKey (\g r -> nubOrd (r ++ concat [ Map.findWithDefault [] h footprints | Just fn <- [Map.lookup g pure'], Just h <- calls fn ])) footprints
        in if footprints' == footprints then footprints else reading footprints'

-- | Enrich 'cxCanonical' and 'cxCompared' with pure lookup keys: a settled
-- single-assignment local initialized from a pure lookup aliases that
-- lookup's synthetic path, so repeated calls or callee guards on the same
-- arguments unify.
asking :: Ctx Text -> C.Node (Lexeme Text) -> Ctx Text
asking ctx defn = ctx
    { cxCanonical = \p -> fromMaybe (cxCanonical ctx p) (named p)
    , cxCompared = nubOrd $
        [ maybe (p, foot) (\q -> (q, footprintOf ctx q)) (named p) | (p, foot) <- cxCompared ctx ]
        ++ [ (q, footprintOf ctx q) | Fix (FunctionCall f as) <- subnodes defn, Just q <- [askedBy ctx f as] ]
    }
  where
    named = \case
        Path v [] -> Map.lookup v locals
        _         -> Nothing
    locals = Map.fromList
        [ (v, q)
        | (v, [Just ini]) <- Map.toList decls
        , Set.member v (cxSettled ctx)
        , Fix (FunctionCall f as) <- [stripped ini]
        , Just q <- [askedBy ctx f as]
        ]
    decls = Map.fromListWith (++) [ (v, [mInit]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) mInit) <- subnodes defn ]

failuresOf :: [(Facts, C.Node (Lexeme Text), [Event])] -> [Failure]
failuresOf stmts = Set.toList (Set.fromList [ fl | (_, _, evs) <- stmts, Failed fl <- evs ])

-- | Exit state of a function path: post-exit facts, returned pointer
-- targets, returned constant/non-null/sentinel constraint, and optional
-- single-assignment returned local variable.
type End = (Facts, Set Place, Maybe (Comparison, Integer), Maybe Text)

-- | Collect all exit paths of a function as @(valueReturns, allEnds)@.
-- Pending reallocations are settled ('settleMovesBut') except for memory
-- directly returned on that path, which the caller will test for null.
endsOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> ([End], [End])
endsOf ctx cfg stmts = (map settled returning, map settled (returning ++ others))
  where
    settled end@(fs, ts, value, rv) = maybe end (\(fs', move) -> (fs', ptTargets (move (pointingTo ts)), value, rv)) (settleMovesBut (Set.map placeObject ts) fs)
    hasNeg = any (\case { (_, Fix (Return (Just ex)), _) -> maybe False ((< 0) . snd) (returnedValue (cxEnv ctx) ex); _ -> False }) stmts
    retInt = Map.lookup (baseName (cxName ctx)) (envFunctions (cxEnv ctx)) >>= integerType (cxEnv ctx) . sigReturn
    returning = concat
        [ case returnedValue (cxEnv ctx) ex of
            Nothing | Map.member (baseName (cxName ctx)) (cxAsks ctx), isBoolExpr ex, pureExpr ex ->
                [ (fs', Set.empty, Just (Equal, 1), Nothing) | fs'@Facts{} <- narrow ctx True ex fs ]
                ++ [ (fs', Set.empty, Just (Equal, 0), Nothing) | fs'@Facts{} <- narrow ctx False ex fs ]
            val ->
                let rv = case stripped ex of
                        Fix (VarExpr (L _ _ v)) | isNothing val, Set.member v (cxResult ctx), preservesRet retStmt v -> Just v
                        _                                                                                            -> Nothing
                in [ (fs', ptTargets (valueOf ctx fs' ex), val <|> notNull ex <|> sentinelBound retStmt fs' ex, rv) | (fs'@Facts{}, _) <- walk ctx fs ex ]
        | (fs, retStmt@(Fix (Return (Just ex))), _) <- stmts
        ]
    -- True when converting local @v@ to the function's return type preserves
    -- its integer value (so indexing by @#ret@ refers to the same slot as @v@).
    preservesRet retStmt v = case (Map.lookup v (cxTypes ctx) >>= integerType (cxEnv ctx), retInt) of
        (Just et, Just rt)
            | keepsValue (Just et) (Just rt) (itCanHold et) -> True
            | otherwise -> case Map.lookup retStmt (cxKnownAt ctx) of
                Just k | Just lo <- knownLeast k Nothing v, Just hi <- knownMost k Nothing v ->
                    keepsValue (Just et) (Just rt) (Range (Just lo) (Just hi))
                _ -> False
        _ -> True
    -- In functions returning a negative error sentinel (e.g. @-1@), export
    -- @>= 0@ or @!= -1@ on non-constant integer exits when proven safe from
    -- narrowing/sign-wrap in the function's signed return type.
    sentinelBound retStmt fs ex
        | not hasNeg = Nothing
        | Just rt <- retInt, itSigned rt, Just p <- readPathOf (stripped ex) =
            let exTy = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped ex) >>= integerType (cxEnv ctx)
                kn = Map.lookup retStmt (cxKnownAt ctx)
                fits h = keepsValue exTy (Just rt) (Range (Just 0) (Just h))
                byKnown = do
                    k <- kn
                    lo <- knownLeast k Nothing (pathName p)
                    hi <- knownMost k Nothing (pathName p)
                    if lo >= 0 && fits hi then Just (AtLeast, 0) else Nothing
                byGuard = case exTy of
                    Just et | itSigned et, keepsValue exTy (Just rt) (itCanHold et) ->
                        let canon = Just (cxCanonical ctx p)
                            ws = case fs of { Facts{} -> Set.toList (fGuards fs); Unreached -> [] }
                            ge0 w = any (\t -> tkNow t == canon && case tkRhs t of
                                Left k -> (tkOp t == Equal && k >= 0) || (tkOp t == AtLeast && k >= 0) || (tkOp t == Above && k >= -1)
                                _      -> False) w
                            neNeg1 w = any (\t -> tkNow t == canon && tkOp t == NotEqual && tkRhs t == Left (-1)) w
                        in if not (null ws) && all ge0 ws then Just (AtLeast, 0)
                           else if not (null ws) && all neNeg1 ws then Just (NotEqual, -1)
                           else Nothing
                    _ -> Nothing
            in byKnown <|> byGuard
        | otherwise = Nothing
    isBoolExpr = \case
        Fix (ParenExpr x)          -> isBoolExpr x
        Fix (UnaryExpr C.UopNot _) -> True
        Fix (BinaryExpr _ op _)    -> op `elem` [C.BopAnd, C.BopOr] || isJust (comparisonOf op)
        _                          -> False
    pureExpr ex = null
        [ ()
        | Fix node <- subnodes ex
        , case node of
            FunctionCall{}                                  -> True
            AssignExpr{}                                    -> True
            UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
            _                                               -> False
        ]
    -- Returned pointer proven non-null by the nullability analysis.
    notNull e = if cxReturned ctx e then Just (NotEqual, 0) else Nothing
    others = [ (fs, Set.empty, Nothing, Nothing) | (fs, Fix (Return Nothing), _) <- stmts ]
        ++ [ (fs, Set.empty, Nothing, Nothing)
           | n <- nubOrdOn cfgNodeId (concatMap (joined Set.empty) (filter fallsOff (Map.elems cfg)))
           , not (endsInReturn n), let Ways ws = stWays (cfgOutFacts n), fs <- ws
           ]
    -- Walk backward through empty join blocks to find the actual
    -- predecessor blocks.
    joined seen n
        | null (cfgStmts n), not (null (cfgPreds n)), Set.notMember (cfgNodeId n) seen =
            concatMap (joined (Set.insert (cfgNodeId n) seen)) (mapMaybe (`Map.lookup` cfg) (cfgPreds n))
        | otherwise = [n]
    -- Identify empty CFG exit blocks so fall-through ends come from their
    -- non-returning predecessors.
    exits = Set.fromList [ cfgNodeId n | n <- Map.elems cfg, null (cfgSuccs n), null (cfgStmts n) ]
    fallsOff n = Set.notMember (cfgNodeId n) exits && (null (cfgSuccs n) || any (`Set.member` exits) (cfgSuccs n))
    endsInReturn n = case reverse (cfgStmts n) of
        Fix (Return _) : _ -> True
        _                  -> False

-- | Build the 'Summary' of a function from its exit states and statement
-- events: freed parameter objects, leftover dangling places, dereferenced
-- places ('suUses'), values written to caller-visible places, return
-- provenance, and (when exit paths diverge within 'maxWays') per-guard
-- specialized summaries ('suWays').
summaryOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> Summary
summaryOf ctx cfg stmts = whole
    { suUses = collapseUses [ u | (_, _, evs) <- stmts, Follows u <- evs ]
    , suReturns = if null returns || not isPointerReturn then Nothing else mconcat <$> sequence [ known fs pl | (fs, ts) <- returns, pl <- Set.toList ts ]
    , suWays = numbered
        [ (map Set.toList (Set.toList g), value, waySummary ctx rv given es)
        | Map.size ways > 1, Map.size ways <= maxWays, ((g, value, rv), es) <- Map.toList ways
        ]
    }
  where
    -- Assign each way the index of the first way with an equal summary.
    numbered ws = [ (g, value, fromMaybe i (elemIndex su sums), su) | (i, (g, value, su)) <- zip [0 ..] ws ]
      where
        sums = [ su | (_, _, su) <- ws ]
    (returning, ends) = endsOf ctx cfg stmts
    returns = [ (fs, ts) | (fs@Facts{}, ts, _, _) <- returning ]
    whole = waySummary ctx Nothing [] [ (fs, ts) | (fs, ts, _, _) <- ends ]
    -- Collect places written on any exit path. Every specialised way then
    -- includes those places.
    given = [ (gvRoot g, gvSteps g) | g <- suGives whole ]
    -- Partition exits by exported guards, returned constraint, and returned
    -- single-assignment local, falling back to coarser keys (and finally
    -- shallow or direct parameter/lookup guards) when the count exceeds
    -- 'maxWays'.
    ways = case waysBy (const True) (\(v, r) -> (v, r)) of
        byRet | Map.size byRet <= maxWays -> byRet
        _ -> case waysBy (const True) (\(v, _) -> (v, Nothing)) of
            byValue | Map.size byValue <= maxWays -> byValue
            _ -> case waysBy (const True) (const (Nothing, Nothing)) of
                byGuards | Map.size byGuards <= maxWays -> byGuards
                _ -> case waysBy shallowGuard (const (Nothing, Nothing)) of
                    byShallow | Map.size byShallow <= maxWays -> byShallow
                    _                                         -> waysBy (null . gdSteps) (const (Nothing, Nothing))
    shallowGuard gd = length (gdSteps gd) <= 2
    waysBy keepGd pick = Map.fromListWith (++)
        [ let (v', r') = pick (value, rv)
          in ((Set.map (Set.fromList . filter keepGd . mapMaybe exported . Set.toList) (fGuards fs), v', r'), [(fs, ts)])
        | (fs@Facts{}, ts, value, rv) <- ends
        ]
    -- Express a returned pointer place in caller terms, or 'Nothing' if
    -- unknown.
    known fs (Place t off)
        -- Directly returned relocated memory: new to the caller and copied from
        -- the original caller-visible memory.
        | null off, Set.member t (fRelocated fs), Just key <- fromRoot ctx t = Just (Returns True Set.empty (Set.singleton key) Set.empty)
        | madeHere t = Just (Returns True Set.empty (Set.fromList (mapMaybe (fromRoot ctx) (Set.toList (copiesOf fs t)))) Set.empty)
        -- When a function clears an entry-time array slot, the array no longer
        -- owns that element. Returning the pointer gives new ownership to the
        -- caller.
        | Stored u steps 0 <- t, any isIndexStep steps, Just _ <- fromRoot ctx t
        , let now = valueAt ctx fs (Place u steps)
        , Set.null (ptTargets now), Set.null (ptDangling now) = Just (Returns True Set.empty Set.empty Set.empty)
        | Just (root, steps) <- fromRoot ctx t = Just (Returns False (Set.singleton (root, steps, map (callerStep ctx) off)) Set.empty Set.empty)
        -- Record nodes further along a recursive structure (such as a list) in
        -- 'rsWithin'.
        | Within _ _ u <- t, null off, Just from <- fromRoot ctx u = Just (Returns False Set.empty Set.empty (Set.singleton from))
        | otherwise = Nothing
    isPointerReturn = case Map.lookup (baseName (cxName ctx)) (envFunctions (cxEnv ctx)) of
        Just sig -> let t = resolveType (cxEnv ctx) (sigReturn sig) in ctPointers t > 0
        Nothing  -> False

-- | Combine two summaries for alternative definitions of the same function
-- (e.g. per-platform): union frees, leftovers, uses, and moves; intersect
-- gives (merging sources), whole-place overwrites, unlinks, and spared
-- objects; combine return summaries when both are known; and drop 'suWays'.
eitherSummary :: Summary -> Summary -> Summary
eitherSummary a b = Summary
    { suFrees = eitherFrees (suFrees a) (suFrees b)
    , suLeaves = collapseLeaves (suLeaves a ++ suLeaves b)
    , suUses = collapseUses (suUses a ++ suUses b)
    , suGives = Map.elems (Map.intersectionWith (\x y -> x { gvFrom = nubOrd (gvFrom x ++ gvFrom y) }) (byPlace a) (byPlace b))
    , suWhole = filter (`elem` suWhole b) (suWhole a)
    , suReturns = (<>) <$> suReturns a <*> suReturns b
    , suUnlinks = filter (`elem` suUnlinks b) (suUnlinks a)
    , suSpared = filter (`elem` suSpared b) (suSpared a)
    , suMoves = nubOrd (suMoves a ++ suMoves b)
    , suPopped = filter (`elem` suPopped b) (suPopped a)
    , suWays = []
    }
  where
    byPlace su = Map.fromList [ ((gvRoot g, gvSteps g), g) | g <- suGives su ]

-- | Return the exit ways of a direct callee not ruled out by buffer-size or
-- nullability facts at call @e@, falling back to the whole summary (or an
-- unknown-callee placeholder when unsummarized).
calleeWays :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [(Maybe (Comparison, Integer), Int, Maybe Summary, [[Guard]])]
calleeWays ctx e f args = case resolvedCallee ctx f args of
    Just name -> forSummary (Map.lookup name (cxDone ctx))
    Nothing
        | isBuiltinIndirect ctx f -> [(Nothing, 0, Nothing, [[]])]
        | [g] <- indirectCallees ctx f -> forSummary (Map.lookup g (cxDone ctx))
        | gs@(_ : _) <- indirectCallees ctx f
        , Just sus <- traverse (`Map.lookup` cxDone ctx) gs ->
            -- Keep indirect target summaries separate so 'suFrees' stays paired
            -- with the matching 'suGives'/'suUnlinks' before joining post-call
            -- facts.
            [ (Nothing, i, Just su, [[]]) | (i, su) <- zip [0 ..] sus ]
        | otherwise -> [(Nothing, 0, Nothing, [[]])]
  where
    forSummary = \case
        Nothing -> [(Nothing, 0, Nothing, [[]])]
        Just su -> case [ (value, k, Just way, open) | (taken, value, k, way) <- suWays su, let open = filter (not . any (ruledOut ctx e args)) taken, not (null open) ] of
            []    -> [(Nothing, 0, Just su, [[]])]
            found -> found

-- | Maximum number of distinct guarded paths kept apart in joins and
-- summaries before widening.
maxWays :: Int
maxWays = 8

-- | Build a 'Summary' for a subset of function exits. @byResult@ is 'True'
-- when all exits in this group return the single-assignment local in
-- 'cxResult' (allowing array indices using that local to be exported as
-- @"#ret"@).
waySummary :: Ctx Text -> Maybe Text -> [(Root, [Step])] -> [(Facts, Set Place)] -> Summary
waySummary ctx retVar others ends = Summary
    { suFrees = frees
    , suLeaves = collapseLeaves
        [ lv { lvTold = told || cxReports ctx || Set.member (anyIndex pl) unnamed } | (_, Just lv, told, pl) <- lefts ]
    , suUses = []
    , suGives = if null endFacts then [] else
        [ Gives root steps' (Set.toList srcs)
        | (pl, (root, steps)) <- givenHere
        -- Consider only exits where the place's enclosing object was not
        -- freed for good and the place is not past a popped array's count.
        , let there = filter (\fs -> not (goneAt fs (placeObject pl)) && not (pastCount ctx fs pl)) endFacts
        , not (null there)
        , Just srcs <- [Set.unions <$> traverse (\fs -> sourcesOf ctx fs (valueAt ctx fs pl)) there]
        -- Omit identity updates unless another specialised way writes that
        -- place or the place stores relocated memory. Callers then update the
        -- place to the moved object instead of marking it dangling.
        , srcs /= Set.singleton (FromStart root steps []) || (root, steps) `elem` others || holdsMoved root steps
        -- Export indices using the exit group's returned local as @"#ret"@.
        , let steps' = case retVar of { Just rv -> maybe steps snd (placeFromRootWith (resultStep rv) ctx pl); Nothing -> steps }
        ]
        -- Fill in identity entries for places modified only on other
        -- specialized ways.
        ++ [ Gives root steps [FromStart root steps []] | (root, steps) <- nubOrd others, (root, steps) `notElem` map snd givenHere ]
    , suWhole = case endFacts of
        [] -> []
        fss -> foldr1 (\a b -> filter (`elem` b) a)
            [ nubOrd [ key | (pl@(Place t _), ks) <- Map.toList (fWhole fs), Set.notMember 0 ks, strongTarget t, Just key <- [placeFromRoot ctx pl] ] | fs <- fss ]
    , suReturns = Nothing
    , suUnlinks = [ u | u@(_, k, _) <- cxUnlinks ctx, any (\fr -> fsRoot fr == Param k && null (fsSteps fr) && not (fsAlong fr)) frees ]
    , suSpared = nubOrd
        [ key
        | t <- nubOrd [ t | fs <- endFacts, t <- Set.toList (fGone fs) ]
        , Just key <- [fromRoot ctx t]
        , all (\fs -> goneAt fs t || untouched fs t) endFacts
        ]
    , suMoves = moved
    , suPopped = case endFacts of
        fs0 : _ | not (Map.null (cxPopPairs ctx)) ->
            [ key
            | (arrObj, ix) <- nubOrd $
                Set.toList (fPopped fs0)
                ++ [ (o, ix') | Place o (ix' : _) <- Map.keys (fPoints fs0) ++ Map.keys (fWhole fs0), isIndexStep ix', not (isAnyIndex ix') ]
            , not (null (popCountPlaces ctx fs0 arrObj))
            , all (\fs -> isPoppedSlot ctx fs arrObj ix) endFacts
            , Just key@(_, steps) <- [placeFromRoot ctx (Place arrObj [ix])]
            , not (any isAnyIndex steps)
            ]
        _ -> []
    , suWays = []
    }
  where
    givenHere = nubOrd [ (pl, key) | fs <- endFacts, pl <- Map.keys (fPoints fs), holdsPointer (placeType ctx pl), Just key <- [placeFromRoot ctx pl] ]
    moved = nubOrd
        [ key
        | (fs@Facts{}, returned) <- ends, o <- Set.toList (fRelocated fs), not (goneAt fs o)
        , Place o [] `Set.notMember` returned
        , Just key <- [freedFromRoot True ctx o]
        ]
    holdsMoved root steps = any (\(r, s, along) -> not along && r == root && s == steps) moved
    frees = collapseFrees $
        [ Frees root steps (freedAs facts t) unless (not along && not unless && Set.member (root, steps) sure) (not along && dgLeft d) along
        | (facts, returned) <- ends
        , Facts{} <- [facts]
        , (t, d) <- Map.toList (fFreed facts)
        , Just (root, steps, along) <- [freedFromRoot (dgAlong d) ctx t]
        , let unless = unlessNull (Set.map placeObject returned) d
        ]
        ++ [ Frees root steps (fromMaybe "" (targetType ctx o)) True False False along | (o, (root, steps, along)) <- handedOn ]
    -- Entry-time caller-visible targets unconditionally freed on every exit in
    -- this group.
    sure = case endFacts of
        []  -> Set.empty
        fss -> foldr1 Set.intersection [ Set.fromList (mapMaybe (fromRoot ctx) (Set.toList (fGone fs))) | fs <- fss ]
    endFacts = [ fs | (fs@Facts{}, _) <- ends ]
    -- Relocated memory returned directly: the caller will test the return
    -- value for null, so export it as a conditional ('fsUnlessNull') free.
    handedOn = [ (o, key) | (fs@Facts{}, returned) <- ends, Place o [] <- Set.toList returned, Set.member o (fRelocated fs), Just key <- [freedFromRoot True ctx o] ]
    lefts = [ l | (facts, returned) <- ends, l <- leftoversAt ctx facts (Set.map placeObject returned) ]
    -- Wildcard forms of leftovers that could not be mapped to a
    -- caller-visible parameter path (already reported locally).
    unnamed = Set.fromList [ anyIndex pl | (_, Nothing, _, pl) <- lefts ]
    -- Check that @t@ was neither freed nor modified from its entry defaults
    -- on path @fs@.
    untouched fs t = Map.notMember t (fFreed fs) && all (same fs) [fPoints fs, fMoved fs]
      where
        same fs' m = and [ pt == defaultAt ctx fs' pl | (pl, pt) <- Map.toList (inObject t m) ]
    -- Determine the freed object's type name, falling back to the pointee
    -- type of any pointer targeting it (e.g. after a cast from @void *@).
    freedAs facts t = fromMaybe "" $ listToMaybe $ filter (/= "") $
        maybe [] pure (targetType ctx t)
        ++ [ ty | (pl, pt) <- Map.toList (fPoints facts), Set.member t (objectsOf pt), Just ty <- [placeType ctx pl >>= pointee (cxEnv ctx)] ]

-- | Transitive set of source targets that @t0@ was copied from via
-- reallocations ('fCopied').
copiesOf :: Facts -> Target -> Set Target
copiesOf Unreached _ = Set.empty
copiesOf facts t0 = go Set.empty [t0]
  where
    go seen [] = Set.delete t0 seen
    go seen (t : rest)
        | Set.member t seen = go seen rest
        | otherwise = go (Set.insert t seen) (Set.toList (Map.findWithDefault Set.empty t (fCopied facts)) ++ rest)

-- | Check whether a target was freshly allocated within this function
-- ('Made' or 'Given', possibly wrapped in 'Older').
madeHere :: Target -> Bool
madeHere = \case
    Made _  -> True
    Given{} -> True
    Older t -> madeHere t
    _       -> False

-- | Express all targets of a 'Pointer' as caller-visible 'Source's, or
-- 'Nothing' if any target cannot be named.
sourcesOf :: Ctx Text -> Facts -> Pointer -> Maybe (Set Source)
sourcesOf ctx facts value = Set.fromList . concat <$> traverse source (Set.toList (ptTargets value))
  where
    -- Fresh memory copied from unnameable sources is reported as 'New'.
    source (Place o off)
        | madeHere o = Just $ case partitionCopies (filter (not . madeHere) (Set.toList (copiesOf facts o))) of
            (named, unnamed) -> [ CopyOf root steps | (root, steps) <- named ] ++ [ New | null named || unnamed ]
        | Stored arrObj (ix : _) 0 <- o, not (isAnyIndex ix), not (null (popCountPlaces ctx facts arrObj)), isPoppedSlot ctx facts arrObj ix =
            (\(root, steps) -> [FromPopped root steps (map (callerStep ctx) off)]) <$> fromRoot ctx o
        | otherwise = (\(root, steps) -> [FromStart root steps (map (callerStep ctx) off)]) <$> fromRoot ctx o
    partitionCopies os = (mapMaybe (fromRoot ctx) os, any (isNothing . fromRoot ctx) os)

-- | Check whether a 'Dangling' mark is conditional on a reallocation target
-- returned by this exit.
unlessNull :: Set Target -> Dangling -> Bool
unlessNull returned = \case
    Dangling _ (Just u) _ _ _ -> Set.member u returned
    Dangling _ Nothing _ _ _  -> False

-- | Collect places pointing into freed objects at function exit that remain
-- reachable from parameters, globals or returned memory. Exclude stack frames,
-- permanently freed objects and self-referential fields. Return a formatted
-- description, optional caller-visible 'Leaves' entry, 'dgTold' flag and
-- 'Place'.
leftoversAt :: Ctx Text -> Facts -> Set Target -> [(Text, Maybe Leaves, Bool, Place)]
leftoversAt _ Unreached _ = []
leftoversAt ctx facts returned = nubOrd $
    [ (describePlace ctx pl, (\(root, steps, along) -> Leaves root steps (unlessNull returned d) (dgTold d) along) <$> placeFromRootAlongWith callerStep ctx pl, dgTold d, pl)
    | (pl@(Place t _), d) <- candidates
    , not (onStack t)
    , not (goneAt facts t)
    , not (selfPlace ctx pl)
    , not (pastCount ctx facts pl)
    , not (poppedPlace pl)
    , reachable t
    ]
    ++ [ (describePlace ctx (Place t []), (\(root, steps, _) -> Leaves root steps (unlessNull returned d) (dgTold d) True) <$> freedFromRoot True ctx t, dgTold d, Place t [])
       | (t, d) <- Map.toList (fLeftAlong facts)
       , not (onStack t)
       , not (goneAt facts t)
       , reachable t
       ]
    ++ [ ("&" <> v, Nothing, False, Place (Frame v) [])
       | Frame v <- Set.toList (reach escapeStarts (Set.toList escapeStarts))
       , not (T.null v)
       , Set.member v (cxLocals ctx) || v `elem` cxParams ctx
       ]
  where
    allEntries = Map.toList (fPoints facts) ++ Map.toList (fMoved facts)
    candidates =
        [ (pl, d) | (pl, pt) <- allEntries, d <- Set.toList (ptDangling pt) ]
        -- Inherit dangling marks on unwritten places of a reallocated copy
        -- from its source objects.
        ++ [ (pl, d)
           | t <- Map.keys (fCopied facts), let sources = copiesOf facts t
           , (Place o s, pt) <- allEntries, Set.member o sources
           , let pl = Place t s, Map.notMember pl (fPoints facts), d <- Set.toList (ptDangling pt)
           ]
    onStack = \case
        Frame v -> Map.notMember v (envGlobals (cxEnv ctx))
        _       -> False
    poppedPlace = \case
        Place o (ix : _) -> Set.member (o, ix) (fPopped facts)
        _                -> False
    globals = [ g | (Path g [], _) <- cxPlaces ctx, Map.member g (envGlobals (cxEnv ctx)) ]
    starts = Set.fromList (map Frame (cxParams ctx ++ globals)) <> returned
    -- Entry-time parameter pointees, globals, and returned targets; avoids
    -- flagging local reassignment of a by-value parameter (@p = &x@).
    escapeStarts = returned
        <> Set.fromList [ Stored (Frame p) [] 0 | p <- cxParams ctx ]
        <> Set.fromList [ t | g <- globals, t <- [Frame g, Stored (Frame g) [] 0] ]
    -- Stop walking 'ledFrom' ancestors at any object freed for good.
    alive = takeWhile (not . goneAt facts) . ledFrom
    inside = Map.fromListWith (<>) [ (h, os) | (Place t _, pt) <- allEntries, let os = objectsOf pt, not (Set.null os), h <- alive t ]
    reach seen [] = seen
    reach seen (t : rest) =
        let next = Set.difference (Map.findWithDefault Set.empty t inside <> Map.findWithDefault Set.empty t (fCopied facts)) seen
        in reach (seen <> next) (Set.toList next ++ rest)
    reached = reach starts (Set.toList starts)
    reachable t = any (`Set.member` reached) (alive t)

-- | Count-field places belonging to 'safePopPairs' array @arrObj@ (including
-- reallocation copy sources).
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

-- | True when entry-time slot @arrObj[ix]@ has been removed from the live
-- prefix of @arrObj@ on @fs@ (freed without relocation, recorded in 'fPopped',
-- past the count, or overwritten without retaining or copying the original
-- slot into another live slot).
isPoppedSlot :: Ctx Text -> Facts -> Target -> Step -> Bool
isPoppedSlot _ Unreached _ _ = False
isPoppedSlot ctx fs arrObj ix
    | isAnyIndex ix || not (isIndexStep ix) = False
    | otherwise =
        (freedForGood
         || Set.member (arrObj, ix) (fPopped fs)
         || pastCount ctx fs (Place arrObj [ix])
         || overwritten)
        && not copiedToSibling
  where
    isSameElem = \case
        Stored h (ix' : _) 0 -> h == arrObj && ix' == ix
        _                    -> False
    liveCopy t = Set.notMember t (fGone fs) && (t == arrObj || Set.member arrObj (copiesOf fs t))
    freedForGood = goneAt fs arrObj && Set.notMember arrObj (fRelocated fs)
        && null [ () | t <- Map.keys (fCopied fs), Set.member arrObj (copiesOf fs t), not (goneAt fs t) ]
    overwritten =
        let wholeReplaced = Set.notMember 0 (wholeAt fs (Place arrObj [ix])) && not (Set.null (wholeAt fs (Place arrObj [ix])))
            directPtr = Map.lookup (Place arrObj [ix]) (fPoints fs)
            slotPts = [ pt | (Place _ (ix' : _), pt) <- Map.toList (inObject arrObj (fPoints fs)), ix' == ix ]
            retained = any (any isSameElem . Set.toList . objectsOf) slotPts
        in (wholeReplaced || isJust directPtr) && not retained
    copiedToSibling = or
        [ liveCopy o && ix' /= ix && not (pastCount ctx fs (Place o [ix'])) && any isSameElem (Set.toList (objectsOf pt))
        | (Place o (ix' : _), pt) <- Map.toList (fPoints fs)
        ]

-- | True when @pl@ lies at an array element @arr[ix]@ of a 'safePopPairs'
-- buffer/count pair and every guard conjunction in @facts@ proves
-- @ix >= count@ (so the element is outside the live prefix and cannot be
-- exposed again without being overwritten).
pastCount :: Ctx Text -> Facts -> Place -> Bool
pastCount _ Unreached _ = False
pastCount ctx facts (Place arrObj (ix : _))
    | Map.null (cxPopPairs ctx) = False
    | not (isIndexStep ix) || isAnyIndex ix = False
    | otherwise = not (null ways) && any isPast (popCountPlaces ctx facts arrObj)
  where
    ways = Set.toList (fGuards facts)
    isCountPath cpl p = map fst (placesOf ctx facts p) == [cpl]
    isPast cpl = case ix of
        IndexAt q -> isCountPath cpl q
        Index v True ->
            let idx = cxCanonical ctx (Path v [])
            in all (any (relAtLeast cpl idx) . Set.toList) ways
        Index c False | Right (k, rest) <- TR.signed TR.decimal c, T.null rest ->
            all (any (constAtMost cpl k) . Set.toList) ways
        _ -> False
    relAtLeast cpl idx t = case (tkNow t, tkRhs t) of
        (Just lp, Right (Just rp, _))
            | lp == idx, isCountPath cpl rp -> tkOp t `elem` [Equal, AtLeast, Above]
            | rp == idx, isCountPath cpl lp -> tkOp t `elem` [Equal, AtMost, Below]
        _ -> False
    constAtMost cpl k t = case (tkNow t, tkRhs t) of
        (Just lp, Left bound) | isCountPath cpl lp -> case tkOp t of
            Equal  -> bound <= k
            AtMost -> bound <= k
            Below  -> bound - 1 <= k
            _      -> False
        _ -> False
pastCount _ _ _ = False

-- | Replace all index steps in a 'Place' with wildcard index @"*"@.
anyIndex :: Place -> Place
anyIndex (Place t s) = Place t (map anyElement s)

-- | Format a 'Place' as a human-readable C-like path for diagnostics,
-- tracing objects back to their origin variable, caller-written place
-- ('Given'), or allocating call site ('Made').
describePlace :: Ctx Text -> Place -> Text
describePlace ctx pl = maybe "a place in memory a call made" pathName (pathOf' pl)
  where
    pathOf' (Place t s) = case t of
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
        calleeNumber (cxTypes ctx) args root steps

-- | Prepend 'Deref' before non-index steps when stepping through a pointer
-- into its pointed-to object.
through :: [Step] -> [Step]
through = \case
    s@(Index{} : _) -> s
    s               -> Deref : s

-- | Maximum number of field dereferences kept in a single 'Uses' path before
-- widening to @usAlong = True@ (covering everything reachable from the prefix).
maxUseFields :: Int
maxUseFields = 6

-- | Maximum number of field steps kept in 'fromRoot' / 'placeFromRoot' summary
-- paths so mutually recursive indirect-call SCCs converge in bounded depth.
maxSummaryFields :: Int
maxSummaryFields = 8

-- | Collapse repeated-field or deep 'Uses' paths into broader @usAlong = True@
-- prefixes and drop entries subsumed by a broader prefix.
collapseUses :: [Uses] -> [Uses]
collapseUses = prune . nubOrd . map cap
  where
    cap (Uses root steps along) =
        let (steps', cut) = go Set.empty 0 steps
            steps'' = if cut then dropWhileEnd (== Deref) steps' else steps'
        in Uses root steps'' (along || cut)
    go _ _ [] = ([], False)
    go seen k (s : rest) = case s of
        Field f
            | Set.member f seen || k >= maxUseFields -> ([], True)
            | otherwise -> let (r, c) = go (Set.insert f seen) (k + 1) rest in (s : r, c)
        _ -> let (r, c) = go seen k rest in (s : r, c)
    prune us =
        let broad = [ (usRoot u, usSteps u) | u <- us, usAlong u ]
            covered u = any (\(r, ps) -> r == usRoot u && ps `isPrefixOf` usSteps u && (ps /= usSteps u || not (usAlong u))) broad
        in filter (not . covered) us

-- | Collect 0-based parameter indices with @const@-qualified pointee types
-- for every function prototype (including callback typedefs).
constParamsOf :: [C.Node (Lexeme Text)] -> Map Text (Set Int)
constParamsOf nodes = Map.fromListWith Set.intersection
    [ (name, Set.fromList [ k | (k, p) <- zip [0 ..] ps, isConstParam p ])
    | node <- nodes
    , Fix (FunctionPrototype _ (L _ _ name) ps) <- declSubnodes node
    ]
  where
    isConstParam p = case unFix (unwrapParam p) of
        VarDecl ty _ dims -> if null dims then isConstPtr ty else isConstInner ty
        _                 -> False
    isConstPtr (Fix t) = case t of
        TyConst u    -> isConstPtr u
        TyNonnull u  -> isConstPtr u
        TyNullable u -> isConstPtr u
        TyOwner u    -> isConstPtr u
        TyPointer u  -> isConstInner u
        _            -> False
    isConstInner (Fix t) = case t of
        TyConst _    -> True
        TyNonnull u  -> isConstInner u
        TyNullable u -> isConstInner u
        TyOwner u    -> isConstInner u
        _            -> False

-- | Count 'Field' steps in a path.
fieldCount :: [Step] -> Int
fieldCount steps = length [ () | Field _ <- steps ]

-- | Express an entry-time target as @(root, stepsToPointerPlace)@, matching
-- both parameters and globals without a depth cap. Local or dynamic indices
-- (including retired 'Older' elements) map to wildcard @"*"@.
fromRootRaw :: (Ctx Text -> Step -> Step) -> Ctx Text -> Target -> Maybe (Root, [Step])
fromRootRaw mapStep ctx = \case
    Stored (Frame v) s 0
        | Just k <- elemIndex v (cxParams ctx) -> Just (Param k, map (mapStep ctx) s)
        | isGlobal ctx v -> Just (Global v, map (mapStep ctx) s)
    Stored t s 0 -> (\(root, steps) -> (root, steps ++ through (map (mapStep ctx) s))) <$> fromRootRaw mapStep ctx t
    Older t@(Stored _ s 0) | any heldIndex s -> fromRootRaw mapStep ctx t
    _ -> Nothing

-- | Express an entry-time target in caller terms, returning 'Nothing' when the
-- path exceeds 'maxSummaryFields' field steps (safe for optimistic summary
-- facts such as 'suGives', 'suWhole', 'suSpared', 'sure', and guards).
fromRoot :: Ctx Text -> Target -> Maybe (Root, [Step])
fromRoot = fromRootWith callerStep

-- | Like 'fromRoot', parameterized by the step-translation function.
fromRootWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Target -> Maybe (Root, [Step])
fromRootWith mapStep ctx target = case fromRootRaw mapStep ctx target of
    Just res@(_, steps) | fieldCount steps <= maxSummaryFields -> Just res
    _                                                          -> Nothing

-- | Like 'fromRootWith', but instead of dropping paths deeper than
-- 'maxSummaryFields', truncates at the last pointer dereference within the
-- limit and sets the returned flag to 'True' (covering everything below).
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
-- truncated @fsAlong@ frees and relocated @movedAlong@ targets), also exports
-- unstepped 'Within' (@Nothing@ steps) targets from their base so truncated
-- summaries propagate transitively without treating unsummarized call results
-- as frees of their arguments.
freedFromRoot :: Bool -> Ctx Text -> Target -> Maybe (Root, [Step], Bool)
freedFromRoot propagateWithin ctx = \case
    Within _ Nothing base | propagateWithin -> (\(root, steps, _) -> (root, steps, True)) <$> freedFromRoot True ctx base
    t -> fromRootAlongWith callerStep ctx t

-- | Express a 'Place' inside a caller-visible object in caller terms, matching
-- both parameters and globals (excluding local and parameter stack frames).
placeFromRoot :: Ctx Text -> Place -> Maybe (Root, [Step])
placeFromRoot = placeFromRootWith callerStep

-- | Like 'placeFromRoot', parameterized by the step-translation function.
placeFromRootWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Place -> Maybe (Root, [Step])
placeFromRootWith mapStep ctx (Place t s) = do
    res@(_, steps) <- case t of
        Frame v | isGlobal ctx v -> Just (Global v, map (mapStep ctx) s)
        Frame _ -> Nothing
        _ -> (\(root, steps) -> (root, steps ++ through (map (mapStep ctx) s))) <$> fromRootRaw mapStep ctx t
    if fieldCount steps <= maxSummaryFields then Just res else Nothing

-- | Like 'placeFromRootWith', truncating paths deeper than 'maxSummaryFields'
-- at the last enclosing pointer within the limit with @along = True@.
placeFromRootAlongWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Place -> Maybe (Root, [Step], Bool)
placeFromRootAlongWith mapStep ctx (Place t s) = case t of
    Frame v | isGlobal ctx v ->
        let s' = map (mapStep ctx) s
        in Just $ if fieldCount s' <= maxSummaryFields then (Global v, s', False) else (Global v, [], True)
    Frame _ -> Nothing
    _ -> do
        (root, pre, cut) <- fromRootAlongWith mapStep ctx t
        let ext = pre ++ through (map (mapStep ctx) s)
        if cut || fieldCount ext > maxSummaryFields
            then Just (root, pre, True)
            else Just (root, ext, False)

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

-- | Like 'callerStep', encoding indices using the returned local @rv@ as
-- @"#ret"@.
resultStep :: Text -> Ctx Text -> Step -> Step
resultStep rv ctx = \case
    Index v True | v == rv -> resultIndex
    x -> callerStep ctx x

-- | Placeholder step @"#ret"@ for an array element indexed by a function's
-- return value.
resultIndex :: Step
resultIndex = Index "#ret" False

-- | Retire 'Given' targets to 'Older' when an index variable ('cxIndices')
-- is incremented or decremented so the next iteration's element gets fresh
-- names.
movedOn :: Ctx Text -> Text -> Facts -> Facts
movedOn ctx v facts
    | Set.member v (cxIndices ctx) = renaming (\case { t@Given{} -> Older t; t -> t }) facts
    | otherwise = facts

------------------------------------------------------------------------------
-- The check
------------------------------------------------------------------------------

-- | Run the inter-procedural use-after-free and lifetime-invariant checker
-- over all parsed translation units. Functions are analysed bottom-up by
-- call-graph SCC so callee summaries feed into callers. Externally
-- callable or address-taken functions report their own leftover dangling
-- places directly, and every function reports leftovers that no caller can
-- name.
checkLifetimes :: Sizes -> Nulls -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkLifetimes sizes nulls _parsed =
    let files = nullFiles nulls
        nodes = concatMap snd files
        env = nullEnv nulls
        -- Summarise the un-specialised AST matching @files@; 'sizeSummaries'
        -- comes from 'copiesPerTable', which strips @static const@ handler
        -- tables and leaves non-static originals with empty callback targets.
        retPlaces = returnedPlaces nodes
        effects = summarise env (sizeOutside sizes) retPlaces files
        same = sameFacts env retPlaces nodes
        -- Discover linked lists, queues, flagged lists, and array trims
        -- across the program.
        fns = functions env nodes
        stores = storesOf env fns nodes
        lists = linkedLists env fns stores
        qs = queues env fns stores
        fls = flagged env fns
        links = Set.fromList ([ (quNode q, quNext q) | q <- qs ] ++ [ (flNode fl, flNext fl) | fl <- fls ] ++ [ (lkNode lk, lkNext lk) | lk <- lists ]) <> plainLinks env stores
        broken = breaks env fns nodes stores fls
        trimmed = trimCalls env (trims env (releasedAt effects) fns stores) fns
        asks = lookups env nodes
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
        uncounted = ownerBreaks env (sfKept same) onces byNameOnly fns stores counted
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
        onces = onceFields env stores
        insides = insideFields env fns stores onces
        selves = Map.fromList
            [ (f, if length (filter (Map.member f) (Map.elems (envStructs env))) == 1 then Nothing else Just st)
            | (st, f) <- Set.toList (selfFields env byNameOnly fns stores) ]
        least = leastBefore sizes
        constPs = constParamsOf nodes
        popPairs = safePopPairs env (sizeExternal sizes) effects fns nodes stores
        popCounts = Set.fromList [ (st, cnt) | ((st, _), cnt) <- Map.toList popPairs ]
        fnsWith done =
            [ (file, ctx { cxLeast = Map.findWithDefault Map.empty pos fileLeast, cxNotNull = fileNotNull, cxReturned = fileReturned, cxQueues = qs, cxLinks = links, cxOnce = onces, cxInside = insides, cxSelf = selves, cxReports = not (byNameOnly (cxName ctx)), cxFlagged = fls, cxHolding = nodeFields, cxSwept = sweptIn env fls (cxTypes ctx) defn, cxBreaks = breaksIn broken (cxName ctx) defn, cxUncounted = [ (getLexeme n, what, cn, how) | (n, what, cn, how) <- Map.findWithDefault [] (Just (cxName ctx)) uncounted, n `elem` defnNodes ], cxLetGo = letGoIn (cxName ctx) defn, cxAsks = asks, cxTrims = [ (position call, tr) | (call, tr) <- Map.findWithDefault [] (cxName ctx) trimmed, call `elem` defnNodes ], cxExternal = sizeExternal sizes, cxConstPs = constPs, cxPopPairs = popPairs, cxPopCounts = popCounts }, defn)
            | (file, ns) <- files
            , let fileLeast = Map.findWithDefault Map.empty file least
                  fileNotNull = notNullAt nulls file
                  fileReturned = notNullReturned nulls file
            , (ctx, defn) <- concatMap (functionsIn env same lists held effects done) ns
            , let L pos _ _ = cxLoc ctx
                  defnNodes = subnodes defn
            ]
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
        analyse done (file, ctx0, defn) =
            let (ctx, cfg, stmts) = analysed ctx0 { cxDone = done } defn
            in (file, ctx, cfg, stmts, summaryOf ctx cfg stmts)
        analyseAll done names = [ (name, [ (k, analyse done def) | (k, def) <- Map.findWithDefault [] name byName ]) | name <- names ]
        summarised done as = foldl' (\acc (name, ds) -> Map.insert name (foldr1 eitherSummary [ su | (_, (_, _, _, _, su)) <- ds ]) acc) done as
        -- Extract and strictly force per-function diagnostics immediately when
        -- an SCC settles so CFGs and dataflow facts are not retained across
        -- the remaining SCCs.
        extractErrors (file, ctx, cfg, stmts, _)
            | not (Map.null (cxBound ctx)) || Set.member (cxName ctx) (sizeUnreached sizes) = []
            | otherwise =
                [ ErrorInfo (flLoc fl) [InFile file] (MayBeFreed (unscopeName (flWhat fl)) (cleanUse (flUse fl))) [] | fl <- failuresOf stmts ]
                ++ [ ErrorInfo loc [InFile file] (FreedOnList (unscopeName what) flag) [] | (loc, what, flag) <- nubOrd [ (loc, what, flag) | (_, _, evs) <- stmts, Unshown loc what flag <- evs ] ]
                ++ [ ErrorInfo loc [InFile file] (BreaksList (unscopeName what) list how) [] | (loc, what, list, how) <- nubOrd (cxBreaks ctx) ]
                ++ [ ErrorInfo loc [InFile file] (BreaksCount (unscopeName what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeName (cnMaker cn)) (unscopeName (cnReleaser cn)) how) []
                   | (loc, what, cn, how) <- nubOrdOn (\(loc, what, cn, how) -> (loc, what, cnCount cn, how)) (cxUncounted ctx) ]
                -- Verify that the final call of a counted-object releaser
                -- unconditionally frees the object regardless of return value.
                ++ [ ErrorInfo (getLexeme f) [InFile file] (BreaksCount (unscopeName what) (fst (cnCount cn) <> "." <> snd (cnCount cn)) (unscopeName (cnMaker cn)) (unscopeName (cnReleaser cn)) NotLetGo) []
                   | (f, i, what, cn) <- cxLetGo ctx
                   , not (any (\fr -> fsRoot fr == Param i && null (fsSteps fr) && not (fsUnlessNull fr) && fsSure fr) (calleeFrees ctx f)) ]
                ++ [ ErrorInfo (Just (cxLoc ctx)) [InFile file] (LeftFreed (unscopeName what) (unscopeName (cxName ctx))) []
                   | what <- nubOrd
                       [ what
                       | (facts, returned, _, _) <- snd (endsOf ctx cfg stmts)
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
        emitResults as =
            let go []               = []
                go ((_, ds) : rest) = goDefs ds (go rest)
                goDefs [] acc = acc
                goDefs ((k, res) : rest) acc = case forceErrs (extractErrors res) of
                    []   -> goDefs rest acc
                    errs -> let !acc' = goDefs rest acc in (k, errs) : acc'
            in go as
        -- Analyse SCCs in reverse topological order (callees before
        -- callers). Iterate mutually recursive SCCs until summaries
        -- converge (up to 6 rounds, plus a final pass with the last
        -- summaries if not converged).
        settle (!results, !done) = \case
            AcyclicSCC name ->
                let as = analyseAll done [name]
                    !done' = summarised done as
                    !es = emitResults as
                in (if null es then results else es : results, done')
            CyclicSCC names -> rounds (6 :: Int) names done results
        rounds n names done results =
            let as = analyseAll done names
                !done' = summarised done as
            in if all (\name -> Map.lookup name done == Map.lookup name done') names
               then let !es = emitResults as in (if null es then results else es : results, done')
               else if n <= 1 then
                   let !safe = foldl' (flip (Map.adjust widenSummary)) done' names
                       !es = emitResults (analyseAll safe names)
                   in (if null es then results else es : results, safe)
               else rounds (n - 1) names done' results
        widenSummary su = su
            { suGives = []
            , suWhole = []
            , suReturns = Nothing
            , suUnlinks = []
            , suSpared = []
            , suPopped = []
            , suWays = []
            }
        groups = stronglyConnComp [ (name, name, callsOf ds) | (name, ds) <- Map.toList byName ]
        fnErrors = concatMap snd (sortOn fst (concat (fst (foldl' settle ([], Map.empty) groups))))
    in [ ErrorInfo (getLexeme n) [InFile file] (BreaksList (unscopeStatic (showNodePlain n)) (flHolder fl <> "." <> flFirst fl) how) []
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
       ++ fnErrors

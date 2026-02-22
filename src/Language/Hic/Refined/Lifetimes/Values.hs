{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Find the places and pointers that an expression stands for.
module Language.Hic.Refined.Lifetimes.Values
    ( within
    , withinBase
    , pastIndex
    , anyPast
    , wildIndex
    , firstIndex
    , aligned
    , indexed
    , ledFrom
    , storedAt
    , targetType
    , placeType
    , stepType
    , derefType
    , oneObject
    , nullPointer
    , objectsOf
    , resultPath
    , resultPlace
    , isResultName
    , anyFrees
    , collapseFrees
    , newReturned
    , withinElement
    , wholeAt
    , defaultAt
    , valueAt
    , ownValueAt
    , heldBefore
    , single
    , startedIn
    , valueNow
    , wildPlaces
    , selfPlace
    , fieldAt
    , chainFieldAt
    , listLink
    , isAnyIndex
    , foundIndex
    , takenStep
    , isIndexStep
    , anyElement
    , pointee
    , isPointer
    , isPointerLike
    , shiftPointer
    , placePathOf
    , indexStep
    , offsetOf
    , elementAt
    , lvalues
    , placesOf
    , throughOf
    , cursorNames
    , passed
    , valueOf
    , retype
    , callTargets
    , returnsOf
    , AtCall (..)
    , atCall
    , holdersOf
    , rootObjects
    , callerIndices
    , indexIn
    , position
    , calleeName
    , baseName
    , specKey
    , boundArgOf
    , resolvedCallee
    , calleeFreesAt
    , keepsAll
    , unconverted
    , signatureOf
    , valueType
    , constantOf
    , apartSteps
    , eachElement
    , maySame
    , sameSteps
    , indirectCallees
    , outsideCallee
    , besideReturns
    , besideClient
    , structTypeOf
    , copiesOf
    , madeHere
    , resultIndex
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (foldM)
import           Data.Containers.ListUtils                (nubOrd, nubOrdOn)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.List                                (inits, isPrefixOf,
                                                           stripPrefix)
import qualified Data.List                                as List
import qualified Data.Map.Lazy                            as ML
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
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
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Refined.BufferSize          (Known (..))
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Signature (..),
                                                           envConstRange,
                                                           integerType,
                                                           isFloatType,
                                                           isIntegerType,
                                                           resolveType,
                                                           stripped, typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           keepsValue)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Chains              (Chain (..), isLink)
import           Language.Hic.Refined.Effects             (IndirectTargets (..),
                                                           OutsideCallback (..),
                                                           indirectTargets)
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.SameObjects         (Same (..),
                                                           smallerPath)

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

-- | Placeholder index of an element that an index variable moved on from.
pastIndex :: Text -> Step
pastIndex v = Index ("#past " <> v) True

-- | Name an element that an index moved on from by the wildcard index. Nothing
-- else is known of it now.
anyPast :: Place -> Place
anyPast (Place t s) = Place t (map (\st -> if isPastIndex st then wildIndex else st) s)

isPastIndex :: Step -> Bool
isPastIndex = \case
    Index v True -> "#past " `T.isPrefixOf` v
    _            -> False

wildIndex :: Step
wildIndex = Index "*" False

firstIndex :: Step
firstIndex = Index "0" False

-- | Give two step lists of one object an index in front if only one has it. We
-- take the object that a pointer points to as the first element there.
aligned :: [Step] -> [Step] -> ([Step], [Step])
aligned xs ys = case (indexed xs, indexed ys) of
    (True, False) -> (xs, firstIndex : ys)
    (False, True) -> (firstIndex : xs, ys)
    _             -> (xs, ys)

indexed :: [Step] -> Bool
indexed = any isIndexStep . take 1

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
-- canonicalises aliased paths via 'sameAtWith' with a visited-pair guard.
storedAt :: Ctx Text -> Target -> [Step] -> Int -> Target
storedAt = storedAtWith Set.empty

storedAtWith :: Set (Target, [Step]) -> Ctx Text -> Target -> [Step] -> Int -> Target
storedAtWith seen ctx t s k = case t of
    Stored Stored{} _ 0
        | k == 0, not (Map.null (cxSameEnds ctx))
        , Just sames@(_ : _) <- lastStep s >>= (`Map.lookup` cxSameEnds ctx)
        , Set.notMember (t, s) seen
        , Just o <- sameAtWith (Set.insert (t, s) seen) ctx t s sames -> o
    Within _ _ x -> Within ty (Just s) x
    _ | changed t || repeats -> Within ty (Just s) t
      | otherwise -> Stored t s k
  where
    lastStep []       = Nothing
    lastStep [x]      = Just x
    lastStep (_ : xs) = lastStep xs
    changed = \case
        Stored _ _ pos -> pos /= 0
        Older u        -> changed u
        _              -> False
    ty = fromMaybe "" (stepsType ctx t s >>= pointeeResolved)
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
sameAtWith :: Set (Target, [Step]) -> Ctx Text -> Target -> [Step] -> [Same] -> Maybe Target
sameAtWith seen ctx t0 s0 sames = listToMaybe
    [ List.foldl' (\o seg -> storedAtWith seen ctx o seg 0) u (segments (saShort sm))
    | (u@Stored{}, long) <- from t0 s0
    , sm <- sames
    , Path "" (saShort sm) `smallerPath` Path "" (saLong sm)
    , length (saLong sm) == length long
    , and (zipWith matchStep (saLong sm) long)
    , targetType ctx u == Just (saStruct sm)
    ]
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
    Frame v -> Map.lookup v (cxTypes ctx) >>= \t' ->
        if ctPointers t' == 0 && null (ctDims t') then Just (ctName t') else Nothing
    Stored t s _ -> case stepsType ctx t s >>= pointeeResolved of
        -- A byte or @void@ pointer variable cast to a single type in this
        -- function is treated as pointing to that type.
        Just "" | Frame v <- t, null s, Just c <- Map.lookup v (cxCasts ctx) -> Just c
        ty -> ty
    Made pos -> Map.lookup pos (cxMade ctx)
    Given pos root steps -> case nubOrd (mapMaybe (Map.lookup (root, steps)) (Map.findWithDefault [] pos (cxGiven ctx))) of
        [ty] -> Just ty
        _    -> Nothing
    Older t -> targetType ctx t
    Within ty _ _ -> Just ty

-- | Resolved 'CType' of a target object without round-tripping through the
-- @"*"@-prefixed 'Text' encoding used by 'targetType'.
targetCType :: Ctx Text -> Target -> Maybe CType
targetCType ctx = \case
    Frame v -> Map.lookup v (cxTypes ctx)
    Stored t s _ -> case stepsType ctx t s >>= pointeeCType of
        Just ty | ctPointers ty == 0 && ctName ty `elem` ["void", "char", "uint8_t", "int8_t"] ->
            case (t, s) of
                (Frame v, []) | Just c <- Map.lookup v (cxCasts ctx) -> Just (resolveType (cxEnv ctx) (CType c 0 []))
                _ -> Nothing
        ty -> ty
    Made pos -> Map.lookup pos (cxMade ctx) >>= fromTypeName
    Given pos root steps -> case nubOrd (mapMaybe (Map.lookup (root, steps)) (Map.findWithDefault [] pos (cxGiven ctx))) of
        [ty] -> fromTypeName ty
        _    -> Nothing
    Older t -> targetCType ctx t
    Within ty _ _ -> fromTypeName ty
  where
    env = cxEnv ctx
    fromTypeName "" = Nothing
    fromTypeName n =
        let (stars, name) = T.span (== '*') n
        in Just (resolveType env (CType name (T.length stars) []))
    pointeeCType t
        | ctPointers t >= 1 && null (ctDims t) = Just t { ctPointers = ctPointers t - 1 }
        | otherwise = Nothing

-- | Compute the resolved C type of @(t, steps)@ without allocating a 'Place'.
-- When @t@ is untyped (e.g. an opaque @void *@ vtable object) and @steps@
-- begins with a field name owned by a unique struct in the program, recover
-- that field's type soundly.
stepsType :: Ctx Text -> Target -> [Step] -> Maybe CType
stepsType ctx t steps = case targetCType ctx t of
    Just ty -> foldM (stepType (cxEnv ctx)) ty steps
    Nothing -> case steps of
        Field f : rest -> Map.lookup f (cxUniqueFields ctx) >>= \(_, ty) -> foldM (stepType (cxEnv ctx)) ty rest
        _              -> Nothing

-- | Compute the C type of a 'Place' from the enclosing object type and access
-- steps.
placeType :: Ctx Text -> Place -> Maybe CType
placeType ctx (Place t steps) = stepsType ctx t steps

-- | Advance a C type by one non-dereference step (a struct field or array
-- element). Returns 'Nothing' for 'Deref' or field access on a pointer type.
stepType :: Env -> CType -> Step -> Maybe CType
stepType env ty = \case
    Field f | ctPointers ty == 0 -> Map.lookup (ctName ty) (envStructs env) >>= Map.lookup f
    Field _ -> Nothing
    Deref -> Nothing
    _ | not (null (ctDims ty)) -> Just ty { ctDims = drop 1 (ctDims ty) }
      -- Index a heap-allocated array; the object type is the element type.
      | otherwise -> Just ty

-- | Strip one level of pointer indirection from an already-resolved 'CType'.
derefType :: Env -> CType -> Maybe CType
derefType _ ty
    | not (null (ctDims ty)) = Just ty { ctDims = drop 1 (ctDims ty) }
    | ctPointers ty > 0      = Just ty { ctPointers = ctPointers ty - 1 }
    | otherwise              = Nothing

-- | Check whether a target names a single concrete object (not 'Older',
-- 'Within', or wildcard-indexed @*@). Freeing a concrete target frees the
-- entire represented object.
oneObject :: Target -> Bool
oneObject = \case
    Frame _      -> True
    Made _       -> True
    Given _ _ s  -> not (any isAnyIndex s)
    Stored t s _ -> not (any isAnyIndex s) && oneObject t
    Older _      -> False
    Within{}     -> False

nullPointer :: Pointer
nullPointer = mempty { ptNull = True }

objectsOf :: Pointer -> Set Target
objectsOf = Set.map placeObject . ptTargets

-- | Synthetic path representing the return value of the call at the given
-- source position.
resultPath :: Int -> Path
resultPath pos = Path ("@" <> T.pack (show pos)) []

-- | Place for the pointer that a call returned. We only need it until the next
-- statement.
resultPlace :: Int -> Place
resultPlace pos = Place (Frame (pathRoot (resultPath pos))) []

isResultName :: Text -> Bool
isResultName = T.isPrefixOf "@"

-- | Merge the frees of functions if only one of them is called. An entry is only
-- 'fsSure' or 'fsLeft' if it is for all functions. We drop the entries that a
-- broader @fsAlong@ prefix covers.
anyFrees :: [[Frees]] -> [Frees]
anyFrees = \case
    [] -> []
    fs -> collapseFrees (Map.elems (foldr1 either' (map byPlace fs)))
  where
    either' = Merge.merge (Merge.mapMissing (const onlyOne)) (Merge.mapMissing (const onlyOne)) (Merge.zipWithMatched (const both))
    byPlace frs = Map.fromListWith both [ ((fsRoot fr, fsSteps fr, fsType fr, fsUnlessNull fr, fsAlong fr, fsLast fr), fr) | fr <- frs ]
    both x y = x { fsSure = fsSure x && fsSure y, fsLeft = fsLeft x && fsLeft y }
    onlyOne fr = fr { fsSure = False, fsLeft = False }

-- | Drop 'Frees' entries covered by a broader @fsAlong = True@ prefix with the
-- same root, 'fsUnlessNull', compatible type, and matching 'fsLast' (if set).
-- Keeps exact paths unless the prefix has no 'fsLast' and is strictly shorter.
collapseFrees :: [Frees] -> [Frees]
collapseFrees frs = case broad of
    []              -> unique
    _ : _ : _ : _ : _ ->
        let broadMap = Map.fromListWith (++) [ ((fsRoot b, fsUnlessNull b, fsSteps b), [b]) | b <- broad ]
            covered x =
                let lx = lastOfFree x
                in any (\pre -> any (covers x lx) (Map.findWithDefault [] (fsRoot x, fsUnlessNull x, pre) broadMap)) (inits (fsSteps x))
        in filter (not . covered) unique
    _               -> filter (\x -> let lx = lastOfFree x in not (any (\b -> fsRoot b == fsRoot x && fsUnlessNull b == fsUnlessNull x && fsSteps b `isPrefixOf` fsSteps x && covers x lx b) broad)) unique
  where
    unique = nubOrd frs
    broad = filter fsAlong unique
    covers x lx b = b /= x
        && (fsType b == "" || fsType b == fsType x)
        && (isNothing (fsLast b) || fsLast b == lx)
        -- A truncated entry doesn't cover the object at its own path. One with
        -- known last steps doesn't cover an exact path, which tells callers more.
        && (fsAlong x || isNothing (fsLast b) && fsSteps b /= fsSteps x)
    lastOfFree x = if fsAlong x then fsLast x else lastSteps (fsSteps x)
    -- Steps after the last pointer that was followed to get to the holder.
    lastSteps = Just . reverse . takeWhile (/= Deref) . reverse

-- | Return summary for a function that returns the start of new memory.
newReturned :: Returns
newReturned = mempty { rsNew = Set.singleton [] }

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
    | pmNull (fWhole facts) = Set.singleton 0
    | otherwise = case Map.foldlWithKey' pick Nothing (pmInObject t (fWhole facts)) of
        Just (_, ks) -> ks
        Nothing      -> Set.singleton 0
  where
    pick best sk ks
        | withinElement s' s =
            let !len = length s'
            in case best of
                Just (bestLen, _) | bestLen >= len -> best
                _                                  -> Just (len, ks)
        | otherwise = best
      where
        s' = stepKeySteps sk

-- | Default value of a place not in 'fPoints': empty for uninitialised locals;
-- copied from source objects for unwritten
-- places in a reallocation; otherwise the 'storedAt' target for each 'wholeAt'
-- version. Also adds dangling marks from 'fLeftAlong' and, for aliased
-- objects freed elsewhere, 'fFreed'.
defaultAt :: Ctx Text -> Facts -> Place -> Pointer
defaultAt _ Unreached _ = pointingTo Set.empty
defaultAt ctx facts pl@(Place t s)
    | Map.member t (fCopied facts), Set.member 0 (wholeAt facts pl) =
        withAlong (startOf t <> mconcat [ fromMaybe (startOf o) (pmLookup (Place o s) (fPoints facts)) <> each o | o <- Set.toList (copiesOf facts t) ])
    | otherwise = withAlong (gone (startOf t))
  where
    withAlong pt
        | Map.null (fLeftAlong facts) = pt
        | otherwise = pt { ptDangling = ptDangling pt <> Set.fromList [ d | u <- ledFrom t, Just d <- [Map.lookup u (fLeftAlong facts)] ] }
    -- The object may be one that another place holds ('sameAtWith'). If it was
    -- freed there, only the places that the function names have a mark.
    gone pt
        | Map.null (fFreed facts) || Map.null (cxSameEnds ctx) = pt
        | otherwise = pt { ptDangling = ptDangling pt <> Set.fromList [ d | o <- Set.toList (objectsOf pt), elsewhere o, Just d <- [Map.lookup o (fFreed facts)] ] }
    elsewhere = \case
        Stored h s' _ -> h /= t || s' /= s
        _             -> False
    -- Entry-time targets for an object, excluding uninitialised locals and
    -- reallocated copies.
    startOf o = pointingTo $ Set.fromList
        [ Place (storedAt ctx o s k) []
        | k <- Set.toList (wholeAt facts (Place o s))
        , k /= 0 || (not (own o) && Map.notMember o (fCopied facts))
        ]
    each o =
        let obj = pmInObject o (fPoints facts)
        in if Map.null obj then mempty
           else mconcat [ pt | w <- wildPlaces (Place o s), Just pt <- [Map.lookup (placeStepKey w) obj] ]
    own = \case
        Frame v -> Set.member v (cxLocals ctx) || isResultName v
        _       -> False

-- | The struct and field that a place or its array is in.
fieldAt :: Ctx Text -> Place -> Maybe (Text, Text)
fieldAt ctx (Place t steps) = case dropWhile isIndexStep (reverse steps) of
    Field f : pre -> (\st -> (st, f)) <$> if null pre then targetType ctx t else ctName <$> stepsType ctx t (reverse pre)
    _             -> Nothing

-- | Like 'fieldAt', but also recovers a struct field when the enclosing
-- object was reached through an opaque @void *@ vtable pointer and a
-- preceding step is a field owned by a unique struct in the program.
chainFieldAt :: Ctx Text -> Place -> Maybe (Text, Text)
chainFieldAt ctx pl@(Place t steps) = fieldAt ctx pl <|> case dropWhile isIndexStep (reverse steps) of
    Field f : pre -> (\st -> (st, f)) <$> if null pre then targetTypeViaUnique t else ctName <$> stepsTypeViaUnique t (reverse pre)
    _             -> Nothing
  where
    targetTypeViaUnique = \case
        Stored u s _ -> stepsTypeViaUnique u s >>= \ty ->
            if ctPointers ty == 1 && null (ctDims ty) then Just (ctName ty) else Nothing
        Older u -> targetTypeViaUnique u
        _       -> Nothing
    stepsTypeViaUnique u ss = case targetCType ctx u <|> (targetTypeViaUnique u >>= \n -> Just (resolveType (cxEnv ctx) (CType n 0 []))) of
        Just ty -> foldM (stepType (cxEnv ctx)) ty ss
        Nothing -> case ss of
            Field f' : rest -> Map.lookup f' (cxUniqueFields ctx) >>= \(_, ty) -> foldM (stepType (cxEnv ctx)) ty rest
            _               -> Nothing

-- | Check whether a place is a link of a list, or points to one of its ends. After
-- each function they are in order ('Chain').
listLink :: Ctx Text -> Place -> Bool
listLink ctx pl@(Place _ steps)
    | null (cxChains ctx) = False
    | otherwise = case dropWhile isIndexStep (reverse steps) of
        Field f : _ | any (hasLinkField f) (cxChains ctx) ->
            maybe False (\field -> any (`isLink` field) (cxChains ctx)) (fieldAt ctx pl)
        _ -> False
  where
    hasLinkField f ch = f == chNext ch
        || any ((== f) . snd) (chFirsts ch)
        || any ((== f) . snd) (Map.keys (chLasts ch))

-- | Value of a place right now: its own entry (or 'defaultAt'), wildcard (@*@)
-- targets and dangling marks, written 'maySame' slots not shown distinct (for
-- unwritten or @*@ slots), and older values from 'heldBefore' if 'fMoved'
-- isn't empty.
valueAt :: Ctx Text -> Facts -> Place -> Pointer
valueAt ctx facts = valueBeside ctx facts Set.empty

-- | Like 'valueAt', without merging other 'maySame' slots, so writes, marks,
-- and 'freeing' don't copy another slot's value into 'fPoints'.
ownValueAt :: Ctx Text -> Facts -> Place -> Pointer
ownValueAt ctx facts pl@(Place t _) = case facts of
    Facts{} | selfPlace ctx pl -> pointingTo (Set.singleton (Place t []))
    Facts{} ->
        let obj = pmInObject t (fPoints facts)
            own = Map.lookup (placeStepKey pl) obj
            value = fromMaybe (defaultAt ctx facts pl) own
        in if Map.null obj then value
           else case [ pt | w <- wildPlaces pl, w /= pl, Just pt <- [Map.lookup (placeStepKey w) obj] ] of
               [] -> value
               each ->
                   let left = foldMap ptDangling each
                       others = if isNothing own then foldMap ptTargets each else Set.empty
                   in value { ptTargets = ptTargets value <> others, ptDangling = ptDangling value <> left }
    Unreached -> pointingTo Set.empty

-- | Like 'valueAt', excluding dangling marks for objects in @behind@ (freed
-- behind an advancing cursor).
valueBeside :: Ctx Text -> Facts -> Set Target -> Place -> Pointer
valueBeside ctx facts behind pl = case facts of
    Facts{} | not (pmNull (fMoved facts)), not (selfPlace ctx pl) -> valueNow ctx facts behind pl <> heldBefore facts pl
    _ -> valueNow ctx facts behind pl

-- | Get the older values that an element may still hold after an index changed.
-- We only count objects that other elements may hold as well. Each element
-- starts with a separate object, and a callee that makes new objects makes one
-- for each element. We only know whether an object was freed since then if it
-- is a 'single' one.
heldBefore :: Facts -> Place -> Pointer
heldBefore Unreached _ = mempty
heldBefore facts pl@(Place t s) = mconcat
    [ pt { ptTargets = ts, ptDangling = Set.filter (any (`Set.member` Set.map placeObject ts) . dgFreed) (ptDangling pt) <> Set.fromList [ d | Place o _ <- Set.toList ts, single pt o, Just d <- [Map.lookup o (fFreed facts)] ], ptAhead = Set.empty }
    | pmNotMember pl (fPoints facts) || any isAnyIndex s
    , (sk, pt) <- Map.toList (pmInObject t (fMoved facts))
    , let s' = stepKeySteps sk
    , maySame s' s, not (passedOn s')
    , let ts = Set.filter (shared . placeObject) (ptTargets pt)
    , not (Set.null ts)
    ]
  where
    -- For all elements at once, memory made here only matters if a variable still
    -- points to it.
    shared o = oneObject o && not (given o) && not (startedIn pl o) && (not (any isAnyIndex s) || not (madeHere o) || inVariable o)
    inVariable o = or [ Set.member o (objectsOf pt) | (Frame v, obj) <- Map.toList (pmByObject (fPoints facts)), not (isResultName v), Frame v /= t, pt <- Map.elems obj ]
    given = \case
        Given{}       -> True
        Stored t' _ _ -> given t'
        _             -> False
    -- An index that only moves on isn't the same again.
    passedOn s' = let (old, now) = aligned s' s in or [ st == pastIndex v | (st, Index v True) <- zip old now ]

-- | Check whether a target of a pointer is one object that every element with
-- the pointer may hold. If there are older objects with the same name, the same
-- call made a separate one for each element.
single :: Pointer -> Target -> Bool
single pt o = oneObject o && Set.notMember (Older o) (objectsOf pt)

-- | Check whether a target is what a place or another element like it held at
-- some point without a known store.
startedIn :: Place -> Target -> Bool
startedIn pl@(Place t s) = \case
    Stored h s' _ -> h == t && sameSteps (map anyElement s) s'
    Older u       -> startedIn pl u
    _             -> False

-- | Like 'valueBeside' but ignores the values from before an index changed.
valueNow :: Ctx Text -> Facts -> Set Target -> Place -> Pointer
valueNow ctx facts behind pl@(Place t s) = case facts of
    Facts{} | selfPlace ctx pl -> pointingTo (Set.singleton (Place t []))
    Facts{} ->
        let obj = pmInObject t (fPoints facts)
            own = Map.lookup (placeStepKey pl) obj
            value = fromMaybe (defaultAt ctx facts pl) own
            combined
                | Map.null obj = value
                | otherwise =
                    let wilds = wildPlaces pl
                        each = [ pt | w <- wilds, w /= pl, Just pt <- [Map.lookup (placeStepKey w) obj] ]
                        aliased
                            | isNothing own || any isAnyIndex s, not (null wilds) =
                                [ pt'
                                | (sk, pt') <- Map.toList obj
                                , let s' = stepKeySteps sk
                                , s' /= s, not (any isAnyIndex s'), maySame s' s
                                , not (apartSteps ctx facts s' s)
                                ]
                            | otherwise = []
                    in case (each, aliased) of
                        ([], []) -> value
                        _ ->
                            let left = foldMap ptDangling each <> foldMap ptDangling aliased
                                -- An unwritten concrete element inherits
                                -- targets from the wildcard-index entry and any
                                -- written @maySame@ sibling slot.
                                others = (if isNothing own then foldMap ptTargets each else Set.empty) <> foldMap ptTargets aliased
                            in value { ptTargets = ptTargets value <> others, ptDangling = ptDangling value <> left }
        in if Set.null behind || Set.null (ptDangling combined)
           then combined
           else combined { ptDangling = Set.filter ahead (ptDangling combined) }
    Unreached -> pointingTo Set.empty
  where
    -- A pointer read ahead of a cursor cannot point to objects freed behind
    -- it.
    ahead d = maybe True (`Set.notMember` behind) (dgFreed d)

-- | Get the places at the wildcard index that hold what is known of every
-- element, if a place may be in one. In memory, the first one has no index.
wildPlaces :: Place -> [Place]
wildPlaces (Place t s) = map (Place t) ([ wild | any isIndexStep s ] ++ [ wildIndex : wild | not (indexed s), not (isFrame t) ])
  where
    wild = map anyElement s
    isFrame = \case
        Frame _ -> True
        _       -> False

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

isAnyIndex :: Step -> Bool
isAnyIndex = (== Index "*" False)

-- | Index of the element that the call at the given position returned a pointer to.
-- It isn't known, but it's one index until the call is made again.
foundIndex :: Int -> Text
foundIndex pos = "#at" <> T.pack (show pos)

-- | Index of an element that the call at the given position took an object from.
takenStep :: Int -> Step
takenStep pos = Index ("#take" <> T.pack (show pos)) True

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

-- | Pointee type name of a pointer type, or 'Nothing' for non-pointers and
-- arrays. Returns @Just ""@ for byte/@void@ pointers (which may alias any
-- type), and prefixes remaining indirection levels with @"*"@ for pointers
-- to pointers.
pointee :: Env -> CType -> Maybe Text
pointee env = pointeeResolved . resolveType env

-- | Like 'pointee', for a 'CType' already resolved through 'resolveType'.
pointeeResolved :: CType -> Maybe Text
pointeeResolved t
    | ctPointers t < 1 || not (null (ctDims t)) = Nothing
    | ctPointers t == 1 = Just (if ctName t `elem` ["void", "char", "uint8_t", "int8_t"] then "" else ctName t)
    | otherwise = Just (T.replicate (ctPointers t - 1) "*" <> ctName t)

isPointer :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isPointer ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> ctPointers t > 0 && null (ctDims t)
    Nothing -> False

isPointerLike :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isPointerLike ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> ctPointers t > 0 || not (null (ctDims t))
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

-- | Get the path of a place for naming elements ('readPathOf' names only what
-- the size check knows, too). Elements at an index that has no name get the
-- wildcard index.
placePathOf :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe Path
placePathOf env types = go []
  where
    go acc (Fix node) = case node of
        VarExpr (L _ _ v)         -> Just (Path v acc)
        ParenExpr x               -> go acc x
        PointerAccess x (L _ _ f) -> go (Deref : Field f : acc) x
        MemberAccess x (L _ _ f)  -> go (Field f : acc) x
        UnaryExpr C.UopDeref x    -> case unparen x of
            Fix (BinaryExpr a C.BopPlus b)
                | pointer a, not (pointer b) -> go (indexStep env b : acc) a
                | pointer b, not (pointer a) -> go (indexStep env a : acc) b
            _ -> go (Deref : acc) x
        ArrayAccess x i           -> go (indexStep env i : acc) x
        _                         -> Nothing
    pointer x = maybe False (\t -> ctPointers t > 0 || not (null (ctDims t))) (typeOfExpr env types x)

unparen :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unparen = \case
    Fix (ParenExpr x) -> unparen x
    x                 -> x

-- | Name the element at an index: a constant by its value, and a variable or
-- place with a constant added to it ('offsetStep') by both.
indexStep :: Env -> C.Node (Lexeme Text) -> Step
indexStep env i
    | Just k <- constantOf env i = Index (T.pack (show k)) False
    | otherwise = case unparen i of
        Fix (BinaryExpr a C.BopPlus b)
            | Just k <- constantOf env b -> offset k a
            | Just k <- constantOf env a -> offset k b
        Fix (BinaryExpr a C.BopMinus b)
            | Just k <- constantOf env b -> offset (negate k) a
        x -> maybe wildIndex named (readPathOf x)
  where
    offset 0 x = indexStep env x
    offset k x = maybe wildIndex (\(Path v steps) -> IndexAt (Path v (steps ++ [offsetStep k]))) (readPathOf x)
    named = \case
        Path v [] -> Index v True
        q         -> IndexAt q

-- | The last step of an index path that has a constant added to it.
offsetStep :: Integer -> Step
offsetStep k = Index ("+" <> T.pack (show k)) False

-- | Split an index into its variable or place and the constant added to it.
offsetOf :: Step -> Maybe (Path, Integer)
offsetOf = \case
    Index v True -> Just (Path v [], 0)
    IndexAt q@(Path v steps) -> Just $ case reverse steps of
        Index c False : rest | Just k <- T.stripPrefix "+" c, Right (n, _) <- TR.signed TR.decimal k -> (Path v (reverse rest), n)
        _ -> (q, 0)
    _ -> Nothing

-- | Get the element at an index from the one a pointer points to. The first one
-- is the place itself, unless that's a whole array. The elements of memory without a
-- type (e.g. bytes) are no arrays.
elementAt :: Ctx Text -> Place -> Step -> Place
elementAt ctx pl = elementAtWith (placeType ctx pl) pl

elementAtWith :: Maybe CType -> Place -> Step -> Place
elementAtWith mTy pl@(Place o off) st = case reverse off of
    ix : rest | isIndexStep ix, maybe True (null . ctDims) mTy -> Place o (reverse rest ++ [added ix])
    _ | zero st, maybe (null off) (null . ctDims) mTy -> pl
      | otherwise -> Place o (off ++ [st])
  where
    zero = (== firstIndex)
    added ix
        | zero st   = ix
        | zero ix   = st
        | otherwise = wildIndex

-- | Get the place that dereferencing a pointer gives. A pointer to an array
-- points to its first element.
firstOf :: Ctx Text -> Place -> Place
firstOf ctx pl = case placeType ctx pl of
    Just ty -> elementAtWith (Just ty) pl firstIndex
    Nothing -> pl

-- | Get the places that an lvalue may denote, also if it has no path (e.g.
-- @((T *)p)->f@).
lvalues :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [(Place, Maybe CType)]
lvalues ctx facts e@(Fix node) = case placePathOf (cxEnv ctx) (cxTypes ctx) e of
    Just p  -> placesOf ctx facts p
    Nothing -> nubOrdOn fst [ (pl, ty) | pl <- places ]
  where
    ty = typeOfExpr (cxEnv ctx) (cxTypes ctx) e
    targets = Set.toList . ptTargets . valueOf ctx facts
    places = case node of
        ParenExpr x               -> map fst (lvalues ctx facts x)
        UnaryExpr C.UopDeref x    -> map (firstOf ctx) (targets x)
        ArrayAccess a i           -> [ elementAt ctx pl (indexStep (cxEnv ctx) i) | pl <- targets a ]
        PointerAccess x (L _ _ f) -> [ Place o (off ++ [Field f]) | Place o off <- map (firstOf ctx) (targets x) ]
        MemberAccess x (L _ _ f)  -> [ Place o (off ++ [Field f]) | (Place o off, _) <- lvalues ctx facts x ]
        TernaryExpr _ a b         -> map fst (lvalues ctx facts a ++ lvalues ctx facts b)
        FunctionCall{} | Facts{} <- facts, Set.member (position e) (fResults facts), isJust (structTypeOf ctx e) -> [resultPlace (position e)]
        _                         -> []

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
walkSteps ctx facts = List.foldl' (flip (stepPlaces ctx facts))

stepPlaces :: Ctx Text -> Facts -> Step -> [(Place, Maybe CType)] -> [(Place, Maybe CType)]
stepPlaces ctx facts s0 = nubOrdOn fst . concatMap (next s0)
  where
    env = cxEnv ctx
    next s (pl@(Place t off), ty) = case s of
        Field f -> [(Place t (off ++ [Field f]), ty >>= \ty' -> stepType env ty' s)]
        _ | maybe False (not . null . ctDims) ty -> [(Place t (off ++ [element s]), ty >>= \ty' -> stepType env ty' (element s))]
        Deref -> let ty' = ty >>= derefType env in [ (firstOf ctx q, ty') | q <- pointsTo pl ]
        _ -> let ty' = ty >>= derefType env in [ (elementAt ctx q s, ty') | q <- pointsTo pl ]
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
    behind = case facts of
        Facts { fBehind = b } | not (Map.null b) -> Set.unions [ Map.findWithDefault Set.empty n b | n <- Set.toList keys ]
        _ -> Set.empty
    value (pl, ty)
        | maybe False (not . null . ctDims) ty = pointingTo (Set.singleton pl)
        -- A self-referential field is not ahead of the pointer to its
        -- enclosing object, since freeing through that pointer frees the
        -- object itself.
        | selfPlace ctx pl = valueBeside ctx facts behind pl
        | otherwise = let v = valueBeside ctx facts (if Set.null behind || not (apart pl) then Set.empty else behind) pl in v { ptAhead = ptAhead v <> names }
    -- Check whether @pl@ cannot alias objects freed behind the cursor (true
    -- for singly-owned list links in 'cxLinks' and single-owner fields in
    -- 'cxOnce').
    apart pl@(Place o st) = case reverse st of
        Field f : pre -> case (if null pre then targetType ctx o else ctName <$> stepsType ctx o (reverse pre)) of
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

-- | All cursor names aliasing @p@: for a bare variable, the variable itself
-- plus all current copies in 'fSame'; otherwise its formatted path name.
cursorNames :: Facts -> Path -> Set Text
cursorNames facts p
    | null (pathSteps p), Facts{} <- facts = Set.insert (pathRoot p) (Map.findWithDefault Set.empty (pathRoot p) (fSame facts))
    | otherwise = Set.singleton (pathName p)

-- | Prefix a path key with @"~"@ to record objects freed behind that path
-- after its base cursor advanced past them.
passed :: Text -> Text
passed = ("~" <>)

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
    LiteralExpr{} -> nullPointer
    UnaryExpr C.UopAddress x -> addressOf ctx facts x
    BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] -> case (isPointerLike ctx a, isPointerLike ctx b) of
        (True, False)                   -> offset op a b
        (False, True) | op == C.BopPlus -> offset op b a
        _                               -> pointingTo Set.empty
    TernaryExpr _ a b -> valueOf ctx facts a <> valueOf ctx facts b
    AssignExpr _ C.AopEq rhs -> valueOf ctx facts rhs
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr], isPointer ctx x -> shiftPointer (valueOf ctx facts x) Nothing
    _ | number -> pointingTo Set.empty
    FunctionCall f args -> let called = ctx { cxCalled = Just (position e) } in fromMaybe (pointingTo (callTargets called (atCall called facts args) e f)) (pmLookup (resultPlace (position e)) (fPoints facts))
    _ | Just p <- placePathOf (cxEnv ctx) (cxTypes ctx) e -> pathValue ctx facts p
    _ -> foldMap placeValue (lvalues ctx facts e)
  where
    placeValue (pl, ty)
        | maybe False (not . null . ctDims) ty = pointingTo (Set.singleton pl)
        | otherwise = valueAt ctx facts pl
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
addressOf ctx facts = pointingTo . Set.fromList . map fst . lvalues ctx facts

-- | Places a call may return: new memory ('Made'), targets from its 'Returns'
-- summary (and 'besideReturns' if it may also hit a client callback), or for
-- unsummarised calls 'Within' each pointer argument. With no pointer
-- arguments, uses @Within ty Nothing (Frame "")@.
callTargets :: Ctx Text -> AtCall -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Set Place
callTargets ctx at e f = maybe (foldMap known (besideReturns ctx f) <> unknown) known (returnsOf ctx f args)
  where
    facts = atFacts at
    args = atArgs at
    known (Returns new places _ reached globals taken) = Set.unions (
        [ Set.map (\(g, steps) -> Place (Frame g) (callerIndices ctx args steps)) globals ] ++
        [ Set.map (Place (Made (position e)) . foundAt . callerIndices ctx args) new ] ++
        [ Set.map ((`Place` callerIndices ctx args off) . placeObject) (ptTargets (takenFrom pl)) | (root, steps, off) <- Set.toList taken, pl <- holdersOf at root steps ] ++
        [ Set.map (`Place` foundAt (callerIndices ctx args off)) (rootObjects at root steps) | (root, steps, off) <- Set.toList places ] ++
        [ Set.map (\t -> Place (Within ty (callerIndices ctx args <$> st) (withinBase t)) []) (rootObjects at root steps) | (root, steps, st) <- Set.toList reached ])
    unknown = case [ Place (within ty t) [] | a <- args, isPointerLike ctx a, t <- Set.toList (objectsOf (valueOf ctx facts a)) ] of
        [] -> Set.singleton (Place (Within ty Nothing (Frame "")) [])
        ts -> Set.fromList ts
    foundAt off = case filter isAnyIndex off of
        [_] -> map (\st -> if isAnyIndex st then Index (foundIndex (position e)) True else st) off
        _   -> off
    -- Name an object taken from an element with an unknown index by the call, so
    -- it isn't in any element.
    takenFrom pl@(Place h s)
        | any isAnyIndex s, Facts { fPoints = pts } <- facts =
            fromMaybe mempty (pmLookup pl pts) <> aliased pts <> defaultAt ctx facts (Place h (map (\st -> if isAnyIndex st then takenStep (position e) else st) s))
        | any isAnyIndex s = mempty
        | otherwise = valueAt ctx facts pl
      where
        aliased pts = mconcat [ pt | q <- eachElement facts pl, q /= pl, Just pt <- [pmLookup q pts] ]
    ty = fromMaybe "" (resultType >>= pointee (cxEnv ctx))
    resultType = valueType ctx e

-- | Known 'Returns' summary for a callee: reallocation (from conditionally
-- freed args or 'envReallocs'), fresh allocator ('envFreshAllocs' or
-- 'builtinCreates'), 'cxDone', or all 'indirectCallees' if there's no client
-- callback.
returnsOf :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Returns
returnsOf ctx f args
    | not (null reallocated) = Just newReturned { rsCopies = Set.fromList reallocated }
    | otherwise = case resolvedCallee ctx f args of
        Just name
            | Map.member name (envFreshAllocs (cxEnv ctx)) || Set.member name builtinCreates -> Just newReturned
            | Just k <- Map.lookup name (envReallocs (cxEnv ctx)) -> Just newReturned { rsCopies = Set.singleton (Param k, []) }
            | otherwise -> Map.lookup name (cxDone ctx) >>= suReturns
        Nothing -> case indirectCallees ctx f of
            gs@(_ : _) | isNothing (outsideCallee ctx f) -> foldr1 (<>) <$> traverse (\g -> Map.lookup g (cxDone ctx) >>= suReturns) gs
            _ -> Nothing
  where
    -- Arguments conditionally freed on non-null return are copied into the
    -- new allocation.
    reallocated = [ (fsRoot fr, fsSteps fr) | fr <- calleeFreesAt ctx f args, fsUnlessNull fr, not (fsAlong fr) ]

-- | Facts and arguments of a call. We also have the places that the callee can
-- reach.
data AtCall = AtCall
    { atFacts :: Facts
    , atArgs  :: [C.Node (Lexeme Text)]
    , atRoot  :: Root -> Reach
    }

-- | The callee reaches these places in the caller with some steps.
data Reach = Reach
    { rcPlaces  :: ~[(Place, Maybe CType)]
      -- ^ This is empty if there are no steps after a parameter.
    , rcObjects :: ~(Set Target)
      -- ^ The places point to these objects.
    , rcOn      :: Step -> Reach
    }

-- | Find the places of a call. Many entries of a summary start with the same
-- steps. We only follow the steps in 'cxSteps' once. Uses lazy 'ML.mapWithKey'
-- so unvisited branches of 'cxSteps' do not allocate 'Reach' nodes.
atCall :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> AtCall
atCall ctx facts args = AtCall facts args (\root -> fromMaybe (start root mempty) (Map.lookup root known))
  where
    known = ML.mapWithKey start (fromMaybe Map.empty (cxCalled ctx >>= (`Map.lookup` cxSteps ctx)))
    start root next = case root of
        Param k | Just arg <- lookup k (zip [0 ..] args) ->
            let val = valueOf ctx facts arg
                ty = typeOfExpr (cxEnv ctx) (cxTypes ctx) arg >>= derefType (cxEnv ctx)
                targets = Set.toList (ptTargets val)
                -- A field is in the argument itself. All other steps go through
                -- a pointer.
                fromArg s = case s of
                    Field _ -> stepPlaces ctx facts s (lvalues ctx facts arg)
                    Deref   -> [ (firstOf ctx pl, ty) | pl <- targets ]
                    _       -> [ (elementAt ctx pl s, ty) | pl <- targets ]
            in reach [] (objectsOf val) (fromArg . callerIndex ctx args) next
        Global g -> reached (placesOf ctx facts (Path g [])) next
        _ -> reach [] Set.empty (const []) next
    reached places = reach places
        (Set.unions [ objectsOf (valueAt ctx facts pl) | (pl, _) <- places ])
        (\s -> stepPlaces ctx facts (callerIndex ctx args s) places)
    reach places objects further (Steps next) = Reach places objects (\s -> fromMaybe (reached (further s) mempty) (Map.lookup s ahead))
      where
        ahead = ML.mapWithKey (reached . further) next

reachOf :: AtCall -> Root -> [Step] -> Reach
reachOf at root = List.foldl' rcOn (atRoot at root)

-- | Resolve a callee's @(Root, [Step])@ to caller 'Place's.
holdersOf :: AtCall -> Root -> [Step] -> [Place]
holdersOf at root steps = map fst (rcPlaces (reachOf at root steps))

-- | Find the objects that the 'holdersOf' places point to. If @steps@ is empty,
-- the parameter points to them.
rootObjects :: AtCall -> Root -> [Step] -> Set Target
rootObjects at root steps = rcObjects (reachOf at root steps)

-- | Instantiate callee index placeholders (@"#k"@ for parameters, @"#ret"@
-- for the returned index) with the caller's argument variables, constants,
-- result local, or wildcard @"*"@.
callerIndices :: Ctx Text -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
callerIndices ctx args = map (callerIndex ctx args)

callerIndex :: Ctx Text -> [C.Node (Lexeme Text)] -> Step -> Step
callerIndex ctx args = indexIn ctx args . atResult
  where
    -- Map @"#ret"@ to the single-assignment local storing this call result.
    atResult st
        | st == resultIndex = maybe (Index "*" False) (`Index` True) (cxCalled ctx >>= (`lookup` cxResults ctx))
        | otherwise = st

indexIn :: Ctx Text -> [C.Node (Lexeme Text)] -> Step -> Step
indexIn ctx args = \case
    st | st == resultIndex -> Index "*" False
    Index n False | Just k <- paramIndex n -> case unconverted (cxEnv ctx) (cxTypes ctx) <$> lookup k (zip [0 ..] args) of
        Just (Fix (VarExpr (L _ _ v))) | Map.member v (cxTypes ctx) -> Index v True
        Just arg | Just c <- constantOf (cxEnv ctx) arg     -> Index (T.pack (show c)) False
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

-- | Like 'calleeFrees', resolving callback-specialised callees using @args@.
calleeFreesAt :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Frees]
calleeFreesAt ctx f args = case resolvedCallee ctx f args of
    Just name -> frees name
    Nothing -> case typeOfExpr (cxEnv ctx) (cxTypes ctx) f >>= (`Map.lookup` builtinFrees) . ctName . resolveType (cxEnv ctx) of
        Just frs -> frs
        Nothing -> case indirectCallees ctx f of
            [g] -> frees g
            gs  -> anyFrees (map frees gs)
  where
    frees k = maybe (Map.findWithDefault [] k builtinFrees) suFrees (Map.lookup k (cxDone ctx))

-- | Check whether a conversion keeps every value of the first type.
keepsAll :: Env -> Maybe CType -> Maybe CType -> Bool
keepsAll env from to
    | any number to || any number from = maybe False (\t -> keepsValue (Just t) (integerType env =<< to) (itCanHold t)) (integerType env =<< from)
    | otherwise = True
  where
    number t = isIntegerType env t || isFloatType env t

-- | Strip parentheses, and casts that can't change the value.
unconverted :: Env -> Map Text CType -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unconverted env types e = case unFix e of
    ParenExpr x -> unconverted env types x
    CastExpr ty x | keepsAll env (typeOfExpr env types x) (Just (typeOfDecl ty)) -> unconverted env types x
    _ -> e

-- | Get the signature of the function that a call reaches, or of the type of
-- the function pointer.
signatureOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Signature
signatureOf ctx f = (calleeName ctx f <|> ctName <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f) >>= (`Map.lookup` envFunctions (cxEnv ctx))

-- | Like 'typeOfExpr', also for calls through function pointers.
valueType :: Ctx Text -> C.Node (Lexeme Text) -> Maybe CType
valueType ctx e = typeOfExpr (cxEnv ctx) (cxTypes ctx) e <|> case unparen e of
    Fix (FunctionCall f _) -> sigReturn <$> signatureOf ctx f
    _                      -> Nothing

-- | Evaluate an expression to a constant integer (@1@/@0@ for
-- @true@/@false@, or a singleton 'envConstRange').
constantOf :: Env -> C.Node (Lexeme Text) -> Maybe Integer
constantOf env e = case unFix (unparen e) of
    LiteralExpr C.Bool (L _ _ "true")  -> Just 1
    LiteralExpr C.Bool (L _ _ "false") -> Just 0
    CastExpr ty x | resolveType env (typeOfDecl ty) == CType "bool" 0 [] -> toInteger . fromEnum . (/= 0) <$> constantOf env x
    _ -> case envConstRange env e of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing

-- | Check whether two step lists have provably distinct indices at some
-- position.
apartSteps :: Ctx Text -> Facts -> [Step] -> [Step] -> Bool
apartSteps ctx facts xs ys = length as == length bs && any (uncurry (distinctIndex ctx facts)) (zip as bs)
  where
    (as, bs) = aligned xs ys

-- | True when two array-index steps are provably unequal under 'cxKnown' or
-- every guard conjunction in @facts@.
distinctIndex :: Ctx Text -> Facts -> Step -> Step -> Bool
distinctIndex _ Unreached _ _ = False
distinctIndex ctx facts a b = case (a, b) of
    (Index ca False, Index cb False) | ca /= "*", cb /= "*" -> ca /= cb
    _ | Just (pa, ka) <- offsetOf a, Just (pb, kb) <- offsetOf b, ka /= 0 || kb /= 0 -> pa == pb && ka /= kb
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

-- | Expand a wildcard-indexed place to include all matching places recorded
-- in 'fPoints' or 'fMoved' (including those in copied source objects).
eachElement :: Facts -> Place -> [Place]
eachElement facts pl@(Place t s)
    | any isAnyIndex s, Facts{} <- facts =
        pl : [ anyPast (mkPlace t' sk)
             | t' <- Set.toList sources
             , m <- [fPoints facts, fMoved facts]
             , sk <- Map.keys (pmInObject t' m)
             , sameSteps s (stepKeySteps sk)
             ]
    | otherwise = [pl]
  where
    -- Include elements recorded on source objects copied into @t@.
    sources = Set.insert t (copiesOf facts t)

-- | Check whether two step lists may address the same place (any two index
-- steps may alias unless both are distinct numeric constants).
maySame :: [Step] -> [Step] -> Bool
maySame xs = uncurry (allSteps same) . aligned xs
  where
    same x y = x == y || (isIndexStep x && isIndexStep y && not (constant x && constant y))
    constant = \case
        Index i False -> i /= "*"
        _             -> False

-- | Check a condition on each step of two lists of the same length.
allSteps :: (Step -> Step -> Bool) -> [Step] -> [Step] -> Bool
allSteps _ [] []              = True
allSteps ok (a : as) (b : bs) = ok a b && allSteps ok as bs
allSteps _ _ _                = False

-- | Check whether two step lists match, with wildcard index @"*"@ matching
-- any index step.
sameSteps :: [Step] -> [Step] -> Bool
sameSteps xs = uncurry (allSteps sameStep) . aligned xs
  where
    sameStep x y = x == y || (isIndexStep x && isIndexStep y && (isAnyIndex x || isAnyIndex y))

-- | Internal candidate targets of an indirect call expression (empty for
-- direct calls and callbacks only a client supplies).
indirectCallees :: Ctx Text -> C.Node (Lexeme Text) -> [Text]
indirectCallees ctx f = itInternal (indirectTargets (cxEffects ctx) (baseName (cxName ctx)) (cxTypes ctx) f)

-- | Check whether an indirect call may reach a client callback.
outsideCallee :: Ctx Text -> C.Node (Lexeme Text) -> Maybe OutsideCallback
outsideCallee ctx f
    | isJust (calleeName ctx f) = Nothing
    | otherwise = itOutside (indirectTargets (cxEffects ctx) (baseName (cxName ctx)) (cxTypes ctx) f)

-- | Get what the internal targets of an indirect call return if the call may
-- also reach a client callback. We don't know the client's result, but we still
-- have to follow the objects that the internal targets return.
besideReturns :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Returns
besideReturns ctx f = mconcat . mapMaybe suReturns <$> besideClient ctx f

-- | Get the summaries of the internal targets of an indirect call that may also
-- reach a client callback. 'calleeWays' makes the client callback a separate way,
-- so we still see what each internal target frees.
besideClient :: Ctx Text -> C.Node (Lexeme Text) -> Maybe [Summary]
besideClient ctx f = do
    _ <- outsideCallee ctx f
    gs@(_ : _) <- Just (indirectCallees ctx f)
    traverse (`Map.lookup` cxDone ctx) gs

-- | Get the type of an expression with a struct as its value, also for calls
-- through function pointers.
structTypeOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe CType
structTypeOf ctx e = resolveType (cxEnv ctx) <$> valueType ctx e >>= \t ->
    if ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (cxEnv ctx)) then Just t else Nothing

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

-- | Placeholder step @"#ret"@ for an array element indexed by a function's
-- return value.
resultIndex :: Step
resultIndex = Index "#ret" False

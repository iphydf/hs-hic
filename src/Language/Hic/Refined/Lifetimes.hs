{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE StrictData            #-}

-- | Memory used after it's freed, followed through each function
-- ('doc/project/lifetimes.md', design idea 1).
--
-- An object is the storage of a variable, what a pointer in another object
-- points into, or memory a call made. A place is a variable, or a field or
-- element of an object, named by the object it's in, so two pointers to the
-- same object reach the same places. A pointer points to places. A free
-- through a pointer frees the objects of its places, and leaves every
-- pointer into one of them dangling. A dangling pointer may not be used:
-- dereferenced, called, given to a function, returned or stored in memory.
-- A reallocation frees the old memory unless it returns null.
--
-- The summary of a function lists the objects freed through the
-- parameters by the time it returns, the places it follows, and the kind
-- of pointer returned. A function returning only new memory or null is an
-- allocator. Objects with different names are taken to be different.
-- Design ideas 3 and 4 are to show that.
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
import           Data.List                                (elemIndex, foldl',
                                                           isPrefixOf, sortOn)
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (catMaybes, fromMaybe,
                                                           isJust, isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import           Data.Ord                                 (Down (..))
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Core.DataFlow               (CFG, CFGNode (..),
                                                           DataFlow (..),
                                                           buildCFG, fixpoint)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           ErrorInfo (..),
                                                           ListBreak,
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Known (..), Sizes,
                                                           leastBefore,
                                                           returnedPlaces,
                                                           sizeClosed,
                                                           sizeSummaries,
                                                           usedAsValues)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Signature (..),
                                                           collectEnv, declType,
                                                           envConstRange,
                                                           isIntegerType,
                                                           isNullptr, localsOf,
                                                           resolveType,
                                                           stripped, subnodes,
                                                           typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (Range (..))
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Counted             (Trim (..), trimCalls,
                                                           trims)
import           Language.Hic.Refined.Desugar             (desugar)
import           Language.Hic.Refined.Effects             (Loc (..), Summaries,
                                                           callEffects,
                                                           footprint, mayChange,
                                                           releasedAt,
                                                           scopeMacros, storeAt,
                                                           typeKey)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import           Language.Hic.Refined.Linked              (Flagged (..),
                                                           Linked (..),
                                                           Queue (..), breaks,
                                                           flagged, linkedLists,
                                                           queues, sweptIn,
                                                           unlinksIn)
import           Language.Hic.Refined.Nullability         (Nulls, notNullAt,
                                                           notNullReturned)
import           Language.Hic.Refined.SameObjects         (Fn (..), Same (..),
                                                           SameFacts (..),
                                                           canonicalFor,
                                                           functions, keptSteps,
                                                           sameFacts, storesOf,
                                                           zeroIn)

------------------------------------------------------------------------------
-- Objects and places
------------------------------------------------------------------------------

-- | An object a pointer may point into, named by where it comes from. A call
-- making one, or a place getting one, names the latest, and 'Older' stands
-- for all the earlier ones from there. That keeps the names few, also in
-- loops.
data Target
    = Frame Text
      -- ^ The storage of a variable of the function, or of a global.
    | Stored Target [Step] Int
      -- ^ The object the pointer at the steps in another object points
      -- into, where the function starts (0), or after a change at a
      -- position.
    | Made Int
      -- ^ Memory a call made, by where the call is.
    | Given Int Root [Step]
      -- ^ Memory new to the function that a call gave a place, by where the
      -- call is and the place as the callee names it.
    | Older Target
      -- ^ The objects from the same place before the latest.
    | Within Text (Maybe [Step]) Target
      -- ^ An object reached from another: for the result of a call without
      -- a summary, or along a list, through the steps to the pointer last
      -- followed where they're known. The type is the pointee ("" for
      -- bytes, or not known). The object is of that type, or holds that
      -- type.
    deriving (Show, Eq, Ord)

-- | A place in an object, by the steps from its start. A variable is the
-- place at no steps in its frame.
data Place = Place Target [Step]
    deriving (Show, Eq, Ord)

placeObject :: Place -> Target
placeObject (Place t _) = t

-- | An object reached from another. Reaching on from one reached is the
-- same.
within :: Text -> Target -> Target
within ty = \case
    Within _ _ t -> Within ty Nothing t
    t            -> Within ty Nothing t

-- | The older objects from a place: those of older ones are among them, and
-- objects reached from another already stand for many.
older :: Target -> Target
older = \case
    t@Older{}  -> t
    t@Within{} -> t
    t          -> Older t

-- | Whether a pointer into one may point into the other. The result of a
-- call without a summary may be the object given, or one reached from it,
-- where the types allow. In C, a pointer of one type only points into an
-- object of that type, an object holding that type, or bytes. An object
-- reached through a field is beyond the one it's reached from.
overlaps :: Ctx Text -> Target -> Target -> Bool
overlaps ctx a b = case (a, b) of
    (Within ty s x, _) -> (leadsTo x b || (isNothing s && overlaps ctx x b)) && fits ty b && lastThrough s b
    (_, Within ty s y) -> (leadsTo y a || (isNothing s && overlaps ctx a y)) && fits ty a && lastThrough s a
    (Stored x s k, Stored y s' k')
        | k == k', s /= s', maySame s s' -> overlaps ctx x y
    _                -> a == b
  where
    fits ty t = case (ty, targetType ctx t) of
        ("", _)       -> True
        (_, Nothing)  -> True
        (_, Just "")  -> True
        (_, Just ty') -> ty == ty' || holds ty' ty
    -- Whether objects of a struct hold one of another type, by value.
    holds outer inner = inner `Set.member` Map.findWithDefault Set.empty outer (cxHolds ctx)
    -- Two fields point to different objects.
    lastThrough s t = case (s, t) of
        (Just steps, Stored _ steps' _)        -> sameSteps steps steps'
        (Just steps, Within _ (Just steps') _) -> sameSteps steps steps'
        (_, Older u)                           -> lastThrough s u
        _                                      -> True

-- | The name of an object with each index left open, where no object on
-- the way is reached from another. Two such objects only overlap with the
-- same one ('overlaps'), so the freed objects a pointer may point into are
-- found by it.
shapeOf :: Target -> Maybe Target
shapeOf = \case
    Stored x s k -> (\x' -> Stored x' (map open s) k) <$> shapeOf x
    Within{}     -> Nothing
    t            -> Just t
  where
    open st = if isIndexStep st then Index "*" False else st

-- | Whether pointers in one object lead to another.
leadsTo :: Target -> Target -> Bool
leadsTo x = \case
    Stored u _ _ -> u == x || leadsTo x u
    Within _ _ u -> u == x || leadsTo x u
    Older u      -> leadsTo x u
    _            -> False

-- | An object, and the objects with pointers leading to it ('leadsTo').
ledFrom :: Target -> [Target]
ledFrom t = t : go t
  where
    go = \case
        Stored u _ _ -> u : go u
        Within _ _ u -> u : go u
        Older u      -> go u
        _            -> []

-- | The object the pointer at a place points into. Going through the same
-- steps again, as along a list, reaches one of the objects reached from the
-- first, and so does going on from an object a change left not known.
storedAt :: Ctx Text -> Target -> [Step] -> Int -> Target
storedAt ctx t s k = case t of
    _ | k == 0, Just o <- sameAt ctx t s -> o
    Within _ _ x -> Within ty (Just s) x
    _ | (targetType ctx t, s) `elem` along t || changed t -> Within ty (Just s) t
      | otherwise -> Stored t s k
  where
    changed = \case
        Stored _ _ pos -> pos /= 0
        Older u        -> changed u
        _              -> False
    ty = fromMaybe "" (placeType ctx (Place t s) >>= pointee (cxEnv ctx))
    -- The steps from object to object, in objects of each type; a variable
    -- isn't one of them.
    along = \case
        Stored Frame{} _ _ -> []
        Stored u s' _      -> (targetType ctx u, s') : along u
        Older u            -> along u
        _                  -> []

-- | The object a pointer pointed into at the start, by the shorter of two
-- paths to it ('Same'). The pointer is at steps in an object, which may be
-- reached from another. Objects the function makes aren't looked at: the
-- pairs hold once an object is made.
sameAt :: Ctx Text -> Target -> [Step] -> Maybe Target
sameAt ctx t0 s0 = case reverse s0 of
    end : _ | sames@(_ : _) <- Map.findWithDefault [] end (cxSameEnds ctx) -> listToMaybe
        [ foldl' (\o seg -> storedAt ctx o seg 0) u (segments (saShort sm))
        | (u@Stored{}, long) <- from t0 s0
        , sm <- sames
        , length (saLong sm) == length long
        , and (zipWith step (saLong sm) long)
        , targetType ctx u == Just (saStruct sm)
        ]
    _ -> Nothing
  where
    from t acc = case t of
        Stored u s 0 -> let long = s ++ Deref : acc in (u, long) : from u long
        _            -> []
    step a b = a == b || isIndexStep a && isIndexStep b
    segments steps = case break (== Deref) steps of
        (seg, _ : rest) -> seg : segments rest
        (seg, [])       -> [seg]

-- | The type of an object, by name: "" for bytes, or not known.
targetType :: Ctx Text -> Target -> Maybe Text
targetType ctx = \case
    Frame v -> Map.lookup v (cxTypes ctx) >>= \t ->
        let t' = resolveType (cxEnv ctx) t in if ctPointers t' == 0 && null (ctDims t') then Just (ctName t') else Nothing
    Stored t s _ -> case placeType ctx (Place t s) >>= pointee (cxEnv ctx) of
        -- A void pointer of the function points to an object of the one
        -- type the function casts it to.
        Just "" | Frame v <- t, null s, Just c <- Map.lookup v (cxCasts ctx) -> Just c
        ty -> ty
    Made pos -> Map.lookup pos (cxMade ctx)
    Given{} -> Nothing
    Older t -> targetType ctx t
    Within ty _ _ -> Just ty

-- | Follows the steps from the type of an object to the type of a place.
placeType :: Ctx Text -> Place -> Maybe CType
placeType ctx (Place t steps) = start >>= \ty -> foldM (stepType env) ty steps
  where
    env = cxEnv ctx
    start = case t of
        Frame v -> resolveType env <$> Map.lookup v (cxTypes ctx)
        -- An object of pointers is named with a "*" for each.
        _ -> case targetType ctx t of
            Just n | n /= "" -> let (stars, name) = T.span (== '*') n in Just (resolveType env (CType name (T.length stars) []))
            _                -> Nothing

-- | The type a step in an object leads to: a field, or an element.
stepType :: Env -> CType -> Step -> Maybe CType
stepType env ty = \case
    Field f | ctPointers ty == 0 -> resolveType env <$> (Map.lookup (ctName ty) (envStructs env) >>= Map.lookup f)
    Field _ -> Nothing
    Deref -> Nothing
    _ | not (null (ctDims ty)) -> Just ty { ctDims = drop 1 (ctDims ty) }
      -- An element of an object that's an array of its type.
      | otherwise -> Just ty

-- | Whether a place holds a pointer. A place of no known type may.
holdsPointer :: Maybe CType -> Bool
holdsPointer = maybe True (\ty -> ctPointers ty > 0 && null (ctDims ty))

-- | The type a pointer of a type points to.
derefType :: Env -> CType -> Maybe CType
derefType env ty
    | ctPointers ty > 0 = Just (resolveType env ty { ctPointers = ctPointers ty - 1 })
    | otherwise = Nothing

-- | A pointer left dangling by a free: the object freed, where known, and
-- whether for good, or unless the memory a call made is null (a failed
-- reallocation keeps the old memory).
data Dangling = Dangling
    { dgFreed  :: Maybe Target
    , dgUnless :: Maybe Target
    }
    deriving (Show, Eq, Ord)

-- | Freed on one way for good, or on another unless null: not known which.
forGood :: Dangling -> Dangling
forGood d = d { dgUnless = Nothing }

freedForGood :: Facts -> Target -> Bool
freedForGood facts t = case facts of
    Facts{}   -> fmap dgUnless (Map.lookup t (fFreed facts)) == Just Nothing
    Unreached -> False

-- | The places a pointer may point to, and whether a way here leaves it
-- dangling. A pointer read from a field of an object is ahead of the
-- variables and places pointing to that object, until one of them changes.
data Pointer = Pointer
    { ptTargets  :: Set Place
    , ptDangling :: Set Dangling
    , ptAhead    :: Set Text
    }
    deriving (Show, Eq)

-- | Either pointer. One pointing nowhere is ahead of everything.
instance Semigroup Pointer where
    a <> b = Pointer (ptTargets a <> ptTargets b) (ptDangling a <> ptDangling b) ahead
      where
        ahead
            | Set.null (ptTargets a) = ptAhead b
            | Set.null (ptTargets b) = ptAhead a
            | otherwise = Set.intersection (ptAhead a) (ptAhead b)

-- | Pointing nowhere.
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
          -- ^ Places given a value, or left dangling.
        , fWhole     :: Map Place (Set Int)
          -- ^ Places changed as a whole, and where (0 for the start). A
          -- struct given another's value is one.
        , fFreed     :: Map Target Dangling
          -- ^ Objects freed on a way here: for places read the first time
          -- after, and for the summary.
        , fMoved     :: Map Place Pointer
          -- ^ The values of elements at the moment the index moved on, at
          -- any index. Only the leftovers and the held objects count them.
        , fSame      :: Map Text (Set Text)
          -- ^ The variables each variable is a copy of, or that are copies
          -- of it.
        , fBehind    :: Map Text (Set Target)
          -- ^ Objects freed through each variable or place while it only
          -- moved on to objects ahead. A read ahead never gives one of them.
        , fGuards    :: Set (Set Taken)
          -- ^ The comparisons each way here took, by path: the facts hold
          -- where those of one of them do. Only numbers that kept the value
          -- from the start count.
        , fStale     :: Set Text
          -- ^ The numbers the function compares that may have changed on a
          -- way here.
        , fCopied    :: Map Target (Set Target)
          -- ^ New memory a reallocation made, and the memory it's a copy
          -- of. A place in it with no value of its own has the value of the
          -- same place in that memory.
        , fRelocated :: Set Target
          -- ^ Memory a reallocation moved on a way here. The new memory
          -- keeps the name and the places of the old, and pointers from
          -- before the move point into the older one.
        , fAbsent    :: Set Target
          -- ^ Objects there aren't on any way here: the pointer that names
          -- each was found null while it still had the value it names.
        }
    deriving (Show, Eq)

-- | A comparison of a number a caller can name with a constant: by where
-- the number starts and the steps to it. A parameter's own number has no
-- steps.
data Guard = Guard
    { gdRoot  :: Root
    , gdSteps :: [Step]
    , gdOp    :: Comparison
    , gdValue :: Integer
    }
    deriving (Show, Eq, Ord)

-- | Comparisons of numbers with constants.
data Comparison = Equal | NotEqual | Below | AtMost | Above | AtLeast
    deriving (Show, Eq, Ord)

-- | The comparison a C operator makes.
comparisonOf :: C.BinaryOp -> Maybe Comparison
comparisonOf = \case
    C.BopEq -> Just Equal
    C.BopNe -> Just NotEqual
    C.BopLt -> Just Below
    C.BopLe -> Just AtMost
    C.BopGt -> Just Above
    C.BopGe -> Just AtLeast
    _       -> Nothing

-- | The comparisons of either of some ways, as few as say the same: a way
-- holding all those of another adds nothing, and two that differ only in a
-- comparison and its opposite are the one without it. Past 'maxWays', any
-- way.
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

-- | The comparison that holds where another doesn't.
negation :: Comparison -> Comparison
negation = \case
    Equal    -> NotEqual
    NotEqual -> Equal
    Below    -> AtLeast
    AtMost   -> Above
    Above    -> AtMost
    AtLeast  -> Below

-- | A comparison of a number with a constant, taken on a way. The number
-- has the name the function uses while the value holds, and the name callers
-- use from the start, where there is one. The result of a call is a number
-- too.
data Taken = Taken
    { tkNow   :: Maybe Path
    , tkStart :: Maybe (Root, [Step])
    , tkOp    :: Comparison
    , tkValue :: Integer
    }
    deriving (Show, Eq, Ord)

-- | The result of the call at a position, as a number ways compare.
resultPath :: Int -> Path
resultPath pos = Path ("@" <> T.pack (show pos)) []

isResult :: Path -> Bool
isResult p = not (T.null (pathRoot p)) && T.head (pathRoot p) == '@'

-- | Whether some number meets all the comparisons of a way.
possible :: Set Taken -> Bool
possible taken = all meets (Map.elems byNumber)
  where
    byNumber = Map.fromListWith (++) [ (k, [t]) | t <- Set.toList taken, Just k <- [numberOf t] ]

-- | Whether a way that some number could take still can with one more
-- comparison: only the number it compares can't.
possibleWith :: Taken -> Set Taken -> Bool
possibleWith t way = case numberOf t of
    Nothing -> True
    k       -> meets [ u | u <- Set.toList way, numberOf u == k ]

-- | The number a comparison is of. A number a caller names from the start is
-- that number, however the function names it.
numberOf :: Taken -> Maybe (Either Path (Root, [Step]))
numberOf t = case (tkNow t, tkStart t) of
    -- The result of a lookup has one name.
    (Just p, _) | isJust (askedOf p) -> Just (Left p)
    (_, Just start)                  -> Just (Right start)
    (now, Nothing)                   -> Left <$> now

-- | Whether some number meets the comparisons of one number.
meets :: [Taken] -> Bool
meets ts = case (lows, highs) of
    (_ : _, _ : _) ->
        let lo = maximum lows
            hi = minimum highs
        in lo <= hi && (hi - lo >= fromIntegral (Set.size out) || any (`Set.notMember` out) [lo .. hi])
    _ -> True
  where
    lows = [ b | t <- ts, Just b <- [lower t] ]
    highs = [ b | t <- ts, Just b <- [upper t] ]
    out = Set.fromList [ tkValue t | t <- ts, tkOp t == NotEqual ]
    lower t = case tkOp t of
        Equal   -> Just (tkValue t)
        Above   -> Just (tkValue t + 1)
        AtLeast -> Just (tkValue t)
        _       -> Nothing
    upper t = case tkOp t of
        Equal  -> Just (tkValue t)
        Below  -> Just (tkValue t - 1)
        AtMost -> Just (tkValue t)
        _      -> Nothing

-- | A comparison as a caller names it, where it can.
exported :: Taken -> Maybe Guard
exported t = (\(root, steps) -> Guard root steps (tkOp t) (tkValue t)) <$> tkStart t

startFacts :: Facts
startFacts = Facts Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty (Set.singleton Set.empty) Set.empty Map.empty Set.empty Set.empty

-- | New memory, a copy of other memory.
copiedTo :: Target -> Set Target -> Facts -> Facts
copiedTo _ _ Unreached = Unreached
copiedTo t sources facts
    | Set.null sources = facts
    | otherwise = facts { fCopied = Map.insertWith (<>) t sources (fCopied facts) }

-- | The memory a reallocation moved, on a way where its free stands: the
-- new memory takes the name of the old, with what's in it, and pointers into
-- the old memory from before point into the older one of that name. The way
-- doesn't know the reallocation didn't return null, so they're left
-- dangling for good. Nothing where no reallocation moved memory; else the
-- facts, and the renaming for pointers the facts don't hold.
settleMoves :: Facts -> Maybe (Facts, Pointer -> Pointer)
settleMoves Unreached = Nothing
settleMoves facts
    | Map.null moves = Nothing
    | otherwise = Just (settled, move)
  where
    -- The new memory of each move, and the memory it was moved from.
    moves = Map.fromList
        [ (m, o)
        | (m@Made{}, srcs) <- Map.toList (fCopied facts)
        , [o] <- [Set.toList srcs], movable o
        , Map.lookup o (fFreed facts) == Just (Dangling (Just o) (Just m))
        ]
    olds = Set.fromList (Map.elems moves)
    toOlder t = if Set.member t olds then Older t else t
    toMoved = deeply (\t -> Map.findWithDefault t t moves)
    move pt = renamePointer toMoved pt
        { ptTargets = Set.map (\(Place t s) -> Place (toOlder t) s) (ptTargets pt)
        , ptDangling = Set.map mark (ptDangling pt)
        }
    mark (Dangling t u)
        | maybe False (`Map.member` moves) u = Dangling (toOlder <$> t) Nothing
        | otherwise = Dangling (toOlder <$> t) u
    -- Places in the new memory take the place of those in the old.
    inNew :: Map Place a -> Map Place a
    inNew m = let (new, rest) = Map.partitionWithKey (\(Place t _) _ -> Map.member t moves) m
              in Map.union (Map.mapKeys (renamePlace toMoved) new) (Map.mapKeysWith const (renamePlace toMoved) rest)
    settled = facts
        { fPoints = Map.map move (inNew (fPoints facts))
        , fWhole = inNew (fWhole facts)
        , fFreed = Map.mapKeysWith (\x y -> if x == y then x else forGood x) (toMoved . toOlder) (Map.map (renameDangling toMoved . mark) (fFreed facts))
        , fMoved = Map.map move (inNew (fMoved facts))
        , fBehind = Map.map (Set.map (toMoved . toOlder)) (fBehind facts)
        , fCopied = Map.filter (not . Set.null) $ Map.mapWithKey Set.delete $
            Map.mapKeysWith (<>) toMoved (Map.map (Set.map toMoved) (Map.withoutKeys (fCopied facts) (Map.keysSet moves)))
        , fRelocated = Set.map toMoved (fRelocated facts) <> olds
        }

-- | A place gives a new object: the one it gave before is one of the older
-- ones from there.
retire :: Target -> Facts -> Facts
retire t = retireAll [t]

-- | Places give new objects, all at once. Facts that have none of the
-- objects from there before stay as they are.
retireAll :: [Target] -> Facts -> Facts
retireAll ts facts
    | not (mentionsAny set facts) = facts
    | otherwise = renaming (\x -> if Set.member x set then older x else x) facts
  where
    set = Set.fromList ts

-- | Whether the facts have any of some objects, or objects reached from
-- them.
mentionsAny :: Set Target -> Facts -> Bool
mentionsAny _ Unreached = False
mentionsAny set (Facts points whole freed moved _ behind _ _ copied relocated _) =
    any inPlace (Map.keys points) || any inPointer points
    || any inPlace (Map.keys whole)
    || any inTarget (Map.keys freed) || any inDangling freed
    || any inPlace (Map.keys moved) || any inPointer moved
    || any (any inTarget) behind
    || any inTarget (Map.keys copied) || any (any inTarget) copied
    || any inTarget relocated
  where
    inTarget t = Set.member t set || case t of
        Stored u _ _ -> inTarget u
        Within _ _ u -> inTarget u
        Older u      -> inTarget u
        _            -> False
    inPlace = inTarget . placeObject
    inPointer pt = any inPlace (ptTargets pt) || any inDangling (ptDangling pt)
    inDangling (Dangling t u) = any inTarget t || any inTarget u

-- | Renames objects everywhere, also inside the names of objects reached
-- from them.
renaming :: (Target -> Target) -> Facts -> Facts
renaming _ Unreached = Unreached
renaming rename (Facts points whole freed moved same behind guards stale copied relocated absent) = Facts
    { fPoints = Map.mapKeysWith (<>) (renamePlace deep) (Map.map (renamePointer deep) points)
    , fWhole = Map.mapKeysWith (<>) (renamePlace deep) whole
    , fFreed = Map.map (renameDangling deep) (Map.mapKeysWith (\x y -> if x == y then x else forGood x) deep freed)
    , fMoved = Map.mapKeysWith (<>) (renamePlace deep) (Map.map (renamePointer deep) moved)
    , fSame = same
    , fBehind = Map.map (Set.map deep) behind
    , fGuards = guards
    , fStale = stale
    -- Memory isn't a copy of itself, as older memory from a place can be.
    , fCopied = Map.filter (not . Set.null) (Map.mapWithKey Set.delete (Map.mapKeysWith (<>) deep (Map.map (Set.map deep) copied)))
    , fRelocated = Set.map deep relocated
    -- An object that gets another name may be there under that name.
    , fAbsent = Set.filter (\o -> deep o == o) absent
    }
  where
    deep = deeply rename

-- | A renaming of an object and of the objects it's reached from.
deeply :: (Target -> Target) -> Target -> Target
deeply rename = go
  where
    go = \case
        Stored t s k -> rename (Stored (go t) s k)
        Within ty s t -> rename (Within ty s (go t))
        Older t      -> rename (older (go t))
        t            -> rename t

renamePlace :: (Target -> Target) -> Place -> Place
renamePlace rename (Place t s) = Place (rename t) s

renamePointer :: (Target -> Target) -> Pointer -> Pointer
renamePointer rename pt = pt
    { ptTargets = Set.map (renamePlace rename) (ptTargets pt)
    , ptDangling = Set.map (renameDangling rename) (ptDangling pt)
    }

renameDangling :: (Target -> Target) -> Dangling -> Dangling
renameDangling rename (Dangling t u) = Dangling (rename <$> t) (rename <$> u)

------------------------------------------------------------------------------
-- Summaries
------------------------------------------------------------------------------

-- | A freed place of a function: by parameter and the steps from it, and
-- the type of the object freed ("" for bytes, or not known). The free may
-- only hold where the result isn't null.
data Frees = Frees
    { fsParam      :: Int
    , fsSteps      :: [Step]
    , fsType       :: Text
    , fsUnlessNull :: Bool
    }
    deriving (Show, Eq, Ord)

-- | A place a function leaves pointing into an object it freed: by
-- parameter and the steps from it, with an element at any index as "*". It
-- may only be so where the result isn't null.
data Leaves = Leaves
    { lvParam      :: Int
    , lvSteps      :: [Step]
    , lvUnlessNull :: Bool
    }
    deriving (Show, Eq, Ord)

-- | Parameters by number, and globals: the roots of places a caller can name.
data Root
    = Param Int
    | Global Text
    | Asked Text [Int]
      -- ^ The result of a lookup for some of the parameters ('lookups').
    deriving (Show, Eq, Ord)

-- | A place a function follows before giving it a new value, by its start and
-- the steps from there. Along a list, the place stands for every place
-- reached from the objects at that place.
data Uses = Uses
    { usRoot  :: Root
    , usSteps :: [Step]
    , usAlong :: Bool
    }
    deriving (Show, Eq, Ord)

-- | A value of a place at the end of a function: the value of a place at the
-- start (by its start, the steps to the place and the steps into the object),
-- or memory new to the caller.
data Source
    = FromStart Root [Step] [Step]
    | New
    | CopyOf Root [Step]
      -- ^ Memory new to the caller, copied from the memory the place
      -- pointed to at the start.
    deriving (Show, Eq, Ord)

-- | The values a function may give a place.
data Gives = Gives
    { gvRoot  :: Root
    , gvSteps :: [Step]
    , gvFrom  :: [Source]
    }
    deriving (Show, Eq, Ord)

-- | The summary of a function. It lists the memory freed, the places left
-- pointing to that memory, the places followed, the values given to named
-- places, the places changed as a whole on every way out, and the kind of
-- pointer returned.
data Summary = Summary
    { suFrees   :: [Frees]
    , suLeaves  :: [Leaves]
    , suUses    :: [Uses]
    , suGives   :: [Gives]
    , suWhole   :: [(Root, [Step])]
    , suReturns :: Maybe Returns
    , suUnlinks :: [(Int, Int, Linked)]
      -- ^ The function takes these nodes out of a list and frees them. Each
      -- comes with the parameter holding the list and the one holding the
      -- node ('Language.Hic.Refined.Linked').
    , suMoves   :: [(Int, [Step])]
      -- ^ The places holding memory a reallocation moved, by parameter and
      -- the steps from it. Pointers into it from before dangle.
    , suWays    :: [([[Guard]], Maybe (Comparison, Integer), Int, Summary)]
      -- ^ The summary for the ways out that took the same comparisons, by
      -- the sets each of them may have taken, where they differ. Ways with
      -- the same summary have the same number.
    }
    deriving (Show, Eq)

-- | The pointer a function returns, where hic knows: new memory, a pointer
-- into the object of a place reached from a parameter (by parameter and the
-- steps from it, and the steps in the object), or null. New memory may be a
-- copy of what places reached from parameters point to.
data Returns = Returns
    { rsNew    :: Bool
    , rsPlaces :: Set (Int, [Step], [Step])
    , rsCopies :: Set (Int, [Step])
    , rsWithin :: Set (Int, [Step])
      -- ^ The objects the result is reached from, each by a parameter and
      -- the steps to the place holding a pointer to it.
    }
    deriving (Show, Eq)

instance Semigroup Returns where
    Returns a b c d <> Returns e f g h = Returns (a || e) (b <> f) (c <> g) (d <> h)

-- | A function that only returns null.
instance Monoid Returns where
    mempty = Returns False Set.empty Set.empty Set.empty

-- | The frees of the C library and the memory callbacks, by name, or by the
-- type of the function pointer called.
builtinFrees :: Map Text [Frees]
builtinFrees = Map.fromList
    [ ("free", [Frees 0 [] "" False])
    , ("sodium_free", [Frees 0 [] "" False])
    , ("realloc", [Frees 0 [] "" True])
    , ("memory_dealloc_cb", [Frees 1 [] "" False])
    , ("memory_realloc_cb", [Frees 1 [] "" True])
    ]

------------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------------

data Ctx l = Ctx
    { cxEnv       :: Env
    , cxTypes     :: Map Text CType
      -- ^ Parameters, locals and globals.
    , cxLocals    :: Set Text
    , cxParams    :: [Text]
    , cxFixed     :: Set Text
      -- ^ Parameters the function never gives another value.
    , cxIndices   :: Set Text
      -- ^ Variables an element is at in a place the function names.
    , cxName      :: Text
    , cxLoc       :: Lexeme Text
    , cxEffects   :: Summaries
    , cxDone      :: Map Text Summary
    , cxPlaces    :: [(Path, [Loc])]
      -- ^ Places named in the function, and variables given to calls by
      -- address. Calls and stores change them by footprint.
    , cxEscaped   :: Set Text
    , cxHolds     :: Map Text (Set Text)
      -- ^ The types each struct holds by value, all the way down.
    , cxMade      :: Map Int Text
      -- ^ The type of the memory each call makes: the type of the result,
      -- or of a cast around it.
    , cxCalls     :: Map Int (Text, Int, [C.Node (Lexeme Text)])
      -- ^ The function, line and arguments of each call, by the position of
      -- the call.
    , cxCasts     :: Map Text Text
      -- ^ Void pointer variables the function casts to one struct pointer
      -- type, and the type.
    , cxCompared  :: [(Path, [Loc])]
      -- ^ Numbers a caller can name, compared with a constant in the
      -- function.
    , cxLeast     :: Map (Int, Int) Known
      -- ^ The facts of the buffer size check before each statement, by block
      -- and position.
    , cxKnownAt   :: Map (C.Node (Lexeme Text)) Known
      -- ^ The same by the statement.
    , cxKnown     :: Maybe Known
      -- ^ Those facts before the current statement.
    , cxNotNull   :: C.Node (Lexeme Text) -> Set Int
    , cxReturned  :: C.Node (Lexeme Text) -> Bool
      -- ^ Whether a pointer after @return@ can't be null there
      -- ('notNullReturned').
      -- ^ The arguments that can't be null at a call, by number from 0.
    , cxSteady    :: Set Text
      -- ^ The numbers it compares that nothing in the function changes.
    , cxFeet      :: Map Path [Loc]
      -- ^ Footprints of read places and variables.
    , cxKept      :: Set (Text, Text)
      -- ^ Fields that never point to another object ('numberFoot').
    , cxZeros     :: Set Text
      -- ^ Globals given only zeros ('assignChanges').
    , cxKeeps     :: Map Text [(Text, Int)]
      -- ^ The fields each constructor stores a parameter in ('sfKeeps').
    , cxSameEnds  :: Map Step [Same]
      -- ^ The pairs of paths to one object, by the last step of the longer
      -- path.
    , cxCanonical :: Path -> Path
      -- ^ The name of a number read through a path, where another path
      -- leads to the same object ('Language.Hic.Refined.SameObjects').
    , cxUnlinks   :: [(Int, Int, Linked)]
      -- ^ The function takes these nodes out of a list. Each comes with the
      -- parameter holding the list and the one holding the node.
    , cxQueues    :: [Queue]
      -- ^ The queues of the program.
    , cxFlagged   :: [Flagged]
      -- ^ The lists of the program with a flag in each node.
    , cxBreaks    :: [(Maybe (Lexeme Text), Text, Text, ListBreak)]
    , cxAsks      :: Map Text [Loc]
      -- ^ The functions that only look something up, each with the places
      -- it reads ('lookups').
    , cxSettled   :: Set Text
      -- ^ The parameters and locals that hold one value all through the
      -- function.
    , cxTrims     :: [(Int, Trim)]
      -- ^ The calls in the function that free the memory of the entries
      -- leaving an array, by where they are
      -- ('Language.Hic.Refined.Counted').
      -- ^ The statements of the function that may break such a list. Each
      -- has the place, the text, the field holding the first node and the
      -- way the statement breaks the list.
    , cxSwept     :: [C.Node (Lexeme Text)]
      -- ^ The calls of the function that free the first node of such a
      -- list in a sweep.
    , cxHolding   :: Map Text (Set Text)
      -- ^ For the node struct of each such list, the names of the fields
      -- of the program that hold a pointer to one.
    , cxNodes     :: [Flagged]
      -- ^ The lists with nodes the function may name ('namesNode').
    , cxOffList   :: Set Text
      -- ^ Variables only given new memory for a node of such a list, in a
      -- function where nothing may set the flag: the node is on no list.
    }

instance DataFlow Identity Ctx Text Stepped () where
    emptyFacts _ = return (Stepped (Ways []) [])
    -- At a join, each way first drops the places in objects it doesn't
    -- hold. The marks in an object one way freed and let go of then stay out
    -- of the other way.
    join _ (Stepped (Ways []) _) b = return b
    join _ a (Stepped (Ways []) _) = return a
    join ctx (Stepped (Ways a) _) (Stepped (Ways b) _) = return (Stepped (Ways (gatherWays ctx (map (letGo ctx) (a ++ b)))) [])
    -- At a loop's head, facts that keep changing take in the old ones too.
    -- They then only grow, and the loop comes to rest.
    widen ctx (Stepped (Ways old) _) (Stepped (Ways new) _) = return (Stepped (Ways (gatherWays ctx (old ++ new))) [])
    transfer ctx _ _ (Stepped (Ways ws) _) stmt = let (evs, after) = stepEach ctx ws stmt in return (Stepped after evs, Set.empty)

joinFacts :: Ctx Text -> Facts -> Facts -> Facts
joinFacts _ Unreached b = b
joinFacts _ a Unreached = a
joinFacts ctx a b
    | Just (a', _) <- settleMoves a = joinFacts ctx a' b
    | Just (b', _) <- settleMoves b = joinFacts ctx a b'
joinFacts ctx a b = Facts
    { fPoints = Merge.merge
        (Merge.mapMissing (\k x -> if absent b k then x else x <> defaultAt ctx b k))
        (Merge.mapMissing (\k y -> if absent a k then y else y <> defaultAt ctx a k))
        (Merge.zipWithMatched (\k x y -> if absent b k then x else if absent a k then y else x <> y))
        (fPoints a <> untouched a) (fPoints b <> untouched b)
    , fWhole = Merge.merge
        (Merge.mapMissing (\k x -> x <> wholeAt b k))
        (Merge.mapMissing (\k y -> y <> wholeAt a k))
        (Merge.zipWithMatched (const (<>)))
        (fWhole a) (fWhole b)
    , fFreed = Map.unionWith (\x y -> if x == y then x else forGood x) (fFreed a) (fFreed b)
    , fMoved = Map.unionWith (<>) (fMoved a) (fMoved b)
    , fSame = Map.intersectionWith Set.intersection (fSame a) (fSame b)
    -- Behind on every way that freed it.
    , fBehind = Map.filter (not . Set.null) $ Map.fromList
        [ (k, Set.filter (\t -> behind a k t && behind b k t) (Map.findWithDefault Set.empty k (fBehind a) <> Map.findWithDefault Set.empty k (fBehind b)))
        | k <- Map.keys (fBehind a <> fBehind b) ]
    , fGuards = eitherWay (fGuards a <> fGuards b)
    , fStale = fStale a <> fStale b
    , fCopied = Map.unionWith (<>) (fCopied a) (fCopied b)
    , fRelocated = fRelocated a <> fRelocated b
    , fAbsent = Set.intersection (fAbsent a) (fAbsent b)
    }
  where
    behind fs k t = Set.member t (Map.findWithDefault Set.empty k (fBehind fs)) || Map.notMember t (fFreed fs)
    -- A place in an object, or reached from one, that isn't there on a
    -- way. The place has what the other way gave it.
    absent fs (Place o _) = not (Set.null (fAbsent fs)) && gone o
      where
        gone t = Set.member t (fAbsent fs) || case t of
            Stored u _ _ -> gone u
            Within _ _ u -> gone u
            _            -> False
    -- Places neither way gave a value, holding an object from the start
    -- that only one way freed. After the join, the object counts as freed
    -- on both, so each place keeps the value it has on each way.
    untouched fs = Map.fromList [ (pl, defaultAt ctx fs pl) | pl <- freedOnOne ]
    freedOnOne = nubOrd
        [ pl
        | o@(Stored t s _) <- Map.keys (fFreed a <> fFreed b)
        , Map.lookup o (fFreed a) /= Map.lookup o (fFreed b)
        , let pl = Place t s
        , Map.notMember pl (fPoints a), Map.notMember pl (fPoints b)
        ]

-- | Drops the places in objects nothing holds. Only the marks in them
-- matter, so facts with none in objects other than variables stay as they
-- are.
letGo :: Ctx Text -> Facts -> Facts
letGo _ Unreached = Unreached
letGo ctx facts
    | not marked = facts
    | otherwise = facts { fPoints = kept (fPoints facts), fWhole = kept (fWhole facts), fMoved = kept (fMoved facts) }
  where
    marked = any markedIn (Map.toList (fPoints facts)) || any markedIn (Map.toList (fMoved facts))
    markedIn (Place o _, pt) = not (isFrame o) && not (Set.null (ptDangling pt))
    isFrame = \case
        Frame _ -> True
        _ -> False
    held = heldObjects ctx facts
    kept :: Map Place a -> Map Place a
    kept = Map.filterWithKey (\pl _ -> Set.member (placeObject pl) held)

-- | The objects something can still reach, of those with places in the
-- facts: variables and globals, objects a caller can name unless they were
-- freed, and from there the targets of the pointers in held objects. A
-- place with no value of its own holds the object of the place from the
-- start, or from the last change to the whole place. The array still holds the values its
-- elements had when an index moved past them. An object reached from
-- another is held with that one.
heldObjects :: Ctx Text -> Facts -> Set Target
heldObjects _ Unreached = Set.empty
heldObjects ctx facts = go Set.empty roots
  where
    names = lineages (map placeObject (Map.keys (fPoints facts) ++ Map.keys (fWhole facts) ++ Map.keys (fMoved facts)))
    beyond = Map.fromListWith (++) [ (h, [t]) | t <- Set.toList names, Just h <- [holderOf t] ]
    -- Copies keep their sources.
    pointed = Map.unionWith (<>) (fCopied facts) $ Map.fromListWith (<>)
        [ (placeObject pl, objectsOf pt) | (pl, pt) <- Map.toList (fPoints facts) ++ Map.toList (fMoved facts) ]
    roots = filter root (Set.toList names)
    root = \case
        Frame _ -> True
        t -> isJust (fromRoot ctx t) && not (freedForGood facts t)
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

-- | The objects in the facts and their holders.
namesIn :: Facts -> Set Target
namesIn Unreached = Set.empty
namesIn facts = lineages $
    map placeObject (Map.keys (fPoints facts) ++ Map.keys (fWhole facts) ++ Map.keys (fMoved facts))
    ++ [ placeObject pl | pt <- Map.elems (fPoints facts) ++ Map.elems (fMoved facts), pl <- Set.toList (ptTargets pt) ]
    ++ Map.keys (fFreed facts)
    ++ concatMap (\(t, os) -> t : Set.toList os) (Map.toList (fCopied facts))

-- | Objects, and those they're reached from.
lineages :: [Target] -> Set Target
lineages = foldr lineage Set.empty
  where
    lineage t seen
        | Set.member t seen = seen
        | otherwise = maybe id lineage (holderOf t) (Set.insert t seen)

-- | The holder of an object, by name.
holderOf :: Target -> Maybe Target
holderOf = \case
    Stored t _ _ -> Just t
    Within _ _ t -> Just t
    Older t -> holderOf t
    _ -> Nothing

-- | The positions of the last change to all of a place, or to a place
-- holding it (0 for the start).
wholeAt :: Facts -> Place -> Set Int
wholeAt Unreached _ = Set.empty
wholeAt facts (Place t s) = fromMaybe (Set.singleton 0) $ listToMaybe
    [ ks | (Place _ s', ks) <- sortOn (Down . length . (\(Place _ s', _) -> s')) (Map.toList (Map.filterWithKey holding (fWhole facts))), s' `isPrefixOf` s ]
  where
    holding (Place t' s') _ = t' == t && s' `isPrefixOf` s

-- | A place not given a value points into the object it held at the start,
-- or after a change to the whole place. A variable of the function's own
-- points nowhere until given a value. A free gives the places it leaves
-- dangling a value first ('freeing').
defaultAt :: Ctx Text -> Facts -> Place -> Pointer
defaultAt _ Unreached _ = pointingTo Set.empty
defaultAt ctx facts pl@(Place t s)
    | [Field f] <- s, any (\q -> quNext q == f && lastOf ctx q t) (cxQueues ctx) = pointingTo Set.empty
    | Set.member 0 (wholeAt facts pl), Map.member t (fCopied facts) =
        startOf t <> mconcat [ fromMaybe (startOf o) (Map.lookup (Place o s) (fPoints facts)) <> each o | o <- Set.toList (copiesOf facts t) ]
    | otherwise = startOf t
  where
    -- A copy starts out the same as the memory copied.
    startOf o = pointingTo $ Set.fromList
        [ Place (storedAt ctx o s k) []
        | k <- Set.toList (wholeAt facts (Place o s))
        , k /= 0 || (not (own o) && Map.notMember o (fCopied facts))
        ]
    each o = case Map.lookup (Place o (map anyElement s)) (fPoints facts) of
        Just v | any isIndexStep s -> v
        _                          -> mempty
    own = \case
        Frame v -> Set.member v (cxLocals ctx)
        _       -> False

-- | Whether an object is the last node of a queue: the node the field for
-- the last node points to now. One that was the last before has a next.
lastOf :: Ctx Text -> Queue -> Target -> Bool
lastOf ctx q t = targetType ctx t == Just (quNode q) && case t of
    Stored h s _        -> lastIn h s
    Within _ (Just s) h -> lastIn h s
    _                   -> False
  where
    lastIn h s = case reverse s of
        Field f : rest -> f == quLast q && (ctName <$> placeType ctx (Place h (reverse rest))) == Just (quHolder q)
        _              -> False

-- | The pointer a place holds. An element is dangling where a call left the
-- elements at any index so.
valueAt :: Ctx Text -> Facts -> Place -> Pointer
valueAt ctx facts = valueBeside ctx facts Set.empty

-- | 'valueAt', for a place read ahead of objects freed behind.
valueBeside :: Ctx Text -> Facts -> Set Target -> Place -> Pointer
valueBeside ctx facts behind pl@(Place t s) = case facts of
    Facts{} ->
        let own = Map.lookup pl (fPoints facts)
            value = fromMaybe (defaultAt ctx facts pl) own
            anyIndex = Place t (map anyElement s)
            each = if anyIndex == pl then Nothing else Map.lookup anyIndex (fPoints facts)
            left = maybe Set.empty ptDangling each
            -- An element without a value of its own may have the value of any
            -- element.
            others = if isNothing own then maybe Set.empty ptTargets each else Set.empty
        in value { ptTargets = ptTargets value <> others, ptDangling = Set.filter ahead (ptDangling value <> left) }
    Unreached -> pointingTo Set.empty
  where
    -- A pointer read ahead of a cursor doesn't point to what's behind it.
    ahead d = maybe True (`Set.notMember` behind) (dgFreed d)

isAnyIndex :: Step -> Bool
isAnyIndex = (== Index "*" False)

isIndexStep :: Step -> Bool
isIndexStep = \case
    Index{}   -> True
    IndexAt{} -> True
    _         -> False

-- | A step to an element at any index.
anyElement :: Step -> Step
anyElement = \case
    Index{}   -> Index "*" False
    IndexAt{} -> Index "*" False
    x         -> x

functionsIn :: Env -> SameFacts -> [Linked] -> Map Text (Set Text) -> Summaries -> Map Text Summary -> C.Node (Lexeme Text) -> [(Ctx Text, C.Node (Lexeme Text))]
functionsIn env same lists held effects done n@(Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ loc@(L _ _ name) params)) body ->
        let own = [ (p, ty) | Just (p, ty) <- map (declType env) params ]
            ownTypes = Map.fromList own
            localTypes = Map.fromList (localsOf env (ownTypes <> envGlobals env) body)
            types = Map.unions [localTypes, ownTypes, envGlobals env]
            escaped = Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
            reached v = Set.member v escaped || Map.member v (envGlobals env)
            paths = Set.fromList [ p | e <- subnodes body, Just p <- [readPathOf e], not (null (pathSteps p)) ]
                <> Set.fromList [ Path v [] | v <- Set.toList escaped <> [ g | Fix (VarExpr (L _ _ g)) <- subnodes body, Map.member g (envGlobals env) ] ]
            places = [ (p, footprint env types reached p) | p <- Set.toList paths ]
            indices = Set.fromList [ i | p <- Set.toList paths, Index i True <- pathSteps p ]
                <> Set.fromList [ v | p <- Set.toList paths, IndexAt q <- pathSteps p, v <- pathVars q ]
                -- An argument may be the index of an element a callee names.
                <> Set.fromList [ v | Fix (FunctionCall _ as) <- subnodes body, Fix (VarExpr (L _ _ v)) <- as, Map.member v types ]
            assigned = Set.fromList $
                [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes body ]
                ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr] ]
            fixed = Set.fromList (map fst own) `Set.difference` assigned
            made = Map.fromList $
                [ (position e, ty) | e@(Fix FunctionCall{}) <- subnodes body, Just t <- [typeOfExpr env types e], Just ty <- [pointee env t], ty /= "" ]
                ++ [ (position e, ty) | Fix (CastExpr cty e@(Fix FunctionCall{})) <- subnodes body, Just ty <- [pointee env (typeOfDecl cty)], ty /= "" ]
            casts = Map.mapMaybe (\case { [c] -> Just c; _ -> Nothing }) $ Map.fromListWith (\a b -> nubOrd (a ++ b))
                [ (v, [c])
                | Fix (CastExpr cty (Fix (VarExpr (L _ _ v)))) <- subnodes body
                , Just "" <- [Map.lookup v types >>= pointee env]
                , Just c <- [pointee env (typeOfDecl cty)], c /= ""
                ]
            withConstants =
                [ x
                | Fix (BinaryExpr a op b) <- subnodes body, isJust (comparisonOf op)
                , (x, other) <- [(a, b), (b, a)]
                , isJust (constantOf env other) || isNullptr other
                ]
            -- Numbers compared with constants, by a path from a parameter or
            -- a global, or a parameter that's a number. A pointer parameter
            -- tested against nullptr is a number compared with 0.
            compared = nubOrd
                [ (canonical q, numberFoot env types reached (sfKept same) (canonical q))
                | x <- withConstants ++ concatMap tested (conditions body)
                , Just q <- [readPathOf (stripped x)]
                , Map.member (pathRoot q) ownTypes || Map.member (pathRoot q) (envGlobals env) || result q
                , maybe True (\t -> ctPointers (resolveType env t) == 0 || (null (pathSteps q) && Map.member (pathRoot q) ownTypes) || result q) (typeOfExpr env types x)
                ]
            -- A local that only ever holds the result of one call. The
            -- ways out of the callee stay apart by the value returned. In
            -- a loop, the local holds the result of another call each
            -- time round.
            result q = null (pathSteps q) && Set.member (pathRoot q) results
            results = Set.fromList
                [ v
                | (v, [Just ini]) <- Map.toList (Map.fromListWith (++) [ (v, [mInit]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) mInit) <- subnodes body ])
                , Fix FunctionCall{} <- [stripped ini]
                , Set.notMember v changed
                , Set.notMember v looped
                ]
            looped = Set.fromList
                [ v
                | Fix n <- subnodes body
                , inner <- case n of
                    WhileStmt _ b   -> [b]
                    DoWhileStmt b _ -> [b]
                    ForStmt _ _ _ b -> [b]
                    _               -> []
                , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- subnodes inner
                ]
            changed = Set.fromList $
                [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes body ]
                ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]
            feet = Map.fromList [ (p, numberFoot env types reached (sfKept same) p) | e <- subnodes body, Just p <- [readPathOf e] ]
            canonical = canonicalFor env same name types body
            ctx = Ctx
                { cxEnv = env
                , cxTypes = types
                , cxLocals = Map.keysSet localTypes
                , cxParams = map fst own
                , cxFixed = fixed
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
                    | e@(Fix (FunctionCall f args)) <- subnodes body, Just (L (C.AlexPn _ line _) _ _) <- [getLexeme e] ]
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
                , cxFlagged = []
                , cxBreaks = []
                , cxTrims = []
                , cxAsks = Map.empty
                , cxSettled = (Set.fromList (map fst own) <> Map.keysSet localTypes) `Set.difference` changed `Set.difference` looped
                , cxSwept = []
                , cxHolding = Map.empty
                , cxNodes = []
                , cxOffList = Set.empty
                }
        in [(ctx, n)]
    FunctionDefn{} -> []
    _ -> concatMap (functionsIn env same lists held effects done) (toList node)

-- | The type a pointer points to, by name: "" for bytes and @void@, which
-- may be anything, and a "*" for each pointer in an array of pointers.
pointee :: Env -> CType -> Maybe Text
pointee env t0 =
    let t = resolveType env t0
        bytes = ctName t `elem` ["void", "char", "uint8_t", "int8_t"]
    in if ctPointers t < 1 || not (null (ctDims t)) then Nothing
       else if ctPointers t == 1 then Just (if bytes then "" else ctName t)
       else Just (T.replicate (ctPointers t - 1) "*" <> ctName t)

-- | The types each struct holds by value, all the way down.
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

-- | The places a path names, with their types: by the objects the pointers
-- on the way point into.
placesOf :: Ctx Text -> Facts -> Path -> [(Place, Maybe CType)]
placesOf ctx facts (Path root steps) = case Map.lookup root (cxTypes ctx) of
    Nothing -> []
    Just ty -> walkSteps ctx facts [(Place (Frame root) [], Just (resolveType (cxEnv ctx) ty))] steps

-- | The places steps lead to from places: a field or an element of an array
-- is in the same object, and through a pointer the steps go on in the
-- objects it points into.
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

-- | The pointer a path reads, or the place itself for an array. A pointer
-- read through another is ahead of that one, and of objects freed behind.
pathValue :: Ctx Text -> Facts -> Path -> Pointer
pathValue ctx facts p = foldMap value (placesOf ctx facts p)
  where
    holder = throughOf ctx p
    names = maybe Set.empty (cursorNames facts) holder
    -- The place read through the variable or its copies, which may have
    -- passed others like it.
    keys = names <> case holder of
        Just h | null (pathSteps h) -> Set.map (\c -> passed (pathName p { pathRoot = c })) names
        _ -> Set.empty
    behind = Set.unions [ Map.findWithDefault Set.empty n (fBehind facts) | Facts{} <- [facts], n <- Set.toList keys ]
    value (pl, ty)
        | maybe False (not . null . ctDims) ty = pointingTo (Set.singleton pl)
        | otherwise = let v = valueBeside ctx facts behind pl in v { ptAhead = ptAhead v <> names }

-- | Finds the last variable or place a path reads a pointer from. That
-- pointer points to the object holding the path's place.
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

-- | Names for a cursor. Copies of a variable count as the variable.
cursorNames :: Facts -> Path -> Set Text
cursorNames facts p
    | null (pathSteps p), Facts{} <- facts = Set.insert (pathRoot p) (Map.findWithDefault Set.empty (pathRoot p) (fSame facts))
    | otherwise = Set.singleton (pathName p)

-- | Whether one name goes through another. A name covers the same name,
-- parts of the place, places reached from there and elements at that index.
nameThrough :: Text -> Text -> Bool
nameThrough name k0 =
    k == name || any (`T.isPrefixOf` k) [name <> "->", name <> ".", name <> "["] || ("[" <> name <> "]") `T.isInfixOf` k
  where
    k = fromMaybe k0 (T.stripPrefix "~" k0)

-- | The name objects are behind for a place through a variable once the
-- variable is ahead of where they were freed: the place has passed them.
passed :: Text -> Text
passed = ("~" <>)

-- | Variables and places that changed. No pointer is ahead of one now.
-- Unless it moved on to an object ahead, no object is behind it either.
unrelate :: Bool -> [Text] -> Facts -> Facts
unrelate _ _ Unreached = Unreached
unrelate onward names facts = facts
    { fPoints = Map.map (\pt -> pt { ptAhead = Set.filter keep (ptAhead pt) }) (fPoints facts)
    , fBehind = if onward then fBehind facts else Map.filterWithKey (\k _ -> keep k) (fBehind facts)
    }
  where
    keep k = not (any (`nameThrough` k) names)

-- | The places of a pointer expression, and whether it dangles.
valueOf :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Pointer
valueOf _ Unreached _ = pointingTo Set.empty
valueOf ctx facts e@(Fix node) = case node of
    ParenExpr x -> valueOf ctx facts x
    -- A cast types the result of a call.
    CastExpr ty x -> case pointee (cxEnv ctx) (typeOfDecl ty) of
        Just t -> retyped t (valueOf ctx facts x)
        _      -> valueOf ctx facts x
    LiteralExpr{} -> pointingTo Set.empty
    UnaryExpr C.UopAddress x -> addressOf ctx facts x
    BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] -> pointerPart a <> pointerPart b
    TernaryExpr _ a b -> valueOf ctx facts a <> valueOf ctx facts b
    AssignExpr _ C.AopEq rhs -> valueOf ctx facts rhs
    _ | number -> pointingTo Set.empty
    FunctionCall f args -> pointingTo (callTargets ctx facts e f args)
    _ | Just p <- readPathOf e -> pathValue ctx facts p
    _ -> pointingTo Set.empty
  where
    pointerPart x = if isPointer ctx x then valueOf ctx facts x else pointingTo Set.empty
    -- An integer holds no pointer.
    number = maybe False (isIntegerType (cxEnv ctx)) (typeOfExpr (cxEnv ctx) (cxTypes ctx) e)

-- | A pointer of no known type given one: the result of the call is in an
-- object of that type, or of one holding it.
retyped :: Text -> Pointer -> Pointer
retyped t pt = pt { ptTargets = Set.map (\(Place o s) -> Place (retype t o) s) (ptTargets pt) }

retype :: Text -> Target -> Target
retype t = \case
    Within "" s x | t /= "" -> Within t s x
    x -> x

-- | The address of a place: the place.
addressOf :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Pointer
addressOf ctx facts x = case readPathOf x of
    Just p  -> pointingTo (Set.fromList (map fst (placesOf ctx facts p)))
    Nothing -> pointingTo Set.empty

-- | The places of the result of a call: in new memory, in the objects of
-- places reached from the arguments, or in objects reached from the
-- arguments.
callTargets :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Set Place
callTargets ctx facts e f args = case returnsOf ctx f of
    Just (Returns new places _ reached) -> Set.unions ([ made | new ] ++
        [ Set.map (`Place` callerIndices ctx args off) (argObjects ctx facts args k steps) | (k, steps, off) <- Set.toList places ] ++
        [ Set.map (\t -> Place (within ty t) []) (argObjects ctx facts args k steps) | (k, steps) <- Set.toList reached ])
    Nothing -> case [ Place (within ty t) [] | a <- args, isPointer ctx a, t <- Set.toList (objectsOf (valueOf ctx facts a)) ] of
        [] -> made
        ts -> Set.fromList ts
  where
    made = Set.singleton (Place (Made (position e)) [])
    ty = fromMaybe "" (resultType >>= pointee (cxEnv ctx))
    -- The type the call returns: by its signature, or the function type
    -- of the pointer it's called through.
    resultType = typeOfExpr (cxEnv ctx) (cxTypes ctx) e <|> do
        key <- case calleeName ctx f of
            Just name -> Just name
            Nothing   -> ctName <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
        sigReturn <$> Map.lookup key (envFunctions (cxEnv ctx))

-- | The kind of pointer a call returns, where hic knows: new memory from an
-- allocator or a reallocation, or the summary of the function.
returnsOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Returns
returnsOf ctx f
    | not (null reallocated) = Just (Returns True Set.empty (Set.fromList reallocated) Set.empty)
    | otherwise = case calleeName ctx f of
        Just name
            | Map.member name (envAllocSizes (cxEnv ctx)) -> Just (Returns True Set.empty Set.empty Set.empty)
            | otherwise -> Map.lookup name (cxDone ctx) >>= suReturns
        Nothing -> Nothing
  where
    -- The memory a reallocation frees is copied to the new memory.
    reallocated = [ (fsParam fr, fsSteps fr) | fr <- calleeFrees ctx f, fsUnlessNull fr ]

-- | The objects a call names by an argument and the steps from it to a
-- place holding a pointer to each. No steps name the objects the argument
-- points into.
argObjects :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Int -> [Step] -> Set Target
argObjects ctx facts args k steps = case lookup k (zip [0 ..] args) of
    Nothing -> Set.empty
    Just arg
        | null steps -> objectsOf (valueOf ctx facts arg)
        | otherwise -> Set.unions [ objectsOf (valueAt ctx facts pl) | (pl, _) <- argPlaces ctx facts args k steps ]

-- | Whether a place is a field of a list reached from its holders: the
-- first, or the next or previous of a node reached through those.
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

-- | The places a callee names from a parameter, for the argument given:
-- from the place of a struct, or from the places a pointer points to.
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

-- | Callee steps at call indices. An element at a parameter is at the
-- argument, if that's a variable or number.
callerIndices :: Ctx Text -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
callerIndices ctx = indicesIn (cxTypes ctx)

-- | 'callerIndices', by the types of the caller's variables.
indicesIn :: Map Text CType -> [C.Node (Lexeme Text)] -> [Step] -> [Step]
indicesIn types args = map $ \case
    Index n False | Just k <- paramIndex n -> case stripped <$> lookup k (zip [0 ..] args) of
        Just (Fix (VarExpr (L _ _ v))) | Map.member v types -> Index v True
        Just (Fix (LiteralExpr _ (L _ _ c)))                -> Index c False
        _                                                   -> Index "*" False
    x -> x
  where
    paramIndex :: Text -> Maybe Int
    paramIndex n = case T.uncons n of
        Just ('#', k) | T.all (`elem` ['0' .. '9']) k, not (T.null k) -> Just (read (T.unpack k))
        _ -> Nothing

-- | The position of an expression, naming the objects made or changed
-- there. Never 0, the start of the function.
position :: C.Node (Lexeme Text) -> Int
position e = maybe 1 (\(L (C.AlexPn o _ _) _ _) -> o + 1) (getLexeme e)

calleeName :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
calleeName ctx = \case
    Fix (VarExpr (L _ _ v)) | Map.notMember v (cxTypes ctx) -> Just v
    _ -> Nothing

-- | The place a call clears whole: one object a pointer points to, set to
-- zero for the size of its type.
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
    [pl@(Place t _)] <- Just (Set.toList (ptTargets (valueOf ctx facts dst)))
    if pointed == sized && null (ctDims pointed) && strong t then Just pl else Nothing
  where
    env = cxEnv ctx
    strong = \case
        Older{}  -> False
        Within{} -> False
        _        -> True

-- | A place left dangling.
markPlace :: Ctx Text -> Place -> Dangling -> Facts -> Facts
markPlace _ _ _ Unreached = Unreached
markPlace ctx pl d facts = facts { fPoints = Map.insert pl value { ptDangling = Set.insert d (ptDangling value) } (fPoints facts) }
  where
    value = valueAt ctx facts pl

-- | The frees of a call: by the name of the function, or the type of the
-- pointer called through.
calleeFrees :: Ctx Text -> C.Node (Lexeme Text) -> [Frees]
calleeFrees ctx f = maybe [] frees key
  where
    key = case calleeName ctx f of
        Just name -> Just name
        Nothing   -> ctName <$> typeOfExpr (cxEnv ctx) (cxTypes ctx) f
    frees k = maybe (Map.findWithDefault [] k builtinFrees) suFrees (Map.lookup k (cxDone ctx))

------------------------------------------------------------------------------
-- Changes
------------------------------------------------------------------------------

-- | A place that may have changed at a position, to an object not known:
-- the latest object from there. It may also keep the old value, dangling
-- or not, unless the place went with a freed object. The objects from there
-- before are retired first ('changedName').
changePlace :: Ctx Text -> Int -> Place -> Facts -> Facts
changePlace _ _ _ Unreached = Unreached
changePlace ctx pos pl@(Place t _) facts =
    facts { fPoints = Map.insert pl (pointingTo (Set.insert (Place (changedName ctx pos pl) []) kept)) { ptDangling = left } (fPoints facts) }
  where
    old = valueAt ctx facts pl
    (kept, left)
        | freedForGood facts t = (Set.empty, Set.empty)
        | otherwise = (ptTargets old, ptDangling old)

-- | The latest object a place changed at a position gives.
changedName :: Ctx Text -> Int -> Place -> Target
changedName ctx pos (Place t s) = storedAt ctx t s pos

-- | Places that may have changed at a position.
changePlaces :: Ctx Text -> Int -> [Place] -> Facts -> Facts
changePlaces ctx pos pls facts = foldl' (flip (changePlace ctx pos)) (retireAll (map (changedName ctx pos) pls) facts) pls

-- | A place that changes as a whole at a position, like a struct given
-- another's value. Its parts point to objects not known.
changeWhole :: Int -> Place -> Facts -> Facts
changeWhole pos (Place t s) facts = case renaming retired facts of
    Unreached -> Unreached
    facts' -> facts'
        { fPoints = Map.filterWithKey (\k _ -> not (under k)) (fPoints facts')
        , fWhole = Map.insert (Place t s) (Set.singleton pos) (Map.filterWithKey (\k _ -> not (under k)) (fWhole facts'))
        }
  where
    under (Place t' s') = t' == t && s `isPrefixOf` s'
    retired = \case
        x@(Stored t' s' k) | t' == t, s `isPrefixOf` s', k == pos -> older x
        x -> x

-- | Places given a struct's value as a whole at a position. Each pointer in
-- them, and not through another pointer, points where the same one in the
-- struct given does. Given no struct, they point to objects not known.
copyWhole :: Ctx Text -> Int -> Maybe CType -> [Place] -> [Place] -> Facts -> Facts
copyWhole _ _ _ _ _ Unreached = Unreached
copyWhole ctx pos ty dsts srcs facts = foldl' copy (if one then foldl' (flip (changeWhole pos)) facts dsts else facts) (if null srcs then [] else dsts)
  where
    -- Each of several places keeps the old value too.
    one = case dsts of
        [Place t _] -> strongTarget t
        _           -> False
    -- The pointers in the struct, and those the function gave a value in
    -- the struct given.
    rels = nubOrd $ maybe [] (pointerSteps (cxEnv ctx) . resolveType (cxEnv ctx)) ty
        ++ [ drop (length sb) s' | Facts{} <- [facts], Place tb sb <- srcs, Place tb' s' <- Map.keys (fPoints facts), tb' == tb, sb `isPrefixOf` s', s' /= sb ]
    copy fs (Place t s) = foldl' (\fs' rel -> put fs' (Place t (s ++ rel)) (given rel)) fs rels
    given rel = mconcat [ valueAt ctx facts q | Place tb sb <- srcs, q <- eachElement facts (Place tb (sb ++ rel)) ]
    put Unreached _ _ = Unreached
    put fs pl v = fs { fPoints = Map.insert pl (if one then v else v <> valueAt ctx fs pl) (fPoints fs) }

-- | The places of a struct read whole by an expression. A global only
-- ever given zeros has none, as a constant of zeros hasn't.
structPlaces :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [Place]
structPlaces ctx facts e
    | zeroIn (cxZeros ctx) e = []
    | otherwise = maybe [] (map fst . placesOf ctx facts) (readPathOf (stripped e))

-- | The steps to each pointer in a value of a type, and not through another
-- pointer. An element of an array is at any index.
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

-- | An object that is one object, not one of several.
strongTarget :: Target -> Bool
strongTarget = \case
    Older{}  -> False
    Within{} -> False
    _        -> True

-- | A struct variable of the function's own, made again: nothing in it
-- points anywhere until it's given a value.
forget :: Text -> Facts -> Facts
forget _ Unreached = Unreached
forget v facts = facts
    { fPoints = Map.filterWithKey (\k _ -> not (inFrame k)) (fPoints facts)
    , fWhole = Map.filterWithKey (\k _ -> not (inFrame k)) (fWhole facts)
    }
  where
    inFrame (Place t _) = t == Frame v

-- | A variable given a value, or a copy of another. An element at an index
-- it holds is another element now: the objects reached from the old one
-- become older, also in the value, taken before the change, and pointers to
-- the old one point into the array.
assignVar :: Ctx Text -> Text -> Maybe Text -> Pointer -> Facts -> Facts
assignVar ctx v source value facts = case unrelate onward [v] moved of
    Unreached -> Unreached
    facts'
        | isPointerVar -> copied facts' { fPoints = Map.insert (Place (Frame v) []) (unahead (movePointer value)) (fPoints facts') }
        | otherwise -> copied facts'
  where
    same = case facts of
        Facts{}   -> Map.findWithDefault Set.empty v (fSame facts)
        Unreached -> Set.empty
    -- Moving on to what's ahead of it, or of a copy of it.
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
    -- A copy of a variable gets the objects behind the variable, and keeps
    -- them once the variable moves on.
    behindCopy x k
        | k == x = Just v
        | Just rest <- T.stripPrefix (passed x) k, not (T.null rest), not (isAlphaNum (T.head rest)), T.head rest /= '_' = Just (passed v <> rest)
        | otherwise = Nothing
    isPointerVar = maybe False (\t -> let t' = resolveType (cxEnv ctx) t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v (cxTypes ctx))
    isIndex = Set.member v (cxIndices ctx)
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
    -- The values of the elements at the index, in the names after the move.
    -- An element with no value of its own holds the object of the element
    -- from the start, or from the last change to the whole element. A freed object leaves the
    -- element dangling.
    left = case facts of
        Unreached -> []
        Facts{} ->
            [ (Place t (map anyElement s), renamePointer (deeply rename) pt)
            | (Place t s, pt) <- Map.toList (fPoints facts), mentions s, not (Set.null (ptTargets pt) && Set.null (ptDangling pt)) ]
            ++ [ (Place t (map anyElement s), renamePointer (deeply rename) (Pointer (Set.singleton (Place o [])) (maybe Set.empty Set.singleton (Map.lookup o (fFreed facts))) Set.empty))
               | o@(Stored t s k) <- Set.toList (namesIn facts), mentions s
               , Map.notMember (Place t s) (fPoints facts), Set.member k (wholeAt facts (Place t s)) ]
    moved
        | not isIndex = facts
        | otherwise = case renaming rename facts of
            Unreached -> Unreached
            facts'@Facts{} -> facts'
                { fPoints = Map.map movePointer (Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fPoints facts'))
                , fWhole = Map.filterWithKey (\(Place _ s) _ -> not (mentions s)) (fWhole facts')
                , fMoved = Map.unionWith (<>) (fMoved facts') (Map.fromListWith (<>) left)
                }

-- | Places a call may change: places of types the callee may store to, in
-- objects reachable from arguments or globals.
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
    effects = callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) f args
    changes = mayChange (cxEffects ctx) effects
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | The objects reached from some, through the pointers known to be in
-- them; those in the places not given a value are reached by name
-- ('leadsTo').
reachedFrom :: Facts -> Set Target -> Set Target
reachedFrom Unreached ts = ts
reachedFrom facts ts0 = go ts0 (Set.toList ts0)
  where
    -- The objects pointed into from each object, and from the objects
    -- reached from it by name.
    inside = Map.fromListWith (<>) [ (h, os) | (Place t _, pt) <- Map.toList (fPoints facts), let os = objectsOf pt, not (Set.null os), h <- ledFrom t ]
    go seen [] = seen
    go seen (t : rest) =
        let next = Set.difference (Map.findWithDefault Set.empty t inside <> Map.findWithDefault Set.empty t (fCopied facts)) seen
        in go (seen <> next) (Set.toList next ++ rest)

-- | A store through a pointer, to the places the target names. To one
-- place, the value is the one stored; to several, any of them may have
-- it. With no place named, each place the store may be to has a value not
-- known.
stored :: Ctx Text -> Int -> C.Node (Lexeme Text) -> Pointer -> Facts -> Facts
stored _ _ _ _ Unreached = Unreached
stored ctx pos lhs value facts = case map fst <$> (placesOf ctx facts <$> readPathOf lhs) of
    Just [pl] | strong pl -> unrelate onward named facts { fPoints = Map.insert pl value (fPoints facts) }
    Just pls@(_ : _) -> unrelate onward named facts { fPoints = foldl' (\m pl -> Map.insert pl (value <> valueAt ctx facts pl) m) (fPoints facts) pls }
    _ -> unrelate False [ pathName p | (p, foot) <- cxPlaces ctx, mayBe foot ] $
        changePlaces ctx pos (nubOrd [ pl | (p, foot) <- cxPlaces ctx, mayBe foot, (pl, ty) <- placesOf ctx facts p, holdsPointer ty ]) facts
  where
    named = maybe [] (pure . pathName) (readPathOf lhs)
    onward = any (`Set.member` ptAhead value) named
    at = storeAt (cxEffects ctx) (cxTypes ctx) reached lhs
    mayBe foot = maybe True (\e -> mayChange (cxEffects ctx) e foot) at
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))
    -- A place in one object, not in one of several.
    strong (Place t _) = case t of
        Older{}  -> False
        Within{} -> False
        _        -> True

-- | The objects a call frees: of places from the arguments, before the
-- call. The callee frees objects of its type. Each comes with the names of
-- the argument for the free, and the callee's name for the place.
freedBy :: Ctx Text -> C.Node (Lexeme Text) -> [Frees] -> [C.Node (Lexeme Text)] -> Facts -> [(Target, Dangling, Set Text, (Int, [Step]))]
freedBy ctx e frees args facts =
    [ (t', Dangling (Just t') (if fsUnlessNull fr then Just (Made (position e)) else Nothing), names, (fsParam fr, fsSteps fr))
    | fr <- frees
    , let names = case (fsSteps fr, lookup (fsParam fr) (zip [0 ..] args) >>= readPathOf . stripped) of
            ([], Just p) -> cursorNames facts p
            _            -> Set.empty
    , t <- Set.toList (argObjects ctx facts args (fsParam fr) (fsSteps fr))
    , let t' = retype (fsType fr) t
    ]

-- | Objects freed: every pointer into one is left dangling, but those
-- ahead of what it's freed through. They're behind that now, and behind the
-- variables ahead of it. The places the function names get their value
-- first, so the mark is on this way only. A place gets no marks for the
-- frees the callee answers for there.
freeing :: Ctx Text -> (Place -> Set (Int, [Step])) -> [(Target, Dangling, Set Text, (Int, [Step]))] -> Facts -> Facts
freeing _ _ _ Unreached = Unreached
freeing ctx answered gone facts
    | null gone = facts
    | otherwise = facts
        { fPoints = Map.union (Map.mapMaybeWithKey (\pl -> dangle (answered pl)) points) points
        , fFreed = foldl' (\m (t, d, _, _) -> Map.insert t d m) (fFreed facts) gone
        , fBehind = foldl' (\m (t, _, names, _) -> foldl' (\m' n -> Map.insertWith (<>) n (Set.singleton t) m') (foldl' (flip (Map.adjust (Set.delete t))) m (heldBy names)) (Set.toList (behindOf names))) (fBehind facts) gone
        }
  where
    points = Map.union (fPoints facts) named
    -- The variables of the function, the places it names and the places
    -- the freed objects were reached through, pointing into a freed object.
    named = Map.fromList
        [ (pl, value)
        | (pl, ty) <- [ (Place (Frame v) [], resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) | v <- cxParams ctx ++ Set.toList (cxLocals ctx) ]
            ++ [ x | (p, _) <- cxPlaces ctx, x <- placesOf ctx facts p ]
            ++ [ (Place h s, Nothing) | (Stored h s _, _, _, _) <- gone, strongTarget h ]
        , holdsPointer ty
        , Map.notMember pl (fPoints facts)
        , let value = valueAt ctx facts pl
        , any (\o -> any (\(t, _, _, _) -> overlaps ctx t o) (mayBe o)) (Set.toList (objectsOf value))
        ]
    -- An object may be a freed object of the same shape, one reached from
    -- an object leading to it, or one of those compared with every object.
    -- An object reached from another may also be a freed object the other
    -- leads to, or one the other may be.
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
    -- An object freed through a variable, or a place through one, is
    -- behind the variables ahead of that one too, and behind the same
    -- places through them ('passed').
    behindOf names = names <> aheadOf names <> Set.fromList
        [ passed (v <> rest)
        | n <- Set.toList names
        , let (root, rest) = T.span (\c -> c == '_' || isAlphaNum c) n
        , not (T.null rest)
        , v <- Set.toList (aheadOf (Set.singleton root))
        ]
    -- A free through a place takes its object out of what the place has
    -- passed. The place still holds it.
    heldBy names =
        [ passed (v <> rest)
        | n <- Set.toList names
        , let (root, rest) = T.span (\c -> c == '_' || isAlphaNum c) n
        , not (T.null rest)
        , v <- root : Set.toList (Map.findWithDefault Set.empty root (fSame facts))
        ]
    -- A place newly pointing into a freed object, if it does.
    dangle answers pt =
        let ds = [ d | o <- Set.toList (objectsOf pt), (t, d, names, key) <- mayBe o, overlaps ctx t o, Set.disjoint names (ptAhead pt), Set.notMember key answers ]
        in if null ds then Nothing else Just pt { ptDangling = ptDangling pt <> Set.fromList ds }

-- | A null pointer: a reallocation returning it freed nothing, and it points
-- to no object.
nullAt :: Ctx Text -> C.Node (Lexeme Text) -> Facts -> Facts
nullAt _ _ Unreached = Unreached
nullAt ctx x facts@Facts{} =
    let ts = objectsOf (valueOf ctx facts x)
        kept (Dangling _ (Just u)) = Set.notMember u ts
        kept _                     = True
        points = Map.map (\pt -> pt { ptDangling = Set.filter kept (ptDangling pt) }) (fPoints facts)
        places = map fst . placesOf ctx facts <$> readPathOf x
        points' = case places of
            Just [pl] -> Map.insert pl (pointingTo Set.empty) points
            _         -> points
        -- A pointer never given a value names one object. It's null, so
        -- there's no such object. The name of an element is that of
        -- another one once the index moves on, so elements don't count.
        absent = case places of
            Just [pl] | Map.notMember pl (fPoints facts), [Place o []] <- Set.toList (ptTargets (defaultAt ctx facts pl)), fixed o -> Set.singleton o
            _ -> Set.empty
        fixed = \case
            Frame _      -> True
            Stored t s _ -> not (any isIndexStep s) && fixed t
            _            -> False
    in facts { fFreed = Map.filter kept (fFreed facts), fPoints = points', fMoved = Map.map (\pt -> pt { ptDangling = Set.filter kept (ptDangling pt) }) (fMoved facts), fAbsent = fAbsent facts <> absent }

-- | Narrow the ways to those where a condition holds, or doesn't.
-- Contradicted ways go.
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
    -- A number tested on its own is compared with 0.
    _ | not (isPointer ctx c), Just t <- takenAt ctx facts positive c NotEqual 0 -> taking t facts
    _ | isPointer ctx c -> nullIf (not positive) c
    _ -> [facts]
  where
    -- A pointer null or not: a comparison with 0.
    nullIf nulled x =
        let fs = if nulled then nullAt ctx x facts else facts
        in maybe [fs] (`taking` fs) (takenAt ctx facts True x (if nulled then Equal else NotEqual) 0)

-- | A way that took a comparison too, but for the comparisons it can't take
-- with the others.
taking :: Taken -> Facts -> [Facts]
taking _ Unreached = []
taking t facts = case Set.filter (possibleWith t) (Set.map (Set.insert t) (fGuards facts)) of
    ways | Set.null ways -> []
         | otherwise -> [facts { fGuards = ways }]

-- | Whether a comparison of a number with a constant holds.
comparesTo :: Comparison -> Integer -> Integer -> Bool
comparesTo cmp x k = case cmp of
    Equal    -> x == k
    NotEqual -> x /= k
    Below    -> x < k
    AtMost   -> x <= k
    Above    -> x > k
    AtLeast  -> x >= k

-- | Comparison with a constant on a branch, if there's one.
takenOf :: Ctx Text -> Facts -> Bool -> C.Node (Lexeme Text) -> Comparison -> C.Node (Lexeme Text) -> Maybe Taken
takenOf ctx facts positive a cmp b = case (constantOf env b, constantOf env a) of
    (Just k, _) -> takenAt ctx facts positive a cmp k
    (_, Just k) -> takenAt ctx facts positive b (flipped cmp) k
    _           -> Nothing
  where
    env = cxEnv ctx
    flipped = \case
        Below   -> Above
        AtMost  -> AtLeast
        Above   -> Below
        AtLeast -> AtMost
        o       -> o

-- | 'takenOf' for a number compared with a constant.
takenAt :: Ctx Text -> Facts -> Bool -> C.Node (Lexeme Text) -> Comparison -> Integer -> Maybe Taken
takenAt ctx facts positive x cmp k = do
    p <- numberAt ctx x
    Just (Taken (Just p) (atStart ctx facts p) (if positive then cmp else negation cmp) k)

-- | Number read by an expression: variable, place or call result.
numberAt :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Path
numberAt ctx x = case stripped x of
    call@(Fix (FunctionCall f args)) -> Just (fromMaybe (resultPath (position call)) (askedBy ctx f args))
    x' -> readPathOf x' >>= \p -> if Map.member (pathRoot p) (cxTypes ctx) then Just (cxCanonical ctx p) else Nothing

-- | A number as a caller names it, where it still has the value from the
-- start.
atStart :: Ctx Text -> Facts -> Path -> Maybe (Root, [Step])
atStart _ Unreached _ = Nothing
atStart ctx facts p
    -- The result of a lookup for parameters of the function, while no
    -- place the lookup reads may have changed.
    | Just (g, vs) <- askedOf p =
        if any ((== pathName p) . pathName . fst) (cxCompared ctx) && Set.notMember (pathName p) (fStale facts)
            then (\is -> (Asked g is, [])) <$> traverse (`elemIndex` cxParams ctx) vs
            else Nothing
    | any ((== pathName p) . pathName . fst) (cxCompared ctx), Set.notMember (pathName p) (fStale facts) = case placesOf ctx facts p of
        [(Place (Frame v) [], _)] | Just i <- elemIndex v (cxParams ctx) -> Just (Param i, [])
        [(pl, _)] -> placeFromRoot ctx pl
        _ -> Nothing
    | otherwise = Nothing

-- | Facts without the comparisons of the results of calls.
withoutResults :: Facts -> Facts
withoutResults = \case
    Unreached -> Unreached
    facts | not (any (any result) (fGuards facts)) -> facts
          | otherwise -> facts { fGuards = Set.map (Set.filter (not . result)) (fGuards facts) }
  where
    result = maybe False isResult . tkNow

-- | A place given the result of a call takes the comparisons of the result.
resultIn :: C.Node (Lexeme Text) -> Path -> Facts -> Facts
resultIn _ _ Unreached = Unreached
resultIn rhs p facts = case stripped rhs of
    call@(Fix FunctionCall{}) ->
        let r = Just (resultPath (position call))
        in facts { fGuards = Set.map (\way -> way <> Set.fromList [ t { tkNow = Just p, tkStart = Nothing } | t <- Set.toList way, tkNow t == r ]) (fGuards facts) }
    _ -> facts

-- | The constant a return gives, or for an address, that it isn't null.
returnedValue :: Env -> C.Node (Lexeme Text) -> Maybe (Comparison, Integer)
returnedValue env e = case stripped e of
    Fix (UnaryExpr C.UopAddress _) -> Just (NotEqual, 0)
    e' | isNullptr e' -> Just (Equal, 0)
       | otherwise -> (,) Equal <$> constantOf env e'

-- | The conditions branches and loops test.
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

-- | The parts of a condition tested on their own.
tested :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
tested c@(Fix n) = case n of
    ParenExpr x                                  -> tested x
    UnaryExpr C.UopNot x                         -> tested x
    BinaryExpr a C.BopAnd b                      -> tested a ++ tested b
    BinaryExpr a C.BopOr b                       -> tested a ++ tested b
    BinaryExpr _ op _ | isJust (comparisonOf op) -> []
    _                                            -> [c]

-- | The value of an expression that's a constant.
constantOf :: Env -> C.Node (Lexeme Text) -> Maybe Integer
constantOf env e = case stripped e of
    -- A truth value is 1 or 0.
    Fix (LiteralExpr C.Bool (L _ _ "true"))  -> Just 1
    Fix (LiteralExpr C.Bool (L _ _ "false")) -> Just 0
    _ -> case envConstRange env e of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing

-- | Numbers a store or a call may change. Comparisons of them end. Start
-- comparisons stay for the summary.
staleBy :: Ctx Text -> (Path -> [Loc] -> Bool) -> Facts -> Facts
staleBy _ _ Unreached = Unreached
staleBy ctx changes facts
    | Set.null changed && null fromStart = facts
    | otherwise = facts
        { fStale = fStale facts <> Set.fromList fromStart
        , fGuards = if Set.null changed then fGuards facts else Set.map (Set.fromList . mapMaybe ended . Set.toList) (fGuards facts)
        }
  where
    fromStart = [ pathName p | (p, foot) <- cxCompared ctx, changes p foot ]
    changed = Set.fromList
        [ p
        | p <- nubOrd [ p | way <- Set.toList (fGuards facts), Taken { tkNow = Just p } <- Set.toList way, not (isResult p) ]
        , changes p (footprintOf ctx p)
        ]
    ended t
        | maybe False (`Set.member` changed) (tkNow t) = if isJust (tkStart t) then Just t { tkNow = Nothing } else Nothing
        | otherwise = Just t

-- | The footprint of a number, but for the fixed fields on the way
-- ('keptSteps'). Only zeros wipe one, and nothing is read through a null
-- pointer.
numberFoot :: Env -> Map Text CType -> (Text -> Bool) -> Set (Text, Text) -> Path -> [Loc]
numberFoot env types reached kept p = foldl' dropKept (footprint env types reached p) (keptSteps env types kept p)
  where
    dropKept foot (toObject, toField) =
        let field = footprint env types reached p { pathSteps = take toField (pathSteps p) }
            object = footprint env types reached p { pathSteps = take toObject (pathSteps p) }
        in filter (\l -> l `notElem` field || l `elem` object) foot

-- | The footprint of a number.
footprintOf :: Ctx Text -> Path -> [Loc]
footprintOf ctx p
    | Just (g, _) <- askedOf p = Map.findWithDefault [] g (cxAsks ctx)
    | otherwise = fromMaybe (numberFoot (cxEnv ctx) (cxTypes ctx) reached (cxKept ctx) p) (Map.lookup p (cxFeet ctx))
  where
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Whether a store to a place may change a number: through the variable, a
-- part of the place, or anything else the store may change. A store into an
-- array of the function's own that nothing else reaches only changes what's
-- in that array.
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

-- | Whether a store may change a number. One of zeros makes the pointers
-- in the place null, and nothing is read through those after: only the
-- numbers in the place itself change.
assignChanges :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Path -> [Loc] -> Bool
assignChanges ctx lhs rhs q foot = storeChanges ctx lhs q foot && (not (zeroIn (cxZeros ctx) rhs) || inPlace)
  where
    inPlace = case readPathOf (stripped lhs) of
        Just p | pathRoot p == pathRoot q, pathSteps p `isPrefixOf` pathSteps q -> Deref `notElem` drop (length (pathSteps p)) (pathSteps q)
        _ -> True

-- | Whether the buffer size check rules out a comparison at a call: no number
-- in the range there meets it.
ruledOut :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Guard -> Bool
ruledOut ctx e args (Guard root steps cmp k) = case range of
    Just (lo, hi) -> case cmp of
        Equal    -> maybe False (> k) lo || maybe False (< k) hi
        NotEqual -> lo == Just k && hi == Just k
        Below    -> maybe False (>= k) lo
        AtMost   -> maybe False (> k) lo
        Above    -> maybe False (<= k) hi
        AtLeast  -> maybe False (< k) hi
    Nothing -> False
  where
    range = case (root, steps) of
        (Param i, []) -> lookup i (zip [0 ..] args) >>= \arg -> case constantOf (cxEnv ctx) arg of
            Just v  -> Just (Just v, Just v)
            -- A pointer, as a number: 0 where it's null.
            Nothing | isPointer ctx arg -> if isNullptr arg then Just (Just 0, Just 0) else if Set.member i (cxNotNull ctx e) then Just (Just 1, Nothing) else Nothing
                    | otherwise -> readPathOf (stripped arg) >>= known
        (Param i, _) -> lookup i (zip [0 ..] args) >>= readPathOf . stripped >>= \p -> known p { pathSteps = pathSteps p ++ callerIndices ctx args steps }
        (Global g, _) -> known (Path g (callerIndices ctx args steps))
        (Asked{}, _) -> Nothing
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

-- | Something a statement does: uses a pointer that may dangle, or follows a
-- place.
data Event
    = Failed Failure
    | Follows Uses
    | Unshown (Maybe (Lexeme Text)) Text Text
      -- ^ A node that may be on a list is freed: the call, and the pointer
      -- and the flag as written.
    deriving (Eq, Ord)

-- | Facts per way out of a statement, plus events.
type Walked = [(Facts, [Event])]

-- | One way, with no events.
alone :: Facts -> Walked
alone facts = [(facts, [])]

-- | The facts of some ways, with nothing done.
onWays :: [Facts] -> Walked
onWays = map (\fs -> (fs, []))

-- | Each way, followed by the next step on it. A way going nowhere keeps its
-- events.
andThen :: Walked -> (Facts -> Walked) -> Walked
andThen walked k = concat
    [ case k fs of
        []    -> [(Unreached, evs)]
        after -> [ (fs', evs ++ evs') | (fs', evs') <- after ]
    | (fs, evs) <- walked
    ]

-- | Facts with other comparisons.
guarded :: Set (Set Taken) -> Facts -> Facts
guarded _ Unreached = Unreached
guarded ways facts  = facts { fGuards = ways }

-- | Ways with the same comparisons as one way, and ways with the same facts
-- as one with the comparisons of either. Past 'maxWays', all of them as one.
gather :: Ctx Text -> Walked -> Walked
gather = gatherBy id

-- | 'gather', by some of the comparisons.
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

-- | Ways where they join, one for each set of comparisons of the numbers
-- nothing in the function changes: a way that took either of two sets goes
-- on as one way for each. Past 'maxWays', all of them as one. Results of
-- calls only count for the branches right after.
gatherWays :: Ctx Text -> [Facts] -> [Facts]
gatherWays ctx fss
    | length byKey > maxWays = [foldr1 (joinFacts ctx) byKey]
    | otherwise = byKey
  where
    reached = [ fs | fs@Facts{} <- map withoutResults fss, not (Set.null (fGuards fs)) ]
    byKey
        -- No steady numbers: all ways join.
        | Set.null (cxSteady ctx) = [ fewest (foldl1 (joinFacts ctx) reached) | not (null reached) ]
        | otherwise = map fewest $ Map.elems $ Map.fromListWith (\b a -> joinFacts ctx a b)
            [ (key, guarded sets fs) | fs <- reached, (key, sets) <- Map.toList (keyed (fGuards fs)) ]
    -- The sets of comparisons of one way with the same key go on together.
    keyed sets = Map.fromListWith (<>) [ (Set.filter (keepsApart ctx) way, Set.singleton way) | way <- Set.toList sets ]
    fewest fs = guarded (eitherWay (fGuards fs)) fs

-- | Whether a comparison keeps ways apart after a statement. Comparisons of
-- steady numbers do, and those of call results do for the branches right
-- after.
keepsApart :: Ctx Text -> Taken -> Bool
keepsApart ctx t = case tkNow t of
    Just p  -> isResult p || not (Set.null (cxSteady ctx)) && Set.member (pathName p) (cxSteady ctx)
    Nothing -> False

used :: Ctx Text -> NullUse -> C.Node (Lexeme Text) -> Walked -> Walked
used ctx use e = map $ \(facts, evs) -> case facts of
    Facts{} | isPointer ctx e ->
        let value = valueOf ctx facts e
        in (facts, evs ++ [ Failed (Failure (getLexeme e) (showNodePlain e) use) | not (Set.null (ptDangling value)) ] ++ map Follows (followed ctx False (objectsOf value)))
    _ -> (facts, evs)

-- | The places a caller names that a function follows to objects: each
-- place holding a pointer to one at the start, and along a list, where the
-- list starts. Along a list everything reached counts.
followed :: Ctx Text -> Bool -> Set Target -> [Uses]
followed ctx along objects = nubOrd $
    [ Uses root steps along | o <- Set.toList objects, Just (root, steps) <- [fromRoot ctx o], along || not (argument root steps) ]
    ++ [ Uses root steps True | Within _ _ base <- Set.toList objects, Just (root, steps) <- [fromRoot ctx base] ]
  where
    -- An argument is checked where it's given.
    argument root steps = case root of
        Param _  -> null steps
        Global _ -> False
        Asked{}  -> False

-- | The places a call follows: those the callee follows, from the arguments
-- or the globals. Along a list, every place reached from there counts.
calleeFollows :: Ctx Text -> Facts -> Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Uses -> [Event]
calleeFollows _ Unreached _ _ _ _ = []
calleeFollows ctx facts name e args (Uses root steps0 along) =
    [ Failed (Failure (getLexeme e) (describePlace ctx pl) (UsedBy name)) | (pl, ds) <- checked, not (Set.null ds) ]
    ++ map Follows (followed ctx False (Set.unions [ objectsOf (valueAt ctx facts pl) | (pl, _) <- checked ]))
    ++ map Follows (if along then followed ctx True starts else [])
  where
    steps = callerIndices ctx args steps0
    holders = holdersOf ctx facts args root steps
    starts = case (root, steps) of
        (Param k, []) -> maybe Set.empty (objectsOf . valueOf ctx facts) (lookup k (zip [0 ..] args))
        _             -> Set.unions [ objectsOf (valueAt ctx facts pl) | pl <- holders ]
    reached = reachedFrom facts starts
    each = concatMap (eachElement facts) holders
    checked = nubOrd $
        [ (pl, ptDangling (valueAt ctx facts pl)) | pl <- each ]
        ++ [ (pl, ptDangling pt) | pl <- Set.toList (Set.fromList each), Just pt <- [Map.lookup pl (fMoved facts)] ]
        ++ [ (pl, ptDangling pt) | along, (pl@(Place t _), pt) <- Map.toList (fPoints facts), any (`Set.member` reached) (ledFrom t) ]

-- | A place, and where it's an element at any index, each element given a
-- value.
eachElement :: Facts -> Place -> [Place]
eachElement facts pl@(Place t s)
    | any isAnyIndex s, Facts{} <- facts = pl : [ k | k@(Place t' s') <- Map.keys (fPoints facts) <> Map.keys (fMoved facts), Set.member t' sources, sameSteps s s' ]
    | otherwise = [pl]
  where
    -- The elements of a copy are those of the memory copied too.
    sources = Set.insert t (copiesOf facts t)

-- | Whether two lists of steps may lead to the same place. Two indices may
-- be the same number, unless both are constants.
maySame :: [Step] -> [Step] -> Bool
maySame p q = length p == length q && and (zipWith same p q)
  where
    same a b = a == b || (isIndexStep a && isIndexStep b && not (constant a && constant b))
    constant = \case
        Index i False -> i /= "*"
        _             -> False

-- | Steps to the same place, where an element at any index is each element.
sameSteps :: [Step] -> [Step] -> Bool
sameSteps p q = length p == length q && and (zipWith sameStep p q)
  where
    sameStep a b = a == b || (isIndexStep a && isIndexStep b && (isAnyIndex a || isAnyIndex b))

-- | The places a function called by name follows.
calleeUses :: Ctx Text -> C.Node (Lexeme Text) -> [Uses]
calleeUses ctx f = maybe [] suUses (calleeName ctx f >>= (`Map.lookup` cxDone ctx))

-- | The memory a callee moved, as the caller names it after the call.
-- Pointers from before the call point into the older memory, and dangle,
-- but those in the places holding the array, and in the places the callee
-- gave values. The arguments are read in the facts before the call.
relocating :: Ctx Text -> [C.Node (Lexeme Text)] -> Facts -> [Place] -> [(Int, [Step])] -> Facts -> Facts
relocating _ _ _ _ _ Unreached = Unreached
relocating ctx args before given moves facts
    | Set.null moved = facts
    | otherwise = facts
        { fPoints = Map.mapWithKey (\pl pt -> if mayHold pl then pt else move pt) (fPoints facts)
        , fMoved = Map.mapWithKey (\pl pt -> if mayHold pl then pt else move pt) (fMoved facts)
        , fFreed = Map.union (Map.fromList [ (Older o, gone (Older o)) | o <- Set.toList moved ]) (fFreed facts)
        , fRelocated = fRelocated facts <> moved
        }
  where
    moved = Set.fromList [ o | (k, steps) <- moves, o <- Set.toList (argObjects ctx before args k steps), movable o ]
    holders = Set.fromList $ given ++ concat
        [ case steps of
            [] -> maybe [] (map fst . placesOf ctx before) (lookup k (zip [0 ..] args) >>= readPathOf . stripped)
            _  -> holdersOf ctx before args (Param k) steps
        | (k, steps) <- moves
        ]
    -- A place that may be one holding it, by another name: an element at
    -- an index that may be the same, or in an object that may be the same,
    -- or an older one.
    mayHold pl@(Place t s) = Set.member pl holders || any (\(Place u s') -> maySame s s' && overlaps ctx (latest t) (latest u)) holders
    latest = \case
        Older u -> latest u
        u       -> u
    gone t = Dangling (Just t) Nothing
    move pt
        | Set.null into && Set.null near = pt
        | otherwise = pt { ptTargets = rest <> Set.map (\(Place t s) -> Place (Older t) s) into, ptDangling = ptDangling pt <> Set.map (\(Place t _) -> gone (Older t)) into <> near }
      where
        (into, rest) = Set.partition (\(Place t _) -> Set.member t moved) (ptTargets pt)
        -- A pointer into memory that may be the moved one may dangle too.
        near = Set.fromList [ gone (Older o) | Place t _ <- Set.toList rest, o <- Set.toList moved, overlaps ctx t o ]

-- | Whether memory can have an older one of its name: not if it's one, or
-- stands for several.
movable :: Target -> Bool
movable = \case
    Older{}  -> False
    Within{} -> False
    _        -> True

-- | The places in the caller a callee names from where they start.
holdersOf :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Root -> [Step] -> [Place]
holdersOf ctx facts args root steps = case root of
    Param k  -> map fst (argPlaces ctx facts args k steps)
    Global g -> map fst (placesOf ctx facts (Path g (callerIndices ctx args steps)))
    Asked{}  -> []

-- | Reads a callee place in the caller before the call.
startValue :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Source -> Pointer
startValue ctx facts args = \case
    New -> mempty
    CopyOf{} -> mempty
    FromStart root steps off ->
        let value = case (root, steps) of
                (Param k, []) -> maybe mempty (valueOf ctx facts) (lookup k (zip [0 ..] args))
                _ -> mconcat [ valueAt ctx facts pl | pl0 <- holdersOf ctx facts args root steps, pl <- eachElement facts pl0 ]
        in Pointer (Set.map (\(Place o _) -> Place o (callerIndices ctx args off)) (ptTargets value)) (ptDangling value) Set.empty

-- | A place given a value: the place, where it's one, or else one of them.
giveValue :: Ctx Text -> Bool -> Place -> Pointer -> Facts -> Facts
giveValue _ _ _ _ Unreached = Unreached
giveValue ctx one pl@(Place t s) value facts = facts { fPoints = Map.insert pl value' (fPoints facts) }
  where
    value'
        | one && strongTarget t && not (any isAnyIndex s) = value
        | otherwise = value <> valueAt ctx facts pl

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
    -- A variable counted up or down points into the same objects.
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case unFix x of
        VarExpr (L _ _ v) | Map.member v (cxTypes ctx) -> alone (staleBy ctx (storeChanges ctx x) (assignVar ctx v Nothing (valueOf ctx facts x) facts))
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
                errs = given ++ concatMap (calleeFollows ctx fs name e args) (calleeUses ctx f) ++ freedOnList ctx e f args
            in [ (fs', errs) | fs' <- calledWays ctx e f args fs ]
    _ -> walkAll ctx facts (toList node)
  where
    -- A variable, a place or a struct as a whole given a value.
    assigned lhs op rhs = place facts lhs `andThen` \fs' -> walk ctx fs' rhs `andThen` \fs ->
        let -- A pointer moved on stays in its objects.
            value = if op == C.AopEq then valueOf ctx fs rhs else valueOf ctx fs lhs
            pos = position e
        in case unFix lhs of
            _ | isStruct ctx lhs -> case readPathOf lhs of
                Just p  ->
                    let given = if op == C.AopEq then structPlaces ctx fs rhs else []
                    in alone (unrelate False [pathName p] (copyWhole ctx pos (typeOfExpr (cxEnv ctx) (cxTypes ctx) lhs) (map fst (placesOf ctx fs p)) given fs))
                Nothing -> alone fs
            VarExpr (L _ _ v) | Map.member v (cxTypes ctx) -> alone (assignVar ctx v (if op == C.AopEq then copyOf ctx rhs else Nothing) value fs)
            _ -> (if op == C.AopEq then used ctx (StoredIn (showNodePlain lhs)) rhs (alone fs) else alone fs) `andThen` \fs2 -> alone (stored ctx pos lhs value fs2)
    -- An assignment's target, or what an address is taken of: evaluated,
    -- but not read.
    place fs x@(Fix n) = case n of
        ParenExpr y      -> place fs y
        MemberAccess y _ -> place fs y
        VarExpr _        -> alone fs
        _                -> walk ctx fs x

-- | The nodes of a list with flags that a call frees where the flag isn't
-- known to be clear. Such a node may be on the list, and every other
-- call takes a freed node to be off it ('callWith'). A function taking a
-- node as a parameter has this check in the body. The call of a sweep
-- frees the first node, and then moves the list on.
freedOnList :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Event]
freedOnList ctx e f args =
    [ Unshown (getLexeme e) (showNodePlain arg) (fromMaybe (showNodePlain arg <> "->" <> flFlag fl) flag)
    | fl <- cxNodes ctx
    , e `notElem` cxSwept ctx
    , (k, arg) <- zip [0 ..] args
    , nodeGiven ctx arg == Just (flNode fl)
    , or [ fsParam fr == k && null (fsSteps fr) && fsType fr /= flNode fl | (_, _, su, _) <- calleeWays ctx e f args, fr <- maybe (calleeFrees ctx f) suFrees su ]
    , maybe True (`Set.notMember` cxOffList ctx) (copyOf ctx arg)
    , let flag = (\p -> pathName p { pathSteps = pathSteps p ++ [Deref, Field (flFlag fl)] }) <$> readPathOf (stripped arg)
    , (flag >>= \name -> cxKnown ctx >>= \kn -> knownMost kn Nothing name) /= Just 0
    ]

-- | The variables of a function that hold a new node of a list with flags
-- and nothing else, where no store and no call in the function may set the
-- flag. A node is only put on the list with its flag set, so such a node
-- is on no list.
offList :: Ctx Text -> C.Node (Lexeme Text) -> Set Text
offList ctx defn = Set.fromList
    [ v
    | fl <- cxNodes ctx
    , Just flagType <- [Map.lookup (flNode fl) (envStructs env) >>= Map.lookup (flFlag fl)]
    , let foot = [LField (flNode fl) (flFlag fl) (typeKey env flagType)]
    , v <- Set.toList (cxLocals ctx)
    , nodeVar ctx v == Just (flNode fl)
    , not (or [ sets fl foot n | Fix n <- subnodes defn ])
    , let values = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes defn, v' == v ]
              ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- subnodes defn, v' == v ]
    , not (null values)
    , all allocated values
    , null [ () | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v')))) <- subnodes defn, v' == v ]
    ]
  where
    env = cxEnv ctx
    sets fl foot = \case
        AssignExpr lhs _ _ -> named (flFlag fl) lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> named (flFlag fl) x
        FunctionCall f args -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) f args) foot
        _ -> False
    named name e = case unFix (stripped e) of
        PointerAccess _ (L _ _ f) -> f == name
        MemberAccess _ (L _ _ f)  -> f == name
        _                         -> False
    allocated e = case unFix (stripped e) of
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Map.member f (envAllocSizes env)
        _                                        -> isNullptr e
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals env)

-- | Whether a function may name a node of a list. Such a function has a
-- variable pointing to a node, or reads a field holding one.
namesNode :: Ctx Text -> Flagged -> C.Node (Lexeme Text) -> Bool
namesNode ctx fl defn =
    any ((== Just (flNode fl)) . nodeVar ctx) (cxParams ctx ++ Set.toList (cxLocals ctx))
    || or [ Set.member f holding | Fix n <- subnodes defn, f <- case n of
                PointerAccess _ (L _ _ f) -> [f]
                MemberAccess _ (L _ _ f)  -> [f]
                _                         -> [] ]
  where
    holding = Map.findWithDefault Set.empty (flNode fl) (cxHolding ctx)

-- | The struct a variable points to.
nodeVar :: Ctx Text -> Text -> Maybe Text
nodeVar ctx v = (resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | The struct an argument points to.
nodeGiven :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
nodeGiven ctx arg = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped arg) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | Ways after a call: callee ways not ruled out, with comparisons renamed
-- for the caller and returned constants as comparisons of the result.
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
    -- Calls don't change comparisons, so callee ways with one summary share
    -- the facts after.
    after = [ (k, keeping (callWith ctx e f args pos made su)) | (k, su) <- nubOrdOn fst [ (k, su) | (_, k, su, _) <- ways ] ]
    -- The constructor stored some of its arguments in the new object. The
    -- fields that keep them point to those arguments' objects.
    keeping fs1 = case fs1 of
        Facts{} -> foldl' (\acc (fld, i) -> maybe acc (\arg -> giveValue ctx True (Place (Made pos) [Field fld]) (valueOf ctx made arg) acc) (lookup i (zip [0 ..] args))) fs1 keeps
        Unreached -> Unreached
    keeps = maybe [] (\c -> Map.findWithDefault [] c (cxKeeps ctx)) (calleeName ctx f)
    -- The call gives its result again.
    made = copying (retire (Made pos) fs { fGuards = Set.map (Set.filter ((/= Just (resultPath pos)) . tkNow)) (fGuards fs) })
    -- Reallocations return copies of the memory they free.
    copying fs0 = case returnsOf ctx f of
        Just r | rsNew r -> copiedTo (Made pos) (Set.unions [ argObjects ctx fs0 args k steps | (k, steps) <- Set.toList (rsCopies r) ]) fs0
        _ -> fs0
    returned = maybe Set.empty (\(cmp, k) -> Set.fromList (Taken (Just (resultPath pos)) Nothing cmp k : [ Taken (Just q) (atStart ctx made q) cmp k | Just q <- [askedBy ctx f args] ]))
    -- Callee comparisons renamed for the caller. A constant argument may rule
    -- the way out.
    carried conj = Set.fromList . catMaybes <$> traverse carriedOne conj
    carriedOne (Guard root steps cmp k) = case (root, steps) of
        (Param i, []) | Just v <- lookup i (zip [0 ..] args) >>= known -> if comparesTo cmp v k then Just Nothing else Nothing
        _ -> Just ((\p -> Taken (Just p) (atStart ctx made p) cmp k) <$> callerNumber ctx args root steps)
    known arg = constantOf (cxEnv ctx) arg <|> (if isNullptr arg then Just 0 else Nothing)
    -- The numbers the callee may change.
    effects = callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) f args
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | A callee's number, renamed for the caller.
calleeNumber :: Map Text CType -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
calleeNumber types args root steps = case root of
    Global g -> Just (Path g (indicesIn types args steps))
    Asked{} -> Nothing
    Param i -> lookup i (zip [0 ..] args) >>= \arg -> case stripped arg of
        -- An address: callee steps continue from the place.
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x >>= own (dropDeref steps)
        arg'                           -> readPathOf arg' >>= own steps
  where
    own steps' p
        | Map.member (pathRoot p) types = Just p { pathSteps = pathSteps p ++ indicesIn types args steps' }
        | otherwise = Nothing
    dropDeref = \case
        Deref : rest -> rest
        rest         -> rest

-- | A call taking one way out of the callee, as its summary says, or any
-- way where it has none. After the call, the places the callee may change
-- may point to other objects, and pointers the callee can't see dangle if it
-- frees their objects. The objects from there before are older ones.
callWith :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Int -> Facts -> Maybe Summary -> Facts
callWith ctx e f args pos made su = relocating ctx args before (map fst gives >>= givenPlaces) (maybe [] suMoves su ++ shrunk) (foldl' (\fs0 (pl, d) -> markPlace ctx pl d fs0) freed left)
  where
    -- The call frees the memory of the entries leaving an array. Those
    -- entries aren't in the array once the count is stored, so the places
    -- of the array hold none of the freed memory. A pointer into the array
    -- from before the call may be to one of them: the array counts as
    -- moved.
    trim = lookup pos (cxTrims ctx)
    owned k steps = case (trim, steps) of
        (Just tr, [Deref, Field a, ix, Field p]) -> k == trHolderAt tr && a == trArray tr && isIndexStep ix && p == trOwned tr
        _                                        -> False
    shrunk = [ (trHolderAt tr, [Deref, Field (trArray tr)]) | Just tr <- [trim] ]
    past (Place _ s') = Set.fromList
        [ (fsParam fr, fsSteps fr)
        | Just tr <- [trim]
        , Field p : ix : _ <- [reverse s']
        , p == trOwned tr, isIndexStep ix
        , fr <- frees
        , owned (fsParam fr) (fsSteps fr)
        ]
    -- Objects the call gave the last time it was made here are older now.
    -- The places and values below use those names, as the facts after the
    -- call do.
    before = retireAll ([ changedName ctx pos pl | pl <- nubOrd (map fst (changesIn made)) ] ++ [ Given pos (gvRoot g) (gvSteps g) | g <- maybe [] suGives su ]) made
    givenPlaces g = holdersOf ctx before args (gvRoot g) (gvSteps g)
    gives = [ (g, givenPlaces g) | g <- maybe [] suGives su ]
    changesIn fs = nubOrd (changedBy ctx f args fs ++ [ (pl, holderName g) | g <- maybe [] suGives su, pl <- holdersOf ctx fs args (gvRoot g) (gvSteps g) ])
    changes = changesIn before
    changed = nubOrd (map fst changes)
    -- A place changed as a whole on every way out holds new values,
    -- but for those the callee gives.
    wholes = foldl' (flip (changeWhole pos)) (foldl' (flip (changePlace ctx pos)) before changed)
        [ pl | (root, steps) <- maybe [] suWhole su, [pl@(Place t _)] <- [holdersOf ctx before args root steps], strongTarget t ]
    after = foldl' give (foldl' copies wholes gives) gives
    give fs0 (g, pls) = foldl' (\fs1 pl -> giveValue ctx (length pls == 1) pl (givenValue g) fs1) fs0 pls
    givenValue g = mconcat [ startValue ctx before args from | from <- gvFrom g ]
        <> (if any isNew (gvFrom g) then pointingTo (Set.singleton (Place (Given pos (gvRoot g) (gvSteps g)) [])) else mempty)
    isNew = \case
        FromStart{} -> False
        _ -> True
    -- New memory a callee gives a place may be a copy of memory the caller
    -- names.
    copies fs0 (g, _) = copiedTo (Given pos (gvRoot g) (gvSteps g)) (Set.unions [ objectsOf (startValue ctx before args (FromStart r st [])) | CopyOf r st <- gvFrom g ]) fs0
    holderName g = case (gvRoot g, gvSteps g) of
        (Param k, steps) | Just p <- lookup k (zip [0 ..] args) >>= readPathOf . stripped -> pathName p { pathSteps = pathSteps p ++ callerIndices ctx args steps }
        (Global g', steps) -> pathName (Path g' (callerIndices ctx args steps))
        _ -> ""
    -- The callee answers for two kinds of free at a place: a free
    -- through the place, as the leftovers of the callee include it,
    -- and a free through a place the callee takes the value from.
    frees = maybe (calleeFrees ctx f) suFrees su
    known = Map.fromListWith (<>) $
        [ (pl, Set.fromList [ (k, steps) | FromStart (Param k) steps _ <- gvFrom g ])
        | (g, pls) <- gives, pl <- pls
        ]
        ++ [ (pl, Set.singleton (fsParam fr, fsSteps fr)) | isJust su, fr <- frees, pl <- holdersOf ctx before args (Param (fsParam fr)) (fsSteps fr) ]
    -- The places the callee leaves pointing to freed objects.
    left =
        [ (pl, Dangling Nothing (if lvUnlessNull lv then Just (Made pos) else Nothing))
        | lv <- maybe [] suLeaves su
        , not (owned (lvParam lv) (lvSteps lv))
        , (pl, _) <- argPlaces ctx after args (lvParam lv) (lvSteps lv)
        ]
    -- Clearing a whole object changes each place in it.
    cleared = case zeroed ctx f args after of
        Just pl -> changeWhole pos pl after
        Nothing -> after
    freed = unrelate False (filter (/= "") (map snd changes)) (freeing ctx answered (freedBy ctx e frees args before) cleared)
    -- The frees the callee answers for at a place, where an element at any
    -- index is each element: each is the free of what that place held. An
    -- element that may be one the callee answers for is that one, or else
    -- another, which holds none of what was freed there.
    answered pl@(Place t s) = Set.unions [ ks | (Place t' s', ks) <- Map.toList known, t' == t, sameSteps s' s || maySame s' s ] <> unlinked pl <> popped pl <> listed pl <> past pl
    -- A node of a list with flags is only freed off the list: 'freedOnList'
    -- reports a free where that isn't shown. So the free leaves the places
    -- of the list as they are.
    listed (Place t' s') = Set.fromList
        [ (fsParam fr, fsSteps fr)
        | fl <- cxFlagged ctx
        , case reverse s' of
            Field fld : rest -> fld == flFirst fl && (flOnly fl || structAt t' rest == Just (flHolder fl)) || fld == flNext fl && (flOnly fl || structAt t' rest == Just (flNode fl))
            _                -> False
        , fr <- frees
        , fsType fr == flNode fl || null (fsSteps fr) && (lookup (fsParam fr) (zip [0 ..] args) >>= nodeGiven ctx) == Just (flNode fl)
        ]
    structAt t' rest = if null rest then targetType ctx t' else ctName <$> placeType ctx (Place t' (reverse rest))
    -- A node freed from the front of a queue is in no place of any queue
    -- once the call returns. A callee that leaves one in such a place says
    -- so in the summary.
    popped (Place t' s') = Set.fromList
        [ (fsParam fr, fsSteps fr)
        | isJust su
        , q <- cxQueues ctx
        , let fields = [Field (quFirst q), Field (quLast q), Field (quNext q)]
        , case reverse s' of
            Field fld : _ -> fld `elem` [quFirst q, quLast q] || fld == quNext q && targetType ctx t' == Just (quNode q)
            _             -> False
        , not (any (any (`elem` fields) . lvSteps) (maybe [] suLeaves su))
        , fr <- frees
        , fsType fr == quNode q
        , Field (quFirst q) `elem` fsSteps fr
        ]
    -- A node taken out of a list is in none of the places the caller
    -- reaches from the list through its fields.
    unlinked pl = Set.fromList
        [ (k, [])
        | (j, k, lk) <- maybe [] suUnlinks su
        , inList ctx lk (argObjects ctx before args j []) pl
        ]

-- | Calls that only state facts: branch conditions from the CFG, and
-- asserts.
isStatement :: Text -> Bool
isStatement f = "__tokstyle_" `T.isPrefixOf` f || f == "assert"

-- | The variable an expression is, if it's one: a copy of it is the same
-- pointer.
copyOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
copyOf ctx = \case
    Fix (ParenExpr x)                                    -> copyOf ctx x
    Fix (CastExpr _ x)                                   -> copyOf ctx x
    Fix (VarExpr (L _ _ x)) | Map.member x (cxTypes ctx) -> Just x
    _                                                    -> Nothing

-- | Whether an expression is a struct, given or taken whole.
isStruct :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isStruct ctx e = case typeOfExpr (cxEnv ctx) (cxTypes ctx) e of
    Just t  -> ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (cxEnv ctx))
    Nothing -> False

step :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
step _ Unreached _ = alone Unreached
step ctx0 told stmt@(Fix node) = gather ctx $ case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) [c]))
        | f == "__tokstyle_assume_true" -> onWays (narrow ctx True c told)
        | f == "__tokstyle_assume_false" -> onWays (narrow ctx False c told)
        | f == "assert" -> walk ctx facts c `andThen` (onWays . narrow ctx True c)
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))
        | Platform.neverReturns f -> [ (Unreached, evs) | (_, evs) <- walkAll ctx facts args ]
    VarDeclStmt (Fix (VarDecl _ _ (_ : _))) mInit -> maybe (alone facts) (walk ctx facts) mInit
    VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) _)) mInit
        | isStruct ctx var -> case mInit of
            Just ini@(Fix n) | not (isList n) -> walk ctx (forget v facts) ini `andThen` \fs ->
                alone (copyWhole ctx (position ini) (Map.lookup v (cxTypes ctx)) [Place (Frame v) []] (structPlaces ctx fs ini) fs)
            Just (Fix (InitialiserList es)) | Just fields <- fieldsOf v, length es <= length fields, not (any (isList . unFix) es) ->
                walkAll ctx (forget v facts) es `andThen` \fs ->
                    alone (foldl' (\fs' (field, e) -> giveValue ctx True (Place (Frame v) [Field field]) (valueOf ctx fs e) fs') fs (zip fields es))
            _ -> [(forget v facts, concatMap snd (maybe [] (walk ctx facts) mInit))]
        | otherwise -> case mInit of
            Nothing  -> alone (staleBy ctx (storeChanges ctx var) (assignVar ctx v Nothing (pointingTo Set.empty) facts))
            Just ini -> walk ctx facts ini `andThen` \fs ->
                alone (resultIn ini (cxCanonical ctx (Path v [])) (staleBy ctx (storeChanges ctx var) (assignVar ctx v (copyOf ctx ini) (valueOf ctx fs ini) fs)))
      where
        var = Fix (VarExpr l)
    Return (Just e) -> used ctx (ReturnedFrom (cxName ctx)) e (walk ctx facts e)
    _ -> walk ctx facts (Fix node)
  where
    ctx = ctx0 { cxKnown = Map.lookup stmt (cxKnownAt ctx0) }
    -- The results of calls only count for the branches on them right after.
    facts = withoutResults told
    -- A list gives the fields of a struct values in this order.
    fieldsOf v = Map.lookup v (cxTypes ctx) >>= \t -> Map.lookup (ctName (resolveType (cxEnv ctx) t)) (envFieldOrder (cxEnv ctx))
    -- A struct given a list, or one inside a list: nothing is known of what
    -- that one holds.
    isList = \case
        InitialiserList{} -> True
        CompoundLiteral{} -> True
        _                 -> False

-- | Facts per way kept apart.
newtype Ways = Ways [Facts]
    deriving (Show, Eq)

-- | The ways after a statement, with the events of the statement on each
-- way before it. The events follow from the ways before.
data Stepped = Stepped
    { stWays   :: Ways
    , stEvents :: [[Event]]
    }

instance Eq Stepped where
    a == b = stWays a == stWays b

instance Show Stepped where
    show = show . stWays

-- | Events of a statement on each way, and the ways after.
stepEach :: Ctx Text -> [Facts] -> C.Node (Lexeme Text) -> ([[Event]], Ways)
stepEach ctx ws stmt = (map (concatMap snd) walked, Ways (map fst (gatherBy (Set.filter (keepsApart ctx)) ctx [ (fs, []) | (fs, _) <- concat walked ])))
  where
    walked = map (\w -> step ctx w stmt) ws

-- | Get the facts before each statement and its events on each way. The
-- solver kept them for each block.
statements :: CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])]
statements cfg = concat
    [ zip3 ws (repeat s) (stEvents after)
    | n <- Map.elems cfg
    , (Stepped (Ways ws) _, s, after) <- zip3 (cfgInFacts n : cfgSteps n) (cfgStmts n) (cfgSteps n)
    ]

-- | The facts of a function, and its context with the facts of the buffer
-- size check before each statement.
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

-- | The numbers of some that no store or call in a function may change.
steadyNumbers :: Ctx Text -> [(Path, [Loc])] -> C.Node (Lexeme Text) -> Set Text
steadyNumbers ctx compared defn = Set.fromList [ pathName p | (p, foot) <- compared, not (any (\changes -> changes p foot) changers) ]
  where
    changers = concat
        [ case n of
            AssignExpr lhs _ rhs -> [assignChanges ctx lhs rhs]
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> [storeChanges ctx x]
            FunctionCall f args -> [\_ foot -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) f args) foot]
            _ -> []
        | Fix n <- subnodes defn
        ]
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Numbers callee ways compare, named from parameters and globals, with
-- footprints.
carriedNumbers :: Ctx Text -> C.Node (Lexeme Text) -> [(Path, [Loc])]
carriedNumbers ctx defn =
    [ (x, footprintOf ctx x)
    | Fix (FunctionCall (Fix (VarExpr (L _ _ fn))) as) <- subnodes defn, Just su <- [Map.lookup fn (cxDone ctx)]
    , (taken, _, _, _) <- suWays su, g <- concat taken, Just x <- [callerNumber ctx as (gdRoot g) (gdSteps g)]
    , isJust (askedOf x) || pathRoot x `elem` cxParams ctx || Map.member (pathRoot x) (envGlobals (cxEnv ctx))
    ]

-- | 'calleeNumber', by its own name here. The result of a lookup for the
-- callee's parameters is the result for the arguments, where each is a
-- variable that holds one value all through the function.
callerNumber :: Ctx Text -> [C.Node (Lexeme Text)] -> Root -> [Step] -> Maybe Path
callerNumber ctx args root steps = case root of
    Asked g is -> asked g <$> traverse (\i -> lookup i (zip [0 ..] args) >>= settledVar ctx) is
    _          -> cxCanonical ctx <$> calleeNumber (cxTypes ctx) args root steps

-- | The result of a call as a number. The call is of a lookup, with a
-- settled variable for each argument.
askedBy :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe Path
askedBy ctx f args = case f of
    Fix (VarExpr (L _ _ g)) | Map.member g (cxAsks ctx), Map.notMember g (cxTypes ctx) -> asked g <$> traverse (settledVar ctx) args
    _ -> Nothing

-- | A variable that holds one value all through the function.
settledVar :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
settledVar ctx a = case stripped a of
    Fix (VarExpr (L _ _ v)) | Set.member v (cxSettled ctx) -> Just v
    _                                                      -> Nothing

-- | The result of a lookup for some variables, as a number.
asked :: Text -> [Text] -> Path
asked g vs = Path ("?" <> g <> "(" <> T.intercalate "," vs <> ")") []

-- | The lookup and the variables a number is named by, if it's one.
askedOf :: Path -> Maybe (Text, [Text])
askedOf = \case
    Path name [] | Just call <- T.stripPrefix "?" name, (g, rest) <- T.breakOn "(" call, Just vs <- T.stripSuffix ")" (T.drop 1 rest) ->
        Just (g, filter (not . T.null) (T.splitOn "," vs))
    _ -> Nothing

-- | The functions that only look something up, each with the places it
-- reads. Such a function stores nothing and calls only functions like it,
-- so two calls given the same values give the same, as long as no store
-- changes one of those places between them.
lookups :: Env -> [C.Node (Lexeme Text)] -> Map Text [Loc]
lookups env nodes = Map.map nubOrd (reading (Map.map own pure'))
  where
    fns = functions env nodes
    -- Two functions of one name are neither.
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
    -- The places read by the functions it calls count too.
    reading reads =
        let reads' = Map.mapWithKey (\g r -> nubOrd (r ++ concat [ Map.findWithDefault [] h reads | Just fn <- [Map.lookup g pure'], Just h <- calls fn ])) reads
        in if reads' == reads then reads else reading reads'

-- | Name the results of lookups in a function as numbers. A local that
-- only ever holds the result of a lookup for settled variables is that
-- number. Two calls asking the same give one number, and a callee asking
-- the same of its parameters compares that number too.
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

-- | The facts at an end of a function, the places the pointer returned
-- points to, and the constant returned.
type End = (Facts, Set Place, Maybe (Comparison, Integer))

-- | The ends of a function, each with the places it returns a pointer to.
-- The first list has the returns with a value. Memory a reallocation moved
-- has its old name there ('settleMoves').
endsOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> ([End], [End])
endsOf ctx cfg stmts = (map settled returning, map settled (returning ++ others))
  where
    settled end@(fs, ts, value) = maybe end (\(fs', move) -> (fs', ptTargets (move (pointingTo ts)), value)) (settleMoves fs)
    returning = [ (fs', ptTargets (valueOf ctx fs' e), returnedValue (cxEnv ctx) e <|> notNull e) | (fs, Fix (Return (Just e)), _) <- stmts, (fs'@Facts{}, _) <- walk ctx fs e ]
    -- A pointer the nullness check knows isn't null where it's returned.
    notNull e = if cxReturned ctx e then Just (NotEqual, 0) else Nothing
    others = [ (fs, Set.empty, Nothing) | (fs, Fix (Return Nothing), _) <- stmts ]
        ++ [ (fs, Set.empty, Nothing)
           | n <- nubOrdOn cfgNodeId (concatMap (joined Set.empty) (filter fallsOff (Map.elems cfg)))
           , not (endsInReturn n), let Ways ws = stWays (cfgOutFacts n), fs <- ws
           ]
    -- A block that only joins others ends each of the ways into it.
    joined seen n
        | null (cfgStmts n), not (null (cfgPreds n)), Set.notMember (cfgNodeId n) seen =
            concatMap (joined (Set.insert (cfgNodeId n) seen)) (mapMaybe (`Map.lookup` cfg) (cfgPreds n))
        | otherwise = [n]
    -- The exit joins every way out: the ends are the blocks before it that
    -- don't return.
    exits = Set.fromList [ cfgNodeId n | n <- Map.elems cfg, null (cfgSuccs n), null (cfgStmts n) ]
    fallsOff n = Set.notMember (cfgNodeId n) exits && (null (cfgSuccs n) || any (`Set.member` exits) (cfgSuccs n))
    endsInReturn n = case reverse (cfgStmts n) of
        Fix (Return _) : _ -> True
        _                  -> False

-- | The summary of a function, from its ends: the objects of parameters
-- and places reached from parameters freed by then, the places left
-- pointing to freed objects, what it gives places, and the kind of pointer
-- returned. Ways out that took different comparisons are kept apart too,
-- where there are a few.
summaryOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> Summary
summaryOf ctx cfg stmts = whole
    { suUses = Set.toList (Set.fromList [ u | (_, _, evs) <- stmts, Follows u <- evs ])
    , suReturns = if null returns || not isPointerReturn then Nothing else mconcat <$> sequence [ known fs pl | (fs, ts) <- returns, pl <- Set.toList ts ]
    , suWays = numbered
        [ (map Set.toList (Set.toList g), value, waySummary ctx given es)
        | Map.size ways > 1, Map.size ways <= maxWays, ((g, value), es) <- Map.toList ways
        ]
    }
  where
    -- The number of a way is where the first way with its summary is.
    numbered ws = [ (g, value, fromMaybe i (elemIndex su sums), su) | (i, (g, value, su)) <- zip [0 ..] ws ]
      where
        sums = [ su | (_, _, su) <- ws ]
    (returning, ends) = endsOf ctx cfg stmts
    returns = [ (fs, ts) | (fs@Facts{}, ts, _) <- returning ]
    whole = waySummary ctx [] [ (fs, ts) | (fs, ts, _) <- ends ]
    -- Places some way gives values to. Each way names them all.
    given = [ (gvRoot g, gvSteps g) | g <- suGives whole ]
    -- Ways split by comparisons and returned constants. Past the limit,
    -- comparisons alone split them.
    ways = case waysBy id of
        byValue | Map.size byValue <= maxWays -> byValue
        _                                     -> waysBy (const Nothing)
    waysBy valued = Map.fromListWith (++)
        [ ((Set.map (Set.fromList . mapMaybe exported . Set.toList) (fGuards fs), valued value), [(fs, ts)])
        | (fs@Facts{}, ts, value) <- ends
        ]
    -- A returned pointer in terms a caller can use, if there are any.
    known fs (Place t off)
        | madeHere t = Just (Returns True Set.empty (Set.fromList (mapMaybe (fromParam ctx) (Set.toList (copiesOf fs t)))) Set.empty)
        | Just (k, steps) <- fromParam ctx t = Just (Returns False (Set.singleton (k, steps, map (callerStep ctx) off)) Set.empty Set.empty)
        -- A node further along a list is reached from the object the
        -- parameter names.
        | Within _ _ u <- t, null off, Just from <- fromParam ctx u = Just (Returns False Set.empty Set.empty (Set.singleton from))
        | otherwise = Nothing
    isPointerReturn = case Map.lookup (cxName ctx) (envFunctions (cxEnv ctx)) of
        Just sig -> let t = resolveType (cxEnv ctx) (sigReturn sig) in ctPointers t > 0
        Nothing  -> False

-- | One of two summaries: the frees, leftovers and uses of either, and the
-- gives of both.
eitherSummary :: Summary -> Summary -> Summary
eitherSummary a b = Summary
    { suFrees = Set.toList (Set.fromList (suFrees a ++ suFrees b))
    , suLeaves = Set.toList (Set.fromList (suLeaves a ++ suLeaves b))
    , suUses = Set.toList (Set.fromList (suUses a ++ suUses b))
    , suGives = Map.elems (Map.intersectionWith (\x y -> x { gvFrom = nubOrd (gvFrom x ++ gvFrom y) }) (byPlace a) (byPlace b))
    , suWhole = filter (`elem` suWhole b) (suWhole a)
    , suReturns = (<>) <$> suReturns a <*> suReturns b
    , suUnlinks = filter (`elem` suUnlinks b) (suUnlinks a)
    , suMoves = nubOrd (suMoves a ++ suMoves b)
    , suWays = []
    }
  where
    byPlace su = Map.fromList [ ((gvRoot g, gvSteps g), g) | g <- suGives su ]

-- | The ways out a function called by name may take where it's called, each
-- as a summary: those the checks of buffer sizes and nullness don't rule out
-- for each set of comparisons, or else the whole summary, with the constant
-- each returns, where it returns one. A function with no summary may take
-- any way.
calleeWays :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [(Maybe (Comparison, Integer), Int, Maybe Summary, [[Guard]])]
calleeWays ctx e f args = case calleeName ctx f >>= (`Map.lookup` cxDone ctx) of
    Nothing -> [(Nothing, 0, Nothing, [[]])]
    Just su -> case [ (value, k, Just way, open) | (taken, value, k, way) <- suWays su, let open = filter (not . any (ruledOut ctx e args)) taken, not (null open) ] of
        []    -> [(Nothing, 0, Just su, [[]])]
        found -> found

-- | The limit on ways out a summary keeps apart.
maxWays :: Int
maxWays = 8

-- | The summary of some ends of a function.
waySummary :: Ctx Text -> [(Root, [Step])] -> [(Facts, Set Place)] -> Summary
waySummary ctx others ends = Summary
    { suFrees = frees
    , suLeaves = Set.toList $ Set.fromList
        [ lv | (facts, returned) <- ends, (_, Just lv) <- leftoversAt ctx facts (Set.map placeObject returned) ]
    , suUses = []
    , suGives = if null endFacts then [] else
        [ Gives root steps (Set.toList srcs)
        | (pl, (root, steps)) <- givenHere
        , Just srcs <- [Set.unions <$> traverse (\fs -> sourcesOf ctx fs (valueAt ctx fs pl)) endFacts]
        -- A place with only its own value from the start tells a caller
        -- nothing. Other ways may need it, though.
        , srcs /= Set.singleton (FromStart root steps []) || (root, steps) `elem` others
        ]
        -- Places given on other ways only keep start values here.
        ++ [ Gives root steps [FromStart root steps []] | (root, steps) <- nubOrd others, (root, steps) `notElem` map snd givenHere ]
    , suWhole = case endFacts of
        [] -> []
        fss -> foldr1 (\a b -> filter (`elem` b) a)
            [ nubOrd [ key | (pl@(Place t _), ks) <- Map.toList (fWhole fs), Set.notMember 0 ks, strongTarget t, Just key <- [placeFromRoot ctx pl] ] | fs <- fss ]
    , suReturns = Nothing
    , suUnlinks = [ u | u@(_, k, _) <- cxUnlinks ctx, any (\fr -> fsParam fr == k && null (fsSteps fr)) frees ]
    , suMoves = nubOrd
        [ key
        | fs <- endFacts, o <- Set.toList (fRelocated fs), Map.notMember o (fFreed fs)
        , Just key <- [fromParam ctx o]
        ]
    , suWays = []
    }
  where
    givenHere = nubOrd [ (pl, key) | fs <- endFacts, pl <- Map.keys (fPoints fs), holdsPointer (placeType ctx pl), Just key <- [placeFromRoot ctx pl] ]
    frees = Set.toList $ Set.fromList
        [ Frees k steps (freedAs facts t) (unlessNull (Set.map placeObject returned) d)
        | (facts, returned) <- ends
        , Facts{} <- [facts]
        , (t, d) <- Map.toList (fFreed facts)
        , Just (k, steps) <- [fromParam ctx t]
        ]
    endFacts = [ fs | (fs@Facts{}, _) <- ends ]
    -- The type of a freed object, or else of a pointer into it, which a
    -- cast of a void pointer gives.
    freedAs facts t = fromMaybe "" $ listToMaybe $ filter (/= "") $
        maybe [] pure (targetType ctx t)
        ++ [ ty | (pl, pt) <- Map.toList (fPoints facts), Set.member t (objectsOf pt), Just ty <- [placeType ctx pl >>= pointee (cxEnv ctx)] ]

-- | The memory some memory is a copy of, and what that is a copy of in turn.
copiesOf :: Facts -> Target -> Set Target
copiesOf Unreached _ = Set.empty
copiesOf facts t0 = go Set.empty [t0]
  where
    go seen [] = Set.delete t0 seen
    go seen (t : rest)
        | Set.member t seen = go seen rest
        | otherwise = go (Set.insert t seen) (Set.toList (Map.findWithDefault Set.empty t (fCopied facts)) ++ rest)

-- | Memory a call in the function made.
madeHere :: Target -> Bool
madeHere = \case
    Made _  -> True
    Given{} -> True
    Older t -> madeHere t
    _       -> False

-- | The values of a pointer in terms a caller can use, if there are any.
sourcesOf :: Ctx Text -> Facts -> Pointer -> Maybe (Set Source)
sourcesOf ctx facts value = Set.fromList . concat <$> traverse source (Set.toList (ptTargets value))
  where
    -- New memory a copy of memory a caller can't name is new to it.
    source (Place o off)
        | madeHere o = Just $ case partitionCopies (filter (not . madeHere) (Set.toList (copiesOf facts o))) of
            (named, unnamed) -> [ CopyOf root steps | (root, steps) <- named ] ++ [ New | null named || unnamed ]
        | otherwise = (\(root, steps) -> [FromStart root steps (map (callerStep ctx) off)]) <$> fromRoot ctx o
    partitionCopies os = (mapMaybe (fromRoot ctx) os, any (isNothing . fromRoot ctx) os)

-- | Whether a free only holds where the result isn't null: the end returns
-- the memory, and a null result keeps the old memory.
unlessNull :: Set Target -> Dangling -> Bool
unlessNull returned = \case
    Dangling _ (Just u) -> Set.member u returned
    Dangling _ Nothing  -> False

-- | The places left at an end of a function: places reachable from the
-- parameters, the globals or the memory returned that still point into freed objects, but for
-- places in freed objects or in the function's own variables. Each comes
-- as a place a caller can name, where there's one.
leftoversAt :: Ctx Text -> Facts -> Set Target -> [(Text, Maybe Leaves)]
leftoversAt _ Unreached _ = []
leftoversAt ctx facts returned = nubOrd
    [ (describePlace ctx pl, (\(k, steps) -> Leaves k steps (unlessNull returned d)) <$> placeFromParam ctx pl)
    | (pl@(Place t _), d) <- candidates
    , not (onStack t)
    , not (freedForGood facts t)
    , reachable t
    ]
  where
    candidates =
        [ (pl, d) | (pl, pt) <- Map.toList (fPoints facts), d <- Set.toList (ptDangling pt) ]
        ++ [ (pl, d) | (pl, pt) <- Map.toList (fMoved facts), d <- Set.toList (ptDangling pt) ]
        -- The places of a copy with no new value are left as in the sources.
        ++ [ (pl, d)
           | t <- Map.keys (fCopied facts), let sources = copiesOf facts t
           , (Place o s, pt) <- Map.toList (fPoints facts), Set.member o sources
           , let pl = Place t s, Map.notMember pl (fPoints facts), d <- Set.toList (ptDangling pt)
           ]
    onStack = \case
        Frame v -> Map.notMember v (envGlobals (cxEnv ctx))
        _       -> False
    starts = Set.fromList (map Frame (cxParams ctx ++ [ g | (Path g [], _) <- cxPlaces ctx, Map.member g (envGlobals (cxEnv ctx)) ])) <> returned
    reached = reachedFrom facts starts
    reachable t = any (`Set.member` reached) (ledFrom t)

-- | Writes a place in C, following the object back to where it comes from.
-- Memory a call gave a place is written through that place. Memory a call
-- returns has no name in C: it's written by the call.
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
    -- Write the place that got the memory as the caller names it.
    given pos root steps = do
        (_, _, args) <- Map.lookup pos (cxCalls ctx)
        calleeNumber (cxTypes ctx) args root steps

-- | The steps from a pointer to a place in the object: an element, or a
-- part.
through :: [Step] -> [Step]
through = \case
    s@(Index{} : _) -> s
    s               -> Deref : s

-- | An object as a place a caller can name: by parameter and the steps to
-- the place holding a pointer to the object at the start. No steps name
-- the object the parameter points into. An element at an index the
-- function holds, now or before, is at any index for the caller.
fromParam :: Ctx Text -> Target -> Maybe (Int, [Step])
fromParam ctx t = fromRoot ctx t >>= \case
    (Param k, steps) -> Just (k, steps)
    _                -> Nothing

-- | 'fromParam', or from a global.
fromRoot :: Ctx Text -> Target -> Maybe (Root, [Step])
fromRoot ctx = \case
    Stored (Frame v) s 0
        | Just k <- elemIndex v (cxParams ctx) -> Just (Param k, map (callerStep ctx) s)
        | isGlobal ctx v -> Just (Global v, map (callerStep ctx) s)
    Stored t s 0 -> (\(root, steps) -> (root, steps ++ through (map (callerStep ctx) s))) <$> fromRoot ctx t
    Older t@(Stored _ s 0) | any heldIndex s -> fromRoot ctx t
    _ -> Nothing

-- | A place a caller can name: in an object it can, but not a variable of
-- the function, which is its own.
placeFromParam :: Ctx Text -> Place -> Maybe (Int, [Step])
placeFromParam ctx pl = placeFromRoot ctx pl >>= \case
    (Param k, steps) -> Just (k, steps)
    _                -> Nothing

-- | 'placeFromParam', or from a global. A global's own place is one too.
placeFromRoot :: Ctx Text -> Place -> Maybe (Root, [Step])
placeFromRoot ctx (Place t s) = case t of
    Frame v | isGlobal ctx v -> Just (Global v, map (callerStep ctx) s)
    Frame _ -> Nothing
    _ -> (\(root, steps) -> (root, steps ++ through (map (callerStep ctx) s))) <$> fromRoot ctx t

-- | A global, not hidden by a variable of the function.
isGlobal :: Ctx Text -> Text -> Bool
isGlobal ctx v = Map.member v (envGlobals (cxEnv ctx)) && Set.notMember v (cxLocals ctx) && v `notElem` cxParams ctx

-- | A step to an element at an index the function holds.
heldIndex :: Step -> Bool
heldIndex = \case
    Index _ True -> True
    IndexAt{}    -> True
    _            -> False

-- | A step as a caller names it. An element at a parameter the function
-- never changes is at that argument ("#" and its number); at another index
-- the function holds, it's at any index.
callerStep :: Ctx Text -> Step -> Step
callerStep ctx = \case
    Index v True | Set.member v (cxFixed ctx), Just k <- elemIndex v (cxParams ctx) -> Index ("#" <> T.pack (show k)) False
    x | heldIndex x -> Index "*" False
      | otherwise -> x

------------------------------------------------------------------------------
-- The check
------------------------------------------------------------------------------

-- | Uses of pointers that may point into freed memory, in the functions the
-- program defines, with what each function frees found from the others.
-- A function called from code hic doesn't see, or through a pointer, has no
-- caller to take its leftovers. It reports them, as every function reports
-- the leftovers no caller could name.
checkLifetimes :: Sizes -> Nulls -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkLifetimes sizes nulls parsed =
    let effects = sizeSummaries sizes
        files = scopeMacros (desugar parsed)
        nodes = concatMap snd files
        env = collectEnv nodes
        same = sameFacts env (returnedPlaces nodes) nodes
        -- The lists are found from the functions and stores of the program.
        fns = functions env nodes
        stores = storesOf env fns nodes
        lists = linkedLists env fns stores
        qs = queues env fns stores
        fls = flagged env fns
        broken = breaks env fns stores fls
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
        -- A function may be defined more than once.
        breaksIn bs name defn =
            [ (getLexeme n, showNodePlain n, flHolder fl <> "." <> flFirst fl, how)
            | (n, fl, how) <- Map.findWithDefault [] name bs
            , n `elem` subnodes defn
            ]
        held = heldTypes env
        asValues = foldMap usedAsValues nodes
        byNameOnly name = Set.member name (sizeClosed sizes) && Set.notMember name asValues
        least = leastBefore sizes
        fnsWith done =
            [ (file, ctx { cxLeast = Map.findWithDefault Map.empty (file, pos) least, cxNotNull = notNullAt nulls file, cxReturned = notNullReturned nulls file, cxQueues = qs, cxFlagged = fls, cxHolding = nodeFields, cxSwept = sweptIn env fls (cxTypes ctx) defn, cxBreaks = breaksIn broken (cxName ctx) defn, cxAsks = asks, cxTrims = [ (position call, tr) | (call, tr) <- Map.findWithDefault [] (cxName ctx) trimmed ] }, defn)
            | (file, ns) <- files, (ctx, defn) <- concatMap (functionsIn env same lists held effects done) ns
            , let L pos _ _ = cxLoc ctx
            ]
        defs = fnsWith Map.empty
        -- A function defined more than once (for each platform) has the
        -- summary of either definition.
        byName = Map.fromListWith (flip (++)) [ (cxName ctx, [(k, def)]) | (k, def@(_, ctx, _)) <- zip [0 :: Int ..] defs ]
        callsOf ds = nubOrd [ f | (_, (_, _, defn)) <- ds, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes defn ]
        analyse done (file, ctx0, defn) =
            let (ctx, cfg, stmts) = analysed ctx0 { cxDone = done } defn
            in (file, ctx, cfg, stmts, summaryOf ctx cfg stmts)
        analyseAll done names = [ (name, [ (k, analyse done def) | (k, def) <- Map.findWithDefault [] name byName ]) | name <- names ]
        summarised done as = foldl' (\acc (name, ds) -> Map.insert name (foldr1 eitherSummary [ su | (_, (_, _, _, _, su)) <- ds ]) acc) done as
        -- We analyse a function after the functions it calls. Functions
        -- calling each other are analysed again until no summary changes,
        -- a few times at most. Past that many times, they're analysed once
        -- more with the last summaries.
        settle (results, done) = \case
            AcyclicSCC name -> let as = analyseAll done [name] in (as : results, summarised done as)
            CyclicSCC names -> rounds (6 :: Int) names done results
        rounds n names done results =
            let as = analyseAll done names
                done' = summarised done as
            in if all (\name -> Map.lookup name done == Map.lookup name done') names then (as : results, done')
               else if n <= 1 then (analyseAll done' names : results, done')
               else rounds (n - 1) names done' results
        groups = stronglyConnComp [ (name, name, callsOf ds) | (name, ds) <- Map.toList byName ]
        analyses = map snd (sortOn fst (concatMap snd (concat (fst (foldl' settle ([], Map.empty) groups)))))
    in concat
        [ [ ErrorInfo (flLoc fl) [InFile file] (MayBeFreed (flWhat fl) (flUse fl)) [] | fl <- failuresOf stmts ]
          ++ [ ErrorInfo loc [InFile file] (FreedOnList what flag) [] | (loc, what, flag) <- nubOrd [ (loc, what, flag) | (_, _, evs) <- stmts, Unshown loc what flag <- evs ] ]
          ++ [ ErrorInfo loc [InFile file] (BreaksList what list how) [] | (loc, what, list, how) <- nubOrd (cxBreaks ctx) ]
          ++ [ ErrorInfo (Just (cxLoc ctx)) [InFile file] (LeftFreed what (cxName ctx)) []
             | what <- nubOrd
                 [ what
                 | (facts, returned, _) <- snd (endsOf ctx cfg stmts)
                 , (what, lv) <- leftoversAt ctx facts (Set.map placeObject returned)
                 , isNothing lv || not (byNameOnly (cxName ctx))
                 ]
             ]
        | (file, ctx, cfg, stmts, _) <- analyses
        ]

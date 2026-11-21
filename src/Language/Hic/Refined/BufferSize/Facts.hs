{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE StrictData        #-}

-- | What's known at a point in a function: where pointers point, bounds of
-- integer variables, and sums of them known to be at least a bound.
module Language.Hic.Refined.BufferSize.Facts
    ( Lin (..)
    , linConstant
    , linVar
    , linPlus
    , linScale
    , linMinus
    , linMentions
    , Size (..)
    , elements
    , strided
    , atStart
    , Pointer (..)
    , offsetVar
    , noneVar
    , nullVar
    , entryVar
    , beforeVar
    , wrapVar
    , Facts (Unreached, Facts, fPointers, fInts, fLinear, fIneqs, fDefs)
    , noFacts
    , mapRanges
    , addSums
    , normalise
    , substitute
    , lowerLin
    , lowerLinUpTo
    , upperLin
    , boundsIn
    , provedLower
    , provedNonNegative
    , rangeOfLin
    , lowerBound
    , advance
    , arrayOrigin
    , joinFacts
    , joinLoopFacts
    , joinPointer
    , widenFacts
    , widenFactsKeeping
    , keepingEntry
    , same
    , forgetInt
    , forgetVar
    , setRange
    , setLinear
    , addIneq
    , settle
    , equate
    , setIntLin
    , moveInt
    , setPointer
    , withPointers
    , setNewPointer
    , comparableOrigin
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (foldM, (>=>))
import           Data.Containers.ListUtils                (nubOrd)
import qualified Data.IntMap                              as IntMap
import qualified Data.IntSet                              as IntSet
import qualified Data.List                                as List
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Integers
import           Text.Read                                (readMaybe)

-- | A sum of integer variables, each with a coefficient, plus a constant.
data Lin = Lin
    { linVars  :: Map Text Integer
    , linConst :: Integer
    }
    deriving (Show, Eq, Ord)

linConstant :: Integer -> Lin
linConstant = Lin Map.empty

linVar :: Text -> Lin
linVar v = Lin (Map.singleton v 1) 0

linPlus :: Lin -> Lin -> Lin
linPlus (Lin a c) (Lin b d) = Lin (Map.filter (/= 0) (Map.unionWith (+) a b)) (c + d)

linScale :: Integer -> Lin -> Lin
linScale k (Lin a c) = Lin (Map.filter (/= 0) (Map.map (* k) a)) (k * c)

linMinus :: Lin -> Lin -> Lin
linMinus a b = linPlus a (linScale (-1) b)

linMentions :: Text -> Lin -> Bool
linMentions v = Map.member v . linVars

-- | At least how many elements a pointer has.
data Size
    = Size Lin
    | Strided Text Lin
      -- ^ So many times what an integer variable says, which is at least
      -- 0: a buffer of so many elements of that many bytes each. Only its
      -- own checks know it, so everything else takes it as unknown.
    | NullPointer
      -- ^ Says nothing about size: whether it may be null is the
      -- nullability check's.
    deriving (Show, Eq)

elements :: Integer -> Size
elements = Size . linConstant

-- | Where a pointer variable points: into a buffer, from a position in it
-- (its origin) that has at least so many elements after it. How far the
-- pointer is from there is the integer variable 'offsetVar'.
data Pointer = Pointer
    { ptOrigin :: Text
    , ptBase   :: Size
    }
    deriving (Show, Eq)

offsetVar :: Text -> Text
offsetVar p = p <> "@"

-- | Whether a variable is still the number for none ('unlessNone'): its
-- z, if what was said of them is as it was.
-- | The variable that says whether a sum given to a variable wrapped round
-- (1) or not (0): the variable is the sum less that many times the type's
-- size.
wrapVar :: Text -> Text
wrapVar v = v <> "#wrapped"

-- | Of a pointer variable given what a call returns: 1 where it's nullptr,
-- else 0 ('nonNullGiven').
nullVar :: Text -> Text
nullVar p = p <> "#null"

-- | What a place a function stores to was where it started
-- ('madeChanges').
entryVar :: Text -> Text
entryVar n = n <> "#entry"

-- | What a place was before the call in a statement that says how it
-- changes it ('envMadeChanges').
beforeVar :: Text -> Text
beforeVar n = n <> "#before"

noneVar :: Text -> Integer -> Text
noneVar v k = v <> "=" <> T.pack (show k)

-- | The variable and number a 'noneVar' is of.
noneOf :: Text -> Maybe (Text, Integer)
noneOf z = case T.breakOnEnd "=" z of
    (pre, k) | Just v <- T.stripSuffix "=" pre, not (T.null v), Just n <- readMaybe (T.unpack k) -> Just (v, n)
    _ -> Nothing

-- | Whether an integer variable is a pointer's 'offsetVar'.
isOffsetVar :: Text -> Bool
isOffsetVar = T.isSuffixOf "@"

-- | What's known at a point, with what bounds are found from ('Derived').
-- The constructor isn't exported: every change goes through 'fromKnown',
-- or keeps what was found where that can't have changed, so the two always
-- go together.
data Facts
    = Unreached
    | Reached Known ~Derived

-- | What's known, without what's found from it.
data Known = Known
    { kPointers :: Map Text Pointer
    , kInts     :: Map Text Range
    , kLinear   :: Map Text (Text, Integer)
      -- ^ Integer variables known to be another one plus a constant.
    , kIneqs    :: Map (Map Text Integer) Integer
      -- ^ Sums of integer variables (with coefficients) known to be at
      -- least a bound.
    , kDefs     :: Map Text Lin
      -- ^ Integer variables known to be a sum of more than one other.
      -- The sums known of them say it too: this is to work out bounds
      -- with, and goes when any of them changes.
    }
    deriving (Show, Eq)

pattern Facts :: Map Text Pointer -> Map Text Range -> Map Text (Text, Integer) -> Map (Map Text Integer) Integer -> Map Text Lin -> Facts
pattern Facts{fPointers, fInts, fLinear, fIneqs, fDefs} <- Reached (Known fPointers fInts fLinear fIneqs fDefs) _

{-# COMPLETE Unreached, Facts #-}

instance Eq Facts where
    Unreached == Unreached     = True
    Reached a _ == Reached b _ = a == b
    _ == _                     = False

instance Show Facts where
    showsPrec _ Unreached     = showString "Unreached"
    showsPrec d (Reached k _) = showsPrec d k

-- | What bounds of sums are found from, worked out once for the facts it's
-- with, and only when asked for: the known sums in the terms a sum asked of
-- is put in (as they are, and with definitions put in), and of each
-- variable the times over it is in a known sum. It takes only the sums, the
-- definitions, the variables made from others and those with one value.
data Derived = Derived
    { dDirect    :: ~KnownSums
    , dThrough   :: ~KnownSums
    , dManyTimes :: ~(Map Text [Integer])
    }

-- | Known sums g >= b, numbered in order, and of each variable the sums
-- that may have it in.
data KnownSums = KnownSums (IntMap.IntMap (Map Text Integer, Integer)) (Map Text IntSet.IntSet)

fromKnown :: Known -> Facts
fromKnown k = let facts = Reached k (derive facts) in facts

-- | Facts with what's known changed, and what's found from it again.
withKnown :: (Known -> Known) -> Facts -> Facts
withKnown _ Unreached     = Unreached
withKnown f (Reached k _) = fromKnown (f k)

-- | Facts with pointers changed: what's found from them stays, as no bound
-- of a sum comes from a pointer.
withPointers :: (Map Text Pointer -> Map Text Pointer) -> Facts -> Facts
withPointers _ Unreached     = Unreached
withPointers f (Reached k d) = Reached k { kPointers = f (kPointers k) } d

derive :: Facts -> Derived
derive facts = Derived
    { dDirect = knownSums (normalise facts) (madeOf facts) facts
    , dThrough = knownSums (expanded facts) (madeOf facts >=> partsOf facts >=> partsOf facts >=> madeOf facts) facts
    , dManyTimes = Map.fromListWith (++) [ (x, [n]) | g <- Map.keys (fIneqs facts), (x, n) <- Map.toList g, abs n > 1 ]
    }

-- | The known sums in the terms a function puts them in, each under the
-- variables that may stand for those in it after.
knownSums :: (Lin -> Lin) -> (Text -> [Text]) -> Facts -> KnownSums
knownSums norm into facts = KnownSums
    (IntMap.fromDistinctAscList (zip [0 ..] (map snd entries)))
    (Map.fromListWith IntSet.union [ (v, IntSet.singleton i) | (i, (vs, _)) <- zip [0 ..] entries, v <- vs ])
  where
    entries = [ (concatMap into (Map.keys g), (g', b - gc)) | (g, b) <- Map.toList (fIneqs facts), let Lin g' gc = norm (Lin g 0) ]

-- | A sum with the definitions put in, twice over.
expanded :: Facts -> Lin -> Lin
expanded facts = normalise facts . substitute defined . substitute defined . normalise facts
  where
    defined v = Map.findWithDefault (linVar v) v (fDefs facts)

madeOf :: Facts -> Text -> [Text]
madeOf facts v = [maybe v fst (Map.lookup v (fLinear facts))]

partsOf :: Facts -> Text -> [Text]
partsOf facts v = maybe [v] (Map.keys . linVars) (Map.lookup v (fDefs facts))

noFacts :: Facts
noFacts = fromKnown (Known Map.empty Map.empty Map.empty Map.empty Map.empty)

-- | Facts with each integer variable's bounds changed.
mapRanges :: (Text -> Range -> Range) -> Facts -> Facts
mapRanges f = withKnown (\k -> k { kInts = Map.mapWithKey f (kInts k) })

-- | Facts with sums known to be at least a bound, of those nothing was
-- known of yet.
addSums :: Map (Map Text Integer) Integer -> Facts -> Facts
addSums sums = withKnown (\k -> k { kIneqs = Map.union (kIneqs k) sums })

-- | A sum with what's known exactly put in: a variable made from another
-- (v = w + c) as that one, a variable with one value as the value. Only
-- for working out bounds: a sum kept as a fact stays as written.
normalise :: Facts -> Lin -> Lin
normalise Unreached l = l
normalise facts l
    -- Nothing to put in: as it is.
    | all (\(v, n) -> n /= 0 && Map.notMember v (fLinear facts) && not (exact v)) (Map.toList (linVars l)) = l
    | otherwise = substitute known (substitute made l)
  where
    exact v = case Map.lookup v (fInts facts) of
        Just (Range (Just lo) (Just hi)) -> lo == hi
        _                                -> False
    made v = case Map.lookup v (fLinear facts) of
        Just (w, d) -> linPlus (linVar w) (linConstant d)
        Nothing     -> linVar v
    known v = case Map.lookup v (fInts facts) of
        Just (Range (Just lo) (Just hi)) | lo == hi -> linConstant lo
        _                                           -> linVar v

substitute :: (Text -> Lin) -> Lin -> Lin
substitute f (Lin vars c) = foldl' (\acc (v, k) -> linPlus acc (linScale k (f v))) (linConstant c) (Map.toList vars)

-- | The least a sum can be: from the bounds of its variables, or from a
-- known sum and the bounds of what's left. A variable that is a sum of
-- others is tried as itself, and as that sum. What it takes from the facts
-- is worked out once for them ('Derived').
lowerLin :: Facts -> Lin -> Maybe Integer
lowerLin facts = \l -> case lows l of
    []     -> Nothing
    bounds -> Just (maximum bounds)
  where
    lows = lowerBounds facts

-- | The least a sum can be, as 'lowerLin', or a number if it's known to be
-- at least that: what's past that isn't looked for.
lowerLinUpTo :: Facts -> Integer -> Lin -> Maybe Integer
lowerLinUpTo facts = \most l -> case lows l of
    []                          -> Nothing
    bounds | any (>= most) bounds -> Just most
           | otherwise          -> Just (maximum bounds)
  where
    lows = lowerBounds facts

-- | Bounds a sum is known to be at least ('lowerLin'), those quickest to
-- find first.
lowerBounds :: Facts -> Lin -> [Integer]
lowerBounds Unreached = const []
lowerBounds facts@(Reached _ d) = \l -> unscaled l ++ [ b `ceilDiv` s | s <- scales l, b <- unscaled (linScale s l) ]
  where
    direct = lowerWith (normalise facts) (dDirect d) facts
    throughDefs = lowerWith (expanded facts) (dThrough d) facts
    unscaled x
        | Map.null (fDefs facts) = direct x
        | otherwise = direct x ++ throughDefs x
    -- For one variable, a known sum with it so many times over, which only
    -- l that many times over can take whole: l >= b / s.
    scales l = case Map.toList (linVars l) of
        [(x, m)] -> nubOrd [ q | n <- Map.findWithDefault [] x (dManyTimes d), (q, 0) <- [n `quotRem` m], q > 1 ]
        _        -> []

-- | A whole number divided by one above 0, rounded up.
ceilDiv :: Integer -> Integer -> Integer
ceilDiv b s = negate (negate b `div` s)

-- | Bounds a sum is known to be at least, with the known sums in the terms
-- a function puts sums in: from the bounds of its variables first, then a
-- known sum and the bounds of what's left, then two.
lowerWith :: (Lin -> Lin) -> KnownSums -> Facts -> Lin -> [Integer]
lowerWith norm (KnownSums sums byVar) facts = \l ->
    let Lin vars c = norm l
        -- Known sums g >= b in the same terms as l, each so many times
        -- over as takes a variable out of what's left of l: one, or one and
        -- then another, and the bounds of what's left after them.
        -- Only a sum that may share a variable with what's left.
        taken left among = [ (k * b, minus left k g)
                           | i <- IntSet.toAscList among
                           , let (g, b) = sums IntMap.! i
                           , k <- take 1 [ q | (x, n) <- Map.toList g, Just m <- [Map.lookup x left], (q, 0) <- [m `quotRem` n], q > 0 ] ]
        once = taken vars (sharing vars)
        fromSums = [ b1 + r | (b1, left1) <- once, Just r <- [fromRanges left1] ]
            ++ [ b1 + r | (b1, left1) <- once, r <- afterAnother left1 ]
        candidates = maybe fromSums (: fromSums) (fromRanges vars)
    in map (+ c) candidates
  where
    sharing left = IntSet.unions [ is | v <- Map.keys left, Just is <- [Map.lookup v byVar] ]
    -- The bounds of what's left after another sum, from those of what's
    -- left before it: only the variables of that sum change. A variable with
    -- no bound in the way it counts has to be in that sum.
    afterAnother left =
        let unbounded = [ v | (v, k) <- Map.toList left, isNothing (bound (v, k)) ]
            before = sum (mapMaybe bound (Map.toList left))
            among = case unbounded of
                [] -> sharing left
                _  -> foldr1 IntSet.intersection [ Map.findWithDefault IntSet.empty v byVar | v <- unbounded ]
            change k acc (v, n) =
                let old = Map.findWithDefault 0 v left
                    new = old - k * n
                    acc' = acc - (if old /= 0 then fromMaybe 0 (bound (v, old)) else 0)
                in if new == 0 then Just acc' else (acc' +) <$> bound (v, new)
        in [ k * b + r
           | i <- IntSet.toAscList among
           , let (g, b) = sums IntMap.! i
           , k <- take 1 [ q | (x, n) <- Map.toList g, Just m <- [Map.lookup x left], (q, 0) <- [m `quotRem` n], q > 0 ]
           , Just r <- [foldM (change k) before (Map.toList g)]
           ]
    -- The rest of a sum after k times another, without the variables that
    -- cancel.
    minus left k g = Merge.merge (Merge.mapMaybeMissing (const nonZero))
        (Merge.mapMaybeMissing (\_ n -> nonZero (negate k * n)))
        (Merge.zipWithMaybeMatched (\_ m n -> nonZero (m - k * n)))
        left g
    nonZero n = if n == 0 then Nothing else Just n
    fromRanges vs = sum <$> traverse bound (Map.toList vs)
    bound (v, k) =
        let Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
        in (* k) <$> (if k > 0 then lo else hi)

upperLin :: Facts -> Lin -> Maybe Integer
upperLin facts l = negate <$> lowerLin facts (linScale (-1) l)

-- | Sums only of the variables allowed that a sum is known to be at most:
-- all that's known of the others, taken out of what's known together
-- ('eliminated'), but the most the others can be, which gives only loose
-- sums (no better than the numbers they're bounded by) and many of them.
-- The first is no bigger than the others
-- where the facts show one; else sums come before numbers, which say only
-- what bounds the facts give, those with the least number in them first (a
-- type's bounds put in make a sum looser, not tighter), then those the
-- facts bound least.
boundsIn :: (Text -> Bool) -> Facts -> Lin -> [Lin]
boundsIn _ Unreached _ = []
boundsIn allowed facts@Facts{} target =
    maybe [] (ordered . List.nub . concatMap bound) (eliminated keep (d : linScale (-1) d : system (not . keep) facts (linVars t)))
  where
    t = normalise facts target
    z = "#bound"
    -- z is the sum: z - t >= 0 and t - z >= 0.
    d = linVar z `linMinus` t
    keep v = v == z || allowed v
    -- -a * z + r >= 0 says z <= r / a, a sum where a is 1.
    bound (Lin vars c) = case Map.lookup z vars of
        Just (-1) -> [Lin (Map.delete z vars) c]
        _         -> []
    up l = negate <$> lowerLin facts (linScale (-1) l)
    ordered ls =
        let least = [ a | a <- ls, all (\b -> a == b || maybe False (<= 0) (up (a `linMinus` b))) ls ]
            rest = List.sortOn (\a -> (abs (linConst a), maybe (1 :: Int, 0) (\hi -> (0, hi)) (up a))) (filter (`notElem` least) ls)
        in least ++ filter (not . Map.null . linVars) rest ++ filter (Map.null . linVars) rest

-- | The least a sum can be, as 'lowerLin', or a little more where all
-- that's known together shows it ('provedNonNegative'): what a sum of
-- places a function leaves is at least, which only its locals may show.
provedLower :: Facts -> Lin -> Maybe Integer
provedLower facts l = raise (1 :: Int) (lowerLin facts l)
  where
    raise n b
        | n > mostRaised = b
        | otherwise =
            let next = maybe 0 (+ 1) b
            in if provedNonNegative facts (l `linMinus` linConstant next) then raise (n + 1) (Just next) else b
    mostRaised = 2

-- | Whether a sum is known to be at least 0: from one sum known and the
-- bounds of what's left, else from all that's known of what's in it
-- together, which can't hold with it less than 0 ('eliminated').
provedNonNegative :: Facts -> Lin -> Bool
provedNonNegative Unreached _ = True
provedNonNegative facts@Facts{} l0 =
    maybe False (>= 0) (lowerLin facts l0)
    || any (\sys -> isNothing (eliminated (const False) (Lin (linVars (linScale (-1) l)) (negate (linConst l) - 1) : sys)))
           [system (const True) facts (linVars l), system (const False) facts (linVars l)]
  where
    l = normalise facts l0

-- | What's known of some variables and those they're known against, as
-- sums each at least 0: the sums known, what's defined as a sum both ways,
-- and the bounds of each variable, but the most those given can be.
system :: (Text -> Bool) -> Facts -> Map Text Integer -> [Lin]
system _ Unreached _ = []
system noMost facts@Facts{} start = sums ++ concatMap bounds (Set.toList vars)
  where
    known = [ l | (g, b) <- Map.toList (fIneqs facts), let l = normalise facts (Lin g (negate b)), not (most l) ]
        ++ concat [ [d `linMinus` linVar v, linVar v `linMinus` d] | (v, d0) <- Map.toList (fDefs facts), let d = normalise facts d0 ]
    -- Those reached from the variables through what's known.
    (sums, vars) = reach (Map.keysSet start) known
    reach seen ls =
        let (near, far) = List.partition (any (`Set.member` seen) . Map.keys . linVars) ls
            seen' = seen <> Set.fromList (concatMap (Map.keys . linVars) near)
        in if null near || Set.size seen' > maxVars then (near, seen') else let (more, vs) = reach seen' far in (near ++ more, vs)
    maxVars = 24
    -- A sum of one variable is a bound of it.
    most (Lin vs _) = case Map.toList vs of
        [(v, n)] -> n < 0 && noMost v
        _        -> False
    bounds v = case Map.findWithDefault unknownRange v (fInts facts) of
        Range lo hi -> [ linVar v `linMinus` linConstant b | Just b <- [lo] ] ++ [ linConstant b `linMinus` linVar v | not (noMost v), Just b <- [hi] ]

-- | What sums each at least 0 say of the variables kept, with the others
-- taken out one at a time (Fourier and Motzkin's way: each where one is
-- more with each where it's less, so it goes); nothing where they can't
-- all hold. Where there'd be too many, what's left is dropped, which only
-- says less.
eliminated :: (Text -> Bool) -> [Lin] -> Maybe [Lin]
eliminated keep = go . tidy
  where
    maxSums = 160
    go ls
        | any contradiction ls = Nothing
        | otherwise = case [ v | v <- List.nub (concatMap (Map.keys . linVars) ls), not (keep v) ] of
            []  -> Just ls
            vs  -> go (tidy (out (List.minimumBy (\a b -> compare (cost a) (cost b)) vs)))
      where
        cost v = let (p, n) = signs v in length p * length n
        signs v = (filter ((> 0) . coef v) ls, filter ((< 0) . coef v) ls)
        out v =
            let (p, n) = signs v
            in filter ((== 0) . coef v) ls ++ [ linScale (negate (coef v b)) a `linPlus` linScale (coef v a) b | a <- p, b <- n ]
    coef v = Map.findWithDefault 0 v . linVars
    contradiction (Lin vars c) = Map.null vars && c < 0
    -- Each divided by what its coefficients share, without those that
    -- always hold, and of those of the same variables only the tightest;
    -- so many, those of the least numbers (what isn't a type's bounds put
    -- in) and fewest variables kept.
    tidy = take maxSums . List.sortOn (\(Lin vars c) -> (abs c, Map.size vars)) . map (uncurry Lin) . Map.toList
        . Map.fromListWith min . map (\(Lin vars c) -> (vars, c)) . filter (not . trivial) . map reduce
    trivial (Lin vars c) = Map.null vars && c >= 0
    reduce l@(Lin vars c) = case Map.elems vars of
        [] -> l
        ks -> let g = foldr1 gcd (map abs ks) in if g <= 1 then l else Lin (Map.map (`div` g) vars) (c `div'` g)
    -- Rounding down keeps it a consequence for whole numbers.
    div' a b = floor (fromIntegral a / fromIntegral b :: Rational)

rangeOfLin :: Facts -> Lin -> Range
rangeOfLin facts l = Range (low l) (negate <$> low (linScale (-1) l))
  where
    low = lowerLin facts

lowerBound :: Facts -> Size -> Maybe Integer
lowerBound facts = \case
    Size l      -> lowerLin facts l
    Strided _ _ -> Nothing
    NullPointer -> Nothing

-- | Takes elements off a size, for a pointer moved forward by an amount of
-- which only the bounds are known.
advance :: Range -> Size -> Maybe Size
advance r size = do
    k <- rHigh r
    lo <- rLow r
    if lo < 0 then Nothing else case size of
        Size l      -> Just (Size (l `linMinus` linConstant k))
        Strided _ _ -> Nothing
        NullPointer -> Nothing

-- | The origin of an array variable's buffer: the array itself.
arrayOrigin :: Text -> Text
arrayOrigin v = v <> "#"

-- | Facts that hold on both sides. A pointer's size may be one of the
-- sums the hints give for it (a buffer field's length field).
joinFacts :: (Text -> [Lin]) -> Facts -> Facts -> Facts
joinFacts _ Unreached b = b
joinFacts _ a Unreached = a
joinFacts hints a b =
    let ints = Map.intersectionWith hull (fInts a) (fInts b)
        linear = Map.mapMaybe id (Map.intersectionWith same (fLinear a) (fLinear b))
        -- A sum known on one side (or a variable made from another) holds
        -- after the join if the other side knows at least something of it.
        made fs = Set.fromList (concat [ [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] | (v, (w, _)) <- Map.toList (fLinear fs) ])
        -- A sum on one side of a variable another is made from there, or
        -- made from, is one of the other too, for one that comes in
        -- differently from each side: what a loop found is its index, and
        -- what that's known to be.
        renamed fs = Set.fromList
            [ Map.insert to n (Map.delete from g)
            | g <- Map.keys (fIneqs fs)
            , (v, (w, _)) <- Map.toList (fLinear fs)
            , (from, to) <- [(w, v), (v, w)]
            , Map.lookup to (fInts a) /= Map.lookup to (fInts b)
            , Just n <- [Map.lookup from g]
            , Map.notMember to g
            ]
        -- Where a variable isn't the number for none on one side, what's
        -- known of it there holds with its 'noneVar' z: v <= u is
        -- v <= u + (k + 1) * z, if the other side knows that much of it.
        lifted x y = Set.fromList
            [ Map.insert z (k + 1) g
            | (z, r) <- Map.toList (fInts x)
            , r == exactly 0
            , Just (v, k) <- [noneOf z]
            , Map.member z (fInts y)
            , g <- Map.singleton v (-1) : [ g' | g' <- Set.toList sums, Map.lookup v g' == Just (-1), Map.notMember z g' ]
            ]
        sums = Map.keysSet (fIneqs a) <> Map.keysSet (fIneqs b) <> made a <> made b <> renamed a <> renamed b
        -- What's known on one side past what's known on the other isn't
        -- looked for.
        ineqs = Map.fromList
            [ (g, min x y)
            | g <- Set.toList (sums <> lifted a b <> lifted b a)
            , let known = Map.lookup g (fIneqs b)
            , Just x <- [Map.lookup g (fIneqs a) <|> maybe lowA lowAUpTo known (Lin g 0)]
            , Just y <- [known <|> lowB x (Lin g 0)]
            ]
        lowA = lowerLin a
        lowAUpTo = lowerLinUpTo a
        lowB = lowerLinUpTo b
        defs = Map.mapMaybe id (Map.intersectionWith same (fDefs a) (fDefs b))
        -- The same, for a variable made from another on one side only, when
        -- its range is the same on both sides and the other side has a sum
        -- of the two. hic keeps such a sum only where it says more than the
        -- ranges.
        madeOnce fs other = Set.fromList
            [ Map.insert v n (Map.delete w g)
            | (v, (w, _)) <- Map.toList (fLinear fs)
            , Map.lookup v (fInts a) == Map.lookup v (fInts b)
            , Map.notMember v (fLinear other)
            , any (\k -> Map.member v k && Map.member w k) (Map.keys (fIneqs other))
            , g <- Map.keys (fIneqs fs)
            , Just n <- [Map.lookup w g]
            , Map.notMember v g
            ]
        ranged = fromKnown (Known Map.empty ints linear Map.empty defs)
        onceMade = Map.fromList
            [ (g, d)
            | g <- Set.toList ((madeOnce a b <> madeOnce b a) `Set.difference` sums)
            , Just x <- [lowA (Lin g 0)]
            , Just y <- [lowB x (Lin g 0)]
            , let d = min x y
            , maybe True (< d) (lowerLin ranged (Lin g 0))
            ]
        joined = fromKnown (Known Map.empty ints linear (Map.union ineqs onceMade) defs)
        pointers = Map.toList (Map.intersectionWith (,) (fPointers a) (fPointers b))
    in foldl' (joinPointer hints a b) joined pointers

-- | Facts that hold on both sides where a loop goes back to. Two variables
-- that come in differently from each side may still be as far apart on
-- both, or one so many times as far as the other has moved: what a loop's
-- count, or a cursor moved by a step each time, is to its index.
joinLoopFacts :: (Text -> [Lin]) -> [(Text, Text, Integer)] -> Facts -> Facts -> Facts
joinLoopFacts hints guesses a b = case joinFacts hints a b of
    joined@Facts{} | Facts{} <- a, Facts{} <- b ->
        let moved = [ v | (v, r) <- Map.toList (fInts a), maybe False (/= r) (Map.lookup v (fInts b)) ]
            point fs v = case Map.lookup v (fInts fs) of
                Just (Range (Just x) (Just y)) | x == y -> Just x
                _                                       -> Nothing
            -- u - k * w, from how far each moved between the sides: as far
            -- apart, or, for a pointer and what's left of its length,
            -- adding up to the same (one up as the other goes down).
            steps u w = (u, w, 1) : [ (u, w, -1) | any isOffsetVar [u, w] ] ++
                [ step
                | Just ua <- [point a u], Just ub <- [point b u], Just wa <- [point a w], Just wb <- [point b w]
                , (x, dx, y, dy) <- [(u, ub - ua, w, wb - wa), (w, wb - wa, u, ub - ua)]
                , dy /= 0
                , (k, 0) <- [dx `quotRem` dy]
                , abs k > 1
                , let step = (x, y, k)
                ]
            apart = Map.fromList
                [ (g, min p q)
                | (u : ws) <- List.tails moved
                , w <- ws
                , (x, y, k) <- steps u w
                , g <- [Map.fromList [(x, 1), (y, negate k)], Map.fromList [(x, -1), (y, k)]]
                , Map.notMember g (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                -- Adding up, only as much on both sides: else past p isn't
                -- looked for.
                , Just q <- [(if k == -1 then lowerLin b else lowerLinUpTo b p) (Lin g 0)]
                , k /= -1 || p == q
                ]
            -- What the loop's steps say may stay so far apart: something
            -- moved by at least k each time round, and a counter moved by 1.
            stepped = Map.fromList
                [ (g, min p q)
                | (w, u, k) <- guesses
                , let g = Map.fromList [(w, 1), (u, negate k)]
                , Map.notMember g (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                , Just q <- [lowerLinUpTo b p (Lin g 0)]
                ]
        in withKnown (\k -> k { kIneqs = Map.unions [fIneqs joined, apart, stepped] }) joined
    joined -> joined

-- | A pointer after a join: the same as before if both sides agree where it
-- points; else at a new origin, with as much as both sides knew it had.
joinPointer :: (Text -> [Lin]) -> Facts -> Facts -> Facts -> (Text, (Pointer, Pointer)) -> Facts
joinPointer hints a b acc (p, (pa, pb))
    | pa == pb = withPointers (Map.insert p pa) acc
    -- So many strides from where it starts on each side, or beside
    -- nullptr: as many as both sides have at least.
    | strided (ptBase pa) || strided (ptBase pb) =
        let fromStart facts = atStart facts (linVar (offsetVar p))
            least s x y = case [ c | c <- hints p ++ [x, y], atLeast a x c, atLeast b y c ] of
                c : _ -> Just (Strided s c)
                []    -> Nothing
            base = case (ptBase pa, ptBase pb) of
                (Strided s x, Strided t y) | s == t, fromStart a, fromStart b -> least s x y
                (Strided s x, NullPointer) | fromStart a -> Just (Strided s x)
                (NullPointer, Strided s y) | fromStart b -> Just (Strided s y)
                _ -> Nothing
        in case base of
            Just sz -> setNewPointer p (p <> "#joined") sz (forgetInt (offsetVar p) acc)
            Nothing -> forgetVar p acc
    | otherwise =
        let size facts pt = case ptBase pt of
                Size l      -> Just (normalise facts (l `linMinus` linVar (offsetVar p)))
                Strided _ _ -> Nothing
                NullPointer -> Nothing
            -- A sum of variables both sides have at least as many as: a
            -- hint, or one side's if the other has that many too (a cursor
            -- moved along with its length), else the least both have.
            -- Beside nullptr, what the other side has.
            base = case (size a pa, size b pb) of
                (Nothing, Just y)  -> fitting b y (hints p) <|> kept b y
                (Just x, Nothing)  -> fitting a x (hints p) <|> kept a x
                (Just x, Just y) -> case [ c | c <- hints p ++ lengths x y ++ [x, y], movable c, atLeast a x c, atLeast b y c ] of
                    c : _ -> Just (Size c)
                    []    -> elements <$> (min <$> lowerLin a x <*> lowerLin b y)
                (Nothing, Nothing) -> Just NullPointer
            fitting facts l cs = case [ c | c <- cs, movable c, atLeast facts l c ] of
                c : _ -> Just (Size c)
                []    -> Nothing
            -- A variable that's as many as the elements on each side, where
            -- they're numbers: a length chosen with the pointer.
            lengths (Lin xs m) (Lin ys n)
                | Map.null xs, Map.null ys, m /= n =
                    [ linVar v | (v, r) <- Map.toList (fInts a), r == exactly m, Map.lookup v (fInts b) == Just (exactly n) ]
                | otherwise = []
            -- The pointer starts again from where it is.
            movable = not . linMentions (offsetVar p)
            kept facts l = if movable l then Just (Size l) else elements <$> lowerLin facts l
        in case base of
            Just sz -> setNewPointer p (p <> "#joined") sz (forgetInt (offsetVar p) acc)
            Nothing -> forgetVar p acc

-- | Whether a size is in strides.
strided :: Size -> Bool
strided Strided{} = True
strided _         = False

-- | Whether a sum is known to be at least another.
atLeast :: Facts -> Lin -> Lin -> Bool
atLeast facts l c = maybe False (>= 0) (lowerLin facts (l `linMinus` c))

-- | Whether a pointer's offset is known to be 0: where its buffer starts.
atStart :: Facts -> Lin -> Bool
atStart facts off = atLeast facts off (linConstant 0) && atLeast facts (linConstant 0) off

-- | Whether a size is worked out from an integer variable.
sizeMentions :: Text -> Size -> Bool
sizeMentions v = \case
    Size l      -> linMentions v l
    Strided s l -> s == v || linMentions v l
    NullPointer -> False

-- | Drops what still changes: a bound that moved, a sum whose bound moved,
-- a pointer that moved to somewhere else.
widenFacts :: Facts -> Facts -> Facts
widenFacts = widenFactsKeeping Set.empty

-- | Facts where a loop starts again: a variable the loop doesn't change
-- (and its 'noneVar') is as it was before the loop.
keepingEntry :: Set.Set Text -> Facts -> Facts -> Facts
keepingEntry _ Unreached joined = joined
keepingEntry _ _ Unreached = Unreached
keepingEntry keep before@Facts{} joined@Facts{} = withKnown (\k -> k
    { kInts = Map.restrictKeys (fInts before) kept `Map.union` fInts joined
    , kIneqs = Map.unionWith max (Map.filterWithKey (\g _ -> Map.keysSet g `Set.isSubsetOf` kept) (fIneqs before)) (fIneqs joined)
    }) joined
  where
    kept = keep <> Set.fromList [ z | z <- Map.keys (fInts before), Just (v, _) <- [noneOf z], Set.member v keep ]

-- | Widening that keeps the bounds of some variables as they are: those a
-- loop doesn't change.
widenFactsKeeping :: Set.Set Text -> Facts -> Facts -> Facts
widenFactsKeeping _ Unreached new = new
widenFactsKeeping _ _ Unreached = Unreached
widenFactsKeeping keep old@Facts{} new@Facts{} = fromKnown Known
    { kPointers = Map.mapMaybe id (Map.intersectionWith pointer (fPointers old) (fPointers new))
    , kInts = Map.restrictKeys (fInts new) keep `Map.union` Map.intersectionWith bound (fInts old) (fInts new)
    , kLinear = Map.mapMaybe id (Map.intersectionWith same (fLinear old) (fLinear new))
    , kIneqs = Map.mapMaybe id (Map.intersectionWith same (fIneqs old) (fIneqs new))
    , kDefs = Map.mapMaybe id (Map.intersectionWith same (fDefs old) (fDefs new))
    }
  where
    bound (Range olo ohi) (Range nlo nhi) =
        Range (if nlo == olo then nlo else Nothing) (if nhi == ohi then nhi else Nothing)
    -- A pointer into a buffer as long, wherever that is (a join's is
    -- somewhere new each time), or beside nullptr, as joins take it.
    pointer o n
        | ptBase o == ptBase n = Just n
        | ptBase o == NullPointer = Just n
        | ptBase n == NullPointer = Just o
        | otherwise = Nothing

same :: Eq a => a -> a -> Maybe a
same x y = if x == y then Just x else Nothing

-- | Forgets an integer variable's value. If it's another variable plus a
-- constant (the one it's made from, or one made from it), what was known of
-- it is known of that one; else a sum it was in keeps what it said of the
-- others, with the variable's bounds put in.
forgetInt :: Text -> Facts -> Facts
forgetInt _ Unreached = Unreached
forgetInt v facts
    | not (mentioned v facts) = facts
    | otherwise = case Map.lookup v (fLinear facts) of
        Just (w, c) -> moveTo w c
        Nothing -> case [ (x, d) | (x, (r, d)) <- Map.toList (fLinear facts), r == v ] ++ equalities of
            (x, d) : _ -> moveTo x (negate d)
            []         -> eliminateInt v facts
  where
    -- x = v + d from x - v >= d and v - x >= -d.
    equalities =
        [ (x, d)
        | (g, d) <- Map.toList (fIneqs facts)
        , [(x, 1)] <- [Map.toList (Map.delete v g)]
        , Map.lookup v g == Just (-1)
        , x /= v
        , Map.lookup (Map.fromList [(v, 1), (x, -1)]) (fIneqs facts) == Just (negate d)
        ]
    -- v = w + c: everything said of v is said of w + c, and what was made
    -- from v is made from w.
    moveTo w c =
        let as = linVar w `linPlus` linConstant c
            put l = substitute (\x -> if x == v then as else linVar x) l
            Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
            wRange = intersectRange (Range (subtract c <$> lo) (subtract c <$> hi)) (Map.findWithDefault unknownRange w (fInts facts))
            moved = fromKnown Known
                { kPointers = Map.mapMaybe (\pt -> case ptBase pt of
                                          Size l | linMentions v l -> Just pt { ptBase = Size (put l) }
                                          -- A stride that's another variable less a number is no stride.
                                          Strided s _ | s == v -> Nothing
                                          Strided s l | linMentions v l -> Just pt { ptBase = Strided s (put l) }
                                          _ -> Just pt) (fPointers facts)
                , kInts = Map.delete v (fInts facts)
                , kDefs = without v (fDefs facts)
                , kLinear = Map.mapMaybeWithKey (\y (r, e) -> if y == v || y == w then Nothing
                                                               else if r == v then Just (w, e + c) else Just (r, e)) (fLinear facts)
                , kIneqs = Map.unionWith max untouched $ Map.fromListWith max
                    [ (g', negate c')
                    | (g, b) <- Map.toList touched
                    , let Lin g' c' = put (Lin g (negate b))
                    , not (Map.null g')
                    ]
                }
        in setRange w wRange moved
    (touched, untouched) = Map.partitionWithKey (\g _ -> Map.member v g) (fIneqs facts)

-- | Whether anything is known of an integer variable.
mentioned :: Text -> Facts -> Bool
mentioned _ Unreached = False
mentioned v facts =
    Map.member v (fInts facts) || Map.member v (fLinear facts) || any ((== v) . fst) (Map.elems (fLinear facts))
    || any (Map.member v) (Map.keys (fIneqs facts))
    || Map.member v (fDefs facts) || any (linMentions v) (Map.elems (fDefs facts))
    || any (sizeMentions v . ptBase) (Map.elems (fPointers facts))

-- | The most times a variable may be in a sum 'eliminateInt' makes: twice
-- is what halving needs.
mostTimesEliminated :: Integer
mostTimesEliminated = 2

-- | Forgets an integer variable, with its bounds put in the sums it's in.
eliminateInt :: Text -> Facts -> Facts
eliminateInt _ Unreached = Unreached
eliminateInt v facts = fromKnown Known
    { kPointers = Map.mapMaybe base (fPointers facts)
    , kInts = Map.delete v (fInts facts)
    , kLinear = Map.filter ((/= v) . fst) (Map.delete v (fLinear facts))
    , kDefs = without v (fDefs facts)
    , kIneqs = Map.unionWith max untouched $ Map.fromListWith max $
        [ (g', b')
        | (g, b) <- Map.toList touched
        , Just (Lin g' b') <- [eliminate (Lin g (negate b))]
        , not (Map.null g')
        ] ++
        -- x <= k * v and j * v <= y make j * x <= k * y: whole numbers, so
        -- what it's at least is rounded up once it's divided down. Only so
        -- many times each variable, or a loop could make ever more.
        [ (Map.map (`div` d) g', ceilDiv b' d)
        | (g1, b1) <- Map.toList touched, Just k1 <- [Map.lookup v g1], k1 > 0
        , (g2, b2) <- Map.toList touched, Just k2 <- [Map.lookup v g2], k2 < 0
        , let g' = Map.filter (/= 0) (Map.unionWith (+) (Map.map (* negate k2) (Map.delete v g1)) (Map.map (* k1) (Map.delete v g2)))
              b' = negate k2 * b1 + k1 * b2
              d = List.foldl' gcd 0 (Map.elems g')
        , not (Map.null g'), Map.size g' <= 3
        , all ((<= mostTimesEliminated) . abs . (`div` d)) g'
        ]
    }
  where
    (touched, untouched) = Map.partitionWithKey (\g _ -> Map.member v g) (fIneqs facts)
    Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
    -- g >= b as g - b >= 0; with v at its worst, what's left still is.
    eliminate l = case Map.lookup v (linVars l) of
        Nothing -> Just (Lin (linVars l) (negate (linConst l)))
        Just k  -> do
            worst <- if k > 0 then hi else lo
            let Lin g c = l { linVars = Map.delete v (linVars l) } `linPlus` linConstant (k * worst)
            return (Lin g (negate c))
    -- A size of v is what it is with v at its worst: a sum without v it's
    -- known to be at least (or at most), else a number.
    base pt = case ptBase pt of
        Size l | Just k <- Map.lookup v (linVars l) -> do
            worst <- listToMaybe (bounds k) <|> (linConstant <$> if k > 0 then lo else hi)
            return pt { ptBase = Size (l { linVars = Map.delete v (linVars l) } `linPlus` linScale k worst) }
        Strided s _ | s == v -> Nothing
        Strided s l | Just k <- Map.lookup v (linVars l) -> do
            worst <- listToMaybe (bounds k) <|> (linConstant <$> if k > 0 then lo else hi)
            return pt { ptBase = Strided s (l { linVars = Map.delete v (linVars l) } `linPlus` linScale k worst) }
        _ -> Just pt
    -- v >= b - rest from v + rest >= b, and v <= rest - b from rest - v >= b.
    bounds k =
        [ if k > 0 then Lin (Map.map negate rest) b else Lin rest (negate b)
        | (g, b) <- Map.toList touched
        , Map.lookup v g == Just (signum k)
        , let rest = Map.delete v g
        , not (Map.null rest), Map.size rest <= 3
        ]

-- | Forgets a variable: a pointer's place, or an integer's value.
forgetVar :: Text -> Facts -> Facts
forgetVar v = withPointers (Map.delete v) . forgetInt (nullVar v) . forgetInt (offsetVar v) . forgetInt v

setRange :: Text -> Range -> Facts -> Facts
setRange _ _ Unreached = Unreached
setRange v r (Reached k d)
    -- A variable that can be no number at all: there's no way here.
    | isEmptyRange r = Unreached
    -- What bounds are worked out from changes only with which variables
    -- have one value.
    | value (Map.lookup v (kInts k)) == value (Just r) = Reached k' d
    | otherwise = fromKnown k'
  where
    k' = k { kInts = if r == unknownRange then Map.delete v (kInts k) else Map.insert v r (kInts k) }
    value = \case
        Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
        _                                           -> Nothing

-- | Records that an integer variable is another one plus a constant.
setLinear :: Text -> Maybe (Text, Integer) -> Facts -> Facts
setLinear _ _ Unreached = Unreached
setLinear v rel facts = case rel of
    -- Made from the variable at the root, so a bound reaches it in 1 step.
    Just (w, c) | w /= v -> case Map.lookup w (fLinear facts) of
        Just (u, d) | u /= v -> withKnown (\k -> k { kLinear = Map.insert v (u, c + d) (kLinear k) }) facts
        _                    -> withKnown (\k -> k { kLinear = Map.insert v (w, c) (kLinear k) }) facts
    _ -> facts

-- | Records that a sum is at least a bound: a bound on a variable if it's
-- just one.
addIneq :: Lin -> Facts -> Facts
addIneq _ Unreached = Unreached
addIneq l facts = case Map.toList vars of
    []        -> facts
    [(v, 1)]  -> raise v (Just bound) Nothing
    [(v, -1)] -> raise v Nothing (Just (negate bound))
    _         -> withKnown (\k -> k { kIneqs = Map.insertWith max vars bound (kIneqs k) }) facts
  where
    -- l >= 0, so vars >= -const. Kept as written: when a variable in it
    -- moves, it moves with it.
    Lin vars c = l
    bound = negate c
    raise v newLo newHi =
        let Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
        in setRange v (intersectRange (Range lo hi) (Range newLo newHi)) facts

-- | An integer variable found to be a number: each sum it's in holds
-- without it too, with the number put in.
settle :: Text -> Integer -> Facts -> Facts
settle _ _ Unreached = Unreached
settle v n facts = foldl' (flip addIneq) (setRange v (exactly n) facts)
    [ Lin (Map.delete v g) (c * n - b) | (g, b) <- Map.toList (fIneqs facts), Just c <- [Map.lookup v g], Map.size g > 1 ]

-- | Two integer variables found to be so far apart (v = w + d): each sum
-- one is in holds of the other too.
equate :: Text -> Text -> Integer -> Facts -> Facts
equate _ _ _ Unreached = Unreached
equate v w d facts = foldl' (flip addIneq) facts
    [ Lin (Map.insert to n (Map.delete from g)) (n * shift - b)
    | (from, to, shift) <- [(v, w, d), (w, v, negate d)]
    , (g, b) <- Map.toList (fIneqs facts)
    , Just n <- [Map.lookup from g]
    , Map.notMember to g
    ]

-- | An integer variable set to a sum: what's known of it, and how it
-- relates to the sum's variables.
setIntLin :: Text -> Lin -> Facts -> Facts
setIntLin _ _ Unreached = Unreached
setIntLin v l facts@Facts{} =
    let defs = without v (fDefs facts)
        facts' = setRange v (rangeOfLin facts l) (withKnown (\k -> k { kDefs = defs }) facts)
    in case Map.toList (linVars l) of
        [(w, 1)] -> setLinear v (Just (w, linConst l)) facts'
        []       -> facts'
        _ | linMentions v l -> addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) facts')
          | otherwise -> case addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) facts') of
                Unreached     -> Unreached
                added@Facts{} -> withKnown (\k -> k { kDefs = Map.insert v l (kDefs k) }) added

-- | The sums known of variables, less those a variable that changes is, or
-- is in.
without :: Text -> Map Text Lin -> Map Text Lin
without v = Map.filterWithKey (\u l -> u /= v && not (linMentions v l))

-- | Moves an integer variable by a sum that doesn't mention it (v += e).
-- What was known of the old value is known of the new one less e.
moveInt :: Text -> Lin -> Facts -> Facts
moveInt _ _ Unreached = Unreached
moveInt v e facts = case Map.findWithDefault unknownRange v (fInts facts) of
    -- From one value, it's that value plus e.
    Range (Just lo) (Just hi) | lo == hi, not (Map.null (linVars e)) ->
        let l = linConstant lo `linPlus` e
        in case Map.toList (linVars e) of
            [(w, 1)] -> setLinear v (Just (w, linConst l)) kept
            _        -> addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) kept)
    _ -> kept
  where
    -- A copy of it, or what it's a copy of, moved by a sum isn't one any
    -- more, but is still that far from it.
    kept
        | Map.null (linVars e) = moved
        | otherwise = foldl' (\fs d -> addIneq d (addIneq (linScale (-1) d) fs)) moved
            [ subst (linVar u `linMinus` linVar w `linMinus` linConstant c)
            | (u, (w, c)) <- Map.toList (fLinear facts)
            , u == v || w == v
            ]
    moved = fromKnown Known
        { kPointers = Map.mapMaybe (\pt -> (\b -> pt { ptBase = b }) <$> substSize (ptBase pt)) (fPointers facts)
        , kDefs = without v (fDefs facts)
        , kInts = Map.adjust (\r -> rangeArith C.BopPlus r (rangeOfLin facts e)) v (fInts facts)
        , kLinear = case linVars e of
            vars | Map.null vars -> Map.mapWithKey (shiftLinear (linConst e)) (fLinear facts)
            _ -> Map.filter ((/= v) . fst) (Map.delete v (fLinear facts))
        , kIneqs = Map.fromListWith max
            [ (g', b + k * linConst e)
            | (g, b) <- Map.toList (fIneqs facts)
            , let k = Map.findWithDefault 0 v g
            , let Lin g' _ = Lin g 0 `linMinus` linScale k (Lin (linVars e) 0)
            , not (Map.null g')
            ]
        }
    -- v_old = v - e
    subst l = case Map.lookup v (linVars l) of
        Just k  -> l `linMinus` linScale k e
        Nothing -> l
    substSize (Size l) = Just (Size (subst l))
    -- Another stride is no stride.
    substSize (Strided s l)
        | s == v    = Nothing
        | otherwise = Just (Strided s (subst l))
    substSize NullPointer = Just NullPointer
    -- u = v + c before is u = v - k + c after; v = w + c before is
    -- v = w + c + k after.
    shiftLinear k u (w, c)
        | w == v    = (w, c - k)
        | u == v    = (w, c + k)
        | otherwise = (w, c)

-- | Points a pointer variable into a buffer, at an offset from the origin.
setPointer :: Text -> Text -> Lin -> Size -> Facts -> Facts
setPointer _ _ _ _ Unreached = Unreached
setPointer p o off base facts
    -- Moved within the buffer it was in (p = p + k).
    | Just (Pointer o' _) <- Map.lookup p (fPointers facts), o' == o, linMentions var off =
        let rest = off `linMinus` linVar var
        in if linMentions var rest then forgetVar p facts else moveInt var rest facts
    | otherwise = case setIntLin var off (forgetVar p facts) of
        Unreached -> Unreached
        facts'    -> withPointers (Map.insert p (Pointer o base)) facts'
  where
    var = offsetVar p

-- | Points a pointer variable at the start of a buffer it got here. The
-- origin is named after the place in the code, so a pointer still holding
-- that name from before (round a loop) is somewhere else: its origin
-- becomes one no other is compared with.
setNewPointer :: Text -> Text -> Size -> Facts -> Facts
setNewPointer _ _ _ Unreached = Unreached
setNewPointer p o base facts =
    let retired = withPointers (Map.map retire) facts
    in setPointer p o (linConstant 0) base retired
  where
    retire pt
        | ptOrigin pt == o = pt { ptOrigin = o <> "!" }
        | otherwise        = pt

-- | Whether pointers into a buffer from this origin can be compared.
comparableOrigin :: Text -> Bool
comparableOrigin = not . ("!" `T.isSuffixOf`)

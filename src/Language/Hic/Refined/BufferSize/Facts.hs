{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE MagicHash         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE StrictData        #-}

-- | Facts known at a program point: pointer origins and buffer sizes, integer
-- ranges, offset equalities (@v = w + c@), and linear inequalities.
module Language.Hic.Refined.BufferSize.Facts
    ( Lin (..)
    , Coeffs
    , mkCoeffs
    , coeffsMap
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
    , ineqVars
    , noFacts
    , mapRanges
    , addSums
    , normalise
    , substitute
    , lowerLin
    , lowerLinUpTo
    , lowerLinAtLeast
    , upperLin
    , upperLinAtMost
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
    , addRangeBounds
    , setLinear
    , addIneq
    , addApart
    , isApart
    , settle
    , equate
    , setIntLin
    , moveInt
    , moveIntRange
    , setPointer
    , withPointers
    , setNewPointer
    , comparableOrigin
    ) where

import           Control.Applicative                      ((<|>))
import           Data.Bits                                ((.&.), (.|.))
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Hashable                            (hashWithSalt)
import qualified Data.IntMap.Strict                       as IntMap
import qualified Data.IntSet                              as IntSet
import qualified Data.List                                as List
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
                                                           listToMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Data.Text.Read                           as TR
import           Data.Word                                (Word8)
import           GHC.Arr                                  (Array, listArray,
                                                           (!))
import           GHC.Exts                                 (isTrue#,
                                                           reallyUnsafePtrEquality#)
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Integers

-- | Hashed variable-coefficient map used as keys in 'fIneqs'. Comparing the
-- unpacked hash first rejects unequal vectors in O(1) without converting both
-- maps via 'Map.toAscList'.
data Coeffs = Coeffs {-# UNPACK #-} !Int !(Map Text Integer)
    deriving (Show)

mkCoeffs :: Map Text Integer -> Coeffs
mkCoeffs m = Coeffs (Map.foldlWithKey' (\h k v -> hashWithSalt (hashWithSalt h k) v) 0 m) m
{-# INLINE mkCoeffs #-}

coeffsMap :: Coeffs -> Map Text Integer
coeffsMap (Coeffs _ m) = m
{-# INLINE coeffsMap #-}

instance Eq Coeffs where
    a@(Coeffs h1 m1) == b@(Coeffs h2 m2)
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | h1 /= h2 = False
        | otherwise = m1 == m2
    {-# INLINE (==) #-}

instance Ord Coeffs where
    compare a@(Coeffs h1 m1) b@(Coeffs h2 m2)
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = case compare h1 h2 of
            EQ -> compare m1 m2
            o  -> o
    {-# INLINE compare #-}

-- | Affine linear expression over integer variables: @sum (k_i * v_i) + c@.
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
linPlus (Lin a c) (Lin b d)
    | Map.null a = Lin b (c + d)
    | Map.null b = Lin a (c + d)
    | otherwise = Lin (Merge.merge Merge.preserveMissing Merge.preserveMissing
        (Merge.zipWithMaybeMatched (\_ x y -> let !s = x + y in if s == 0 then Nothing else Just s)) a b) (c + d)

linScale :: Integer -> Lin -> Lin
linScale 0 _            = Lin Map.empty 0
linScale 1 l            = l
linScale (-1) (Lin a c) = Lin (Map.map negate a) (negate c)
linScale k (Lin a c)    = Lin (Map.map (* k) a) (k * c)

linMinus :: Lin -> Lin -> Lin
linMinus (Lin a c) (Lin b d)
    | Map.null b = Lin a (c - d)
    | Map.null a = Lin (Map.map negate b) (c - d)
    | otherwise = Lin (Merge.merge Merge.preserveMissing
        (Merge.mapMissing (\_ y -> negate y))
        (Merge.zipWithMaybeMatched (\_ x y -> let !s = x - y in if s == 0 then Nothing else Just s)) a b) (c - d)

-- | Fast integer multiply avoiding bignum calls for unit and zero coefficients.
mul :: Integer -> Integer -> Integer
mul 1 x    = x
mul (-1) x = negate x
mul 0 _    = 0
mul a b    = a * b
{-# INLINE mul #-}

linMentions :: Text -> Lin -> Bool
linMentions v = Map.member v . linVars

-- | Lower bound on the number of elements available from a buffer origin.
data Size
    = Size Lin
    | Strided Text Lin
      -- ^ Byte buffer of @count * stride@ bytes, where the @Text@ variable
      -- holds the non-negative element stride in bytes and the 'Lin' holds the
      -- element count. Handled only by stride-aware checks; other queries
      -- treat it as unknown.
    | NullPointer
      -- ^ Null pointer; carries no size information (nullability itself is
      -- checked separately).
    deriving (Show, Eq)

elements :: Integer -> Size
elements = Size . linConstant

-- | Pointer target: an origin identifier ('ptOrigin') and the minimum number
-- of elements available from that origin ('ptBase'). The pointer's current
-- element offset from the origin is tracked as the integer variable
-- 'offsetVar'.
data Pointer = Pointer
    { ptOrigin :: Text
    , ptBase   :: Size
    }
    deriving (Show, Eq)

offsetVar :: Text -> Text
offsetVar p = p <> "@"

-- | Synthetic 0/1 indicator for whether an integer sum assigned to @v@ wrapped
-- around (1) or not (0): @v = sum - wrapVar(v) * modulus@.
wrapVar :: Text -> Text
wrapVar v = v <> "#wrapped"

-- | Synthetic 0/1 indicator for a pointer variable assigned from a call return
-- ('nonNullGiven'): 1 if @nullptr@, 0 otherwise.
nullVar :: Text -> Text
nullVar p = p <> "#null"

-- | Synthetic variable for a location value at function entry ('madeChanges').
entryVar :: Text -> Text
entryVar n = n <> "#entry"

-- | Synthetic variable for a location value right before a call that summarises
-- the delta ('envMadeChanges').
beforeVar :: Text -> Text
beforeVar n = n <> "#before"

-- | Synthetic 0/1 indicator for whether @v@ equals the sentinel value @k@ for
-- "none" ('unlessNone'): 1 when @v == k@, 0 otherwise.
noneVar :: Text -> Integer -> Text
noneVar v k = v <> "=" <> T.pack (show k)

-- | Parse a 'noneVar' name back into @(variable, sentinel)@.
noneOf :: Text -> Maybe (Text, Integer)
noneOf z = case T.breakOnEnd "=" z of
    (pre, k)
        | Just v <- T.stripSuffix "=" pre
        , not (T.null v)
        , Right (n, rest) <- TR.signed TR.decimal k
        , T.null rest -> Just (v, n)
    _ -> Nothing

-- | Return 'True' if an integer variable name is a pointer 'offsetVar'.
isOffsetVar :: Text -> Bool
isOffsetVar = T.isSuffixOf "@"

-- | Strictly ascending @(varId, coeff)@ terms for the 64-bit 'Int' fast path.
data Terms
    = TNil
    | TCons {-# UNPACK #-} !Int {-# UNPACK #-} !Int Terms

-- | Indexed inequality @g >= b@ stored as unboxed 64-bit 'Int' terms when all
-- coefficients and the right-hand side fit within overflow-safe bounds, or as
-- exact 'Integer' terms otherwise.
data SumEntry
    = SmallSum Terms {-# UNPACK #-} !Int
    | BigSum [(Int, Integer)] Integer

-- | Per-ID cached interval: stores unboxed 64-bit 'Int' bounds for the fast
-- path alongside the original 'Range' for big-bound fallback, avoiding a
-- second 'IntMap'.
-- Tag bits: 1 = hasLo, 2 = loFitsSmall, 4 = hasHi, 8 = hiFitsSmall.
data CachedRange = CachedRange
    {-# UNPACK #-} !Word8
    {-# UNPACK #-} !Int
    {-# UNPACK #-} !Int
    Range

data SmallBound
    = SBNone
    | SBOverflow
    | SBOk {-# UNPACK #-} !Int

data SplitQuerySmall
    = SQNone
    | SQOverflow
    | SQOk Terms Integer

is64Bit :: Bool
is64Bit = (maxBound :: Int) >= 4611686018427387903

-- Overflow-safety bounds for 64-bit 'Int' arithmetic (maxBound ~ 9.22e18):
--   |k| <= smallMulLimit (2^20), |n| <= smallCoeffLimit (4096)
--     => |k * n| <= 4.29e9 << maxBound
--   |k| <= smallMulLimit (2^20), |v| <= smallValLimit (4.3e9 > UINT32_MAX)
--     => |k * v| <= 4.51e15 << smallSumLimit (4e18)
--   |a|, |b| <= smallSumLimit (4e18) => |a + b| <= 8e18 < maxBound.
smallCoeffLimit :: Int
smallCoeffLimit = 4096

smallValLimit :: Int
smallValLimit = 4300000000

smallMulLimit :: Int
smallMulLimit = 1048576

smallSumLimit :: Int
smallSumLimit = 4000000000000000000

fitsSmall :: Int -> Int -> Bool
fitsSmall lim x = x >= negate lim && x <= lim
{-# INLINE fitsSmall #-}

fitsSmallInteger :: Int -> Integer -> Bool
fitsSmallInteger lim x = x >= negate (toInteger lim) && x <= toInteger lim
{-# INLINE fitsSmallInteger #-}

addSmall :: Int -> Int -> Maybe Int
addSmall a b = let !s = a + b in if fitsSmall smallSumLimit s then Just s else Nothing
{-# INLINE addSmall #-}

mulCoeffVal :: Int -> Int -> Maybe Int
mulCoeffVal 1 v    = Just v
mulCoeffVal (-1) v = Just (negate v)
mulCoeffVal 0 _    = Just 0
mulCoeffVal k v
    | fitsSmall smallMulLimit k = Just (k * v)
    | otherwise                 = Nothing
{-# INLINE mulCoeffVal #-}

mulCoeffSmall :: Int -> Int -> Maybe Int
mulCoeffSmall 1 n    = Just n
mulCoeffSmall (-1) n = Just (negate n)
mulCoeffSmall k n
    | fitsSmall smallMulLimit k =
        let !p = k * n
        in if fitsSmall smallMulLimit p then Just p else Nothing
    | otherwise = Nothing
{-# INLINE mulCoeffSmall #-}

toCachedRange :: Range -> CachedRange
toCachedRange r@(Range mLo mHi) = CachedRange (tLo .|. tHi) loVal hiVal r
  where
    (!tLo, !loVal) = case mLo of
        Nothing -> (0, 0)
        Just x
            | fitsSmallInteger smallValLimit x -> (3, fromInteger x)
            | otherwise                        -> (1, 0)
    (!tHi, !hiVal) = case mHi of
        Nothing -> (0, 0)
        Just x
            | fitsSmallInteger smallValLimit x -> (12, fromInteger x)
            | otherwise                        -> (4, 0)

termsToList :: Terms -> [(Int, Integer)]
termsToList TNil             = []
termsToList (TCons v k rest) = (v, toInteger k) : termsToList rest

entryToExact :: SumEntry -> ([(Int, Integer)], Integer)
entryToExact (SmallSum ts b) = (termsToList ts, toInteger b)
entryToExact (BigSum gl b)   = (gl, b)

-- | Lazy per-state interval cache indexed by the local variable IDs in
-- 'KnownSums', kept separate from 'Derived' so non-singleton 'setRange' updates
-- can reuse 'Derived' without stale bounds.
data IntCache = IntCache ~(IntMap.IntMap CachedRange) ~(IntMap.IntMap CachedRange)

-- | Facts known at a program point, paired with lazy query indices ('Derived')
-- and ID-indexed intervals ('IntCache'). Constructors are kept private so
-- updates go through 'fromKnown', or reuse 'Derived' only when its inputs are
-- unchanged.
data Facts
    = Unreached
    | Reached Known ~Derived ~IntCache

-- | Core abstract state without the derived query cache.
data Known = Known
    { kPointers :: Map Text Pointer
    , kInts     :: Map Text Range
    , kLinear   :: Map Text (Text, Integer)
      -- ^ Affine equalities @v = w + c@.
    , kIneqs    :: Map Coeffs Integer
      -- ^ Linear lower bounds @sum (k_i * v_i) >= b@.
    , kDefs     :: Map Text Lin
      -- ^ Exact linear definitions @v = l@ not represented in 'kLinear'
      -- (multi-variable or scaled). Both directions are also recorded in
      -- 'kIneqs'; 'kDefs' accelerates bound derivation and is invalidated
      -- whenever @v@ or any variable in @l@ changes.
    , kApart    :: Map Text (Set.Set Integer)
      -- ^ Values that a variable doesn't have, from checks like @v != 0@.
    }
    deriving (Show)

eqPtr :: Eq a => a -> a -> Bool
eqPtr a b = isTrue# (reallyUnsafePtrEquality# a b) || a == b
{-# INLINE eqPtr #-}

instance Eq Known where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise =
            eqPtr (kInts a) (kInts b)
            && eqPtr (kPointers a) (kPointers b)
            && eqPtr (kLinear a) (kLinear b)
            && eqPtr (kDefs a) (kDefs b)
            && eqPtr (kIneqs a) (kIneqs b)
            && eqPtr (kApart a) (kApart b)

pattern Facts :: Map Text Pointer -> Map Text Range -> Map Text (Text, Integer) -> Map Coeffs Integer -> Map Text Lin -> Facts
pattern Facts{fPointers, fInts, fLinear, fIneqs, fDefs} <- Reached (Known fPointers fInts fLinear fIneqs fDefs _) _ _

{-# COMPLETE Unreached, Facts #-}

instance Eq Facts where
    Unreached == Unreached = True
    Reached a _ _ == Reached b _ _
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise = a == b
    _ == _ = False

instance Show Facts where
    showsPrec _ Unreached       = showString "Unreached"
    showsPrec d (Reached k _ _) = showsPrec d k

-- | Lazily computed index over 'Known' for linear bound queries: normalised
-- inequalities (directly and with 'kDefs' expanded), plus non-unit
-- coefficients (@|n| > 1@) per variable in 'kIneqs'. Depends only on
-- 'kIneqs', 'kDefs', 'kLinear', and singleton (exact) intervals in 'kInts'.
data Derived = Derived
    { dDirect    :: ~KnownSums
    , dThrough   :: ~KnownSums
    , dManyTimes :: ~(Map Text [Integer])
    , dIneqVars  :: ~(Set.Set Text)
    }

-- | Variables occurring in any stored linear inequality in 'fIneqs' (cached in
-- 'Derived').
ineqVars :: Facts -> Set.Set Text
ineqVars Unreached       = Set.empty
ineqVars (Reached _ d _) = dIneqVars d

-- | Indexed inequalities @g >= b@ (by sequential ID) with dense local variable
-- IDs so 'lowerWith' runs on 'Int' IDs and O(1) indexed sum storage without
-- 'Text' comparisons.
data KnownSums = KnownSums
    (Map Text Int)
    [(Int, Text)]
    {-# UNPACK #-} !Int
    (Array Int SumEntry)
    (IntMap.IntMap IntSet.IntSet)
    (IntMap.IntMap IntSet.IntSet)

emptyArray :: Array Int a
emptyArray = listArray (0, -1) []

intCache :: Known -> Derived -> IntCache
intCache k d = IntCache (build (dDirect d)) (build (dThrough d))
  where
    ints = kInts k
    build (KnownSums _ vs _ _ _ _)
        | Map.null ints = IntMap.empty
        | otherwise = IntMap.fromDistinctAscList [ (i, toCachedRange r) | (i, v) <- vs, Just r <- [Map.lookup v ints] ]

fromKnown :: Known -> Facts
fromKnown k =
    let d = derive facts
        facts = Reached k d (intCache k d)
    in facts

-- | Transform 'Known' and recompute 'Derived'.
withKnown :: (Known -> Known) -> Facts -> Facts
withKnown _ Unreached       = Unreached
withKnown f (Reached k _ _) = fromKnown (f k)

-- | Transform the pointer map while reusing 'Derived' and 'IntCache', since
-- linear bound indices do not depend on pointers.
withPointers :: (Map Text Pointer -> Map Text Pointer) -> Facts -> Facts
withPointers _ Unreached        = Unreached
withPointers f (Reached k d ic) = Reached k { kPointers = f (kPointers k) } d ic

derive :: Facts -> Derived
derive facts = Derived
    { dDirect = knownSums (normalise facts) facts
    , dThrough = knownSums (expanded facts) facts
    , dManyTimes = Map.fromListWith (++) [ (x, [n]) | cg <- Map.keys (fIneqs facts), (x, n) <- Map.toList (coeffsMap cg), abs n > 1 ]
    , dIneqVars = Map.foldlWithKey' (\acc cg _ -> Set.union acc (Map.keysSet (coeffsMap cg))) Set.empty (fIneqs facts)
    }

-- | Normalise every inequality in 'fIneqs' using @norm@ and index the
-- non-empty results by dense local variable IDs and coefficient signs.
knownSums :: (Lin -> Lin) -> Facts -> KnownSums
knownSums norm facts
    | Map.null (fIneqs facts) = KnownSums Map.empty [] 0 emptyArray IntMap.empty IntMap.empty
    | otherwise = case rawEntries of
        [] -> KnownSums Map.empty [] 0 emptyArray IntMap.empty IntMap.empty
        _  -> KnownSums varId varList numSums sumsArr byPos byNeg
  where
    rawEntries =
        [ (g', b - gc)
        | (cg, b) <- Map.toList (fIneqs facts)
        , let Lin g' gc = norm (Lin (coeffsMap cg) 0)
        , not (Map.null g')
        ]
    allVars = List.foldl' (\acc (g', _) -> Set.union acc (Map.keysSet g')) Set.empty rawEntries
    varList = zip [0 :: Int ..] (Set.toAscList allVars)
    varId = Map.fromDistinctAscList [ (v, i) | (i, v) <- varList ]
    -- Force each term list and entry strictly so the frozen 'Array' never
    -- retains thunks pointing back to @rawEntries@ or @varId@.
    forceTerms []              = ()
    forceTerms ((!_, !_) : xs) = forceTerms xs
    buildTerms = Map.foldrWithKey (\v n acc -> case acc of
        Just ts | fitsSmallInteger smallCoeffLimit n ->
            let !vid = varId Map.! v
            in Just (TCons vid (fromInteger n) ts)
        _ -> Nothing) (Just TNil)
    mkBig g' rhs =
        let !gl = [ let !vid = varId Map.! v in (vid, n) | (v, n) <- Map.toAscList g' ]
        in forceTerms gl `seq` rhs `seq` BigSum gl rhs
    entries =
        [ if is64Bit && fitsSmallInteger smallValLimit rhs
          then case buildTerms g' of
              Just terms -> SmallSum terms (fromInteger rhs)
              Nothing    -> mkBig g' rhs
          else mkBig g' rhs
        | (g', rhs) <- rawEntries
        ]
    numSums = length entries
    sumsArr = listArray (0, numSums - 1) entries
    (!byPos, !byNeg) = List.foldl' addEntry (IntMap.empty, IntMap.empty) (zip [0 :: Int ..] entries)
    addEntry acc (i, SmallSum ts _) = addTerms i acc ts
    addEntry acc (i, BigSum gl _)   = List.foldl' (addTerm i) acc gl
    addTerms _ acc TNil = acc
    addTerms i (!pos, !neg) (TCons vid n rest)
        | n > 0     = addTerms i (IntMap.alter (ins i) vid pos, neg) rest
        | n < 0     = addTerms i (pos, IntMap.alter (ins i) vid neg) rest
        | otherwise = addTerms i (pos, neg) rest
    addTerm i (!pos, !neg) (vid, n)
        | n > 0 = (IntMap.alter (ins i) vid pos, neg)
        | n < 0 = (pos, IntMap.alter (ins i) vid neg)
        | otherwise = (pos, neg)
    ins i Nothing  = Just (IntSet.singleton i)
    ins i (Just s) = Just (IntSet.insert i s)

-- | Normalise a linear expression and expand 'fDefs' up to two levels deep.
expanded :: Facts -> Lin -> Lin
expanded facts l =
    let l1 = normalise facts l
        defs = fDefs facts
    in if Map.null defs || Map.disjoint (linVars l1) defs then l1
       else let l2 = substitute defined l1
                l3 = if Map.disjoint (linVars l2) defs then l2 else substitute defined l2
            in normalise facts l3
  where
    defined v = Map.findWithDefault (linVar v) v (fDefs facts)

noFacts :: Facts
noFacts = fromKnown (Known Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty)

-- | Map a transformation over every integer interval in 'fInts'.
mapRanges :: (Text -> Range -> Range) -> Facts -> Facts
mapRanges f = withKnown (\k -> k { kInts = Map.mapWithKey f (kInts k) })

-- | Insert linear lower bounds for keys not already present in 'fIneqs'.
addSums :: Map Coeffs Integer -> Facts -> Facts
addSums sums
    | Map.null sums = id
    | otherwise = withKnown (\k -> k { kIneqs = Map.union (kIneqs k) sums })

-- | Substitute exact equalities into a linear expression: replace @v = w + c@
-- from 'fLinear' and exact constants from 'fInts'. Used only for bound
-- queries; stored inequalities keep their original variables.
normalise :: Facts -> Lin -> Lin
normalise Unreached l = l
normalise facts l
    -- Fast path when no variable can be substituted or stripped.
    | unchanged = l
    | otherwise =
        let (vs', c') = Map.foldlWithKey' step (Map.empty, linConst l) (linVars l)
        in Lin vs' c'
  where
    linMap = fLinear facts
    intMap = fInts facts
    noLin = Map.null linMap
    noInts = Map.null intMap
    exactVal v
        | noInts = Nothing
        | otherwise = case Map.lookup v intMap of
            Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
            _                                           -> Nothing
    unchanged = Map.foldrWithKey (\v n ok -> n /= 0 && (noLin || Map.notMember v linMap) && isNothing (exactVal v) && ok) True (linVars l)
    addVar k = \case
        Nothing -> Just k
        Just old -> let !s = old + k in if s == 0 then Nothing else Just s
    step (!accV, !accC) v k
        | k == 0 = (accV, accC)
        | otherwise =
            let (w, d) = if noLin then (v, 0) else fromMaybe (v, 0) (Map.lookup v linMap)
            in case exactVal w of
                Just lo -> (accV, accC + mul k (lo + d))
                Nothing -> (Map.alter (addVar k) w accV, accC + mul k d)

substitute :: (Text -> Lin) -> Lin -> Lin
substitute f (Lin vars c) = List.foldl' (\acc (v, k) -> linPlus acc (linScale k (f v))) (linConstant c) (Map.toList vars)

-- | Compute the tightest derivable lower bound on a linear expression using
-- interval bounds, up to two inequalities from 'fIneqs', and cached 'Derived'
-- indices (both directly and with 'fDefs' expanded).
lowerLin :: Facts -> Lin -> Maybe Integer
lowerLin facts = \l -> case lows l of
    []     -> Nothing
    bounds -> Just (maximum bounds)
  where
    lows = lowerBounds facts

-- | Like 'lowerLin', but limit the result to @most@ and stop if a bound meets
-- @most@.
lowerLinUpTo :: Facts -> Integer -> Lin -> Maybe Integer
lowerLinUpTo facts = \most l -> case lows l of
    []     -> Nothing
    b : bs -> Just (go most b bs)
  where
    lows = lowerBounds facts
    go most !best _ | best >= most = most
    go _ !best []                  = best
    go most !best (x : xs)         = go most (if x > best then x else best) xs

-- | Return 'True' if @l >= target@ is provable, stopping as soon as any
-- candidate bound meets @target@.
lowerLinAtLeast :: Facts -> Integer -> Lin -> Bool
lowerLinAtLeast facts = \target l -> any (>= target) (lows l)
  where
    lows = lowerBounds facts

-- | Candidate lower bounds for a linear expression, ordered cheapest-first so
-- 'lowerLinUpTo' can short-circuit early.
lowerBounds :: Facts -> Lin -> [Integer]
lowerBounds Unreached = const []
lowerBounds facts@(Reached _ d (IntCache icDir icThr)) = \l ->
    if Map.null (linVars l) then [linConst l]
    else unscaled l ++ [ b `ceilDiv` s | s <- scales l, b <- unscaled (linScale s l) ]
  where
    direct = lowerWith (normalise facts) (dDirect d) icDir facts
    throughDefs = lowerWith (expanded facts) (dThrough d) icThr facts
    unscaled x
        | Map.null (fDefs facts) = direct x
        | otherwise = direct x ++ throughDefs x
    -- For a single-variable term @m * x@, try integer scales @q > 1@ matching
    -- a multiple @q * m@ in 'fIneqs' so @q * l >= b@ yields @l >= ceil(b / q)@.
    scales l = case Map.toList (linVars l) of
        [(x, m)] -> nubOrd [ q | n <- Map.findWithDefault [] x (dManyTimes d), (q, 0) <- [n `quotRem` m], q > 1 ]
        _        -> []

-- | Ceiling integer division @ceil(b / s)@ for @s > 0@.
ceilDiv :: Integer -> Integer -> Integer
ceilDiv b s = negate (negate b `div` s)

-- | Derive lower bounds for @l@ under normalisation @norm@ and pre-indexed
-- 'KnownSums': first from variable intervals alone, then by subtracting one
-- inequality plus interval bounds on the remainder, then by subtracting two.
-- Uses an overflow-checked 64-bit 'Int' fast path on 64-bit platforms and
-- handles individual big-bound variables (such as @uint64_t@/@size_t@ upper
-- bounds) in place on 'Terms' without re-running the query.
lowerWith :: (Lin -> Lin) -> KnownSums -> IntMap.IntMap CachedRange -> Facts -> Lin -> [Integer]
lowerWith norm (KnownSums varId _ numSums sums byPos byNeg) intsById facts = \l ->
    let Lin vars c = norm l
    in if numSums == 0
       then case fromRangesText vars of
           Just !r -> [r + c]
           Nothing -> []
       else if is64Bit
            then case splitQuerySmall vars c of
                SQNone             -> []
                SQOk TNil !baseC   -> [baseC]
                SQOk varsId !baseC -> lowerWithSmall vars c baseC varsId
                SQOverflow         -> lowerWithExact vars c
            else lowerWithExact vars c
  where
    ints = fInts facts
    fromRangesText = Map.foldrWithKey (\v k rest -> case boundValText v k of
        Just !bv -> case rest of
            Just !r -> Just (bv + r)
            Nothing -> Nothing
        Nothing -> Nothing) (Just 0)
    boundValText v k = case Map.lookup v ints of
        Just (Range lo hi) -> mul k <$> (if k > 0 then lo else hi)
        Nothing            -> Nothing
    sameSignMap k = if k > 0 then byPos else byNeg

    -- Split query variables into ascending 'Terms' for indexed variables plus
    -- exact 'Integer' base constant from @c0@ and non-indexed variables.
    splitQuerySmall vars c0 = Map.foldrWithKey step (SQOk TNil c0) vars
      where
        step v k rest = case Map.lookup v varId of
            Just vid -> case rest of
                SQOk ts !acc
                    | fitsSmallInteger smallCoeffLimit k -> SQOk (TCons vid (fromInteger k) ts) acc
                    | otherwise                          -> SQOverflow
                SQNone     -> SQNone
                SQOverflow -> SQOverflow
            Nothing -> case boundValText v k of
                Just !bv -> case rest of
                    SQOk ts !acc -> SQOk ts (acc + bv)
                    SQNone       -> SQNone
                    SQOverflow   -> SQOverflow
                Nothing -> SQNone

    boundValSmall vid k = case IntMap.lookup vid intsById of
        Nothing -> SBNone
        Just (CachedRange tag lo hi _)
            | k > 0 ->
                if tag .&. 1 == 0 then SBNone
                else if tag .&. 2 == 0 then SBOverflow
                else maybe SBOverflow SBOk (mulCoeffVal k lo)
            | otherwise ->
                if tag .&. 4 == 0 then SBNone
                else if tag .&. 8 == 0 then SBOverflow
                else maybe SBOverflow SBOk (mulCoeffVal k hi)

    fromRangesSmall = go 0
      where
        go !acc TNil = SBOk acc
        go !acc (TCons vid k rest) = case boundValSmall vid k of
            SBOk !bv -> case addSmall acc bv of
                Just !acc' -> go acc' rest
                Nothing    -> SBOverflow
            SBNone     -> SBNone
            SBOverflow -> SBOverflow

    fromRangesTermsExact = go 0
      where
        go !acc TNil = Just acc
        go !acc (TCons vid k rest) = case boundValExact vid (toInteger k) of
            Just !bv -> go (acc + bv) rest
            Nothing  -> Nothing

    sharingTerms = go IntSet.empty
      where
        go !acc TNil = acc
        go !acc (TCons vid k rest) =
            let !acc' = maybe acc (IntSet.union acc) (IntMap.lookup vid (sameSignMap k))
            in go acc' rest

    disjointTerms TNil _ = True
    disjointTerms _ TNil = True
    disjointTerms xs@(TCons x _ xr) ys@(TCons y _ yr)
        | x < y     = disjointTerms xr ys
        | x > y     = disjointTerms xs yr
        | otherwise = False

    -- Positive integer multiple @q@ (or 0 when none divides evenly) by which
    -- @gl@ eliminates a variable from @left@.
    timesInTerms = go
      where
        go TNil _ = 0
        go _ TNil = 0
        go ls@(TCons lx m lrest) gs@(TCons gx n grest)
            | lx < gx = go lrest gs
            | lx > gx = go ls grest
            | n == 1 = if m > 0 then m else go lrest grest
            | n == -1 = if m < 0 then negate m else go lrest grest
            | m == n = 1
            | (m > 0) == (n > 0)
            , (q, 0) <- m `quotRem` n = q
            | otherwise = go lrest grest

    minusTerms left k = go left
      where
        go xs TNil = Just xs
        go TNil (TCons gx n grest) = do
            kn <- mulCoeffSmall k n
            rest' <- go TNil grest
            return (TCons gx (negate kn) rest')
        go ls@(TCons lx a lrest) gs@(TCons gx n grest)
            | lx < gx = TCons lx a <$> go lrest gs
            | lx > gx = do
                kn <- mulCoeffSmall k n
                rest' <- go ls grest
                return (TCons gx (negate kn) rest')
            | otherwise = do
                kn <- mulCoeffSmall k n
                let !d = a - kn
                if d == 0 then go lrest grest
                else if fitsSmall smallMulLimit d then TCons lx d <$> go lrest grest
                else Nothing

    deltaGExactOnTerms left k = go 0 left
      where
        go !acc _ TNil = Just acc
        go !acc TNil (TCons gx n grest) =
            let !new = negate (mul k (toInteger n))
            in case boundValExact gx new of
                Just !d -> go (acc + d) TNil grest
                Nothing -> Nothing
        go !acc ls@(TCons lx old lrest) gs@(TCons gx n grest)
            | lx < gx = go acc lrest gs
            | lx > gx =
                let !new = negate (mul k (toInteger n))
                in case boundValExact gx new of
                    Just !d -> go (acc + d) ls grest
                    Nothing -> Nothing
            | otherwise =
                let !kn = mul k (toInteger n)
                    !oldI = toInteger old
                    !new = oldI - kn
                in case IntMap.lookup gx intsById of
                    Nothing -> if new == 0 then go acc lrest grest else Nothing
                    Just (CachedRange _ _ _ (Range lo hi)) ->
                        let !ob = case (if old > 0 then lo else hi) of
                                Just x  -> mul oldI x
                                Nothing -> 0
                        in if new == 0 then go (acc - ob) lrest grest
                           else case (if new > 0 then lo else hi) of
                               Just y  -> go (acc + (mul new y - ob)) lrest grest
                               Nothing -> Nothing

    lowerWithSmall vars c !baseC varsId =
        let emitInt !x rest = (if baseC == 0 then toInteger x else toInteger x + baseC) : rest
            emitBig !x rest = (if baseC == 0 then x else x + baseC) : rest
            fallback = lowerWithExact vars c
            s0 = sharingTerms varsId
            (!once, !onceFallback) = IntSet.foldr takeStep ([], False) s0
            takeStep i (!acc, !fb) = case sums ! i of
                BigSum{} -> (acc, True)
                SmallSum gl b -> case timesInTerms varsId gl of
                    0 -> (acc, fb)
                    k -> case minusTerms varsId k gl of
                        Nothing -> (acc, True)
                        Just left1 ->
                            let !b1 = if k == 1 then b else k * b
                            in ((i, gl, b1, left1) : acc, fb)
            tailEnd = if onceFallback then fallback else []
            afterOnce []                       = tailEnd
            afterOnce ((_, _, _, TNil) : rest) = afterOnce rest
            afterOnce ((i1, gl1, b1, left1) : rest) =
                afterAnotherSmall emitInt emitBig fallback s0 i1 gl1 b1 left1 (afterOnce rest)
            fromOnce [] = afterOnce once
            fromOnce ((_, _, b1, left1) : rest) = case fromRangesSmall left1 of
                SBOk !r -> case addSmall b1 r of
                    Just !s -> emitInt s (fromOnce rest)
                    Nothing -> emitBig (toInteger b1 + toInteger r) (fromOnce rest)
                SBNone -> fromOnce rest
                SBOverflow -> case fromRangesTermsExact left1 of
                    Just !r -> emitBig (toInteger b1 + r) (fromOnce rest)
                    Nothing -> fromOnce rest
        in case fromRangesSmall varsId of
            SBOk !r    -> emitInt r (fromOnce once)
            SBNone     -> fromOnce once
            SBOverflow -> case fromRangesTermsExact varsId of
                Just !r -> emitBig r (fromOnce once)
                Nothing -> fromOnce once

    afterAnotherSmall emitInt emitBig fallback s0 i1 gl1 !b1 left cont = scanLeft False IntSet.empty 0 left
      where
        -- Exact fallback on 'Terms' when a range bound doesn't fit
        -- 'smallValLimit' (e.g. @uint64_t@/@size_t@ limits) or @addSmall@ overflows.
        exactOnTerms = scanExact False IntSet.empty 0 left
          where
            scanExact !hasUnb !unbAmong !before TNil =
                let among = if hasUnb then unbAmong else sharingTerms left
                in if IntSet.null among then cont
                   else IntSet.foldr stepExact cont among
              where
                !b1I = toInteger b1
                stepExact i2 rest = case sums ! i2 of
                    BigSum{} -> fallback
                    SmallSum gl2 b2
                        | i2 < i1 && IntSet.member i2 s0 && disjointTerms gl1 gl2 -> rest
                        | otherwise -> case timesInTerms left gl2 of
                            0 -> rest
                            k -> case deltaGExactOnTerms left (toInteger k) gl2 of
                                Nothing -> rest
                                Just !d ->
                                    let !b2' = if k == 1 then b2 else k * b2
                                    in emitBig (b1I + toInteger b2' + before + d) rest
            scanExact !hasUnb !unbAmong !before (TCons vid k rest) = case boundValExact vid (toInteger k) of
                Just !bv -> scanExact hasUnb unbAmong (before + bv) rest
                Nothing ->
                    let s = IntMap.findWithDefault IntSet.empty vid (sameSignMap k)
                        !u' = if hasUnb then IntSet.intersection unbAmong s else s
                    in if IntSet.null u' then cont else scanExact True u' before rest
        scanLeft !hasUnb !unbAmong !before TNil =
            let among = if hasUnb then unbAmong else sharingTerms left
            in if IntSet.null among then cont
               else IntSet.foldr step2 cont among
          where
            deltaGSmall k = go 0 left
              where
                go !acc _ TNil = SBOk acc
                go !acc TNil (TCons gx n grest) = case mulCoeffSmall k n of
                    Nothing -> SBOverflow
                    Just !kn -> case boundValSmall gx (negate kn) of
                        SBOk !d -> case addSmall acc d of
                            Just !acc' -> go acc' TNil grest
                            Nothing    -> SBOverflow
                        SBNone     -> SBNone
                        SBOverflow -> SBOverflow
                go !acc ls@(TCons lx old lrest) gs@(TCons gx n grest)
                    | lx < gx = go acc lrest gs
                    | lx > gx = case mulCoeffSmall k n of
                        Nothing -> SBOverflow
                        Just !kn -> case boundValSmall gx (negate kn) of
                            SBOk !d -> case addSmall acc d of
                                Just !acc' -> go acc' ls grest
                                Nothing    -> SBOverflow
                            SBNone     -> SBNone
                            SBOverflow -> SBOverflow
                    | otherwise = case mulCoeffSmall k n of
                        Nothing -> SBOverflow
                        Just !kn ->
                            let !new = old - kn
                            in case IntMap.lookup gx intsById of
                                Nothing -> if new == 0 then go acc lrest grest else SBNone
                                Just (CachedRange tag lo hi _) ->
                                    let !obRes =
                                            if old > 0 then
                                                if tag .&. 1 == 0 then SBOk 0
                                                else if tag .&. 2 == 0 then SBOverflow
                                                else maybe SBOverflow SBOk (mulCoeffVal old lo)
                                            else
                                                if tag .&. 4 == 0 then SBOk 0
                                                else if tag .&. 8 == 0 then SBOverflow
                                                else maybe SBOverflow SBOk (mulCoeffVal old hi)
                                    in case obRes of
                                        SBOverflow -> SBOverflow
                                        SBNone     -> SBNone
                                        SBOk !ob
                                            | new == 0 -> case addSmall acc (negate ob) of
                                                Just !acc' -> go acc' lrest grest
                                                Nothing    -> SBOverflow
                                            | otherwise ->
                                                let !nbRes =
                                                        if new > 0 then
                                                            if tag .&. 1 == 0 then SBNone
                                                            else if tag .&. 2 == 0 then SBOverflow
                                                            else maybe SBOverflow SBOk (mulCoeffVal new lo)
                                                        else
                                                            if tag .&. 4 == 0 then SBNone
                                                            else if tag .&. 8 == 0 then SBOverflow
                                                            else maybe SBOverflow SBOk (mulCoeffVal new hi)
                                                in case nbRes of
                                                    SBNone     -> SBNone
                                                    SBOverflow -> SBOverflow
                                                    SBOk !nb   -> case addSmall acc (nb - ob) of
                                                        Just !acc' -> go acc' lrest grest
                                                        Nothing    -> SBOverflow
            step2 i2 rest = case sums ! i2 of
                BigSum{} -> fallback
                SmallSum gl2 b2
                    | i2 < i1 && IntSet.member i2 s0 && disjointTerms gl1 gl2 -> rest
                    | otherwise -> case timesInTerms left gl2 of
                        0 -> rest
                        k -> case deltaGSmall k gl2 of
                            SBNone -> rest
                            SBOverflow -> case deltaGExactOnTerms left (toInteger k) gl2 of
                                Nothing -> rest
                                Just !d ->
                                    let !b2' = if k == 1 then b2 else k * b2
                                    in emitBig (toInteger b1 + toInteger b2' + toInteger before + d) rest
                            SBOk !d ->
                                let !b2' = if k == 1 then b2 else k * b2
                                in case addSmall before d >>= addSmall b2' >>= addSmall b1 of
                                    Just !total -> emitInt total rest
                                    Nothing     -> emitBig (toInteger b1 + toInteger b2' + toInteger before + toInteger d) rest
        scanLeft !hasUnb !unbAmong !before (TCons vid k rest) = case boundValSmall vid k of
            SBOk !bv -> case addSmall before bv of
                Just !before' -> scanLeft hasUnb unbAmong before' rest
                Nothing       -> exactOnTerms
            SBOverflow -> exactOnTerms
            SBNone ->
                let s = IntMap.findWithDefault IntSet.empty vid (sameSignMap k)
                    !u' = if hasUnb then IntSet.intersection unbAmong s else s
                in if IntSet.null u' then cont else scanLeft True u' before rest

    -- Exact 'Integer' fallback used when coefficients or intermediate bounds
    -- exceed the 64-bit 'Int' fast path.
    lowerWithExact vars c = case splitQuery vars c of
        Nothing           -> []
        Just ([], !baseC) -> [baseC]
        Just (varsId, !baseC) ->
            let s0 = sharing varsId
                once = taken varsId s0
                fromSums = [ b1 + r | (_, _, b1, left1) <- once, Just r <- [fromRanges left1] ]
                    ++ [ b1 + r | (i1, gl1, b1, left1) <- once, not (null left1), r <- afterAnother s0 i1 gl1 left1 ]
                candidates = maybe fromSums (: fromSums) (fromRanges varsId)
            in if baseC == 0 then candidates else map (+ baseC) candidates
      where
        splitQuery vs c0 = Map.foldrWithKey step (Just ([], c0)) vs
          where
            step v k rest = case Map.lookup v varId of
                Just vid -> case rest of
                    Just (xs, !acc) -> Just ((vid, k) : xs, acc)
                    Nothing         -> Nothing
                Nothing -> case boundValText v k of
                    Just !bv -> case rest of
                        Just (xs, !acc) -> Just (xs, acc + bv)
                        Nothing         -> Nothing
                    Nothing -> Nothing
        sharing = List.foldl' (\acc (vid, k) -> maybe acc (IntSet.union acc) (IntMap.lookup vid (sameSignMap k))) IntSet.empty
        taken left among = IntSet.foldr (\i rest ->
            let (gl, b) = entryToExact (sums ! i)
            in case timesIn left gl of
                Just k  -> (i, gl, mul k b, minus left k gl) : rest
                Nothing -> rest) [] among
        afterAnother s0 i1 gl1 left =
            let (unbounded, !before) = List.foldl' (\(us, !acc) (vid, k) -> case boundValExact vid k of
                    Just bv -> (us, acc + bv)
                    Nothing -> ((vid, k) : us, acc)) ([], 0) left
                among = case unbounded of
                    []           -> sharing left
                    (u, ku) : us -> List.foldl' (\acc (vid, kv) -> if IntSet.null acc then IntSet.empty else IntSet.intersection acc (IntMap.findWithDefault IntSet.empty vid (sameSignMap kv)))
                                           (IntMap.findWithDefault IntSet.empty u (sameSignMap ku)) us
                deltaG k = go 0 left
                  where
                    go !acc _ [] = Just acc
                    go !acc [] ((gx, n) : grest) =
                        let !new = negate (if k == 1 then n else mul k n)
                        in case boundValExact gx new of
                            Just !d -> go (acc + d) [] grest
                            Nothing -> Nothing
                    go !acc ls@((lx, old) : lrest) gs@((gx, n) : grest)
                        | lx < gx = go acc lrest gs
                        | lx > gx =
                            let !new = negate (if k == 1 then n else mul k n)
                            in case boundValExact gx new of
                                Just !d -> go (acc + d) ls grest
                                Nothing -> Nothing
                        | otherwise =
                            let !kn = if k == 1 then n else mul k n
                                !new = old - kn
                            in case IntMap.lookup gx intsById of
                                Nothing -> if new == 0 then go acc lrest grest else Nothing
                                Just (CachedRange _ _ _ (Range lo hi)) ->
                                    let !ob = case (if old > 0 then lo else hi) of
                                            Just x  -> mul old x
                                            Nothing -> 0
                                    in if new == 0 then go (acc - ob) lrest grest
                                       else case (if new > 0 then lo else hi) of
                                           Just y  -> go (acc + (mul new y - ob)) lrest grest
                                           Nothing -> Nothing
            in if IntSet.null among then []
               else IntSet.foldr (\i2 rest ->
                   let (gl2, b2) = entryToExact (sums ! i2)
                   in if i2 < i1 && IntSet.member i2 s0 && disjointSorted gl1 gl2
                      then rest
                      else case timesIn left gl2 of
                          Just k -> case deltaG k gl2 of
                              Just !d -> mul k b2 + before + d : rest
                              Nothing -> rest
                          Nothing -> rest) [] among
        disjointSorted [] _ = True
        disjointSorted _ [] = True
        disjointSorted xs@((x, _) : xr) ys@((y, _) : yr)
            | x < y     = disjointSorted xr ys
            | x > y     = disjointSorted xs yr
            | otherwise = False
        timesIn = go
          where
            go [] _ = Nothing
            go _ [] = Nothing
            go ls@((lx, m) : lrest) gs@((gx, n) : grest)
                | lx < gx = go lrest gs
                | lx > gx = go ls grest
                | n == 1 = if m > 0 then Just m else go lrest grest
                | n == -1 = if m < 0 then Just (negate m) else go lrest grest
                | m == n = Just 1
                | (m > 0) == (n > 0)
                , (q, 0) <- m `quotRem` n = Just q
                | otherwise = go lrest grest
        minus left k = go left
          where
            go xs [] = xs
            go [] ((gx, n) : grest) =
                let !kn = if k == 1 then n else mul k n
                in (gx, negate kn) : go [] grest
            go ls@((lx, a) : lrest) gs@((gx, n) : grest)
                | lx < gx = (lx, a) : go lrest gs
                | lx > gx =
                    let !kn = if k == 1 then n else mul k n
                    in (gx, negate kn) : go ls grest
                | otherwise =
                    let !kn = if k == 1 then n else mul k n
                        !d = a - kn
                    in if d == 0 then go lrest grest else (lx, d) : go lrest grest
        fromRanges = go 0
          where
            go !acc [] = Just acc
            go !acc ((vid, k) : rest) = case boundValExact vid k of
                Just !bv -> go (acc + bv) rest
                Nothing  -> Nothing
    boundValExact vid k = case IntMap.lookup vid intsById of
        Just (CachedRange _ _ _ (Range lo hi)) -> mul k <$> (if k > 0 then lo else hi)
        Nothing                                -> Nothing

upperLin :: Facts -> Lin -> Maybe Integer
upperLin facts l = negate <$> lowerLin facts (linScale (-1) l)

-- | Return 'True' if @l <= target@ is provable, stopping as soon as any
-- candidate upper bound meets @target@.
upperLinAtMost :: Facts -> Integer -> Lin -> Bool
upperLinAtMost facts target l = lowerLinAtLeast facts (negate target) (linScale (-1) l)

-- | Find upper bounds on @target@ using only @allowed@ variables, via
-- Fourier-Motzkin elimination ('eliminated'). Upper bounds on eliminated
-- variables are skipped so they don't flood the result with loose constants.
--
-- Puts any tightest bound first, then symbolic bounds before constants,
-- ordered by smallest constant and then smallest upper bound.
boundsIn :: (Text -> Bool) -> Facts -> Lin -> [Lin]
boundsIn _ Unreached _ = []
boundsIn allowed facts@Facts{} target =
    maybe [] (ordered . List.nub . concatMap bound) (eliminated keep (d : linScale (-1) d : system (not . keep) facts (linVars t)))
  where
    t = normalise facts target
    z = "#bound"
    -- Introduce @z == t@ via @z - t >= 0@ and @t - z >= 0@.
    d = linVar z `linMinus` t
    keep v = v == z || allowed v
    -- From @-a * z + r >= 0@, extract @z <= r@ when @a == 1@.
    bound (Lin vars c) = case Map.lookup z vars of
        Just (-1) -> [Lin (Map.delete z vars) c]
        _         -> []
    up l = negate <$> lowerLin facts (linScale (-1) l)
    ordered ls =
        let least = [ a | a <- ls, all (\b -> a == b || upperLinAtMost facts 0 (a `linMinus` b)) ls ]
            rest = List.sortOn (\a -> (abs (linConst a), maybe (1 :: Int, 0) (\hi -> (0, hi)) (up a))) (filter (`notElem` least) ls)
        in least ++ filter (not . Map.null . linVars) rest ++ filter (Map.null . linVars) rest

-- | Compute a tighter lower bound than 'lowerLin' by raising the bound up to
-- @mostRaised@ (2) steps with 'provedNonNegative' (starting at 0 if 'lowerLin'
-- returns 'Nothing'). Use this for postconditions that eliminate local
-- variables.
provedLower :: Facts -> Lin -> Maybe Integer
provedLower facts l = raise (1 :: Int) (lowerLin facts l)
  where
    raise n b
        | n > mostRaised = b
        | otherwise =
            let next = maybe 0 (+ 1) b
            in if provedNonNegative facts (l `linMinus` linConstant next) then raise (n + 1) (Just next) else b
    mostRaised = 2

-- | Return 'True' if @l0 >= 0@ is provable: first via 'lowerLin', then by
-- checking via 'eliminated' that @l0 <= -1@ contradicts the reachable
-- constraint system (tried first without variable upper bounds, then with).
provedNonNegative :: Facts -> Lin -> Bool
provedNonNegative Unreached _ = True
provedNonNegative facts@Facts{} l0 =
    lowerLinAtLeast facts 0 l0
    || (not (Map.null (fIneqs facts) && Map.null (fDefs facts))
        && any contradicts [True, False])
  where
    l = normalise facts l0
    neg = Lin (linVars (linScale (-1) l)) (negate (linConst l) - 1)
    -- When no inequality or definition touches the variables in @l@, only
    -- single-variable interval bounds remain, which 'lowerLinAtLeast' already
    -- checked completely.
    contradicts noMost = case systemParts (const noMost) facts (linVars l) of
        ([], _)       -> False
        (sums, bnds)  -> isNothing (eliminated (const False) (neg : sums ++ bnds))

-- | Collect the reachable constraint system around @start@ as inequalities
-- @l >= 0@: inequalities from 'fIneqs', bidirectional equalities from 'fDefs',
-- and interval bounds from 'fInts'. Upper bounds are omitted for variables
-- satisfying @noMost@.
system :: (Text -> Bool) -> Facts -> Map Text Integer -> [Lin]
system noMost facts start = uncurry (++) (systemParts noMost facts start)

systemParts :: (Text -> Bool) -> Facts -> Map Text Integer -> ([Lin], [Lin])
systemParts _ Unreached _ = ([], [])
systemParts noMost facts@Facts{} start = (sums, concatMap bounds (Set.toList vars))
  where
    known = [ l | (cg, b) <- Map.toList (fIneqs facts), let l = normalise facts (Lin (coeffsMap cg) (negate b)), not (most l) ]
        ++ concat [ [d `linMinus` linVar v, linVar v `linMinus` d] | (v, d0) <- Map.toList (fDefs facts), let d = normalise facts d0 ]
    -- Expand transitively from @start@ through constraints up to @maxVars@.
    (sums, vars) = reach (Map.keysSet start) known
    reach seen ls =
        let (near, far) = List.partition (any (`Set.member` seen) . Map.keys . linVars) ls
            seen' = seen <> Set.fromList (concatMap (Map.keys . linVars) near)
        in if null near || Set.size seen' > maxVars then (near, seen') else let (more, vs) = reach seen' far in (near ++ more, vs)
    maxVars = 24
    -- True if an inequality is a single-variable upper bound dropped by
    -- @noMost@.
    most (Lin vs _) = case Map.toList vs of
        [(v, n)] -> n < 0 && noMost v
        _        -> False
    bounds v = case Map.findWithDefault unknownRange v (fInts facts) of
        Range lo hi -> [ linVar v `linMinus` linConstant b | Just b <- [lo] ] ++ [ linConstant b `linMinus` linVar v | not (noMost v), Just b <- [hi] ]

-- | Project inequalities @l >= 0@ onto variables matching @keep@ via
-- Fourier-Motzkin elimination in minimum-product order. Returns 'Nothing' on a
-- contradiction, and caps the result at @maxSums@ (dropping inequalities only
-- weakens the bounds).
eliminated :: (Text -> Bool) -> [Lin] -> Maybe [Lin]
eliminated keep = go . tidy
  where
    maxSums = 160
    go ls
        | any contradiction ls = Nothing
        | otherwise =
            let counts = List.foldl' countLin Map.empty ls
            in case Map.toList counts of
                [] -> Just ls
                cs -> go (tidy (out (fst (List.minimumBy (\(_, (p1, n1)) (_, (p2, n2)) -> compare (p1 * n1) (p2 * n2)) cs))))
      where
        countLin acc (Lin vs _) = Map.foldlWithKey' addSign acc vs
        addSign acc v n
            | keep v = acc
            | n > 0 = Map.insertWith addPair v (1 :: Int, 0 :: Int) acc
            | n < 0 = Map.insertWith addPair v (0, 1) acc
            | otherwise = acc
        addPair (!a, !b) (!c, !d) = (a + c, b + d)
        out v =
            let (p, n, z) = List.foldl' (\(ps, ns, zs) l -> case compare (coef v l) 0 of
                    GT -> (l : ps, ns, zs)
                    LT -> (ps, l : ns, zs)
                    EQ -> (ps, ns, l : zs)) ([], [], []) ls
            in z ++ [ linScale (negate (coef v b)) a `linPlus` linScale (coef v a) b | a <- p, b <- n ]
    coef v = Map.findWithDefault 0 v . linVars
    contradiction (Lin vars c) = Map.null vars && c < 0
    -- Divide each inequality by its coefficient GCD, drop trivial ones, keep
    -- the tightest constant per coefficient vector, and cap at @maxSums@
    -- (preferring smaller constants over type bounds, then fewer variables).
    tidy = take maxSums . List.sortOn (\(Lin vars c) -> (abs c, Map.size vars)) . map (uncurry Lin) . Map.toList
        . Map.fromListWith min . map (\(Lin vars c) -> (vars, c)) . filter (not . trivial) . map reduce
    trivial (Lin vars c) = Map.null vars && c >= 0
    reduce l@(Lin vars c) = case Map.elems vars of
        [] -> l
        ks -> let g = foldr1 gcd (map abs ks) in if g <= 1 then l else Lin (Map.map (`div` g) vars) (c `div` g)

rangeOfLin :: Facts -> Lin -> Range
rangeOfLin facts l = Range (low l) (negate <$> low (linScale (-1) l))
  where
    low = lowerLin facts

lowerBound :: Facts -> Size -> Maybe Integer
lowerBound facts = \case
    Size l      -> lowerLin facts l
    Strided _ _ -> Nothing
    NullPointer -> Nothing

-- | Shrink a 'Size' after advancing a pointer by a non-negative bounded
-- amount (subtracting the upper bound). Returns 'Nothing' if the advance may
-- be negative or unbounded above, or if the size is not a plain 'Size'.
advance :: Range -> Size -> Maybe Size
advance r size = do
    k <- rHigh r
    lo <- rLow r
    if lo < 0 then Nothing else case size of
        Size l      -> Just (Size (l `linMinus` linConstant k))
        Strided _ _ -> Nothing
        NullPointer -> Nothing

-- | Buffer origin identifier for a stack/static array variable.
arrayOrigin :: Text -> Text
arrayOrigin v = v <> "#"

-- | Join two 'Facts' states, keeping what holds on both branches. @hints@
-- gives candidate buffer sizes (such as a struct field's paired length) for
-- joining pointers.
joinFacts :: (Text -> [Lin]) -> Facts -> Facts -> Facts
joinFacts = joinBounds True

-- | Get the least value of a sum if we only know the ranges of the variables.
lowOfRanges :: Map Text Range -> Map Text Integer -> Maybe Integer
lowOfRanges ints = Map.foldrWithKey (\v k low -> (+) <$> term v k <*> low) (Just 0)
  where
    term v k = Map.lookup v ints >>= \(Range lo hi) -> mul k <$> if k > 0 then lo else hi

-- | Join two states. If both have a bound for the same sum, one of them may
-- follow a tighter one from its other facts. @tighter@ looks for that. A loop
-- shouldn't, because a bound of its first iterations may not last.
joinBounds :: Bool -> (Text -> [Lin]) -> Facts -> Facts -> Facts
joinBounds _ _ Unreached b = b
joinBounds _ _ a Unreached = a
joinBounds tighter hints a b
    | isTrue# (reallyUnsafePtrEquality# a b) = a
    | otherwise =
        let ints = Map.intersectionWith hull (fInts a) (fInts b)
            linear = Map.mapMaybe id (Map.intersectionWith same (fLinear a) (fLinear b))
            -- Convert affine equalities @v = w + c@ on either side into candidate
            -- difference inequalities so bounds survive even when constants differ.
            made fs
                | Map.null (fLinear fs) = Set.empty
                | otherwise = Set.fromList (concat [ [mkCoeffs (Map.fromList [(v, 1), (w, -1)]), mkCoeffs (Map.fromList [(v, -1), (w, 1)])] | (v, (w, _)) <- Map.toList (fLinear fs) ])
            -- Substitute across @v = w + c@ in one branch's inequalities when the
            -- target variable has different intervals across branches (e.g. a
            -- loop result set to an index on one path and a constant on another).
            renamed fs
                | Map.null (fLinear fs) || Map.null (fIneqs fs) = Set.empty
                | otherwise = Set.fromList
                    [ mkCoeffs (Map.insert to n (Map.delete from g))
                    | cg <- Map.keys (fIneqs fs)
                    , let g = coeffsMap cg
                    , (v, (w, _)) <- Map.toList (fLinear fs)
                    , (from, to) <- [(w, v), (v, w)]
                    , Map.lookup to (fInts a) /= Map.lookup to (fInts b)
                    , Just n <- [Map.lookup from g]
                    , Map.notMember to g
                    ]
            extraBase = made a <> made b <> renamed a <> renamed b
            -- When a 'noneVar' @z@ is 0 on side @x@ (@v /= k@), lift upper bounds
            -- @u - v >= b@ to @u - v + (k + 1) * z >= b@ so they can survive the
            -- join with branch @y@ where @z@ may be 1.
            lifted x y =
                let zeros = [ (z, v, k) | (z, r) <- Map.toList (fInts x), r == exactly 0, Just (v, k) <- [noneOf z], Map.member z (fInts y) ]
                in if null zeros then Set.empty
                   else let allSums = Map.keysSet (fIneqs a) <> Map.keysSet (fIneqs b) <> extraBase
                        in Set.fromList
                            [ mkCoeffs (Map.insert z (k + 1) g)
                            | (z, v, k) <- zeros
                            , g <- Map.singleton v (-1) : [ g' | cg' <- Set.toList allSums, let g' = coeffsMap cg', Map.lookup v g' == Just (-1), Map.notMember z g' ]
                            ]
            extraKeys = Set.filter (\cg -> Map.notMember cg (fIneqs a) && Map.notMember cg (fIneqs b)) (extraBase <> lifted a b <> lifted b a)
            -- Limit the lower-bound search to the bound already known on the other
            -- side, keeping shared keys directly without lookups or queries.
            both = Map.intersectionWithKey shared (fIneqs a) (fIneqs b)
            shared cg x y
                | not tighter || x == y = min x y
                | x < y     = fromMaybe x (lowAUpTo y (Lin (coeffsMap cg) 0))
                | otherwise = fromMaybe y (lowB x (Lin (coeffsMap cg) 0))
            onlyA = Map.mapMaybeWithKey (\cg x -> min x <$> lowB x (Lin (coeffsMap cg) 0)) (Map.difference (fIneqs a) (fIneqs b))
            onlyB = Map.mapMaybeWithKey (\cg y -> min y <$> lowAUpTo y (Lin (coeffsMap cg) 0)) (Map.difference (fIneqs b) (fIneqs a))
            extra = if Set.null extraKeys then Map.empty else Map.fromList
                [ (cg, min x y)
                | cg <- Set.toList extraKeys
                , let l = Lin (coeffsMap cg) 0
                , Just x <- [lowA l]
                , Just y <- [lowB x l]
                ]
            ineqs = Map.unions (both : map (Map.filterWithKey tells) [onlyA, onlyB, extra])
            -- We don't need a sum that says no more than the ranges. An offset can
            -- lose its range later in a loop, so we keep the sums with one.
            tells cg low = any isOffsetVar (Map.keys g) || maybe True (< low) (lowOfRanges ints g)
              where g = coeffsMap cg
            lowA = lowerLin a
            lowAUpTo = lowerLinUpTo a
            lowB = lowerLinUpTo b
            defs = Map.mapMaybe id (Map.intersectionWith same (fDefs a) (fDefs b))
            -- Also substitute @w -> v@ for a one-sided link @v = w + c@ when @v@'s
            -- interval matches on both sides and the other branch relates @v@ and
            -- @w@; keep the result only if tighter than interval bounds alone.
            madeOnce fs other
                | Map.null (fLinear fs) || Map.null (fIneqs fs) || Map.null (fIneqs other) = Set.empty
                | otherwise = Set.fromList
                    [ mkCoeffs (Map.insert v n (Map.delete w g))
                    | (v, (w, _)) <- Map.toList (fLinear fs)
                    , Map.lookup v (fInts a) == Map.lookup v (fInts b)
                    , Map.notMember v (fLinear other)
                    , Map.foldrWithKey (\ck _ ok -> let k = coeffsMap ck in (Map.member v k && Map.member w k) || ok) False (fIneqs other)
                    , cg <- Map.keys (fIneqs fs)
                    , let g = coeffsMap cg
                    , Just n <- [Map.lookup w g]
                    , Map.notMember v g
                    ]
            onceKeys = Set.filter (\cg -> Map.notMember cg (fIneqs a) && Map.notMember cg (fIneqs b) && Set.notMember cg extraBase) (madeOnce a b <> madeOnce b a)
            onceMade
                | Set.null onceKeys = Map.empty
                | otherwise =
                    let ranged = fromKnown (Known Map.empty ints linear Map.empty defs Map.empty)
                    in Map.fromList
                        [ (cg, d)
                        | cg <- Set.toList onceKeys
                        , let l = Lin (coeffsMap cg) 0
                        , Just x <- [lowA l]
                        , Just y <- [lowB x l]
                        , let d = min x y
                        , not (lowerLinAtLeast ranged d l)
                        ]
            joined = fromKnown (Known Map.empty ints linear (if Map.null onceMade then ineqs else Map.union ineqs onceMade) defs (if tighter then joinApart a b else bothApart a b))
            pointers = Map.toList (Map.intersectionWith (,) (fPointers a) (fPointers b))
        in List.foldl' (joinPointer hints a b) joined pointers

-- | Loop-header join extending 'joinFacts': discovers linear invariants
-- between variables that change across the first iteration (constant
-- differences, constant sums involving pointer offsets, and integer-multiple
-- step ratios such as strided cursors), and tests caller-supplied candidate
-- @guesses@ and @limitGuesses@. A limit is a sum that stays at least 1: we keep that
-- bound and not the tighter one of the first iterations, which wouldn't last.
joinLoopFacts :: (Text -> [Lin]) -> [Map Text Integer] -> [Map Text Integer] -> Facts -> Facts -> Facts
joinLoopFacts hints guesses limitGuesses a b = case joinBounds False hints a b of
    joined@Facts{} | Facts{} <- a, Facts{} <- b ->
        let moved = [ v | (v, r) <- Map.toList (fInts a), maybe False (/= r) (Map.lookup v (fInts b)) ]
            point fs v = case Map.lookup v (fInts fs) of
                Just (Range (Just x) (Just y)) | x == y -> Just x
                _                                       -> Nothing
            -- Candidate ratios @(x, y, k)@ for @x - k * y@: constant
            -- difference (@k = 1@), constant sum (@k = -1@, e.g. pointer
            -- offset plus remaining length), or integer stride ratio from
            -- exact first-iteration deltas.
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
                [ (cg, min p q)
                | (u : ws) <- List.tails moved
                , w <- ws
                , (x, y, k) <- steps u w
                , g <- [Map.fromList [(x, 1), (y, negate k)], Map.fromList [(x, -1), (y, k)]]
                , let cg = mkCoeffs g
                , Map.notMember cg (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                -- Constant-sum invariants (@k == -1@) require exact equality
                -- @p == q@, so avoid capping @q@ at @p@.
                , Just q <- [(if k == -1 then lowerLin b else lowerLinUpTo b p) (Lin g 0)]
                , k /= -1 || p == q
                ]
            -- Retain caller-supplied loop-step guesses that have a finite
            -- lower bound on both entry and back-edge.
            stepped = Map.fromList
                [ (cg, min p q)
                | g <- guesses
                , let cg = mkCoeffs g
                , Map.notMember cg (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                , Just q <- [lowerLinUpTo b p (Lin g 0)]
                ]
            limited = Map.fromList
                [ (mkCoeffs g, 1)
                | g <- limitGuesses
                , all (\fs -> lowerLinAtLeast fs 1 (Lin g 0)) [a, b]
                ]
        in if Map.null apart && Map.null stepped && Map.null limited
           then joined
           else withKnown (\k -> k { kIneqs = Map.union limited (Map.unions [fIneqs joined, apart, stepped]) }) joined
    joined -> joined

-- | Join a pointer present on both branches: keep it unchanged if both sides
-- agree on origin and size, otherwise re-base it at a fresh @#joined@ origin
-- with the tightest buffer size provable on both branches.
joinPointer :: (Text -> [Lin]) -> Facts -> Facts -> Facts -> (Text, (Pointer, Pointer)) -> Facts
joinPointer hints a b acc (p, (pa, pb))
    | pa == pb = withPointers (Map.insert p pa) acc
    -- Join strided sizes with equal stride at offset 0 or with @NullPointer@.
    | strided (ptBase pa) || strided (ptBase pb) =
        let fromStart facts = atStart facts (linVar (offsetVar p))
            least s x y = case [ c | c <- hints p ++ [x, y], atLeast a x c, atLeast b y c ] of
                c : _ -> Just (Strided s c)
                []    -> Nothing
            base = case (ptBase pa, ptBase pb) of
                (Strided s x, Strided t y) | s == t, fromStart a, fromStart b -> least s x y
                (Strided s x, NullPointer) | fromStart a -> Just (Strided s (besideNull a b x))
                (NullPointer, Strided s y) | fromStart b -> Just (Strided s (besideNull b a y))
                _ -> Nothing
        in case base of
            Just sz -> setNewPointer p (p <> "#joined") sz (forgetInt (offsetVar p) acc)
            Nothing -> forgetVar p acc
    | otherwise =
        let size facts pt = case ptBase pt of
                Size l      -> Just (normalise facts (l `linMinus` linVar (offsetVar p)))
                Strided _ _ -> Nothing
                NullPointer -> Nothing
            -- Pick a symbolic remaining size provable on both sides (from
            -- @hints@, matching exact lengths, or either side's expression),
            -- falling back to the minimum constant lower bound. When one side
            -- is @NullPointer@, keep the other side's size, unless the pointer
            -- has a length ('besideNull').
            base = case (size a pa, size b pb) of
                (Nothing, Just y)
                    | null (hints p) -> kept b y
                    | otherwise      -> Just (Size (besideNull b a y))
                (Just x, Nothing)
                    | null (hints p) -> kept a x
                    | otherwise      -> Just (Size (besideNull a b x))
                (Just x, Just y) -> case [ c | c <- hints p ++ lengths x y ++ [x, y], movable c, atLeast a x c, atLeast b y c ] of
                    c : _ -> Just (Size c)
                    []    -> elements <$> (min <$> lowerLin a x <*> lowerLin b y)
                (Nothing, Nothing) -> Just NullPointer
            -- When the two branches have different constant sizes @m@ and @n@,
            -- look for a variable equal to @m@ on branch @a@ and @n@ on @b@.
            lengths (Lin xs m) (Lin ys n)
                | Map.null xs, Map.null ys, m /= n =
                    [ linVar v | (v, r) <- Map.toList (fInts a), r == exactly m, Map.lookup v (fInts b) == Just (exactly n) ]
                | otherwise = []
            kept facts l = if movable l then Just (Size l) else elements <$> lowerLin facts l
        in case base of
            Just sz -> setNewPointer p (p <> "#joined") sz (forgetInt (offsetVar p) acc)
            Nothing -> forgetVar p acc
  where
    -- A re-based size cannot reference the old pointer offset.
    movable = not . linMentions (offsetVar p)
    -- The size of a buffer that has a length and is null on the other side. A
    -- null buffer has 0 elements, so the length must be 0 there.
    besideNull facts nulls l
        | null (hints p) = l
        | otherwise = case [ c | c <- hints p, movable c, atLeast facts l c, atLeast nulls (linConstant 0) c ] of
            c : _ -> c
            []    -> linConstant 0

-- | Return 'True' if a 'Size' is 'Strided'.
strided :: Size -> Bool
strided Strided{} = True
strided _         = False

-- | Return 'True' if @l >= c@ is provable in @facts@.
atLeast :: Facts -> Lin -> Lin -> Bool
atLeast facts l c = lowerLinAtLeast facts 0 (l `linMinus` c)

-- | Return 'True' if a pointer offset expression is provably 0.
atStart :: Facts -> Lin -> Bool
atStart facts off = atLeast facts off (linConstant 0) && atLeast facts (linConstant 0) off

-- | Return 'True' if a 'Size' references integer variable @v@.
sizeMentions :: Text -> Size -> Bool
sizeMentions v = \case
    Size l      -> linMentions v l
    Strided s l -> s == v || linMentions v l
    NullPointer -> False

-- | Widen two 'Facts' states by dropping bounds, inequalities, and pointers
-- that changed between iterations.
widenFacts :: Facts -> Facts -> Facts
widenFacts = widenFactsKeeping Set.empty

-- | Restore pre-loop interval bounds and inequalities for variables unmodified
-- by a loop (including their 'noneVar' indicators).
keepingEntry :: Set.Set Text -> Facts -> Facts -> Facts
keepingEntry _ Unreached joined = joined
keepingEntry _ _ Unreached = Unreached
keepingEntry keep before@Facts{} joined@Facts{} = withKnown (\k -> k
    { kInts = Map.restrictKeys (fInts before) kept `Map.union` fInts joined
    , kIneqs = Map.unionWith max (Map.filterWithKey (\cg _ -> Map.keysSet (coeffsMap cg) `Set.isSubsetOf` kept) (fIneqs before)) (fIneqs joined)
    }) joined
  where
    kept = keep <> Set.fromList [ z | z <- Map.keys (fInts before), Just (v, _) <- [noneOf z], Set.member v keep ]

-- | Like 'widenFacts', but preserve bounds and inequalities over variables in
-- @keep@ (variables unmodified by the loop).
widenFactsKeeping :: Set.Set Text -> Facts -> Facts -> Facts
widenFactsKeeping _ Unreached new = new
widenFactsKeeping _ _ Unreached = Unreached
widenFactsKeeping keep old@Facts{} new@Facts{} = fromKnown Known
    { kPointers = Map.mapMaybe id (Map.intersectionWithKey pointer (fPointers old) (fPointers new))
    , kInts = Map.restrictKeys (fInts new) keep `Map.union` Map.intersectionWith bound (fInts old) (fInts new)
    , kLinear = Map.mapMaybe id (Map.intersectionWith same (fLinear old) (fLinear new))
    , kIneqs = Map.filterWithKey (\cg _ -> Map.keysSet (coeffsMap cg) `Set.isSubsetOf` keep) (fIneqs new) `Map.union` Map.mapMaybe id (Map.intersectionWith same (fIneqs old) (fIneqs new))
    , kDefs = Map.mapMaybe id (Map.intersectionWith same (fDefs old) (fDefs new))
    , kApart = bothApart old new
    }
  where
    bound (Range olo ohi) (Range nlo nhi) =
        Range (if nlo == olo then nlo else Nothing) (if nhi == ohi then nhi else Nothing)
    -- Keep a pointer if its size didn't change (ignoring new @#joined@ origins),
    -- either side is @NullPointer@, or a 'Strided' size only uses variables in
    -- @keep@. The loop doesn't change the rows that a pointer has if it changes
    -- neither the pointer nor the numbers.
    pointer p o n
        | ptBase o == ptBase n = Just n
        | Strided s l <- ptBase n, all (`Set.member` keep) (p : s : Map.keys (linVars l)) = Just n
        | ptBase o == NullPointer = Just n
        | ptBase n == NullPointer = Just o
        | otherwise = Nothing

same :: Eq a => a -> a -> Maybe a
same x y = if x == y then Just x else Nothing

-- | Forget an integer variable @v@: if @v = w + c@ (from 'fLinear' or a pair
-- of opposite inequalities in 'fIneqs'), transfer all facts about @v@ onto
-- @w + c@; otherwise project @v@ out via 'eliminateInt'.
forgetInt :: Text -> Facts -> Facts
forgetInt _ Unreached = Unreached
forgetInt v facts
    | not inOther = withoutApart v (if Map.member v (fInts facts) then setRange v unknownRange facts else facts)
    | otherwise = case Map.lookup v (fLinear facts) of
        Just (w, c) -> moveTo w c
        Nothing -> case [ (x, d) | (x, (r, d)) <- Map.toList (fLinear facts), r == v ] ++ equalities of
            (x, d) : _ -> moveTo x (negate d)
            []         -> eliminateInt v facts
  where
    inOther = Map.member v (fLinear facts)
        || Map.foldr (\r ok -> fst r == v || ok) False (fLinear facts)
        || Map.foldrWithKey (\cg _ ok -> Map.member v (coeffsMap cg) || ok) False (fIneqs facts)
        || Map.member v (fDefs facts)
        || Map.foldr (\l ok -> linMentions v l || ok) False (fDefs facts)
        || Map.foldr (\pt ok -> sizeMentions v (ptBase pt) || ok) False (fPointers facts)
    -- Recover @x = v + d@ from @x - v >= d@ and @v - x >= -d@.
    equalities = List.sortOn fst
        [ (x, d)
        | (cg, d) <- Map.toList touched
        , let g = coeffsMap cg
        , Map.size g == 2
        , Map.lookup v g == Just (-1)
        , [(x, 1)] <- [Map.toList (Map.delete v g)]
        , x /= v
        , Map.lookup (mkCoeffs (Map.fromList [(v, 1), (x, -1)])) touched == Just (negate d)
        ]
    -- Substitute @v = w + c@ everywhere and re-anchor links from @v@ onto @w@.
    moveTo w c =
        let as = linVar w `linPlus` linConstant c
            put l = substitute (\x -> if x == v then as else linVar x) l
            Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
            wRange = intersectRange (Range (subtract c <$> lo) (subtract c <$> hi)) (Map.findWithDefault unknownRange w (fInts facts))
            moved = fromKnown Known
                { kPointers = Map.mapMaybe (\pt -> case ptBase pt of
                                          Size l | linMentions v l -> Just pt { ptBase = Size (put l) }
                                          -- Remove strided sizes when
                                          -- forgetting the stride variable.
                                          Strided s _ | s == v -> Nothing
                                          Strided s l | linMentions v l -> Just pt { ptBase = Strided s (put l) }
                                          _ -> Just pt) (fPointers facts)
                , kInts = Map.delete v (fInts facts)
                , kDefs = without v (fDefs facts)
                , kLinear = Map.mapMaybeWithKey (\y (r, e) -> if y == v || y == w then Nothing
                                                               else if r == v then Just (w, e + c) else Just (r, e)) (fLinear facts)
                , kIneqs = Map.unionWith max untouched $ Map.fromListWith max
                    [ (mkCoeffs g', negate c')
                    | (cg, b) <- Map.toList touched
                    , let Lin g' c' = put (Lin (coeffsMap cg) (negate b))
                    , not (Map.null g')
                    ]
                , kApart = Map.unionWith Set.union (Map.delete v (apartOf facts))
                    (maybe Map.empty (Map.singleton w . Set.map (subtract c)) (Map.lookup v (apartOf facts)))
                }
        in setRange w wRange moved
    (touched, untouched) = Map.partitionWithKey (\cg _ -> Map.member v (coeffsMap cg)) (fIneqs facts)

-- | Largest coefficient allowed in inequalities created by 'eliminateInt'
-- (2 is enough for halving).
mostTimesEliminated :: Integer
mostTimesEliminated = 2

-- | Eliminate an integer variable @v@ from @facts@ by projecting it out of
-- inequalities (using interval bounds and pairwise Fourier-Motzkin
-- combination) and out of pointer sizes.
eliminateInt :: Text -> Facts -> Facts
eliminateInt _ Unreached = Unreached
eliminateInt v facts = fromKnown Known
    { kPointers = Map.mapMaybe base (fPointers facts)
    , kInts = Map.delete v (fInts facts)
    , kLinear = Map.filter ((/= v) . fst) (Map.delete v (fLinear facts))
    , kDefs = without v (fDefs facts)
    , kIneqs = Map.unionWith max untouched $ Map.fromListWith max $
        [ (mkCoeffs g', b')
        | (g, b) <- touchedList
        , Just (Lin g' b') <- [eliminate (Lin g (negate b))]
        , not (Map.null g')
        ] ++
        -- Pairwise Fourier-Motzkin elimination on @v@ (combining @k1 > 0@ with
        -- @k2 < 0@), reducing by coefficient GCD and rounding the lower bound
        -- up. Cap variable count and coefficients to prevent loop blowup.
        [ (mkCoeffs (if d <= 1 then g' else Map.map (`div` d) g'), if d <= 1 then b' else ceilDiv b' d)
        | (g1, k1, b1) <- posTouched
        , (g2, k2, b2) <- negTouched
        , let g' = Map.filter (/= 0) (Map.unionWith (+) (Map.map (* negate k2) g1) (Map.map (* k1) g2))
              b' = mul (negate k2) b1 + mul k1 b2
              d = List.foldl' gcd 0 (Map.elems g')
        , not (Map.null g'), Map.size g' <= 3
        , all ((<= mostTimesEliminated) . abs . (\c -> if d <= 1 then c else c `div` d)) g'
        ]
    , kApart = Map.delete v (apartOf facts)
    }
  where
    (touched, untouched) = Map.partitionWithKey (\cg _ -> Map.member v (coeffsMap cg)) (fIneqs facts)
    touchedList = [ (coeffsMap cg, b) | (cg, b) <- Map.toList touched ]
    posTouched = [ (Map.delete v g, k, b) | (g, b) <- touchedList, Just k <- [Map.lookup v g], k > 0 ]
    negTouched = [ (Map.delete v g, k, b) | (g, b) <- touchedList, Just k <- [Map.lookup v g], k < 0 ]
    Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
    -- Replace @v@ in @g >= b@ with its worst-case interval bound.
    eliminate l = case Map.lookup v (linVars l) of
        Nothing -> Just (Lin (linVars l) (negate (linConst l)))
        Just k  -> do
            worst <- if k > 0 then hi else lo
            let Lin g c = l { linVars = Map.delete v (linVars l) } `linPlus` linConstant (k * worst)
            return (Lin g (negate c))
    -- Replace @v@ in a pointer size with its worst-case linear bound (from
    -- 'fIneqs') or interval bound.
    base pt = case ptBase pt of
        Size l | Just k <- Map.lookup v (linVars l) -> do
            worst <- listToMaybe (bounds k) <|> (linConstant <$> if k > 0 then lo else hi)
            return pt { ptBase = Size (l { linVars = Map.delete v (linVars l) } `linPlus` linScale k worst) }
        Strided s _ | s == v -> Nothing
        Strided s l | Just k <- Map.lookup v (linVars l) -> do
            worst <- listToMaybe (bounds k) <|> (linConstant <$> if k > 0 then lo else hi)
            return pt { ptBase = Strided s (l { linVars = Map.delete v (linVars l) } `linPlus` linScale k worst) }
        _ -> Just pt
    -- Candidate linear bounds on @v@: @v >= b - rest@ (when @k > 0@) or
    -- @v <= rest - b@ (when @k < 0@).
    bounds k =
        [ if k > 0 then Lin (Map.map negate rest) b else Lin rest (negate b)
        | (g, b) <- List.sortOn fst
            [ (g, b)
            | (g, b) <- touchedList
            , Map.lookup v g == Just (signum k)
            , Map.size g > 1, Map.size g <= 4
            ]
        , let rest = Map.delete v g
        ]

-- | Forget all facts about a variable (its pointer target, null indicator,
-- pointer offset, and integer value).
forgetVar :: Text -> Facts -> Facts
forgetVar v = withPointers (Map.delete v) . forgetInt (nullVar v) . forgetInt (offsetVar v) . forgetInt v

setRange :: Text -> Range -> Facts -> Facts
setRange _ _ Unreached = Unreached
setRange v r facts@(Reached k d _)
    -- Contradictory interval makes the program point unreachable.
    | isEmptyRange r = Unreached
    | cur == next = facts
    -- Reuse 'Derived' unless the singleton value of @v@ changed.
    | exactValue cur == exactValue next = Reached k' d (intCache k' d)
    | otherwise = fromKnown k'
  where
    cur = Map.lookup v (kInts k)
    next = if r == unknownRange then Nothing else Just r
    k' = k { kInts = if r == unknownRange then Map.delete v (kInts k) else Map.insert v r (kInts k) }

exactValue :: Maybe Range -> Maybe Integer
exactValue = \case
    Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
    _                                           -> Nothing

-- | Intersect multiple variable ranges into 'fInts' in a single pass,
-- allocating at most one 'Known' and reusing 'Derived' unless a singleton
-- bound changed.
addRangeBounds :: [(Text, Range)] -> Facts -> Facts
addRangeBounds _ Unreached = Unreached
addRangeBounds updates facts@(Reached k d _) = go (kInts k) False False updates
  where
    go !ints !changed !exactChanged []
        | not changed = facts
        | exactChanged = fromKnown k'
        | otherwise = Reached k' d (intCache k' d)
      where
        k' = k { kInts = ints }
    go !ints !changed !exactChanged ((v, canHold) : rest) = case Map.lookup v ints of
        Just r
            | r `within` canHold -> go ints changed exactChanged rest
            | otherwise ->
                let r' = intersectRange canHold r
                in if isEmptyRange r' then Unreached
                   else let ints' = if r' == unknownRange then Map.delete v ints else Map.insert v r' ints
                            ec = exactChanged || exactValue (Just r) /= exactValue (if r' == unknownRange then Nothing else Just r')
                        in go ints' True ec rest
        Nothing
            | isEmptyRange canHold -> Unreached
            | canHold == unknownRange -> go ints changed exactChanged rest
            | otherwise ->
                let ec = exactChanged || isJust (exactValue (Just canHold))
                in go (Map.insert v canHold ints) True ec rest

-- | Record the affine equality @v = w + c@ in 'fLinear'.
setLinear :: Text -> Maybe (Text, Integer) -> Facts -> Facts
setLinear _ _ Unreached = Unreached
setLinear v rel facts = case rel of
    -- Flatten chains so @v@ points directly to the root of @w@.
    Just (w, c) | w /= v ->
        let target = case Map.lookup w (fLinear facts) of
                Just (u, d) | u /= v -> (u, c + d)
                _                    -> (w, c)
        in if Map.lookup v (fLinear facts) == Just target
           then facts
           else withKnown (\k -> k { kLinear = Map.insert v target (kLinear k) }) facts
    _ -> facts

-- | Record a linear inequality @l >= 0@ (tightening 'fInts' directly when @l@
-- mentions a single variable with coefficient 1 or -1).
addIneq :: Lin -> Facts -> Facts
addIneq _ Unreached = Unreached
addIneq l facts = case Map.toList vars of
    []        -> facts
    [(v, 1)]  -> raise v (Just bound) Nothing
    [(v, -1)] -> raise v Nothing (Just (negate bound))
    _         ->
        let cg = mkCoeffs vars
        in case Map.lookup cg (fIneqs facts) of
            Just old | old >= bound -> facts
            _                       -> withKnown (\k -> k { kIneqs = Map.insert cg bound (kIneqs k) }) facts
  where
    -- Store @vars >= -c@ un-normalised so it updates when variables move.
    Lin vars c = l
    bound = negate c
    raise v newLo newHi =
        let Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
        in setRange v (intersectRange (Range lo hi) (Range newLo newHi)) facts

apartOf :: Facts -> Map Text (Set.Set Integer)
apartOf Unreached       = Map.empty
apartOf (Reached k _ _) = kApart k

-- | Record @l /= 0@ if @l@ is a variable plus or minus a constant.
addApart :: Lin -> Facts -> Facts
addApart _ Unreached = Unreached
addApart l facts@(Reached k d ic) = case oneApart facts l of
    Just (v, n) -> Reached k { kApart = Map.insertWith Set.union v (Set.singleton n) (kApart k) } d ic
    Nothing     -> facts

-- | Check whether 'addApart' or the range of a variable tells us @l /= 0@.
isApart :: Facts -> Lin -> Bool
isApart facts l = maybe False (uncurry (hasNot facts)) (oneApart facts l)

-- | The variable and the value it doesn't have if @l /= 0@.
oneApart :: Facts -> Lin -> Maybe (Text, Integer)
oneApart facts l = case Map.toList vars of
    [(v, 1)]  -> Just (v, negate c)
    [(v, -1)] -> Just (v, c)
    _         -> Nothing
  where Lin vars c = normalise facts l

hasNot :: Facts -> Text -> Integer -> Bool
hasNot facts v n = maybe False (Set.member n) (Map.lookup v (apartOf facts))
    || isEmptyRange (intersectRange (exactly n) (Map.findWithDefault unknownRange v (fInts facts)))

-- | Keep the values that a variable has on neither side.
joinApart :: Facts -> Facts -> Map Text (Set.Set Integer)
joinApart a b = Map.filter (not . Set.null) (Map.unionWith Set.union (notIn b (apartOf a)) (notIn a (apartOf b)))
  where notIn facts = Map.mapWithKey (Set.filter . hasNot facts)

-- | Like 'joinApart', but only keep what we have on both sides. A loop could
-- otherwise add another value in each round and never end.
bothApart :: Facts -> Facts -> Map Text (Set.Set Integer)
bothApart a b = Map.filter (not . Set.null) (Map.intersectionWith Set.intersection (apartOf a) (apartOf b))

withoutApart :: Text -> Facts -> Facts
withoutApart v facts = case facts of
    Reached k d ic | Map.member v (kApart k) -> Reached k { kApart = Map.delete v (kApart k) } d ic
    _                                        -> facts

-- | Fix @v = n@ and propagate the constant into every multi-variable
-- inequality mentioning @v@.
settle :: Text -> Integer -> Facts -> Facts
settle _ _ Unreached = Unreached
settle v n facts = List.foldl' (flip addIneq) (setRange v (exactly n) facts)
    [ Lin (Map.delete v g) (c * n - b) | (cg, b) <- Map.toList (fIneqs facts), let g = coeffsMap cg, Just c <- [Map.lookup v g], Map.size g > 1 ]

-- | Given @v = w + d@, propagate inequalities mentioning either variable to
-- the other.
equate :: Text -> Text -> Integer -> Facts -> Facts
equate _ _ _ Unreached = Unreached
equate v w d facts = List.foldl' (flip addIneq) facts
    [ Lin (Map.insert to n (Map.delete from g)) (n * shift - b)
    | (from, to, shift) <- [(v, w, d), (w, v, negate d)]
    , (cg, b) <- Map.toList (fIneqs facts)
    , let g = coeffsMap cg
    , Just n <- [Map.lookup from g]
    , Map.notMember to g
    ]

-- | Set @v = l@, updating its range and adding either a 'fLinear' link (for
-- @w + c@), or both inequalities (plus 'fDefs' when @v@ isn't in @l@).
setIntLin :: Text -> Lin -> Facts -> Facts
setIntLin _ _ Unreached = Unreached
setIntLin v l facts@Facts{} =
    let base = if Map.null (fDefs facts) then facts
               else let defs = without v (fDefs facts)
                    in if Map.size defs == Map.size (fDefs facts) then facts else withKnown (\k -> k { kDefs = defs }) facts
        facts' = setRange v (rangeOfLin facts l) base
    in case Map.toList (linVars l) of
        [(w, 1)] -> setLinear v (Just (w, linConst l)) facts'
        []       -> facts'
        _ | linMentions v l -> addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) facts')
          | otherwise -> case addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) facts') of
                Unreached     -> Unreached
                added@Facts{} -> withKnown (\k -> k { kDefs = Map.insert v l (kDefs k) }) added

-- | Remove definitions for @v@ and any definitions that reference @v@.
without :: Text -> Map Text Lin -> Map Text Lin
without v = Map.filterWithKey (\u l -> u /= v && not (linMentions v l))

-- | Update facts for an in-place shift @v += e@ (where @e@ does not mention
-- @v@), rewriting old facts using @v_old = v - e@.
moveInt :: Text -> Lin -> Facts -> Facts
moveInt _ _ Unreached = Unreached
moveInt v e facts = case Map.findWithDefault unknownRange v (fInts facts) of
    -- If @v@ had an exact constant value @lo@, @v@ is now @lo + e@.
    Range (Just lo) (Just hi) | lo == hi, not (Map.null (linVars e)) ->
        let l = linConstant lo `linPlus` e
        in case Map.toList (linVars e) of
            [(w, 1)] -> setLinear v (Just (w, linConst l)) kept
            _        -> addIneq (l `linMinus` linVar v) (addIneq (linVar v `linMinus` l) kept)
    _ -> kept
  where
    -- When @e@ is non-constant, affine links involving @v@ leave 'fLinear' but
    -- remain valid as shifted bidirectional inequalities.
    kept
        | Map.null (linVars e) = moved
        | otherwise = List.foldl' (\fs d -> addIneq d (addIneq (linScale (-1) d) fs)) moved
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
        , kIneqs = if Map.null (linVars e)
            then Map.mapWithKey (\cg b -> case Map.lookup v (coeffsMap cg) of
                Just k  -> b + mul k (linConst e)
                Nothing -> b) (fIneqs facts)
            else let (touched, untouched) = Map.partitionWithKey (\cg _ -> Map.member v (coeffsMap cg)) (fIneqs facts)
                 in if Map.null touched then untouched
                    else Map.unionWith max untouched $ Map.fromListWith max
                        [ (mkCoeffs g', b + mul k (linConst e))
                        | (cg, b) <- Map.toList touched
                        , let g = coeffsMap cg
                              k = Map.findWithDefault 0 v g
                              Lin g' _ = Lin g 0 `linMinus` linScale k (Lin (linVars e) 0)
                        , not (Map.null g')
                        ]
        , kApart = if Map.null (linVars e)
            then Map.adjust (Set.map (+ linConst e)) v (apartOf facts)
            else Map.delete v (apartOf facts)
        }
    -- v_old = v - e
    subst l = case Map.lookup v (linVars l) of
        Just k  -> l `linMinus` linScale k e
        Nothing -> l
    substSize (Size l) = Just (Size (subst l))
    -- Remove strided sizes when the stride variable changes.
    substSize (Strided s l)
        | s == v    = Nothing
        | otherwise = Just (Strided s (subst l))
    substSize NullPointer = Just NullPointer
    -- For @v += k@: @u = v + c@ becomes @u = v + (c - k)@, and @v = w + c@
    -- becomes @v = w + (c + k)@.
    shiftLinear k u (w, c)
        | w == v    = (w, c - k)
        | u == v    = (w, c + k)
        | otherwise = (w, c)

-- | Update facts for an in-place shift @v += d@ when we only know @d@'s range
-- @r = Range lo hi@. Shifts every inequality mentioning @v@ by @lo@ (when
-- @k > 0@) or @hi@ (when @k < 0@), dropping it if that endpoint is unknown.
moveIntRange :: Text -> Range -> Facts -> Facts
moveIntRange _ _ Unreached = Unreached
moveIntRange v r@(Range lo hi) facts = List.foldl' (flip addIneq) moved shiftedLinear
  where
    -- Equalities @u = w + c@ involving @v@ leave 'fLinear', but survive as
    -- one-sided inequalities where @r@ has a finite endpoint.
    shiftedLinear = concat
        [ [ Lin (Map.fromList [(u, 1), (w, -1)]) (negate c - d) | Just d <- [if u == v then lo else negate <$> hi] ]
          ++ [ Lin (Map.fromList [(u, -1), (w, 1)]) (c + d) | Just d <- [if u == v then hi else negate <$> lo] ]
        | (u, (w, c)) <- Map.toList (fLinear facts)
        , u == v || w == v
        ]
    moved = fromKnown Known
        { kPointers = Map.mapMaybe (\pt -> (\b -> pt { ptBase = b }) <$> substSize (ptBase pt)) (fPointers facts)
        , kDefs = without v (fDefs facts)
        , kInts = Map.adjust (\old -> rangeArith C.BopPlus old r) v (fInts facts)
        , kLinear = Map.filter ((/= v) . fst) (Map.delete v (fLinear facts))
        , kIneqs = Map.mapMaybeWithKey shiftIneq (fIneqs facts)
        , kApart = Map.delete v (apartOf facts)
        }
    shiftIneq cg b = case Map.lookup v (coeffsMap cg) of
        Nothing -> Just b
        Just k
            | k > 0     -> (\d -> b + mul k d) <$> lo
            | k < 0     -> (\d -> b + mul k d) <$> hi
            | otherwise -> Just b
    substSize (Size l) = Size <$> substLin l
    substSize (Strided s l)
        | s == v    = Nothing
        | otherwise = Strided s <$> substLin l
    substSize NullPointer = Just NullPointer
    substLin l = case Map.lookup v (linVars l) of
        Nothing -> Just l
        Just k
            | k > 0     -> (\d -> l `linMinus` linConstant (mul k d)) <$> hi
            | k < 0     -> (\d -> l `linMinus` linConstant (mul k d)) <$> lo
            | otherwise -> Just l

-- | Set pointer @p@ to @origin + off@ with buffer size @base@.
setPointer :: Text -> Text -> Lin -> Size -> Facts -> Facts
setPointer _ _ _ _ Unreached = Unreached
setPointer p o off base facts
    -- In-place advance within the same origin (e.g. @p = p + k@).
    | Just (Pointer o' _) <- Map.lookup p (fPointers facts), o' == o, linMentions var off =
        let rest = off `linMinus` linVar var
        in if linMentions var rest then forgetVar p facts else moveInt var rest facts
    | otherwise = case setIntLin var off (forgetVar p facts) of
        Unreached -> Unreached
        facts'    -> withPointers (Map.insert p (Pointer o base)) facts'
  where
    var = offsetVar p

-- | Set pointer @p@ to offset 0 of a newly acquired buffer at origin @o@. Any
-- existing pointer still carrying origin @o@ (e.g. from a prior loop
-- iteration) belongs to a different allocation, so its origin is retired with
-- a @!@ suffix to prevent invalid pointer comparisons.
setNewPointer :: Text -> Text -> Size -> Facts -> Facts
setNewPointer _ _ _ Unreached = Unreached
setNewPointer p o base facts =
    let retired = withPointers (Map.map retire) facts
    in setPointer p o (linConstant 0) base retired
  where
    retire pt
        | ptOrigin pt == o = pt { ptOrigin = o <> "!" }
        | otherwise        = pt

-- | Return 'True' if pointers sharing this origin refer to the same buffer
-- instance and may be compared (i.e. not retired by 'setNewPointer').
comparableOrigin :: Text -> Bool
comparableOrigin = not . ("!" `T.isSuffixOf`)

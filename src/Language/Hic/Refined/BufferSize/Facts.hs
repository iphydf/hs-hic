{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE StrictData        #-}

-- | Abstract domain of facts at a program point: pointer origins and buffer
-- sizes, integer interval bounds, affine equalities, and linear inequalities.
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
linPlus (Lin a c) (Lin b d) = Lin (Map.filter (/= 0) (Map.unionWith (+) a b)) (c + d)

linScale :: Integer -> Lin -> Lin
linScale k (Lin a c) = Lin (Map.filter (/= 0) (Map.map (* k) a)) (k * c)

linMinus :: Lin -> Lin -> Lin
linMinus a b = linPlus a (linScale (-1) b)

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

-- | Synthetic variable capturing a location's value at function entry
-- ('madeChanges').
entryVar :: Text -> Text
entryVar n = n <> "#entry"

-- | Synthetic variable capturing a location's value immediately before a call
-- that summarises its delta ('envMadeChanges').
beforeVar :: Text -> Text
beforeVar n = n <> "#before"

-- | Synthetic 0/1 indicator for whether @v@ equals the sentinel value @k@ for
-- "none" ('unlessNone'): 1 when @v == k@, 0 otherwise.
noneVar :: Text -> Integer -> Text
noneVar v k = v <> "=" <> T.pack (show k)

-- | Parse a 'noneVar' name back into @(variable, sentinel)@.
noneOf :: Text -> Maybe (Text, Integer)
noneOf z = case T.breakOnEnd "=" z of
    (pre, k) | Just v <- T.stripSuffix "=" pre, not (T.null v), Just n <- readMaybe (T.unpack k) -> Just (v, n)
    _ -> Nothing

-- | Return 'True' if an integer variable name is a pointer 'offsetVar'.
isOffsetVar :: Text -> Bool
isOffsetVar = T.isSuffixOf "@"

-- | Facts known at a program point, paired with lazily computed query indices
-- ('Derived'). Constructors are kept private so updates always go through
-- 'fromKnown' (or preserve 'Derived' only when its inputs are unchanged),
-- keeping the cache consistent with 'Known'.
data Facts
    = Unreached
    | Reached Known ~Derived

-- | Core abstract state without the derived query cache.
data Known = Known
    { kPointers :: Map Text Pointer
    , kInts     :: Map Text Range
    , kLinear   :: Map Text (Text, Integer)
      -- ^ Affine equalities @v = w + c@.
    , kIneqs    :: Map (Map Text Integer) Integer
      -- ^ Linear lower bounds @sum (k_i * v_i) >= b@.
    , kDefs     :: Map Text Lin
      -- ^ Exact linear definitions @v = l@ not represented in 'kLinear'
      -- (multi-variable or scaled). Both directions are also recorded in
      -- 'kIneqs'; 'kDefs' accelerates bound derivation and is invalidated
      -- whenever @v@ or any variable in @l@ changes.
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

-- | Lazily computed index over 'Known' for linear bound queries: normalised
-- inequalities (directly and with 'kDefs' expanded), plus non-unit
-- coefficients (@|n| > 1@) per variable in 'kIneqs'. Depends only on
-- 'kIneqs', 'kDefs', 'kLinear', and singleton (exact) intervals in 'kInts'.
data Derived = Derived
    { dDirect    :: ~KnownSums
    , dThrough   :: ~KnownSums
    , dManyTimes :: ~(Map Text [Integer])
    }

-- | Indexed inequalities @g >= b@ (by sequential ID) together with a reverse
-- map from each variable to the IDs of inequalities mentioning it.
data KnownSums = KnownSums (IntMap.IntMap (Map Text Integer, Integer)) (Map Text IntSet.IntSet)

fromKnown :: Known -> Facts
fromKnown k = let facts = Reached k (derive facts) in facts

-- | Transform 'Known' and recompute 'Derived'.
withKnown :: (Known -> Known) -> Facts -> Facts
withKnown _ Unreached     = Unreached
withKnown f (Reached k _) = fromKnown (f k)

-- | Transform the pointer map while reusing 'Derived', since linear bound
-- indices do not depend on pointers.
withPointers :: (Map Text Pointer -> Map Text Pointer) -> Facts -> Facts
withPointers _ Unreached     = Unreached
withPointers f (Reached k d) = Reached k { kPointers = f (kPointers k) } d

derive :: Facts -> Derived
derive facts = Derived
    { dDirect = knownSums (normalise facts) facts
    , dThrough = knownSums (expanded facts) facts
    , dManyTimes = Map.fromListWith (++) [ (x, [n]) | g <- Map.keys (fIneqs facts), (x, n) <- Map.toList g, abs n > 1 ]
    }

-- | Normalise every inequality in 'fIneqs' using @norm@ and index the
-- non-empty results by their remaining variables.
knownSums :: (Lin -> Lin) -> Facts -> KnownSums
knownSums norm facts = KnownSums
    (IntMap.fromDistinctAscList (zip [0 ..] entries))
    (Map.fromListWith IntSet.union [ (v, IntSet.singleton i) | (i, (g', _)) <- zip [0 ..] entries, v <- Map.keys g' ])
  where
    entries = [ (g', b - gc) | (g, b) <- Map.toList (fIneqs facts), let Lin g' gc = norm (Lin g 0), not (Map.null g') ]

-- | Normalise a linear expression and expand 'fDefs' up to two levels deep.
expanded :: Facts -> Lin -> Lin
expanded facts = normalise facts . substitute defined . substitute defined . normalise facts
  where
    defined v = Map.findWithDefault (linVar v) v (fDefs facts)

noFacts :: Facts
noFacts = fromKnown (Known Map.empty Map.empty Map.empty Map.empty Map.empty)

-- | Map a transformation over every integer interval in 'fInts'.
mapRanges :: (Text -> Range -> Range) -> Facts -> Facts
mapRanges f = withKnown (\k -> k { kInts = Map.mapWithKey f (kInts k) })

-- | Insert linear lower bounds for keys not already present in 'fIneqs'.
addSums :: Map (Map Text Integer) Integer -> Facts -> Facts
addSums sums = withKnown (\k -> k { kIneqs = Map.union (kIneqs k) sums })

-- | Substitute exact equalities into a linear expression: replace @v = w + c@
-- from 'fLinear' and exact constants from 'fInts'. Used only for bound
-- queries; stored inequalities keep their original variables.
normalise :: Facts -> Lin -> Lin
normalise Unreached l = l
normalise facts l
    -- Fast path when no variable can be substituted or stripped.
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

-- | Compute the tightest derivable lower bound on a linear expression using
-- interval bounds, up to two inequalities from 'fIneqs', and cached 'Derived'
-- indices (both directly and with 'fDefs' expanded).
lowerLin :: Facts -> Lin -> Maybe Integer
lowerLin facts = \l -> case lows l of
    []     -> Nothing
    bounds -> Just (maximum bounds)
  where
    lows = lowerBounds facts

-- | Like 'lowerLin', but caps the result at @most@ and short-circuits once any
-- candidate bound reaches @most@.
lowerLinUpTo :: Facts -> Integer -> Lin -> Maybe Integer
lowerLinUpTo facts = \most l -> case lows l of
    []                          -> Nothing
    bounds | any (>= most) bounds -> Just most
           | otherwise          -> Just (maximum bounds)
  where
    lows = lowerBounds facts

-- | Candidate lower bounds for a linear expression, ordered cheapest-first so
-- 'lowerLinUpTo' can short-circuit early.
lowerBounds :: Facts -> Lin -> [Integer]
lowerBounds Unreached = const []
lowerBounds facts@(Reached _ d) = \l ->
    if Map.null (linVars l) then [linConst l]
    else unscaled l ++ [ b `ceilDiv` s | s <- scales l, b <- unscaled (linScale s l) ]
  where
    direct = lowerWith (normalise facts) (dDirect d) facts
    throughDefs = lowerWith (expanded facts) (dThrough d) facts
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
lowerWith :: (Lin -> Lin) -> KnownSums -> Facts -> Lin -> [Integer]
lowerWith norm (KnownSums sums byVar) facts = \l ->
    let Lin vars c = norm l
        -- Subtract integer multiples @k@ of inequalities @g >= b@ from @among@
        -- that eliminate at least one variable from @left@.
        taken left among = [ (k * b, minus left k g)
                           | i <- IntSet.toAscList among
                           , let (g, b) = sums IntMap.! i
                           , Just k <- [timesIn left g] ]
        once = taken vars (sharing vars)
        fromSums = [ b1 + r | (b1, left1) <- once, Just r <- [fromRanges left1] ]
            ++ [ b1 + r | (b1, left1) <- once, r <- afterAnother left1 ]
        candidates = maybe fromSums (: fromSums) (fromRanges vars)
    in map (+ c) candidates
  where
    sharing left = IntSet.unions [ is | v <- Map.keys left, Just is <- [Map.lookup v byVar] ]
    -- Bound @left@ after subtracting a second inequality incrementally from
    -- @before@: only variables in that inequality change, and any variable
    -- currently lacking a bound in its required direction must appear in it.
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
           , Just k <- [timesIn left g]
           , Just r <- [Map.foldlWithKey' (\acc v n -> acc >>= \a -> change k a (v, n)) (Just before) g]
           ]
    -- Positive integer multiple @q@ by which inequality @g@ eliminates a
    -- variable from @left@ (using the first variable that divides evenly).
    timesIn left = Map.foldrWithKey (\x n rest -> case Map.lookup x left of
        Just m | (q, 0) <- m `quotRem` n, q > 0 -> Just q
        _                                       -> rest) Nothing
    -- Compute @left - k * g@, dropping zeroed coefficients.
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

-- | Derive upper bounds on @target@ expressed solely in terms of @allowed@
-- variables, using Fourier-Motzkin elimination ('eliminated'). Upper bounds on
-- eliminated variables are omitted from the constraint system to avoid
-- proliferation of loose constant-clamped bounds.
--
-- Results are ordered with any provably tightest bound first, followed by
-- symbolic expressions before pure constants, sorted by smallest constant
-- magnitude (preferring tighter symbolic bounds over type limits) and then
-- smallest known upper bound.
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
        let least = [ a | a <- ls, all (\b -> a == b || maybe False (<= 0) (up (a `linMinus` b))) ls ]
            rest = List.sortOn (\a -> (abs (linConst a), maybe (1 :: Int, 0) (\hi -> (0, hi)) (up a))) (filter (`notElem` least) ls)
        in least ++ filter (not . Map.null . linVars) rest ++ filter (Map.null . linVars) rest

-- | Tighter lower bound than 'lowerLin': tries raising the bound up to
-- @mostRaised@ (2) steps using 'provedNonNegative' (starting at 0 if
-- 'lowerLin' returns 'Nothing'). Used for function postconditions whose lower
-- bound depends on eliminating local variables.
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
    maybe False (>= 0) (lowerLin facts l0)
    || any (\sys -> isNothing (eliminated (const False) (Lin (linVars (linScale (-1) l)) (negate (linConst l) - 1) : sys)))
           [system (const True) facts (linVars l), system (const False) facts (linVars l)]
  where
    l = normalise facts l0

-- | Collect the reachable constraint system around @start@ as inequalities
-- @l >= 0@: inequalities from 'fIneqs', bidirectional equalities from 'fDefs',
-- and interval bounds from 'fInts'. Upper bounds are omitted for variables
-- satisfying @noMost@.
system :: (Text -> Bool) -> Facts -> Map Text Integer -> [Lin]
system _ Unreached _ = []
system noMost facts@Facts{} start = sums ++ concatMap bounds (Set.toList vars)
  where
    known = [ l | (g, b) <- Map.toList (fIneqs facts), let l = normalise facts (Lin g (negate b)), not (most l) ]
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

-- | Project a system of inequalities @l >= 0@ onto variables satisfying @keep@
-- via Fourier-Motzkin elimination (minimum-product variable order). Returns
-- 'Nothing' if a contradiction is derived. Excess inequalities beyond
-- @maxSums@ are dropped, which is sound because it only weakens the system.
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
    -- Divide each inequality by its coefficient GCD, drop tautologies, keep
    -- the tightest constant per coefficient vector, and cap at @maxSums@
    -- (preferring smaller constants over type bounds, then fewer variables).
    tidy = take maxSums . List.sortOn (\(Lin vars c) -> (abs c, Map.size vars)) . map (uncurry Lin) . Map.toList
        . Map.fromListWith min . map (\(Lin vars c) -> (vars, c)) . filter (not . trivial) . map reduce
    trivial (Lin vars c) = Map.null vars && c >= 0
    reduce l@(Lin vars c) = case Map.elems vars of
        [] -> l
        ks -> let g = foldr1 gcd (map abs ks) in if g <= 1 then l else Lin (Map.map (`div` g) vars) (c `div'` g)
    -- Floor division preserves soundness over integers: @g * x + c >= 0@
    -- implies @x + floor(c / g) >= 0@.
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

-- | Shrink a 'Size' after advancing a pointer by a non-negative bounded
-- amount (subtracting the upper bound). Returns 'Nothing' if the advance may
-- be negative, is unbounded above, or the size is not a plain 'Size'.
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

-- | Lattice join of two 'Facts' states (facts guaranteed on both branches).
-- @hints@ supplies candidate symbolic buffer sizes (e.g. a struct buffer
-- field's paired length field) for joining pointers.
joinFacts :: (Text -> [Lin]) -> Facts -> Facts -> Facts
joinFacts _ Unreached b = b
joinFacts _ a Unreached = a
joinFacts hints a b =
    let ints = Map.intersectionWith hull (fInts a) (fInts b)
        linear = Map.mapMaybe id (Map.intersectionWith same (fLinear a) (fLinear b))
        -- Convert affine equalities @v = w + c@ on either side into candidate
        -- difference inequalities so bounds survive even when constants differ.
        made fs = Set.fromList (concat [ [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] | (v, (w, _)) <- Map.toList (fLinear fs) ])
        -- Substitute across @v = w + c@ in one branch's inequalities when the
        -- target variable has different intervals across branches (e.g. a
        -- loop result set to an index on one path and a constant on another).
        renamed fs = Set.fromList
            [ Map.insert to n (Map.delete from g)
            | g <- Map.keys (fIneqs fs)
            , (v, (w, _)) <- Map.toList (fLinear fs)
            , (from, to) <- [(w, v), (v, w)]
            , Map.lookup to (fInts a) /= Map.lookup to (fInts b)
            , Just n <- [Map.lookup from g]
            , Map.notMember to g
            ]
        -- When a 'noneVar' @z@ is 0 on side @x@ (@v /= k@), lift upper bounds
        -- @u - v >= b@ to @u - v + (k + 1) * z >= b@ so they can survive the
        -- join with branch @y@ where @z@ may be 1.
        lifted x y = Set.fromList
            [ Map.insert z (k + 1) g
            | (z, r) <- Map.toList (fInts x)
            , r == exactly 0
            , Just (v, k) <- [noneOf z]
            , Map.member z (fInts y)
            , g <- Map.singleton v (-1) : [ g' | g' <- Set.toList sums, Map.lookup v g' == Just (-1), Map.notMember z g' ]
            ]
        sums = Map.keysSet (fIneqs a) <> Map.keysSet (fIneqs b) <> made a <> made b <> renamed a <> renamed b
        -- Cap each side's lower-bound search at the bound already known on the
        -- other side.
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
        -- Also substitute @w -> v@ for a one-sided link @v = w + c@ when @v@'s
        -- interval matches on both sides and the other branch relates @v@ and
        -- @w@; keep the result only if tighter than interval bounds alone.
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

-- | Loop-header join extending 'joinFacts': discovers linear invariants
-- between variables that change across the first iteration (constant
-- differences, constant sums involving pointer offsets, and integer-multiple
-- step ratios such as strided cursors), and tests caller-supplied candidate
-- @guesses@.
joinLoopFacts :: (Text -> [Lin]) -> [Map Text Integer] -> Facts -> Facts -> Facts
joinLoopFacts hints guesses a b = case joinFacts hints a b of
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
                [ (g, min p q)
                | (u : ws) <- List.tails moved
                , w <- ws
                , (x, y, k) <- steps u w
                , g <- [Map.fromList [(x, 1), (y, negate k)], Map.fromList [(x, -1), (y, k)]]
                , Map.notMember g (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                -- Constant-sum invariants (@k == -1@) require exact equality
                -- @p == q@, so avoid capping @q@ at @p@.
                , Just q <- [(if k == -1 then lowerLin b else lowerLinUpTo b p) (Lin g 0)]
                , k /= -1 || p == q
                ]
            -- Retain caller-supplied loop-step guesses that have a finite
            -- lower bound on both entry and back-edge.
            stepped = Map.fromList
                [ (g, min p q)
                | g <- guesses
                , Map.notMember g (fIneqs joined)
                , Just p <- [lowerLin a (Lin g 0)]
                , Just q <- [lowerLinUpTo b p (Lin g 0)]
                ]
        in withKnown (\k -> k { kIneqs = Map.unions [fIneqs joined, apart, stepped] }) joined
    joined -> joined

-- | Join a pointer present on both branches: keep it unchanged if both sides
-- agree on origin and size, otherwise re-base it at a fresh @#joined@ origin
-- with the tightest buffer size provable on both branches.
joinPointer :: (Text -> [Lin]) -> Facts -> Facts -> Facts -> (Text, (Pointer, Pointer)) -> Facts
joinPointer hints a b acc (p, (pa, pb))
    | pa == pb = withPointers (Map.insert p pa) acc
    -- Strided sizes (both strided with the same stride at offset 0, or one
    -- strided at offset 0 joined with @NullPointer@).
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
            -- Pick a symbolic remaining size provable on both sides (from
            -- @hints@, matching exact lengths, or either side's expression),
            -- falling back to the minimum constant lower bound. When one side
            -- is @NullPointer@, keep the other side's size.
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
            -- When the two branches have different constant sizes @m@ and @n@,
            -- look for a variable equal to @m@ on branch @a@ and @n@ on @b@.
            lengths (Lin xs m) (Lin ys n)
                | Map.null xs, Map.null ys, m /= n =
                    [ linVar v | (v, r) <- Map.toList (fInts a), r == exactly m, Map.lookup v (fInts b) == Just (exactly n) ]
                | otherwise = []
            -- A re-based size cannot reference the pointer's own old offset.
            movable = not . linMentions (offsetVar p)
            kept facts l = if movable l then Just (Size l) else elements <$> lowerLin facts l
        in case base of
            Just sz -> setNewPointer p (p <> "#joined") sz (forgetInt (offsetVar p) acc)
            Nothing -> forgetVar p acc

-- | Return 'True' if a 'Size' is 'Strided'.
strided :: Size -> Bool
strided Strided{} = True
strided _         = False

-- | Return 'True' if @l >= c@ is provable in @facts@.
atLeast :: Facts -> Lin -> Lin -> Bool
atLeast facts l c = maybe False (>= 0) (lowerLin facts (l `linMinus` c))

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
    , kIneqs = Map.unionWith max (Map.filterWithKey (\g _ -> Map.keysSet g `Set.isSubsetOf` kept) (fIneqs before)) (fIneqs joined)
    }) joined
  where
    kept = keep <> Set.fromList [ z | z <- Map.keys (fInts before), Just (v, _) <- [noneOf z], Set.member v keep ]

-- | Like 'widenFacts', but preserve bounds and inequalities over variables in
-- @keep@ (variables unmodified by the loop).
widenFactsKeeping :: Set.Set Text -> Facts -> Facts -> Facts
widenFactsKeeping _ Unreached new = new
widenFactsKeeping _ _ Unreached = Unreached
widenFactsKeeping keep old@Facts{} new@Facts{} = fromKnown Known
    { kPointers = Map.mapMaybe id (Map.intersectionWith pointer (fPointers old) (fPointers new))
    , kInts = Map.restrictKeys (fInts new) keep `Map.union` Map.intersectionWith bound (fInts old) (fInts new)
    , kLinear = Map.mapMaybe id (Map.intersectionWith same (fLinear old) (fLinear new))
    , kIneqs = Map.filterWithKey (\g _ -> Map.keysSet g `Set.isSubsetOf` keep) (fIneqs new) `Map.union` Map.mapMaybe id (Map.intersectionWith same (fIneqs old) (fIneqs new))
    , kDefs = Map.mapMaybe id (Map.intersectionWith same (fDefs old) (fDefs new))
    }
  where
    bound (Range olo ohi) (Range nlo nhi) =
        Range (if nlo == olo then nlo else Nothing) (if nhi == ohi then nhi else Nothing)
    -- Keep a pointer whose base size is stable (ignoring fresh @#joined@
    -- origins) or when one side is @NullPointer@.
    pointer o n
        | ptBase o == ptBase n = Just n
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
    | not (mentioned v facts) = facts
    | otherwise = case Map.lookup v (fLinear facts) of
        Just (w, c) -> moveTo w c
        Nothing -> case [ (x, d) | (x, (r, d)) <- Map.toList (fLinear facts), r == v ] ++ equalities of
            (x, d) : _ -> moveTo x (negate d)
            []         -> eliminateInt v facts
  where
    -- Recover @x = v + d@ from @x - v >= d@ and @v - x >= -d@.
    equalities =
        [ (x, d)
        | (g, d) <- Map.toList (fIneqs facts)
        , [(x, 1)] <- [Map.toList (Map.delete v g)]
        , Map.lookup v g == Just (-1)
        , x /= v
        , Map.lookup (Map.fromList [(v, 1), (x, -1)]) (fIneqs facts) == Just (negate d)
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
                                          -- Drop strided sizes whose stride
                                          -- variable is being forgotten.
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

-- | Return 'True' if variable @v@ appears anywhere in @facts@.
mentioned :: Text -> Facts -> Bool
mentioned _ Unreached = False
mentioned v facts =
    Map.member v (fInts facts) || Map.member v (fLinear facts) || any ((== v) . fst) (Map.elems (fLinear facts))
    || any (Map.member v) (Map.keys (fIneqs facts))
    || Map.member v (fDefs facts) || any (linMentions v) (Map.elems (fDefs facts))
    || any (sizeMentions v . ptBase) (Map.elems (fPointers facts))

-- | Maximum coefficient magnitude allowed in inequalities synthesised by
-- 'eliminateInt' (2 is sufficient for halving patterns).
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
        [ (g', b')
        | (g, b) <- Map.toList touched
        , Just (Lin g' b') <- [eliminate (Lin g (negate b))]
        , not (Map.null g')
        ] ++
        -- Pairwise Fourier-Motzkin elimination on @v@ (combining @k1 > 0@ with
        -- @k2 < 0@), reducing by coefficient GCD and rounding the lower bound
        -- up. Cap variable count and coefficients to prevent loop blowup.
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
        | (g, b) <- Map.toList touched
        , Map.lookup v g == Just (signum k)
        , let rest = Map.delete v g
        , not (Map.null rest), Map.size rest <= 3
        ]

-- | Forget all facts about a variable (its pointer target, null indicator,
-- pointer offset, and integer value).
forgetVar :: Text -> Facts -> Facts
forgetVar v = withPointers (Map.delete v) . forgetInt (nullVar v) . forgetInt (offsetVar v) . forgetInt v

setRange :: Text -> Range -> Facts -> Facts
setRange _ _ Unreached = Unreached
setRange v r (Reached k d)
    -- Contradictory interval makes the program point unreachable.
    | isEmptyRange r = Unreached
    -- Reuse 'Derived' unless @v@'s exact singleton value changed.
    | value (Map.lookup v (kInts k)) == value (Just r) = Reached k' d
    | otherwise = fromKnown k'
  where
    k' = k { kInts = if r == unknownRange then Map.delete v (kInts k) else Map.insert v r (kInts k) }
    value = \case
        Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
        _                                           -> Nothing

-- | Record the affine equality @v = w + c@ in 'fLinear'.
setLinear :: Text -> Maybe (Text, Integer) -> Facts -> Facts
setLinear _ _ Unreached = Unreached
setLinear v rel facts = case rel of
    -- Flatten chains so @v@ points directly to @w@'s root in one step.
    Just (w, c) | w /= v -> case Map.lookup w (fLinear facts) of
        Just (u, d) | u /= v -> withKnown (\k -> k { kLinear = Map.insert v (u, c + d) (kLinear k) }) facts
        _                    -> withKnown (\k -> k { kLinear = Map.insert v (w, c) (kLinear k) }) facts
    _ -> facts

-- | Record a linear inequality @l >= 0@ (tightening 'fInts' directly when @l@
-- mentions a single variable with coefficient 1 or -1).
addIneq :: Lin -> Facts -> Facts
addIneq _ Unreached = Unreached
addIneq l facts = case Map.toList vars of
    []        -> facts
    [(v, 1)]  -> raise v (Just bound) Nothing
    [(v, -1)] -> raise v Nothing (Just (negate bound))
    _         -> withKnown (\k -> k { kIneqs = Map.insertWith max vars bound (kIneqs k) }) facts
  where
    -- Store @vars >= -c@ un-normalised so it updates when variables move.
    Lin vars c = l
    bound = negate c
    raise v newLo newHi =
        let Range lo hi = Map.findWithDefault unknownRange v (fInts facts)
        in setRange v (intersectRange (Range lo hi) (Range newLo newHi)) facts

-- | Fix @v = n@ and propagate the constant into every multi-variable
-- inequality mentioning @v@.
settle :: Text -> Integer -> Facts -> Facts
settle _ _ Unreached = Unreached
settle v n facts = foldl' (flip addIneq) (setRange v (exactly n) facts)
    [ Lin (Map.delete v g) (c * n - b) | (g, b) <- Map.toList (fIneqs facts), Just c <- [Map.lookup v g], Map.size g > 1 ]

-- | Given @v = w + d@, propagate inequalities mentioning either variable to
-- the other.
equate :: Text -> Text -> Integer -> Facts -> Facts
equate _ _ _ Unreached = Unreached
equate v w d facts = foldl' (flip addIneq) facts
    [ Lin (Map.insert to n (Map.delete from g)) (n * shift - b)
    | (from, to, shift) <- [(v, w, d), (w, v, negate d)]
    , (g, b) <- Map.toList (fIneqs facts)
    , Just n <- [Map.lookup from g]
    , Map.notMember to g
    ]

-- | Assign integer variable @v@ to linear expression @l@, updating its
-- interval bound, 'fLinear' or 'fDefs', and bidirectional inequalities.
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
    -- Drop strided sizes if their stride variable changed.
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

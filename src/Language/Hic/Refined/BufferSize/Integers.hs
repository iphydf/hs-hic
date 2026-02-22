{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Portable C integer types and interval arithmetic across all target
-- platforms: representable ranges, usual arithmetic conversions, and
-- value-preservation or overflow checks for conversions and sums/differences.
module Language.Hic.Refined.BufferSize.Integers
    ( Range (..)
    , unknownRange
    , exactly
    , rangeArith
    , bitsAsSum
    , arith
    , parseIntLiteral
    , charValue
    , IntType (..)
    , intTypes
    , intConstMacro
    , bitField
    , limits
    , arithmeticHolds
    , promote
    , commonType
    , literalType
    , arithType
    , binaryType
    , within
    , keepsValue
    , noWrap
    , fewestBits
    , hull
    , intersectRange
    , isEmptyRange
    , Cmp (..)
    , comparison
    , negateCmp
    , flipCmp
    , sizeType
    , ptrdiffType
    , intType
    ) where

import           Control.Applicative        ((<|>))
import           Control.Monad              ((<=<))
import           Data.Bits                  (xor, (.&.), (.|.))
import           Data.Fix                   (Fix (..))
import           Data.List                  (find)
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict            as Map
import           Data.Maybe                 (isJust, mapMaybe)
import           Data.Text                  (Text)
import qualified Data.Text                  as T
import           Language.Cimple            (Lexeme (..), NodeF (..))
import qualified Language.Cimple            as C
import           Language.Hic.Core.AstUtils (parseInteger)

-- | Inclusive lower and upper bounds of an integer value ('Nothing' means
-- unbounded).
data Range = Range
    { rLow  :: Maybe Integer
    , rHigh :: Maybe Integer
    }
    deriving (Show, Eq)

unknownRange :: Range
unknownRange = Range Nothing Nothing

exactly :: Integer -> Range
exactly n = Range (Just n) (Just n)

-- | Interval arithmetic on integer ranges; operations that cannot be bounded
-- return 'unknownRange'.
rangeArith :: C.BinaryOp -> Range -> Range -> Range
rangeArith op (Range alo ahi) (Range blo bhi) = case op of
    C.BopPlus  -> Range ((+) <$> alo <*> blo) ((+) <$> ahi <*> bhi)
    C.BopMinus -> Range ((-) <$> alo <*> bhi) ((-) <$> ahi <*> blo)
    C.BopMul | Just x <- alo, Just y <- blo, x >= 0, y >= 0 ->
        Range (Just (x * y)) ((*) <$> ahi <*> bhi)
    C.BopMul | Just a1 <- alo, Just a2 <- ahi, Just b1 <- blo, Just b2 <- bhi ->
        let corners = [a1 * b1, a1 * b2, a2 * b1, a2 * b2]
        in Range (Just (minimum corners)) (Just (maximum corners))
    -- Bit shifts of a non-negative value by a non-negative shift count below 64.
    C.BopLsh | Just x <- alo, x >= 0, Just s1 <- blo, Just s2 <- bhi, s1 >= 0, s1 <= s2, s2 < 64 ->
        Range (Just (x * 2 ^ s1)) ((* 2 ^ s2) <$> ahi)
    C.BopRsh | Just x <- alo, x >= 0, Just s1 <- blo, Just s2 <- bhi, s1 >= 0, s1 <= s2, s2 < 64 ->
        Range (Just (x `div` 2 ^ s2)) ((`div` 2 ^ s1) <$> ahi)
    _ | Just x <- exact alo ahi, Just y <- exact blo bhi -> maybe unknownRange exactly (arith op x y)
    -- Masking to low bits when all values in the range share their high bits.
    C.BopBitAnd | Just m <- exact blo bhi, Just r <- lowBits m alo ahi -> r
    C.BopBitAnd | Just m <- exact alo ahi, Just r <- lowBits m blo bhi -> r
    -- Bitwise OR with a constant strictly above the range bits reduces to
    -- addition.
    C.BopBitOr | Just c <- exact alo ahi, Just r <- below c blo bhi -> r
    C.BopBitOr | Just c <- exact blo bhi, Just r <- below c alo ahi -> r
    -- C99/C11 remainder (truncation towards zero) by a positive divisor:
    -- the result has the dividend's sign, with magnitude strictly below @bhi@.
    C.BopMod | Just b1 <- blo, b1 > 0 ->
        let bound f x y = case (x, y) of
                (Just u, Just v) -> Just (f u v)
                (u, v)           -> u <|> v
            lo = case alo of
                Just a1 | a1 >= 0 -> Just 0
                _                 -> bound max ((1 -) <$> bhi) alo
            hi = case ahi of
                Just a2 | a2 <= 0 -> Just 0
                _                 -> bound min (subtract 1 <$> bhi) ahi
        in Range lo hi
    C.BopBitAnd | Just k <- exact blo bhi, k >= 0 -> Range (Just 0) (Just k)
    C.BopBitAnd | Just k <- exact alo ahi, k >= 0 -> Range (Just 0) (Just k)
    -- C-style integer division towards zero with a positive divisor.
    C.BopDiv | Just b1 <- blo, b1 > 0, maybe True (>= b1) bhi, Just a1 <- alo, Just a2 <- ahi ->
        Range (Just (if a1 >= 0 then maybe 0 (a1 `quot`) bhi else a1 `quot` b1))
              (Just (if a2 >= 0 then a2 `quot` b1 else maybe 0 (a2 `quot`) bhi))
    -- Bitwise operations on non-negative ranges: the result is bounded by the
    -- bit mask of the larger upper bound (or the smaller upper bound for @&@).
    C.BopBitAnd | nonNegative -> Range (Just 0) (min <$> ahi <*> bhi)
    C.BopBitOr | nonNegative -> Range (max <$> alo <*> blo) (bitsOf <$> (max <$> ahi <*> bhi))
    C.BopBitXor | nonNegative -> Range (Just 0) (bitsOf <$> (max <$> ahi <*> bhi))
    _ -> unknownRange
  where
    nonNegative = maybe False (>= 0) alo && maybe False (>= 0) blo
    exact (Just x) (Just y) | x == y = Just x
    exact _ _                        = Nothing
    -- Mask of low bits (@2^k - 1@) when @[x1, x2]@ share the same upper bits.
    lowBits m (Just x1) (Just x2)
        | m >= 0, (m + 1) .&. m == 0, x1 >= 0, x1 `div` (m + 1) == x2 `div` (m + 1) =
            Just (Range (Just (x1 .&. m)) (Just (x2 .&. m)))
    lowBits _ _ _ = Nothing
    below c (Just y1) (Just y2)
        | c >= 0, y1 >= 0, c `mod` (bitsOf y2 + 1) == 0 = Just (Range (Just (c + y1)) (Just (c + y2)))
    below _ _ _ = Nothing

-- | Largest integer with the same bit width as @n@ (i.e. @2^k - 1 >= n@).
bitsOf :: Integer -> Integer
bitsOf n = go 1
  where
    go p = if p > n then p - 1 else go (2 * p)

-- | Express a bitwise operation with a constant on the right as adding a
-- constant offset: @x | k == x + k@ when @k@ lies strictly above @x@'s bits,
-- and @x & m == x - highBits@ when @m@ is a low-bits mask and all values of
-- @x@ share the same high bits.
bitsAsSum :: C.BinaryOp -> Range -> Range -> Maybe Integer
bitsAsSum op (Range (Just x1) (Just x2)) (Range (Just k) (Just k'))
    | k == k', k >= 0, x1 >= 0 = case op of
        C.BopBitOr | k `mod` (bitsOf x2 + 1) == 0 -> Just k
        C.BopBitAnd | (k + 1) .&. k == 0, x1 `div` (k + 1) == x2 `div` (k + 1) -> Just (negate (x1 - x1 .&. k))
        _ -> Nothing
bitsAsSum _ _ _ = Nothing

arith :: C.BinaryOp -> Integer -> Integer -> Maybe Integer
arith op x y = case op of
    C.BopPlus  -> Just (x + y)
    C.BopMinus -> Just (x - y)
    C.BopMul   -> Just (x * y)
    C.BopDiv   -> if y == 0 then Nothing else Just (x `quot` y)
    C.BopMod   -> if y == 0 then Nothing else Just (x `rem` y)
    C.BopLsh   -> if x < 0 || y < 0 || y >= 64 then Nothing else Just (x * 2 ^ y)
    C.BopRsh   -> if x < 0 || y < 0 || y >= 64 then Nothing else Just (x `div` 2 ^ y)
    -- Bitwise ops on negative values depend on type width; only evaluate them
    -- when both operands are non-negative.
    C.BopBitAnd | bits -> Just (x .&. y)
    C.BopBitOr | bits  -> Just (x .|. y)
    C.BopBitXor | bits -> Just (x `xor` y)
    _          -> Nothing
  where
    bits = x >= 0 && y >= 0

-- | Numeric value of a C character literal as written (e.g. @'/'@, @'\\'@).
charValue :: Text -> Maybe Integer
charValue t = case T.unpack t of
    ['\'', c, '\'']        -> Just (toInteger (fromEnum c))
    ['\'', '\\', e, '\''] -> toInteger . fromEnum <$> lookup e [('\\', '\\'), ('\'', '\''), ('"', '"'), ('n', '\n'), ('t', '\t'), ('r', '\r'), ('0', '\0')]
    _                    -> Nothing

-- | Parse an integer literal, stripping @u@/@U@/@l@/@L@ suffixes.
parseIntLiteral :: Text -> Maybe Integer
parseIntLiteral = parseInteger . T.dropWhileEnd (`elem` ("uUlL" :: String))

-- | A C integer type across all target platforms. 'itSigned' is true when it's
-- signed everywhere and 'itMayBeSigned' when it may be signed on some platform;
-- 'itHolds' fits everywhere, 'itCanHold' on at least one platform, and
-- 'itFamily' splits types that can differ in width (e.g. @long@ vs @size_t@).
data IntType = IntType
    { itRank        :: Int
    , itSigned      :: Bool
    , itMayBeSigned :: Bool
    , itFamily      :: Text
    , itHolds       :: Range
    , itCanHold     :: Range
    , itBytes       :: Range
    }
    deriving (Show, Eq)

intTypes :: Map Text IntType
intTypes = Map.fromList $
    [ ("bool", IntType 0 False False "bool" (Range (Just 0) (Just 1)) (Range (Just 0) (Just 1)) (exactly 1))
    -- Plain @char@ signedness is platform-dependent: guaranteed @[0, 127]@,
    -- possibly @[-128, 255]@.
    , ("char", IntType 1 True True "char" (Range (Just 0) (Just 127)) (Range (Just (-128)) (Just 255)) (exactly 1))
    , ("CHAR", IntType 1 True True "char" (Range (Just 0) (Just 127)) (Range (Just (-128)) (Just 255)) (exactly 1))
    ]
    ++ [ (name, sized "fixed" rank signed bits bits) | (names, rank, signed, bits) <- fixed, name <- names ]
    ++ [ (name, sized "long" 4 signed 32 64)
       | (names, signed) <-
           [ (["long", "long int", "signed long", "signed long int", "long signed int"], True)
           , (["unsigned long", "unsigned long int", "long unsigned int", "u_long"], False)
           ]
       , name <- names
       ]
    ++ [ (name, sized "size" 4 signed 32 64)
       | (name, signed) <- [("size_t", False), ("ssize_t", True), ("ptrdiff_t", True), ("intptr_t", True), ("uintptr_t", False)]
       ]
    ++ [ (name, sized "fast" rank signed bits 64)
       | (names, rank, signed, bits) <-
           [ (["int_fast8_t"], 1, True, 8)
           , (["uint_fast8_t"], 1, False, 8)
           , (["int_fast16_t"], 2, True, 16)
           , (["uint_fast16_t"], 2, False, 16)
           , (["int_fast32_t"], 3, True, 32)
           , (["uint_fast32_t"], 3, False, 32)
           ]
       , name <- names
       ]
  where
    fixed =
        [ (["signed char", "int8_t", "int_least8_t"], 1, True, 8)
        , (["unsigned char", "uint8_t", "uint_least8_t", "BYTE", "UCHAR", "u_char"], 1, False, 8)
        , (["short", "short int", "signed short", "signed short int", "int16_t", "int_least16_t", "SHORT"], 2, True, 16)
        , (["unsigned short", "unsigned short int", "uint16_t", "uint_least16_t", "WORD", "USHORT", "u_short"], 2, False, 16)
        , (["int", "signed int", "int32_t", "int_least32_t", "BOOL", "INT", "LONG"], 3, True, 32)
        , (["unsigned", "unsigned int", "uint32_t", "uint_least32_t", "DWORD", "ULONG", "UINT", "u_int"], 3, False, 32)
        , (["long long", "long long int", "signed long long", "signed long long int", "int64_t", "int_least64_t", "int_fast64_t", "intmax_t", "LONGLONG"], 5, True, 64)
        , (["unsigned long long", "unsigned long long int", "uint64_t", "uint_least64_t", "uint_fast64_t", "uintmax_t"], 5, False, 64)
        ]
    sized fam rank signed fewest most =
        IntType rank signed signed fam (bitsHold signed fewest) (bitsHold signed most) (Range (Just (fewest `div` 8)) (Just (most `div` 8)))
    bitsHold :: Bool -> Integer -> Range
    bitsHold True bits  = Range (Just (negate (2 ^ (bits - 1)))) (Just (2 ^ (bits - 1) - 1))
    bitsHold False bits = Range (Just 0) (Just (2 ^ bits - 1))

-- | @<stdint.h>@ limit macros (@INT*_MIN@, @INT*_MAX@, @UINT*_MAX@,
-- @SIZE_MAX@) and @INT_MIN@, @INT_MAX@, and @UINT_MAX@ from @<limits.h>@:
-- promoted 'IntType' (types narrower than @int@ become @int@) and cross-platform
-- value range.
limits :: Map Text (IntType, Range)
limits = Map.fromList $
    [ (prefix <> "INT" <> bits <> suffix, (promote t, bound t))
    | bits <- ["", "8", "16", "32", "64"]
    , (prefix, signed) <- [("", True), ("U", False)]
    , let name | T.null bits = if signed then "int" else "unsigned int"
               | otherwise   = (if signed then "int" else "uint") <> bits <> "_t"
    , Just t <- [Map.lookup name intTypes]
    , (suffix, bound) <- ("_MAX", exactly' rHigh) : [ ("_MIN", exactly' rLow) | signed ]
    ]
    ++ [ ("SIZE_MAX", (sizeType, Range (rHigh (itHolds sizeType)) (rHigh (itCanHold sizeType)))) ]
  where
    exactly' end t = maybe unknownRange exactly (end (itHolds t))

-- | Get the type of a bit-field of the given width. A plain @int@ bit-field may
-- be unsigned, so only the numbers that both can hold are sure to fit. We don't
-- know how many bytes it takes.
bitField :: Integer -> IntType -> IntType
bitField width t
    | itRank t == 0 = t
    | otherwise = t
        { itRank = if width < 32 then min 2 (itRank t) else itRank t
        , itFamily = "bits"
        , itHolds = Range (Just 0) (Just (if signed then 2 ^ max 0 (width - 1) - 1 else most))
        , itCanHold = Range (Just (if signed then negate (2 ^ max 0 (width - 1)) else 0)) (Just most)
        , itBytes = (itBytes t) { rLow = Just 0 }
        }
  where
    signed = itMayBeSigned t
    most = 2 ^ width - 1

intType, sizeType, ptrdiffType :: IntType
intType = intTypes Map.! "int"
sizeType = intTypes Map.! "size_t"
ptrdiffType = intTypes Map.! "ptrdiff_t"

-- | Promoted 'IntType' for C99 @<stdint.h>@ integer-constant macros
-- (@INTN_C@, @UINTN_C@, @INTMAX_C@, @UINTMAX_C@).
intConstMacro :: Text -> Maybe IntType
intConstMacro = fmap promote . (`Map.lookup` intTypes) <=< \case
    "INT8_C"    -> Just "int_least8_t"
    "UINT8_C"   -> Just "uint_least8_t"
    "INT16_C"   -> Just "int_least16_t"
    "UINT16_C"  -> Just "uint_least16_t"
    "INT32_C"   -> Just "int_least32_t"
    "UINT32_C"  -> Just "uint_least32_t"
    "INT64_C"   -> Just "int_least64_t"
    "UINT64_C"  -> Just "uint_least64_t"
    "INTMAX_C"  -> Just "intmax_t"
    "UINTMAX_C" -> Just "uintmax_t"
    _           -> Nothing

-- | Range representable by every promoted arithmetic integer type (@int@ and
-- wider, signed or unsigned): @[0, 2^31 - 1]@.
arithmeticHolds :: Range
arithmeticHolds = Range (Just 0) (Just (2 ^ (31 :: Integer) - 1))

-- | C integer promotion: types that fit entirely in @int@ promote to @int@.
-- Platform-width types with rank below @int@ that can exceed @int@ (such as
-- @uint_fast16_t@) stay non-negative when unsigned and promote to at least
-- 32 bits with platform-dependent signedness.
promote :: IntType -> IntType
promote t
    | itRank t >= itRank intType = t
    | itCanHold t `within` itHolds intType = intType
    | otherwise = t
        { itRank = itRank intType
        , itMayBeSigned = True
        , itHolds = Range (if itSigned t then rLow (itHolds intType) else Just 0) (rHigh (itHolds intType))
        , itCanHold = Range (if itSigned t then min <$> rLow (itHolds intType) <*> rLow (itCanHold t) else Just 0) (max <$> rHigh (itCanHold intType) <*> rHigh (itCanHold t))
        , itBytes = Range (rLow (itBytes intType)) (max <$> rHigh (itBytes intType) <*> rHigh (itBytes t))
        }

-- | Usual arithmetic conversion type for two integer operands.
commonType :: IntType -> IntType -> IntType
commonType x y
    | itSigned a == itSigned b = if itRank a >= itRank b then a else b
    | itRank u >= itRank s = u
    | itCanHold u `within` itHolds s = s
    -- Platform-dependent signedness (e.g. @long@ vs @unsigned int@): signed on
    -- platforms where @s@ holds all of @u@, unsigned of @s@'s width otherwise.
    -- Keep the intersection for 'itHolds' and the union for 'itCanHold'.
    | otherwise = s
        { itSigned = False
        , itMayBeSigned = True
        , itHolds = Range (Just 0) (max <$> rHigh (itHolds s) <*> rHigh (itHolds u))
        , itCanHold = Range (rLow (itCanHold s)) ((\hi -> 2 * hi + 1) <$> rHigh (itCanHold s))
        }
  where
    a = promote x
    b = promote y
    (u, s) = if itSigned a then (b, a) else (a, b)

-- | Determine the C type of an integer literal: the first type in the
-- standard candidate list (based on radix and @u@/@l@ suffixes) that can hold
-- the value on every platform.
literalType :: Text -> Maybe IntType
literalType t = do
    n <- parseIntLiteral t
    let suffix = T.toLower (T.takeWhileEnd (`elem` ("uUlL" :: String)) t)
        decimal = T.length t - T.length suffix == 1 || not ("0" `T.isPrefixOf` t)
        names
            | "u" `T.isInfixOf` suffix = ["unsigned int", "unsigned long", "unsigned long long"]
            | decimal = ["int", "long", "long long"]
            | otherwise = ["int", "unsigned int", "long", "unsigned long", "long long", "unsigned long long"]
        longest = itRank intType + T.count "l" suffix
    find (\it -> itRank it >= longest && exactly n `within` itHolds it) (mapMaybe (`Map.lookup` intTypes) names)

-- | Compute the C integer type of an expression, delegating leaf or
-- non-arithmetic subexpressions to the fallback callback.
arithType :: (C.Node (Lexeme Text) -> Maybe IntType) -> C.Node (Lexeme Text) -> Maybe IntType
arithType other = go
  where
    go e@(Fix node) = case node of
        LiteralExpr C.Int (L _ _ t) -> literalType t
        LiteralExpr C.Char _ -> Just intType
        ParenExpr x -> go x
        SizeofType _ -> Just sizeType
        SizeofExpr _ -> Just sizeType
        UnaryExpr C.UopNot _ -> Just intType
        UnaryExpr op x | op `elem` [C.UopMinus, C.UopNeg] -> promote <$> go x
        BinaryExpr a op b -> binaryType op (go a) (go b) <|> other e
        TernaryExpr _ a b -> commonType <$> go a <*> go b
        _ -> other e

-- | Result integer type of a C binary operator given its operand types.
binaryType :: C.BinaryOp -> Maybe IntType -> Maybe IntType -> Maybe IntType
binaryType op ta tb
    | isJust (comparison op) || op `elem` [C.BopAnd, C.BopOr] = Just intType
    | op `elem` [C.BopLsh, C.BopRsh] = promote <$> ta
    | otherwise = commonType <$> ta <*> tb

-- | Return 'True' if the first range is known to be a subset of the second
-- (all four endpoints must be finite).
within :: Range -> Range -> Bool
within (Range lo hi) (Range outerLo outerHi) =
    and ((>=) <$> lo <*> outerLo) && and ((<=) <$> hi <*> outerHi)
    && isJust lo && isJust hi && isJust outerLo && isJust outerHi

-- | Return 'True' if converting a value in range @r@ from @from@ to @to@
-- preserves its numeric value. When @to@ is known, this holds if the types
-- match, if every value of @from@ fits in @to@, or if @r@ fits in @to@;
-- otherwise @r@ must fit in 'arithmeticHolds'.
keepsValue :: Maybe IntType -> Maybe IntType -> Range -> Bool
keepsValue from to r = case to of
    Nothing -> r `within` arithmeticHolds
    Just t  -> from == to || maybe False ((`within` itHolds t) . itCanHold) from || r `within` itHolds t

-- | Return 'True' if a sum or difference in type @t@ (defaulting to
-- 'arithmeticHolds') cannot wrap around: each side is safe if the result
-- bound stays within @t@ or the operation moves away from that bound relative
-- to an already in-range operand (e.g. subtracting a non-negative @b@ cannot
-- overflow upwards).
noWrap :: Maybe IntType -> C.BinaryOp -> Range -> Range -> Range -> Bool
noWrap t op ra rb result = (above || grows) && (below || shrinks)
  where
    Range lo hi = maybe arithmeticHolds itHolds t
    above = and ((>=) <$> rLow result <*> lo) && isJust (rLow result) && isJust lo
    below = and ((<=) <$> rHigh result <*> hi) && isJust (rHigh result) && isJust hi
    nonNegative = maybe False (>= 0) . rLow
    nonPositive = maybe False (<= 0) . rHigh
    (grows, shrinks) = case op of
        C.BopPlus  -> (nonNegative ra || nonNegative rb, nonPositive ra || nonPositive rb)
        C.BopMinus -> (nonPositive rb, nonNegative rb)
        _          -> (False, False)

-- | Minimum bit width of an integer type across target platforms, or 0 if
-- unknown.
fewestBits :: Maybe IntType -> Integer
fewestBits = maybe 0 (* 8) . (>>= rLow . itBytes)

-- | Convex hull (join) of two ranges.
hull :: Range -> Range -> Range
hull (Range alo ahi) (Range blo bhi) = Range (min <$> alo <*> blo) (max <$> ahi <*> bhi)

-- | Return 'True' if the range is contradictory (lower bound exceeds upper
-- bound).
isEmptyRange :: Range -> Bool
isEmptyRange (Range (Just lo) (Just hi)) = lo > hi
isEmptyRange _                           = False

intersectRange :: Range -> Range -> Range
intersectRange (Range alo ahi) (Range blo bhi) = Range (maxM alo blo) (minM ahi bhi)
  where
    maxM x y = (max <$> x <*> y) <|> x <|> y
    minM x y = (min <$> x <*> y) <|> x <|> y

data Cmp = CLt | CLe | CGt | CGe | CEq | CNe
    deriving (Eq)

comparison :: C.BinaryOp -> Maybe Cmp
comparison = \case
    C.BopLt -> Just CLt
    C.BopLe -> Just CLe
    C.BopGt -> Just CGt
    C.BopGe -> Just CGe
    C.BopEq -> Just CEq
    C.BopNe -> Just CNe
    _       -> Nothing

negateCmp :: Cmp -> Cmp
negateCmp = \case
    CLt -> CGe
    CLe -> CGt
    CGt -> CLe
    CGe -> CLt
    CEq -> CNe
    CNe -> CEq

flipCmp :: Cmp -> Cmp
flipCmp = \case
    CLt -> CGt
    CLe -> CGe
    CGt -> CLt
    CGe -> CLe
    c   -> c

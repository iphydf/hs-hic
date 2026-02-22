{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Buffer sizes in comments: @const uint8_t y[_Nonnull /*! width * height */]@.
--
-- The size is a formula with the other parameters of the function. We keep it as
-- a sum of products, so we can compare the sizes of two functions by comparing
-- the sums. The formula has no overflow, unlike the same expression in C.
module Language.Hic.Refined.BufferSize.Declared
    ( Atom (..)
    , Poly (..)
    , polyConst
    , polyVar
    , polyPlus
    , polyMinus
    , polyTimes
    , polyQuot
    , polyMax
    , polyAbs
    , polySettle
    , polyFactors
    , polySubst
    , polyRange
    , polyVars
    , polyOf
    , declaredSizes
    ) where

import           Data.Fix                                 (Fix (..))
import           Data.List                                (delete, elemIndex,
                                                           nub, sort)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isNothing)
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Integers (Range (..),
                                                           rangeArith)

-- | A variable or a function of a sum.
data Atom
    = Var Text
    | Quot Poly Integer
      -- ^ Divided by a positive constant and rounded down.
    | Max Poly Poly
      -- ^ The greater one of two sums, in order.
    | Abs Poly
    deriving (Show, Eq, Ord)

-- | A sum of products. Each product has a factor and sorted atoms.
newtype Poly = Poly { polyTerms :: Map [Atom] Integer }
    deriving (Show, Eq, Ord)

poly :: Map [Atom] Integer -> Poly
poly = Poly . Map.filter (/= 0)

polyConst :: Integer -> Poly
polyConst = poly . Map.singleton []

polyVar :: Text -> Poly
polyVar v = Poly (Map.singleton [Var v] 1)

polyPlus, polyMinus, polyTimes :: Poly -> Poly -> Poly
polyPlus (Poly a) (Poly b) = poly (Map.unionWith (+) a b)
polyMinus a (Poly b) = polyPlus a (Poly (Map.map negate b))
polyTimes (Poly a) (Poly b) = poly (Map.fromListWith (+) [ (sort (x ++ y), m * n) | (x, m) <- Map.toList a, (y, n) <- Map.toList b ])

-- | Divide a sum that isn't negative by a positive constant and round down.
polyQuot :: Poly -> Integer -> Poly
polyQuot p@(Poly ts) k
    | all ((== 0) . (`mod` k)) ts = Poly (Map.map (`div` k) ts)
    | [([], c)] <- Map.toList ts = polyConst (c `div` k)
    | otherwise = Poly (Map.singleton [Quot p k] 1)

polyMax :: Poly -> Poly -> Poly
polyMax a b
    | a == b                                   = a
    | Just m <- constantOf a, Just n <- constantOf b = polyConst (max m n)
    | otherwise                                = Poly (Map.singleton [Max (min a b) (max a b)] 1)

polyAbs :: Poly -> Poly
polyAbs p = maybe (Poly (Map.singleton [Abs p] 1)) (polyConst . abs) (constantOf p)

constantOf :: Poly -> Maybe Integer
constantOf (Poly ts) = case Map.toList ts of
    []        -> Just 0
    [([], c)] -> Just c
    _         -> Nothing

-- | Replace @max@ and @abs@ by one of their arguments where we can tell which one
-- it is. The function checks whether a sum is never negative.
polySettle :: (Poly -> Bool) -> Poly -> Poly
polySettle notNegative = go
  where
    go (Poly ts) = Map.foldrWithKey (\atoms k -> polyPlus (foldr (polyTimes . atom) (polyConst k) atoms)) (polyConst 0) ts
    atom = \case
        Var v    -> polyVar v
        Quot p k -> polyQuot (go p) k
        Max a b  -> greater (go a) (go b)
        Abs p    -> let q = go p in if notNegative q then q else if notNegative (negated q) then negated q else polyAbs q
    negated = polyMinus (polyConst 0)
    greater a b
        | atLeast a b = a
        | atLeast b a = b
        | otherwise   = polyMax a b
    atLeast a b = notNegative (a `polyMinus` b) || or (rounded (a `polyMinus` b))
    -- x >= q / k if k * x + k - 1 >= q, and q / k >= x if q >= k * x.
    rounded p@(Poly ts) =
        [ notNegative $ if n == -1 then (polyConst k `polyTimes` rest) `polyPlus` polyConst (k - 1) `polyMinus` q
                                   else q `polyPlus` (polyConst k `polyTimes` rest)
        | ([Quot q k], n) <- Map.toList ts, abs n == 1
        , let rest = p `polyMinus` Poly (Map.singleton [Quot q k] n) ]

-- | Replace the variables of a sum.
polySubst :: (Text -> Maybe Poly) -> Poly -> Maybe Poly
polySubst value (Poly ts) = foldr polyPlus (polyConst 0) <$> traverse term (Map.toList ts)
  where
    term (atoms, k) = foldr polyTimes (polyConst k) <$> traverse atom atoms
    atom = \case
        Var v    -> value v
        Quot p k -> (`polyQuot` k) <$> polySubst value p
        Max a b  -> polyMax <$> polySubst value a <*> polySubst value b
        Abs p    -> polyAbs <$> polySubst value p

-- | Calculate the range of a sum from the ranges of its variables.
polyRange :: (Text -> Range) -> Poly -> Range
polyRange rangeOfVar (Poly ts) = foldr (rangeArith C.BopPlus . term) (point 0) (Map.toList ts)
  where
    point n = Range (Just n) (Just n)
    term (atoms, k) = foldr (rangeArith C.BopMul . atom) (point k) atoms
    atom = \case
        Var v    -> rangeOfVar v
        Quot p k -> let Range lo hi = polyRange rangeOfVar p in Range ((`div` k) <$> lo) ((`div` k) <$> hi)
        Max a b  ->
            let Range lo hi = polyRange rangeOfVar a
                Range lo' hi' = polyRange rangeOfVar b
            in Range (maybe lo' (\l -> Just (maybe l (max l) lo')) lo) (max <$> hi <*> hi')
        Abs p    -> let Range lo hi = polyRange rangeOfVar p in case lo of
            Just l | l >= 0 -> Range lo hi
            _               -> Range (Just (maybe 0 (max 0 . negate) hi)) (max . abs <$> lo <*> (abs <$> hi))

-- | Get the common factors of all products and what's left without them.
polyFactors :: Poly -> [(Text, Poly)]
polyFactors (Poly ts) = case Map.keys ts of
    atoms : rest -> [ (v, Poly (Map.mapKeysWith (+) (delete a) ts)) | a@(Var v) <- nub atoms, all (a `elem`) rest ]
    []           -> []

polyVars :: Poly -> [Text]
polyVars (Poly ts) = concatMap (concatMap atom) (Map.keys ts)
  where
    atom = \case
        Var v    -> [v]
        Quot p _ -> polyVars p
        Max a b  -> polyVars a ++ polyVars b
        Abs p    -> polyVars p

-- | Read a formula. @max@ and @abs@ are the only functions that we know.
polyOf :: (C.Node (Lexeme Text) -> Maybe Integer) -> (Text -> Maybe Poly) -> C.Node (Lexeme Text) -> Maybe Poly
polyOf constant value = go
  where
    go e@(Fix node) = case node of
        ParenExpr x             -> go x
        VarExpr (L _ _ v)       -> value v
        BinaryExpr a C.BopPlus b  -> polyPlus <$> go a <*> go b
        BinaryExpr a C.BopMinus b -> polyMinus <$> go a <*> go b
        BinaryExpr a C.BopMul b   -> polyTimes <$> go a <*> go b
        BinaryExpr a C.BopDiv b | Just k <- constant b, k > 0 -> (`polyQuot` k) <$> go a
        FunctionCall (Fix (VarExpr (L _ _ "max"))) [a, b] -> polyMax <$> go a <*> go b
        FunctionCall (Fix (VarExpr (L _ _ "abs"))) [a]    -> polyAbs <$> go a
        _                       -> polyConst <$> constant e

-- | Get the sizes in the comments of all functions and function types, by the
-- position of the parameter. The variables of a size are positions, too.
declaredSizes :: (C.Node (Lexeme Text) -> Maybe Integer) -> [C.Node (Lexeme Text)] -> Map Text (Map Int Poly)
declaredSizes constant nodes = Map.filter (not . Map.null) $ Map.fromListWith (flip Map.union)
    [ (name, Map.fromList
        [ (k, size)
        | (k, p) <- zip [0 ..] params
        , Just e <- [sizeIn p], isNothing (constant e)
        , Just size <- [polyOf constant (position (map nameIn params)) e] ])
    | Fix (FunctionPrototype _ (L _ _ name) params) <- nodes ]
  where
    position names v = polyVar . T.pack . show <$> elemIndex (Just v) names
    sizeIn (Fix p) = case p of
        NonNullParam x                               -> sizeIn x
        NullableParam x                              -> sizeIn x
        Commented _ x                                -> sizeIn x
        VarDecl _ _ [Fix (DeclSpecArray _ (Just e))] -> Just e
        _                                            -> Nothing
    nameIn (Fix p) = case p of
        NonNullParam x        -> nameIn x
        NullableParam x       -> nameIn x
        Commented _ x         -> nameIn x
        VarDecl _ (L _ _ v) _ -> Just v
        _                     -> Nothing

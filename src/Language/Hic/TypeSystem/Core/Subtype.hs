{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The order of types: whether a value of one type can be used where another
-- type is expected.
--
-- The rules follow from what a pointer can do. If code can write through a pointer,
-- the type that it points to has to stay the same. Otherwise somebody could store a
-- value of the wrong type through the pointer. Behind a @const@ nobody writes, so
-- there we can also use a subtype.
--
-- 'SUnconstrained' is a type that we don't know yet. It fits everywhere, also in a
-- type that has to stay the same.
module Language.Hic.TypeSystem.Core.Subtype
    ( subtypeOfGraph
      -- * Rules for one node
    , Variance (..)
    , flipVariance
    , dimVariance
    , Place (..)
    , constBelow
    , sizeBelow
    , qualBelow
    , atomBelow
    , isNull
    ) where

import           Data.Maybe                                    (fromMaybe,
                                                                isNothing)
import qualified Data.Set                                      as Set
import           Language.Cimple                               (Lexeme)
import           Language.Hic.Core.TypeSystem                  (FullTemplateF (..),
                                                                StdType (..))
import           Language.Hic.TypeSystem.Core.Base             (isInt)
import           Language.Hic.TypeSystem.Core.Qualification    (Constness (..),
                                                                Nullability (..))
import           Language.Hic.TypeSystem.Core.RigidNode        (RigidNodeF (..),
                                                                SpecialNode (..),
                                                                ValueStructure (..))
import           Language.Hic.TypeSystem.Core.TypeGraph        (Node, NodeId,
                                                                TypeGraph,
                                                                getNode, tgRoot)

-- | How a part of the lower type may differ from the same part of the upper type.
data Variance
    = Covariant
      -- ^ It may be any subtype.
    | Invariant
      -- ^ It's the same, but the lower type may have 'SUnconstrained' somewhere.
    | InvariantParam
      -- ^ It's the same, but the upper type may have 'SConflict' somewhere. This is
      -- 'Invariant' in a parameter of a function, where lower and upper trade
      -- places.
    deriving (Show, Eq, Ord, Bounded, Enum)

-- | The variance in a parameter of a function.
flipVariance :: Variance -> Variance
flipVariance = \case
    Covariant      -> Covariant
    Invariant      -> InvariantParam
    InvariantParam -> Invariant

-- | The variance for the dimensions of an array. They are part of the array's C type,
-- so they don't widen like other numbers. But we can leave them out everywhere:
-- @int (*)[3]@ is also an @int (*)[]@.
dimVariance :: Variance -> Variance
dimVariance = \case
    Covariant -> Invariant
    v         -> v

-- | Whether code may write to a part of a type through a pointer to it.
data Place
    = Value
    | Pointee
      -- ^ Behind a pointer. It's writable unless it's @const@.
    | Code
      -- ^ A function. Nobody writes to it.
    deriving (Show, Eq, Ord, Bounded, Enum)

-- | Check the constness of the lower and the upper type. We get the variance for
-- everything else in this part of the type.
constBelow :: Place -> Variance -> Constness -> Constness -> Maybe Variance
constBelow place variance lower upper = case (variance, place, upper) of
    (Covariant, Pointee, QMutable') | lower == QMutable' -> Just Invariant
                                    | otherwise          -> Nothing
    (Covariant, _, _) | lower <= upper -> Just Covariant
                      | otherwise      -> Nothing
    _ | lower == upper -> Just variance
      | otherwise      -> Nothing

-- | A type with a size is below the same type without one. A size is metadata on
-- the same C type, so this also holds where the type has to stay the same.
sizeBelow :: Eq tid => Maybe (Lexeme tid) -> Maybe (Lexeme tid) -> Bool
sizeBelow lower upper = lower == upper || isNothing upper

-- | Check a nullability or ownership.
qualBelow :: Ord q => Variance -> q -> q -> Bool
qualBelow variance lower upper = if variance == Covariant then lower <= upper else lower == upper

-- | Check numbers and other builtin types. A number that we know has the same C type
-- as all others of its type, so it also fits where the type has to stay the same.
atomBelow :: Variance -> ValueStructure tid a -> ValueStructure tid b -> Bool
atomBelow variance lower upper = case (lower, upper) of
    (VBuiltin a, VBuiltin b)         -> typeBelow a b
    (VSingleton a _, VBuiltin b)     -> typeBelow a b
    (VSingleton a i, VSingleton b j) -> i == j && typeBelow a b
    _                                -> False
  where
    typeBelow a b = a == b || variance == Covariant && isInt a && isInt b && a <= b

-- | Check whether the only value of a type is null.
isNull :: ValueStructure tid a -> Bool
isNull = \case
    VBuiltin NullPtrTy     -> True
    VSingleton NullPtrTy _ -> True
    _                      -> False

-- | A part of the lower type that has to be below a part of the upper type.
-- The 'Bool' is 'True' in a parameter, where lower and upper trade places.
data Part = Part Bool Place Variance NodeId NodeId
    deriving (Eq, Ord)

-- | Check whether one type is a subtype of another.
subtypeOfGraph :: forall p. TypeGraph p -> TypeGraph p -> Bool
subtypeOfGraph gLower gUpper = go Set.empty [Part False Value Covariant (tgRoot gLower) (tgRoot gUpper)]
  where
    -- A recursive type leads back to parts that we already look at. They fit if we
    -- find nothing wrong anywhere.
    go _ [] = True
    go seen (part : rest)
        | Set.member part seen = go seen rest
        | otherwise = maybe False (\parts -> go (Set.insert part seen) (parts ++ rest)) (below part)
    below (Part swapped place variance l u)
        | swapped   = map swap <$> nodeBelow place variance (getNode u gUpper) (getNode l gLower)
        | otherwise = nodeBelow place variance (getNode l gLower) (getNode u gUpper)
    swap (Part swapped place variance l u) = Part (not swapped) place variance u l

-- | Check one node. We get the parts that have to be below each other, too.
nodeBelow :: Place -> Variance -> Node p -> Node p -> Maybe [Part]
nodeBelow place variance lower upper = case (lower, upper) of
    (RSpecial a, RSpecial b) | a == b -> Just []
    (RSpecial SUnconstrained, _) | variance /= InvariantParam -> Just []
    (_, RSpecial SConflict) | variance /= Invariant -> Just []
    (RValue a cA sA, RValue b cB sB) -> do
        v <- constBelow place variance cA cB
        if sizeBelow sA sB then structureBelow place v a b else Nothing
    (RFunction a as cA sA, RFunction b bs cB sB) | length as == length bs -> do
        v <- constBelow Code variance cA cB
        if sizeBelow sA sB
            then Just (Part False Value v a b : zipWith (\x y -> Part True Value (flipVariance v) x y) as bs)
            else Nothing
    _ -> Nothing

structureBelow :: Eq tid => Place -> Variance -> ValueStructure tid NodeId -> ValueStructure tid NodeId -> Maybe [Part]
structureBelow place v lower upper = case (lower, upper) of
    (VPointer a n o, VPointer b n' o')     | quals n o n' o' -> Just [pointee a b]
    -- An array has another layout than a pointer, so it only decays as a value,
    -- never behind a pointer: @int (*)[3]@ isn't an @int **@ or @int * const *@.
    (VArray a _ n o, VPointer b n' o')     | place == Value, v == Covariant, quals n o n' o' -> Just [pointee (element a) b]
    (VArray a ds n o, VArray b ds' n' o')  | quals n o n' o', null ds' || length ds == length ds' ->
        Just (pointee (element a) (element b) : zipWith (Part False Value (dimVariance v)) ds ds')
    (_, VPointer _ n _)                    | nullBelow n -> Just []
    (_, VArray _ _ n _)                    | nullBelow n -> Just []
    (VTemplate a n o, VTemplate b n' o')   | ftId a == ftId b, quals n o n' o' -> case (ftIndex a, ftIndex b) of
        (Nothing, Nothing) -> Just []
        (Just i, Just j)   -> Just [value i j]
        _                  -> Nothing
    (VTypeRef r l as n o, VTypeRef r' l' bs n' o') | r == r', l == l', length as == length bs, quals n o n' o' -> Just (zipWith value as bs)
    (VExternal a, VExternal b)             | a == b -> Just []
    (VIntLit a, VIntLit b)                 | a == b -> Just []
    (VNameLit a, VNameLit b)               | a == b -> Just []
    (VEnumMem a, VEnumMem b)               | a == b -> Just []
    (VVarArg, VVarArg)                     -> Just []
    _                                      | atomBelow v lower upper -> Just []
                                           | otherwise -> Nothing
  where
    quals n o n' o' = qualBelow v n n' && qualBelow v o o'
    nullBelow n = isNull lower && v == Covariant && n /= QNonnull'
    pointee = Part False Pointee v
    value = Part False Value v
    -- An array without an element type can be one of anything.
    element = fromMaybe (-1)

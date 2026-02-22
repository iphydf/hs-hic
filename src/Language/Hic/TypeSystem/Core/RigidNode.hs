{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE LambdaCase        #-}
-- | One level of a type, with its qualifiers in a fixed place.
module Language.Hic.TypeSystem.Core.RigidNode
    ( RigidNodeF (..)
    , ValueStructure (..)
    , SpecialNode (..)
    , toRigid
    , fromRigid
    ) where

import           Data.Fix                                   (Fix (..))
import qualified Data.Set                                   as Set
import           Language.Cimple                            (Lexeme (..))
import           Language.Hic.Core.TypeSystem               (FlatType (..),
                                                             FullTemplateF (..),
                                                             Qualifier (..),
                                                             StdType (..),
                                                             TemplateId (..),
                                                             TypeInfo,
                                                             TypeInfoF (..),
                                                             TypeRef (..),
                                                             toFlat)
import           Language.Hic.TypeSystem.Core.Qualification (Constness (..),
                                                             Nullability (..),
                                                             Ownership (..),
                                                             fromQuals, toQuals)

-- | A canonicalised type node, carrying attributes only on constructors where
-- they are valid.
data RigidNodeF tid a
    = RFunction a [a] Constness (Maybe (Lexeme tid))
    | RValue (ValueStructure tid a) Constness (Maybe (Lexeme tid))
    | RSpecial SpecialNode
    deriving (Show, Eq, Ord, Functor, Foldable, Traversable)

data ValueStructure tid a
    = VBuiltin StdType
    | VPointer a Nullability Ownership
    | VTemplate (FullTemplateF tid a) Nullability Ownership
    | VTypeRef TypeRef (Lexeme tid) [a] Nullability Ownership
    | VArray (Maybe a) [a] Nullability Ownership
      -- ^ Defaults to non-null unless qualified (e.g. @x[_Nullable N]@).
    | VSingleton StdType Integer
    | VExternal (Lexeme tid)
    | VIntLit (Lexeme tid)
    | VNameLit (Lexeme tid)
    | VEnumMem (Lexeme tid)
    | VVarArg
    deriving (Show, Eq, Ord, Functor, Foldable, Traversable)

data SpecialNode = SUnconstrained | SConflict
    deriving (Show, Eq, Ord, Bounded, Enum)

-- | Project a single level of a TypeInfo into a RigidNodeF.
toRigid :: TypeInfo p -> Maybe (RigidNodeF (TemplateId p) (TypeInfo p))
toRigid ty =
    let FlatType structure quals size = toFlat ty
        (nullability, ownership, constness) = toQuals quals
    in case structure of
        UnconstrainedF -> Just $ RSpecial SUnconstrained
        ConflictF      -> Just $ RSpecial SConflict
        FunctionF r ps -> Just $ RFunction r ps constness size
        UnsupportedF _ -> Just $ RSpecial SConflict
        _ -> RValue <$> toValueStructure structure nullability ownership <*> pure constness <*> pure size

toValueStructure :: TypeInfoF tid a -> Nullability -> Ownership -> Maybe (ValueStructure tid a)
toValueStructure structure n o = case structure of
    TypeRefF r l args -> Just $ VTypeRef r l args n o
    PointerF a        -> Just $ VPointer a n o
    BuiltinTypeF s    -> Just $ VBuiltin s
    ExternalTypeF l   -> Just $ VExternal l
    ArrayF m ds       -> Just $ VArray m ds n o
    TemplateF ft      -> Just $ VTemplate ft n o
    SingletonF s i    -> Just $ VSingleton s i
    IntLitF l         -> Just $ VIntLit l
    NameLitF l        -> Just $ VNameLit l
    EnumMemF l        -> Just $ VEnumMem l
    VarArgF           -> Just $ VVarArg
    _                 -> Nothing

-- | Rebuild a 'TypeInfo' from a 'RigidNodeF'.
fromRigid :: (a -> TypeInfo p) -> RigidNodeF (TemplateId p) a -> TypeInfo p
fromRigid f = \case
    RFunction r ps c s -> fromValueNode' f r ps c s
    RValue v c s   -> fromValueNode f v c s
    RSpecial s     -> fromSpecialNode s

fromValueNode' :: (a -> TypeInfo p) -> a -> [a] -> Constness -> Maybe (Lexeme (TemplateId p)) -> TypeInfo p
fromValueNode' f r ps c s =
    let base = Fix (FunctionF (f r) (map f ps))
        qs = fromQuals QUnspecified QNonOwned' c
        withQuals = if Set.null qs then base else Fix (QualifiedF qs base)
    in maybe withQuals (Fix . SizedF withQuals) s

fromValueNode :: (a -> TypeInfo p) -> ValueStructure (TemplateId p) a -> Constness -> Maybe (Lexeme (TemplateId p)) -> TypeInfo p
fromValueNode f v c s =
    let (base, n, o) = fromValueStructure f v
        -- Arrays default to non-null in toFlat: omit QNonnull, mark
        -- unspecified nullability with QNullUnspecified, and keep QNullable.
        qs = case (v, n) of
            (VArray{}, QNonnull')    -> fromQuals QUnspecified o c
            (VArray{}, QUnspecified) -> Set.insert QNullUnspecified (fromQuals QUnspecified o c)
            _                        -> fromQuals n o c
        withQuals = if Set.null qs then base else Fix (QualifiedF qs base)
    in maybe withQuals (Fix . SizedF withQuals) s

fromValueStructure :: (a -> TypeInfo p) -> ValueStructure (TemplateId p) a -> (TypeInfo p, Nullability, Ownership)
fromValueStructure f = \case
    VBuiltin s       -> (Fix (BuiltinTypeF s), QUnspecified, QNonOwned')
    VPointer a n o   -> (Fix (PointerF (f a)), n, o)
    VTemplate ft n o -> (Fix (TemplateF (fmap f ft)), n, o)
    VTypeRef r l as n o -> (Fix (TypeRefF r l (map f as)), n, o)
    VArray m ds n o  -> (Fix (ArrayF (fmap f m) (map f ds)), n, o)
    VSingleton s i   -> (Fix (SingletonF s i), QUnspecified, QNonOwned')
    VExternal l      -> (Fix (ExternalTypeF l), QUnspecified, QNonOwned')
    VIntLit l        -> (Fix (IntLitF l), QUnspecified, QNonOwned')
    VNameLit l       -> (Fix (NameLitF l), QUnspecified, QNonOwned')
    VEnumMem l       -> (Fix (EnumMemF l), QUnspecified, QNonOwned')
    VVarArg          -> (Fix VarArgF, QUnspecified, QNonOwned')

fromSpecialNode :: SpecialNode -> TypeInfo p
fromSpecialNode = \case
    SUnconstrained -> Fix UnconstrainedF
    SConflict      -> Fix ConflictF

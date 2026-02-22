{-# LANGUAGE DataKinds          #-}
{-# LANGUAGE DeriveFoldable     #-}
{-# LANGUAGE DeriveFunctor      #-}
{-# LANGUAGE DeriveGeneric      #-}
{-# LANGUAGE DeriveTraversable  #-}
{-# LANGUAGE GADTs              #-}
{-# LANGUAGE KindSignatures     #-}
{-# LANGUAGE LambdaCase         #-}
{-# LANGUAGE OverloadedStrings  #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE StrictData         #-}
{-# LANGUAGE TupleSections      #-}

module Language.Hic.Refined.Types
    ( -- * Core Rigid Node
      RigidNodeF (..)
    , AnyRigidNodeF (..)
    , ObjectStructure (..)
    , RefStructure (..)
    , PtrTarget (..)
    , ReturnType (..)
    , TerminalNode (..)
    , PropertyKind (..)
    , StructureKind (..)

      -- * Attributes
    , Quals (..)
    , Nullability (..)
    , Ownership (..)

      -- * Identifiers and Primitives
    , TemplateId (..)
    , LatticePhase (..)
    , Index (..)
    , StdType (..)
    ) where

import           Data.Aeson         (ToJSON (..))
import           Data.Hashable      (Hashable (..))
import           Data.IntMap.Strict (IntMap)
import           Data.Text          (Text)
import           Data.Word          (Word32)
import           GHC.Generics       (Generic)
import           Language.Cimple    (Lexeme (..))

-- | Standard C base types supported by the solver.
data StdType
    = BoolTy
    | CharTy
    | U08Ty | S08Ty
    | U16Ty | S16Ty
    | U32Ty | S32Ty
    | U64Ty | S64Ty
    | SizeTy
    | F32Ty | F64Ty
    | NullPtrTy  -- ^ Type of null pointer constants
    deriving (Show, Read, Eq, Ord, Generic, Bounded, Enum)

instance Hashable StdType
instance ToJSON StdType

-- | Kind index for 'RigidNodeF'.
data StructureKind = KObject | KReference | KFunction
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance Hashable StructureKind

-- | Core type node, indexed by 'StructureKind' so qualifiers, nullability, and
-- ownership only appear where valid.
data RigidNodeF (k :: StructureKind) tid a where
    RObject    :: ObjectStructure tid a -> Quals -> RigidNodeF 'KObject tid a
    RReference :: RefStructure tid a -> Nullability -> Ownership -> Quals -> RigidNodeF 'KReference tid a
    RFunction  :: [a] -> ReturnType a -> RigidNodeF 'KFunction tid a
    RTerminal  :: TerminalNode a -> RigidNodeF k tid a

-- | Existential wrapper for 'RigidNodeF' for homogeneous storage (e.g. maps).
data AnyRigidNodeF tid a where
    AnyRigidNodeF :: RigidNodeF k tid a -> AnyRigidNodeF tid a

deriving instance (Show tid, Show a) => Show (RigidNodeF k tid a)
deriving instance (Eq tid, Eq a)     => Eq (RigidNodeF k tid a)
deriving instance (Ord tid, Ord a)   => Ord (RigidNodeF k tid a)
deriving instance Functor (RigidNodeF k tid)
deriving instance Foldable (RigidNodeF k tid)
deriving instance Traversable (RigidNodeF k tid)

deriving instance (Show tid, Show a) => Show (AnyRigidNodeF tid a)
instance (Eq tid, Eq a) => Eq (AnyRigidNodeF tid a) where
    (AnyRigidNodeF l) == (AnyRigidNodeF r) =
        case (l, r) of
            (RObject s1 q1, RObject s2 q2) -> s1 == s2 && q1 == q2
            (RReference s1 n1 o1 q1, RReference s2 n2 o2 q2) -> s1 == s2 && n1 == n2 && o1 == o2 && q1 == q2
            (RFunction a1 r1, RFunction a2 r2) -> a1 == a2 && r1 == r2
            (RTerminal t1, RTerminal t2) -> t1 == t2
            _ -> False

instance (Ord tid, Ord a) => Ord (AnyRigidNodeF tid a) where
    compare (AnyRigidNodeF l) (AnyRigidNodeF r) =
        case (l, r) of
            (RObject s1 q1, RObject s2 q2) -> compare (s1, q1) (s2, q2)
            (RObject{}, _) -> LT
            (_, RObject{}) -> GT
            (RReference s1 n1 o1 q1, RReference s2 n2 o2 q2) -> compare (s1, n1, o1, q1) (s2, n2, o2, q2)
            (RReference{}, _) -> LT
            (_, RReference{}) -> GT
            (RFunction a1 r1, RFunction a2 r2) -> compare (a1, r1) (a2, r2)
            (RFunction{}, _) -> LT
            (_, RFunction{}) -> GT
            (RTerminal t1, RTerminal t2) -> compare t1 t2

instance Functor (AnyRigidNodeF tid) where
    fmap f (AnyRigidNodeF n) = AnyRigidNodeF (fmap f n)
instance Foldable (AnyRigidNodeF tid) where
    foldMap f (AnyRigidNodeF n) = foldMap f n
instance Traversable (AnyRigidNodeF tid) where
    traverse f (AnyRigidNodeF n) = AnyRigidNodeF <$> traverse f n

-- | Value types (structs, enums, builtins, etc.). Functions and void are not
-- objects.
data ObjectStructure tid a
    = VBuiltin   StdType
    | VSingleton StdType Integer         -- ^ Singleton literal (e.g. @0@)
    | VNominal   (Lexeme tid) [a]        -- ^ Nominal type with parameters
    | VEnum      (Lexeme tid)
    | VVar       tid (Maybe (Index tid)) -- ^ Type variable with optional index
    | VExistential [tid] a               -- ^ ∃T. a (hides parameters in a)
    | VVariant     (IntMap a)            -- ^ Tag-to-type mapping (refined union)
    | VProperty   a PropertyKind         -- ^ Type property (sizeof, alignof, offsetof)
    | VSizeExpr   [(a, Integer)]         -- ^ Linear combination: Σ (Ci * Propertyi)
    deriving (Show, Eq, Ord, Generic, Functor, Foldable, Traversable)

instance (ToJSON tid, ToJSON a) => ToJSON (ObjectStructure tid a)

-- | Compile-time properties of a type.
data PropertyKind = PSize | PAlign | POffset Text
    deriving (Show, Eq, Ord, Generic)

instance Hashable PropertyKind
instance ToJSON PropertyKind

-- | Indirection types (pointers and arrays).
data RefStructure tid a
    = Arr a [a] -- ^ Element type (must resolve to 'RObject') and dimensions
    | Ptr (PtrTarget tid a)
    deriving (Show, Eq, Ord, Generic, Functor, Foldable, Traversable)

instance (ToJSON tid, ToJSON a) => ToJSON (RefStructure tid a)

-- | Target of a pointer.
data PtrTarget tid a
    = TargetObject   a                   -- ^ Pointer to a value (must be 'RObject')
    | TargetFunction [a] (ReturnType a)  -- ^ Pointer to a function (args and return type)
    | TargetOpaque   tid                 -- ^ Opaque pointee (replaces @void*@)
    deriving (Show, Eq, Ord, Generic, Functor, Foldable, Traversable)

instance (ToJSON tid, ToJSON a) => ToJSON (PtrTarget tid a)

-- | Possible return types for a function.
data ReturnType a where
    RetVal  :: a -> ReturnType a
    RetVoid :: ReturnType a

deriving instance Show a => Show (ReturnType a)
deriving instance Eq a   => Eq (ReturnType a)
deriving instance Ord a  => Ord (ReturnType a)
deriving instance Functor ReturnType
deriving instance Foldable ReturnType
deriving instance Traversable ReturnType

instance ToJSON a => ToJSON (ReturnType a) where
    toJSON (RetVal a) = toJSON a
    toJSON RetVoid    = "void"

-- | Lattice terminals.
data TerminalNode a
    = SBottom
    | SAny         -- ^ Lattice top (universal supertype, identity for meet)
    | SConflict    -- ^ Absorbing error state
    | STerminal a  -- ^ Deferred product state (e.g. recursive meet)
    deriving (Show, Eq, Ord, Generic, Functor, Foldable, Traversable)

instance ToJSON a => ToJSON (TerminalNode a)

-- | Type qualifiers (constness and physical immutability).
data Quals = Quals { qConst :: Bool, qPhysical :: Bool }
    deriving (Show, Eq, Ord, Generic)

instance ToJSON Quals

-- | Nullability lattice: Nonnull < Unspecified < Nullable.
data Nullability = QNonnull' | QUnspecified | QNullable'
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON Nullability

-- | Ownership states for linear types.
data Ownership = QNonOwned' | QOwned'
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON Ownership

-- | Index on a polymorphic variable (e.g. @cbs[i]@).
data Index tid
    = ILit Integer
    | IVar tid
    deriving (Show, Eq, Ord, Generic, Functor, Foldable, Traversable)

instance ToJSON tid => ToJSON (Index tid)

-- | Phase of analysis for template identification.
data LatticePhase = PGlobal | PLocal
    deriving (Show, Read, Eq, Ord, Generic, Bounded, Enum)

instance Hashable LatticePhase
instance ToJSON LatticePhase

-- | Identifier for templates and refined variables, including locally stable
-- Skolem variables for bisimulation.
data TemplateId
    = TIdName Text
    | TIdParam LatticePhase Word32 (Maybe Text)
    | TIdSkolem {
        skParentL :: Word32, -- ^ Left parent node ID in the product
        skParentR :: Word32, -- ^ Right parent node ID in the product
        skIndex   :: Word32  -- ^ Binder index
      }
    | TIdInstance Integer    -- ^ Unique pointer instance ID
    | TIdDeBruijn Word32     -- ^ Canonicalised variable for memoisation
    deriving (Show, Generic)

-- | Ignores the display-name hint on 'TIdParam' across 'Eq', 'Ord', and
-- 'Hashable'. The same parameter may carry different name hints at different
-- use sites while remaining the same variable, matching the solver's
-- 'variableKey'.
instance Eq TemplateId where
    a == b = compare a b == EQ

instance Ord TemplateId where
    compare (TIdName a) (TIdName b)                 = compare a b
    compare (TIdParam p i _) (TIdParam q j _)       = compare (p, i) (q, j)
    compare (TIdSkolem a b c) (TIdSkolem d e f)     = compare (a, b, c) (d, e, f)
    compare (TIdInstance a) (TIdInstance b)         = compare a b
    compare (TIdDeBruijn a) (TIdDeBruijn b)         = compare a b
    compare a b                                     = compare (rank a) (rank b)
      where
        rank :: TemplateId -> Int
        rank = \case
            TIdName{}     -> 0
            TIdParam{}    -> 1
            TIdSkolem{}   -> 2
            TIdInstance{} -> 3
            TIdDeBruijn{} -> 4

instance Hashable TemplateId where
    hashWithSalt s = \case
        TIdName t        -> s `hashWithSalt` (0 :: Int) `hashWithSalt` t
        TIdParam p i _   -> s `hashWithSalt` (1 :: Int) `hashWithSalt` p `hashWithSalt` i
        TIdSkolem a b c  -> s `hashWithSalt` (2 :: Int) `hashWithSalt` a `hashWithSalt` b `hashWithSalt` c
        TIdInstance i    -> s `hashWithSalt` (3 :: Int) `hashWithSalt` i
        TIdDeBruijn i    -> s `hashWithSalt` (4 :: Int) `hashWithSalt` i

instance ToJSON TemplateId

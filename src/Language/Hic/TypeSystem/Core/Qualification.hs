{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE LambdaCase    #-}
module Language.Hic.TypeSystem.Core.Qualification
    ( QualState (..)
    , Nullability (..)
    , Constness (..)
    , Ownership (..)
    , toQuals
    , fromQuals
    , stepQual
    , allowCovariance
    , stackNullability
    ) where

import           Data.Aeson                   (ToJSON)
import           Data.Set                     (Set)
import qualified Data.Set                     as Set
import           GHC.Generics                 (Generic)
import           Language.Hic.Core.TypeSystem (Qualifier (..))

-- | Finite state machine for C pointer qualification rules (C11 6.3.2.3).
data QualState
    = QualTop          -- ^ Not inside a pointer.
    | QualLevel1Const  -- ^ At level 1, and it was 'const'.
    | QualLevel1Mutable -- ^ At level 1, and it was 'mutable'.
    | QualShielded     -- ^ All intermediate levels since depth 1 were 'const'.
    | QualShieldable   -- ^ Mutable at this level, with all intermediate levels
                       -- from depth 1 'const'; adding 'const' shields this
                       -- level.
    | QualUnshielded   -- ^ At least one intermediate level since depth 1 wasn't 'const'.
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON QualState

-- | ADT for Hic Nullability Lattice: Nonnull < Unspecified < Nullable
data Nullability = QNonnull' | QUnspecified | QNullable'
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

-- | ADT for C 'const' qualifier.
data Constness = QMutable' | QConst'
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON Constness

-- | ADT for ownership (Hic extension).
data Ownership = QNonOwned' | QOwned'
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON Ownership

-- | Bridge from old representation.
toQuals :: Set Qualifier -> (Nullability, Ownership, Constness)
toQuals qs =
    let n = if Set.member QNullable qs then QNullable'
            else if Set.member QNullUnspecified qs then QUnspecified
            else if Set.member QNonnull qs then QNonnull'
            else QUnspecified
        o = if Set.member QOwner qs then QOwned' else QNonOwned'
        c = if Set.member QConst qs then QConst' else QMutable'
    in (n, o, c)

-- | Bridge to old representation.
fromQuals :: Nullability -> Ownership -> Constness -> Set Qualifier
fromQuals n o c = Set.fromList $
    (case n of QNullable' -> [QNullable]; QNonnull' -> [QNonnull]; QUnspecified -> []) ++
    (case o of QOwned' -> [QOwner]; QNonOwned' -> []) ++
    (case c of QConst' -> [QConst]; QMutable' -> [])

-- | Step the qualification FSM for the next pointer level.
-- @isConst@ is whether that pointee level is qualified with @const@.
stepQual :: QualState -> Bool -> QualState
stepQual QualTop isConst = if isConst then QualLevel1Const else QualLevel1Mutable
stepQual QualLevel1Const isConst = if isConst then QualShielded else QualShieldable
stepQual QualLevel1Mutable isConst = if isConst then QualShielded else QualShieldable
stepQual QualShielded isConst = if isConst then QualShielded else QualShieldable
stepQual QualShieldable _ = QualUnshielded
stepQual QualUnshielded _ = QualUnshielded

-- | Whether covariance (@actual <: expected@) is allowed at this level;
-- otherwise @actual == expected@ is required.
allowCovariance :: QualState -> Bool
allowCovariance QualTop           = True
allowCovariance QualLevel1Const   = True
allowCovariance QualLevel1Mutable = False
allowCovariance QualShielded      = True
allowCovariance QualShieldable    = False
allowCovariance QualUnshielded    = False

-- | Combine stacked nullability qualifiers (e.g. when a template is bound to
-- a qualified type). Mirrors 'wrapQualified' on qualifier sets: 'QUnspecified'
-- is the identity, and nullable takes precedence over non-null.
stackNullability :: Nullability -> Nullability -> Nullability
stackNullability QUnspecified n = n
stackNullability n QUnspecified = n
stackNullability n1 n2          = max n1 n2

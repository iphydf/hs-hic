{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE StrictData    #-}

module Language.Hic.Refined.LatticeOp
    ( Polarity (..)
    , Variance (..)
    , applyVariance
    , flipPol
    ) where

import           Data.Aeson   (ToJSON)
import           GHC.Generics (Generic)

-- | Polarity of a lattice operation.
-- 'PJoin' is least upper bound (union / generalisation);
-- 'PMeet' is greatest lower bound (intersection / refinement).
data Polarity = PJoin | PMeet
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

instance ToJSON Polarity

-- | Variance of a constructor parameter.
data Variance = Covariant | Contravariant | Invariant
    deriving (Show, Eq, Ord, Generic, Bounded, Enum)

-- | Apply parameter variance to a polarity (e.g. flipping it for contravariant
-- function arguments).
applyVariance :: Variance -> Polarity -> Polarity
applyVariance Covariant p     = p
applyVariance Invariant _     = PMeet -- Invariance always forces refinement
applyVariance Contravariant p = flipPol p

flipPol :: Polarity -> Polarity
flipPol PJoin = PMeet
flipPol PMeet = PJoin

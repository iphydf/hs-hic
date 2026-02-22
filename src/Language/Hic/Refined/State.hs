{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE StrictData    #-}

module Language.Hic.Refined.State
    ( ProductState (..)
    ) where

import           Data.Aeson                     (ToJSON)
import           Data.Text                      (Text)
import           Data.Word                      (Word32)
import           GHC.Generics                   (Generic)
import           Language.Cimple                (Lexeme)
import           Language.Hic.Refined.Context   (MappingContext (..))
import           Language.Hic.Refined.LatticeOp (Polarity (..))
import           Language.Hic.Refined.Types     (TemplateId)

-- | State key for the product automaton memoisation table.
--
-- Fields are ordered for fast 'Ord' comparisons: the node IDs are checked
-- first since they differ most often, followed by polarity, direction,
-- mapping context, depths, and parent variable. Using 'Word32' IDs and a
-- bitfield 'MappingContext' keeps comparisons cheap.
data ProductState = ProductState
    { psNodeL     :: Word32             -- ^ ID of the node in the left graph
    , psNodeR     :: Word32             -- ^ ID of the node in the right graph
    , psPolarity  :: Polarity           -- ^ Current operation (join or meet)
    , psOneWay    :: Bool               -- ^ True for one-way inheritance (L inherits from R)
    , psGamma     :: {-# UNPACK #-} MappingContext     -- ^ Alpha-equivalence mapping context
    , psDepthL    :: {-# UNPACK #-} Int                -- ^ Absolute depth in left graph
    , psDepthR    :: {-# UNPACK #-} Int                -- ^ Absolute depth in right graph
    , psParentVar :: Maybe (Int, TemplateId)           -- ^ (depth, tid) of the variable that triggered this sub-problem
    , psOrigin    :: Maybe (Lexeme Text)               -- ^ Source location of the constraint that triggered this state
    , psFile      :: Maybe FilePath                    -- ^ Source file of the constraint
    }
    deriving (Show, Generic)

-- | Ignore 'psOrigin' and 'psFile' (diagnostic metadata only). Identical
-- sub-problems from different constraints then share memoisation entries. 'Ord'
-- compares field by field without tuple allocation, because this is the hottest
-- solver comparison.
instance Eq ProductState where
    a == b = compare a b == EQ

instance Ord ProductState where
    compare a b =
        compare (psNodeL a) (psNodeL b)
        <> compare (psNodeR a) (psNodeR b)
        <> compare (psPolarity a) (psPolarity b)
        <> compare (psOneWay a) (psOneWay b)
        <> compare (psGamma a) (psGamma b)
        <> compare (psDepthL a) (psDepthL b)
        <> compare (psDepthR a) (psDepthR b)
        <> compare (psParentVar a) (psParentVar b)

instance ToJSON ProductState

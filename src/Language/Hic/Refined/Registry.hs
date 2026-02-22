{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE StrictData    #-}

module Language.Hic.Refined.Registry
    ( Registry (..)
    , TypeDefinition (..)
    , Member (..)
    ) where

import           Data.Map.Strict                (Map)
import           Data.Text                      (Text)
import           GHC.Generics                   (Generic)
import           Language.Cimple                (Lexeme (..))
import           Language.Hic.Refined.LatticeOp (Variance (..))
import           Language.Hic.Refined.Types     (TemplateId)

-- | Definitions of all nominal types, including their template parameters and
-- fields.
data Registry a = Registry
    { regDefinitions :: Map Text (TypeDefinition a)
    }
    deriving (Show, Eq, Ord, Generic)

-- | Definition of a nominal type.
data TypeDefinition a
    = StructDef
        { sdName       :: Lexeme Text
        , sdParameters :: [(TemplateId, Variance)] -- ^ Type parameters and their variance
        , sdMembers    :: [Member a]              -- ^ Fields
        }
    | UnionDef
        { udName       :: Lexeme Text
        , udParameters :: [(TemplateId, Variance)]
        , udMembers    :: [Member a]
        }
    | EnumDef
        { edName    :: Lexeme Text
        , edMembers :: [Lexeme Text]
        }
    deriving (Show, Eq, Ord, Generic)

-- | Field in a struct or union.
data Member a = Member
    { mName :: Lexeme Text
    , mType :: a -- ^ Field type (node ID or symbolic)
    }
    deriving (Show, Eq, Ord, Generic)

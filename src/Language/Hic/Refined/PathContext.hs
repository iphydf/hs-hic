{-# LANGUAGE DeriveGeneric     #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

module Language.Hic.Refined.PathContext
    ( PathContext (..)
    , SymbolicPath (..)
    , PathRoot (..)
    , PathStep (..)
    , ValueConstraint (..)
    , emptyPath
    , extendPath
    , simplifyPath
    ) where

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import           Data.Text       (Text)
import           GHC.Generics    (Generic)

-- | Symbolic state of the program within a scope, mapping memory paths to
-- known refinements and tracking pointer aliases.
data PathContext = PathContext
    { pcRefinements :: Map SymbolicPath ValueConstraint
    , pcAliases     :: Map Text SymbolicPath -- ^ Variable aliases (e.g. m2 = m1)
    }
    deriving (Show, Eq, Ord, Generic)

-- | A symbolic reference to a memory location or instance.
data SymbolicPath = SymbolicPath
    { spRoot  :: PathRoot
    , spSteps :: [PathStep]
    }
    deriving (Show, Eq, Ord, Generic)

-- | Initial empty path.
emptyPath :: SymbolicPath
emptyPath = SymbolicPath (VarRoot "") []

-- | Append a step to a symbolic path.
extendPath :: PathStep -> SymbolicPath -> SymbolicPath
extendPath step p = p { spSteps = spSteps p ++ [step] }

-- | Resolve the root of a path through the alias map, if present.
simplifyPath :: Map Text SymbolicPath -> SymbolicPath -> SymbolicPath
simplifyPath aliases p =
    case spRoot p of
        VarRoot v ->
            case Map.lookup v aliases of
                Just base ->
                    SymbolicPath (spRoot base) (spSteps base ++ spSteps p)
                Nothing -> p
        _ -> p

-- | Starting point of a symbolic path.
data PathRoot
    = VarRoot Text      -- ^ Local variable
    | ParamRoot Int     -- ^ Function parameter (for inter-procedural mapping)
    | InstanceRoot Integer -- ^ Unique instance ID
    deriving (Show, Eq, Ord, Generic)

-- | Steps in a symbolic path.
data PathStep
    = FieldStep Text    -- ^ p->field
    | IndexStep Integer -- ^ arr[0] (literal index)
    | VarStep Text      -- ^ arr[i] (symbolic index)
    deriving (Show, Eq, Ord, Generic)

-- | Value constraints learned from control flow (if/switch).
data ValueConstraint
    = EqConst Integer
    | NotConst Integer
    | EqVariant Integer -- ^ Index of the union member
    deriving (Show, Eq, Ord, Generic)

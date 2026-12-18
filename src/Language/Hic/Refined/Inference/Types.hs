{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE DeriveGeneric       #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE RecordWildCards     #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE Strict              #-}
module Language.Hic.Refined.Inference.Types
    ( RefinedResult (..)
    , TaggedUnionInfo (..)
    , TranslatorState (..)
    , emptyTranslatorState
    , addConstraint
    , addConstraintCoerced
    , addCastConstraint
    , addNode
    , setCurrentFile
    , flushFileNodes
    , addInherit
    , TargetKind (..)
    , addFunction
    , addVar
    , addTaggedUnion
    , isNumber
    , isNumeric
    , isReference
    , lookThroughTargets
    ) where

import           Control.Applicative                  ((<|>))
import           Data.Aeson                           (ToJSON (..), object,
                                                       (.=))
import           Data.Map.Strict                      (Map)
import qualified Data.Map.Strict                      as Map
import           Data.Maybe                           (mapMaybe)
import qualified Data.Set                             as Set
import           Data.Text                            (Text)
import qualified Data.Text                            as T
import           Data.Word                            (Word32)
import           GHC.Generics                         (Generic)

import           Language.Cimple                      (Lexeme (..))
import           Language.Hic.Core.Errors
import           Language.Hic.Refined.Context
import           Language.Hic.Refined.LatticeOp
import           Language.Hic.Refined.PathContext
import           Language.Hic.Refined.Registry
import           Language.Hic.Refined.Solver          (Constraint (..))
import           Language.Hic.Refined.State
import           Language.Hic.Refined.Transition
import           Language.Hic.Refined.Types
import qualified Language.Hic.TypeSystem.Core.Base    as TS

import           Language.Hic.Refined.Inference.Utils

data RefinedResult = RefinedResult
    { rrHotspots        :: [Text]
    , rrSolverStates    :: Map Word32 (AnyRigidNodeF TemplateId Word32)
    , rrRegistry        :: Registry Word32
    , rrSolved          :: Either ProductState MappingRefinements
    , rrSolverSteps     :: Int
    -- ^ Total number of product states processed by the solver.
    , rrStepsByOrigin   :: Map (Maybe FilePath, Int) Int
    -- ^ Solver step counts grouped by constraint origin @(file, line)@.
    , rrNodesByFunction :: Map (FilePath, Text) Int
    -- ^ Number of type nodes created while collecting each function.
    , rrFunctionStarts  :: Map FilePath (Map Int Text)
    -- ^ First line number for a function per file.
    , rrErrors          :: [ErrorInfo 'TS.Global]
    } deriving (Show)

instance ToJSON RefinedResult where
    toJSON RefinedResult{..} = object [ "hotspots" .= rrHotspots, "solved" .= rrSolved, "errors" .= rrErrors ]

data TaggedUnionInfo = TaggedUnionInfo
    { tuiTagField   :: Text
    , tuiUnionField :: Text
    , tuiMembers    :: Map Text Text -- ^ EnumVal -> MemberName
    } deriving (Show)

-- | Kind of constraint linking a node to a target in 'tsTargets'.
data TargetKind = MeetTarget | InheritTarget
    deriving (Show, Eq)

-- | State for the refinement translator.
data TranslatorState = TranslatorState
    { tsNextId          :: Word32
    , tsNodes           :: Map Word32 (AnyRigidNodeF TemplateId Word32)
    , tsVarNodes        :: Map TemplateId Word32
    -- ^ Highest (most recently created) node ID per type variable in
    -- 'tsNodes'.
    , tsCache           :: Map (TS.TypeInfo 'TS.Global) Word32
    , tsConstraints     :: [Constraint]
    , tsTargets         :: Map Word32 [(TargetKind, Word32)]
    -- ^ Outgoing constraint targets per node, ordered newest first.
    , tsCurrentPath     :: SymbolicPath
    , tsCurrentFile     :: FilePath
    , tsVars            :: Map Text Word32
    , tsFunctions       :: Map Text Word32
    , tsTypeSystem      :: TS.TypeSystem
    , tsTaggedUnions    :: Map Text TaggedUnionInfo
    , tsArrayInstances  :: Map (Word32, Integer) Word32
    , tsExistentials    :: Map Text Word32
    , tsCurrentReturn   :: Maybe Word32
    , tsErrors          :: [ErrorInfo 'TS.Global]
    , tsSubstCache      :: Map Word32 Word32
    , tsFieldInstances  :: Map (Word32, Text) Word32
    -- ^ Cached instance node per @(outerInstance, fieldName)@ struct-pointer
    -- field.
    , tsStructCalls     :: [(Text, Text, Int, Text)]
    -- ^ Self-referential struct callback calls such as @p->cb(p->userdata)@,
    -- stored as @(structName, callbackField, argIndex, dataField)@, to be
    -- checked across every instance of the struct.
    , tsStructInstances :: Map Text (Map Word32 (Maybe (Map TemplateId Word32)))
    -- ^ Accessed instances per struct name: @Nothing@ when accessed through a
    -- pointer (parameters are skolems of the instance), or @Just@ the
    -- parameter-to-node map when accessed by value.
    , tsAccessedFields  :: Set.Set (Word32, Text)
    -- ^ @(instanceId, fieldName)@ pairs accessed on struct instances.
    , tsMemberTypes     :: Map (Word32, Text, [Word32], Text) Word32
    -- ^ Cached field types keyed by
    -- @(instanceId, structName, typeArgs, fieldName)@ (see 'memberOf').
    , tsUnpacked        :: Map (Word32, Word32) Word32
    -- ^ Cached unpacked existential bodies keyed by @(instanceId, bodyNodeId)@.
    , tsSkolems         :: Map (Word32, TemplateId) Word32
    -- ^ Cached skolem node IDs keyed by @(instanceId, paramId)@.
    , tsCurrentFunction :: Text
    -- ^ Name of the function currently being collected
    -- (for 'tsNodesByFunction').
    , tsFunctionLoc     :: Maybe (Lexeme Text)
    -- ^ Source location of the current function, used as a fallback for
    -- constraints without one.
    , tsNodesByFunction :: Map (FilePath, Text) Int
    -- ^ Accumulated type node counts from previously visited files.
    , tsCurFileNodes    :: Map Text Int
    -- ^ Type node counts per function in 'tsCurrentFile', flushed into
    -- 'tsNodesByFunction' only when switching files so 'addNode' never
    -- compares 'FilePath' strings.
    , tsFunctionStarts  :: Map FilePath (Map Int Text)
    -- ^ Starting line of each function per file, used to map source lines back
    -- to functions.
    , tsOwnParams       :: Map Text [Bool]
    -- ^ Per-type boolean masks marking which type-system parameters belong to
    -- a struct, union, or function typedef's own storage.
    , tsCasts           :: Set.Set (Word32, Word32)
    -- ^ Constraint node pairs @(castTypeId, exprId)@ originating from casts,
    -- used to classify resulting conflicts as 'RefinedCastMismatch'.
    , tsDefinitions     :: Map Word32 Word32
    -- ^ Map declaration instance variables (from 'refreshInstance') to declared
    -- type nodes.
    }

-- Helper functions for record updates to assist GHC type inference
addConstraint :: Maybe (Lexeme Text) -> PathContext -> Word32 -> Word32 -> TranslatorState -> TranslatorState
addConstraint loc ctx l r s = dtrace ("addConstraint: " ++ show l ++ " <: " ++ show r) $ s
    { tsConstraints = CSubtype l r PMeet emptyContext ctx 0 0 (loc <|> tsFunctionLoc s) (tsCurrentFile s) : tsConstraints s
    , tsTargets = Map.insertWith (++) l [(MeetTarget, r)] (tsTargets s)
    }

-- | Add a one-way inheritance constraint where @l@ inherits refinements from
-- @r@.
addInherit :: Maybe (Lexeme Text) -> Word32 -> Word32 -> TranslatorState -> TranslatorState
addInherit loc l r s = s
    { tsConstraints = CInherit l r (loc <|> tsFunctionLoc s) (tsCurrentFile s) : tsConstraints s
    , tsTargets = Map.insertWith (++) l [(InheritTarget, r)] (tsTargets s)
    }

isNumeric :: Maybe (AnyRigidNodeF TemplateId Word32) -> Bool
isNumeric = \case
    Just (AnyRigidNodeF (RObject s _)) ->
        case s of
            VBuiltin bt     -> bt /= NullPtrTy
            VSingleton bt _ -> bt /= NullPtrTy
            VEnum _         -> True
            VNominal (L _ _ (TIdName name)) _ ->
                name `elem` [ "int", "long", "short", "char"
                            , "int8_t", "uint8_t", "int16_t", "uint16_t"
                            , "int32_t", "uint32_t", "int64_t", "uint64_t"
                            , "size_t", "ssize_t", "uintptr_t", "intptr_t"
                            , "off_t", "bool"
                            ]
            _ -> False
    _ -> False

-- | Return whether a node is numeric (a builtin numeric type, enum, or
-- typedef'd integer). Value flow between numeric types is not constrained
-- here; range and conversion checks are left to tokstyle.
isNumber :: TS.TypeSystem -> Maybe (AnyRigidNodeF TemplateId Word32) -> Bool
isNumber ts node = isNumeric node || case node of
    Just (AnyRigidNodeF (RObject (VNominal (L _ _ (TIdName name)) _) _)) -> case TS.lookupType name ts of
        Just TS.EnumDescr{} -> True
        Just TS.IntDescr{}  -> True
        _                   -> False
    _ -> False

isReference :: Maybe (AnyRigidNodeF TemplateId Word32) -> Bool
isReference = \case
    Just (AnyRigidNodeF (RReference _ _ _ _)) -> True
    _ -> False

-- | Constrain value flow from @l@ into @r@ (assignment, return, argument
-- passing, or initialization). Top-level qualifiers on @l@ are stripped per C
-- lvalue conversion (e.g., a @const@ struct can be copied into mutable
-- storage), while qualifiers on pointees are preserved.
addConstraintCoerced :: Maybe (Lexeme Text) -> PathContext -> Word32 -> Word32 -> TranslatorState -> TranslatorState
addConstraintCoerced loc ctx l r = snd . valueFlow loc ctx l r

-- | Like 'addConstraintCoerced', but records the resulting constraint pair in
-- 'tsCasts'.
addCastConstraint :: Maybe (Lexeme Text) -> PathContext -> Word32 -> Word32 -> TranslatorState -> TranslatorState
addCastConstraint loc ctx l r s = case valueFlow loc ctx l r s of
    (Just c, s')  -> s' { tsCasts = Set.insert c (tsCasts s') }
    (Nothing, s') -> s'

-- | Return lookup targets for a variable node. Use the declared type in
-- 'tsDefinitions' if present. Otherwise return constraint targets from
-- 'tsTargets' (newest first).
lookThroughTargets :: TranslatorState -> Word32 -> [(TargetKind, Word32)]
lookThroughTargets s nid = case Map.lookup nid (tsDefinitions s) of
    Just ty -> [(MeetTarget, ty)]
    Nothing -> Map.findWithDefault [] nid (tsTargets s)

-- | Record a value-flow constraint from @l0@ to @r@ (stripping top-level
-- qualifiers on @l0@) and return the added @(left, right)@ pair, or @Nothing@
-- when both sides are numeric.
valueFlow :: Maybe (Lexeme Text) -> PathContext -> Word32 -> Word32 -> TranslatorState -> (Maybe (Word32, Word32), TranslatorState)
valueFlow loc ctx l0 r s0 =
    let unqualified = Quals False False
        copy node =
            let nid = tsNextId s0
            in (nid, addNode nid node s0 { tsNextId = nid + 1 })
        (l, s) = case Map.lookup l0 (tsNodes s0) of
            Just (AnyRigidNodeF (RObject o q)) | q /= unqualified          -> copy (AnyRigidNodeF (RObject o unqualified))
            Just (AnyRigidNodeF (RReference ref n o q)) | q /= unqualified -> copy (AnyRigidNodeF (RReference ref n o unqualified))
            _                                                              -> (l0, s0)
        -- Skip already-visited variables to avoid cycles such as `p = p + 1`.
        lookThrough :: Set.Set Word32 -> Word32 -> Word32
        lookThrough visited nid = case Map.lookup nid (tsNodes s) of
            Just (AnyRigidNodeF (RObject (VVar _tid _) _)) ->
                let visited' = Set.insert nid visited
                in case filter (`Set.notMember` visited') (map snd (lookThroughTargets s nid)) of
                    (targetId:_) -> lookThrough visited' targetId
                    []           -> nid
            _ -> nid
        idL = lookThrough Set.empty l
        idR = lookThrough Set.empty r
        nodeL = Map.lookup idL (tsNodes s)
        nodeR = Map.lookup idR (tsNodes s)
    in if isNumber (tsTypeSystem s) nodeL && isNumber (tsTypeSystem s) nodeR
       then (Nothing, s)
       else (Just (l, r), addConstraint loc ctx l r s)

addNode :: Word32 -> AnyRigidNodeF TemplateId Word32 -> TranslatorState -> TranslatorState
addNode nid node s = s
    { tsNodes = Map.insert nid node (tsNodes s)
    , tsCurFileNodes = Map.insertWith (+) (tsCurrentFunction s) 1 (tsCurFileNodes s)
    , tsVarNodes = case node of
        AnyRigidNodeF (RObject (VVar tid _) _) -> Map.insertWith max tid nid (tsVarNodes s)
        _                                      -> tsVarNodes s
    }

-- | Merge 'tsCurFileNodes' into 'tsNodesByFunction' and clear the per-file
-- accumulator.
flushFileNodes :: TranslatorState -> TranslatorState
flushFileNodes s
    | Map.null (tsCurFileNodes s) = s
    | otherwise = s
        { tsNodesByFunction = Map.foldlWithKey' (\acc fn n -> Map.insertWith (+) (tsCurrentFile s, fn) n acc) (tsNodesByFunction s) (tsCurFileNodes s)
        , tsCurFileNodes = Map.empty
        }

-- | Switch 'tsCurrentFile', flushing the previous file's per-function node
-- counts into 'tsNodesByFunction'.
setCurrentFile :: FilePath -> TranslatorState -> TranslatorState
setCurrentFile path s = (flushFileNodes s) { tsCurrentFile = path }

addFunction :: Text -> Word32 -> TranslatorState -> TranslatorState
addFunction name nid s = s { tsFunctions = Map.insert name nid (tsFunctions s) }

addVar :: Text -> Word32 -> TranslatorState -> TranslatorState
addVar name nid s = s { tsVars = Map.insert name nid (tsVars s) }

addTaggedUnion :: Text -> TaggedUnionInfo -> TranslatorState -> TranslatorState
addTaggedUnion name tu s = s { tsTaggedUnions = Map.insert name tu (tsTaggedUnions s) }

emptyTranslatorState :: TS.TypeSystem -> TranslatorState
emptyTranslatorState ts = TranslatorState
    { tsNextId = 3
    , tsNodes  = Map.fromList
        [ (0, AnyRigidNodeF (RTerminal SBottom))
        , (1, AnyRigidNodeF (RTerminal SAny))
        , (2, AnyRigidNodeF (RTerminal SConflict))
        ]
    , tsVarNodes = Map.empty
    , tsCache  = Map.empty
    , tsConstraints = []
    , tsTargets = Map.empty
    , tsCurrentPath = emptyPath
    , tsCurrentFile = ""
    , tsVars = Map.empty
    , tsFunctions = Map.empty
    , tsTypeSystem = ts
    , tsTaggedUnions = Map.empty
    , tsArrayInstances = Map.empty
    , tsExistentials   = Map.empty
    , tsCurrentReturn  = Nothing
    , tsErrors = []
    , tsSubstCache = Map.empty
    , tsFieldInstances = Map.empty
    , tsStructCalls = []
    , tsStructInstances = Map.empty
    , tsAccessedFields = Set.empty
    , tsMemberTypes = Map.empty
    , tsUnpacked = Map.empty
    , tsSkolems = Map.empty
    , tsCurrentFunction = "<top level>"
    , tsFunctionLoc = Nothing
    , tsNodesByFunction = Map.empty
    , tsCurFileNodes = Map.empty
    , tsFunctionStarts = Map.empty
    , tsOwnParams = Map.empty
    , tsCasts = Set.empty
    , tsDefinitions = Map.empty
    }

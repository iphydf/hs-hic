{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE DeriveGeneric       #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE PatternSynonyms     #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections       #-}

{- |
Module      : Language.Hic.TypeSystem.Core.TypeGraph
Description : Graph representation of equi-recursive C types.

Represents equi-recursive C types as finite directed graphs of rigid nodes,
with substitution, least fixed points and Moore minimisation. Join and meet are in
"Language.Hic.TypeSystem.Core.Bounds".
-}
module Language.Hic.TypeSystem.Core.TypeGraph
    ( -- * Core Types
      TypeGraph
    , pattern TypeGraph
    , NodeId
    , Node

      -- * Conversion
    , fromTypeInfo
    , toTypeInfo

      -- * Graph Operations
    , substitute
    , lfp
    , minimizeGraph
    , normalizeGraph
    , collectTemplateVarsFromGraph
    , tgNodes
    , tgRoot
    , getNode
    )
where

import           Control.Applicative                           ((<|>))
import           Control.Monad.State.Strict                    (get, modify,
                                                                put, runState,
                                                                state)
import           Data.Fix                                      (Fix (..))
import           Data.IntMap.Strict                            (IntMap)
import qualified Data.IntMap.Strict                            as IntMap
import           Data.List                                     (elemIndex)
import qualified Data.Map.Strict                               as Map
import qualified Data.Text                                     as Text
import qualified Language.Cimple                               as C
import qualified Language.Hic.Core.GraphAlgebra                as GA
import           Language.Hic.Core.TypeSystem                  (TemplateId (..),
                                                                TypeInfo)
import qualified Language.Hic.TypeSystem.Core.Base             as TS
import           Language.Hic.TypeSystem.Core.Qualification    (stackNullability)
import           Language.Hic.TypeSystem.Core.RigidNode        (RigidNodeF (..),
                                                                SpecialNode (..),
                                                                ValueStructure (..),
                                                                fromRigid,
                                                                toRigid)

--------------------------------------------------------------------------------
-- Core Types
--------------------------------------------------------------------------------

-- | Type for internal node identifiers in the graph.
type NodeId = GA.NodeId

-- | Internal representation of a type node where children are identified by ID.
type Node p = RigidNodeF (TemplateId p) NodeId

-- | A graph representation of an equi-recursive type.
type TypeGraph p = GA.Graph (RigidNodeF (TemplateId p))

-- | Pattern for deconstructing a TypeGraph into its node map and root ID.
pattern TypeGraph :: IntMap (Node p) -> NodeId -> TypeGraph p
pattern TypeGraph nodes root = GA.Graph nodes root
{-# COMPLETE TypeGraph #-}

tgNodes :: TypeGraph p -> IntMap (Node p)
tgNodes = GA.gNodes

tgRoot :: TypeGraph p -> NodeId
tgRoot = GA.gRoot

-- | Looks up a node in the graph, handling terminal NodeIds.
getNode :: NodeId -> TypeGraph p -> Node p
getNode i (TypeGraph nodes _)
    | i == -1 = RSpecial SUnconstrained
    | i == -2 = RSpecial SConflict
    | otherwise = IntMap.findWithDefault (RSpecial SConflict) i nodes

--------------------------------------------------------------------------------
-- Conversion: Tree <-> Graph
--------------------------------------------------------------------------------

-- | Converts a 'TypeInfo' tree into a 'TypeGraph'.
--
-- Subtrees that contain no free 'TS.TIdRec' De Bruijn indices are memoised in
-- @treeToId@; subtrees referencing an enclosing binder depend on the current
-- ancestor stack and must be converted fresh at each binding depth.
fromTypeInfo :: (Ord (TemplateId p)) => TypeInfo p -> TypeGraph p
fromTypeInfo t =
    let ((rootId, _), (_, _, m)) = runState (go [] (TS.normalizeType t)) (0, Map.empty, IntMap.empty)
    in TypeGraph m rootId
  where
    go stack ty = do
        (nextId, treeToId, idToNode) <- get
        case Map.lookup ty treeToId of
            Just i -> return (i, 0)
            Nothing ->
                let rigid = toRigid ty
                in case rigid of
                    Nothing -> return (-2, 0) -- Fallback to Conflict for unsupported types
                    Just r -> case r of
                        RSpecial SUnconstrained -> return (-1, 0)
                        RSpecial SConflict      -> return (-2, 0)
                        RValue (VTemplate (TS.FullTemplate (TS.TIdRec k) Nothing) _ _) _ _
                            | k >= 0 && k < length stack -> return (stack !! k, k + 1)
                            | k >= 0 -> do
                                let i = nextId
                                put (nextId + 1, treeToId, idToNode)
                                rigid' <- traverse (fmap fst . go (i:stack)) r
                                modify $ \(nextId', treeToId', idToNode') ->
                                    (nextId', treeToId', IntMap.insert i rigid' idToNode')
                                return (i, k + 1)
                        _ -> do
                            let i = nextId
                            put (nextId + 1, treeToId, idToNode)
                            rigidPairs <- traverse (go (i:stack)) r
                            let rigid' = fmap fst rigidPairs
                                maxFree = foldl max 0 (fmap snd rigidPairs)
                                freeDepth = max 0 (maxFree - 1)
                            modify $ \(nextId', treeToId', idToNode') ->
                                let treeToId'' = if freeDepth == 0 then Map.insert ty i treeToId' else treeToId'
                                in (nextId', treeToId'', IntMap.insert i rigid' idToNode')
                            return (i, freeDepth)

-- | Converts a 'TypeGraph' back into a 'TypeInfo' tree.
toTypeInfo :: forall p. TypeGraph p -> TypeInfo p
toTypeInfo (TypeGraph nodes root) = TS.normalizeType $ go [] root
  where
    go _ i | i == -1 = TS.Unconstrained
    go _ i | i == -2 = TS.Conflict
    go stack i = case elemIndex i stack of
        Just depth -> TS.Template (TS.TIdRec depth) Nothing
        Nothing ->
            case IntMap.lookup i nodes of
                Just node -> fromRigid (go (i:stack)) node
                Nothing   -> Fix (TS.UnsupportedF $ Text.pack $ "graph corruption: missing node " ++ show i)

--------------------------------------------------------------------------------
-- Symbolic Operations
--------------------------------------------------------------------------------

-- | Substitutes a template variable with another graph.
substitute :: forall p. (Ord (TemplateId p)) => TS.FullTemplate p -> TypeGraph p -> TypeGraph p -> TypeGraph p
substitute v vGraph (TypeGraph nodes root) =
    let (newRoot, (_, _, newNodes)) = runState (go root) (0, Map.empty, IntMap.empty)
    in normalizeGraph $ TypeGraph newNodes newRoot
  where
    vGraph' = normalizeGraph vGraph
    v' = TS.voidFullTemplate v

    go i | i < 0 = return i
    go i = do
        (_, o2n, _) <- get
        case Map.lookup i o2n of
            Just i' -> return i'
            Nothing -> do
                let node = IntMap.findWithDefault (RSpecial SConflict) i nodes
                case node of
                    RValue (VTemplate ft n o) c s | TS.voidFullTemplate ft == v' -> do
                        i' <- mergeVGraph vGraph'
                        -- Propagate qualifiers from the host template node to a
                        -- fresh root copy if needed, so recursive back-edges to
                        -- i' inside vGraph' keep their original qualifiers.
                        let applyNO (VPointer a n' o')     = VPointer a (stackNullability n n') (max o o')
                            applyNO (VTemplate ft' n' o')  = VTemplate ft' (stackNullability n n') (max o o')
                            applyNO (VTypeRef r l as n' o') = VTypeRef r l as (stackNullability n n') (max o o')
                            applyNO (VArray m ds n' o')    = VArray m ds (stackNullability n n') (max o o')
                            applyNO other                  = other
                            applyQ = \case
                                RValue value c' s' -> RValue (applyNO value) (max c c') (s <|> s')
                                RFunction r ps c' s' -> RFunction r ps (max c c') (s <|> s')
                                nd -> nd
                        rootId <- if i' >= 0
                            then state $ \(nId, o2n', acc) ->
                                case IntMap.lookup i' acc of
                                    Just orig | let applied = applyQ orig, applied /= orig ->
                                        (nId, (nId + 1, Map.insert i nId o2n', IntMap.insert nId applied acc))
                                    _ -> (i', (nId, Map.insert i i' o2n', acc))
                            else state $ \(nId, o2n', acc) -> (i', (nId, Map.insert i i' o2n', acc))
                        return rootId
                    _ -> do
                        i' <- state $ \(nId, o2n', acc) -> (nId, (nId + 1, Map.insert i nId o2n', acc))
                        node' <- traverse go node
                        modify $ \(nId, o2n', acc) -> (nId, o2n', IntMap.insert i' node' acc)
                        return i'

    mergeVGraph graph = do
        (idOffset, o2n, acc) <- get
        let vNodes = tgNodes graph
            vRoot = tgRoot graph
            shift id' | id' < 0 = id'
                      | otherwise = id' + idOffset
            shiftedNodes = IntMap.fromList [ (shift k, fmap shift n) | (k, n) <- IntMap.toList vNodes ]
        put (idOffset + IntMap.size shiftedNodes, o2n, IntMap.union acc shiftedNodes)
        return (shift vRoot)

-- | Computes the Least Fixed Point (LFP) for an equi-recursive type equation X = f(X).
lfp :: TS.FullTemplate p -> TypeGraph p -> TypeGraph p
lfp v (TypeGraph nodes root) =
    let v' = TS.voidFullTemplate v
        vNodes = IntMap.filter (\case { RValue (VTemplate ft _ _) _ _ -> TS.voidFullTemplate ft == v'; _ -> False }) nodes
        newRoot = if root `IntMap.member` vNodes then (-1) else root
        sub i | i `IntMap.member` vNodes = newRoot
              | otherwise = i
        newNodes = IntMap.map (fmap sub) nodes
        finalNodes = foldr IntMap.delete newNodes (IntMap.keys vNodes)
    in normalizeGraph $ TypeGraph finalNodes newRoot

--------------------------------------------------------------------------------
-- Minimisation and Normalisation
--------------------------------------------------------------------------------

-- | Minimise a 'TypeGraph' using Moore's algorithm.
minimizeGraph :: forall p. (Ord (TemplateId p)) => TypeGraph p -> TypeGraph p
minimizeGraph (TypeGraph nodes root) =
    let structuredTerminals = IntMap.fromList [(-1, RSpecial SUnconstrained), (-2, RSpecial SConflict)]
        normNodes = IntMap.map stripLexeme nodes
    in normalizeGraph $ GA.minimize structuredTerminals [] (TypeGraph normNodes root)

-- | Strips source positions from lexemes in a type node.
stripLexeme :: RigidNodeF tid a -> RigidNodeF tid a
stripLexeme = \case
    RValue v c s -> RValue (stripStructure v) c (fmap stripL s)
    RFunction r ps c s -> RFunction r ps c (fmap stripL s)
    n -> n
  where
    stripL (C.L _ cl t) = C.L (C.AlexPn 0 0 0) cl t
    stripStructure = \case
        VTypeRef r l args n o -> VTypeRef r (stripL l) args n o
        VExternal l -> VExternal (stripL l)
        VIntLit l -> VIntLit (stripL l)
        VNameLit l -> VNameLit (stripL l)
        VEnumMem l -> VEnumMem (stripL l)
        s -> s

-- | Collects template variables directly from graph nodes, avoiding the
-- roundtrip through 'toTypeInfo' and 'collectUniqueTemplateVars'.
collectTemplateVarsFromGraph :: TypeGraph p -> [TS.FullTemplate p]
collectTemplateVarsFromGraph (TypeGraph nodes _) =
    [ fmap (\i -> toTypeInfo (TypeGraph nodes i)) ft
    | RValue (VTemplate ft _ _) _ _ <- IntMap.elems nodes
    ]

-- | Normalise node IDs in a graph into a canonical 'IntMap' representation.
normalizeGraph :: TypeGraph p -> TypeGraph p
normalizeGraph (TypeGraph nodes root) =
    let (newRoot, (_, _, newNodes)) = runState (goNorm root) (0, Map.empty, IntMap.empty)
    in TypeGraph newNodes newRoot
  where
    goNorm i | i < 0 = return i
    goNorm i = do
        (nextId, oldToNew, acc) <- get
        case Map.lookup i oldToNew of
            Just i' -> return i'
            Nothing -> do
                let node = IntMap.findWithDefault (RSpecial SConflict) i nodes
                let i' = nextId
                put (nextId + 1, Map.insert i i' oldToNew, acc)
                node' <- traverse goNorm node
                (nextId', oldToNew', acc') <- get
                put (nextId', oldToNew', IntMap.insert i' node' acc')
                return i'

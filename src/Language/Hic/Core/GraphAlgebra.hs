{-# LANGUAGE FlexibleContexts     #-}
{-# LANGUAGE RankNTypes           #-}
{-# LANGUAGE ScopedTypeVariables  #-}
{-# LANGUAGE StandaloneDeriving   #-}
{-# LANGUAGE UndecidableInstances #-}

module Language.Hic.Core.GraphAlgebra
    ( Graph (..)
    , NodeId
    , minimize
    , canonical
    ) where

import           Control.Monad.State.Strict (get, modify, put, runState)
import           Data.IntMap.Strict         (IntMap)
import qualified Data.IntMap.Strict         as IntMap
import           Data.IntSet                (IntSet)
import qualified Data.IntSet                as IntSet
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict            as Map
import           Data.Maybe                 (fromMaybe)
import qualified Debug.Trace                as Debug

debugging :: Bool
debugging = False

dtrace :: String -> a -> a
dtrace msg x = if debugging then Debug.trace msg x else x

-- | Structural graph (automaton) mapping 'NodeId's to @f NodeId@ nodes.
-- Terminal IDs are passed explicitly to operations below.
data Graph f = Graph
    { gNodes :: IntMap (f NodeId)
    , gRoot  :: NodeId
    }

deriving instance Show (f NodeId) => Show (Graph f)
deriving instance Eq (f NodeId) => Eq (Graph f)
deriving instance Ord (f NodeId) => Ord (Graph f)

type NodeId = Int

-- | Minimise a structural graph using Moore's partition refinement algorithm
-- (each step refines the partition of the finite node set, so it terminates).
minimize :: forall f. (Traversable f, Ord (f ()), Ord (f NodeId))
         => IntMap (f NodeId) -- ^ Structure of terminal nodes to allow merging
         -> [NodeId]          -- ^ Opaque terminal NodeIds (atomic)
         -> Graph f -> Graph f
minimize structuredTerminals atomicTerminals (Graph nodes root) =
    let terminals = IntSet.fromList (atomicTerminals ++ IntMap.keys structuredTerminals)
        (classMap, groupsByClass) = findPartition structuredTerminals atomicTerminals nodes
        (lookupFinal, realGroups) = buildRemapping terminals classMap groupsByClass

        allNodes = nodes `IntMap.union` structuredTerminals
        newNodes = IntMap.fromList
            [ (newIdx, fmap lookupFinal (getNode allNodes first))
            | (newIdx, first : _) <- zip [0..] realGroups ]
        newRoot = lookupFinal root
    in Graph newNodes newRoot

-- | Renumber graph nodes from 0 in depth-first traversal order from the root
-- so structurally identical graphs compare equal. Non-node IDs (terminals) are
-- left unchanged and must not collide with assigned node IDs.
canonical :: forall f. (Traversable f) => Graph f -> Graph f
canonical (Graph nodes root) =
    let (root', (_, _, nodes')) = runState (go root) (0, IntMap.empty, IntMap.empty)
    in Graph nodes' root'
  where
    go i = case IntMap.lookup i nodes of
        Nothing -> return i
        Just node -> do
            (next, seen, acc) <- get
            case IntMap.lookup i seen of
                Just i' -> return i'
                Nothing -> do
                    put (next + 1, IntMap.insert i next seen, acc)
                    node' <- traverse go node
                    modify (\(n, s', a) -> (n, s', IntMap.insert next node' a))
                    return next

--------------------------------------------------------------------------------
-- Internal Helpers
--------------------------------------------------------------------------------

findPartition :: forall f. (Traversable f, Ord (f ()), Ord (f NodeId))
              => IntMap (f NodeId) -> [NodeId] -> IntMap (f NodeId) -> (IntMap Int, Map Int [NodeId])
findPartition structuredTerminals atomicTerminals nodes =
    let allNodes = nodes `IntMap.union` structuredTerminals
        terminals = IntSet.fromList (atomicTerminals ++ IntMap.keys structuredTerminals)
        initialPartition = [ [t] | t <- atomicTerminals ] ++
            (Map.elems $ Map.fromListWith (++) $
                [ (fmap (const ()) node, [i]) | (i, node) <- IntMap.toList allNodes ])
        (classMap0, groups0) = buildClassMapAndGroups terminals initialPartition
    in refine allNodes terminals classMap0 groups0

refine :: forall f. (Traversable f, Ord (f NodeId))
       => IntMap (f NodeId) -> IntSet -> IntMap Int -> Map Int [NodeId] -> (IntMap Int, Map Int [NodeId])
refine allNodes terminals classMap groupsByClass =
    let numGroups = Map.size groupsByClass
        msg = "GA.refine: partition_size=" ++ show numGroups
    in dtrace msg $
    let groups = Map.elems groupsByClass
        newGroups = concatMap (split allNodes terminals classMap) groups
    in if length newGroups == numGroups
       then (classMap, groupsByClass)
       else let (classMap', groups') = buildClassMapAndGroups terminals newGroups
            in refine allNodes terminals classMap' groups'

split :: forall f. (Traversable f, Ord (f NodeId))
      => IntMap (f NodeId) -> IntSet -> IntMap Int -> [NodeId] -> [[NodeId]]
split allNodes terminals classMap currentGroup =
    -- Don't split groups made only of terminals (atomic or structured). Mixed
    -- groups split normally so structured terminals can merge with bisimilar nodes.
    if any (`IntSet.member` terminals) currentGroup && all (`IntSet.member` terminals) currentGroup
    then [currentGroup]
    else Map.elems $ Map.fromListWith (++) [ (fmap (lookupClass terminals classMap) (getNode allNodes i), [i]) | i <- currentGroup ]

getNode :: IntMap (f NodeId) -> NodeId -> f NodeId
getNode nodes i = fromMaybe (error $ "GraphAlgebra: missing node " ++ show i) $ IntMap.lookup i nodes

lookupClass :: IntSet -> IntMap Int -> NodeId -> Int
lookupClass terminals classMap i
    | IntSet.member i terminals = i
    | otherwise = IntMap.findWithDefault i i classMap

-- | Map each node to its class ID and group nodes by class.
buildClassMapAndGroups :: IntSet -> [[NodeId]] -> (IntMap Int, Map Int [NodeId])
buildClassMapAndGroups terminals groups =
    let classMap = IntMap.fromList
            [ (i, classId)
            | group@(first : _) <- groups
            , let classId = case filter (`IntSet.member` terminals) group of
                    (t:_) -> t
                    []    -> first
            , i <- group
            ]
        groupsByClass = Map.fromListWith (++) [ (c, [i]) | (i, c) <- IntMap.toList classMap ]
    in (classMap, groupsByClass)

-- | Build a remapping from old NodeIds to new sequential IDs.
-- Terminal nodes keep their IDs. Non-terminal nodes in groups
-- containing a terminal map to that terminal's ID. Other nodes
-- get sequential IDs (0, 1, 2, ...).
buildRemapping :: IntSet -> IntMap Int -> Map Int [NodeId] -> (NodeId -> NodeId, [[NodeId]])
buildRemapping terminals _classMap groupsByClass =
    let realGroups = [ group | group <- Map.elems groupsByClass
                     , not (any (`IntSet.member` terminals) group) ]
        finalMap = IntMap.fromList $
            [ (i, newIdx) | (newIdx, group) <- zip [0..] realGroups, i <- group ] ++
            [ (i, t) | group <- Map.elems groupsByClass
                      , t : _ <- [filter (`IntSet.member` terminals) group]
                      , i <- group
                      , not (IntSet.member i terminals) ]
        lookupFinal i
            | IntSet.member i terminals = i
            | otherwise = IntMap.findWithDefault i i finalMap
    in (lookupFinal, realGroups)

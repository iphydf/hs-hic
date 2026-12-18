{-# LANGUAGE AllowAmbiguousTypes    #-}
{-# LANGUAGE FlexibleContexts       #-}
{-# LANGUAGE FlexibleInstances      #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE KindSignatures         #-}
{-# LANGUAGE LambdaCase             #-}
{-# LANGUAGE MultiParamTypeClasses  #-}
{-# LANGUAGE MultiWayIf             #-}
{-# LANGUAGE OverloadedStrings      #-}
{-# LANGUAGE ScopedTypeVariables    #-}
{-# LANGUAGE TupleSections          #-}
{-# LANGUAGE TypeApplications       #-}

-- | This module provides a generic framework for forward data flow analysis
-- on C code, represented by the 'Language.Cimple.Ast'. It includes tools
-- for building a control flow graph (CFG) from a function definition and
-- a fixpoint solver to compute data flow facts.
--
-- The core components are:
--
-- * 'CFG': A control flow graph representation, where nodes contain basic
--   blocks of statements.
-- * 'DataFlow': A type class that defines the specific analysis to be
--   performed (e.g., reaching definitions, liveness analysis).
-- * 'buildCFG': A function to construct a 'CFG' from a 'C.FunctionDefn'.
-- * 'fixpoint': A generic solver that iteratively computes data flow facts
--   until a stable state (fixpoint) is reached.
--
-- To use this module, you need to:
--
-- 1. Define a data type for your data flow facts.
-- 2. Create an instance of the 'DataFlow' type class for your data type,
--    implementing 'emptyFacts', 'transfer', and 'join'.
-- 3. Build the CFG for a function using 'buildCFG'.
-- 4. Run the 'fixpoint' solver on the generated CFG.
-- 5. Extract and use the computed 'cfgInFacts' and 'cfgOutFacts' from the
--    resulting CFG.
module Language.Hic.Core.DataFlow
    ( CFGNode (..)
    , CFG
    , DataFlow (..)
    , fixpoint
    , buildCFG
    ) where

import           Control.Monad           (foldM)
import           Data.Fix                (Fix (Fix, unFix))
import           Data.Foldable           (foldl')
import           Data.Kind               (Type)
import           Data.List               (partition)
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict         as Map
import           Data.Maybe              (mapMaybe)
import           Data.Set                (Set)
import qualified Data.Set                as Set
import           Data.String             (IsString)
import           Debug.Trace             (trace)
import           Language.Cimple         (NodeF (..))
import qualified Language.Cimple         as C
import           Language.Cimple.Pretty  (showNodePlain)
import qualified Language.Hic.Core.CFG   as CFGBuilder
import           Language.Hic.Core.Types (lookupOrError)
import           Prettyprinter           (Pretty (..))

debugging :: Bool
debugging = False

dtrace :: String -> a -> a
dtrace msg x = if debugging then trace msg x else x

-- | A node in the control flow graph. Each node represents a basic block
-- of statements.
data CFGNode l a = CFGNode
    { cfgNodeId   :: Int -- ^ A unique identifier for the node.
    , cfgPreds    :: [Int] -- ^ A list of predecessor node IDs.
    , cfgSuccs    :: [Int] -- ^ A list of successor node IDs.
    , cfgStmts    :: [C.Node (C.Lexeme l)] -- ^ The statements in this basic block.
    , cfgInFacts  :: a -- ^ The data flow facts at the entry of this node.
    , cfgOutFacts :: a -- ^ The data flow facts at the exit of this node.
    , cfgSteps    :: [a]
      -- ^ Post-statement data flow facts in this block from the final solver
      -- evaluation.
    }
    deriving (Show)

-- | Ignores 'cfgSteps', which is determined by 'cfgInFacts' and 'cfgStmts'.
instance (Eq l, Eq a) => Eq (CFGNode l a) where
    a == b = cfgNodeId a == cfgNodeId b && cfgPreds a == cfgPreds b && cfgSuccs a == cfgSuccs b
        && cfgStmts a == cfgStmts b && cfgInFacts a == cfgInFacts b && cfgOutFacts a == cfgOutFacts b

-- | The Control Flow Graph is a map from node IDs to 'CFGNode's.
type CFG l a = Map Int (CFGNode l a)

-- | A type class for data flow analysis. Users of this framework must
-- provide an instance of this class for their specific analysis.
class (Eq a, Show a, Monad m, Ord callCtx) => DataFlow m (c :: Type -> Type) l a callCtx | a -> l, a -> callCtx where
    -- | The facts for an empty basic block.
    emptyFacts :: c l -> m a
    -- | The transfer function defines how a single statement affects the
    -- data flow facts. It takes the facts before the statement and
    -- returns the facts after the statement, plus any new work discovered.
    transfer :: c l -> l -> Int -> a -> C.Node (C.Lexeme l) -> m (a, Set (l, callCtx))
    -- | The join operator combines facts from multiple predecessor nodes.
    -- This is used at control flow merge points (e.g., after an if-statement
    -- or at the start of a loop).
    join :: c l -> a -> a -> m a
    -- | Join operator used at loop headers. Defaults to 'join', but can be
    -- overridden for loop-specific abstractions that are only worth computing
    -- at loop headers.
    joinLoop :: c l -> a -> a -> m a
    joinLoop = join
    -- | Join facts entering a loop header from outside the loop with facts
    -- arriving along back-edges, given the statements in the loop body.
    -- Defaults to 'joinLoop'.
    joinLoopHead :: c l -> [C.Node (C.Lexeme l)] -> a -> a -> m a
    joinLoopHead ctx _ = joinLoop ctx
    -- | Widening operator: given a block's previous entry facts and the newly
    -- joined facts, return a coarser approximation once entry facts have
    -- changed repeatedly. Facts that keep shifting on every loop iteration
    -- (e.g., an advancing pointer) must stabilize here to guarantee fixpoint
    -- termination. Defaults to returning the new facts unchanged.
    widen :: c l -> a -> a -> m a
    widen _ _ new = return new
    -- | Loop-header widening operator accepting loop statements and
    -- single-iteration paths. Facts unchanged by the loop need no widening here
    -- because only an enclosing loop can alter them. Defaults to 'widen'.
    widenLoop :: c l -> [C.Node (C.Lexeme l)] -> [[C.Node (C.Lexeme l)]] -> a -> a -> m a
    widenLoop ctx _ _ = widen ctx
    -- | Refine loop-header facts using structural invariants derived from the
    -- loop's single-iteration paths (each a sequence of statements in order),
    -- the facts entering from before the loop, and the facts returning along
    -- back-edges. Receives an empty path list when the loop contains a nested
    -- loop or exceeds the path limit. Applied to the path list once per loop
    -- header so path-only analysis can be shared across iterations.
    atLoopHead :: c l -> [[C.Node (C.Lexeme l)]] -> a -> a -> a -> m a
    atLoopHead _ _ _ _ = return
    -- | Whether 'transfer' is deterministic and free of monadic side effects,
    -- allowing 'fixpoint' to skip re-evaluating a visited block when its entry
    -- facts have not changed.
    pureTransfer :: c l -> Bool
    pureTransfer _ = False

-- | A generic fixpoint solver for forward data flow analysis. This function
-- iteratively applies the transfer function to each node in the CFG until
-- the data flow facts no longer change. It uses a worklist algorithm for
-- efficiency, and returns the final CFG along with any new work discovered.
fixpoint :: forall m c l a callCtx. (DataFlow m c l a callCtx, Show l, Ord l) => c l -> l -> CFG l a -> m (CFG l a, Set (l, callCtx))
fixpoint ctx funcName (cfg :: CFG l a) =
    go (Set.fromList (Map.elems place)) cfg Map.empty Set.empty False
    where
        -- Map CFG node IDs to their positions in 'order' (reverse postorder).
        -- The worklist pops the smallest index first, so predecessors run
        -- before successors and loops converge before blocks after the loop.
        place = Map.fromList (zip order [0 :: Int ..])
        blockAt = Map.fromList (zip [0 :: Int ..] order)
        places = Set.fromList . mapMaybe (`Map.lookup` place)

        -- Number of times a loop header's entry facts may change before
        -- widening is applied.
        widenAfter = 2 :: Int
        -- Maximum number of narrowing passes over all blocks after widening.
        -- Each pass remains sound while recovering precision lost to widening.
        descents = 2 :: Int

        (heads, order, bodies) = loopStructure cfg
        pureT = pureTransfer @m @c @l @a @callCtx ctx
        loopStmtsMap = Map.fromSet (\h -> concatMap cfgStmts (mapMaybe (`Map.lookup` cfg) (Set.toList (Map.findWithDefault Set.empty h bodies)))) heads
        loopStmts h = Map.findWithDefault [] h loopStmtsMap
        loopPathsMap = Map.fromSet buildLoopPaths heads
        loopPaths h = Map.findWithDefault [] h loopPathsMap
        -- Pre-apply loop-header operators once per loop header so instances
        -- can share AST/path-only analysis across iterations.
        atHeads = Map.fromSet (atLoopHead ctx . loopPaths) heads
        joinHeads = Map.fromSet (joinLoopHead ctx . loopStmts) heads
        widenHeads = Map.fromSet (\h -> widenLoop ctx (loopStmts h) (loopPaths h)) heads
        -- Enumerate all simple paths from a loop header back to itself,
        -- returning empty if the loop contains a nested loop or exceeds
        -- 'maxPaths'.
        buildLoopPaths h = maybe [] (map (concatMap (maybe [] cfgStmts . (`Map.lookup` cfg)))) (walk [h] h)
          where
            body = Map.findWithDefault Set.empty h bodies
            maxPaths = 64 :: Int
            walk path n = do
                let next = [ s | s <- maybe [] cfgSuccs (Map.lookup n cfg), Set.member s body ]
                ways <- concat <$> traverse (\s -> if s == h then Just [reverse path] else if s `elem` path then Nothing else walk (s : path) s) next
                if length ways > maxPaths then Nothing else Just ways

        joinedFacts :: CFG l a -> CFGNode l a -> m a
        joinedFacts cfg' node = case mapMaybe (`Map.lookup` cfg') (cfgPreds node) of
            []                    -> return $ cfgInFacts node
            preds | Set.member h heads, (back@(_:_), entry@(_:_)) <- partition ((`Set.member` body) . cfgNodeId) preds -> do
                before <- joinAll (joinLoop ctx) entry
                round' <- joinAll (joinLoop ctx) back
                (joinHeads Map.! h) before round' >>= maybe return (\f -> f before round') (Map.lookup h atHeads)
            preds -> joinAll (if Set.member h heads then joinLoop ctx else join ctx) preds
          where
            h = cfgNodeId node
            body = Map.findWithDefault Set.empty h bodies
            joinAll joining (p : ps) = foldM joining (cfgOutFacts p) (map cfgOutFacts ps)
            joinAll _ []             = return $ cfgInFacts node

        go :: Set Int -> CFG l a -> Map Int Int -> Set (l, callCtx) -> Bool -> m (CFG l a, Set (l, callCtx))
        go worklist cfg' changeCounts accumulatedWork widened
            | Just (next, worklist') <- Set.minView worklist, Just currentId <- Map.lookup next blockAt = do
                let node = lookupOrError "fixpoint" cfg' currentId
                let mTimesChanged = Map.lookup currentId changeCounts
                let timesChanged = maybe 0 id mTimesChanged
                let isHead = Set.member currentId heads
                let widening = timesChanged >= widenAfter && isHead

                joined <- joinedFacts cfg' node
                inFacts' <- if widening then (widenHeads Map.! currentId) (cfgInFacts node) joined else return joined

                if pureT && maybe False (const True) mTimesChanged && inFacts' == cfgInFacts node
                    then go worklist' cfg' changeCounts accumulatedWork (widened || widening)
                    else do
                        (outFacts', steps, blockWork) <-
                            foldM
                                (\(accFacts, accSteps, accWork) stmt -> do
                                    (newFacts, newWork) <- transfer ctx funcName (cfgNodeId node) (dtrace ("fixpoint fold: accFacts=" <> show accFacts) accFacts) stmt
                                    return (newFacts, newFacts : accSteps, Set.union accWork newWork))
                                (inFacts', [], Set.empty)
                                (cfgStmts node)

                        let outFactsChanged = outFacts' /= cfgOutFacts node
                        let cfg'' = dtrace (unlines [ "fixpoint (" <> show funcName <> ", node " <> show currentId <> "):"
                                                    , "  inFacts': " <> show inFacts'
                                                    , "  outFacts': " <> show outFacts'
                                                    , "  old outFacts: " <> show (cfgOutFacts node)
                                                    , "  outFactsChanged: " <> show outFactsChanged
                                                    ]) $ Map.insert currentId (node { cfgInFacts = inFacts', cfgOutFacts = outFacts', cfgSteps = reverse steps }) cfg'
                        let worklist'' = if outFactsChanged
                                then worklist' <> places (cfgSuccs node)
                                else worklist'
                        let accumulatedWork' = Set.union accumulatedWork blockWork
                        -- Do not count the initial update from the starting facts as a
                        -- change toward the widening threshold. Only loop headers
                        -- consult the counter.
                        let changedFromKnown = isHead
                                && maybe False (const True) mTimesChanged
                                && (pureT || inFacts' /= cfgInFacts node)
                                && cfgInFacts node /= cfgInFacts (lookupOrError "fixpoint" cfg currentId)
                        let timesChanged' = if changedFromKnown then timesChanged + 1 else timesChanged
                        go worklist'' cfg'' (Map.insert currentId timesChanged' changeCounts) accumulatedWork' (widened || widening)
            | widened = descend descents cfg' accumulatedWork
            | otherwise = return (cfg', accumulatedWork)

        descend :: Int -> CFG l a -> Set (l, callCtx) -> m (CFG l a, Set (l, callCtx))
        descend n cfg' accumulatedWork
            | n <= 0 = return (cfg', accumulatedWork)
            | otherwise = do
                (cfg'', work, changed) <- foldM again (cfg', accumulatedWork, False) order
                if not changed then return (cfg'', work) else descend (n - 1) cfg'' work
        again (cfg', work, changed) nodeId = do
            let node = lookupOrError "fixpoint" cfg' nodeId
            inFacts' <- joinedFacts cfg' node
            if pureT && inFacts' == cfgInFacts node
                then return (cfg', work, changed)
                else do
                    (outFacts', steps, blockWork) <-
                        foldM
                            (\(accFacts, accSteps, accWork) stmt -> do
                                (newFacts, newWork) <- transfer ctx funcName (cfgNodeId node) accFacts stmt
                                return (newFacts, newFacts : accSteps, Set.union accWork newWork))
                            (inFacts', [], Set.empty)
                            (cfgStmts node)
                    let nodeChanged = pureT || inFacts' /= cfgInFacts node || outFacts' /= cfgOutFacts node
                    return (Map.insert nodeId node { cfgInFacts = inFacts', cfgOutFacts = outFacts', cfgSteps = reverse steps } cfg', Set.union work blockWork, changed || nodeChanged)

-- | Identify loop headers (targets of DFS back-edges, which are the only
-- blocks widened), compute a reverse postorder of all CFG nodes, and map each
-- loop header to its natural loop body (the header plus all blocks that can
-- reach a back-edge source without passing through the header).
--
-- Successors are traversed in reverse order so that when a loop header lists
-- @[body, exit]@, the exit subtree is finished first and the loop body lands
-- earlier in reverse postorder; the worklist then converges each loop before
-- visiting blocks after it.
loopStructure :: CFG l a -> (Set Int, [Int], Map Int (Set Int))
loopStructure cfg =
    let (_, backEdges, post) = foldl' (visit Set.empty) (Set.empty, [], []) (Map.keys cfg)
        heads = Set.fromList (map snd backEdges)
        bodies = Map.fromListWith Set.union [ (h, body h src) | (src, h) <- backEdges ]
    in (heads, post, bodies)
  where
    visit onPath (seen, es, post) n
        | Set.member n seen = (seen, es, post)
        | otherwise =
            let onPath' = Set.insert n onPath
                step acc@(seen', es', post') s
                    | Set.member s onPath' = (seen', (n, s) : es', post')
                    | otherwise = visit onPath' acc s
                (seen'', es'', post'') = foldl' step (Set.insert n seen, es, post) (reverse (maybe [] cfgSuccs (Map.lookup n cfg)))
            in (seen'', es'', n : post'')
    body h src = go (Set.fromList [h, src]) [src]
      where
        go acc [] = acc
        go acc (x : xs)
            | x == h = go acc xs
            | otherwise =
                let new = [ p | p <- maybe [] cfgPreds (Map.lookup x cfg), Set.notMember p acc ]
                in go (foldr Set.insert acc new) (new ++ xs)

-- | Build a control flow graph for a function definition. This is the main
-- entry point for constructing a CFG from a Cimple AST.
buildCFG :: forall m c l a callCtx. (DataFlow m c l a callCtx, Pretty l, Ord l, Show l, IsString l) => c l -> C.Node (C.Lexeme l) -> a -> m (CFG l a)
buildCFG ctx cNode@(Fix (C.FunctionDefn _ (Fix (C.FunctionPrototype _ (C.L _ _ funcName) _)) _)) initialFacts = do
    let structuralCFG = CFGBuilder.buildCFG cNode

    let addFacts :: Int -> CFGBuilder.CFGNode l -> m (CFGNode l a)
        addFacts nodeId structuralNode = do
            facts <- if nodeId == 0 then return initialFacts else emptyFacts ctx
            return $ CFGNode
                    { cfgNodeId   = CFGBuilder.cfgNodeId structuralNode
                    , cfgPreds    = CFGBuilder.cfgPreds structuralNode
                    , cfgSuccs    = CFGBuilder.cfgSuccs structuralNode
                    , cfgStmts    = CFGBuilder.cfgStmts structuralNode
                    , cfgInFacts  = facts
                    , cfgOutFacts = facts
                    , cfgSteps    = []
                    }

    dfaCFG <- Map.traverseWithKey addFacts structuralCFG
    return $ dtrace ("\n--- CFG for " <> show funcName <> " ---\n" <> show (fmap (\n -> (cfgNodeId n, cfgPreds n, cfgSuccs n, map showNodePlain (cfgStmts n))) dfaCFG)) dfaCFG
buildCFG _ _ _ = return Map.empty

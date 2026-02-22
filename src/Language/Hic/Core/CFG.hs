{-# LANGUAGE FlexibleContexts      #-}
{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE KindSignatures        #-}
{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE MultiWayIf            #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE ScopedTypeVariables   #-}
{-# LANGUAGE TupleSections         #-}

-- | Control flow graph (CFG) construction for 'Language.Cimple.Ast'.
--
-- Builds the control-flow structure ('CFG' via 'buildCFG') without performing
-- any data flow analysis.
module Language.Hic.Core.CFG
    ( CFGNode (..)
    , CFG
    , buildCFG
    ) where

import           Control.Monad              (foldM)
import           Control.Monad.State.Strict (State, get, modify, put, runState)
import           Data.Bifunctor             (first)
import           Data.Fix                   (Fix (Fix), foldFix)
import qualified Data.List                  as List
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict            as Map
import           Data.Maybe                 (fromMaybe, isNothing)
import qualified Data.Set                   as Set
import           Data.String                (IsString (..))
import qualified Data.Text                  as T
import           Debug.Trace                (trace)
import qualified Language.Cimple            as C
import           Language.Cimple.Pretty     (showNodePlain)
import           Language.Hic.Core.AstUtils (getLexeme)
import           Language.Hic.Core.Types    (lookupOrError)
import           Prettyprinter              (Pretty (..))

debugging :: Bool
debugging = False

dtrace :: String -> a -> a
dtrace msg x = if debugging then trace msg x else x

-- | A basic block in the control flow graph, holding only structural
-- information.
data CFGNode l = CFGNode
    { cfgNodeId :: Int -- ^ Unique node ID.
    , cfgPreds  :: [Int] -- ^ Predecessor node IDs.
    , cfgSuccs  :: [Int] -- ^ Successor node IDs.
    , cfgStmts  :: [C.Node (C.Lexeme l)] -- ^ Statements in this basic block.
    }
    deriving (Show, Eq)

-- | Control flow graph mapping node IDs to 'CFGNode's.
type CFG l = Map Int (CFGNode l)

data BuilderState l = BuilderState
    { bsStmts      :: [C.Node (C.Lexeme l)]
    , bsCfg        :: CFG l
    , bsLabels     :: Map l Int
    , bsNextNodeId :: Int
    , bsExitNodeId :: Int
    , bsBreaks     :: [Int]
    , bsContinues  :: [Int]
    }

-- | Build a control flow graph from a Cimple function definition.
buildCFG :: (Pretty l, Ord l, Show l, IsString l) => C.Node (C.Lexeme l) -> CFG l
buildCFG (Fix (C.FunctionDefn _ (Fix (C.FunctionPrototype _ (C.L _ _ funcName) _)) body)) =
    buildCFG' funcName body
buildCFG _ = Map.empty

buildCFG' :: (Pretty l, Ord l, Show l, IsString l) => l -> C.Node (C.Lexeme l) -> CFG l
buildCFG' funcName (Fix (C.CompoundStmt stmts)) =
    let
        (labelMap, maxNodeId) = buildLabelMap stmts 1
        exitNodeId = maxNodeId + 2
        exitNode = CFGNode exitNodeId [] [] []
        labelNodes = Map.fromList $ map (\(_, nodeId) -> (nodeId, CFGNode nodeId [] [] [])) $ Map.toList labelMap
        initialCfg = Map.insert exitNodeId exitNode $ Map.union labelNodes $ Map.singleton 0 (CFGNode 0 [] [] [])
        initialState = BuilderState
            {
                bsStmts = []
            ,   bsCfg = initialCfg
            ,   bsLabels = labelMap
            ,   bsNextNodeId = exitNodeId + 1
            ,   bsExitNodeId = exitNodeId
            ,   bsBreaks = []
            ,   bsContinues = []
            }
        (lastNodeId, finalState) = runState (buildStmts stmts 0) initialState
        cfg = bsCfg finalState

        -- Connect the last node to the exit node if it's a fallthrough.
        lastNode = lookupOrError "buildCFG" cfg lastNodeId
        intermediateCfg = if null (cfgSuccs lastNode) && (cfgNodeId lastNode == 0 || not (null (cfgPreds lastNode))) && cfgNodeId lastNode /= bsExitNodeId finalState then
            Map.adjust (\n -> n { cfgSuccs = [bsExitNodeId finalState] }) lastNodeId $
            Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [lastNodeId] }) (bsExitNodeId finalState) cfg
        else
            cfg

        -- Prune unreachable nodes
        reachable = go (Set.singleton 0) [0]
          where
            go visited [] = visited
            go visited (curr:rest) =
                let
                    node = lookupOrError "buildCFG" intermediateCfg curr
                    newSuccs = filter (`Set.notMember` visited) (cfgSuccs node)
                in
                    go (Set.union visited (Set.fromList newSuccs)) (rest ++ newSuccs)

        finalCfg = Map.filterWithKey (\k _ -> k `Set.member` reachable) intermediateCfg
    in
        dtrace ("\n--- CFG for " <> show funcName <> " ---\n" <> show (fmap (\n -> (cfgNodeId n, cfgPreds n, cfgSuccs n, map showNodePlain (cfgStmts n))) finalCfg)) finalCfg
buildCFG' _ _ = Map.empty



-- | Synthetic assumption statement recording that a branch condition held
-- ('True') or failed ('False').
assumeOf :: IsString l => Bool -> C.Node (C.Lexeme l) -> C.Node (C.Lexeme l)
assumeOf truth cond = Fix (C.ExprStmt (Fix (C.FunctionCall (Fix (C.VarExpr (C.L pos cls name))) [cond])))
  where
    C.L pos cls _ = fromMaybe (C.L (C.AlexPn 0 0 0) C.IdVar "cond") (getLexeme cond)
    name = if truth then "__tokstyle_assume_true" else "__tokstyle_assume_false"

getCompoundStmts :: C.Node (C.Lexeme l) -> [C.Node (C.Lexeme l)]
getCompoundStmts (Fix (C.CompoundStmt stmts)) = stmts
getCompoundStmts stmt                         = [stmt]

buildLabelMap :: Ord t => [C.Node (C.Lexeme t)] -> Int -> (Map t Int, Int)
buildLabelMap stmts startId =
    List.foldl' go (Map.empty, startId) stmts
  where
    go (acc, nodeId) node =
        let (acc', nodeId') = (snd (foldFix alg node)) nodeId
        in (Map.union acc acc', nodeId')

    alg f = (Fix (fmap fst f), \start -> case f of
        C.Label (C.L _ _ label) (_, getInner) ->
            let (m, next) = getInner (start + 1)
            in (Map.insert label start m, next)
        C.IfStmt _ (_, getThen) mElse ->
            let (accThen, nextThen) = getThen (start + 1)
                (accElse, nextElse) = case mElse of
                    Just (_, getElse) -> getElse (nextThen + 1)
                    Nothing           -> (Map.empty, nextThen)
            in (Map.union accThen accElse, nextElse + 1)
        C.WhileStmt _ (_, getBody) ->
            let (acc', nextId') = getBody (start + 1)
            in (acc', nextId' + 1)
        C.ForStmt _ _ _ (_, getBody) ->
            let (acc', nextId') = getBody (start + 1)
            in (acc', nextId' + 1)
        C.DoWhileStmt (_, getBody) _ ->
            let (acc', nextId') = getBody (start + 1)
            in (acc', nextId' + 1)
        C.SwitchStmt _ cases ->
            let (acc', nextId') = List.foldl' (\(a, n) (_, getCase) ->
                    let (aC, nC) = getCase n in (Map.union a aC, nC))
                    (Map.empty, start + 1) cases
            in (acc', nextId' + length cases + 1)
        C.Case _ (_, getBody) -> getBody start
        C.Default (_, getBody) -> getBody start
        C.PreprocIf _ thens (_, getElse) ->
            let (accThen, nextThen) = foldList thens (start + 1)
                (accElse, nextElse) = getElse (nextThen + 1)
            in (Map.union accThen accElse, nextElse + 1)
        C.PreprocIfdef _ thens (_, getElse) ->
            let (accThen, nextThen) = foldList thens (start + 1)
                (accElse, nextElse) = getElse (nextThen + 1)
            in (Map.union accThen accElse, nextElse + 1)
        C.PreprocIfndef _ thens (_, getElse) ->
            let (accThen, nextThen) = foldList thens (start + 1)
                (accElse, nextElse) = getElse (nextThen + 1)
            in (Map.union accThen accElse, nextElse + 1)
        C.PreprocElif _ thens (_, getElse) ->
            let (accThen, nextThen) = foldList thens (start + 1)
                (accElse, nextElse) = getElse (nextThen + 1)
            in (Map.union accThen accElse, nextElse + 1)
        C.PreprocElse stmts' -> foldList stmts' start
        C.PreprocScopedDefine _ stmts' _ -> foldList stmts' start
        C.Group stmts' -> foldList stmts' start
        C.Commented _ (_, getInner) -> getInner start
        C.CompoundStmt stmts' -> foldList stmts' start
        _ -> (Map.empty, start))
      where
        foldList xs s = List.foldl' (\(a, n) (_, getStmt) ->
            let (aS, nS) = getStmt n in (Map.union a aS, nS))
            (Map.empty, s) xs

buildStmts :: (Pretty l, Ord l, Show l, IsString l) => [C.Node (C.Lexeme l)] -> Int -> State (BuilderState l) Int
buildStmts stmts currNodeId = foldM buildStmt currNodeId stmts

newDisconnectedNode :: State (BuilderState l) Int
newDisconnectedNode = do
    st <- get
    let newNodeId = bsNextNodeId st
    let newNode = CFGNode newNodeId [] [] []
    put $ st { bsCfg = Map.insert newNodeId newNode (bsCfg st), bsNextNodeId = newNodeId + 1 }
    return newNodeId

buildStmt :: forall l. (Pretty l, Ord l, Show l, IsString l) => Int -> C.Node (C.Lexeme l) -> State (BuilderState l) Int
buildStmt currNodeId stmt@(Fix s') = dtrace ("buildStmt processing: " <> T.unpack (showNodePlain stmt)) $ case s' of
    C.CompoundStmt stmts' -> buildStmts stmts' currNodeId
    C.Label (C.L _ _ label) innerStmt -> do
        st <- get
        let labelNodeId = fromMaybe (error $ "Label not found: " ++ show label) (Map.lookup label (bsLabels st))
        let currentNode = lookupOrError "buildStmt Label" (bsCfg st) currNodeId
        if (not (null (cfgPreds currentNode)) || currNodeId == 0) && null (cfgSuccs currentNode) then do
            let cfg' = Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ [labelNodeId] }) currNodeId (bsCfg st)
            let cfg'' = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) labelNodeId cfg'
            put $ st { bsCfg = cfg'' }
        else
            return ()
        buildStmt labelNodeId innerStmt
    C.Goto (C.L _ _ label) -> do
        st <- get
        let labelNodeId = fromMaybe (error $ "Label not found: " ++ show label) (Map.lookup label (bsLabels st))
        let updatedCfg = Map.adjust (\n -> n { cfgSuccs = [labelNodeId] }) currNodeId (bsCfg st)
        let cfgWithPred = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) labelNodeId updatedCfg
        put $ st { bsCfg = cfgWithPred }
        newDisconnectedNode
    C.IfStmt cond thenB mElseB -> do
        modify $ \st -> st { bsCfg = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [cond] }) currNodeId (bsCfg st) }
        st <- get
        let thenNodeId = bsNextNodeId st
        let assumeTrue = assumeOf True cond
        let assumeFalse = assumeOf False cond
        case mElseB of
            Just elseB -> do
                let elseNodeId = thenNodeId + 1
                let mergeNodeId = elseNodeId + 1
                let thenNode = CFGNode thenNodeId [currNodeId] [] [assumeTrue]
                let elseNode = CFGNode elseNodeId [currNodeId] [] [assumeFalse]
                let mergeNode = CFGNode mergeNodeId [] [] []
                let updatedCfg = Map.insert thenNodeId thenNode $ Map.insert elseNodeId elseNode $ Map.insert mergeNodeId mergeNode (bsCfg st)
                let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [thenNodeId, elseNodeId] }) currNodeId updatedCfg
                put $ st { bsCfg = cfgWithSuccs, bsNextNodeId = mergeNodeId + 1 }
                lastThenNodeId <- buildStmts (getCompoundStmts thenB) thenNodeId
                lastElseNodeId <- buildStmts (getCompoundStmts elseB) elseNodeId
                st' <- get
                let lastThenNode = lookupOrError "buildStmt IfStmt" (bsCfg st') lastThenNodeId
                let lastElseNode = lookupOrError "buildStmt IfStmt" (bsCfg st') lastElseNodeId
                let cfgWithThen = if null (cfgSuccs lastThenNode)
                                  then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastThenNodeId (bsCfg st')
                                  else bsCfg st'
                let cfgWithElse = if null (cfgSuccs lastElseNode)
                                  then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastElseNodeId cfgWithThen
                                  else cfgWithThen
                let predNodes = (if null (cfgSuccs lastThenNode) then [lastThenNodeId] else []) ++
                                (if null (cfgSuccs lastElseNode) then [lastElseNodeId] else [])
                let finalCfg = Map.adjust (\n -> n { cfgPreds = predNodes }) mergeNodeId cfgWithElse
                put $ st' { bsCfg = finalCfg }
                return mergeNodeId
            -- Give the false branch its own node so assumeFalse does not run
            -- on paths falling through from the then-branch to the merge node.
            Nothing -> do
                let elseNodeId = thenNodeId + 1
                let mergeNodeId = elseNodeId + 1
                let thenNode = CFGNode thenNodeId [currNodeId] [] [assumeTrue]
                let elseNode = CFGNode elseNodeId [currNodeId] [mergeNodeId] [assumeFalse]
                let mergeNode = CFGNode mergeNodeId [elseNodeId] [] []
                let updatedCfg = Map.insert thenNodeId thenNode $ Map.insert elseNodeId elseNode $ Map.insert mergeNodeId mergeNode (bsCfg st)
                let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [thenNodeId, elseNodeId] }) currNodeId updatedCfg
                put $ st { bsCfg = cfgWithSuccs, bsNextNodeId = mergeNodeId + 1 }
                lastThenNodeId <- buildStmts (getCompoundStmts thenB) thenNodeId
                st' <- get
                let lastThenNode = lookupOrError "buildStmt IfStmt" (bsCfg st') lastThenNodeId
                let finalCfg = if null (cfgSuccs lastThenNode)
                               then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastThenNodeId $ Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [lastThenNodeId] }) mergeNodeId (bsCfg st')
                               else bsCfg st'
                put $ st' { bsCfg = finalCfg }
                return mergeNodeId
    C.PreprocIf cond thenStmts elseAstNode -> do
        modify $ \st -> st { bsCfg = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [cond] }) currNodeId (bsCfg st) }
        st <- get
        let thenNodeId = bsNextNodeId st
        let assumeTrue = assumeOf True cond
        let assumeFalse = assumeOf False cond
        let elseNodeId = thenNodeId + 1
        let mergeNodeId = elseNodeId + 1
        let thenNode = CFGNode thenNodeId [currNodeId] [] [assumeTrue]
        let elseNode = CFGNode elseNodeId [currNodeId] [] [assumeFalse]
        let mergeNode = CFGNode mergeNodeId [] [] []
        let updatedCfg = Map.insert thenNodeId thenNode $ Map.insert elseNodeId elseNode $ Map.insert mergeNodeId mergeNode (bsCfg st)
        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [thenNodeId, elseNodeId] }) currNodeId updatedCfg
        put $ st { bsCfg = cfgWithSuccs, bsNextNodeId = mergeNodeId + 1 }
        lastThenNodeId <- buildStmts thenStmts thenNodeId
        lastElseNodeId <- buildStmts (getCompoundStmts elseAstNode) elseNodeId
        st' <- get
        let lastThenNode = lookupOrError "buildStmt PreprocIf" (bsCfg st') lastThenNodeId
        let lastElseNode = lookupOrError "buildStmt PreprocIf" (bsCfg st') lastElseNodeId
        let cfgWithThen = if null (cfgSuccs lastThenNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastThenNodeId (bsCfg st')
                          else bsCfg st'
        let cfgWithElse = if null (cfgSuccs lastElseNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastElseNodeId cfgWithThen
                          else cfgWithThen
        let predNodes = (if null (cfgSuccs lastThenNode) then [lastThenNodeId] else []) ++
                        (if null (cfgSuccs lastElseNode) then [lastElseNodeId] else [])
        let finalCfg = Map.adjust (\n -> n { cfgPreds = predNodes }) mergeNodeId cfgWithElse
        put $ st' { bsCfg = finalCfg }
        return mergeNodeId
    C.PreprocIfdef _ thenStmts elseAstNode -> do
        st <- get
        let thenNodeId = bsNextNodeId st
        let elseNodeId = thenNodeId + 1
        let mergeNodeId = elseNodeId + 1
        let thenNode = CFGNode thenNodeId [currNodeId] [] []
        let elseNode = CFGNode elseNodeId [currNodeId] [] []
        let mergeNode = CFGNode mergeNodeId [] [] []
        let updatedCfg = Map.insert thenNodeId thenNode $ Map.insert elseNodeId elseNode $ Map.insert mergeNodeId mergeNode (bsCfg st)
        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [thenNodeId, elseNodeId] }) currNodeId updatedCfg
        put $ st { bsCfg = cfgWithSuccs, bsNextNodeId = mergeNodeId + 1 }
        lastThenNodeId <- buildStmts thenStmts thenNodeId
        lastElseNodeId <- buildStmts (getCompoundStmts elseAstNode) elseNodeId
        st' <- get
        let lastThenNode = lookupOrError "buildStmt PreprocIfdef" (bsCfg st') lastThenNodeId
        let lastElseNode = lookupOrError "buildStmt PreprocIfdef" (bsCfg st') lastElseNodeId
        let cfgWithThen = if null (cfgSuccs lastThenNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastThenNodeId (bsCfg st')
                          else bsCfg st'
        let cfgWithElse = if null (cfgSuccs lastElseNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastElseNodeId cfgWithThen
                          else cfgWithThen
        let predNodes = (if null (cfgSuccs lastThenNode) then [lastThenNodeId] else []) ++
                        (if null (cfgSuccs lastElseNode) then [lastElseNodeId] else [])
        let finalCfg = Map.adjust (\n -> n { cfgPreds = predNodes }) mergeNodeId cfgWithElse
        put $ st' { bsCfg = finalCfg }
        return mergeNodeId
    C.PreprocIfndef _ thenStmts elseAstNode -> do
        st <- get
        let thenNodeId = bsNextNodeId st
        let elseNodeId = thenNodeId + 1
        let mergeNodeId = elseNodeId + 1
        let thenNode = CFGNode thenNodeId [currNodeId] [] []
        let elseNode = CFGNode elseNodeId [currNodeId] [] []
        let mergeNode = CFGNode mergeNodeId [] [] []
        let updatedCfg = Map.insert thenNodeId thenNode $ Map.insert elseNodeId elseNode $ Map.insert mergeNodeId mergeNode (bsCfg st)
        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [thenNodeId, elseNodeId] }) currNodeId updatedCfg
        put $ st { bsCfg = cfgWithSuccs, bsNextNodeId = mergeNodeId + 1 }
        lastThenNodeId <- buildStmts thenStmts thenNodeId
        lastElseNodeId <- buildStmts (getCompoundStmts elseAstNode) elseNodeId
        st' <- get
        let lastThenNode = lookupOrError "buildStmt PreprocIfndef" (bsCfg st') lastThenNodeId
        let lastElseNode = lookupOrError "buildStmt PreprocIfndef" (bsCfg st') lastElseNodeId
        let cfgWithThen = if null (cfgSuccs lastThenNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastThenNodeId (bsCfg st')
                          else bsCfg st'
        let cfgWithElse = if null (cfgSuccs lastElseNode)
                          then Map.adjust (\n -> n { cfgSuccs = [mergeNodeId] }) lastElseNodeId cfgWithThen
                          else cfgWithThen
        let predNodes = (if null (cfgSuccs lastThenNode) then [lastThenNodeId] else []) ++
                        (if null (cfgSuccs lastElseNode) then [lastElseNodeId] else [])
        let finalCfg = Map.adjust (\n -> n { cfgPreds = predNodes }) mergeNodeId cfgWithElse
        put $ st' { bsCfg = finalCfg }
        return mergeNodeId
    C.PreprocElse stmts' -> buildStmts stmts' currNodeId
    C.PreprocElif cond thenStmts elseAstNode ->
        buildStmt currNodeId (Fix (C.IfStmt cond (Fix (C.CompoundStmt thenStmts)) (Just elseAstNode)))
    C.WhileStmt cond body -> do
        st <- get
        let condNodeId = bsNextNodeId st
        let bodyNodeId = condNodeId + 1
        let loopExitNodeId = bodyNodeId + 1
        let afterNodeId = loopExitNodeId + 1

        let assumeTrue = assumeOf True cond
        let assumeFalse = assumeOf False cond

        -- Breaks jump to afterNodeId, bypassing loopExitNode's assumeFalse
        -- since the loop condition need not be false on exit via break.
        let condNode = CFGNode condNodeId [] [bodyNodeId, loopExitNodeId] [cond]
        let bodyNode = CFGNode bodyNodeId [condNodeId] [] [assumeTrue]
        let loopExitNode = CFGNode loopExitNodeId [condNodeId] [afterNodeId] [assumeFalse]
        let afterNode = CFGNode afterNodeId [loopExitNodeId] [] []

        let updatedCfg = Map.insert condNodeId condNode $ Map.insert bodyNodeId bodyNode $ Map.insert loopExitNodeId loopExitNode $ Map.insert afterNodeId afterNode (bsCfg st)
        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ [condNodeId] }) currNodeId updatedCfg
        let cfgWithPreds = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) condNodeId cfgWithSuccs

        put $ st { bsCfg = cfgWithPreds, bsNextNodeId = afterNodeId + 1, bsBreaks = afterNodeId : bsBreaks st, bsContinues = condNodeId : bsContinues st }

        lastBodyNodeId <- buildStmts (getCompoundStmts body) bodyNodeId

        st' <- get

        let lastBodyNode = lookupOrError "buildStmt WhileStmt" (bsCfg st') lastBodyNodeId
        let finalCfg = if null (cfgSuccs lastBodyNode) then
                         Map.adjust (\n -> n { cfgSuccs = [condNodeId] }) lastBodyNodeId $
                         Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [lastBodyNodeId] }) condNodeId (bsCfg st')
                       else
                         bsCfg st'
        put $ st' { bsCfg = finalCfg, bsBreaks = bsBreaks st, bsContinues = bsContinues st }
        return afterNodeId
    C.ForStmt init' cond inc body -> do
        initNodeId <- buildStmt currNodeId init'
        st <- get
        let condNodeId = bsNextNodeId st
        let bodyNodeId = condNodeId + 1
        let incNodeId = bodyNodeId + 1
        let exitNodeId' = incNodeId + 1
        let afterNodeId = exitNodeId' + 1

        -- The increment node is reached only by falling out of the body or
        -- via continue. Breaks jump to afterNodeId, bypassing the false-branch
        -- assumption in exitNode'.
        let condNode = CFGNode condNodeId [] [bodyNodeId, exitNodeId'] [cond]
        let bodyNode = CFGNode bodyNodeId [condNodeId] [] [assumeOf True cond]
        let incNode = CFGNode incNodeId [] [condNodeId] [inc]
        let exitNode' = CFGNode exitNodeId' [condNodeId] [afterNodeId] [assumeOf False cond]
        let afterNode = CFGNode afterNodeId [exitNodeId'] [] []

        let updatedCfg = Map.insert condNodeId condNode $
                         Map.insert bodyNodeId bodyNode $
                         Map.insert incNodeId incNode $
                         Map.insert exitNodeId' exitNode' $
                         Map.insert afterNodeId afterNode (bsCfg st)

        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ [condNodeId] }) initNodeId updatedCfg
        let cfgWithPreds = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [initNodeId, incNodeId] }) condNodeId cfgWithSuccs

        put $ st { bsCfg = cfgWithPreds, bsNextNodeId = afterNodeId + 1, bsBreaks = afterNodeId : bsBreaks st, bsContinues = incNodeId : bsContinues st }

        lastBodyNodeId <- buildStmts (getCompoundStmts body) bodyNodeId

        st' <- get
        let lastBodyNode = lookupOrError "buildStmt ForStmt" (bsCfg st') lastBodyNodeId
        let finalCfg = if null (cfgSuccs lastBodyNode) then
                         Map.adjust (\n -> n { cfgSuccs = [incNodeId] }) lastBodyNodeId $
                         Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [lastBodyNodeId] }) incNodeId (bsCfg st')
                       else
                         bsCfg st'

        put $ st' { bsCfg = finalCfg, bsBreaks = bsBreaks st, bsContinues = bsContinues st }
        return afterNodeId
    C.DoWhileStmt body cond -> do
        st <- get
        let bodyNodeId = bsNextNodeId st
        let condNodeId = bodyNodeId + 1
        let againNodeId = condNodeId + 1
        let exitNodeId' = againNodeId + 1
        let afterNodeId = exitNodeId' + 1

        -- Back-edges enter via againNode where the condition is true. Breaks
        -- jump to afterNodeId and skip exitNode assumeFalse.
        let bodyNode = CFGNode bodyNodeId [] [] []
        let condNode = CFGNode condNodeId [] [againNodeId, exitNodeId'] [cond]
        let againNode = CFGNode againNodeId [condNodeId] [bodyNodeId] [assumeOf True cond]
        let exitNode = CFGNode exitNodeId' [condNodeId] [afterNodeId] [assumeOf False cond]
        let afterNode = CFGNode afterNodeId [exitNodeId'] [] []

        let updatedCfg = Map.insert bodyNodeId bodyNode $ Map.insert condNodeId condNode $ Map.insert againNodeId againNode $ Map.insert exitNodeId' exitNode $ Map.insert afterNodeId afterNode (bsCfg st)
        let cfgWithSuccs = Map.adjust (\n -> n { cfgSuccs = [bodyNodeId] }) currNodeId updatedCfg
        let cfgWithPreds = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId, againNodeId] }) bodyNodeId cfgWithSuccs
        put $ st { bsCfg = cfgWithPreds, bsNextNodeId = afterNodeId + 1, bsBreaks = afterNodeId : bsBreaks st, bsContinues = condNodeId : bsContinues st }

        lastBodyNodeId <- buildStmts (getCompoundStmts body) bodyNodeId

        st' <- get
        let lastBodyNode = lookupOrError "buildStmt DoWhileStmt" (bsCfg st') lastBodyNodeId
        let finalCfg = if null (cfgSuccs lastBodyNode) then
                         Map.adjust (\n -> n { cfgSuccs = [condNodeId] }) lastBodyNodeId $
                         Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [lastBodyNodeId] }) condNodeId (bsCfg st')
                       else
                         bsCfg st'

        put $ st' { bsCfg = finalCfg, bsBreaks = bsBreaks st, bsContinues = bsContinues st }
        return afterNodeId
    C.SwitchStmt cond body -> do
        st <- get
        let switchExitNodeId = bsNextNodeId st
        let switchExitNode = CFGNode switchExitNodeId [] [] []
        let cfg' = Map.insert switchExitNodeId switchExitNode (bsCfg st)
        put $ st { bsCfg = cfg', bsNextNodeId = switchExitNodeId + 1, bsBreaks = switchExitNodeId : bsBreaks st }

        -- A case body may be a compound block, another case/default sharing
        -- the same body, or a single statement (e.g. break or return). A shared
        -- body has several labels.
        let labelled = \case
                Fix (C.Case caseCond stmt')    -> first (Just caseCond :) (labelled stmt')
                Fix (C.Default stmt')          -> first (Nothing :) (labelled stmt')
                Fix (C.CompoundStmt bodyStmts) -> ([], bodyStmts)
                stmt'                          -> ([], [stmt'])

        let caseBlocks = map labelled body

        (caseNodeIds, stmts') <- fmap unzip $ mapM (\(_, stmts) -> do
            st_b <- get
            let caseId = bsNextNodeId st_b
            let node = CFGNode caseId [] [] []
            put $ st_b { bsCfg = Map.insert caseId node (bsCfg st_b), bsNextNodeId = bsNextNodeId st_b + 1 }
            return (caseId, stmts)) caseBlocks

        -- Assumption that the switch condition matches none of the explicit
        -- case labels (used for the default branch, or the skip edge when no
        -- default is present).
        let labels = [ l | (ls, _) <- caseBlocks, Just l <- ls ]
            noLabel = case labels of
                [] -> []
                _  -> [assumeOf True (foldr1 (\a b -> Fix (C.BinaryExpr a C.BopAnd b)) [ Fix (C.BinaryExpr cond C.BopNe l) | l <- labels ])]

        -- Route the switch dispatch to each case through a head node asserting
        -- the label equality, so fallthrough from the preceding case does not
        -- falsely assume this case's label.
        headIds <- mapM (\(label, caseId) -> do
            st_h <- get
            let headId = bsNextNodeId st_h
                says = maybe noLabel (\l -> [assumeOf True (Fix (C.BinaryExpr cond C.BopEq l))]) label
                node = CFGNode headId [currNodeId] [caseId] says
                cfg_h = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [headId] }) caseId (Map.insert headId node (bsCfg st_h))
            put $ st_h { bsCfg = cfg_h, bsNextNodeId = headId + 1 }
            return headId) [ (label, caseId) | ((ls, _), caseId) <- zip caseBlocks caseNodeIds, label <- ls ]

        -- The switch node precedes each case's head node.
        st_c <- get
        let (C.L pos cls _) = fromMaybe (C.L (C.AlexPn 0 0 0) C.IdVar "cond") (getLexeme cond)
        let switchCond = Fix (C.ExprStmt (Fix (C.FunctionCall (Fix (C.VarExpr (C.L pos cls "__tokstyle_switch_cond"))) [cond])))
        let cfg_c' = Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ headIds, cfgStmts = cfgStmts n ++ [switchCond] }) currNodeId (bsCfg st_c)
        put $ st_c { bsCfg = cfg_c' }

        -- Process each case.
        let cases = zip caseNodeIds stmts'
        let casesWithFallthrough = zip cases (drop 1 (map (Just . fst) cases) ++ [Nothing])
        unbrokenEndNodes <- fmap concat $ mapM (\((caseNodeId, caseStmts), mNextCaseId) -> do
            endNodeId <- buildStmts caseStmts caseNodeId
            st_after <- get
            let endNode = lookupOrError "buildStmt SwitchStmt" (bsCfg st_after) endNodeId

            if null (cfgSuccs endNode) then
                case mNextCaseId of
                    Just nextId -> do
                        st_f <- get
                        let cfg_f' = Map.adjust (\n -> n { cfgSuccs = [nextId] }) endNodeId (bsCfg st_f)
                        let cfg_f'' = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [endNodeId] }) nextId cfg_f'
                        put $ st_f { bsCfg = cfg_f'' }
                        return []
                    Nothing -> return [endNodeId]
            else return []) casesWithFallthrough

        -- Connect unbroken ends to the exit node.
        st_d <- get
        let cfg_d' = List.foldl' (\c p -> Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ [switchExitNodeId] }) p c) (bsCfg st_d) unbrokenEndNodes
        let cfg_d'' = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ unbrokenEndNodes }) switchExitNodeId cfg_d'

        -- Without a default branch, add an edge bypassing all cases under the
        -- assumption that none of the case labels matched.
        let hasDefault = any (any isNothing . fst) caseBlocks
        let noneId = bsNextNodeId st_d
        let cfg_d''' = if hasDefault
                       then cfg_d''
                       else Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [noneId] }) switchExitNodeId
                            (Map.adjust (\n -> n { cfgSuccs = cfgSuccs n ++ [noneId] }) currNodeId
                             (Map.insert noneId (CFGNode noneId [currNodeId] [switchExitNodeId] noLabel) cfg_d''))

        put $ st_d { bsCfg = cfg_d''', bsNextNodeId = if hasDefault then bsNextNodeId st_d else noneId + 1, bsBreaks = bsBreaks st, bsContinues = bsContinues st }
        return switchExitNodeId
    -- Process grouped statements produced by inference lowering (e.g. a
    -- lowered raise consisting of an assignment and a return) individually so
    -- control flow inside the group is preserved.
    C.Group stmts -> buildStmts stmts currNodeId
    C.Return _ -> do
        st <- get
        let cfgWithStmt = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        let updatedCfg = Map.adjust (\n -> n { cfgSuccs = [bsExitNodeId st] }) currNodeId cfgWithStmt
        let cfgWithPred = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) (bsExitNodeId st) updatedCfg
        put $ st { bsCfg = cfgWithPred }
        newDisconnectedNode
    C.Break -> do
        st <- get
        let target = case bsBreaks st of
                (t:_) -> t
                []    -> error "Break statement outside loop or switch"
        let cfgWithStmt = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        let updatedCfg = Map.adjust (\n -> n { cfgSuccs = [target] }) currNodeId cfgWithStmt
        let cfgWithPred = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) target updatedCfg
        put $ st { bsCfg = cfgWithPred }
        newDisconnectedNode
    C.Continue -> do
        st <- get
        let target = case bsContinues st of
                (t:_) -> t
                []    -> error "Continue statement outside loop"
        let cfgWithStmt = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        let updatedCfg = Map.adjust (\n -> n { cfgSuccs = [target] }) currNodeId cfgWithStmt
        let cfgWithPred = Map.adjust (\n -> n { cfgPreds = cfgPreds n ++ [currNodeId] }) target updatedCfg
        put $ st { bsCfg = cfgWithPred }
        newDisconnectedNode
    C.PreprocDefineMacro {} -> do
        st <- get
        let updatedCfg = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        put $ st { bsCfg = updatedCfg }
        return currNodeId
    C.PreprocUndef {} -> do
        st <- get
        let updatedCfg = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        put $ st { bsCfg = updatedCfg }
        return currNodeId
    C.PreprocScopedDefine def stmts' undef -> do
        currNodeId' <- buildStmt currNodeId def
        currNodeId'' <- buildStmts stmts' currNodeId'
        buildStmt currNodeId'' undef
    _ -> do
        st <- get
        let updatedCfg = Map.adjust (\n -> n { cfgStmts = cfgStmts n ++ [stmt] }) currNodeId (bsCfg st)
        put $ st { bsCfg = updatedCfg }
        return currNodeId

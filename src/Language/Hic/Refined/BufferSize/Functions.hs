{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}
{-# LANGUAGE TupleSections     #-}
-- SpecConstr makes 14 MB of code from 'functionsIn', which takes minutes.
{-# OPTIONS_GHC -fno-spec-constr #-}

-- | Prepare the functions of a program for the buffer size check.
module Language.Hic.Refined.BufferSize.Functions
    ( functionsOf
    , functionsIn
    , withSummaries
    , assignedVars
    , structPointee
    , freshObjects
    , holdingParams
    , World (..)
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard)
import           Control.Monad.Identity                   (runIdentity)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.Function                            ((&))
import           Data.List                                (elemIndex,
                                                           isSuffixOf, nub,
                                                           tails)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isJust, isNothing,
                                                           listToMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text.Read                           as TR
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Core.DataFlow               (buildCFG)
import           Language.Hic.Refined.BufferSize.Checks
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Declared
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Escape
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Flow
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Effects             (Summaries,
                                                           callEffects,
                                                           everyTargetOf,
                                                           footprint, mayChange,
                                                           storeAt, targetsOf)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries

pathIndex :: Set.Set Text -> Map Text PathInfo -> [Pair] -> PathIndex
pathIndex escaped paths pairs = PathIndex
    { ixWith = Map.fromListWith (++) [ (v, [n]) | (n, info) <- named, v <- nub (pathVars (piPath info)) ]
    , ixByRoot = Map.fromListWith (++) [ (pathRoot (piPath info), [(n, piPath info)]) | (n, info) <- named ]
    , ixPairsOf = Map.fromListWith (++) [ (n, [pr]) | pr <- pairs, n <- prBuffer pr : prLength pr : toList (prCount pr) ++ toList (prOffset pr) ++ toList (prStride pr) ]
    , ixEscaped = [ n | (n, info) <- named, pathRoot (piPath info) `Set.member` escaped ]
    }
  where
    named = Map.toList paths

-- | Origins of the arrays with a fixed size and of the memory with a known size
-- that a function allocates.
exactOrigins :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Set.Set Text
exactOrigins env types body = Set.fromList $
    [ arrayOrigin v | (v, t) <- Map.toList types, fixed t ]
    ++ [ newOrigin v e | Fix node <- subnodes body, Just (v, e) <- [given node], fresh (uncast e) || maybe False fixed (typeOfExpr env types e) ]
  where
    given = \case
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)       -> Just (v, e)
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq e            -> Just (v, e)
        _                                                         -> Nothing
    fixed t = case ctDims (resolveType env t) of
        Range (Just n) (Just n') : _ -> n == n'
        _                            -> False
    fresh = \case
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)
            | Map.notMember f types, Just positions <- Map.lookup f (envAllocSizes env) -> case [ a | (i, a) <- zip [1 ..] args, i `elem` positions ] of
                [_, Fix SizeofType{}] -> True
                [bytes] | Range (Just n) (Just n') <- envConstRange env bytes -> n == n'
                _ -> False
        _ -> False

-- | Find local pointer variables that only ever point to elements of a single
-- struct field's array ('fcHeldIn'), mapping each variable to that field name.
-- Excludes variables that are address-taken, incremented, decremented, or
-- compound-assigned.
heldLocals :: C.Node (Lexeme Text) -> Map Text Text
heldLocals body = Map.mapMaybe one (Map.fromListWith (++) given) `Map.withoutKeys` addressed
  where
    given =
        [ (v, [holder x])
        | Fix n <- subnodes body
        , (v, x) <- case n of
            VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just x) -> [(v, x)]
            AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq x      -> [(v, x)]
            _                                                   -> []
        ]
    addressed = Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
        <> Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr] ]
        <> Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) o _) <- subnodes body, o /= C.AopEq ]
    one hs = case nub hs of
        [Just g] -> Just g
        _        -> Nothing
    holder x = case unParen x of
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess a _))) -> case unParen a of
            Fix (PointerAccess _ (L _ _ g)) -> Just g
            Fix (MemberAccess _ (L _ _ g))  -> Just g
            _                               -> Nothing
        _ -> Nothing

-- | Find immutable, non-escaped local pointer variables (declared once) that
-- always alias a single memory path, either via @&path@ or via a call
-- returning a place address ('envReturnsPlace'), where nothing modifies the
-- path's variables. Nothing may use the variable any more after a pointer on
-- the way to the place changes ('staysAt').
aliasesIn :: FunctionCtx Text -> C.Node (Lexeme Text) -> Map Text Path
aliasesIn ctx body = Map.map (toEnd steady) steady
  where
    env = fcEnv ctx
    escaped = fcEscaped ctx
    params = fcParams ctx
    -- An alias can point into the target of another one. The other one is
    -- declared before it, so this ends.
    toEnd aliases place = let place' = throughAlias aliases place in if place' == place then place else toEnd aliases place'
    steady = Map.filterWithKey (\v place -> staysAt ctx body v (toEnd direct place)) direct
    direct = Map.fromList $
        -- Immutable local initialised directly with @&place@.
        [ (v, place)
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopAddress e)))) <- bodyNodes
        , Just place <- [pathOf e]
        , not (null (pathSteps place))
        , v `notElem` pathVars place
        , all fixed [v, pathRoot place]
        , all (fixedFor v) (pathVars place)
        , Set.notMember v params
        , Map.lookup v decls == Just 1
        ] ++
        [ (v, Path r steps')
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)))) <- bodyNodes
        , Just (ParamPlace k steps) <- [Map.lookup f (envReturnsPlace env)]
        , Fix (VarExpr (L _ _ r)) <- take 1 (drop k args)
        , all fixed [v, r]
        , Set.notMember v params
        , Map.lookup v decls == Just 1
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | fixedFor v i -> Just i
                                           _                                   -> Nothing) steps]
        ]
    bodyNodes = subnodes body
    decls = Map.fromListWith (+) [ (w, 1 :: Int) | Fix (VarDecl _ (L _ _ w) _) <- bodyNodes ]
    assigned = assignedVars body
    fixed x = Set.notMember x assigned && Set.notMember x escaped
    -- The index can still change outside the block that declares @v@, because
    -- @v@ is gone by then. The counter of the loop around it does that.
    fixedFor v x = fixed x || Set.notMember x escaped && maybe False (Set.notMember x) (Map.lookup v assignedBeside)
    assignedBeside = Map.fromList
        [ (v, assignedVars block)
        | block@(Fix (CompoundStmt ss)) <- bodyNodes
        , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _) <- ss
        ]

-- | Uses of an alias and of the pointers on the way to the aliased place in a
-- part of a function.
data AliasUse = AliasUse
    { auReads   :: Bool
    , auChanges :: Bool
      -- ^ Whether one of the pointers may have changed afterwards.
    , auStale   :: Bool
      -- ^ Whether it reads the alias after such a change.
    , auLeaves  :: Bool
      -- ^ Whether it always leaves the block that declares the alias.
    }

-- | Check whether the alias @v@ still points to @place@ wherever it's read. In
-- @f = &s->sub->in; s->sub = other;@, @f@ isn't @&s->sub->in@ any more.
staysAt :: FunctionCtx Text -> C.Node (Lexeme Text) -> Text -> Path -> Bool
staysAt ctx body v place = null pointers || maybe False (not . stale . List.foldl' next idle . map (go False False)) scope
  where
    env = fcEnv ctx
    sm = fcSummaries ctx
    pointers = pointersOn ctx place
    feet = map (footprint env (fcTypes ctx) (reachedVar ctx)) pointers
    -- Statements after the declaration in the same block.
    scope = listToMaybe
        [ rest
        | Fix (CompoundStmt ss) <- subnodes body
        , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) _) : rest <- tails ss
        , w == v
        ]
    jumps = or [ True | Fix (Goto _) <- subnodes body ]
    stale u = auStale u || jumps && auReads u && auChanges u

    idle = AliasUse False False False False
    changing c = idle { auChanges = c }
    next a b
        | auLeaves a = a
        | otherwise = AliasUse (auReads a || auReads b) (auChanges a || auChanges b) (auStale a || auStale b || auChanges a && auReads b) (auLeaves b)
    -- C doesn't say which of the two runs first.
    unordered a b = let u = next a b in u { auStale = auStale u || auReads a && auChanges b }
    oneOf a b = AliasUse (auReads a || auReads b) (after a || after b) (auStale a || auStale b) (auLeaves a && auLeaves b)
    after u = auChanges u && not (auLeaves u)
    repeated u = u { auChanges = after u, auStale = auStale u || auReads u && after u, auLeaves = False }

    -- @break@ and @continue@ only leave the block if the loop is around it.
    go breaks loops (Fix node) = case node of
        VarExpr (L _ _ w)                -> idle { auReads = w == v }
        SizeofExpr _                     -> idle
        FunctionCall f args              -> List.foldl' unordered (walk f) (map walk args) `next` changing (not (isAssume f) && any (mayChange sm (callEffects sm (fcTypes ctx) (reachedVar ctx) (const Nothing) f args)) feet)
        AssignExpr lhs _ rhs             -> (walk lhs `unordered` walk rhs) `next` changing (stores lhs)
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> walk x `next` changing (stores x)
        BinaryExpr a op b | op `elem` [C.BopAnd, C.BopOr] -> walk a `next` oneOf idle (walk b)
        TernaryExpr c a b                -> walk c `next` oneOf (walk a) (walk b)
        IfStmt c a mb                    -> walk c `next` oneOf (walk a) (maybe idle walk mb)
        ForStmt i c n b                  -> walk i `next` repeated (inLoop c `next` inLoop b `next` inLoop n)
        WhileStmt c b                    -> repeated (inLoop c `next` inLoop b)
        DoWhileStmt b c                  -> repeated (inLoop b `next` inLoop c)
        SwitchStmt c cases               -> List.foldl' next (walk c) (map (oneOf idle . go True loops) cases)
        CompoundStmt ss                  -> List.foldl' next idle (map walk ss)
        Group ss                         -> List.foldl' next idle (map walk ss)
        Return me                        -> (maybe idle walk me) { auLeaves = True }
        Break                            -> idle { auLeaves = not breaks }
        Continue                         -> idle { auLeaves = not loops }
        _                                -> List.foldl' unordered idle (map walk (toList node))
      where
        walk = go breaks loops
        inLoop = go True True
    stores lhs = case unFix (unParen lhs) of
        VarExpr _ -> False
        _         -> case (storeAt sm (fcTypes ctx) (reachedVar ctx) lhs, pathOf lhs) of
            (_, Just p) | any (`isPartOf` p) pointers -> True
            (Just eff, _)                             -> any (mayChange sm eff) feet
            (Nothing, p)                              -> not (maybe False (inOwnMemory ctx) p)

-- | Get the pointers in memory on the way to a path. This doesn't include the
-- first variable.
pointersOn :: FunctionCtx Text -> Path -> [Path]
pointersOn ctx (Path root steps) =
    [ Path root (take k steps)
    | (k, step, t) <- zip3 [0 ..] steps types
    , k > 0
    , case step of { Field _ -> False; _ -> True }
    , maybe True (null . ctDims) t
    ]
  where
    env = fcEnv ctx
    types = scanl (\t step -> resolveType env <$> (t >>= through step)) (resolveType env <$> Map.lookup root (fcTypes ctx)) steps
    through step t = case step of
        Field f -> Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
        _       -> Just (elementOf t)

-- | Strip outer parentheses and casts from an expression.
uncast :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
uncast = snd . uncastWith

-- | Return 'True' if an AST node assigns, increments, decrements, or addresses
-- @v@.
changesVar :: Text -> NodeF (Lexeme Text) (C.Node (Lexeme Text)) -> Bool
changesVar v = \case
    AssignExpr (Fix (VarExpr (L _ _ v'))) _ _ -> v' == v
    UnaryExpr o (Fix (VarExpr (L _ _ v'))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> v' == v
    _ -> False

-- | Find non-escaped 1D local integer arrays that only read or assign elements
-- with @=@ (never address-taken, incremented/decremented, or compound-assigned)
-- without cyclic element-to-element dependencies (avoiding widening).
-- Uninitialised arrays and VLAs start without a summary range until the first
-- store (reads follow writes).
elementsIn :: Env -> Set.Set Text -> C.Node (Lexeme Text) -> Set.Set Text
elementsIn env escaped body = Set.filter (\a -> Set.notMember a (reach (Set.toList (deps a)) Set.empty)) candidates
  where
    nodes = subnodes body
    declared =
        [ a
        | Fix node <- nodes
        , (ty, a) <- case node of
            VarDeclStmt (Fix (VarDecl ty (L _ _ a) [_])) (Just (Fix InitialiserList{})) -> [(ty, a)]
            VarDeclStmt (Fix (VarDecl ty (L _ _ a) [_])) Nothing                       -> [(ty, a)]
            VLA ty (L _ _ a) _                                                        -> [(ty, a)]
            _                                                                         -> []
        , isJust (integerType env (resolveType env (typeOfDecl ty)))
        , Set.notMember a escaped ]
    count p = length (filter p nodes)
    plain a = count (\case Fix (VarExpr (L _ _ v)) -> v == a; _ -> False)
        == count (\case Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _) -> v == a; _ -> False)
        && count (\case Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _)) op _) -> v == a && op /= C.AopEq; _ -> False) == 0
        && count (\case Fix (UnaryExpr o (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _))) -> v == a && o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]; _ -> False) == 0
        && length ([ () | Fix (VarDecl _ (L _ _ v) _) <- nodes, v == a ] ++ [ () | Fix (VLA _ (L _ _ v) _) <- nodes, v == a ]) == 1
    candidates = Set.fromList (filter plain declared)
    deps a = Set.fromList
        [ b
        | Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ v))) _)) C.AopEq rhs) <- nodes, v == a
        , Fix (ArrayAccess (Fix (VarExpr (L _ _ b))) _) <- subnodes rhs, Set.member b candidates ]
    reach [] seen = seen
    reach (b : bs) seen
        | Set.member b seen = reach bs seen
        | otherwise = reach (Set.toList (deps b) ++ bs) (Set.insert b seen)

-- | Find arrays that get values calculated from their own elements by way of
-- other variables. In a loop, the range of their elements can grow every time.
cyclicElements :: Set.Set Text -> C.Node (Lexeme Text) -> Set.Set Text
cyclicElements arrays body
    | Set.null arrays = Set.empty
    | otherwise = Set.filter (\a -> Set.member a (closeOver from (Set.fromList (from a)))) arrays
  where
    from v = Map.findWithDefault [] v given
    given = Map.fromListWith (++) $
        [ (v, names rhs) | Fix (AssignExpr lhs _ rhs) <- subnodes body, v <- stored lhs ]
        ++ [ (v, names ini) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just ini)) <- subnodes body ]
    names e = nubOrd [ v | Fix (VarExpr (L _ _ v)) <- subnodes e ]
    stored lhs = case unFix lhs of
        ArrayAccess a _   -> stored a
        ParenExpr x       -> stored x
        MemberAccess x _  -> stored x
        PointerAccess x _ -> stored x
        _                 -> names lhs

-- | Variables compared against a literal constant using @==@ or @!=@.
comparedWithConstants :: C.Node (Lexeme Text) -> Set.Set Text
comparedWithConstants body = Set.fromList
    [ v
    | Fix (BinaryExpr a op b) <- subnodes body
    , op `elem` [C.BopEq, C.BopNe]
    , (Fix (VarExpr (L _ _ v)), Fix LiteralExpr{}) <- [(a, b), (b, a)]
    ]

functionsOf :: Env -> Summaries -> World -> (Set.Set Text, Map FilePath (Set.Set Text)) -> Set.Set Text -> Set.Set Text -> FilePath -> C.Node (Lexeme Text) -> [Function]
functionsOf env summaries world asValues called through = functionsIn env summaries world asValues called through []

-- | Extract 'Function' descriptors under surrounding @#ifdef@/@#ifndef@ guards.
functionsIn :: Env -> Summaries -> World -> (Set.Set Text, Map FilePath (Set.Set Text)) -> Set.Set Text -> Set.Set Text -> [(Text, Bool)] -> FilePath -> C.Node (Lexeme Text) -> [Function]
functionsIn env summaries world asValues called through build file n@(Fix node) = case node of
    PreprocIfdef (L _ _ x) thens e  -> concatMap (under ((x, True) : build)) thens ++ under ((x, False) : build) e
    PreprocIfndef (L _ _ x) thens e -> concatMap (under ((x, False) : build)) thens ++ under ((x, True) : build) e
    FunctionDefn scope proto body -> case unFix proto of
        FunctionPrototype _ nameLexeme@(L _ _ name) params ->
            let own = [ x | Just x <- map (declType env) params ]
                -- Combine declared prototype metadata (types, paired lengths)
                -- with parameter names from the definition.
                declared = maybe [] sigParams (Map.lookup name (envFunctions env))
                params' = [ (pname, maybe ty paramType d, d >>= paramLength >>= nameAt)
                          | ((pname, ty), d) <- zip own (declared ++ repeat Nothing) ]
                nameAt i = fst <$> lookup i (zip [0 ..] own)
                locals = Map.fromList (localsOf env (Map.fromList own <> envGlobals env) body)
                types = Map.unions [locals, Map.fromList [ (p, ty) | (p, ty, _) <- params' ], envGlobals env]
                own' = Set.fromList (Map.keys locals ++ [ p | (p, _, _) <- params' ])
                isPointer v = maybe False ((\t -> ctPointers t > 0 && null (ctDims t)) . resolveType env) (Map.lookup v types)
                -- Only local arrays count here; array parameters decay to
                -- pointers.
                isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v locals)
                escaped = addressesKept env types isPointer isArray (envKeeps env) (throughWith env (everyTargetOf summaries) types) body <> (envMutable env `Set.difference` own')
                outs = [ (pname, out) | ((pname, _), Just d) <- zip own declared, Just out <- [paramOutLength d >>= nameAt] ]
                ctx0 = FunctionCtx
                    { fcEnv = env
                    , fcTypes = types
                    , fcParams = Set.fromList [ p | (p, _, _) <- params' ]
                    , fcName = name
                    , fcArgs = [ p | (p, _, _) <- params' ]
                    , fcEscaped = escaped
                    , fcPaths = Map.empty
                    , fcPairs = []
                    , fcLoc = Just nameLexeme
                    , fcIndex = pathIndex escaped Map.empty []
                    , fcIntBounds = Map.empty
                    , fcSummaries = summaries
                    , fcAliases = Map.empty
                    , fcHeldIn = heldLocals body
                    , fcCompared = comparedWithConstants body
                    , fcElements = Set.empty
                    , fcCyclic = Set.empty
                    , fcHolds = Set.empty
                    , fcEachSizes = Map.empty
                    , fcDivisions = []
                    , fcPictures = []
                    , fcFresh = Map.empty
                    , fcBuild = build
                    , fcRooms = rooms
                    , fcTrailed = Map.fromList
                        [ (p, (field, v))
                        | (p, d, ini) <- settledVars
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ callee))) args) <- [uncast ini]
                        , Just positions <- [Map.lookup callee (envAllocSizes env)]
                        , [Fix (VarExpr (L _ _ v))] <- [[ unParen a | (i, a) <- zip [1 ..] args, i `elem` positions, not (isOne a) ]]
                        , Just (st, field, _, _) <- [Map.lookup v rooms]
                        , Just t <- [resolveType env . snd <$> declType env d]
                        , ctPointers t == 1, ctName t == st
                        ]
                    , fcExact = exactOrigins env types body
                    , fcNonnull = Set.empty
                    , fcSlots = Map.empty
                    , fcCallVars = Map.fromList
                        [ (v, (f, args, casts))
                        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                        , let (casts, inner) = uncastWith ini
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- [inner]
                        , Map.lookup v bodyDecls == Just 1
                        , Set.notMember v changed
                        ]
                    , fcCallTests = Map.fromList
                        [ (pos, (v, f, args, casts))
                        | Fix (CompoundStmt ss) <- bodyNodes
                        , (Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)), Fix (IfStmt cond _ _)) <- zip ss (drop 1 ss)
                        , let (casts, inner) = uncastWith ini
                        , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- [inner]
                        , null [ () | w <- v : [ a | Fix (VarExpr (L _ _ a)) <- concatMap subnodes args ], Fix nd <- concatMap subnodes (cond : args), changesVar w nd ]
                        , Just (L pos _ _) <- [getLexeme cond]
                        ]
                    , fcParamCopies = Map.empty
                    , fcDeclared = Map.fromList
                        [ (p, size)
                        | (k, poly) <- maybe [] Map.toList (Map.lookup name (envDeclared env))
                        , Just p <- [nameAt k], Set.notMember p changed
                        , Just size <- [polySubst (\j -> either (const Nothing) (\(i, _) -> polyVar <$> nameAt (i :: Int)) (TR.decimal j)) poly]
                        , all (\v -> Set.notMember v changed && maybe False (isJust . integerType env) (Map.lookup v types)) (polyVars size)
                        ]
                    , fcSteady = Set.fromList [ p | (p, _, _) <- params', Set.notMember p changed, Set.notMember p escaped ]
                    , fcSettled = Map.fromList [ (v, ini) | (v, _, ini) <- settledVars ]
                    , fcSentinels = sentinelsIn bodyNodes
                    }
                    & (\c -> c { fcAliases = aliasesIn c body })
                    & \c -> c { fcFresh = Map.fromList [ (v, st) | (v, st, _) <- freshObjects c body ]
                               , fcNonnull = Set.fromList [ pname | ((pname, _), Just d) <- zip own declared, paramNonnull d, Set.notMember pname changed ]
                               , fcElements = elementsIn env escaped body
                               , fcCyclic = cyclicElements (elementsIn env escaped body) body
                               , fcHolds = holdingParams env own body
                               , fcEachSizes = eachSizesIn env (fcTypes c) body
                               , fcSlots = Map.fromList
                                    [ (v, ix)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                                    , Set.notMember v changed
                                    , Map.lookup v bodyDecls == Just 1
                                    , Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess t ix))) <- [unParen ini]
                                    , case unFix (unParen t) of
                                        PointerAccess{} -> True
                                        MemberAccess{}  -> True
                                        _               -> False ]
                               , fcDivisions = nub [ d | d@(Fix (BinaryExpr _ C.BopDiv _)) <- bodyNodes ]
                               , fcParamCopies = Map.fromList
                                    [ (p, v)
                                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- leading body
                                    , Fix (VarExpr (L _ _ p)) <- [stripped ini]
                                    , p `elem` [ q | (q, _, _) <- params' ]
                                    , all isPointer [v, p]
                                    , all (`Set.notMember` changed) [v, p]
                                    , all (`Set.notMember` escaped) [v, p]
                                    , Map.lookup v bodyDecls == Just 1 ] }
                bodyNodes = subnodes body
                bodyDecls = Map.fromListWith (+) [ (w, 1 :: Int) | Fix (VarDecl _ (L _ _ w) _) <- bodyNodes ]
                settledVars =
                    [ (v, d, ini)
                    | Fix (VarDeclStmt d@(Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes
                    , Map.lookup v bodyDecls == Just 1
                    , Set.notMember v changed
                    ]
                rooms = Map.fromList [ (v, room) | (v, _, ini) <- settledVars, Just room <- [roomFor env ini] ]
                (paths, pairs) = placesOf ctx0 own' outs body
                -- Leading variable declarations before the first statement or
                -- call.
                leading b = case unFix b of
                    CompoundStmt ss -> takeWhile (\st -> isDecl st && null [ () | Fix FunctionCall{} <- subnodes st ]) ss
                    _               -> []
                isDecl st = case unFix st of
                    VarDeclStmt{} -> True
                    _             -> False
                sentinelsIn bNodes = Map.mapMaybe id $ Map.fromListWith (\x y -> if x == y then x else Nothing)
                    [ (newOrigin a d, Just (toInteger k))
                    | Fix (VarDeclStmt d@(Fix (VarDecl ty (L _ _ a) [_])) (Just (Fix (InitialiserList xs)))) <- bNodes
                    , constElement ty
                    , Set.notMember a writtenArrs
                    , Just k <- [elemIndex True (map isNullptr xs)]
                    ]
                  where
                    constElement (Fix t) = case t of
                        TyConst _    -> True
                        TyNonnull x  -> constElement x
                        TyNullable x -> constElement x
                        _            -> False
                    writtenArrs = Set.fromList
                        [ a
                        | Fix e <- bNodes
                        , Just lhs <- [case e of
                                          AssignExpr x _ _ -> Just x
                                          UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> Just x
                                          _ -> Nothing]
                        , Just a <- [rootVar lhs]
                        ]
                    rootVar (Fix x) = case x of
                        ParenExpr y       -> rootVar y
                        ArrayAccess y _   -> rootVar y
                        VarExpr (L _ _ v) -> Just v
                        _                 -> Nothing
                intBounds = Map.mapMaybe (\mt -> mt >>= \t -> itCanHold <$> integerType env (resolveType env t))
                    (Map.map piType paths `Map.union` Map.map Just types)
                ctx = ctx0 { fcPaths = paths, fcPairs = pairs, fcIndex = pathIndex escaped paths pairs, fcIntBounds = intBounds }
                    & \c -> c { fcPictures = picturesIn c bodyNodes }
                -- For @qsort@ comparators, each @void *@ parameter points to
                -- an element of the sorted element size.
                compared fs = case Map.lookup name (envComparators env) of
                    Just k -> List.foldl' (\acc (p, _, _) -> setPointer p (arrayOrigin p) (linConstant 0) (elements k) acc) fs
                        [ x | x@(_, ty, _) <- take 2 params', resolveType env ty == CType "void" 1 [] ]
                    Nothing -> fs
                -- Take the sizes in comments that are linear, and those of byte
                -- buffers with a variable number of rows.
                sized fs = List.foldl' (\acc (p, size) -> maybe acc (\sz -> setPointer p (arrayOrigin p) (linConstant 0) sz acc) (declaredSize fs p size)) fs (Map.toList (fcDeclared ctx))
                declaredSize fs p (Poly ts)
                    | isJust (lookup p [ (q, len) | (q, _, Just len) <- params' ]) = Nothing
                    | Just l <- foldr (\(atoms, k) l -> linPlus <$> term atoms k <*> l) (Just (linConstant 0)) (Map.toList ts) = Just (Size l)
                    | [([Var a, Var b], 1)] <- Map.toList ts, all unsignedParam [a, b], maybe False (isByteType env . elementOf . resolveType env) (Map.lookup p types) =
                        Just (if rowOf p b && not (rowOf p a) then Strided b (linVar a) else Strided a (linVar b))
                    | otherwise = Nothing
                  where
                    term atoms k = case atoms of
                        []      -> Just (linConstant k)
                        [Var v] -> Just (linScale k (linVar v))
                        _       -> Nothing
                    unsignedParam v = maybe False (>= 0) (rLow (Map.findWithDefault unknownRange v (fInts fs)))
                -- Check whether an index into a buffer has a multiple of a variable.
                rowOf p v = or
                    [ True
                    | Fix (ArrayAccess a i) <- bodyNodes, Fix (VarExpr (L _ _ p')) <- [stripped a], p' == p
                    , Fix (BinaryExpr x C.BopMul y) <- subnodes i, Fix (VarExpr (L _ _ v')) <- map stripped [x, y], v' == v ]
                -- Assume all buffer/length pairs hold at entry (local pairs
                -- are re-established at declaration).
                stored = storedPlaces ctx body
                start = trust ctx (const True) pairs (sized (compared (List.foldl' (\fs (p, ty, mLen) -> paramFacts p ty mLen fs) noFacts params')))
                    & \fs -> List.foldl' (\acc (sym, r) -> setRange sym r acc) fs (sizeSymbols ctx body)
                    & \facts -> List.foldl' (\acc place -> setIntLin (entryVar place) (linVar place) acc) facts stored
                    -- Snapshot entry values of modified integer parameters.
                    & \placed -> List.foldl' (\acc p -> setIntLin (entryVar p) (linVar p) acc) placed
                        [ p | (p, ty, _) <- params', Set.member p changed, isJust (integerType env ty) ]
                    & divided ctx
                    & pictureFacts ctx
                changed = assignedVars body
                nullTested = Set.fromList
                    [ v
                    | Fix (IfStmt c _ _) <- bodyNodes
                    , BinaryExpr (Fix (VarExpr (L _ _ v))) C.BopEq r <- [unFix (unParen c)]
                    , isNullptr r
                    , Set.member v (fcParams ctx)
                    , Set.notMember v changed
                    ]
                skeletonCfg = runIdentity (buildCFG (Flow ctx) n Unreached)
                unchanged = Map.fromList [ (p, k) | (k, (p, _, _)) <- zip [0 ..] params', not (Set.member p changed), not (Set.member p changedCopies) ]
                -- The caller doesn't see what we do to our copy of a struct.
                changedCopies = changedInside env types body
                -- Static functions in @.c@ files are local to that file.
                inFile = scope == C.Static && ".c" `isSuffixOf` file
                usedAsValue = Set.member name (if inFile then Map.findWithDefault Set.empty file (snd asValues) else fst asValues)
                -- True when external code outside the analysed set cannot call
                -- this function.
                seenEverywhere = case world of
                    OpenWorld        -> scope == C.Static
                    ClosedExcept out -> scope == C.Static || not (Set.member name out)
                -- Functions used as values stay closed if they're only called
                -- through tracked pointers (in @through@).
                closed = seenEverywhere && (not usedAsValue || Set.member name through)
                direct = if usedAsValue then Set.member name through else Set.member name called
                stores = Map.fromList
                    [ (p, k)
                    | (p, k) <- Map.toList unchanged
                    , Just ty <- [Map.lookup p types]
                    , let t = resolveType env ty
                    , ctPointers t == 1 && null (ctDims t)
                    , isJust (integerType env t { ctPointers = 0 })
                    , onlyStoredTo p body
                    ]
                copies = Map.fromList
                    [ (v, k)
                    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ p))))))) <- bodyNodes
                    , Just k <- [Map.lookup p stores]
                    ]
                selfCalling = or
                    [ case f of
                        Fix (VarExpr (L _ _ g))
                            | g == name             -> True
                            | Map.notMember g types -> False
                        _ -> maybe False (\t -> name `elem` targetsOf summaries (ctName (resolveType env t))) (exprType ctx f)
                    | Fix (FunctionCall f _) <- bodyNodes
                    ]
            in [withSummaries env Function
                { fnFile = file
                , fnName = name
                , fnDefn = n
                , fnCtx = ctx
                , fnStart = start
                , fnInit = start
                , fnArgs = [ p | (p, _, _) <- params' ]
                , fnDirect = direct
                , fnClosed = closed
                , fnParams = unchanged
                , fnStores = stores
                , fnCopies = copies
                , fnSelfCalling = selfCalling
                , fnKey = name
                , fnCallees = Map.empty
                , fnSuperseded = False
                , fnCfg = skeletonCfg
                , fnStoredPlaces = stored
                , fnNullTested = nullTested
                }]
        _ -> []
    _ -> concatMap (under build) (toList node)
  where
    under b = functionsIn env summaries world asValues called through b file
    -- Initialise entry facts for a parameter: fixed array size, paired length
    -- parameter, symbolic pointer size, or integer type range.
    paramFacts p ty0 mLen fs = case (arrayElements ty, mLen) of
        (Just sz, _)      -> setPointer p (arrayOrigin p) (linConstant 0) sz fs
        (Nothing, Just len) -> setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar len)) fs
        -- Unsized pointer parameter: introduce a symbolic size >= 1.
        _ | ctPointers ty > 0 && null (ctDims ty) ->
            setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar (sizeName p))) (setRange (sizeName p) (Range (Just 1) Nothing) fs)
        -- An array parameter without a size may have no elements.
          | not (null (ctDims ty)) ->
            setPointer p (arrayOrigin p) (linConstant 0) (Size (linVar (sizeName p))) (setRange (sizeName p) (Range (Just 0) Nothing) fs)
        _ | Just t <- integerType env ty -> setRange p (itCanHold t) fs
        _ -> fs
      where
        ty = resolveType env ty0

-- | Discover all memory paths referenced in a function and construct their
-- buffer/length 'Pair's (from struct field pairs and paired out-parameters).
placesOf :: FunctionCtx Text -> Set.Set Text -> [(Text, Text)] -> C.Node (Lexeme Text) -> (Map Text PathInfo, [Pair])
placesOf ctx own outs body = (Map.fromList infos, nub (fieldPairs ++ outPairs))
  where
    env = fcEnv ctx
    bodyNodes = subnodes body
    named = [ (e, canonical ctx p) | e <- bodyNodes ++ givenPairs ++ calledPlaces ++ zeroedFields ++ tableCounts ++ startedPairs, Just p <- [pathOf e], isPlace p ]
    -- Track the pairs in a struct that starts with a non-zero initialiser
    -- list, which may not hold even if the function never names their fields.
    startedPairs =
        [ e
        | Fix (VarDeclStmt (Fix (VarDecl _ (L p _ v) [])) (Just ini@(Fix InitialiserList{}))) <- bodyNodes
        , not (zeroInitialiser ini)
        , Just t <- [resolveType env <$> Map.lookup v (fcTypes ctx)]
        , e <- lengthsIn Set.empty (Fix (VarExpr (L p C.IdVar v))) t
        ]
    lengthsIn seen e t
        | ctPointers t /= 0 || not (null (ctDims t)) || Set.member (ctName t) seen = []
        | otherwise = map (member . fpLength) (Map.findWithDefault [] (ctName t) (envPairs env)) ++ concat
            [ lengthsIn (Set.insert (ctName t) seen) (member f) (resolveType env ft)
            | (f, ft) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env)) ]
      where
        member f = Fix (MemberAccess e (L (C.AlexPn 0 0 0) C.IdVar f))
    -- Include lookup-table count fields whenever the indexed buffer's length
    -- is assigned, so shrinking is allowed when the table is empty.
    tableCounts =
        [ count
        | Fix (AssignExpr lhs _ _) <- bodyNodes
        , Just (l, tables) <- [tableField ctx lhs]
        , hi <- tables, hiLength hi == l
        , Just count <- [tableCount ctx lhs hi]
        ]
    -- Track paths referenced by callee summaries ('envCallPlaces') through
    -- argument variables.
    calledPlaces =
        [ e
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- bodyNodes
        , ParamPlace k steps <- Map.findWithDefault [] f (envCallPlaces env)
        , a@(Fix (VarExpr _)) <- take 1 (drop k args)
        , Just e <- [placeIn args a steps]
        ]
    placeIn args = go
      where
        lexeme = L (C.AlexPn 0 0 0) C.IdVar
        go acc = \case
            Deref : Field f : rest -> go (Fix (PointerAccess acc (lexeme f))) rest
            Field f : rest -> go (Fix (MemberAccess acc (lexeme f))) rest
            Deref : rest -> go (Fix (UnaryExpr C.UopDeref acc)) rest
            Index i True : rest
                | Just j <- parseParamIndex i
                , i'@(Fix (VarExpr _)) : _ <- drop j args -> go (Fix (ArrayAccess acc i')) rest
            Index i False : rest -> go (Fix (ArrayAccess acc (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger i))))) rest
            [] -> Just acc
            _ -> Nothing
    -- Integer fields of structs assigned a zero constant ('envZeroConsts').
    zeroedFields =
        [ Fix (MemberAccess lhs (L (C.AlexPn 0 0 0) C.IdVar f))
        | Fix (AssignExpr lhs C.AopEq (Fix (VarExpr (L _ _ c)))) <- bodyNodes
        , Set.member c (envZeroConsts env)
        , Just t <- [resolveType env <$> exprType ctx lhs]
        , ctPointers t == 0 && null (ctDims t)
        , (f, ft) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
        , isJust (integerType env (resolveType env ft))
        ]
    -- Track paired length and count fields of struct pointers passed to calls
    -- so callee summaries can refer to them.
    givenPairs =
        [ Fix (PointerAccess a (L (C.AlexPn 0 0 0) C.IdVar l))
        | Fix (FunctionCall _ args) <- bodyNodes
        , a@(Fix (VarExpr _)) <- args
        , Just t <- [resolveType env <$> exprType ctx a]
        , ctPointers t == 1 && null (ctDims t)
        , fp <- Map.findWithDefault [] (ctName t) (envPairs env)
        , l <- fpLength fp : toList (fpCount fp) ++ toList (fpOffset fp)
        ]
    isPlace p = case reverse (pathSteps p) of
        []               -> False
        Index _ True : _ -> False
        _                -> True
    info p ty out = (pathName p, PathInfo p (footprint env (fcTypes ctx) (reachedVar ctx) p) (resolveType env <$> ty) out)
    fieldPaths =
        [ ((info buf (Just bufType) out, info len (Just lenType) out, count, offset, bufType, lenType), (Just (s, l), (,) s <$> c, (,) s <$> o, each, spare))
        | (e, p) <- named
        , Just (s, f) <- [fieldKey ctx e]
        , (FieldPair x l c o stride, spare) <- map (, Nothing) (Map.findWithDefault [] s (envPairs env))
            ++ [ (FieldPair x l Nothing Nothing Nothing, Just Libraries.objectMost) | (x, l) <- Map.findWithDefault [] s (envObjects env) ]
        , f == x || f == l || Just f == c || Just f == o || Just f == stride
        -- Skip field pairs excluded by the current @#ifdef@ build guards.
        , not (any (\(m, on) -> lookup m (fcBuild ctx) == Just (not on)) (Map.findWithDefault [] (s, x) (envBuilds env)))
        , let out = outlives e
              swap g = p { pathSteps = init (pathSteps p) ++ [Field g] }
              (buf, len) = (swap x, swap l)
              fields = Map.findWithDefault Map.empty s (envStructs env)
        , Just bufType <- [resolveType env <$> Map.lookup x fields]
        , Just lenType <- [resolveType env <$> Map.lookup l fields]
        , count <- case c of
            Nothing -> [Nothing]
            Just h  -> [ Just (info (swap h) (Just (resolveType env t)) out) | t <- toList (Map.lookup h fields) ]
        , offset <- case o of
            Nothing -> [Nothing]
            Just h  -> [ Just (info (swap h) (Just (resolveType env t)) out) | t <- toList (Map.lookup h fields) ]
        , each <- case stride of
            Nothing -> [Nothing]
            Just h  -> [ Just (info (swap h) (Just (resolveType env t)) out) | t <- toList (Map.lookup h fields) ]
        ]
    outPaths =
        [ ((info buf (Just bufType) True, info len (Just lenType) True, Nothing, Nothing, bufType, lenType), (Nothing, Nothing, Nothing, Nothing, Nothing))
        | (b, l) <- outs
        , let buf = Path b [Deref]
              len = Path l [Deref]
        , Just bufType <- [deref . resolveType env <$> Map.lookup b (fcTypes ctx)]
        , Just lenType <- [deref . resolveType env <$> Map.lookup l (fcTypes ctx)]
        ]
    deref t = t { ctPointers = ctPointers t - 1 }
    infos = [ info p (exprType ctx e) (outlives e) | (e, p) <- named ]
        ++ concat [ b : l : toList c ++ toList o ++ toList g | ((b, l, c, o, _, _), (_, _, _, g, _)) <- fieldPaths ++ outPaths ]
    pair (((bn, b), (ln, _), c, o, bufType, lenType), (lenKey, countKey, offsetKey, stride, spare)) = Pair
        { prBuffer = bn
        , prLength = ln
        , prElements = case ctDims bufType of
            Range (Just n) _ : _ -> Just n
            _                    -> Nothing
        , prLengthType = integerType env lenType
        , prOutlives = piOutlives b
        , prCount = fst <$> c
        , prSpare = spare
        , prOffset = fst <$> o
        , prCountType = c >>= piType . snd >>= integerType env
        , prOffsetType = o >>= piType . snd >>= integerType env
        , prLengthKey = lenKey
        , prCountKey = countKey
        , prOffsetKey = offsetKey
        , prStride = fst <$> stride
        }
    fieldPairs = map pair fieldPaths
    outPairs = map pair outPaths
    -- True if the path accesses memory through a pointer or a global variable.
    outlives (Fix n) = case n of
        PointerAccess{}        -> True
        UnaryExpr C.UopDeref _ -> True
        MemberAccess b _       -> outlives b
        ParenExpr b            -> outlives b
        ArrayAccess b _        -> maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (resolveType env <$> exprType ctx b) || outlives b
        VarExpr (L _ _ v)      -> not (Set.member v own)
        _                      -> False

-- | Platform-dependent @sizeof@ symbols referenced in a function (directly or
-- via macro expansions), paired with their possible byte-size ranges.
sizeSymbols :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Text, Range)]
sizeSymbols ctx body = nub
    [ (sizeofName t, r)
    | n <- subnodes body ++ concatMap subnodes (formsIn Set.empty (namesIn body))
    , t0 <- case unFix n of
        SizeofType ty       -> [typeOfDecl ty]
        SizeofExpr x        -> maybe [] pure (exprType ctx x)
        CastExpr _ x        -> maybe [] (pure . elementOf) (exprType ctx x)
        FunctionCall _ args -> [ elementOf t | a <- args, Just t <- [exprType ctx a] ]
        _                   -> []
    , let t = (resolveType env t0) { ctDims = [] }
          r = typeBytes env t
    , isNothing (onlySize r)
    , isJust (rLow r)
    ]
  where
    env = fcEnv ctx
    onlySize (Range (Just lo) (Just hi)) | lo == hi = Just lo
    onlySize _                                      = Nothing
    -- Recursively expand referenced constant macro definitions
    -- ('envConstForms').
    formsIn _ [] = []
    formsIn seen (v : vs)
        | Set.member v seen = formsIn seen vs
        | Just e <- Map.lookup v (envConstForms env) = e : formsIn (Set.insert v seen) (namesIn e ++ vs)
        | otherwise = formsIn (Set.insert v seen) vs
    namesIn n = [ v | Fix m <- subnodes n, v <- case m of
                    VarExpr (L _ _ v)               -> [v]
                    LiteralExpr C.ConstId (L _ _ v) -> [v]
                    _                               -> [] ]

-- | Rebuild a function's entry 'Facts' using current interprocedural summaries
-- in 'Env'. Parameter requirements are assumed at entry (since callers are
-- checked against them); superseded or unreachable functions start as
-- 'Unreached'.
withSummaries :: Env -> Function -> Function
withSummaries env fn = fn
    { fnCtx = (fnCtx fn) { fcEnv = env }
    , fnInit = if fnSuperseded fn || Set.member (fnKey fn) (envUnreached env) then Unreached else List.foldl' (flip addIneq) (List.foldl' narrowTo (fnStart fn)
        ([ (p, r) | (k, p) <- zip [0 ..] (fnArgs fn), Just r <- [Map.lookup k requires, Map.lookup k given] ]
         ++ [ (place, Range Nothing (Just most))
            | (k, most) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envPointsAtMost env))
            , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
            , Just place <- [placeName (fnCtx fn) (Path p [Deref])] ]
         -- Constrain paired length and count fields by their global field
         -- ranges.
         ++ [ (n, everGiven ctx n key)
            | pr <- fcPairs ctx
            , (n, key) <- (prLength pr, prLengthKey pr) : [ (c, prCountKey pr) | c <- toList (prCount pr) ] ++ [ (o, prOffsetKey pr) | o <- toList (prOffset pr) ] ]))
        ([ linVar (sizeName p) `linMinus` substitute named need
         | (k, needs) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envNeeds env))
         , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
         , need <- needs ]
         ++ [ linVar (eachName p) `linMinus` substitute named need
            | (key, needs) <- Map.toList (Map.findWithDefault Map.empty (fnName fn) (envNeeds env))
            , Just k <- [eachAt key]
            , Just p <- [lookup k (zip [0 ..] (fnArgs fn))]
            , need <- needs ]
         ++ map (substitute named) (Map.findWithDefault [] (fnName fn) (envRelations env))
         ++ [ List.foldl' linPlus (linConstant (negate b)) terms
            | (g, b) <- Map.findWithDefault [] (fnKey fn) (envGivenSums env)
            , Just terms <- [traverse own (Map.toList g)] ])
    }
  where
    ctx = (fnCtx fn) { fcEnv = env }
    requires = Map.findWithDefault Map.empty (fnName fn) (envRequires env)
    given = Map.findWithDefault Map.empty (fnKey fn) (envGiven env)
    -- Instantiate a 'ParamPlace' term in this function's parameter names.
    own (ParamPlace k steps, n) = do
        p <- lookup k (zip [0 ..] (fnArgs fn))
        steps' <- argSteps (\j -> lookup j (zip [0 ..] (fnArgs fn))) steps
        linScale n . linVar <$> if null steps then Just p else throughCopy p steps' <|> placeName (fnCtx fn) (Path p steps')
    -- Resolve a dereferenced parameter path via the local alias
    -- ('fcParamCopies').
    throughCopy p steps = do
        Deref : _ <- Just steps
        v <- Map.lookup p (fcParamCopies (fnCtx fn))
        placeName (fnCtx fn) (Path v steps)
    named v = maybe (linVar v) linVar (parseParamIndex v >>= \k -> lookup k (zip [0 :: Int ..] (fnArgs fn)))
    narrowTo fs (p, r) = case fs of
        Unreached -> Unreached
        _         -> setRange p (intersectRange r (Map.findWithDefault unknownRange p (fInts fs))) fs

-- | Whether a pointer parameter @p@ is only used via standalone writes
-- @*p = rhs;@, reads @*p@, boolean tests @!p@, and @nullptr@ comparisons.
onlyStoredTo :: Text -> C.Node (Lexeme Text) -> Bool
onlyStoredTo p = go
  where
    go (Fix node) = case node of
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) | through lhs -> go rhs
        AssignExpr lhs _ _ | through lhs -> False
        UnaryExpr op x | op `elem` [C.UopIncr, C.UopDecr, C.UopAddress], through x -> False
        UnaryExpr C.UopDeref x | itself x -> True
        UnaryExpr C.UopNot x | itself x -> True
        BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe], itself a && isNull b || isNull a && itself b -> True
        VarExpr (L _ _ v) -> v /= p
        _ -> all go node
    itself (Fix x) = case x of
        ParenExpr y       -> itself y
        VarExpr (L _ _ v) -> v == p
        _                 -> False
    through (Fix x) = case x of
        ParenExpr y            -> through y
        UnaryExpr C.UopDeref y -> itself y
        _                      -> False
    isNull (Fix x) = case x of
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        _                                       -> False

-- | Variables assigned, incremented, decremented, or address-taken in an AST.
assignedVars :: C.Node (Lexeme Text) -> Set.Set Text
assignedVars (Fix node) = case node of
    AssignExpr lhs _ rhs
        | Fix (VarExpr (L _ _ v)) <- unParen lhs -> Set.insert v (assignedVars rhs)
    UnaryExpr C.UopIncr x
        | Fix (VarExpr (L _ _ v)) <- unParen x -> Set.singleton v
    UnaryExpr C.UopDecr x
        | Fix (VarExpr (L _ _ v)) <- unParen x -> Set.singleton v
    UnaryExpr C.UopAddress x
        | Fix (VarExpr (L _ _ v)) <- unParen x -> Set.singleton v
    _                                                -> foldMap assignedVars node

-- | Struct variables that a function may change a part of. This doesn't include
-- changes to memory that a field points to.
changedInside :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Set.Set Text
changedInside env types body = Set.fromList
    [ v
    | Fix node <- subnodes body
    , x <- case node of
        AssignExpr lhs _ _ -> [lhs]
        UnaryExpr op y | op `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [y]
        -- The function gets a pointer to an array.
        FunctionCall _ args -> filter isArray args
        _ -> []
    , Just v <- [partOfVar env types x]
    , Just t <- [resolveType env <$> Map.lookup v types]
    , ctPointers t == 0, null (ctDims t)
    ]
  where
    isArray e = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types e)

-- | Struct name pointed to by a single-indirection struct pointer type.
structPointee :: Env -> CType -> Maybe Text
structPointee env ty =
    let t = resolveType env ty
    in ctName t <$ guard (ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (envStructs env))

-- | Find local struct pointers receiving a single-struct allocation
-- (@sizeof(S)@) and return @(var, structName, call)@. We track struct fields
-- until the pointer escapes ('madeFields').
freshObjects :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Text, Text, C.Node (Lexeme Text))]
freshObjects ctx body =
    [ (v, st, call)
    | (v, rhs) <- [ (v, rhs) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- subnodes body ]
               ++ [ (v, rhs) | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq rhs) <- subnodes body ]
    , Just st <- [Map.lookup v (fcTypes ctx) >>= structPointee env]
    , let call = stripped rhs
    , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- [call]
    , Just positions <- [Map.lookup g (envFreshAllocs env)]
    , let sizes = [ a | (i, a) <- zip [1 ..] args, i `elem` positions ]
    , length sizes == length positions
    , [Fix (SizeofType t)] <- [filter (not . isOne) sizes]
    , resolveType env (typeOfDecl t) == CType st 0 []
    ]
  where
    env = fcEnv ctx

-- | Find pointer-array parameters with elements only read by indexing (never
-- written, incremented/decremented, or address-taken).
holdingParams :: Env -> [(Text, CType)] -> C.Node (Lexeme Text) -> Set.Set Text
holdingParams env own body = Set.fromList [ p | (p, ty) <- own, pointerArray env ty, onlyIndexed (const False) p body ]

-- | Whether @a@ is only read with @a[i]@ (no writes, @&@, @++@ or @--@) or
-- passed whole to a call slot allowed by @allows@.
onlyIndexed :: ((Text, Int) -> Bool) -> Text -> C.Node (Lexeme Text) -> Bool
onlyIndexed allows a = go
  where
    go (Fix node) = case node of
        AssignExpr lhs _ rhs -> not (mentionsVar a lhs) && go rhs
        UnaryExpr o x | o `elem` [C.UopAddress, C.UopIncr, C.UopDecr] -> not (mentionsVar a x)
        ArrayAccess (Fix (VarExpr (L _ _ v))) i | v == a -> go i
        FunctionCall (Fix (VarExpr (L _ _ g))) args ->
            and [ (isArray arg && allows (g, k)) || go arg | (k, arg) <- zip [0 ..] args ]
        VarExpr (L _ _ v) -> v /= a
        _ -> all go node
    isArray x = case unFix (unParen x) of
        VarExpr (L _ _ v) -> v == a
        _                 -> False

-- | Map each uninitialised local pointer array that is only populated by
-- element-wise assignments from fixed-size arrays (and only read by indexing
-- or passed to 'envHolds' parameters) to the minimum stored array size.
-- Assumes elements are initialised before being read.
eachSizesIn :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Map Text Integer
eachSizesIn env types body = Map.fromList
    [ (a, minimum sizes)
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ a) [_])) Nothing) <- subnodes body
    , maybe False (pointerArray env) (Map.lookup a types)
    , onlyIndexed (\(g, k) -> maybe False (Set.member k) (Map.lookup g (envHolds env))) a (withoutStores a body)
    , Just sizes@(_ : _) <- [traverse fixedSize [ rhs | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes body, elementOf' a lhs ]]
    ]
  where
    elementOf' a lhs = case unFix lhs of
        ArrayAccess (Fix (VarExpr (L _ _ v))) _ -> v == a
        _                                       -> False
    -- Replace element stores @a[i] = rhs@ with their index and RHS so
    -- 'onlyIndexed' can check the rest of the body.
    withoutStores a (Fix node) = case node of
        AssignExpr lhs@(Fix (ArrayAccess _ i)) C.AopEq rhs | elementOf' a lhs -> Fix (Group [withoutStores a i, withoutStores a rhs])
        _ -> Fix (fmap (withoutStores a) node)
    fixedSize rhs = case ctDims . resolveType env <$> typeOfExpr env types rhs of
        Just (Range (Just n) (Just m) : _) | n == m -> Just n
        _                                           -> Nothing

-- | Return parameter-rooted integer paths that the body assigns, increments,
-- or decrements. We snapshot them at entry via 'entryVar'.
storedPlaces :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
storedPlaces ctx body = nub
    [ n
    | x <- [ lhs | Fix (AssignExpr lhs _ _) <- subnodes body ]
        ++ [ x | Fix (UnaryExpr op x) <- subnodes body, op `elem` [C.UopIncr, C.UopDecr] ]
    , Just n <- [placeOf ctx x]
    , Just info <- [Map.lookup n (fcPaths ctx)]
    , Set.member (pathRoot (piPath info)) (fcParams ctx)
    , isJust (piType info >>= integerType (fcEnv ctx))
    ]

-- | Closed-world assumption specifying which functions may be called from
-- outside the analysed translation units.
data World
    = OpenWorld
      -- ^ Any non-static function may be called externally.
    | ClosedExcept (Set.Set Text)
      -- ^ Only the named functions may be called externally; all other
      -- functions have all callers visible.
    deriving (Show, Eq)

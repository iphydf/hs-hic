{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Analyse a function and summarise it for the callers.
module Language.Hic.Refined.Lifetimes.Summaries
    ( eitherFrees
    , collapseLeaves
    , returnedValue
    , analysed
    , endsOf
    , summaryOf
    , summaryOfWith
    , eitherSummary
    , leftoversAt
    , anyIndex
    , collapseUses
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad.Identity                   (Identity (..))
import           Data.Containers.ListUtils                (nubOrd, nubOrdOn)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.List                                (dropWhileEnd,
                                                           elemIndex, find,
                                                           isPrefixOf)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Data.Text.Read                           as TR
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.DataFlow               (CFG, CFGNode (..),
                                                           buildCFG,
                                                           endsInReturn,
                                                           fixpoint)
import           Language.Hic.Refined.BufferSize          (Known (..))
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Signature (..),
                                                           addressedRoot,
                                                           integerType,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           resolveType,
                                                           stripped, subnodes,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           keepsValue)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Effects             (Loc (..),
                                                           callEffects,
                                                           mayChange, typeKey)
import           Language.Hic.Refined.Lifetimes.Changes
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.Lifetimes.Walk
import           Language.Hic.Refined.Linked              (Flagged (..),
                                                           Linked (..))
import           Language.Hic.Refined.SameObjects         (zeroIn)

startFacts :: Facts
startFacts = Facts pmEmpty pmEmpty Map.empty pmEmpty Map.empty Map.empty (Set.singleton Set.empty) Set.empty Map.empty Set.empty Set.empty Set.empty Map.empty Map.empty Map.empty Map.empty Set.empty Set.empty Set.empty Set.empty

eitherFrees :: [Frees] -> [Frees] -> [Frees]
eitherFrees as bs = anyFrees [as, bs]

-- | Drop 'Leaves' entries subsumed by a broader @lvAlong = True@ prefix.
collapseLeaves :: [Leaves] -> [Leaves]
collapseLeaves lvs = case broad of
    []                -> unique
    _ : _ : _ : _ : _ ->
        let broadMap = Map.fromListWith (||) [ ((lvRoot b, lvUnlessNull b, lvTold b, lvSteps b), lvHeld b) | b <- broad ]
            covered x = any (coversPrefix x broadMap) (List.inits (lvSteps x))
        in filter (not . covered) unique
    _                 -> filter (not . coveredSmall) unique
  where
    unique = nubOrd lvs
    broad = filter lvAlong unique
    coversPrefix x broadMap pre = case Map.lookup (lvRoot x, lvUnlessNull x, lvTold x, pre) broadMap of
        Nothing    -> False
        Just bHeld -> (not (lvHeld x) || bHeld) && (pre /= lvSteps x || (lvAlong x && bHeld && not (lvHeld x)))
    coveredSmall x = any (\b -> b /= x
        && lvRoot b == lvRoot x
        && lvUnlessNull b == lvUnlessNull x
        && lvTold b == lvTold x
        && (not (lvHeld x) || lvHeld b)
        && lvSteps b `isPrefixOf` lvSteps x
        && (lvSteps b /= lvSteps x || (lvAlong x && lvHeld b && not (lvHeld x)))) broad

stepsTo :: [Step] -> Steps
stepsTo = foldr (\s next -> Steps (Map.singleton s next)) mempty

-- | Extract a constant (or non-zero for @&x@) comparison from a returned
-- expression.
returnedValue :: Env -> C.Node (Lexeme Text) -> Maybe (Comparison, Integer)
returnedValue env e = case stripped e of
    Fix (UnaryExpr C.UopAddress _) -> Just (NotEqual, 0)
    e' | isNullptr e' -> Just (Equal, 0)
       | otherwise -> (,) Equal <$> constantOf env e

-- | Local node pointers that are only ever set to fresh allocations
-- ('isFreshAlloc') or null, never have their address taken, and live in a
-- function that can't change the list's flag field. Nodes are only linked with
-- that flag set, so these can't be on a list.
offList :: Ctx Text -> C.Node (Lexeme Text) -> Set Text
offList ctx defn = Set.fromList
    [ v
    | fl <- cxNodes ctx
    , Just flagType <- [Map.lookup (flNode fl) (envStructs env) >>= Map.lookup (flFlag fl)]
    , let foot = [LField (flNode fl) (flFlag fl) (typeKey env flagType)]
    , v <- Set.toList (cxLocals ctx)
    , nodeVar ctx v == Just (flNode fl)
    , not (or [ sets fl foot n | Fix n <- defnNodes ])
    , let values = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- defnNodes, v' == v ]
              ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- defnNodes, v' == v ]
    , not (null values)
    , all allocated values
    , null [ () | Fix (UnaryExpr C.UopAddress x) <- defnNodes, addressedRoot isPtrVar x == Just v ]
    ]
  where
    defnNodes = subnodes defn
    env = cxEnv ctx
    isPtrVar w = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup w (cxTypes ctx))
    sets fl foot = \case
        AssignExpr lhs _ _ -> named (flFlag fl) lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> named (flFlag fl) x
        FunctionCall f args -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args) foot
        _ -> False
    named name e = case unFix (stripped e) of
        PointerAccess _ (L _ _ f) -> f == name
        MemberAccess _ (L _ _ f)  -> f == name
        _                         -> False
    allocated e = isFreshAlloc env e || isNullptr (stripped e)
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals env)

-- | Check whether a function may reference nodes of flagged list @fl@,
-- either via a variable pointing to @flNode fl@ or by accessing any struct
-- field in 'cxHolding' that points to that node type.
namesNode :: Ctx Text -> Flagged -> C.Node (Lexeme Text) -> Bool
namesNode ctx fl defn =
    any ((== Just (flNode fl)) . nodeVar ctx) (cxParams ctx ++ Set.toList (cxLocals ctx))
    || or [ Set.member f holding | Fix n <- subnodes defn, f <- case n of
                PointerAccess _ (L _ _ f) -> [f]
                MemberAccess _ (L _ _ f)  -> [f]
                _                         -> [] ]
  where
    holding = Map.findWithDefault Set.empty (flNode fl) (cxHolding ctx)

-- | Struct name that a single-indirection variable points to, if any.
nodeVar :: Ctx Text -> Text -> Maybe Text
nodeVar ctx v = (resolveType (cxEnv ctx) <$> Map.lookup v (cxTypes ctx)) >>= derefType (cxEnv ctx) >>= \t ->
    if ctPointers t == 0 && null (ctDims t) then Just (ctName t) else Nothing

-- | Flatten a solved CFG into @(preFacts, stmt, events)@ triples across all
-- blocks and paths.
statements :: CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])]
statements cfg = concat
    [ zip3 ws (repeat s) (stEvents after)
    | n <- Map.elems cfg
    , (Stepped (Ways ws) _, s, after) <- zip3 (cfgInFacts n : cfgSteps n) (cfgStmts n) (cfgSteps n)
    ]

-- | Run the lifetime dataflow fixpoint on a single function definition,
-- returning the enriched context (with lookup canonicalisation, steady
-- compared paths, flagged-list info, and per-statement buffer-size facts),
-- the solved CFG, and the flattened statement events.
analysed :: Ctx Text -> C.Node (Lexeme Text) -> (Ctx Text, CFG Text Stepped, [(Facts, C.Node (Lexeme Text), [Event])])
analysed ctx00 defn =
    let ctx0 = (asking ctx00 defn) { cxGiven = givenTypes ctx00 defn, cxSteps = calledSteps ctx00 defn }
        cfgOf d = runIdentity (buildCFG ctx0 d (Stepped (Ways [startFacts]) []))
        cfg0 = cfgOf (withScopeEnds (cxEscaped ctx0) defn)
        cfgKnown = if Set.null (cxEscaped ctx0) then cfg0 else cfgOf defn
        compared = nubOrd (cxCompared ctx0 ++ carriedNumbers ctx0 defn)
        nodes = [ fl | fl <- cxFlagged ctx0, namesNode ctx0 fl defn ]
        ctx = ctx0 { cxCompared = compared, cxSteady = steadyNumbers ctx0 compared defn, cxNodes = nodes, cxOffList = offList ctx0 { cxNodes = nodes } defn, cxKnownAt = Map.fromList
            -- 'cxLeast' has the numbers of the statements without the ends of scopes.
            [ (stmt, known) | n <- Map.elems cfgKnown, (i, stmt) <- zip [0 ..] (cfgStmts n), Just known <- [Map.lookup (cfgNodeId n, i) (cxLeast ctx0)] ] }
        cfg = fst (runIdentity (fixpoint ctx (cxName ctx) cfg0))
    in (ctx, cfg, statements cfg)

-- | Add a call of 'scopeEnd' for the local variables of each inner block, where
-- the function leaves the block. Only the variables in @escaped@ matter, because
-- nothing can point to the others.
withScopeEnds :: Set Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
withScopeEnds escaped = \case
    Fix (FunctionDefn scope proto (Fix (CompoundStmt stmts))) ->
        -- The variables of the outermost block last until the function ends.
        Fix (FunctionDefn scope proto (Fix (CompoundStmt (concatMap (stmt (Open [] [] [])) stmts))))
    defn -> defn
  where
    -- A statement, with the ends of blocks before or after it.
    stmt open n@(Fix node) = case node of
        CompoundStmt stmts           -> [Fix (CompoundStmt (block open stmts))]
        Break                        -> ends (opBreak open) ++ [n]
        Continue                     -> ends (opContinue open) ++ [n]
        Goto (L _ _ l)               -> ends (concatMap snd (takeWhile (Set.notMember l . fst) (opEvery open))) ++ [n]
        Label l s                    -> case stmt open s of
            [s'] -> [Fix (Label l s')]
            ss   -> [Fix (Label l (Fix (CompoundStmt ss)))]
        -- A loop variable lasts until the loop ends.
        ForStmt ini c step body      ->
            let vs = own [ini]
                open' = Open ((labelsIn [body], vs) : opEvery open) [] []
            in Fix (ForStmt ini c step (inner open' body)) : ends vs
        WhileStmt c body             -> [Fix (WhileStmt c (inner open { opBreak = [], opContinue = [] } body))]
        DoWhileStmt body c           -> [Fix (DoWhileStmt (inner open { opBreak = [], opContinue = [] } body) c)]
        SwitchStmt c cases           -> [Fix (SwitchStmt c (map (inner open { opBreak = [] }) cases))]
        Case l s                     -> [Fix (Case l (inner open s))]
        Default s                    -> [Fix (Default (inner open s))]
        IfStmt c yes no              -> [Fix (IfStmt c (inner open yes) (inner open <$> no))]
        Group ss                     -> [Fix (Group (concatMap (stmt open) ss))]
        PreprocIf c ss e             -> [Fix (PreprocIf c (concatMap (stmt open) ss) (inner open e))]
        PreprocIfdef c ss e          -> [Fix (PreprocIfdef c (concatMap (stmt open) ss) (inner open e))]
        PreprocIfndef c ss e         -> [Fix (PreprocIfndef c (concatMap (stmt open) ss) (inner open e))]
        PreprocElif c ss e           -> [Fix (PreprocElif c (concatMap (stmt open) ss) (inner open e))]
        PreprocElse ss               -> [Fix (PreprocElse (concatMap (stmt open) ss))]
        _                            -> [n]
    inner open s = case stmt open s of
        [s'] -> s'
        ss   -> Fix (CompoundStmt ss)
    block (Open every breaks continues) stmts =
        concatMap (stmt (Open ((labelsIn stmts, vs) : every) (vs ++ breaks) (vs ++ continues))) stmts
            ++ (if any leaves (take 1 (reverse stmts)) then [] else ends vs)
      where
        vs = own stmts
    labelsIn ss = Set.fromList [ l | Fix (Label (L _ _ l) _) <- concatMap subnodes ss ]
    own = filter (`Set.member` escaped) . concatMap declared
    leaves (Fix node) = case node of
        Break    -> True
        Continue -> True
        Goto{}   -> True
        Return{} -> True
        _        -> False
    declared (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> [v]
        VLA _ (L _ _ v) _                           -> [v]
        Group ns                                    -> concatMap declared ns
        PreprocIf _ ns e                            -> concatMap declared (e : ns)
        PreprocIfdef _ ns e                         -> concatMap declared (e : ns)
        PreprocIfndef _ ns e                        -> concatMap declared (e : ns)
        PreprocElif _ ns e                          -> concatMap declared (e : ns)
        PreprocElse ns                              -> concatMap declared ns
        _                                           -> []
    ends vs = [ Fix (ExprStmt (Fix (FunctionCall (var scopeEnd) [var v]))) | v <- vs ]
    var v = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))

-- | The local variables of the inner blocks around a statement.
data Open = Open
    { opEvery    :: [(Set Text, [Text])]
      -- ^ All of them, innermost block first, with the labels in the block. A
      -- @goto@ leaves the blocks that its label isn't in.
    , opBreak    :: [Text]
      -- ^ Those that end at a @break@.
    , opContinue :: [Text]
      -- ^ Those that end at a @continue@.
    }

-- | Get the types of the new objects that the calls of a function may store.
givenTypes :: Ctx Text -> C.Node (Lexeme Text) -> Map Int [Map (Root, [Step]) Text]
givenTypes ctx defn = Map.fromListWith (++)
    [ (position e, [ suTypes way | way <- su : [ x | (_, _, _, x) <- suWays su ], not (Map.null (suTypes way)) ])
    | e@(Fix (FunctionCall fe as)) <- subnodes defn
    , fn <- maybe (indirectCallees ctx fe) pure (resolvedCallee ctx fe as)
    , Just su <- [Map.lookup fn (cxDone ctx)]
    ]

-- | Collect the steps that the summaries of each call follow ('cxSteps').
calledSteps :: Ctx Text -> C.Node (Lexeme Text) -> Map Int (Map Root Steps)
calledSteps ctx defn = Map.fromListWith (Map.unionWith (<>))
    [ (position e, Map.fromListWith (<>) [ (root, stepsTo steps) | (root, steps) <- followedBy su ])
    | e@(Fix (FunctionCall fe as)) <- subnodes defn
    , fn <- maybe (indirectCallees ctx fe) pure (resolvedCallee ctx fe as)
    , Just su <- [Map.lookup fn (cxDone ctx)]
    ]
  where
    followedBy su =
        [ (usRoot u, usSteps u) | u <- suUses su ]
        ++ concat [ [(apRoot ap, apSteps ap), (fsRoot (apFreed ap), fsSteps (apFreed ap))] | ap <- suApart su ]
        ++ concatMap changed (su : [ way | (_, _, _, way) <- suWays su ])
    changed su =
        [ (fsRoot fr, fsSteps fr) | fr <- suFrees su ]
        ++ [ (lvRoot lv, lvSteps lv) | lv <- suLeaves su ]
        ++ concat [ (gvRoot g, gvSteps g) : concatMap source (gvFrom g) | g <- suGives su ]
        ++ suWhole su ++ suSpared su ++ suPopped su
        ++ [ (root, steps) | (root, steps, _) <- suMoves su ]
    source = \case
        FromStart root steps _  -> [(root, steps)]
        FromPopped root steps _ -> [(root, steps)]
        CopyOf _ _ root steps   -> [(root, steps)]
        Beyond root steps _ _ _ -> [(root, steps)]
        _                       -> []

-- | Subset of path names in @compared@ that no assignment,
-- increment/decrement, or call in @defn@ can modify.
steadyNumbers :: Ctx Text -> [(Path, [Loc])] -> C.Node (Lexeme Text) -> Set Text
steadyNumbers ctx compared defn = Set.fromList [ pathName p | (p, foot) <- compared, not (any (\changes -> changes p foot) changers) ]
  where
    changers = concat
        [ case n of
            AssignExpr lhs _ rhs -> [assignChanges ctx lhs rhs]
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> [storeChanges ctx x]
            FunctionCall f args -> [\_ foot -> mayChange (cxEffects ctx) (callEffects (cxEffects ctx) (cxTypes ctx) reached (const Nothing) (substCallee ctx f) args) foot]
            _ -> []
        | Fix n <- subnodes defn
        ]
    reached v = Set.member v (cxEscaped ctx) || Map.member v (envGlobals (cxEnv ctx))

-- | Caller-visible paths (parameters, globals, or pure lookups) referenced by
-- direct callee summary guards, with footprints.
carriedNumbers :: Ctx Text -> C.Node (Lexeme Text) -> [(Path, [Loc])]
carriedNumbers ctx defn =
    [ (x, footprintOf ctx x)
    | Fix (FunctionCall fe as) <- subnodes defn
    , fn <- maybe (indirectCallees ctx fe) pure (resolvedCallee ctx fe as)
    , Just su <- [Map.lookup fn (cxDone ctx)]
    , (taken, _, _, _) <- suWays su, g <- concat taken
    , (r, s) <- (gdRoot g, gdSteps g) : case gdValue g of { At r2 s2 -> [(r2, s2)]; Const _ -> [] }
    , Just x <- [callerNumber ctx as r s]
    , isJust (askedOf x) || pathRoot x `elem` cxParams ctx || Map.member (pathRoot x) (envGlobals (cxEnv ctx))
    ]

-- | Enrich 'cxCanonical' and 'cxCompared' with pure lookup keys: a settled
-- single-assignment local initialised from a pure lookup aliases that
-- lookup's synthetic path, so repeated calls or callee guards on the same
-- arguments unify.
asking :: Ctx Text -> C.Node (Lexeme Text) -> Ctx Text
asking ctx defn = ctx
    { cxCanonical = \p -> fromMaybe (cxCanonical ctx p) (named p)
    , cxCompared = nubOrd $
        [ maybe (p, foot) (\q -> (q, footprintOf ctx q)) (named p) | (p, foot) <- cxCompared ctx ]
        ++ [ (q, footprintOf ctx q) | Fix (FunctionCall f as) <- subnodes defn, Just q <- [askedBy ctx f as] ]
    }
  where
    named = \case
        Path v [] -> Map.lookup v locals
        _         -> Nothing
    locals = Map.fromList
        [ (v, q)
        | (v, [Just ini]) <- Map.toList decls
        , Set.member v (cxSettled ctx)
        , Fix (FunctionCall f as) <- [stripped ini]
        , Just q <- [askedBy ctx f as]
        ]
    decls = Map.fromListWith (++) [ (v, [mInit]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) mInit) <- subnodes defn ]

-- | Exit state of a function path: post-exit facts, returned pointer
-- targets, returned constant/non-null/sentinel constraint, and optional
-- single-assignment returned local variable.
type End = (Facts, Set Place, Maybe (Comparison, Integer), Maybe Text)

-- | Collect all exit paths of a function as @(valueReturns, allEnds)@.
-- Pending reallocations are settled ('settleMovesBut') except for memory
-- directly returned on that path, which the caller will test for null.
endsOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> ([End], [End])
endsOf ctx cfg stmts = (map settled returning, map settled (returning ++ others))
  where
    settled end@(fs, ts, value, rv) = maybe end (\(fs', move) -> (fs', ptTargets (move (pointingTo ts)), value, rv)) (settleMovesBut (Set.map placeObject ts) fs)
    -- A constant that the return type can't hold is returned as another.
    returnedAs val@(op, k) = case retInt of
        Just it | op == Equal, not (keepsValue Nothing (Just it) (Range (Just k) (Just k))) -> Nothing
        _ -> Just val
    hasNeg = any (\case { (_, Fix (Return (Just ex)), _) -> maybe False ((< 0) . snd) (returnedValue (cxEnv ctx) ex); _ -> False }) stmts
    retInt = Map.lookup (baseName (cxName ctx)) (envFunctions (cxEnv ctx)) >>= integerType (cxEnv ctx) . sigReturn
    returning = concat
        [ case returnedValue (cxEnv ctx) ex of
            Nothing | Map.member (baseName (cxName ctx)) (cxAsks ctx), isBoolExpr ex, pureExpr ex ->
                [ (fs', Set.empty, Just (Equal, 1), Nothing) | fs'@Facts{} <- narrow ctx True ex fs ]
                ++ [ (fs', Set.empty, Just (Equal, 0), Nothing) | fs'@Facts{} <- narrow ctx False ex fs ]
            val ->
                let rv = case stripped ex of
                        Fix (VarExpr (L _ _ v)) | isNothing val, Set.member v (cxResult ctx), preservesRet retStmt v -> Just v
                        _                                                                                            -> Nothing
                in [ (withStruct ex fs', if isJust retStruct then Set.empty else ptTargets (valueOf ctx fs' ex), (val >>= returnedAs) <|> notNull ex <|> sentinelBound retStmt fs' ex, rv) | (fs'@Facts{}, _) <- walk ctx fs ex ]
        | (fs, retStmt@(Fix (Return (Just ex))), _) <- stmts
        ]
    retStruct = sigReturn <$> Map.lookup (baseName (cxName ctx)) (envFunctions (cxEnv ctx)) >>= \ty -> case resolveType (cxEnv ctx) ty of
        t | ctPointers t == 0, null (ctDims t), rels@(_ : _) <- pointerSteps (cxEnv ctx) t -> Just (t, rels)
        _ -> Nothing
    -- Record each pointer in a returned struct, so the caller doesn't have to
    -- assume that it may point to anything.
    withStruct ex fs = case retStruct of
        Just (ty, rels) | fs'@Facts{} <- if zero then fs else initPlace ctx True fs (Place returnedStruct []) ty ex ->
            fs' { fPoints = List.foldl' (\m rel -> let pl = Place returnedStruct rel in pmInsert pl (if zero then nullPointer else valueAt ctx fs' pl) m) (fPoints fs') rels }
          where zero = zeroIn (cxZeros ctx) ex
        _ -> fs
    -- True when converting local @v@ to the return type preserves the integer
    -- value (so indexing by @#ret@ refers to the same slot as @v@).
    preservesRet retStmt v = case (Map.lookup v (cxTypes ctx) >>= integerType (cxEnv ctx), retInt) of
        (Just et, Just rt)
            | keepsValue (Just et) (Just rt) (itCanHold et) -> True
            | otherwise -> case Map.lookup retStmt (cxKnownAt ctx) of
                Just k | Just lo <- knownLeast k Nothing v, Just hi <- knownMost k Nothing v ->
                    keepsValue (Just et) (Just rt) (Range (Just lo) (Just hi))
                _ -> False
        _ -> True
    -- In functions returning a negative error sentinel (e.g. @-1@), export
    -- @>= 0@ or @!= -1@ on non-constant integer exits when proven safe from
    -- narrowing/sign-wrap in the function's signed return type.
    sentinelBound retStmt fs ex
        | not hasNeg = Nothing
        | Just rt <- retInt, itSigned rt, Just p <- readPathOf (stripped ex) =
            let exTy = typeOfExpr (cxEnv ctx) (cxTypes ctx) (stripped ex) >>= integerType (cxEnv ctx)
                kn = Map.lookup retStmt (cxKnownAt ctx)
                fits h = keepsValue exTy (Just rt) (Range (Just 0) (Just h))
                byKnown = do
                    k <- kn
                    lo <- knownLeast k Nothing (pathName p)
                    hi <- knownMost k Nothing (pathName p)
                    if lo >= 0 && fits hi then Just (AtLeast, 0) else Nothing
                byGuard = case exTy of
                    Just et | itSigned et, keepsValue exTy (Just rt) (itCanHold et) ->
                        let canon = Just (cxCanonical ctx p)
                            ws = case fs of { Facts{} -> Set.toList (fGuards fs); Unreached -> [] }
                            ge0 w = any (\t -> tkNow t == canon && case tkRhs t of
                                Left k -> (tkOp t == Equal && k >= 0) || (tkOp t == AtLeast && k >= 0) || (tkOp t == Above && k >= -1)
                                _      -> False) w
                            neNeg1 w = any (\t -> tkNow t == canon && tkOp t == NotEqual && tkRhs t == Left (-1)) w
                        in if not (null ws) && all ge0 ws then Just (AtLeast, 0)
                           else if not (null ws) && all neNeg1 ws then Just (NotEqual, -1)
                           else Nothing
                    _ -> Nothing
            in byKnown <|> byGuard
        | otherwise = Nothing
    isBoolExpr = \case
        Fix (ParenExpr x)          -> isBoolExpr x
        Fix (UnaryExpr C.UopNot _) -> True
        Fix (BinaryExpr _ op _)    -> op `elem` [C.BopAnd, C.BopOr] || isJust (comparisonOf op)
        _                          -> False
    pureExpr ex = null
        [ ()
        | Fix node <- subnodes ex
        , case node of
            FunctionCall{}                                  -> True
            AssignExpr{}                                    -> True
            UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
            _                                               -> False
        ]
    -- Returned pointer proven non-null by the nullability analysis.
    notNull e = if cxReturned ctx e then Just (NotEqual, 0) else Nothing
    others = [ (fs, Set.empty, Nothing, Nothing) | (fs, Fix (Return Nothing), _) <- stmts ]
        ++ [ (fs, Set.empty, Nothing, Nothing)
           | n <- nubOrdOn cfgNodeId (concatMap (joined Set.empty) (filter fallsOff (Map.elems cfg)))
           , not (endsInReturn n), let Ways ws = stWays (cfgOutFacts n), fs <- ws
           ]
    -- Walk backwards through empty join blocks to find the actual
    -- predecessor blocks.
    joined seen n
        | null (cfgStmts n), not (null (cfgPreds n)), Set.notMember (cfgNodeId n) seen =
            concatMap (joined (Set.insert (cfgNodeId n) seen)) (mapMaybe (`Map.lookup` cfg) (cfgPreds n))
        | otherwise = [n]
    -- Identify empty CFG exit blocks so fall-through ends come from their
    -- non-returning predecessors.
    exits = Set.fromList [ cfgNodeId n | n <- Map.elems cfg, null (cfgSuccs n), null (cfgStmts n) ]
    fallsOff n = Set.notMember (cfgNodeId n) exits && (null (cfgSuccs n) || any (`Set.member` exits) (cfgSuccs n))

-- | Build the 'Summary' of a function from its exit states and statement
-- events: freed parameter objects, leftover dangling places, dereferenced
-- places ('suUses'), values written to caller-visible places, return
-- provenance, and (when exit paths diverge within 'maxWays') per-guard
-- specialised summaries ('suWays').
summaryOf :: Ctx Text -> CFG Text Stepped -> [(Facts, C.Node (Lexeme Text), [Event])] -> Summary
summaryOf ctx cfg stmts = summaryOfWith ctx (endsOf ctx cfg stmts) stmts

summaryOfWith :: Ctx Text -> ([End], [End]) -> [(Facts, C.Node (Lexeme Text), [Event])] -> Summary
summaryOfWith ctx (returning, ends) stmts = whole
    { suUses = collapseUses [ u | (_, _, evs) <- stmts, Follows u <- evs ]
    , suApart = nubOrd [ ap | (_, _, evs) <- stmts, Assumes ap <- evs ]
    , suReturns = if null returns || not isPointerReturn then Nothing else mconcat <$> sequence [ known fs pl | (fs, ts) <- returns, pl <- Set.toList ts ]
    , suWays = numbered
        [ (map Set.toList (Set.toList g), value <|> agreedOn (map snd es), waySummary ctx rv given (map fst es))
        | Map.size ways > 1, Map.size ways <= maxWays, ((g, value, rv), es) <- Map.toList ways
        ]
    }
  where
    -- Assign each path the index of the first path with an equal summary.
    numbered ws = [ (g, value, fromMaybe i (elemIndex su sums), su) | (i, (g, value, su)) <- zip [0 ..] ws ]
      where
        sums = [ su | (_, _, su) <- ws ]
    returns = [ (fs, ts) | (fs@Facts{}, ts, _, _) <- returning ]
    whole = waySummary ctx Nothing [] [ (fs, ts) | (fs, ts, _, _) <- ends ]
    -- Collect places written on any exit path so every specialised path
    -- includes them.
    given = [ (gvRoot g, gvSteps g) | g <- suGives whole, gvRoot g /= Result, Other `notElem` gvFrom g ]
    -- Partition exits by exported guards, returned constraint, and returned
    -- single-assignment local, falling back to coarser keys (and finally
    -- shallow or direct parameter/lookup guards) when the count exceeds
    -- 'maxWays'.
    ways = case waysBy (const True) (\(v, r) -> (v, r)) of
        byRet | Map.size byRet <= maxWays -> byRet
        _ -> case waysBy (const True) (\(v, _) -> (v, Nothing)) of
            byValue | Map.size byValue <= maxWays -> byValue
            _ -> case waysBy (const True) (const (Nothing, Nothing)) of
                byGuards | Map.size byGuards <= maxWays -> byGuards
                _ -> case waysBy shallowGuard (const (Nothing, Nothing)) of
                    byShallow | Map.size byShallow <= maxWays -> byShallow
                    _                                         -> waysBy (null . gdSteps) (const (Nothing, Nothing))
    shallowGuard gd = length (gdSteps gd) <= 2
    waysBy keepGd pick = Map.fromListWith (++)
        [ let (v', r') = pick (value, rv)
          in ((Set.map (Set.fromList . filter keepGd . mapMaybe exported . Set.toList) gds, v', r'), [((fs, ts), value)])
        | (fs@Facts{ fGuards = gds }, ts, value, rv) <- ends
        ]
    -- The exits of a group may still return the same value. If it's null, the
    -- caller knows that there is no new object.
    agreedOn values = case nubOrd values of
        [value] -> value
        _       -> Nothing
    -- Express a returned pointer place in caller terms, or 'Nothing' if
    -- unknown.
    known fs@Facts{ fRelocated = reloc } (Place t off)
        -- Directly returned relocated memory: new to the caller and copied from
        -- the original caller-visible memory.
        | null off, Set.member t reloc, Just key <- fromRoot ctx t = Just newReturned { rsCopies = Set.singleton key }
        | madeHere t = Just mempty { rsNew = Set.singleton (map (callerStep ctx) off), rsCopies = Set.fromList (mapMaybe (fromRoot ctx) (Set.toList (copiesOf fs t))) }
        | Stored u ss 0 <- t, any isIndexStep ss, Just (root, steps) <- fromRoot ctx t
        , let now = valueAt ctx fs (Place u ss)
        , Set.notMember t (objectsOf now), Set.null (ptDangling now) = Just mempty { rsTaken = Set.singleton (root, steps, map (callerStep ctx) off) }
        | Just (root, steps) <- fromRoot ctx t = Just mempty { rsPlaces = Set.singleton (root, steps, map (callerStep ctx) off) }
        | Frame g <- t, isGlobal ctx g = Just mempty { rsGlobals = Set.singleton (g, map (callerStep ctx) off) }
        -- Record nodes further along a recursive structure (such as a list) in
        -- 'rsWithin'.
        | Within _ st u <- t, null off, Just (root, steps) <- fromRoot ctx u
        = Just mempty { rsWithin = Set.singleton (root, steps, map (callerStep ctx) <$> st) }
        | otherwise = Nothing
    known Unreached _ = Nothing
    isPointerReturn = case Map.lookup (baseName (cxName ctx)) (envFunctions (cxEnv ctx)) of
        Just sig -> let t = resolveType (cxEnv ctx) (sigReturn sig) in ctPointers t > 0
        Nothing  -> False

-- | Merge summaries from alternative definitions of a function (e.g. per
-- platform). Uses 'eitherFrees' for frees (so 'fsSure'/'fsLeft' only stay if
-- true on both sides); unions leftovers, uses, 'suApart', and moves;
-- intersects gives (merging sources), 'suTypes' (dropping clashes), whole
-- writes, unlinks, spared objects, and 'suPopped'; combines returns only if
-- both sides have one; and drops 'suWays'.
eitherSummary :: Summary -> Summary -> Summary
eitherSummary a b = Summary
    { suFrees = eitherFrees (suFrees a) (suFrees b)
    , suLeaves = collapseLeaves (suLeaves a ++ suLeaves b)
    , suUses = collapseUses (suUses a ++ suUses b)
    , suApart = nubOrd (suApart a ++ suApart b)
    , suGives = Map.elems (Map.intersectionWith (\x y -> x { gvFrom = nubOrd (gvFrom x ++ gvFrom y) }) (byPlace a) (byPlace b))
    , suTypes = agreed [suTypes a, suTypes b]
    , suWhole = filter (`elem` suWhole b) (suWhole a)
    , suReturns = (<>) <$> suReturns a <*> suReturns b
    , suUnlinks = filter (`elem` suUnlinks b) (suUnlinks a)
    , suDetaches = filter (`elem` suDetaches b) (suDetaches a)
    , suSpared = filter (`elem` suSpared b) (suSpared a)
    , suMoves = nubOrd (suMoves a ++ suMoves b)
    , suPopped = filter (`elem` suPopped b) (suPopped a)
    , suWays = []
    }
  where
    byPlace su = Map.fromList [ ((gvRoot g, gvSteps g), g) | g <- suGives su ]

-- | Merge the types of new objects. If there are two types for one object,
-- callers can't rely on either of them.
agreed :: [Map (Root, [Step]) Text] -> Map (Root, [Step]) Text
agreed = Map.unionsWith (\x y -> if x == y then x else "")

-- | Build a 'Summary' for a subset of function exits. When @retVar@ is
-- @Just v@, all exits in this group return the single-assignment local @v@, so
-- array indices using @v@ are exported as @"#ret"@.
waySummary :: Ctx Text -> Maybe Text -> [(Root, [Step])] -> [(Facts, Set Place)] -> Summary
waySummary ctx retVar others ends = Summary
    { suFrees = frees
    , suLeaves = collapseLeaves
        [ lv { lvTold = told || cxReports ctx || Set.member (anyIndex pl) unnamed } | (_, Just lv, told, pl) <- lefts ]
    , suUses = []
    , suApart = []
    , suGives = if null endFacts then [] else
        [ Gives root steps' (Set.toList srcs)
        | (pl, (root, steps), steps') <- givenHere
        , let there = filter (\(fs, _) -> stillThere fs pl) freshEnds
        , not (null there)
        , let srcs = partly root (Set.map vouched (Set.unions [ let value = valueAt ctx fs pl in sourcesOf ctx fs (freshNames fresh (root, steps') value) value | (fs, fresh) <- there ]))
              nulled = any (\(fs, _) -> case fs of
                  Facts{ fAbsent = absent } -> ptNull (valueAt ctx fs pl) && not (any (`Set.member` absent) (objectsOf (defaultAt ctx fs pl)))
                  Unreached                 -> False) there
        -- The caller sees that the place changed without this, too.
        , srcs /= Set.singleton Other
        -- Omit identity updates unless another specialised path writes that
        -- place, the place stores relocated memory, or some path explicitly
        -- cleared it to @nullptr@ (so callers don't invent an unknown target).
        , srcs /= Set.singleton (FromStart root steps []) || (root, steps) `elem` others || holdsMoved root steps || nulled
        ]
        -- Objects that the returned new memory shares with another place.
        ++ [ Gives Result steps (Set.toList (Set.unions
               [ maybe (Set.singleton Other) (\value -> sourcesOf ctx fs (freshNames fresh (Result, steps) value) value) (Map.lookup steps (frInside fresh))
               | (fs, fresh) <- freshEnds, not (Set.null (frReturned fresh)) ]))
           | steps <- Set.toList (Set.unions [ frShared fresh | (_, fresh) <- freshEnds ])
           ]
        -- Fill in identity entries for places modified only on other
        -- specialised paths.
        ++ [ Gives root steps [FromStart root steps []] | (root, steps) <- nubOrd others, (root, steps) `notElem` [ key | (_, key, _) <- givenHere ] ]
    , suTypes = agreed $
        [ Map.singleton key ty | (_, fresh) <- freshEnds, (key, o) <- frPlaces fresh, Just ty <- [targetType ctx o] ]
        ++ [ Map.singleton key ty | Facts{ fRelocated = reloc } <- endFacts, o <- Set.toList reloc, Just key <- [fromRoot ctx o], Just ty <- [targetType ctx o] ]
    , suWhole = case endFacts of
        [] -> []
        fss -> foldr1 (\a b -> filter (`elem` b) a)
            [ nubOrd [ key | (pl@(Place t _), ks) <- pmToList whole, Set.notMember 0 ks, strongTarget t, Just key <- [placeFromRoot ctx pl] ] | Facts{ fWhole = whole } <- fss ]
    , suReturns = Nothing
    , suUnlinks = [ u | u@(_, k, _) <- nubOrd (cxUnlinks ctx ++ calleeUnlinks ctx ++ detachedUnlinks), any (\fr -> fsRoot fr == Param k && null (fsSteps fr) && not (fsAlong fr)) frees ]
    , suDetaches = nubOrd (cxDetaches ctx)
    , suSpared = nubOrd
        [ key
        | t <- nubOrd [ t | Facts{ fGone = gone } <- endFacts, t <- Set.toList gone ]
        , Just key <- [fromRoot ctx t]
        , all (\fs -> goneAt fs t || untouched fs t) endFacts
        ]
    , suMoves = moved
    , suPopped = case endFacts of
        fs0@Facts{ fPopped = popped, fPoints = pts0, fWhole = whole0 } : _ | not (Map.null (cxPopPairs ctx)) ->
            [ key
            | (arrObj, ix) <- nubOrd $
                Set.toList popped
                ++ [ (o, ix') | Place o (ix' : _) <- pmKeys pts0 ++ pmKeys whole0, isIndexStep ix', not (isAnyIndex ix') ]
            , not (null (popCountPlaces ctx fs0 arrObj))
            , all (\fs -> isPoppedSlot ctx fs arrObj ix) endFacts
            , Just key@(_, steps) <- [placeFromRoot ctx (Place arrObj [ix])]
            , not (any isAnyIndex steps)
            ]
        _ -> []
    , suWays = []
    }
  where
    detachedUnlinks = case [ d | Facts{ fDetached = d } <- endFacts ] of
        [] -> []
        ds ->
            [ (j, k, lk)
            | (h, Left n, lk) <- Set.toList (foldr1 Set.intersection ds)
            , Just (Param j, []) <- [fromRoot ctx h]
            , Just (Param k, []) <- [fromRoot ctx n]
            ]
    -- The caller knows that the place may change. If this function doesn't know all
    -- it may hold, it only adds the new objects that another place holds, too.
    partly root srcs
        | root /= Result, Set.member Other srcs = Set.filter (\case { New name _ -> linked name; CopyOf name _ _ _ -> linked name; from -> from == Other }) srcs
        | otherwise = srcs
    linked = maybe True (`Set.member` Set.unions [ frLinked fresh | (_, fresh) <- freshEnds ])
    -- Callers can't tell a node further along a list from those that this
    -- function freed there. We already checked the remaining pointers in this
    -- function.
    freesByRoot = Map.fromListWith (++) [ (fsRoot fr, [(fsSteps fr, fsAlong fr)]) | fr <- frees ]
    vouched = \case
        Beyond root steps _ _ _ | any (\(fs, along) -> steps `isPrefixOf` fs || along && fs `isPrefixOf` steps) (Map.findWithDefault [] root freesByRoot) -> Other
        from -> from
    -- Export indices using the exit group's returned local as @"#ret"@.
    givenHere =
        [ (pl, key, maybe steps (\rv -> maybe steps snd (placeFromRootWith (resultStep rv) ctx pl)) retVar)
        | pl <- nubOrd [ pl | fs@Facts{ fPoints = pts } <- endFacts, pl <- pmKeys pts ++ heldElsewhere fs ], holdsPointer (placeType ctx pl), Just key@(_, steps) <- [placeFromRoot ctx pl] ]
    -- Elements that got something from elsewhere before their index changed. Not
    -- where a loop gave each another object, as we only know one at a time.
    heldElsewhere Facts{ fMoved = movedMap } = [ anyPast pl | (pl, pt) <- pmToList movedMap, let os = filter (not . startedIn pl) (Set.toList (objectsOf pt)), not (null os), all oneObject os ]
    heldElsewhere Unreached = []
    -- Consider only exits where the enclosing object of @pl@ was not freed for
    -- good and @pl@ is not past the count of a popped array.
    stillThere fs pl = not (goneAt fs (placeObject pl)) && not (pastCount ctx fs pl)
    freshEnds = [ (fs, freshAt ctx fs returned [ ((root, steps'), valueAt ctx fs pl) | (pl, (root, _), steps') <- givenHere, stillThere fs pl ]) | (fs@Facts{}, returned) <- ends ]
    moved = nubOrd
        [ key
        | (fs@Facts{ fRelocated = reloc }, returned) <- ends, o <- Set.toList reloc, not (goneAt fs o)
        , Place o [] `Set.notMember` returned
        , Just key <- [freedFromRoot True ctx o]
        ]
    holdsMoved root steps = any (\(r, s, along) -> not along && r == root && s == steps) moved
    frees = collapseFrees $
        [ Frees root steps (freedAs facts t d) unless (not along && not unless && Set.member (root, steps) sure) (not along && dgLeft d) along (if along then lastStepsOf ctx t else Nothing)
        | (facts@Facts{ fFreed = freedMap }, returned) <- ends
        , (t, d) <- Map.toList freedMap
        , Just (root, steps, along) <- [freedFromRoot (dgAlong d) ctx t]
        , let unless = unlessNull (Set.map placeObject returned) d
        ]
        ++ [ Frees root steps (fromMaybe "" (targetType ctx o)) True False False along (if along then lastStepsOf ctx o else Nothing) | (o, (root, steps, along)) <- handedOn ]
    -- Entry-time caller-visible targets that aren't there any more on every exit in
    -- this group. They may not have been there at all.
    sure = case endFacts of
        []  -> Set.empty
        fss -> Set.fromList (mapMaybe (fromRoot ctx) (filter (\t -> all (\fs -> goneAt fs t || absentAt fs t) fss) (Set.toList (Set.unions [ gone | Facts{ fGone = gone } <- fss ]))))
    endFacts = [ fs | (fs@Facts{}, _) <- ends ]
    -- Relocated memory returned directly: the caller will test the return
    -- value for null, so export it as a conditional ('fsUnlessNull') free.
    handedOn = [ (o, key) | (Facts{ fRelocated = reloc }, returned) <- ends, Place o [] <- Set.toList returned, Set.member o reloc, Just key <- [freedFromRoot True ctx o] ]
    lefts = [ l | (facts, returned) <- ends, l <- leftoversAt ctx facts (Set.map placeObject returned) ]
    -- Wildcard forms of leftovers that could not be mapped to a
    -- caller-visible parameter path (already reported locally).
    unnamed = Set.fromList [ anyIndex pl | (_, Nothing, _, pl) <- lefts ]
    -- Check that @t@ was neither freed nor modified from its entry defaults
    -- on path @fs@.
    untouched fs@Facts{ fFreed = freedMap, fPoints = pts, fMoved = movedMap } t =
        Map.notMember t freedMap && all (same fs) [pts, movedMap]
      where
        same fs' m = and [ pt == defaultAt ctx fs' (mkPlace t sk) | (sk, pt) <- Map.toList (pmInObject t m) ]
    untouched Unreached _ = True
    -- Get the type name of a freed object. If the target has no type, use the
    -- type reported by the callee. Otherwise, look for a typed pointer to the
    -- object (e.g. after a cast from @void *@).
    freedAs Facts{ fPoints = pts } t d = fromMaybe "" $ listToMaybe $ filter (/= "") $
        maybe [] pure (targetType ctx t)
        ++ [ dgType d ]
        ++ [ ty | (pl, pt) <- pmToList pts, Set.member t (objectsOf pt), Just ty <- [placeType ctx pl >>= pointee (cxEnv ctx)] ]
    freedAs Unreached t d = fromMaybe "" $ listToMaybe $ filter (/= "") $
        maybe [] pure (targetType ctx t) ++ [ dgType d ]

-- | Get the lists from which a callee unlinks a node, if this function gives it
-- its own list and node parameters. No other call may free a node of that list.
-- The node would then still be in the list.
calleeUnlinks :: Ctx Text -> [(Int, Int, Linked)]
calleeUnlinks ctx =
    [ u
    | (f, args) <- cxCallees ctx
    , u <- givenBy f args
    , all (uncurry (onlyUnlinks u)) (cxCallees ctx)
    ]
  where
    givenBy f args =
        [ (j, k, lk)
        | Just su <- [resolvedCallee ctx f args >>= (`Map.lookup` cxDone ctx)]
        , (j', k', lk) <- suUnlinks su
        , Just j <- [ownParam =<< lookup j' (zip [0 ..] args)], Just k <- [ownParam =<< lookup k' (zip [0 ..] args)]
        ]
    ownParam arg = case readPathOf (stripped arg) of
        Just (Path v []) | Set.member v (cxFixed ctx) -> elemIndex v (cxParams ctx)
        _                                             -> Nothing
    onlyUnlinks u@(_, _, lk) f args = u `elem` givenBy f args || and
        [ maybe False (`notElem` [lkNode lk, "void", "uint8_t", "char"]) (lookup i (zip [0 ..] args) >>= nodeGiven ctx)
        | fr <- calleeFreesAt ctx f args, Param i <- [fsRoot fr], null (fsSteps fr) ]

-- | New objects at a function exit. The caller uses this to see which places
-- hold the same object.
data FreshHere = FreshHere
    { frReturned :: Set Target
      -- ^ New objects that are returned.
    , frHeld     :: Map Target [(Root, [Step])]
      -- ^ The places that surely hold each new object. The first one names it.
    , frPlaces   :: [((Root, [Step]), Target)]
      -- ^ All places that may hold a new object.
    , frInside   :: Map [Step] Pointer
      -- ^ Contents of the returned new memory by the steps from the result.
    , frShared   :: Set [Step]
      -- ^ Those of 'frInside' that point to an object held elsewhere, too. We need
      -- those that a constructor takes from the struct of an argument as well.
    , frLinked   :: Set (Root, [Step])
      -- ^ The names of objects that several places hold.
    }

-- | Find the new objects at a function exit. Takes the returned pointers and
-- the values of the caller-visible places.
freshAt :: Ctx Text -> Facts -> Set Place -> [((Root, [Step]), Pointer)] -> FreshHere
freshAt ctx facts returned given = FreshHere
    { frReturned = back
    , frHeld = held
    , frPlaces = [ (key, o) | (key, pt) <- places, o <- newIn pt ]
    , frInside = inside
    , frShared = Set.fromList [ steps | (steps, pt) <- Map.toList inside, surely (Result, steps) pt, any shared (newIn pt) || taken steps pt ]
    , frLinked = Set.fromList [ key | key : _ : _ <- Map.elems held ]
    }
  where
    -- Reallocated memory gets back the old name. If the function returns it,
    -- it's new memory for the caller.
    isNew o = madeHere o || Set.member (Place o []) returned && isRelocated o && isJust (fromRoot ctx o)
    isRelocated o = case facts of
        Facts{}   -> Set.member o (fRelocated facts)
        Unreached -> False
    newIn = filter isNew . Set.toList . objectsOf
    back = Set.filter isNew (Set.map placeObject returned)
    inside = case facts of
        Facts{} -> Map.fromListWith (<>)
            [ (through (map (callerStep ctx) steps), pt)
            | o <- Set.toList back, madeHere o
            , (sk, pt) <- Map.toList (pmInObject o (fPoints facts))
            , let steps = stepKeySteps sk
                  pl = mkPlace o sk
            , not (null steps), fieldCount steps <= maxSummaryFields, holdsPointer (placeType ctx pl) ]
        Unreached -> Map.empty
    places = given ++ [ ((Result, steps), pt) | (steps, pt) <- Map.toList inside ]
    held = Map.map Set.toList (Map.fromListWith (<>) [ (o, Set.singleton key) | (key, pt) <- places, surely key pt, o <- newIn pt ])
    -- A pointer from the struct of an argument. Nobody changes the field later, so the
    -- caller can rely on it. For the argument itself, see 'cxKeeps'.
    taken steps pt = case (steps, Set.toList (ptTargets pt), Set.toList back) of
        ([Deref, Field f], [Place (Stored Stored{} _ 0) []], [o]) -> maybe False (\st -> Set.member (st, f) (cxKept ctx)) (targetType ctx o)
        _ -> False
    shared o = Set.member o back || length (Map.findWithDefault [] o held) > 1

-- | Check whether a place surely holds the one object of its value. An element at
-- an index that the caller can't name isn't one place.
surely :: (Root, [Step]) -> Pointer -> Bool
surely (_, steps) pt = Set.size (objectsOf pt) == 1 && not (any isAnyIndex steps)

-- | Get the names of a new object in a place for the caller. If the place may
-- also hold another object, we use a separate name. Otherwise the caller could
-- think that two places hold the same object when they don't. If the function
-- may return more than one object, the new object also has the name of a place.
freshNames :: FreshHere -> (Root, [Step]) -> Pointer -> Target -> [Fresh]
freshNames fresh key pt o
    | o `notElem` map snd (frPlaces fresh) = []
    | not (surely key pt)                  = [Just key]
    | Set.notMember o (frReturned fresh)   = place
    | Set.size (frReturned fresh) == 1     = [Nothing]
    | otherwise                            = Nothing : place
  where
    place = Just <$> take 1 (Map.findWithDefault [] o (frHeld fresh))

-- | Express all targets of a 'Pointer' as caller-visible 'Source's, with 'Other'
-- for those that cannot be named. Takes the names of new objects.
sourcesOf :: Ctx Text -> Facts -> (Target -> [Fresh]) -> Pointer -> Set Source
sourcesOf ctx facts names value = Set.fromList (concatMap source (Set.toList (ptTargets value)))
  where
    -- Fresh memory copied from unnameable sources is reported as 'New'.
    source (Place o off)
        | fresh@(_ : _) <- names o = case partitionCopies ([ o | not (madeHere o) ] ++ filter (not . madeHere) (Set.toList (copiesOf facts o))) of
            (named, unnamed) -> concat [ [ CopyOf name off' root steps | (root, steps) <- named ] ++ [ New name off' | null named || unnamed ] | name <- fresh ]
        | Stored arrObj (ix : _) 0 <- o, not (isAnyIndex ix), not (null (popCountPlaces ctx facts arrObj)), isPoppedSlot ctx facts arrObj ix =
            maybe [Other] (\(root, steps) -> [FromPopped root steps off']) (fromRoot ctx o)
        | Within ty st u <- o = maybe [Other] (\(root, steps) -> [Beyond root steps ty (map (callerStep ctx) <$> st) off']) (fromRoot ctx u)
        | Frame g <- o, isGlobal ctx g = [AddressOf g off']
        | otherwise = maybe [Other] (\(root, steps) -> [FromStart root steps off']) (fromRoot ctx o)
      where off' = map (callerStep ctx) off
    partitionCopies os = (mapMaybe (fromRoot ctx) os, any (isNothing . fromRoot ctx) os)

-- | Check whether a 'Dangling' mark is conditional on a reallocation target
-- returned by this exit.
unlessNull :: Set Target -> Dangling -> Bool
unlessNull returned = maybe False (`Set.member` returned) . dgUnless

-- | Collect places pointing into freed objects at function exit that remain
-- reachable from parameters, globals, or returned memory. Exclude stack frames,
-- permanently freed objects, and self-referential fields. Return a formatted
-- description, optional caller-visible 'Leaves' entry, 'dgTold' flag, and
-- 'Place'.
leftoversAt :: Ctx Text -> Facts -> Set Target -> [(Text, Maybe Leaves, Bool, Place)]
leftoversAt _ Unreached _ = []
leftoversAt ctx facts returned = nubOrd $
    [ (describePlace ctx pl, (\(root, steps, along) -> Leaves root steps (unlessNull returned d) (dgTold d) along (dgHeld d)) <$> placeFromRootAlongWith callerStep ctx pl, dgTold d, pl)
    | (pl@(Place t _), d) <- candidates
    , not (onStack t)
    , not (goneAt facts t)
    , not (selfPlace ctx pl)
    , not (listLink ctx pl)
    , not (pastCount ctx facts pl)
    , not (poppedPlace pl)
    -- The caller still knows the path to a holder, even if it goes through a
    -- freed object.
    , reachable t || dgHeld d
    ]
    ++ [ (describePlace ctx (Place t []), (\(root, steps, _) -> Leaves root steps (unlessNull returned d) (dgTold d) True (dgHeld d)) <$> freedFromRoot True ctx t, dgTold d, Place t [])
       | (t, d) <- Map.toList (fLeftAlong facts)
       , not (onStack t)
       , not (goneAt facts t)
       , reachable t
       ]
    ++ [ ("&" <> v, Nothing, False, Place (Frame v) [])
       | Frame v <- Set.toList (reach escapeStarts (Set.toList escapeStarts))
       , not (T.null v)
       , Set.member v (cxLocals ctx) || v `elem` cxParams ctx
       ]
  where
    allEntries = pmToList (fPoints facts) ++ pmToList (fMoved facts)
    candidates =
        [ (pl, d) | (pl, pt) <- allEntries, d <- Set.toList (ptDangling pt), not (fromNewer pl pt d) ]
        -- Inherit dangling marks on unwritten places of a reallocated copy
        -- from its source objects.
        ++ [ (pl, d)
           | t <- Map.keys (fCopied facts), let sources = copiesOf facts t
           , (Place o s, pt) <- allEntries, Set.member o sources
           , let pl = Place t s, pmNotMember pl (fPoints facts), d <- Set.toList (ptDangling pt)
           ]
    onStack = \case
        Frame v -> Map.notMember v (envGlobals (cxEnv ctx))
        _       -> False
    poppedPlace = \case
        Place o (ix : _) -> Set.member (o, ix) (fPopped facts)
        _                -> False
    -- Includes globals that only a callee names.
    globals = nubOrd $
        [ g | (Path g [], _) <- cxPlaces ctx, Map.member g (envGlobals (cxEnv ctx)) ]
        ++ [ g | Frame g <- Set.toList (lineages (map (placeObject . fst) allEntries ++ Map.keys (fLeftAlong facts))), isGlobal ctx g ]
    starts = Set.fromList (returnedStruct : map Frame (cxParams ctx ++ globals)) <> returned
    -- Entry-time parameter pointees, globals, and returned targets; avoids
    -- flagging local reassignment of a by-value parameter (@p = &x@).
    escapeStarts = Set.insert returnedStruct returned
        <> Set.fromList [ Stored (Frame p) [] 0 | p <- cxParams ctx ]
        <> Set.fromList [ t | g <- globals, t <- [Frame g, Stored (Frame g) [] 0] ]
    -- Stop walking 'ledFrom' ancestors at any object freed for good.
    alive = takeWhile (not . goneAt facts) . ledFrom
    inside = Map.fromListWith (<>) [ (h, os) | (Place t _, pt) <- allEntries, let os = objectsOf pt, not (Set.null os), h <- alive t ]
    reach seen [] = seen
    reach seen (t : rest) =
        let next = Set.difference (Map.findWithDefault Set.empty t inside <> Map.findWithDefault Set.empty t (fCopied facts)) seen
        in reach (seen <> next) (Set.toList next ++ rest)
    reached = reach starts (Set.toList starts)
    reachable t = any (`Set.member` reached) (alive t)

-- | True when entry-time slot @arrObj[ix]@ has been removed from the live
-- prefix of @arrObj@ on @fs@ (freed without relocation, recorded in 'fPopped',
-- past the count, or overwritten without retaining or copying the original
-- slot into another live slot).
isPoppedSlot :: Ctx Text -> Facts -> Target -> Step -> Bool
isPoppedSlot _ Unreached _ _ = False
isPoppedSlot ctx fs arrObj ix
    | isAnyIndex ix || not (isIndexStep ix) = False
    | otherwise =
        (freedForGood
         || Set.member (arrObj, ix) (fPopped fs)
         || pastCount ctx fs (Place arrObj [ix])
         || overwritten)
        && not copiedToSibling
  where
    isSameElem = \case
        Stored h (ix' : _) 0 -> h == arrObj && ix' == ix
        _                    -> False
    liveCopy t = Set.notMember t (fGone fs) && (t == arrObj || Set.member arrObj (copiesOf fs t))
    freedForGood = goneAt fs arrObj && Set.notMember arrObj (fRelocated fs)
        && null [ () | t <- Map.keys (fCopied fs), Set.member arrObj (copiesOf fs t), not (goneAt fs t) ]
    overwritten =
        let wholeReplaced = Set.notMember 0 (wholeAt fs (Place arrObj [ix])) && not (Set.null (wholeAt fs (Place arrObj [ix])))
            directPtr = pmLookup (Place arrObj [ix]) (fPoints fs)
            slotPts = [ pt | (StepKey (ix' : _), pt) <- Map.toList (pmInObject arrObj (fPoints fs)), ix' == ix ]
            retained = any (any isSameElem . Set.toList . objectsOf) slotPts
        in (wholeReplaced || isJust directPtr) && not retained
    copiedToSibling = or
        [ ix' /= ix && not (pastCount ctx fs (Place o [ix'])) && any isSameElem (Set.toList (objectsOf pt))
        | (o, obj) <- Map.toList (pmByObject (fPoints fs))
        , liveCopy o
        , (StepKey (ix' : _), pt) <- Map.toList obj
        ]

-- | True when @pl@ lies at an array element @arr[ix]@ of a 'safePopPairs'
-- buffer/count pair and every guard conjunction in @facts@ proves
-- @ix >= count@ (so the element is outside the live prefix and cannot be
-- exposed again without being overwritten).
pastCount :: Ctx Text -> Facts -> Place -> Bool
pastCount _ Unreached _ = False
pastCount ctx facts (Place arrObj s)
    | Map.null (cxPopPairs ctx) || isAnyIndex ix = False
    | otherwise = not (null ways) && any isPast (popCountPlaces ctx facts arrObj)
  where
    ix = fromMaybe firstIndex (find isIndexStep (take 1 s))
    ways = Set.toList (fGuards facts)
    isCountPath cpl p = map fst (placesOf ctx facts p) == [cpl]
    isPast cpl = case ix of
        IndexAt q -> isCountPath cpl q
        Index v True ->
            let idx = cxCanonical ctx (Path v [])
            in all (any (relAtLeast cpl idx) . Set.toList) ways
        Index c False | Right (k, rest) <- TR.signed TR.decimal c, T.null rest ->
            all (any (constAtMost cpl k) . Set.toList) ways
        _ -> False
    relAtLeast cpl idx t = case (tkNow t, tkRhs t) of
        (Just lp, Right (Just rp, _))
            | lp == idx, isCountPath cpl rp -> tkOp t `elem` [Equal, AtLeast, Above]
            | rp == idx, isCountPath cpl lp -> tkOp t `elem` [Equal, AtMost, Below]
        _ -> False
    constAtMost cpl k t = case (tkNow t, tkRhs t) of
        (Just lp, Left bound) | isCountPath cpl lp -> case tkOp t of
            Equal  -> bound <= k
            AtMost -> bound <= k
            Below  -> bound - 1 <= k
            _      -> False
        _ -> False

-- | Replace all index steps in a 'Place' with wildcard index @"*"@.
anyIndex :: Place -> Place
anyIndex (Place t s) = Place t (map anyElement s)

-- | Maximum number of field dereferences kept in a single 'Uses' path before
-- widening to @usAlong = True@ (covering everything reachable from the prefix).
maxUseFields :: Int
maxUseFields = 6

-- | Collapse repeated-field or deep 'Uses' paths into broader @usAlong = True@
-- prefixes and drop entries subsumed by a broader prefix.
collapseUses :: [Uses] -> [Uses]
collapseUses = prune . Set.toList . Set.fromList . map cap
  where
    cap (Uses root steps along) =
        let (steps', cut) = go Set.empty 0 steps
            steps'' = if cut then dropWhileEnd (== Deref) steps' else steps'
        in Uses root steps'' (along || cut)
    go _ _ [] = ([], False)
    go seen k (s : rest) = case s of
        Field f
            | Set.member f seen || k >= maxUseFields -> ([], True)
            | otherwise -> let (r, c) = go (Set.insert f seen) (k + 1) rest in (s : r, c)
        _ -> let (r, c) = go seen k rest in (s : r, c)
    prune us = case broad of
        []                -> us
        _ : _ : _ : _ : _ ->
            let broadSet = Set.fromList broad
            in filter (\u -> not (any (\ps -> (ps /= usSteps u || not (usAlong u)) && Set.member (usRoot u, ps) broadSet) (List.inits (usSteps u)))) us
        _                 ->
            filter (\u -> not (any (\(r, ps) -> r == usRoot u && ps `isPrefixOf` usSteps u && (ps /= usSteps u || not (usAlong u))) broad)) us
      where
        broad = [ (usRoot u, usSteps u) | u <- us, usAlong u ]

-- | Like 'placeFromRootWith', truncating paths deeper than 'maxSummaryFields'
-- at the last enclosing pointer within the limit with @along = True@.
placeFromRootAlongWith :: (Ctx Text -> Step -> Step) -> Ctx Text -> Place -> Maybe (Root, [Step], Bool)
placeFromRootAlongWith mapStep ctx (Place t s) = case t of
    Frame v | isGlobal ctx v ->
        let s' = map (mapStep ctx) s
        in Just $ if fieldCount s' <= maxSummaryFields then (Global v, s', False) else (Global v, [], True)
    Frame _ -> Nothing
    _ -> do
        (root, pre, cut) <- fromRootAlongWith mapStep ctx t
        let ext = pre ++ through (map (mapStep ctx) s)
        if cut || fieldCount ext > maxSummaryFields
            then Just (root, pre, True)
            else Just (root, ext, False)

-- | Like 'callerStep', encoding indices using the returned local @rv@ as
-- @"#ret"@.
resultStep :: Text -> Ctx Text -> Step -> Step
resultStep rv ctx = \case
    Index v True | v == rv -> resultIndex
    x -> callerStep ctx x

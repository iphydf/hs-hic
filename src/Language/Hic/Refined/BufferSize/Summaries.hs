{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}
{-# LANGUAGE TupleSections     #-}

-- | Summaries of functions for their callers.
module Language.Hic.Refined.BufferSize.Summaries
    ( paramSteps
    , initialiserFields
    , summaryFailures
    , Analysed (..)
    , Summary (..)
    , analysedWith
    , analysedFn
    ) where

import           Control.Monad                             (guard, mfilter)
import           Control.Monad.Identity                    (Identity (..))
import           Data.Containers.ListUtils                 (nubOrd)
import           Data.Fix                                  (Fix (..), unFix)
import           Data.Foldable                             (toList)
import           Data.List                                 (elemIndex,
                                                            isPrefixOf, nub,
                                                            partition)
import qualified Data.List                                 as List
import           Data.Map.Strict                           (Map)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (catMaybes,
                                                            fromMaybe, isJust,
                                                            isNothing,
                                                            listToMaybe,
                                                            mapMaybe,
                                                            maybeToList)
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import qualified Data.Text                                 as T
import           Language.Cimple                           (Lexeme (..),
                                                            NodeF (..))
import qualified Language.Cimple                           as C
import           Language.Cimple.Pretty                    (showNodePlain)
import           Language.Hic.Core.AstUtils                (getAlexPosn)
import           Language.Hic.Core.DataFlow                (CFG, CFGNode (..),
                                                            endsInReturn,
                                                            fixpoint)
import           Language.Hic.Refined.BufferSize.Callbacks (fieldAt)
import           Language.Hic.Refined.BufferSize.Checks
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Flow
import           Language.Hic.Refined.BufferSize.Functions
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.BufferSize.Transfer
import           Language.Hic.Refined.Effects              (callEffects,
                                                            mayChange,
                                                            releasedAt,
                                                            targetsOf)

-- | Replace variable indices in path steps with parameter-position indices
-- (@#k@), failing if any variable index is not a parameter.
paramSteps :: Map Text Int -> [Step] -> Maybe [Step]
paramSteps params = traverse $ \case
    Index i True -> (\k -> Index ("#" <> T.pack (show k)) True) <$> Map.lookup i params
    st -> Just st

-- | Apply 'resultBounds' to an immutable call-result local at a @return@ site,
-- assuming it's non-negative unless it's already known to be @<= -1@.
-- Only uses arguments where @steady@ holds.
returnedCall :: FunctionCtx Text -> (Text -> Bool) -> Text -> Facts -> Facts
returnedCall _ _ _ Unreached = Unreached
returnedCall ctx steady v facts = case Map.lookup v (fcCallVars ctx) of
    Just (f, args, casts) | not (upperLinAtMost facts (-1) (linVar v)) ->
        resultBounds ctx steady v f args casts (addIneq (linVar v) facts)
    _ -> facts

-- | Possible callee names for a call expression: the named function for a
-- direct call, or all 'targetsOf' the function pointer type otherwise.
calleesOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
calleesOf = calleesWith targetsOf

analyse :: Function -> CFG Text Facts
analyse fn =
    let cfg = Map.adjust (\nd -> nd { cfgInFacts = fnInit fn, cfgOutFacts = fnInit fn }) 0 (fnCfg fn)
    in fst (runIdentity (fixpoint flow (fnName fn) cfg))
  where
    flow = Flow (fnCtx fn)

-- | Facts for every statement in the CFG. The facts hold at the start of the
-- statement and at every read in it ('duringStmt').
statementFacts :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))]
statementFacts fn cfg = concatMap block (Map.elems cfg)
  where
    block node = [ (duringStmt (fnCtx fn) facts stmt, stmt)
                 | (facts, stmt) <- zip (cfgInFacts node : cfgSteps node) (cfgStmts node) ]

-- | Minimum element count across all reachable non-null return statements.
returnSize :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Integer
returnSize fn stmts =
    let sizes = [ size >>= lowerBound facts
                | (facts, Fix (Return (Just e))) <- stmts
                , facts /= Unreached
                , let size = sizeOf (fnCtx fn) facts e
                , size /= Just NullPointer ]
    in if null sizes then Nothing else minimum <$> sequence sizes

-- | Whether a function may return a pointer without an element left.
returnsEnd :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe ()
returnsEnd fn stmts = guard (or [ mayBeAtEnd (fnCtx fn) facts e | (facts, Fix (Return (Just e))) <- stmts ])

-- | Find a non-constant linear combination of unmodified integer parameters
-- that lower-bounds the returned buffer size across all reachable non-null
-- returns (requiring every non-null return to have a known size).
returnSized :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Lin
returnSized fn stmts = listToMaybe
    [ l
    | complete
    , l <- nub (mapMaybe (\(fs, base) -> byPosition fn (normalise fs base)) sized)
    , not (Map.null (linVars l))
    , Just named <- [traverse nameOf (Map.toList (linVars l))]
    , let here = Lin (Map.fromList named) (linConst l)
    , all (\(fs, base) -> lowerLinAtLeast fs 0 (base `linMinus` here)) sized
    ]
  where
    returns = [ (facts, sizeOf (fnCtx fn) facts e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached ]
    sized = [ (fs, base) | (fs, Just (Size base)) <- returns ]
    -- Require every non-null return to have a known size.
    complete = all (\(_, sz) -> isJust sz) returns
    nameOf (v, n) = do
        k <- parseParamIndex v
        p <- listToMaybe (drop k (fnArgs fn))
        return (p, n)

-- | If every reachable non-null return points into the same pointer parameter
-- @k@ at the same offset (a linear expression in unmodified parameters),
-- return @(k, offset)@.
returnInto :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Int, Lin)
returnInto fn stmts = case nub <$> traverse into returns of
    Just [r] -> Just r
    _        -> Nothing
  where
    ctx = fnCtx fn
    returns = [ (facts, e) | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached, sizeOf ctx facts e /= Just NullPointer ]
    into (fs, e) = do
        (o, off, _) <- cursorOf ctx fs e
        -- Match the parameter with entry buffer origin @o@.
        k <- listToMaybe [ k | (k, p) <- zip [0 ..] (fnArgs fn), arrayOrigin p == o ]
        l <- byPosition fn (normalise fs off)
        return (k, l)

-- | Hull of return value ranges across all reachable returns of an
-- integer-returning function.
returnRange :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Range
returnRange fn stmts = case Map.lookup (fnName fn) (envFunctions env) >>= integerType env . sigReturn of
    Just t ->
        case [ returned facts t e | (facts, Fix (Return (Just e))) <- stmts, facts /= Unreached ] of
            []     -> Nothing
            r : rs -> Just (foldr hull r rs)
    Nothing -> Nothing
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- Tighten with relational inequalities (e.g. a count bounded by a loop
    -- index).
    returned facts t e =
        let r = convertedRange ctx facts (Just t) e
        in maybe r (\l -> intersectRange r (rangeOfLin (typedFacts ctx facts l) l)) (convertedForm ctx facts (Just t) e)

-- | Map each integer parameter position @k@ to an offset @d@ such that every
-- non-negative return is at most @param_k + d@, omitting trivial bounds that
-- do not constrain the return type below its maximum.
returnAtMost :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMost fn = returnAtMostBut fn (const False)

-- | Map each unmodified integer parameter position @k@ to an offset @d@ such
-- that every non-negative return is at least @param_k + d@, requiring an exact
-- linear form at each non-negative return.
returnAtLeast :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtLeast fn values0 = case values0 of
    Just (t, values) ->
        let returns = [ r | r@(_, iv, _) <- values, maybe True (>= 0) (rHigh (ivRange iv)) ]
            -- The return type may cut off a value, which makes it smaller.
            less p (facts, _, v) = case [ lowerLin facts (l `linMinus` linVar p) | l <- toList (exactForm (convertRelated ctx facts (Just t) v)) ] >>= toList of
                [] -> Nothing
                ds -> Just (maximum ds)
        in if null returns then Map.empty else Map.fromList
            [ (k, d)
            | (k, p) <- zip [0 ..] (fnArgs fn)
            , isJust (Map.lookup p (fcTypes ctx) >>= integerType env)
            , Map.member p (fnParams fn)
            , Just d <- [minimum <$> traverse (less p) returns]
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Unmodified parameter position @k@ such that every reachable return is
-- @< param_k@ (when @param_k >= 1@) or @0@: a 'callBelow' call, an unsigned
-- remainder @x % param_k@, or a literal @0@. At least one isn't the literal.
returnBelow :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe Int
returnBelow fn stmts = do
    [k] <- nub . catMaybes <$> sequence [ below e | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached ]
    Just k
  where
    ctx = fnCtx fn
    param x = case stripped x of
        Fix (VarExpr (L _ _ p)) -> Map.lookup p (fnParams fn)
        _                       -> Nothing
    unsigned x = maybe False (not . itSigned) (exprType ctx x >>= integerType (fcEnv ctx))
    -- 'Just' 'Nothing' for the literal 0, which is fine for any parameter.
    below e = case stripped e of
        Fix (LiteralExpr C.Int (L _ _ "0")) -> Just Nothing
        Fix (TernaryExpr _ a b) -> case (,) <$> below a <*> below b of
            Just (Nothing, k)      -> Just k
            Just (k, Nothing)      -> Just k
            Just (k, k') | k == k' -> Just k
            _                      -> Nothing
        Fix (BinaryExpr a C.BopMod b) | unsigned a, unsigned b -> Just <$> param b
        Fix (FunctionCall f args) -> do
            j <- callBelow ctx f
            x : _ <- Just (drop j args)
            Just <$> param x
        _ -> Nothing

-- | For an unsigned-returning function that can return its type maximum @k@ as
-- a "none" sentinel, return @(k, bounds)@ where @bounds@ holds for all
-- non-sentinel returns.
returnAtMostUnless :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe (Integer, Map Int Integer)
returnAtMostUnless fn values0 = do
    (t, values) <- values0
    guard (not (itSigned t))
    k <- rHigh (itHolds t)
    guard (any (\(_, iv, _) -> ivRange iv == exactly k) values)
    let most = returnAtMostBut fn (== exactly k) values0
    (k, most) <$ guard (not (Map.null most))

-- | Like 'returnAtMost', but ignore returns with ranges matching @but@.
returnAtMostBut :: Function -> (Range -> Bool) -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map Int Integer
returnAtMostBut fn but values0 = case values0 of
    Just (t, values) ->
        let returns = [ r | r@(_, iv, _) <- values, maybe True (>= 0) (rHigh (ivRange iv)), not (but (ivRange iv)) ]
            -- A non-negative pre-conversion value upper-bounds its converted
            -- result.
            uppers facts iv v = upperForms facts iv ++ (if maybe False (>= 0) (rLow (ivRange v)) then upperForms facts v else [])
            more p (facts, iv, v) = case catMaybes [ upperLin (typedFacts ctx facts l) l | u <- uppers facts iv v, let l = u `linMinus` linVar p ] of
                [] -> Nothing
                ds -> Just (minimum ds)
        in if null returns then Map.empty else Map.fromList
            [ (k, d)
            | (k, p) <- zip [0 ..] (fnArgs fn)
            , Just pt <- [Map.lookup p (fcTypes ctx) >>= integerType env]
            -- For modified parameters, compare against their entry snapshot.
            , let given = if Map.member p (fnParams fn) then p else entryVar p
            , Just d <- [maximum <$> traverse (more given) returns]
            , Just lo <- [rLow (itHolds pt)]
            , Just hi <- [rHigh (itCanHold t)]
            , lo + d < hi
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Map each tracked integer path rooted at an unmodified parameter to the
-- maximum offset @d@ such that every return is at most @path + d@.
returnAtMostPlaces :: Function -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Map ParamPlace Integer
returnAtMostPlaces fn values0 = case values0 of
    Just (_, values) ->
        let returns = [ (facts, iv) | (facts@Facts{}, iv, _) <- values ]
            more v (facts0, iv) = let facts = withRange ctx v facts0 in case catMaybes [ upperLin facts (u `linMinus` linVar v) | u <- upperForms facts iv ] of
                [] -> Nothing
                ds -> Just (minimum ds)
        in if null returns then Map.empty else Map.fromList
            [ (ParamPlace k steps', d)
            | (v, info) <- Map.toList (fcPaths ctx)
            , let Path root steps = piPath info
            , Just k <- [Map.lookup root (fnParams fn)]
            , not (null steps)
            , Just steps' <- [paramSteps (fnParams fn) steps]
            , isJust (piType info >>= integerType env)
            , Just d <- [maximum <$> traverse (more v) returns]
            ]
    Nothing -> Map.empty
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Parameter-rooted buffer places written by this function (directly or via a
-- 'countedBy' call) that hold at least as many elements as the function
-- returns at every return site (or where the return is @<= 0@ or forwarded
-- directly from such a call).
returnCounted :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)]) -> [ParamPlace]
returnCounted fn stmts values0 = case values0 of
    Just (t, values@(_ : _))
        | any (\(_, iv, _) -> not (maybe False (<= 0) (rHigh (ivRange iv)))) values ->
            let returns = zip [ e | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached ] values
            in [ pl | pl <- nubOrd (Map.keys named ++ concat [ forwarded (const True) fe args | Fix (FunctionCall fe args) <- body ])
                    , all (counts t pl) returns ]
    _ -> []
  where
    ctx = fnCtx fn
    body = subnodes (fnDefn fn)
    -- Parameter-rooted places assigned directly or populated by a 'countedBy'
    -- call.
    named = Map.fromList
        [ (pl, n)
        | n <- [ n | Fix (AssignExpr lhs C.AopEq _) <- body, Just n <- [placeOf ctx lhs] ]
            ++ concat [ countedBy ctx (const True) fe args | Fix (FunctionCall fe args) <- body ]
        , Just pl <- [paramPlace fn n]
        ]
    -- Translate callee 'countedPlaces' into this function's parameter places.
    forwarded right fe args =
        [ ParamPlace k' steps''
        | ParamPlace k steps <- countedPlaces ctx right fe
        , Fix (VarExpr (L _ _ p)) : _ <- [drop k args]
        , Just k' <- [Map.lookup p (fnParams fn)]
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | unchangeable ctx i -> Just i
                                           _ -> Nothing) steps]
        , Just steps'' <- [paramSteps (fnParams fn) steps']
        ]
    counts t pl (e, (fs, iv, v)) =
        maybe False (<= 0) (rHigh (ivRange iv))
        || maybe False (\n -> any (room fs n) (forms iv v)) (Map.lookup pl named)
        || case unParen e of
            Fix (FunctionCall fe args) -> pl `elem` forwarded (== Just t) fe args
            _                          -> False
    -- Exact returned form, plus non-negative pre-conversion form (an upper
    -- bound).
    forms iv v = maybeToList (exactForm iv) ++ [ l | maybe False (>= 0) (rLow (ivRange v)), Just l <- [exactForm v] ]
    room fs n l = case fs of
        Facts{fPointers = ps}
            | Just (Pointer _ (Size base)) <- Map.lookup n ps ->
                lowerLinAtLeast fs 0 (base `linMinus` linVar (offsetVar n) `linMinus` l)
        _ -> False

-- | Collect negative failure return ranges when every other return is provably
-- non-negative before conversion.
returnFailures :: Maybe (IntType, [(Facts, IntValue, IntValue)]) -> Maybe [Range]
returnFailures values0 = do
    (_, values) <- values0
    let failure (_, iv, v)
            | maybe False (< 0) (rHigh (ivRange iv)) = Just [ivRange iv]
            | maybe False (>= 0) (rLow (ivRange v)) = Just []
            | otherwise = Nothing
    nub . concat <$> traverse failure values

-- | Return values for an integer-returning function: @(returnType, list)@
-- where each entry is @(facts, convertedValue, rawValue)@ across reachable
-- returns (stripping an explicit cast to @returnType@ for @rawValue@).
returnValues :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (IntType, [(Facts, IntValue, IntValue)])
returnValues fn stmts = do
    t <- Map.lookup (fnName fn) (envFunctions env) >>= integerType env . sigReturn
    return (t, [ (facts', convertValue ctx facts' (Just t) v, v)
               | (facts, Fix (Return (Just e))) <- stmts
               , facts /= Unreached
               , let (facts', v) = returned t facts (stripCast t e) ])
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- Evaluate a returned call after applying its transfer effects and
    -- post-call 'placesReturnedAtMost' bounds (mirroring 'setInt'); for an
    -- immutable call-result local, apply 'returnedCall'.
    returned t facts e = case unParen e of
        call@(Fix FunctionCall{}) ->
            let after = transferStmt ctx facts (Fix (ExprStmt call))
                v = intValue ctx after call
            in (after, v { ivAtMost = ivAtMost v ++ [ u | (u, rt) <- placesReturnedAtMost ctx call, rt == Just t ] })
        Fix (VarExpr (L _ _ v)) | Map.member v (fcCallVars ctx) ->
            let after = returnedCall ctx (`Map.member` fnParams fn) v facts
            in (after, intValue ctx after e)
        _ -> (facts, intValue ctx facts e)
    stripCast t e = case unParen e of
        Fix (CastExpr ty x) | integerType env (typeOfDecl ty) == Just t -> x
        _                                                               -> e

-- | Non-null buffer element lower bounds stored into struct pointer fields via
-- assignments or struct initialisers ('Nothing' when mutated indirectly or
-- address-taken). A store through an out-parameter in 'envOutFields' is a store
-- into each field given to it.
fieldStores :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Maybe Integer)]
fieldStores fn stmts =
    [ (key, size)
    | (facts, stmt) <- stmts
    , facts /= Unreached
    , (key, mRhs) <- [ (key, mRhs)
                     | let exprs = statementExprs stmt
                           given = [ x | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- exprs, Map.notMember g (fcTypes ctx)
                                       , (k, a) <- zip [0 ..] args, Map.member (g, k) (envOutFields (fcEnv ctx))
                                       , Fix (UnaryExpr C.UopAddress x) <- [stripped a] ]
                     , (lhs, mRhs) <- concatMap (writes given) exprs
                     , key <- maybeToList (fieldKey ctx lhs) ++ outFields lhs
                     , maybe False (\t -> ctPointers t > 0 && null (ctDims t)) (exprType ctx lhs) ]
                  ++ concat [ initialiserFields (fcEnv ctx) (exprType ctx) ty ini | (ty, ini) <- concatMap initialised (statementExprs stmt) ]
    , let rhsSize = mRhs >>= sizeOf ctx facts
    , rhsSize /= Just NullPointer
    , let size = rhsSize >>= lowerBound facts
    ]
  where
    ctx = fnCtx fn
    -- Only inspect non-array struct variable initialisers and compound
    -- literals.
    initialised (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl ty _ dims)) (Just ini@(Fix InitialiserList{})) -> [(typeOfDecl ty, ini <$ guard (null dims))]
        CompoundLiteral ty ini@(Fix InitialiserList{}) -> [(typeOfDecl ty, Just ini)]
        _ -> []
    outFields lhs = case stripped lhs of
        Fix (UnaryExpr C.UopDeref x) | Fix (VarExpr (L _ _ p)) <- stripped x, Just k <- elemIndex p (fnArgs fn) ->
            Set.toList (Map.findWithDefault Set.empty (fnName fn, k) (envOutFields (fcEnv ctx)))
        _ -> []
    writes given (Fix node) = case node of
        UnaryExpr C.UopAddress x | x `elem` given -> []
        AssignExpr lhs C.AopEq rhs                -> [(lhs, Just rhs)]
        AssignExpr lhs _ _                        -> [(lhs, Nothing)]
        UnaryExpr C.UopIncr x                     -> [(x, Nothing)]
        UnaryExpr C.UopDecr x                     -> [(x, Nothing)]
        UnaryExpr C.UopAddress x                  -> [(x, Nothing)]
        _                                         -> []

-- | Collect @(fieldKey, actualRange, optimisticRange)@ for every integer field
-- a function modifies via direct stores, inlined 'envParamStores' calls, or
-- whole-struct copies into held arrays. A store provably @<=@ the prior field
-- value contributes only a lower bound. The optimistic range also assumes
-- unsigned decrements do not wrap.
fieldRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> [(Facts, Call)] -> [((Text, Text), Range, Range)]
fieldRanges fn stmts calls =
    [ (key, actual, if takenDown facts lhs value && rLow (itCanHold t) == Just 0 then exactly 0 else actual)
    | (facts0, stmt) <- stmts
    , facts0 /= Unreached
    , let facts = countedDown ctx facts0 stmt
    , (lhs, value) <- concatMap stored (statementExprs stmt)
    , not (leftToCallers (fnName fn) lhs value)
    , Just key <- [heldKey ctx lhs]
    , Just t <- [exprType ctx lhs >>= integerType (fcEnv ctx)]
    , let actual = maybe (itCanHold t) (given facts lhs . convertValue ctx facts (Just t) . intValue ctx facts) value
    ]
    -- Inline field stores performed by closed direct callees in
    -- 'envParamStores' at their call sites so held-array keys stay separate.
    ++ (if Map.null (envParamStores env) then [] else
       [ (key, r, r)
       | (fs@Facts{}, (Fix (VarExpr (L pos _ g)), args)) <- calls
       , Map.notMember g (fcTypes ctx)
       , givesCallers g
       , (f, j, k) <- Map.findWithDefault [] g (envParamStores env)
       , Just to <- [lookup j (zip [0 ..] args)]
       , Just from <- [lookup k (zip [0 ..] args)]
       , let place = Fix (PointerAccess to (L pos C.IdVar f))
       , Just key <- [heldKey ctx place]
       , Just t <- [exprType ctx place >>= integerType env]
       , let r = convertedRange ctx fs (Just t) from
       ])
    -- Propagate integer field ranges for whole-struct assignments into held
    -- arrays (0 for zeroed sources; skipped when source and destination share
    -- the same key).
    ++ (if Set.null (envHeld env) then [] else
       [ (to, r, if known then r else exactly 0)
       | (facts, stmt) <- stmts
       , facts /= Unreached
       , Fix (AssignExpr lhs C.AopEq rhs) <- statementExprs stmt
       , Just t <- [resolveType env <$> exprType ctx lhs]
       , ctPointers t == 0, null (ctDims t)
       , let st = ctName t
       , any ((== st) . fst) (Set.toList (envHeld env))
       , Just fields <- [Map.lookup st (envStructs env)]
       , (f, ft) <- Map.toList fields
       , Just it <- [integerType env ft]
       , let field x = Fix (MemberAccess x (L (C.AlexPn 0 0 0) C.IdVar f))
       , Just to <- [heldKey ctx (field lhs)]
       , let from = heldKey ctx (field rhs)
       , from /= Just to
       , let srcRange = from >>= (`Map.lookup` envFieldRanges env)
             known = zeros rhs || isJust srcRange
             r | zeros rhs = exactly 0
               | otherwise = fromMaybe (itCanHold it) srcRange
       ])
  where
    env = fcEnv ctx
    through = Set.fromList (concat (Map.elems (envThrough env)))
    -- True when every call to @g@ is visible and direct, so its
    -- 'envParamStores' writes can be attributed at call sites instead.
    givesCallers g = Set.member g (envClosed env) && Set.notMember g through
    leftToCallers name lhs value = givesCallers name && case (unFix (unParen lhs), unParen <$> value) of
        (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f), Just (Fix (VarExpr (L _ _ q)))) ->
            or [ f' == f && lookup j (zip [0 ..] (fnArgs fn)) == Just p && lookup k (zip [0 ..] (fnArgs fn)) == Just q
               | (f', j, k) <- Map.findWithDefault [] name (envParamStores env) ]
        _ -> False
    zeros (Fix x) = case x of
        ParenExpr y                         -> zeros y
        CastExpr _ y                        -> zeros y
        CompoundLiteral _ y                 -> zeros y
        InitialiserList ys                  -> all zeros ys
        LiteralExpr C.Int (L _ _ "0")       -> True
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        VarExpr (L _ _ v)                   -> Set.member v (envZeroConsts env) && Map.notMember v (fcTypes ctx)
        _                                   -> False
    takenDown facts lhs = \case
        Just (Fix (BinaryExpr x C.BopMinus k)) -> isJust (pathOf lhs) && pathOf x == pathOf lhs && maybe False (>= 0) (rLow (rangeOf ctx facts k))
        _ -> False
    ctx = fnCtx fn
    stored (Fix node) = case node of
        AssignExpr lhs C.AopEq rhs    -> [(lhs, Just rhs)]
        AssignExpr lhs C.AopPlus rhs  -> [(lhs, Just (Fix (BinaryExpr lhs C.BopPlus rhs)))]
        AssignExpr lhs C.AopMinus rhs -> [(lhs, Just (Fix (BinaryExpr lhs C.BopMinus rhs)))]
        AssignExpr lhs _ _            -> [(lhs, Nothing)]
        UnaryExpr C.UopIncr x         -> [(x, Just (Fix (BinaryExpr x C.BopPlus one)))]
        UnaryExpr C.UopDecr x         -> [(x, Just (Fix (BinaryExpr x C.BopMinus one)))]
        UnaryExpr C.UopAddress x      -> [(x, Nothing)]
        _                             -> []
    one = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "1"))
    given facts lhs iv
        | Just (n, _) <- trackedPath ctx lhs
        , Just l <- exactForm iv
        , lowerLinAtLeast facts 0 (linVar n `linMinus` l)
        , Just lo <- rLow (ivRange iv) = exactly lo
        | otherwise = ivRange iv

-- | Integer field ranges of each freshly allocated struct ('freshObjects') at
-- every point where the pointer escapes (returned, stored, or passed to a
-- non-releasing call; see 'releasedAt'). Unreferenced fields default to 0.
madeFields :: Function -> [(Facts, C.Node (Lexeme Text))] -> [((Text, Text), Range)]
madeFields fn stmts =
    [ ((st, f), maybe (exactly 0) (\n -> placeRange ctx n facts) (placeName ctx (Path v [Deref, Field f])))
    | (v, st) <- Map.toList (fcFresh ctx)
    , let fields = [ f | (f, ft) <- maybe [] Map.toList (Map.lookup st (envStructs env)), isJust (integerType env ft) ]
    , not (null fields)
    , (facts, stmt) <- stmts
    , facts /= Unreached
    , letGo v stmt
    , f <- fields
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    isV v x = case stripped x of
        Fix (VarExpr (L _ _ w)) -> w == v
        _                       -> False
    -- A bare boolean test on @v@ checks nullability, not escape.
    letGo v stmt = not (isV v stmt) && goesOut v stmt
    goesOut v (Fix node) = case node of
        VarExpr (L _ _ w) -> w == v
        PointerAccess b _ | isV v b -> False
        MemberAccess (Fix (UnaryExpr C.UopDeref b)) _ | isV v b -> False
        BinaryExpr a op b | isJust (comparison op) -> any (\x -> not (isV v x) && goesOut v x) [a, b]
        UnaryExpr C.UopNot x | isV v x -> False
        SizeofExpr _ -> False
        AssignExpr lhs _ rhs | isV v lhs -> goesOut v rhs
        VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) (Just rhs) | w == v -> goesOut v rhs
        FunctionCall f args -> goesOut v f || or
            [ if isV v a then not (isAssume f || releasedAt (fcSummaries ctx) (fcTypes ctx) f k) else goesOut v a
            | (k, a) <- zip [0 ..] args ]
        _ -> any (goesOut v) (toList node)

-- | Extract @(structFieldKey, maybeExpr)@ for pointer fields populated by a
-- struct initialiser list (matching fields in declaration order and recursing
-- into nested structs). Zero initialisers and omitted fields yield @nullptr@
-- and are skipped. @typeOf@ gives the type of an expression.
initialiserFields :: Env -> (C.Node (Lexeme Text) -> Maybe CType) -> CType -> Maybe (C.Node (Lexeme Text)) -> [((Text, Text), Maybe (C.Node (Lexeme Text)))]
initialiserFields env typeOf ty = go Set.empty (resolveType env ty)
  where
    go seen t mIni
        | ctPointers t > 0 || Set.member (ctName t) seen = []
        | Just ini <- mIni, zeroInitialiser ini = []
        | Just (Fix (InitialiserList es)) <- mIni
        , Just given <- fieldsGiven env typeOf t es = concat
            [ if ctPointers ft > 0 && null (ctDims ft) then [((ctName t, f), Just e)]
              else go (Set.insert (ctName t) seen) ft { ctDims = [] } (e <$ guard (null (ctDims ft)))
            | (f, ft, Just e) <- given
            ]
        | otherwise = concat
            [ if ctPointers ft > 0 && null (ctDims ft) then [((ctName t, f), Nothing)] else go (Set.insert (ctName t) seen) ft { ctDims = [] } Nothing
            | (f, ft0) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
            , let ft = resolveType env ft0
            ]

-- | Collect all statement check failures (full 'checkStmt') for closed or
-- directly-called functions. Used by 'smallerNeeds' so a reduced 'envNeeds'
-- cannot introduce any new diagnostic, including error-only checks.
summaryFailures :: Function -> [(Facts, C.Node (Lexeme Text))] -> [Failure]
summaryFailures fn stmts
    | fnClosed fn || fnDirect fn = concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ]
    | otherwise = []

-- | Negative map key encoding per-element needs of pointer-array parameter
-- @k@, distinct from direct parameter keys in 'needsOf'.
eachKey :: Int -> Int
eachKey k = negate k - 1

-- | Infer caller buffer-size requirements for a function with known call sites
-- ('fnDirect') from its check failure deficits, expressed in unmodified
-- parameter positions (@#k@).
needsOf :: Function -> [Failure] -> Map Int [Lin]
needsOf fn failures
    | not (fnDirect fn) = Map.empty
    | otherwise = Map.map pruneNeeds $ Map.fromListWith (++)
        [ (k, [need'])
        | fl <- failures
        , Just (size, needed) <- [flDeficit fl]
        , (k0, p) <- zip [0 ..] (fnArgs fn)
        , (k, sz) <- [(k0, sizeName p), (eachKey k0, eachName p)]
        , Map.lookup sz (linVars size) == Just 1
        , let need = needed `linMinus` (size `linMinus` linVar sz)
        , Just need' <- [byPosition fn need]
        ]

-- | Find the pointer parameters that need at least one element. We assume that
-- every pointer without a length has a first element ('paramFacts'), so no
-- check fails in the function and we have to check the callers. A function may
-- only use the element if an integer parameter isn't 0.
usesFirst :: Function -> [(Facts, C.Node (Lexeme Text), [(Facts, Bool, C.Node (Lexeme Text))])] -> Map Int (Set.Set Int)
usesFirst fn evalStmts
    | not (fnDirect fn) || Map.null unsized = Map.empty
    | otherwise = Map.fromListWith Set.intersection
        [ (k, Set.fromList [ j | (q, j) <- integers, lowerLinAtLeast fs 1 (linVar q) ])
        | (_, _, evaluated) <- evalStmts
        , (fs, addr, e) <- evaluated
        , p <- used fs addr (unFix e)
        , Just (o, off, Size base) <- [cursorOf ctx fs p]
        , Just (k, whole) <- [Map.lookup o unsized]
        , base == whole
        , upperLinAtMost fs 0 off
        ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    unsized = Map.fromList
        [ (arrayOrigin p, (k, whole))
        | (k, p) <- zip [0 ..] (fnArgs fn)
        , let whole = linVar (sizeName p)
        , Just t <- [resolveType env <$> Map.lookup p (fcTypes ctx)], ctPointers t > 0, null (ctDims t)
        , Facts{fPointers = ps} <- [fnStart fn]
        , Just (Pointer _ (Size base)) <- [Map.lookup p ps], base == whole
        ]
    integers = [ (q, j) | (q, j) <- Map.toList (fnParams fn), isJust (Map.lookup q (fcTypes ctx) >>= integerType env) ]
    used fs addr = \case
        UnaryExpr C.UopDeref p | not addr -> [p]
        PointerAccess p _ -> [p]
        ArrayAccess a i | not addr, maybe False (<= 0) (rHigh (rangeOf ctx fs i)) -> [a]
        -- After this store, other code may use the pointer without a known
        -- size.
        AssignExpr lhs C.AopEq rhs | maybe False isPointerType (exprType ctx lhs), leaves lhs -> [rhs]
        FunctionCall f args | Just (name, sig) <- signatureOf ctx f ->
            [ arg
            | (k, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
            , Map.member k (obligedOf env envUsesFirst (Map.unionWith Set.intersection) Map.empty name)
                || any ((== Just 1) . rHigh) (take 1 (ctDims (resolveType env (paramType param))))
                || or [ maybe False (\most -> most > 0 && most <= oneOf param arg) (rHigh (convertedRange ctx fs (paramInt env sig j) n))
                      | Just j <- [paramLength param], n <- take 1 (drop j args) ]
            ]
        _ -> []
    leaves lhs = case placeOf ctx lhs of
        Just n  -> maybe False piOutlives (Map.lookup n (fcPaths ctx)) && not (isPairMember ctx n)
        Nothing -> maybe True (\(st, f) -> f `notElem` map fpBuffer (Map.findWithDefault [] st (envPairs env))) (fieldKey ctx (unParen lhs))
    -- Get the length of one element, as the called function counts it.
    oneOf param arg = fromMaybe 1 $ do
        t <- resolveType env <$> exprType ctx arg
        guard (isPointerType t && isByteType env (elementOf (resolveType env (paramType param))))
        rHigh (typeBytes env (elementOf t))

-- | Rewrite a linear expression over unmodified parameters to use 0-based
-- @#k@ position keys.
byPosition :: Function -> Lin -> Maybe Lin
byPosition fn (Lin vars c) = (`Lin` c) . Map.fromList <$> traverse (\(v, n) -> (\k -> ("#" <> T.pack (show k), n)) <$> Map.lookup v (fnParams fn)) (Map.toList vars)

-- | Hull of unmodified parameter ranges across all reachable @return true@
-- sites of a @bool@-returning function, reusing precomputed 'succeededFacts'.
trueRanges :: Function -> Maybe [Facts] -> Maybe (Map Int Range)
trueRanges fn succeeded = do
    sig <- Map.lookup (fnName fn) (envFunctions (fcEnv (fnCtx fn)))
    guard (resolveType (fcEnv (fnCtx fn)) (sigReturn sig) == CType "bool" 0 [])
    trues <- succeeded
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange (fnCtx fn) p fs | fs <- trues ])
        | (p, k) <- Map.toList (fnParams fn) ]

-- | Hull of unmodified integer parameter ranges across all reachable non-null
-- return sites of a pointer-returning function.
nonNullRanges :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe (Map Int Range)
nonNullRanges fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    guard (isPointerType (resolveType env (sigReturn sig)))
    let returns = [ fs | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, not (isNullptr e) ]
    guard (not (null returns))
    return $ Map.filter (/= unknownRange) $ Map.fromList
        [ (k, foldr1 hull [ placeRange ctx p fs | fs <- returns ])
        | (p, k) <- Map.toList (fnParams fn), isJust (Map.lookup p (fcTypes ctx) >>= integerType env) ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Get the facts after a function returned the value of @e@ if the condition @c@
-- holds for the value.
returnedWhere :: FunctionCtx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Facts -> Facts
returnedWhere ctx e c facts
    | changesNothing e = narrow ctx True c facts
    | otherwise = narrowAfter ctx True c (transferStmt ctx facts (Fix (ExprStmt e)))

-- | Collect narrowed 'Facts' at every reachable return site of a
-- @bool@-returning function where the returned expression can be true.
trueFacts :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [Facts]
trueFacts fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    guard (resolveType env (sigReturn sig) == CType "bool" 0 [])
    let trues = [ fs' | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, rangeOf ctx fs e /= exactly 0
                      , let fs' = returnedWhere ctx e e fs, fs' /= Unreached ]
    trues <$ guard (not (null trues))
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Linear lower bounds over unmodified integer parameters and
-- parameter-rooted paths that hold at every success return ('succeededFacts').
madeSums :: Function -> [Text] -> Maybe [Facts] -> Maybe [(Map ParamPlace Integer, Integer)]
madeSums fn stored = fmap (\facts -> placeSums fn stored (const True) facts ++ placeBounds fn facts)

-- | Find sums that hold at every success return if they did at the start
-- ('envKeptSums'). Some of the returns leave the number alone, and the others make
-- sure of the sum.
keptSums :: Function -> [Text] -> Maybe [Facts] -> Maybe [(ParamPlace, Map ParamPlace Integer, Integer)]
keptSums fn stored mSucceeded = do
    succeeded <- mSucceeded
    return
        [ (pl, g, b)
        | n <- stored
        , Just pl <- [paramPlace fn n]
        , (_ : _, changed@(_ : _)) <- [partition (unchanged n) succeeded]
        , (g, b) <- placeSums fn stored (\g -> Map.member n g && all isParam (Map.keys (Map.delete n g))) changed
        ]
  where
    isParam v = case paramPlace fn v of
        Just (ParamPlace _ []) -> True
        _                      -> False
    unchanged n fs = all (lowerLinAtLeast fs 0) [linVar n `linMinus` linVar (entryVar n), linVar (entryVar n) `linMinus` linVar n]

-- | Get the bounds of single places behind a parameter in every state in @facts@.
placeBounds :: Function -> [Facts] -> [(Map ParamPlace Integer, Integer)]
placeBounds fn facts =
    [ bound
    | (n, info) <- Map.toList (fcPaths ctx)
    , Just t <- [piType info >>= integerType env]
    , Just pl@(ParamPlace _ (_ : _)) <- [paramPlace fn n]
    , let Range lo hi = foldr1 hull (map (placeRange ctx n) facts)
          Range least most = itCanHold t
    , bound <- [ (Map.singleton pl 1, l) | Just l <- [lo], lo /= least ] ++ [ (Map.singleton pl (-1), negate h) | Just h <- [hi], hi /= most ]
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Linear lower bounds involving at least one stored parameter path that hold
-- across all function exits ('endNodes').
leavesSums :: Function -> [Text] -> CFG Text Facts -> [(Map ParamPlace Integer, Integer)]
leavesSums fn stored cfg
    | null stored = []
    | otherwise = case endNodes cfg of
        []   -> []
        ends -> placeSums fn stored (any (`elem` stored) . Map.keys) (map cfgOutFacts ends)

-- | Extract linear lower bounds over unmodified parameters and
-- parameter-rooted paths that hold across every state in @facts@ (from
-- explicit inequalities, linear equalities, and pairwise differences involving
-- stored places), filtered by @wanted@.
placeSums :: Function -> [Text] -> (Map Text Integer -> Bool) -> [Facts] -> [(Map ParamPlace Integer, Integer)]
placeSums fn stored wanted facts =
    [ (placed, minimum bounds)
    | (g, apart) <- Map.toList sums
    , wanted g
    -- Pairwise differences for stored places may require full elimination
    -- ('provedLower').
    , let least = if apart then provedLower else lowerLin
    , Just bounds <- [traverse (\fs -> least fs (Lin g 0)) facts]
    , Just placed <- [Map.fromList <$> traverse (\(v, n) -> (\pl -> (pl, n)) <$> paramPlace fn v) (Map.toList g)]
    ]
  where
    places = Set.toList $ Set.fromList
        [ v
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , v <- concatMap (Map.keys . coeffsMap) (Map.keys ineqs) ++ concat [ [v, w] | (v, (w, _)) <- Map.toList linear ]
        , isJust (paramPlace fn v) ]
    sums = Map.fromListWith (&&) $
        [ (g, False)
        | Facts{fIneqs = ineqs, fLinear = linear} <- facts
        , g <- map coeffsMap (Map.keys ineqs) ++ concat [ [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] | (v, (w, _)) <- Map.toList linear, v /= w ]
        , all (isJust . paramPlace fn) (Map.keys g) ]
        ++ [ (g, True) | v <- places, v `elem` stored, w <- places, v /= w, g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]] ]

-- | Summarise net deltas on stored parameter-rooted integer places across all
-- success returns ('envMadeChanges'): lower and upper bounds on
-- @(new - entry - lin)@ where @lin@ is 0 or an unmodified integer parameter.
madeChanges :: Function -> [Text] -> Maybe [Facts] -> Maybe [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
madeChanges fn stored mSucceeded = do
    guard (not (null stored))
    succeeded <- mSucceeded
    let changes =
            [ (pl, lin', lo, hi)
            | n <- stored
            , Just pl@(ParamPlace _ (_ : _)) <- [paramPlace fn n]
            , lin <- linConstant 0 : [ linVar p | p <- Map.keys (fnParams fn), isJust (Map.lookup p (fcTypes ctx) >>= integerType env) ]
            , let d = linVar n `linMinus` linVar (entryVar n) `linMinus` lin
                  lo = minimum <$> traverse (`lowerLin` d) succeeded
                  hi = maximum <$> traverse (`upperLin` d) succeeded
            , isJust lo || isJust hi
            , Just lin' <- [byPosition fn lin]
            ]
    changes <$ guard (not (null changes))
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Post-exit value ranges for tracked integer paths rooted at unmodified
-- pointer parameters across all exits (after return-expression evaluation),
-- omitting trivial full-type ranges.
leavesOf :: Function -> CFG Text Facts -> Map ParamPlace Range
leavesOf fn cfg = Map.fromList
    [ (pl, r)
    | not (null ends)
    , (n, info) <- Map.toList (fcPaths ctx)
    , Just t <- [piType info >>= integerType env]
    , Just pl@(ParamPlace k (_ : _)) <- [paramPlace fn n]
    , there@(_ : _) <- [Map.findWithDefault ends k withOne]
    , let r = foldr1 hull [ placeRange ctx n (cfgOutFacts nd) | nd <- there ]
    , r /= itCanHold t
    , r /= unknownRange
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    ends = endNodes cfg
    -- Exclude exits guarded by @p == nullptr@: the dereferenced path cannot
    -- exist on that branch, and a caller passing a valid pointer will not take
    -- it.
    withOne = Map.fromList
        [ (k, [ nd | nd <- ends, not (endsInReturn nd) || Set.member (cfgNodeId nd) others ])
        | (k, p) <- zip [0 :: Int ..] (fnArgs fn)
        , Set.member p (fnNullTested fn)
        , let others = withoutNull p
        ]
    -- The nodes that some way through the function gets to without finding that
    -- @p@ is null.
    withoutNull p = go Set.empty [0]
      where
        go seen [] = seen
        go seen (i : is) = case Map.lookup i cfg of
            Just nd | Set.notMember i seen, not (any (foundNull p) (cfgStmts nd)) -> go (Set.insert i seen) (cfgSuccs nd ++ is)
            _                                                                    -> go seen is
    foundNull p = \case
        Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [c]))) -> isNullTest p c
        _                                                                                       -> False
    isNullTest p c = case unFix (unParen c) of
        BinaryExpr (Fix (VarExpr (L _ _ v))) C.BopEq r -> v == p && isNullptr r
        _                                              -> False

-- | Hull of pointee ranges across all success returns ('succeededFacts') for
-- integer-pointer parameters in 'fnStores'.
madeStores :: Function -> Maybe [Facts] -> Map Int Range
madeStores fn mSucceeded
    | Map.null (fnStores fn) = Map.empty
    | otherwise = fromMaybe Map.empty $ do
        succeeded <- mSucceeded
        return $ Map.filter (/= unknownRange) $ Map.fromList
            [ (k, foldr1 hull [ placeRange (fnCtx fn) name fs | fs <- succeeded ])
            | (p, k) <- Map.toList (fnStores fn)
            , Just name <- [placeName (fnCtx fn) (Path p [Deref])]
            ]

-- | Convert an unmodified parameter or tracked path rooted at one into a
-- position-based 'ParamPlace'.
paramPlace :: Function -> Text -> Maybe ParamPlace
paramPlace fn v = case Map.lookup v (fnParams fn) of
    Just k -> Just (ParamPlace k [])
    Nothing -> do
        Path root steps <- piPath <$> Map.lookup v (fcPaths (fnCtx fn))
        k <- Map.lookup root (fnParams fn)
        ParamPlace k <$> paramSteps (fnParams fn) steps

-- | Narrowed 'Facts' at every reachable success return: @true@ for @bool@
-- functions, @0@ for integer functions, or non-null for pointer functions.
succeededFacts :: Function -> [(Facts, C.Node (Lexeme Text))] -> Maybe [Facts]
succeededFacts fn stmts = do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    if resolveType env (sigReturn sig) == CType "bool" 0 [] then trueFacts fn stmts
    else if isPointerType (resolveType env (sigReturn sig)) then
        let made = [ fs'
                   | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, not (isNullptr e)
                   , let fs' = returnedWhere ctx e (Fix (BinaryExpr e C.BopNe nullptrExpr)) fs, fs' /= Unreached ]
        in made <$ guard (not (null made))
    else do
        _ <- integerType env (sigReturn sig)
        let zeros = [ fs'
                    | (fs, Fix (Return (Just e))) <- stmts, fs /= Unreached, exactly 0 `within` convertedRange ctx fs (integerType env (sigReturn sig)) e
                    , let fs' = returnedWhere ctx e (Fix (BinaryExpr (returned (sigReturn sig) fs e) C.BopEq zero)) fs, fs' /= Unreached ]
        zeros <$ guard (not (null zeros))
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    zero = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))
    nullptrExpr = Fix (LiteralExpr C.ConstId (L (C.AlexPn 0 0 0) C.IdVar "nullptr"))
    -- The return type can turn another number into 0.
    returned ty fs e
        | keepsValue (ivType iv) (integerType env ty) (relatedRange ctx fs iv) = e
        | otherwise = Fix (CastExpr (Fix (TyUserDefined (L (C.AlexPn 0 0 0) C.IdSueType (ctName ty)))) (Fix (ParenExpr e)))
      where iv = intValue ctx fs e

-- | Find double-pointer out-parameters (@T **@) with unmodified pointees on
-- every path to a failure return (@false@ for @bool@, non-zero for integer
-- functions). No store, address-of, or modifying call may affect the pointee
-- in any backward-reachable block.
keptOnFail :: Function -> CFG Text Facts -> [(Facts, C.Node (Lexeme Text))] -> [ParamPlace]
keptOnFail fn cfg stmts = fromMaybe [] $ do
    sig <- Map.lookup (fnName fn) (envFunctions env)
    let addresses = [ k | (k, Just param) <- zip [0 ..] (sigParams sig), ctPointers (resolveType env (paramType param)) >= 2 ]
    guard (not (null addresses))
    let isBool = resolveType env (sigReturn sig) == CType "bool" 0 []
    guard (isBool || isJust (integerType env (sigReturn sig)))
    let mayFail fs e
            | isBool    = let r = rangeOf ctx fs e in maybe True (<= 0) (rLow r) && maybe True (>= 0) (rHigh r)
            | otherwise = rangeOf ctx fs e /= exactly 0
        -- Align node IDs with 'statementFacts' order.
        nodeIds = concatMap (\nd -> cfgNodeId nd <$ cfgStmts nd) (Map.elems cfg)
        ends = nubOrd [ i | (i, (fs, Fix (Return (Just e)))) <- zip nodeIds stmts, fs /= Unreached, mayFail fs e ]
        candidates =
            [ (pl, info)
            | (n, info) <- Map.toList (fcPaths ctx)
            , Just pl@(ParamPlace k [Deref]) <- [paramPlace fn n]
            , k `elem` addresses
            ]
    guard (not (null ends) && not (null candidates))
    -- Collect all stores, address-of expressions, and call effects in blocks
    -- that can reach a failing return.
    let onTheWay = concatMap subnodes (concatMap cfgStmts (mapMaybe (`Map.lookup` cfg) (Set.toList (reaching ends))))
        stored = [ x | Fix (AssignExpr x _ _) <- onTheWay ] ++ [ x | Fix (UnaryExpr o x) <- onTheWay, o `elem` [C.UopIncr, C.UopDecr] ]
        storedPaths = [ (canonical ctx <$> pathOf x, resolveType env <$> exprType ctx x) | x <- stored ]
        addressed = [ pathRoot <$> pathOf x | Fix (UnaryExpr C.UopAddress x) <- onTheWay ]
        effects = [ callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f args | Fix (FunctionCall f args) <- onTheWay ]
        changes info =
            let p = piPath info
            in any (mayBe info) storedPaths
               || any (maybe True (== pathRoot p)) addressed
               || any (\eff -> mayChange (fcSummaries ctx) eff (piFoot info)) effects
    return [ pl | (pl, info) <- candidates, not (changes info) ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reaching seeds = go (Set.fromList seeds) seeds
      where
        go seen [] = seen
        go seen (x : xs) =
            let next = [ s | Just nd <- [Map.lookup x cfg], s <- cfgPreds nd, Set.notMember s seen ]
            in go (foldr Set.insert seen next) (next ++ xs)
    -- Whether a store writes @info@ directly or indirectly via a matching type.
    mayBe info (path, ty) = case path of
        Just q | q == piPath info -> True
        Just (Path _ [])          -> False
        _                         -> fromMaybe True ((==) <$> ty <*> piType info)

-- | For each parameter-rooted buffer place at offset 0 on all success returns
-- ('succeededFacts'), find a non-zero linear expression over unmodified
-- integer parameters that lower-bounds its size everywhere (allowing @nullptr@
-- only where the required size is @<= 0@).
madeSizes :: Function -> Maybe [Facts] -> Map ParamPlace Lin
madeSizes fn mSucceeded = fromMaybe Map.empty $ do
    succeeded <- mSucceeded
    let candidates = Map.fromListWith (++)
            [ (n, [base])
            | fs <- succeeded
            , n <- Map.keys (fcPaths (fnCtx fn))
            , Just (Size base) <- [sizeAt fs n]
            , isJust (byPosition fn base)
            -- Ignore trivial constant <= 0 sizes.
            , not (Map.null (linVars base)) || linConst base > 0
            ]
    return $ Map.fromList
        [ (pl, l')
        | (n, ls) <- Map.toList candidates
        , Just pl <- [paramPlace fn n]
        , l : _ <- [filter (\l -> all (holds n l) succeeded) (nub ls)]
        , Just l' <- [byPosition fn l]
        ]
  where
    -- Buffer size of @n@ when its offset is provably 0.
    sizeAt fs n = case fs of
        Facts{fPointers = ps, fInts = is}
            | Just (Pointer _ size) <- Map.lookup n ps
            , Map.lookup (offsetVar n) is == Just (exactly 0) -> Just size
        _ -> Nothing
    holds n l fs = case sizeAt fs n of
        Just (Size s)    -> lowerLinAtLeast fs 0 (s `linMinus` l)
        Just NullPointer -> upperLinAtMost fs 0 l
        _                -> False

-- | Infer required linear relations (@>= 0@) across unmodified integer
-- parameters for a 'fnDirect' function from multi-variable or scaled
-- single-variable check deficits.
relationsOf :: Function -> [Failure] -> [Lin]
relationsOf fn failures = nub
    [ rel
    | fnDirect fn
    , fl <- failures
    , Just (size, needed) <- [flDeficit fl]
    , let short@(Lin vars _) = size `linMinus` needed
    , case Map.elems vars of
        []  -> False
        [n] -> abs n /= 1
        _   -> True
    , Just rel <- [byPosition fn short]
    ]

-- | Infer single-parameter integer range requirements on unmodified
-- parameters: minimum values from 'flRequirement' (for 'fnClosed' functions)
-- and unit-coefficient single-variable bounds from 'flDeficit' (for 'fnDirect'
-- functions).
requirementsOf :: Function -> [Failure] -> Map Int Range
requirementsOf fn failures = Map.fromListWith intersectRange (least ++ bounds)
  where
    least =
        [ (k, Range (Just r) Nothing)
        | fnClosed fn
        , fl <- failures
        , Just (v, r) <- [flRequirement fl]
        , Just k <- [Map.lookup v (fnParams fn)]
        ]
    -- Solve @n * v + c >= 0@ for @abs n == 1@.
    bounds =
        [ (k, if n > 0 then Range (Just (negate c)) Nothing else Range Nothing (Just c))
        | fnDirect fn
        , fl <- failures
        , Just (size, needed) <- [flDeficit fl]
        , let Lin vars c = size `linMinus` needed
        , [(v, n)] <- [Map.toList vars]
        , abs n == 1
        , Just k <- [Map.lookup v (fnParams fn)]
        ]

-- | Infer upper bounds on the initial pointee values of 'fnStores' parameters
-- for a 'fnDirect' function, from constant-size buffer deficits involving
-- local copies in 'fnCopies'.
pointeeRequirements :: Function -> [Failure] -> Map Int Integer
pointeeRequirements fn failures = Map.fromListWith min
    [ (k, most - c)
    | fnDirect fn
    , fl <- failures
    , Just (Lin sizeVars most, Lin vars c) <- [flDeficit fl]
    , Map.null sizeVars
    , [(v, 1)] <- [Map.toList vars]
    , Just k <- [Map.lookup v (fnCopies fn)]
    ]

-- | Collect hull ranges of integer arguments passed by this function to closed
-- callees ('envClosed'), keyed by callee (or specialised copy key) and 0-based
-- parameter position.
givenTo :: Function -> [(Facts, Call)] -> Map Text (Map Int Range)
givenTo fn calls = Map.fromListWith (Map.unionWith hull)
    [ (callee, Map.fromList [ (k, fromMaybe (convertedRange ctx fs (Just t) arg) (mfilter (`within` itCanHold t) (stored arg)))
                            | (k, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
                            , Just t <- [integerType env (paramType param)] ])
    | (fs, (f, args)) <- calls
    , Just (name, sig) <- [signatureOf ctx f]
    , Set.member name (envClosed env)
    , (callee, stored) <- case dispatchedCall ctx f of
        Just (b, st) -> concat
            [ maybe [(g, storedWith b st g)] (map (\(key, site) -> (key, storedAt b st g site))) (Map.lookup g (envCopies env))
            | g <- calleesOf ctx f ]
        Nothing      -> [ (routedCall fn f name, const Nothing) ]
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    -- When an argument reads a sibling field of the dispatched callback
    -- object, refine its range from values stored with callback @g@ (plus any
    -- callback-agnostic stores).
    storedWith b st g arg = do
        (b', st', v) <- fieldAt env (fcTypes ctx) arg
        guard (st' == st && showNodePlain (unParen b) == showNodePlain (unParen b'))
        guard (Set.notMember g (rdNamed (envRegistered env)))
        values <- Map.map (foldl1 hull . Map.elems) <$> Map.lookup (st, v) (envStored env)
        r <- Map.lookup (Just g) values
        return (maybe r (hull r) (Map.lookup Nothing values))
    -- For a specialised callback copy ('planCopies'), use values stored at its
    -- registration site plus any unplanned sites (falling back to all sites if
    -- that site does not store the field).
    storedAt b st g site arg = do
        (b', st', v) <- fieldAt env (fcTypes ctx) arg
        guard (st' == st && showNodePlain (unParen b) == showNodePlain (unParen b'))
        values <- Map.lookup (st, v) (envStored env)
        let byPlace = [ m | k <- [Just g, Nothing], Just m <- [Map.lookup k values] ]
            planned = Set.fromList (map snd (Map.findWithDefault [] g (envCopies env)))
            atPlace = [ r | m <- byPlace, Just r <- [Map.lookup site m] ]
            unplanned = [ r | m <- byPlace, (place, r) <- Map.toList m, Set.notMember place planned ]
            every = concatMap Map.elems byPlace
        case (atPlace, every) of
            ([], [])     -> Nothing
            ([], r : rs) -> Just (List.foldl' hull r rs)
            (r : rs, _)  -> Just (List.foldl' hull r (rs ++ unplanned))

-- | Match a call through a registered callback field ('envRegistered'),
-- returning @(objectExpr, structName)@.
dispatchedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text)
dispatchedCall ctx f = do
    (b, st, cb) <- fieldAt env (fcTypes ctx) f
    guard (maybe False (Set.member cb) (Map.lookup st (rdStructs (envRegistered env))))
    _ <- pathOf (unParen b)
    return (b, st)
  where
    env = fcEnv ctx

-- | Resolve the target key for a direct call: either the specialised callee
-- copy planned for this call site ('fnCallees') or the callee's own name.
routedCall :: Function -> C.Node (Lexeme Text) -> Text -> Text
routedCall fn f name = case f of
    Fix (VarExpr (L (C.AlexPn offset _ _) _ _)) | Just key <- Map.lookup offset (fnCallees fn) -> key
    _ -> name

-- | Retrieve linear invariants stored with callback @g@ ('envStoredSums') over
-- sibling fields passed to a dispatched callback. An invariant applies when
-- every registration site writing the value fields records that invariant. For
-- a specialised copy, restrict to the copy site plus unplanned sites if that
-- site writes the fields.
storedSumsAt :: FunctionCtx Text -> C.Node (Lexeme Text) -> Text -> Text -> Maybe Text -> [C.Node (Lexeme Text)] -> Map (Map ParamPlace Integer) Integer
storedSumsAt ctx b st g site args
    | Set.member g (rdNamed (envRegistered env)) = Map.empty
    | otherwise = Map.fromList
        [ (terms, minimum bounds)
        | sm <- nubOrd (concatMap (map fst) (Map.elems atPlaces))
        , let places = placesFor [ v | ((v, []), _) <- Map.toList sm ]
        , not (null places)
        , Just bounds <- [traverse (\place -> lookup sm (Map.findWithDefault [] place atPlaces)) places]
        , Just terms <- [Map.fromList <$> traverse (\((v, steps), n) -> (\k -> (ParamPlace k steps, n)) <$> Map.lookup v params) (Map.toList sm)]
        ]
  where
    env = fcEnv ctx
    atPlaces = Map.findWithDefault Map.empty st (envStoredSums env)
    -- Registration sites storing any of @fields@ with @g@ (or any callback).
    placesFor fields =
        let every = nubOrd
                [ place
                | v <- fields
                , Just values <- [Map.lookup (st, v) (envStored env)]
                , k <- [Just g, Nothing]
                , Just m <- [Map.lookup k values]
                , place <- Map.keys m ]
        in case site of
            Just s | s `elem` every -> s : filter (`Set.notMember` planned) every
            _                      -> every
    planned = Set.fromList (map snd (Map.findWithDefault [] g (envCopies env)))
    params = Map.fromList
        [ (v, k)
        | (k, arg) <- zip [0 ..] args
        , Just (b', st', v) <- [fieldAt env (fcTypes ctx) arg]
        , st' == st
        , showNodePlain (unParen b) == showNodePlain (unParen b')
        , kept v k ]
    -- The callback is given the value of the field if its parameter can hold it.
    kept v k = fromMaybe True $ do
        t <- Map.lookup st (envStructs env) >>= Map.lookup v >>= integerType env
        sig <- Map.lookup g (envFunctions env)
        let values = concatMap Map.elems (maybe [] Map.elems (Map.lookup (st, v) (envStored env)))
        return (keepsValue (Just t) (paramInt env sig k) (if null values then itCanHold t else foldl1 hull values))

-- | Record linear lower bounds ('envStoredSums') holding at callback
-- registration sites, indexed by struct and registration site. Bounds may
-- relate stored value fields (written by every registrar for the struct) and
-- monotonically growing fields ('envGrowing') of callback-owned object fields
-- ('rdKept') with positive coefficients, provided at least one value field
-- appears.
callbackSums :: Function -> [(Facts, Call)] -> Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
callbackSums fn calls
    | Map.null (rdRegisters reg) = Map.empty
    | otherwise = Map.fromListWith Map.union
    [ (st, Map.singleton (storeSite (fnName fn) fe) (Map.toList stored))
    | (fs@Facts{}, (fe@(Fix (VarExpr (L _ _ r))), args)) <- calls
    , Just (_, sig) <- [signatureOf ctx fe]
    , (st, _, vals, Nothing) <- Map.findWithDefault [] r (rdRegisters reg)
    , let fieldOf = Map.fromList [ (j, v) | (v, j) <- Map.toList vals ]
          term (ParamPlace j steps, n) = do
              v <- Map.lookup j fieldOf
              case steps of
                  [] -> ((v, steps), n) <$ guard (Set.member v (everyStores st) && keepsArg sig fs args j (fieldInt st v))
                  [Deref, Field f] -> do
                      guard (n > 0 && maybe False (Set.member v) (Map.lookup st (rdKept reg)))
                      ost <- listToMaybe (drop j args) >>= exprType ctx >>= structPointee env
                      ((v, steps), n) <$ guard (growing ost f)
                  _ -> Nothing
          stored = Map.fromList
              [ (Map.fromList terms, bound)
              | (g, bound) <- Map.toList (callSums ctx fs sig args)
              , Just terms <- [traverse term (Map.toList g)]
              , any (null . snd . fst) terms ]
    , not (Map.null stored)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reg = envRegistered env
    fieldInt st v = Map.lookup st (envStructs env) >>= Map.lookup v >>= integerType env
    -- Facts about the parameter only hold for the field if both have the same
    -- value.
    keepsArg sig fs args j to = fromMaybe False $ do
        iv <- convertValue ctx fs (paramInt env sig j) . intValue ctx fs <$> lookup j (zip [0 ..] args)
        return (keepsValue (ivType iv) to (ivRange iv))
    everyStores st = case [ Map.keysSet vals | regs <- Map.elems (rdRegisters reg), (st', _, vals, _) <- regs, st' == st ] of
        []     -> Set.empty
        x : xs -> List.foldl' Set.intersection x xs
    -- A field in 'envGrowing' stays monotonic as long as all stores remain
    -- strictly below its type maximum (preventing wraparound).
    growing st f = Set.member (st, f) (envGrowing env) && fromMaybe False (do
        t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
        top <- rHigh (itCanHold t)
        return (maybe (Set.notMember (st, f) (envWrittenFields env)) (maybe False (< top) . rHigh) (Map.lookup (st, f) (envFieldRanges env))))

-- | Collect ranges stored into integer value fields of callback structs
-- ('envRegistered') keyed by @(struct, field)@, callback (or 'Nothing' for
-- callback-agnostic stores), and store site. Registration calls record provided
-- arguments under the callback and mark omitted fields unknown. Defer direct
-- stores from registrar parameters to callers.
callbackValues :: Function -> [(Facts, C.Node (Lexeme Text))] -> [(Facts, Call)] -> Map (Text, Text) (Map (Maybe Text) (Map Text Range))
callbackValues fn stmts calls
    | Map.null (rdStructs reg) && Map.null (rdRegisters reg) && Map.null (rdAlone reg) = Map.empty
    | otherwise = Map.fromListWith (Map.unionWith (Map.unionWith hull))
    [ (k, Map.singleton g (Map.singleton site r)) | (k, g, site, r) <- fromCalls ++ fromStores ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    reg = envRegistered env
    own = fnName fn
    fieldType st v = Map.lookup st (envStructs env) >>= Map.lookup v >>= integerType env
    valueAt fs st v e = (\t -> convertedRange ctx fs (Just t) e) <$> fieldType st v
    -- The value of argument @j@ becomes one of the parameter first.
    argAt sig fs st v j e = (\t -> ivRange (convertValue ctx fs (Just t) (convertValue ctx fs (paramInt env sig j) (intValue ctx fs e)))) <$> fieldType st v
    valueFields st = [ v | (v, t) <- maybe [] Map.toList (Map.lookup st (envStructs env)), isJust (integerType env t) ]
    nth j xs = lookup j (zip [0 ..] xs)
    fromCalls
        | Map.null (rdRegisters reg) && Map.null (rdAlone reg) = []
        | otherwise =
        [ entry
        | (fs, (fe, args)) <- calls
        , r <- calleesOf ctx fe
        , Just (_, sig) <- [signatureOf ctx fe]
        , let site = storeSite own fe
        , entry <-
            [ ((st, v), callback, site, value)
            | (st, i, vals, _) <- Map.findWithDefault [] r (rdRegisters reg)
            , Just cb <- [nth i args]
            , not (isNullptr cb)
            , let callback = case unParen cb of
                    Fix (VarExpr (L _ _ g)) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
                    Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ g)))) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
                    _ -> Nothing
            , v <- valueFields st
            , let value = case Map.lookup v vals of
                    Just j  -> fromMaybe unknownRange (nth j args >>= argAt sig fs st v j)
                    Nothing -> unknownRange
            ]
            ++ [ ((st, v), Nothing, site, range)
               | ((st, v), j) <- Map.findWithDefault [] r (rdAlone reg)
               , Just arg <- [nth j args]
               , Just range <- [argAt sig fs st v j arg] ]
        ]
    -- Parameter stores handled at caller registration sites instead of here.
    fromParams = Set.fromList $
        [ (st, v, j) | (st, _, vals, _) <- Map.findWithDefault [] own (rdRegisters reg), (v, j) <- Map.toList vals ]
        ++ [ (st, v, j) | ((st, v), j) <- Map.findWithDefault [] own (rdAlone reg) ]
    fromStores =
        [ ((st, v), Nothing, storeSite own l, range)
        | (facts, stmt) <- stmts
        , facts /= Unreached
        , e <- statementExprs stmt
        , (l, range0) <- case unFix e of
            AssignExpr l C.AopEq rhs -> [(l, \st v -> if ownParam st v rhs then Nothing else Just (fromMaybe unknownRange (valueAt facts st v rhs)))]
            AssignExpr l _ _ -> [(l, \_ _ -> Just unknownRange)]
            UnaryExpr o l | o `elem` [C.UopIncr, C.UopDecr] -> [(l, \_ _ -> Just unknownRange)]
            _ -> []
        , Just (_, st, v) <- [fieldAt env (fcTypes ctx) l]
        , Just cbs <- [Map.lookup st (rdStructs reg)]
        , Set.notMember v cbs
        , v `elem` valueFields st
        , Just range <- [range0 st v]
        ]
    ownParam st v rhs = case unParen rhs of
        Fix (VarExpr (L _ _ p)) | Just j <- lookup p (zip (fnArgs fn) [0 ..]) -> Set.member (st, v, j) fromParams
        _ -> False

-- | Identify a callback registration or store site by enclosing function and
-- source offset.
storeSite :: Text -> C.Node (Lexeme Text) -> Text
storeSite fn n = fn <> "@" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn n)

-- | Map @(tableStruct, maybeCallback)@ to the hull of table slot indices
-- passed to registration calls ('rdRegisters'). Anonymous function pointers
-- are recorded under 'Nothing'; registrations without a slot index record
-- 'unknownRange'.
callbackSlots :: Function -> [(Facts, Call)] -> Map (Text, Maybe Text) Range
callbackSlots fn calls
    | Map.null (rdRegisters (envRegistered env)) = Map.empty
    | otherwise = Map.fromListWith hull
    [ ((st, callback), slot)
    | (fs, (fe, args)) <- calls
    , r <- calleesOf ctx fe
    , Just sig <- [Map.lookup r (envFunctions env)]
    , (st, i, _, k) <- Map.findWithDefault [] r (rdRegisters (envRegistered env))
    , Just cb <- [lookup i (zip [0 ..] args)]
    , not (isNullptr cb)
    , let callback = case unParen cb of
            Fix (VarExpr (L _ _ g)) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ g)))) | Map.notMember g (fcTypes ctx), Map.member g (envFunctions env) -> Just g
            _ -> Nothing
          slot = fromMaybe unknownRange $ do
            j <- k
            arg <- lookup j (zip [0 ..] args)
            Just param <- lookup j (zip [0 ..] (sigParams sig))
            return (convertedRange ctx fs (integerType env (paramType param)) arg)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Linear lower bounds over callee parameters and parameter-rooted paths that
-- hold across all calls from this function to each closed callee ('callSums').
-- Dispatched callback calls also include invariants from 'storedSumsAt';
-- direct calls from specialised copies route via 'routedCall'.
givenSumsTo :: Function -> [(Facts, Call)] -> Map Text (Map (Map ParamPlace Integer) Integer)
givenSumsTo fn calls = Map.fromListWith (Map.intersectionWith min)
    [ (callee, Map.unionWith max sums stored)
    | (fs@Facts{}, (f, args)) <- calls
    , Just (name, sig) <- [signatureOf ctx f]
    , Set.member name (envClosed env)
    , let sums = callSums ctx fs sig args
    , (callee, stored) <- case dispatchedCall ctx f of
        Just (b, st) ->
            [ (key, storedSumsAt ctx b st g site args)
            | g <- calleesOf ctx f
            , (key, site) <- maybe [(g, Nothing)] (map (fmap Just)) (Map.lookup g (envCopies env)) ]
        Nothing -> [(routedCall fn f name, Map.empty)]
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx

-- | Translate caller-side linear lower bounds at a call site into callee
-- 'ParamPlace' coordinates (integer arguments of the form @v + c@ and tracked
-- paths reachable through pointer arguments).
callSums :: FunctionCtx Text -> Facts -> Signature -> [C.Node (Lexeme Text)] -> Map (Map ParamPlace Integer) Integer
callSums ctx fs sig args =
    let given = concat (zipWith3 placesGiven [0 ..] (sigParams sig ++ repeat Nothing) args)
        places = Map.fromList given
        -- Equate callee places backed by the same caller variable (up to
        -- constant offsets).
        alike =
            [ (Map.fromList [(pa, 1), (pb, -1)], db - da)
            | ps <- Map.elems (Map.fromListWith (++) [ (v, [p]) | (v, p) <- given ])
            , (pa, da) <- ps
            , (pb, db) <- ps
            , pa /= pb
            ]
        -- Unary lower and upper bounds on each mapped place.
        bounds =
            [ sumOf
            | (v, (pl, d)) <- given
            , let r = intersectRange (Map.findWithDefault unknownRange v (fInts fs)) (rangeOfLin fs (linVar v))
            , sumOf <- [ (Map.singleton pl 1, lo - d) | Just lo <- [rLow r] ] ++ [ (Map.singleton pl (-1), d - hi) | Just hi <- [rHigh r] ]
            ]
        -- Derived pairwise differences between integer arguments and related
        -- places (inferred by 'lowerLin' even when not stored directly).
        apart =
            [ (Map.fromList [(pa, n), (pb, negate n)], lo - n * da + n * db)
            | (va, (pa@(ParamPlace _ []), da)) <- given
            , (vb, (pb, db)) <- given
            , pa /= pb, va /= vb
            , related va vb
            , n <- [1, -1]
            , Just lo <- [lowApart va vb (Lin (Map.fromList [(va, n), (vb, negate n)]) 0)]
            ]
        low = lowerLin fs
        -- The facts about a quotient contain a multiple of it. We find more facts
        -- if we multiply the difference, too.
        lowApart va vb l
            | not (null (fcDivisions ctx)), k : _ <- dividedBy va ++ dividedBy vb, Just lo <- low (linScale k l) =
                Just (maybe id max (low l) (negate (negate lo `div` k)))
            | otherwise = low l
        dividedBy v =
            [ k
            | d <- fcDivisions ctx, Just (q, _, k) <- [divisionOf ctx fs d]
            , q == v || (fst <$> Map.lookup v (fLinear fs)) == Just q || (fst <$> Map.lookup q (fLinear fs)) == Just v ]
        -- Consider pairs where @vb@ is another integer argument, a singleton
        -- constant, directly linked to @va@ in 'fIneqs'/'fLinear', or linked
        -- via one intermediate variable (e.g. index < count <= capacity).
        related va vb = Map.member vb integerArgs || isJust (fixed' vb) || Set.member (va, vb) together
            || maybe False (any (\y -> Set.member (y, vb) together)) (Map.lookup va beside)
        integerArgs = Map.fromList [ (v, ()) | (v, (ParamPlace _ [], _)) <- given ]
        together = Set.fromList $
            [ (x, y) | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, x <- Map.keys g, y <- Map.keys g, x /= y ]
            -- Include direct linear definitions from 'fLinear'.
            ++ concat [ [(x, y), (y, x)] | (x, (y, _)) <- Map.toList (fLinear fs) ]
        beside = Map.fromListWith (++) [ (x, [y]) | (x, y) <- Set.toList together ]
        fixed' v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
            _                                           -> Nothing
        -- Constant value for an unmapped variable known to be a singleton.
        fixed v = case Map.lookup v (fInts fs) of
            Just (Range (Just lo) (Just hi)) | lo == hi, Map.notMember v places -> Just lo
            _                                                                  -> Nothing
    in Map.fromListWith max $ alike ++ bounds ++ apart ++
        [ (placed, b - sum [ n * d | (v, n) <- Map.toList g, Just (_, d) <- [Map.lookup v places] ] - sum [ n * k | (v, n) <- Map.toList g, Just k <- [fixed v] ])
        | (cg, b) <- Map.toList (fIneqs fs)
        , let g = coeffsMap cg
        , let unfixed = [ vn | vn@(v, _) <- Map.toList g, isNothing (fixed v) ]
        , Just placed <- [Map.filter (/= 0) . Map.fromListWith (+) <$> traverse (\(v, n) -> (\(pl, _) -> (pl, n)) <$> Map.lookup v places) unfixed]
        , not (Map.null placed)
        ]
  where
    env = fcEnv ctx
    argVars = Map.fromList (reverse [ (i, j) | (j, Fix (VarExpr (L _ _ i))) <- zip [0 ..] args ])
    -- Map caller variables and tracked paths to @(ParamPlace, offset)@ where
    -- @callerVar = paramPlace + offset@.
    placesGiven k param arg = case integerType env . paramType =<< param of
        Just t
            | let iv = intValue ctx fs arg
            , keepsValue (ivType iv) (Just t) (ivRange iv)
            , Just (Lin vars c) <- exactForm iv
            , [(v, 1)] <- Map.toList vars -> [(v, (ParamPlace k [], negate c))]
            | otherwise -> []
        Nothing -> case pointedAt arg of
            Just (q, through) ->
                [ (n, (ParamPlace k rest', 0))
                | (n, p) <- Map.findWithDefault [] (pathRoot q) (ixByRoot (fcIndex ctx))
                , pathSteps q `isPrefixOf` pathSteps p
                , let rest = through ++ drop (length (pathSteps q)) (pathSteps p)
                , not (null rest)
                , Just rest' <- [paramSteps argVars rest]
                ]
            Nothing -> []
    -- Resolve a pointer argument to @(basePath, extraSteps)@, expanding
    -- 'fcAliases' pointers to their aliased target path.
    pointedAt arg = case arg of
        Fix (VarExpr (L _ _ v)) | Just place <- Map.lookup v (fcAliases ctx) -> Just (place, [Deref])
        _ -> (\q -> (q, [])) <$> pathOf arg

-- | For each integer-pointer parameter in 'fnStores', summarise all direct
-- writes @*p = rhs;@ as @(valueRange, paramUpperOffsets)@ relative to
-- unmodified integer parameters.
storedThrough :: Function -> [(Facts, C.Node (Lexeme Text))] -> Map Int (Range, Map Int Integer)
storedThrough fn stmts = Map.fromList
    [ (k, (foldr1 hull [ ivRange iv | (_, iv) <- stores ], Map.fromList (mapMaybe (more stores) (Map.toList (fnParams fn)))))
    | (p, k) <- Map.toList (fnStores fn)
    , Just t <- [Map.lookup p (fcTypes ctx) >>= \ty -> integerType env (resolveType env ty) { ctPointers = 0 }]
    , let stores = [ (fs, convertValue ctx fs (Just t) (intValue ctx fs rhs))
                   | (fs, Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)))) <- stmts
                   , fs /= Unreached
                   , through p lhs
                   ]
    , not (null stores)
    ]
  where
    ctx = fnCtx fn
    env = fcEnv ctx
    more stores (q, k) = do
        _ <- Map.lookup q (fcTypes ctx) >>= integerType env
        ds <- traverse (\(fs, iv) -> least (catMaybes [ upperLin fs (u `linMinus` linVar q) | u <- upperForms fs iv ])) stores
        return (k, maximum ds)
    least [] = Nothing
    least ds = Just (minimum ds)
    through q (Fix x) = case x of
        ParenExpr y                                    -> through q y
        UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ v))) -> v == q
        _                                              -> False

-- | Analysis result for a function: instantiated 'Function', solved CFG,
-- per-statement entry facts, and extracted 'Summary'.
data Analysed = Analysed
    { anFunction :: Function
    , anCfg      :: CFG Text Facts
    , anFacts    :: [(Facts, C.Node (Lexeme Text))]
    , anSummary  :: Summary
    }

data Summary = Summary
    { suSize         :: Maybe Integer
    , suSized        :: Maybe Lin
    , suInto         :: Maybe (Int, Lin)
    , suRange        :: Maybe Range
    , suAtMost       :: Map Int Integer
    , suAtMostUnless :: Maybe (Integer, Map Int Integer)
    , suAtLeast      :: Map Int Integer
    , suBelow        :: Maybe Int
    , suAtMostPlaces :: Map ParamPlace Integer
    , suFailures     :: Maybe [Range]
    , suStores       :: [((Text, Text), Maybe Integer)]
    , suFields       :: [((Text, Text), Range, Range)]
    , suMadeFields   :: [((Text, Text), Range)]
    , suRequires     :: Map Int Range
    , suPointsAtMost :: Map Int Integer
    , suReturnsEnd   :: Maybe ()
    , suUsesFirst    :: Map Int (Set.Set Int)
    , suNeeds        :: Map Int [Lin]
    , suRelations    :: [Lin]
    , suTrue         :: Maybe (Map Int Range)
    , suNonNull      :: Maybe (Map Int Range)
    , suMadeSums     :: Maybe [(Map ParamPlace Integer, Integer)]
    , suKeptSums     :: Maybe [(ParamPlace, Map ParamPlace Integer, Integer)]
    , suMadeChanges  :: Maybe [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
    , suMadeSizes    :: Map ParamPlace Lin
    , suKeptOnFail   :: [ParamPlace]
    , suCounted      :: [ParamPlace]
    , suMadeStores   :: Map Int Range
    , suLeaves       :: Map ParamPlace Range
    , suLeavesSums   :: [(Map ParamPlace Integer, Integer)]
    , suGives        :: Map Text (Map Int Range)
    , suGivesSums    :: Map Text (Map (Map ParamPlace Integer) Integer)
    , suOut          :: Map Int (Range, Map Int Integer)
    , suStored       :: Map (Text, Text) (Map (Maybe Text) (Map Text Range))
    , suStoredSums   :: Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
    , suSlots        :: Map (Text, Maybe Text) Range
    }

analysedWith :: Env -> Function -> Analysed
analysedWith env = analysedFn . withSummaries env

analysedFn :: Function -> Analysed
analysedFn fn =
    let ctx = fnCtx fn
        cfg = analyse fn
        stmts = statementFacts fn cfg
        evalStmts = [ (facts, stmt, if facts == Unreached || isAssumed stmt then [] else evaluatedWithFacts ctx facts stmt) | (facts, stmt) <- stmts ]
        calls = [ (fs, (f, args)) | (_, _, evs) <- evalStmts, (fs, _, Fix (FunctionCall f args)) <- evs ]
        failures
            | fnClosed fn || fnDirect fn = concat [ checkStmtSummary (fnDirect fn) ctx facts evs stmt | (facts, stmt, evs) <- evalStmts ]
            | otherwise = []
        values = returnValues fn stmts
        succeeded = succeededFacts fn stmts
        stored = fnStoredPlaces fn
    in Analysed fn cfg stmts Summary
        { suSize = returnSize fn stmts
        , suSized = returnSized fn stmts
        , suInto = returnInto fn stmts
        , suRange = returnRange fn stmts
        , suAtMost = returnAtMost fn values
        , suAtMostUnless = returnAtMostUnless fn values
        , suAtLeast = returnAtLeast fn values
        , suBelow = returnBelow fn stmts
        , suAtMostPlaces = returnAtMostPlaces fn values
        , suFailures = returnFailures values
        , suStores = fieldStores fn stmts
        , suFields = fieldRanges fn stmts calls
        , suMadeFields = madeFields fn stmts
        , suRequires = requirementsOf fn failures
        , suPointsAtMost = pointeeRequirements fn failures
        , suReturnsEnd = returnsEnd fn stmts
        , suUsesFirst = usesFirst fn evalStmts
        , suNeeds = needsOf fn failures
        , suRelations = relationsOf fn failures
        , suTrue = trueRanges fn succeeded
        , suNonNull = nonNullRanges fn stmts
        , suMadeSums = madeSums fn stored succeeded
        , suKeptSums = keptSums fn stored succeeded
        , suMadeChanges = madeChanges fn stored succeeded
        , suMadeSizes = madeSizes fn succeeded
        , suKeptOnFail = keptOnFail fn cfg stmts
        , suCounted = returnCounted fn stmts values
        , suMadeStores = madeStores fn succeeded
        , suLeaves = leavesOf fn cfg
        , suLeavesSums = leavesSums fn stored cfg
        , suGives = givenTo fn calls
        , suGivesSums = givenSumsTo fn calls
        , suOut = storedThrough fn stmts
        , suStored = callbackValues fn stmts calls
        , suStoredSums = callbackSums fn calls
        , suSlots = callbackSlots fn calls
        }

{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Check buffer sizes per function. Arguments passed to sized array parameters
-- (@x[_Nonnull SIZE]@) must have at least that many elements.
--
-- Pointer size depends on the origin: an array, an array parameter, a pointer
-- parameter paired with a length, an array field, or a function return value.
-- Pointer arithmetic reduces the remaining size. Guards on lengths (@if (length
-- < 33) return -1;@) refine lower bounds.
--
-- We track struct fields like local variables. When reading a buffer field
-- paired with a length field (such as @data@ and @data_length@), we assume the
-- buffer has at least that many elements. We check this invariant whenever
-- external code can observe the object, both at calls receiving the enclosing
-- object and at function return.
module Language.Hic.Refined.BufferSize
    ( checkBufferSizes
    , checkBufferSizesWith
    , World (..)
    , Sizes
    , sizeClosed
    , sizeUnreached
    , Counted (..)
    , sizeCounted
    , sizeSummaries
    , sizeOutside
    , sizeWithBytes
    , sizeExternal
    , sizeDesugared
    , analyseBufferSizes
    , analyseBufferSizesWith
    , sizeErrors
    , usedAsValues
    , leastBefore
    , returnedPlaces
    , Known (..)
    ) where

import           Control.Monad                             (guard, mfilter)
import           Control.Parallel.Strategies               (parMap, rpar, rseq,
                                                            runEval)
import           Data.Containers.ListUtils                 (nubOrd, nubOrdOn)
import           Data.Fix                                  (Fix (..), unFix)
import           Data.Foldable                             (fold, toList)
import           Data.List                                 (isSuffixOf, nub)
import qualified Data.List                                 as List
import           Data.Map.Strict                           (Map)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (catMaybes,
                                                            fromMaybe, isJust,
                                                            listToMaybe,
                                                            mapMaybe)
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import qualified Data.Text                                 as T
import           Language.Cimple                           (Lexeme (..),
                                                            NodeF (..))
import qualified Language.Cimple                           as C
import           Language.Cimple.Pretty                    (showNodePlain)
import           Language.Hic.Core.AstUtils                (getAlexPosn,
                                                            getLexeme,
                                                            getParamName)
import           Language.Hic.Core.DataFlow                (CFG, CFGNode (..))
import           Language.Hic.Core.Errors                  (ErrorInfo (..))
import           Language.Hic.Refined.BufferSize.Callbacks (fieldAt,
                                                            growingFields,
                                                            registeredIn,
                                                            writtenStructs)
import           Language.Hic.Refined.BufferSize.Checks
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Copies    (copiesPerTable)
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Escape
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Functions
import           Language.Hic.Refined.BufferSize.Held      (withHeld)
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Objects   (numbersOf)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.BufferSize.Rounds
import           Language.Hic.Refined.BufferSize.Summaries
import           Language.Hic.Refined.BufferSize.Transfer
import           Language.Hic.Refined.Desugar              (desugar,
                                                            unscopeStatic)
import           Language.Hic.Refined.Effects              (Summaries,
                                                            forgedStructs,
                                                            functionTargets,
                                                            publicStructs,
                                                            rawStructs,
                                                            releasedAt,
                                                            scopeMacros,
                                                            slotFlows,
                                                            summariseWith,
                                                            targetsOf,
                                                            typesFromOutside)
import qualified Language.Hic.Refined.Inference.Libraries  as Libraries

-- | Get the name of the struct in a field key, without the part that
-- @heldName@ adds.
plainName :: Text -> Text
plainName = T.takeWhile (/= '@')

-- | Normalise a path name @p->rest@ through an 'fcAliases' pointer @p@ to its
-- canonical @target.rest@ form.
placeNamed :: FunctionCtx Text -> Text -> Text
placeNamed ctx v = fromMaybe v $ listToMaybe
    [ pathName place <> "." <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (p <> "->") v]
    ]

-- | Record a 'ParamPlace' for any function where every non-null return
-- statement returns the address of the same memory path rooted at an unmodified
-- parameter with unmodified parameter indices.
returnedPlaces :: [C.Node (Lexeme Text)] -> Map Text ParamPlace
returnedPlaces nodes = Map.mapMaybe id $ Map.fromListWith (\a b -> if a == b then a else Nothing)
    [ (name, place)
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap functionDefns nodes
    , let names = Map.fromList [ (p, k) | (k, param) <- zip [0 ..] params, Just p <- [getParamName param] ]
          changed = assignedVars body
          returned e = case unFix e of
              ParenExpr x -> returned x
              _ | isNullptr e -> Just Nothing
              UnaryExpr C.UopAddress x -> do
                  Path r steps <- pathOf x
                  guard (all (`Set.notMember` changed) (r : [ i | Index i True <- steps ]))
                  k <- Map.lookup r names
                  Just . ParamPlace k <$> paramSteps names steps
              _ -> Nothing
          place = do
              places <- catMaybes <$> traverse returned [ e | Fix (Return (Just e)) <- subnodes body ]
              case places of
                  p : ps | all (== p) ps -> Just p
                  _                      -> Nothing
    ]

-- | Detect integer fields that track live objects created by one function and
-- released by another:
--
-- @
-- T *make(H *h) { ... ++h->count; return t; }
-- void drop(H *h, T *t) {
--     if (t == nullptr || t->gone) { return; }
--     --h->count; ...
-- }
-- @
--
-- The counter is only ever incremented in @make@ (under a bound that won't
-- wrap, right before returning a fresh object) and decremented in @drop@
-- (guarded by a flag only set to @true@ there), and neither struct is
-- overwritten whole. That leaves the counter equal to the live object count,
-- assuming each released object belongs to the same holder (checked by
-- lifetime analysis).
countedFields :: [Function] -> [Counted]
countedFields fns =
    [ Counted k (fnName up) (fnName down) at (Map.findWithDefault "" k structs)
    | (k, [(up, C.UopIncr)], [(down, C.UopDecr)]) <- [ (k, ups, downs) | (k, uses) <- Map.toList byField, let ups = filter ((== C.UopIncr) . snd) uses, let downs = filter ((/= C.UopIncr) . snd) uses, all ((`elem` [C.UopIncr, C.UopDecr]) . snd) uses ]
    , Set.notMember k stored
    , fnDirect up, fnDirect down
    , made k up
    , Just (flag, at) <- [dropped k down]
    , and [ fnName fn == fnName down && op == C.AopEq && isTrue rhs | (fn, lhs, op, rhs) <- stores, fieldKey (fnCtx fn) (unParen lhs) == Just flag ]
    , Set.notMember (fst k) wholes, Set.notMember (fst flag) wholes
    ]
  where
    -- Struct type for the counted objects from the creator return type.
    structs = Map.fromList
        [ (k, ctName t)
        | fn <- fns
        , Fix (ExprStmt (Fix (UnaryExpr C.UopIncr x))) <- body fn
        , Just k <- [fieldKey (fnCtx fn) (unParen x)]
        , Just sig <- [Map.lookup (fnName fn) (envFunctions (fcEnv (fnCtx fn)))]
        , let t = resolveType (fcEnv (fnCtx fn)) (sigReturn sig)
        ]
    byField = Map.fromListWith (flip (++))
        [ (k, [(fn, o)])
        | fn <- fns
        , Fix (UnaryExpr o x) <- subnodes (fnDefn fn)
        , o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
        , Just k <- [fieldKey (fnCtx fn) (unParen x)]
        ]
    stores = [ (fn, lhs, op, rhs) | fn <- fns, Fix (AssignExpr lhs op rhs) <- subnodes (fnDefn fn) ]
    stored = Set.fromList [ k | (fn, lhs, _, _) <- stores, Just k <- [fieldKey (fnCtx fn) (unParen lhs)] ]
    -- Structs that can be overwritten whole (and any structs embedded by value
    -- inside them): via struct assignment, raw byte writes ('rawStructs'), or
    -- library functions writing through a pointer to the struct. Zeroing
    -- writes count too, since they reset the counter.
    wholes = case fns of
        fn : _ -> structsWithin (fcEnv (fnCtx fn))
            (Set.fromList assigned <> writtenStructs (fcEnv (fnCtx fn)) (map fnDefn fns) <> rawStructs (fcSummaries (fnCtx fn)))
        []     -> Set.empty
    assigned = [ ctName t | (fn, lhs, _, _) <- stores, Just t <- [structValue fn lhs] ]
    structValue fn e = do
        t <- resolveType (fcEnv (fnCtx fn)) <$> exprType (fnCtx fn) (unParen e)
        if ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (fcEnv (fnCtx fn))) then Just t else Nothing
    isTrue e = case unFix (unParen e) of
        LiteralExpr C.Bool (L _ _ "true") -> True
        _                                 -> False
    body fn = case unFix (fnDefn fn) of
        FunctionDefn _ _ (Fix (CompoundStmt stmts)) -> stmts
        _                                           -> []
    counts k fn o = \case
        Fix (ExprStmt (Fix (UnaryExpr o' x))) -> o' == o && fieldKey (fnCtx fn) (unParen x) == Just k
        _                                     -> False
    made k fn = case break (counts k fn C.UopIncr) (body fn) of
        (before, _ : [Fix (Return (Just (Fix (VarExpr (L _ _ v)))))]) ->
            Set.notMember v (assignedVars (fnDefn fn))
            && [ () | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') _)) (Just e)) <- before, v' == v, allocates fn e ] == [()]
            && and [ isNullptr e | Fix (Return (Just e)) <- concatMap subnodes before ]
            && any (guardsCount k fn) before
        _ -> False
    -- Match @if (h->count >= N) { return nullptr; }@ (or @>@, or mirrored @<=@
    -- and @<@) so the increment cannot wrap around.
    guardsCount k fn = \case
        Fix (IfStmt cond (Fix (CompoundStmt [Fix (Return (Just e))])) Nothing) | isNullptr e ->
            case unFix (unParen cond) of
                BinaryExpr a op b
                    | op `elem` [C.BopGe, C.BopGt], isCount a -> fits (op == C.BopGt) b
                    | op `elem` [C.BopLe, C.BopLt], isCount b -> fits (op == C.BopLt) a
                _ -> False
        _ -> False
      where
        env = fcEnv (fnCtx fn)
        isCount x = fieldKey (fnCtx fn) (unParen x) == Just k
        -- Check that the bound fits in the count's type. After the test, the
        -- count is at most the bound, or one more with @>@.
        fits strict n = case (rHigh (envConstRange env n), top) of
            (Just bound, Just most) -> bound + (if strict then 1 else 0) <= most
            _                       -> False
        top = Map.lookup (fst k) (envStructs env) >>= Map.lookup (snd k) >>= integerType env >>= rHigh . itHolds
    allocates fn e = isFreshAlloc (fcEnv (fnCtx fn)) e
    -- Extract the object's released-flag field and parameter index when @fn@
    -- matches the destructor pattern.
    dropped k fn = case break (counts k fn C.UopDecr) (body fn) of
        (before, _ : after@(_ : _)) -> listToMaybe
            [ (flag, at)
            | Fix (IfStmt cond (Fix (CompoundStmt [Fix (Return Nothing)])) Nothing) <- before
            , e@(Fix (PointerAccess (Fix (VarExpr (L _ _ t))) _)) <- disjuncts cond
            , t `elem` fnArgs fn, Set.notMember t (assignedVars (fnDefn fn))
            , Just flag <- [fieldKey (fnCtx fn) e]
            , let flagged = [ block | Fix (IfStmt _ (Fix (CompoundStmt block@(_ : _))) Nothing) <- after, setsFlag flag block ]
            , not (null flagged)
            , length [ () | Fix Return{} <- concatMap subnodes after ] == length flagged
            , Fix (ExprStmt (Fix (FunctionCall _ args))) <- [last after]
            , t `elem` [ a | Fix (VarExpr (L _ _ a)) <- map stripped args ]
            , (at, t') <- zip [0 ..] (fnArgs fn), t' == t
            ]
        _ -> Nothing
      where
        -- A block that sets the flag and returns without any other exit.
        setsFlag flag block =
            returns (last block)
            && length [ () | Fix Return{} <- concatMap subnodes block ] == 1
            && or [ fieldKey (fnCtx fn) (unParen lhs) == Just flag && isTrue rhs
                  | Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) <- block ]
    -- The terms of an @||@ chain, each with parentheses removed.
    disjuncts e = case unFix (unParen e) of
        BinaryExpr a C.BopOr b -> disjuncts a ++ disjuncts b
        _                      -> [unParen e]
    returns = \case
        Fix (Return _) -> True
        _              -> False

-- | Return identifiers used outside direct call position to find address-taken
-- function pointers.
usedAsValues :: C.Node (Lexeme Text) -> Set.Set Text
usedAsValues (Fix node) = case node of
    FunctionCall (Fix (VarExpr _)) args -> foldMap usedAsValues args
    VarExpr (L _ _ v)                   -> Set.singleton v
    _                                   -> foldMap usedAsValues node

-- | Candidate upper bounds for incremented integer struct fields, derived from
-- constant comparisons in the same function (@f >= k@ or @f < k@ suggests
-- @f <= k@; @f > k@ or @f <= k@ suggests @f <= k + 1@). Candidates are verified
-- globally across all stores by 'boundFields'.
comparedBounds :: Function -> [((Text, Text), Integer)]
comparedBounds fn =
    [ (k, b)
    | Fix (BinaryExpr x op y) <- subnodes (fnDefn fn)
    , Just cmp <- [comparison op]
    , (fe, cmp', ce) <- [(x, cmp, y), (y, flipCmp cmp, x)]
    , Just k <- [fieldKey ctx (unParen fe)]
    , Set.member k added
    , isJust (exprType ctx fe >>= integerType (fcEnv ctx))
    , Just c <- [number ce]
    , Just b <- [case cmp' of
                    CGe -> Just c
                    CLt -> Just c
                    CGt -> Just (c + 1)
                    CLe -> Just (c + 1)
                    _   -> Nothing]
    , b >= 0
    ]
  where
    ctx = fnCtx fn
    number e = case rangeOf ctx noFacts e of
        Range (Just a) (Just b) | a == b, null [ () | Fix (VarExpr (L _ _ w)) <- subnodes e, not (Map.member w (envConstants (fcEnv ctx))) ] -> Just a
        _ -> Nothing
    added = Set.fromList
        [ k
        | Fix n <- subnodes (fnDefn fn)
        , Just f <- [case n of
                        UnaryExpr C.UopIncr f    -> Just f
                        AssignExpr f C.AopPlus _ -> Just f
                        _                        -> Nothing]
        , Just k <- [fieldKey ctx (unParen f)]
        ]

-- | The signed integer fields that may never be negative: those counted up, and
-- those given the value of such a field. Like the bounds of 'comparedBounds',
-- 0 is only a candidate that 'boundFields' verifies.
countedFromZero :: [Function] -> Set.Set (Text, Text)
countedFromZero fns = go (Set.fromList (concatMap countedUp fns))
  where
    given = concatMap givenField fns
    go known
        | known' == known = known
        | otherwise = go known'
      where
        known' = known <> Set.fromList [ to | (to, from) <- given, Set.member from known ]
    countedUp fn = [ k | Fix (UnaryExpr C.UopIncr f) <- subnodes (fnDefn fn), Just k <- [signedField (fnCtx fn) f] ]
    givenField fn =
        [ (to, from)
        | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes (fnDefn fn)
        , Just to <- [signedField (fnCtx fn) lhs]
        , Just from <- [signedField (fnCtx fn) rhs]
        ]
    signedField ctx e = do
        k <- fieldKey ctx (unParen e)
        t <- exprType ctx e >>= integerType (fcEnv ctx)
        guard (itSigned t)
        return k

-- | Check candidate field bounds from 'comparedBounds' and 'countedFromZero'
-- that tighten 'envFieldRanges' (skipping structs in @withBytes@). Assume all
-- candidates, re-analyse affected functions, and drop any bound a store goes
-- past until none drop (structs start zero-initialised, so bounds allowing 0
-- hold at the start). Returns 'Nothing' if no candidate survives.
boundFields :: Set.Set Text -> CallGraph -> [(Set.Set Text, Set.Set (Text, Text))] -> Map (Text, Text) Range
            -> (PassState, Env, Set.Set Text) -> Maybe (Env, PassState, Set.Set Text)
boundFields withBytes callGraph mentions bounds (pass, env, _) = go candidates
  where
    current k = Map.findWithDefault unknownRange k (envFieldRanges env)
    candidates = Map.mapMaybeWithKey tightens (Map.filterWithKey (\(st, _) _ -> Set.notMember (plainName st) withBytes) bounds)
    tightens k (Range lo hi) = someBound $
        Range (mfilter (\b -> maybe True (< b) (rLow (current k))) lo) (mfilter (\b -> maybe True (> b) (rHigh (current k))) hi)
    someBound r = r <$ guard (r /= unknownRange)
    go caps
        | Map.null caps = Nothing
        | held == caps = Just (env', pass', chgAgain)
        | otherwise = go held
      where
        assumed = env { envFieldRanges = Map.union (Map.mapWithKey (intersectRange . current) caps) (envFieldRanges env) }
        using = Map.keysSet caps
        changedFor = (Map.fromList (zip [0 ..] [ not (Set.disjoint using used) | (_, used) <- mentions ]) Map.!)
        (pass', env', chgAgain, _) = calleesFirstWith assumed callGraph changedFor (const False) pass
        -- A store to an element of a held array ('heldKey') is one to the
        -- field of its struct.
        given = Map.fromListWith hull [ (k, r) | (a, _) <- Map.elems (psDone pass'), ((st, f), r, _) <- suFields (anSummary a), let k = (plainName st, f), Map.member k caps ]
        held = Map.mapMaybeWithKey (\k r -> maybe (Just r) (someBound . within' r) (Map.lookup k given)) caps
        within' (Range lo hi) r = Range (mfilter (\b -> maybe False (>= b) (rLow r)) lo) (mfilter (\b -> maybe False (<= b) (rHigh r)) hi)

-- | @(elementStruct, fieldName)@ pairs where every struct field named
-- @fieldName@ holding @elementStruct@ is either an inline array or an owned
-- pointer ('envOwnedFields'), eligible for per-array field range tracking
-- ('envHeld').
heldArrays :: Env -> Set.Set (Text, Text)
heldArrays env = Map.keysSet (Map.filter and (Map.fromListWith (++)
    [ ((ctName t, g), [not (null (ctDims t)) || (ctPointers t == 1 && Set.member (s, g) (envOwnedFields env))])
    | (s, fields) <- Map.toList (envStructs env)
    , (g, ty) <- Map.toList fields
    , let t = resolveType env ty
    , Map.member (ctName t) (envStructs env)
    , ctPointers t <= 1
    , ctPointers t == 1 || not (null (ctDims t))
    ]))

-- | Find structs that are copied whole where neither side says which array it is
-- in. Such a copy can take values from any array to any other one, so their
-- ranges can't be kept apart.
copiedThrough :: Env -> [C.Node (Lexeme Text)] -> Set.Set Text
copiedThrough env nodes = Set.fromList
    [ ctName t
    | node <- nodes
    , Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- functionDefns node
    , let types = typesIn env params body
          own = Set.fromList ([ v | Just (v, _) <- map (declType env) params ] ++ [ v | Fix (VarDecl _ (L _ _ v) _) <- subnodes body ])
    , Fix (AssignExpr lhs C.AopEq rhs) <- subnodes body
    , not (isZeroValue env own rhs)
    , Just t <- [resolveType env <$> typeOfExpr env types lhs]
    , ctPointers t == 0, null (ctDims t), Map.member (ctName t) (envStructs env)
    , not (any inField [lhs, rhs])
    ]
  where
    -- An element of an array in a field, as in 'heldKey'.
    inField e = case span isIndex . reverse . pathSteps <$> pathOf e of
        Just (_ : _, rest) | Field _ : _ <- dropWhile (== Deref) rest -> True
        _                                                             -> False
    isIndex = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Find @(field, ptrParam, valParam)@ triples where a function writes
-- @ptrParam->field = valParam@ (neither parameter modified or having its
-- address taken) and every call passes an element address (@&x->h[i]@ or
-- @&x.h[i]@, or a local set to one) across at least two distinct field names
-- @h@ ('envParamStores'). Doesn't check 'heldArrays' or 'envHeld'.
paramStores :: [C.Node (Lexeme Text)] -> Map Text [(Text, Int, Int)]
paramStores nodes = Map.filter (not . null) $ Map.mapWithKey (\name -> filter (apart name)) direct
  where
    defs = [ (name, params, body) | n <- nodes, Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns n ]
    direct = Map.fromList
        [ (name, nub
            [ (f, j, k)
            | Fix (AssignExpr (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f))) C.AopEq rhs) <- subnodes body
            , Fix (VarExpr (L _ _ q)) <- [unParen rhs]
            , Just j <- [Map.lookup p paramIdx]
            , Just k <- [Map.lookup q paramIdx]
            , Set.notMember p changed, Set.notMember q changed
            ])
        | (name, params, body) <- defs
        , let paramIdx = Map.fromList [ (v, k) | (k, param) <- zip [0 ..] params, Just v <- [getParamName param] ]
              changed = assignedVars body <> Set.fromList [ v | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- subnodes body ]
        ]
    -- Every call must pass an element address from some @h[i]@ field, with at
    -- least two distinct field names across calls.
    apart name (_, j, _) = case traverse id (Map.findWithDefault [] (name, j) holders) of
        Just hs@(_ : _) -> length (nub hs) > 1
        _               -> False
    holders = Map.fromListWith (++)
        [ ((g, j), [holder locals arg])
        | (_, _, body) <- defs
        , let locals = Map.fromList [ (v, h) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- subnodes body, Just h <- [element ini] ]
        , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes body
        , Map.member g direct
        , (j, arg) <- zip [0 ..] args
        ]
    holder locals arg = case unParen arg of
        Fix (VarExpr (L _ _ v)) -> Map.lookup v locals
        x                       -> element x
    -- Extract holding field @h@ from @&x->h[i]@ or @&x.h[i]@.
    element x = case unParen x of
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess a _))) -> case unParen a of
            Fix (PointerAccess _ (L _ _ h)) -> Just h
            Fix (MemberAccess _ (L _ _ h))  -> Just h
            _                               -> Nothing
        _ -> Nothing

-- | Whether an expression is a call to an allocator ('envAllocSizes') or
-- zeroing allocator ('envZeroed').
isAllocation :: Env -> C.Node (Lexeme Text) -> Bool
isAllocation env e = case stripped e of
    Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) -> Map.member g (envAllocSizes env) || Set.member g (envZeroed env)
    _                                              -> False

-- | Find structs with fields that may start zero-initialised or change via
-- untyped pointer calls (outside 'freshObjects' allocations). This includes
-- untracked allocations and struct pointers passed to non-releasing calls
-- expecting another pointer type (e.g. @void *@).
startedIn :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
startedIn ctx body = nubOrd (allocated' ++ given)
  where
    env = fcEnv ctx
    followed = [ call | (_, _, call) <- freshObjects ctx body ]
    returnType = do
        L _ _ name <- fcLoc ctx
        sigReturn <$> Map.lookup name (envFunctions env)
    allocated' =
        [ st
        | (ty, call) <- [ (t, stripped x) | e@(Fix (CastExpr _ x)) <- subnodes body, isAllocation env x, Just t <- [exprType ctx e] ]
                     ++ [ (ty, stripped rhs) | Fix (VarDeclStmt d (Just rhs)) <- subnodes body, isAllocation env rhs, Just (_, ty) <- [declType env d] ]
                     ++ [ (ty, stripped rhs) | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes body, isAllocation env rhs, Just ty <- [exprType ctx lhs] ]
                     ++ [ (ty, stripped rhs) | Fix (Return (Just rhs)) <- subnodes body, isAllocation env rhs, Just ty <- [returnType] ]
        , Just st <- [structPointee env ty]
        , call `notElem` followed
        ]
    given =
        [ st
        | Fix (FunctionCall f args) <- subnodes body
        , not (isAssume f)
        , (k, a) <- zip [0 ..] args
        , Just st <- [exprType ctx (stripped a) >>= structPointee env]
        , not (ownType f k st)
        , not (releasedAt (fcSummaries ctx) (fcTypes ctx) f k)
        ]
    ownType f k st = case signatureOf ctx f of
        Just (_, sig) | Just (Just param) <- lookup k (zip [0 ..] (sigParams sig)) -> structPointee env (paramType param) == Just st
        _ -> False

-- | Struct types instantiated by value outside function prototypes (locals,
-- globals, arrays, constants, struct fields, and compound literals), which may
-- be zero-initialised.
declaredStructs :: Env -> C.Node (Lexeme Text) -> [Text]
declaredStructs env (Fix node) = case node of
    FunctionPrototype{} -> []
    VarDecl{} | Just (_, t) <- declType env (Fix node) -> self t ++ rest
    ConstDefn _ ty _ _ -> self (typeOfDecl ty) ++ rest
    CompoundLiteral ty _ -> self (typeOfDecl ty) ++ rest
    _ -> rest
  where
    rest = concatMap (declaredStructs env) (toList node)
    self ty = let t = resolveType env ty in [ ctName t | ctPointers t == 0, Map.member (ctName t) (envStructs env) ]

-- | Return unions and structs with non-zero initialisers. We treat those field
-- values as unconstrained.
initialisedWith :: Env -> C.Node (Lexeme Text) -> [Text]
initialisedWith env (Fix node) = case node of
    Union (L _ _ name) _ -> name : rest
    VarDeclStmt (Fix (VarDecl ty _ _)) (Just e) -> given (typeOfDecl ty) e ++ rest
    ConstDefn _ ty _ e -> given (typeOfDecl ty) e ++ rest
    CompoundLiteral ty e -> given (typeOfDecl ty) e ++ rest
    _ -> rest
  where
    rest = concatMap (initialisedWith env) (toList node)
    given ty e
        | allZero e = []
        | Fix (InitialiserList es) <- stripped e
        , let t = resolveType env ty
        , ctPointers t == 0
        , Just fs <- fieldsGiven env (const Nothing) t es
        , all (\(_, ft, me) -> maybe True (\x -> let ft' = resolveType env ft in (ctPointers ft' > 0 && null (ctDims ft')) || allZero x) me) fs
        = []
        | otherwise = [ ctName t | let t = resolveType env ty, ctPointers t == 0, Map.member (ctName t) (envStructs env) ]
    allZero (Fix e) = case e of
        InitialiserList es                      -> all allZero es
        LiteralExpr C.Int (L _ _ "0")           -> True
        LiteralExpr C.ConstId (L _ _ "nullptr") -> True
        LiteralExpr C.Bool (L _ _ "false")      -> True
        _                                       -> False

-- | Return struct pointer fields recursively initialised by non-zero top-level
-- initialisers outside functions; we leave sizes untracked.
initialisedFields :: Env -> C.Node (Lexeme Text) -> [(Text, Text)]
initialisedFields env (Fix node) = case node of
    FunctionDefn{} -> []
    VarDeclStmt (Fix (VarDecl ty _ _)) (Just ini@(Fix InitialiserList{})) -> given (typeOfDecl ty) ini ++ rest
    ConstDefn _ ty _ ini@(Fix InitialiserList{}) -> given (typeOfDecl ty) ini ++ rest
    CompoundLiteral ty ini -> given (typeOfDecl ty) ini ++ rest
    _ -> rest
  where
    rest = concatMap (initialisedFields env) (toList node)
    given ty ini = [ key | not (zeroInitialiser ini), (key, _) <- initialiserFields env (const Nothing) ty Nothing ]

-- | Plan specialised copies of callbacks and their closed direct callees. A
-- callback registered with values at 2 to 4 sites (@callbackValues@) is
-- replaced by one copy per site. A closed function called directly from those
-- copies with an argument derived from the callback's integer parameters gets
-- one copy per call site if that's at most 4 copies.
planCopies :: Env -> Map (Text, Text) (Map (Maybe Text) (Map Text Range)) -> [Function] -> (Map Text [(Text, Text)], [Function], [Function])
planCopies env stored fns = (callbackCopies, map supersede fns, concat (Map.elems copiesOf) ++ calleeCopies)
  where
    reg = envRegistered env
    targets = Set.fromList (concat (Map.elems (envThrough env)))
    defs = Map.fromListWith (flip (++)) [ (fnName fn, [fn]) | fn <- fns ]
    -- Map each indirectly called callback to all sites storing a field passed
    -- to it (for that callback or for any callback).
    sitesOf = Map.fromListWith Set.union
        [ (g, Set.fromList (Map.keys sitesG ++ maybe [] Map.keys (Map.lookup Nothing byCb)))
        | (k, byCb) <- Map.toList stored
        , Set.member k passed
        , (Just g, sitesG) <- Map.toList byCb
        , Set.member g targets
        , Set.notMember g (rdNamed reg)
        ]
    -- Sibling fields of the callback struct passed as arguments at callback
    -- calls.
    passed = Set.fromList
        [ (st, v)
        | fn <- fns
        , let types = fcTypes (fnCtx fn)
        , Fix (FunctionCall f args) <- subnodes (fnDefn fn)
        , Just (b, st, cb) <- [fieldAt env types f]
        , maybe False (Set.member cb) (Map.lookup st (rdStructs reg))
        , arg <- args
        , Just (b', st', v) <- [fieldAt env types arg]
        , st' == st
        , showNodePlain (unParen b) == showNodePlain (unParen b') ]
    callbackCopies = Map.fromList
        [ (g, [ (g <> "@" <> site, site) | site <- Set.toList sites ])
        | (g, sites) <- Map.toList sitesOf
        , Set.size sites >= 2, Set.size sites <= 4
        , Map.member g defs ]
    copiesOf = Map.mapWithKey (\g cs -> [ copy fn key (routes fn key) | (key, _) <- cs, fn <- Map.findWithDefault [] g defs ]) callbackCopies
    copy fn key callees = fn { fnKey = key, fnCallees = callees, fnSuperseded = False }
    supersede fn = if Map.member (fnName fn) callbackCopies then fn { fnSuperseded = True } else fn
    -- Find direct calls from a callback to closed functions passing
    -- parameter-tainted integer expressions. Return @(offset, callee)@.
    passing fn =
        [ (offset, h)
        | Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn offset _ _) _ h))) args) <- subnodes (fnDefn fn)
        , h /= fnName fn
        , Set.member h (envClosed env)
        , Map.member h defs
        , any (\a -> isJust (exprType (fnCtx fn) a >>= integerType env) && any (`Set.member` tainted fn) (valueVars a)) args
        ]
    -- Collect integer parameters and locals derived from parameters.
    tainted fn = go (Set.fromList [ p | p <- fnArgs fn, isJust (Map.lookup p (fcTypes (fnCtx fn)) >>= integerType env) ])
      where
        go set =
            let set' = set <> Set.fromList
                    [ v
                    | Fix n <- subnodes (fnDefn fn)
                    , (v, e) <- case n of
                        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just e) -> [(v, e)]
                        AssignExpr (Fix (VarExpr (L _ _ v))) _ e         -> [(v, e)]
                        _                                                -> []
                    , any (`Set.member` set) (valueVars e) ]
            in if set' == set then set else go set'
    -- Variables directly combined by arithmetic/casts/ternaries (excluding
    -- array indices and call arguments).
    valueVars (Fix e) = case e of
        VarExpr (L _ _ v) -> [v]
        ParenExpr x       -> valueVars x
        CastExpr _ x      -> valueVars x
        UnaryExpr _ x     -> valueVars x
        BinaryExpr x _ y  -> valueVars x ++ valueVars y
        TernaryExpr _ x y -> valueVars x ++ valueVars y
        _                 -> []
    -- Specialise a callee only when at most 4 @(copyKey, callOffset)@ sites
    -- target it.
    contexts = Map.filter (\cs -> length cs <= 4) $ Map.fromListWith (++)
        [ (h, [(key, offset)])
        | (g, cs) <- Map.toList callbackCopies
        , fn <- take 1 (Map.findWithDefault [] g defs)
        , (key, _) <- cs
        , (offset, h) <- passing fn ]
    calleeKey h key offset = h <> "@" <> key <> "@" <> T.pack (show offset)
    routes fn key = Map.fromList
        [ (offset, calleeKey h key offset)
        | (offset, h) <- passing fn
        , maybe False ((key, offset) `elem`) (Map.lookup h contexts) ]
    calleeCopies =
        [ copy fn (calleeKey h key offset) Map.empty
        | (h, cs) <- Map.toList contexts
        , (key, offset) <- cs
        , fn <- Map.findWithDefault [] h defs ]

-- | Functions called inside macro definitions or outside any function body,
-- where not all call sites can be analysed.
calledUnseen :: C.Node (Lexeme Text) -> Set.Set Text
calledUnseen = go False
  where
    go inFunction n@(Fix node) = case node of
        FunctionDefn _ _ body -> go True body
        PreprocDefineMacro{} -> callees n
        PreprocDefineConst{} -> callees n
        FunctionCall (Fix (VarExpr (L _ _ f))) args | not inFunction -> Set.insert f (foldMap (go inFunction) args)
        _ -> foldMap (go inFunction) node
    callees n = Set.fromList [ f | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes n ]

-- | Functions called in AST statements omitted from the function's CFG.
calledOffGraph :: Analysed -> Set.Set Text
calledOffGraph Analysed{anFunction = fn, anCfg = cfg} = Set.fromList [ f | (pos, f) <- callsOf [fnDefn fn], not (Set.member (pos, f) inGraph) ]
  where
    inGraph = Set.fromList (callsOf (concatMap cfgStmts (Map.elems cfg)))
    callsOf nodes = [ (pos, f) | n <- nodes, Fix (FunctionCall (Fix (VarExpr (L (C.AlexPn pos _ _) _ f))) _) <- subnodes n ]

-- | Under 'ClosedExcept', find address-taken functions with all indirect calls
-- inside the analysed program, plus closed function pointer types and targets.
-- Exclude functions or pointer types escaping via exports, public struct
-- fields, globals, casts, untyped slots, undefined callees, or indirect calls
-- in macros and top-level expressions.
throughOnly :: Env -> World -> Map Text [Text] -> [(FilePath, [C.Node (Lexeme Text)])] -> (Set.Set Text, Map Text [Text])
throughOnly env world targets files = case world of
    ClosedExcept out | not unseenThrough ->
        let open t = Set.member t out || Set.member t leaked || any (`Set.member` out) (holders t)
            typesOf g = [ t | (t, gs) <- Map.toList targets, g `elem` gs ]
            only = Set.fromList
                [ g
                | g <- concat (Map.elems targets)
                , Set.member g defined
                , Set.notMember g out, Set.notMember g escaping
                , all (not . open) (typesOf g) ]
        in (only, Map.filter (\gs -> not (null gs) && all (`Set.member` only) gs) targets)
    _ -> (Set.empty, Map.empty)
  where
    nodes = concatMap snd files
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ]
    -- Struct definitions visible in headers (@.h@).
    shared = Set.fromList [ name | (file, ns) <- files, ".h" `isSuffixOf` file, Fix (Struct (L _ _ name) _) <- concatMap subnodes ns ]
    -- Function pointer types that flow into untyped slots or unknown callees.
    leaked = Set.fromList [ t | (Right t, Nothing) <- slotFlows env nodes ]
    -- Identifiers appearing in casts or arguments to undefined functions.
    escaping = foldMap escapes nodes
    escapes (Fix node) = case node of
        CastExpr _ x -> names x <> escapes x
        FunctionCall (Fix (VarExpr (L _ _ f))) args | Set.notMember f defined -> foldMap names args <> foldMap escapes args
        _ -> foldMap escapes node
    names x = Set.fromList [ v | Fix (VarExpr (L _ _ v)) <- subnodes x ]
    -- Header struct fields, globals, and function returns exposing type @t@.
    holders t =
        [ f | (st, fields) <- Map.toList (envStructs env), Set.member st shared, (f, ft) <- Map.toList fields, isPointerTo t ft ]
        ++ [ v | (v, vt) <- Map.toList (envGlobals env), isPointerTo t vt ]
        ++ [ f | (f, sig) <- Map.toList (envFunctions env), isPointerTo t (sigReturn sig) ]
    isPointerTo t ty = let u = resolveType env ty in ctName u == t && ctPointers u >= 1
    -- Any indirect call in a macro (including macro parameters) or outside a
    -- function could invoke any address-taken function.
    unseenThrough = any (unseen False) nodes
    unseen inFunction n@(Fix node) = case node of
        FunctionDefn _ _ body -> unseen True body
        PreprocDefineMacro _ params _ -> throughIn (Set.fromList [ p | Fix (MacroParam (L _ _ p)) <- params ]) n
        PreprocDefineConst{} -> throughIn Set.empty n
        FunctionCall f args | not inFunction -> not (isName Set.empty f) || any (unseen inFunction) args
        _ -> any (unseen inFunction) node
    throughIn params n = or [ not (isName params f) | Fix (FunctionCall f _) <- subnodes n ]
    isName params (Fix f) = case f of
        VarExpr (L _ _ v)       -> Set.notMember v params
        LiteralExpr C.ConstId _ -> True
        _                       -> False

-- | Combine caller-supplied facts for each function in 'envThrough' with facts
-- from indirect calls through every matching function pointer type, merging
-- present entries with @both@.
givenThrough :: Map Text [Text] -> (v -> v -> v) -> Map Text v -> Map Text v
givenThrough types both given = Map.union (Map.mapMaybe id (Map.fromList [ (g, combined g) | g <- concat (Map.elems types) ])) given
  where
    combined g = case mapMaybe (`Map.lookup` given) (g : [ t | (t, gs) <- Map.toList types, g `elem` gs ]) of
        []     -> Nothing
        v : vs -> Just (List.foldl' both v vs)

-- | Function pointer types invoked by indirect calls omitted from the CFG.
calledOffGraphThrough :: Analysed -> Set.Set Text
calledOffGraphThrough Analysed{anFunction = fn, anCfg = cfg} = Set.fromList
    [ ctName (resolveType (fcEnv ctx) t) | (pos, f) <- callsOf [fnDefn fn], not (Set.member pos inGraph), Just t <- [exprType ctx f] ]
  where
    ctx = fnCtx fn
    inGraph = Set.fromList (map fst (callsOf (concatMap cfgStmts (Map.elems cfg))))
    callsOf nodes =
        [ (pos, f)
        | n <- nodes
        , Fix (FunctionCall f _) <- subnodes n
        , case f of
            Fix (VarExpr (L _ _ v)) -> Map.member v (fcTypes ctx)
            _                       -> True
        , Just (C.AlexPn pos _ _) <- [getAlexPosn f]
        ]

-- | Run buffer size analysis under 'OpenWorld' and return all reported errors.
checkBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizes = checkBufferSizesWith OpenWorld

checkBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkBufferSizesWith world = sizeErrors . analyseBufferSizesWith world

-- | We stop updating a bound between two arguments ('envGivenSums') if it got
-- larger more often than this.
maxImproved :: Int
maxImproved = 4

-- | Phase of optimistic integer field-range inference in the summary loop.
data FieldPhase
    = FirstRound
    | Checking (Map (Text, Text) Range) (Set.Set (Text, Text)) (Map (Text, Text) Integer)
      -- ^ Safe first-round fallback ranges, tightened fields, and watched
      -- fields with prior upper bounds.
    | FallingBack (Map (Text, Text) Range)
    | Safe

-- | Whole-program buffer size analysis results. Drops per-function fixpoint
-- summaries once convergence finishes so downstream passes do not retain them.
data Sizes = Sizes
    { szAnalysed  :: [(Function, CFG Text Facts, [(Facts, C.Node (Lexeme Text))])]
    , szSummaries :: Summaries
    , szOutside   :: Maybe (Set.Set Text)
      -- ^ Functions callable from outside the analysed program under
      -- 'ClosedExcept', or 'Nothing' under 'OpenWorld'.
    , szClosed    :: Set.Set Text
      -- ^ Set of functions with all callers visible in the analysed program.
    , szCounted   :: [Counted]
      -- ^ Live-object count fields detected by 'countedFields'.
    , szUnreached :: Set.Set Text
      -- ^ Closed direct-only functions unreachable from any entry point
      -- ('neverRun').
    , szWithBytes :: Set.Set Text
      -- ^ Structs (and nested by-value members) with fields that unions,
      -- non-zero initialisers, or raw byte stores may overwrite.
    , szExternal  :: Set.Set Text
      -- ^ Structs and unions (closed over embedded by-value members) exposed to
      -- external code: public-header aggregates under 'ClosedExcept', or all
      -- header aggregates under 'OpenWorld'.
    , szDesugared :: [(FilePath, [C.Node (Lexeme Text)])]
      -- ^ Desugared AST (before 'copiesPerTable') reused by downstream checkers.
    }

-- | Struct field counting live objects created by one function and released by
-- another.
data Counted = Counted
    { cnCount    :: (Text, Text)
      -- ^ Enclosing @(struct, field)@ of the counter.
    , cnMaker    :: Text
    , cnReleaser :: Text
    , cnObjectAt :: Int
      -- ^ 0-based parameter position of the object in 'cnReleaser'.
    , cnStruct   :: Text
      -- ^ Struct name of the counted objects.
    }
    deriving (Show, Eq)

-- | Live-object counters assumed to be at least 1 when decremented (their
-- holder-matching invariant is left to lifetime checking).
sizeCounted :: Sizes -> [Counted]
sizeCounted = szCounted

-- | Closed direct-only functions unreachable from any entry point
-- ('neverRun').
sizeUnreached :: Sizes -> Set.Set Text
sizeUnreached = szUnreached

-- | Find unreachable functions in @direct@ (closed, never address-taken). Start
-- from @unnamed@ (functions without calls) and propagate to functions where all
-- callers are dead.
neverRun :: Set.Set Text -> Set.Set Text -> [Function] -> Set.Set Text
neverRun direct unnamed fns = go (unnamed `Set.intersection` direct)
  where
    callers = Map.fromListWith (<>)
        [ (f, Set.singleton (fnName fn)) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
    go dead =
        let dead' = dead <> Set.filter (\f -> maybe False (`Set.isSubsetOf` dead) (Map.lookup f callers)) direct
        in if dead' == dead then dead else go dead'

-- | Return functions with all callers visible in the analysed program.
sizeClosed :: Sizes -> Set.Set Text
sizeClosed = szClosed

-- | Precomputed side-effect summaries reused by other checkers.
sizeSummaries :: Sizes -> Summaries
sizeSummaries = szSummaries

-- | Functions callable from outside the analysed program under 'ClosedExcept',
-- or 'Nothing' under 'OpenWorld'.
sizeOutside :: Sizes -> Maybe (Set.Set Text)
sizeOutside = szOutside

sizeWithBytes :: Sizes -> Set.Set Text
sizeWithBytes = szWithBytes

-- | Structs and unions exposed to external code (closed over embedded by-value
-- members), excluded from closed-world field invariants.
sizeExternal :: Sizes -> Set.Set Text
sizeExternal = szExternal

-- | Pre-specialisation desugared AST reused by nullability and lifetime checks.
sizeDesugared :: Sizes -> [(FilePath, [C.Node (Lexeme Text)])]
sizeDesugared = szDesugared

sizeErrors :: Sizes -> [ErrorInfo p]
sizeErrors Sizes{szAnalysed = analysed} = nubOrdOn (\e -> show (errLoc e, errContext e, errType e)) $
    concat $ parMap rseq fnErrors analysed
  where
    -- Deduplicate identical diagnostics from unrolled loops or specialised
    -- function copies.
    fnErrors (fn, cfg, stmts) =
        let errs =
                [ failureError (fnFile fn) fl
                | fl <- concat [ checkStmt (fnCtx fn) facts stmt | (facts, stmt) <- stmts ] ++ endFailures fn cfg
                     ++ overflowsOnce (concat [ overflowFailures (fnCtx fn) facts stmt | (facts, stmt) <- stmts ])
                ]
            forceErrs = List.foldl' (\() e -> errLoc e `seq` errContext e `seq` errType e `seq` ()) () errs
        in forceErrs `seq` errs

-- | Query interface for facts holding at a statement (or at a subexpression
-- position after refining across @&&@, @||@, and @?:@): integer lower/upper
-- bounds, strict orderings, pointer element counts, and non-null length
-- checks.
data Known = Known
    { knownLeast          :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownMost           :: Maybe C.AlexPosn -> Text -> Maybe Integer
    , knownElements       :: C.Node (Lexeme Text) -> Maybe Integer
    , knownBelow          :: Maybe C.AlexPosn -> Text -> Text -> Bool
      -- ^ Whether the first integer place is provably strictly less than the
      -- second at the given position.
    , knownAtMost         :: Maybe C.AlexPosn -> Text -> Text -> Bool
      -- ^ Whether the first integer place is provably less than or equal to the
      -- second at the given position.
    , knownMayNeedNonNull :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))] -> Maybe IntType -> C.Node (Lexeme Text) -> [Text] -> Bool
      -- ^ Whether a length argument may be >= 1 while all buffer argument
      -- lengths are <= 0 under the given branch conditions.
    , knownHolds          :: C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool
      -- ^ Whether an integer comparison holds at an expression in the
      -- statement. The comparison doesn't have to be in the program.
    }

-- | Statement-level 'Known' queries indexed by @file@, then @fnPos@, and then
-- @(cfgNodeId, stmtIndex)@.
leastBefore :: Sizes -> Map FilePath (Map C.AlexPosn (Map (Int, Int) Known))
leastBefore Sizes{szAnalysed = analysed} = Map.fromListWith (Map.unionWith (Map.unionWith eitherCopy))
    [ (fnFile fn, Map.singleton pos (Map.fromList [ (key, knownIn (fnCtx fn) facts stmt) | (key, (facts, stmt)) <- zip keys stmts, facts /= Unreached ]))
    | (fn, cfg, stmts) <- analysed
    -- Skip superseded functions; combine facts across their 'planCopies'
    -- copies.
    , not (fnSuperseded fn)
    , Just (L pos _ _) <- [fcLoc (fnCtx fn)]
    , let keys = [ (cfgNodeId n, i) | n <- Map.elems cfg, i <- [0 .. length (cfgStmts n) - 1] ]
    ]
  where
    -- Merge 'Known' across specialised copies, keeping only bounds valid in
    -- every copy reaching the statement.
    eitherCopy a b = Known
        { knownLeast = \pos v -> min <$> knownLeast a pos v <*> knownLeast b pos v
        , knownMost = \pos v -> max <$> knownMost a pos v <*> knownMost b pos v
        , knownElements = \e -> min <$> knownElements a e <*> knownElements b e
        , knownBelow = \pos v w -> knownBelow a pos v w && knownBelow b pos v w
        , knownAtMost = \pos v w -> knownAtMost a pos v w && knownAtMost b pos v w
        , knownMayNeedNonNull = \call conds lenInt lenArg argLens ->
            knownMayNeedNonNull a call conds lenInt lenArg argLens
            || knownMayNeedNonNull b call conds lenInt lenArg argLens
        , knownHolds = \e c -> knownHolds a e c && knownHolds b e c
        }
    knownIn ctx facts stmt =
        let evaluated = evaluatedWithFacts ctx facts stmt
            at = Map.fromListWith both
                [ (p, least ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            atMost = Map.fromListWith (\f g v -> max <$> f v <*> g v)
                [ (p, most ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            factsAt e = fromMaybe facts (listToMaybe [ fs | (fs, _, e') <- evaluated, e' == e ])
            belowAt = Map.fromListWith (\f g v w -> f v w && g v w)
                [ (p, below ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
            atMostRelAt = Map.fromListWith (\f g v w -> f v w && g v w)
                [ (p, atMostRel ctx fs) | (fs, _, e) <- evaluated, Just (L p _ _) <- [getLexeme e] ]
        in Known
            { knownLeast = \pos -> fromMaybe (least ctx facts) (pos >>= (`Map.lookup` at))
            , knownMost = \pos -> fromMaybe (most ctx facts) (pos >>= (`Map.lookup` atMost))
            , knownElements = \e -> let fs = factsAt e in sizeOf ctx fs e >>= lowerBound fs
            , knownBelow = \pos -> fromMaybe (below ctx facts) (pos >>= (`Map.lookup` belowAt))
            , knownAtMost = \pos -> fromMaybe (atMostRel ctx facts) (pos >>= (`Map.lookup` atMostRelAt))
            , knownMayNeedNonNull = \call conds lenInt lenArg argLens ->
                mayNeedNonNull ctx (factsAt call) conds lenInt lenArg argLens
            , knownHolds = \e c -> let fs = factsAt e in comparesIntegers ctx fs c && null (unheld ctx fs c)
            }
    comparesIntegers ctx fs = \case
        Fix (BinaryExpr a op b) -> isJust (comparison op) && all (\x -> not (pointerSide ctx fs x) && isJust (ivType (intValue ctx fs x))) [a, b]
        _                       -> False
    mayNeedNonNull ctx fs0 conds lenInt lenArg argLens =
        let fs1 = List.foldl' (\fs (truth, c) -> narrow ctx truth c fs) fs0 conds
            fs2 = List.foldl' (assumeNonPositive ctx) fs1 argLens
        in case fs2 of
            Unreached -> False
            _ ->
                let iv = convertValue ctx fs2 lenInt (intValue ctx fs2 lenArg)
                    nonPositive = maybe False (<= 0) (rHigh (ivRange iv))
                        || any (upperLinAtMost fs2 0) (upperForms fs2 iv)
                in not nonPositive
    assumeNonPositive ctx fs v0 = case fs of
        Unreached -> Unreached
        _ ->
            let v = placeNamed ctx v0
                tyRange = maybe unknownRange itCanHold (Map.lookup v (fcTypes ctx) >>= integerType (fcEnv ctx))
                lo = least ctx fs v0
                r = intersectRange (Range lo Nothing)
                    (intersectRange tyRange (intersectRange (placeRange ctx v fs) (Range Nothing (Just 0))))
            in case r of
                Range (Just 0) (Just 0) -> settle v 0 fs
                _                       -> setRange v r fs
    -- Merge facts when a macro expands to multiple nodes at the same position.
    both f g v = min <$> f v <*> g v
    least _ Unreached _ = Nothing
    least ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rLow (placeRange ctx v facts), lowerLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (maximum ks)
    below _ Unreached _ _ = False
    below ctx facts v w = lowerLinAtLeast facts 1 (linVar (placeNamed ctx w) `linMinus` linVar (placeNamed ctx v))
    atMostRel _ Unreached _ _ = False
    atMostRel ctx facts v w = lowerLinAtLeast facts 0 (linVar (placeNamed ctx w) `linMinus` linVar (placeNamed ctx v))
    most _ Unreached _ = Nothing
    most ctx facts v0 =
        let v = placeNamed ctx v0
        in case catMaybes [rHigh (placeRange ctx v facts), upperLin facts (linVar v)] of
            [] -> Nothing
            ks -> Just (minimum ks)

-- | Maximum call-chain depth for propagating 'envCallPlaces'.
callPlaceRounds :: Int
callPlaceRounds = 4

-- | Paired length and count paths rooted at unmodified parameters of each
-- function ('envCallPlaces').
callPlaces :: [Function] -> Map Text [ParamPlace]
callPlaces fns = Map.map nubOrd $ Map.fromListWith (++)
    [ (fnName fn, places)
    | fn <- fns
    , let ctx = fnCtx fn
          places =
              [ ParamPlace k steps'
              | pr <- fcPairs ctx
              , n <- prLength pr : toList (prCount pr) ++ toList (prOffset pr)
              , Just info <- [Map.lookup n (fcPaths ctx)]
              , let Path root steps = piPath info
              , Just k <- [Map.lookup root (fnParams fn)]
              , not (null steps)
              , Just steps' <- [paramSteps (fnParams fn) steps]
              ]
    , not (null places)
    ]

analyseBufferSizes :: [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizes = analyseBufferSizesWith OpenWorld

analyseBufferSizesWith :: World -> [(FilePath, [C.Node (Lexeme Text)])] -> Sizes
analyseBufferSizesWith world parsed =
    let desugared = desugar parsed
        files = scopeMacros (copiesPerTable desugared)
        allNodes = concatMap snd files
        baseEnv = withHeld allNodes (collectEnv allNodes)
        (functionTypes, fromOutside, retPlaces, holdsMap, heldSet, paramSt, valuesIn, called, parsedNamesByFile, initialised) = runEval $ do
            ft <- rpar (let !m = functionTargets baseEnv allNodes in m)
            fo <- rpar (let !s = typesFromOutside baseEnv outside files in s)
            rp <- rpar (let !m = returnedPlaces allNodes in m)
            hm <- rpar (let !m = holds baseEnv in m)
            hs <- rpar (let !s = Set.filter ((`Set.notMember` copiedThrough baseEnv allNodes) . fst) (heldArrays baseEnv) in s)
            ps <- rpar (let !m = paramStores allNodes in m)
            vi <- rpar (let !m = Map.fromListWith (<>) [ (file, foldMap usedAsValues nodes) | (file, nodes) <- files ] in m)
            cl <- rpar (let !s = Set.fromList [ f | node <- allNodes, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes node ] in s)
            ini <- rpar (let !xs = [ (key, Nothing) | node <- allNodes, key <- initialisedFields baseEnv node ] in length xs `seq` xs)
            pn <- rseq (let !m = Map.fromListWith (<>) [ (file, Set.fromList [ v | node <- ns, Fix (VarExpr (L _ _ v)) <- subnodes node ]) | (file, ns) <- parsed ] in m)
            return (ft, fo, rp, hm, hs, ps, vi, cl, pn, ini)
        env0 = baseEnv
            { envUnnamed = unnamed
            , envHolds = holdsMap
            , envKeeps = keptParams baseEnv (Map.withoutKeys functionTypes fromOutside) allNodes
            , envReturnsPlace = retPlaces
            , envHeld = heldSet
            , envParamStores = paramSt
            , envObjects = if Set.disjoint called (Map.keysSet Libraries.objectMakers) then Map.empty else Map.fromListWith (++) [ (st, [(f, n)]) | ((st, f), n) <- Map.toList (numbersOf baseEnv allNodes) ]
            }
        asValues = (fold valuesIn, valuesIn)
        -- Pointer-array parameter positions that each function only reads via
        -- indexing.
        holds e = Map.filter (not . Set.null) $ Map.fromList
            [ (name, Set.fromList [ k | (k, (p, _)) <- zip [0 ..] own, Set.member p (holdingParams e own body) ])
            | node <- allNodes
            , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns node
            , let own = mapMaybe (declType e) params ]
        -- Functions neither directly called nor used as values (checking the
        -- pre-desugar AST too so inlined helper names still count as used;
        -- scoped colliding static functions match only within their own file).
        parsedNamesAll = fold parsedNamesByFile
        seenInParsed file name =
            let bare = unscopeStatic name
            in if bare == name then Set.member name parsedNamesAll else Set.member bare (Map.findWithDefault Set.empty file parsedNamesByFile)
        unnamed = Set.fromList
            [ name
            | (file, nodes) <- files, node <- nodes
            , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- functionDefns node
            , Set.notMember name called
            , Set.notMember name (fst asValues)
            , not (seenInParsed file name)
            ]
        outside = case world of { ClosedExcept out -> Just out; OpenWorld -> Nothing }
        storeSummaries = summariseWith env0 outside retPlaces functionTypes fromOutside files
        (through, closedTypes) = throughOnly env0 world functionTypes files
        functionsWith e = concat $ parMap rseq (\(file, nodes) ->
            let fs = concatMap (functionsOf e storeSummaries world asValues called through file) nodes
                !forceFs = List.foldl' (\() fn -> Map.size (fcPaths (fnCtx fn)) `seq` length (fcPairs (fnCtx fn)) `seq` ()) () fs
            in forceFs `seq` fs) files
        -- Iteratively propagate 'envCallPlaces' upwards across call chains for
        -- up to 'callPlaceRounds' rounds, rebuilding only functions that
        -- directly call a function whose 'envCallPlaces' entry changed.
        directCallees fn = Set.fromList [ f | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
        rebuildFn e fn = case functionsIn e storeSummaries world asValues called through (fcBuild (fnCtx fn)) (fnFile fn) (fnDefn fn) of
            [fn'] -> Map.size (fcPaths (fnCtx fn')) `seq` length (fcPairs (fnCtx fn')) `seq` fn'
            _     -> fn { fnCtx = (fnCtx fn) { fcEnv = e } }
        settlePlaces e fnsCalls n
            | n <= (0 :: Int) || Set.null changed = (e, map fst fnsCalls)
            | otherwise =
                let e' = e { envCallPlaces = places }
                    step (fn, cs)
                        | Set.disjoint changed cs = let !fn' = fn { fnCtx = (fnCtx fn) { fcEnv = e' } } in (fn', cs)
                        | otherwise               = let !fn' = rebuildFn e' fn in (fn', cs)
                    fnsCalls' = parMap rseq step fnsCalls
                in settlePlaces e' fnsCalls' (n - 1)
          where
            places = callPlaces (map fst fnsCalls)
            changed = changedKeys (envCallPlaces e) places
        -- 'withHeld' uses the pairs too, so we run it again without those of
        -- structs written as raw bytes.
        envSafe
            | Set.null forged = env0
            | otherwise = withHeld allNodes (withOverwritten forged env0)
        forged = forgedStructs storeSummaries
        (env1, functions0) = settlePlaces envSafe [ (fn, directCallees fn) | fn <- functionsWith envSafe ] callPlaceRounds
        -- Global variable names that also name a function in another TU;
        -- kept in 'mentions' despite appearing in 'fcTypes'.
        globalFns = Set.intersection (Map.keysSet (envGlobals env0)) (Set.fromList (map fnName functions0))
        -- Per-function summary dependencies: direct call targets, non-local
        -- identifiers, macro constants, indirect call targets, and accessed
        -- struct fields.
        mentions = parMap rseq (\fn ->
            let types = fcTypes (fnCtx fn)
                !ns = Set.fromList
                    ([ v
                     | Fix nd <- subnodes (fnDefn fn)
                     , v <- case nd of
                         FunctionCall (Fix (VarExpr (L _ _ w))) _ -> [w]
                         VarExpr (L _ _ w)
                             | Map.notMember w types || (not (Set.null globalFns) && Set.member w globalFns) -> [w]
                         LiteralExpr C.ConstId (L _ _ w) -> [w]
                         _ -> []
                     ] ++ calledThrough fn)
                !fs = fieldsUsed fn
            in (ns, fs)) functions0
        -- Possible target functions of indirect calls inside @fn@.
        calledThrough fn =
            [ g
            | Fix (FunctionCall f _) <- subnodes (fnDefn fn)
            , case f of
                Fix (VarExpr (L _ _ v)) -> Map.member v (fcTypes (fnCtx fn))
                _                       -> True
            , Just t <- [exprType (fnCtx fn) f]
            , g <- targetsOf storeSummaries (ctName (resolveType env0 t))
            ]
        fieldsUsed fn = Set.fromList
            [ k
            | e@(Fix node) <- subnodes (fnDefn fn)
            , case node of
                PointerAccess{} -> True
                MemberAccess{}  -> True
                _               -> False
            , Just k <- [fieldKey (fnCtx fn) e]
            ]
        -- Functions closed across all their definitions and never called from
        -- unseen contexts (macros/top-level), so all caller facts are visible.
        closed = Set.fromList [ fnName fn | fn <- functions0, fnClosed fn ]
            `Set.difference` Set.fromList [ fnName fn | fn <- functions0, not (fnClosed fn) ]
            `Set.difference` foldMap (foldMap calledUnseen . snd) files
        apart = Map.fromListWith Set.intersection
            [ (f, Set.fromList [ (i, j) | (i, p) <- given, (j, q) <- given, separate (fnCtx fn) p q ])
            | fn <- functions0
            , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnDefn fn)
            , Set.member f closed, Set.notMember f (fst asValues)
            , let given = [ (k, p) | (k, arg) <- zip [0 ..] args, Just p <- [targetOf (fnCtx fn) arg] ] ]
        callGraph0 = mkCallGraph (zip functions0 (map fst mentions))
        (first, known, firstChgAgain, _) = calleesFirstWith env1 { envApart = apart, envClosed = closed <> Map.keysSet closedTypes, envThrough = closedTypes } callGraph0 (const True) (const False) emptyPass
        closed' = (closed <> Map.keysSet closedTypes)
            `Set.difference` foldMap (calledOffGraph . fst) (psDone first)
            `Set.difference` foldMap (\t -> Set.insert t (Set.fromList (Map.findWithDefault [] t closedTypes))) (foldMap (calledOffGraphThrough . fst) (psDone first))
        -- Structs (and nested by-value members) with fields that unions,
        -- non-zero initialisers, or raw byte stores may overwrite.
        withBytes = inStructs (Set.fromList (concatMap (concatMap (initialisedWith env0) . snd) files) <> rawStructs storeSummaries)
        inStructs set =
            let set' = set <> Set.fromList
                    [ ctName u
                    | st <- Set.toList set
                    , ft <- maybe [] Map.elems (Map.lookup st (envStructs env0))
                    , let u = resolveType env0 ft
                    , ctPointers u == 0
                    , Map.member (ctName u) (envStructs env0) ]
            in if set' == set then set else inStructs set'
        headerAggregates = Set.fromList
            [ n
            | (file, nodes) <- files
            , ".h" `isSuffixOf` file
            , node <- nodes
            , Fix m <- topSubnodes node
            , n <- case m of
                Struct (L _ _ s) _ -> [s]
                Union (L _ _ s) _  -> [s]
                _                  -> []
            ]
        externalStructs = structsWithin env0 (fromMaybe headerAggregates (publicStructs storeSummaries))
        blocked = withBytes <> externalStructs
        -- Structs that a client can't see (defined only in @.c@ files if we don't
        -- know the public headers), constructed solely via 'freshObjects'
        -- allocations. Initial field ranges derive from
        -- 'madeFields' instead of defaulting to 0.
        defined suffix = Set.fromList [ n | (file, nodes) <- files, suffix file, node <- nodes, Fix (Struct (L _ _ n) _) <- topSubnodes node ]
        opaque = case publicStructs storeSummaries of
            Just _  -> defined (const True) `Set.difference` externalStructs
            Nothing -> defined (".c" `isSuffixOf`) `Set.difference` defined (not . (".c" `isSuffixOf`))
        followed = Set.fromList (concatMap (Map.elems . fcFresh . fnCtx) functions0)
        started = Set.fromList (concatMap (concatMap (declaredStructs env0) . snd) files ++ concat (parMap rseq (\fn -> let !xs = startedIn (fnCtx fn) (fnDefn fn) in length xs `seq` xs) functions0))
        fresh = (opaque `Set.intersection` followed) `Set.difference` (started <> withBytes)
        -- Retain only live-object counters where both maker and releaser are
        -- closed.
        counted = filter (\cn -> all (`Set.member` closed') [cnMaker cn, cnReleaser cn]) (countedFields functions0)
        withClosed = known { envClosed = closed', envFollowed = fresh, envGrowing = growingFields known blocked allNodes, envLive = Set.fromList (map cnCount counted) }
        -- Detect callback registrations once closed functions are known, then
        -- re-analyse functions touching callback structs or registrars.
        registered = registeredIn withClosed withBytes allNodes
        registeredFields = Set.fromList [ (st, f) | (st, _) <- Map.toList (rdStructs registered), f <- maybe [] Map.keys (Map.lookup st (envStructs env0)) ]
        storing = Map.keysSet (rdRegisters registered) <> Map.keysSet (rdAlone registered)
        mentionsAt = Map.fromList (zip [0 ..] mentions)
        reRegistered i = maybe False (\(names, used) -> not (Set.disjoint registeredFields used && Set.disjoint storing names)) (Map.lookup i mentionsAt)
        (firstRegistered, knownRegistered, regChgAgain)
            | Map.null (rdStructs registered) = (first, withClosed, firstChgAgain)
            | otherwise = let (p, e, c, _) = calleesFirstWith withClosed { envRegistered = registered } callGraph0 reRegistered (const False) first in (p, e, c)
        -- Plan specialised callback/callee copies ('planCopies') using
        -- first-pass stored callback values.
        storedFirst = mergeMaps (Map.unionWith (Map.unionWith hull)) [ m | (a, _) <- Map.elems (psDone firstRegistered), let m = suStored (anSummary a), not (Map.null m) ]
        (callbackCopies, marked, copies) = planCopies knownRegistered storedFirst functions0
        functions1 = marked ++ copies
        mentionsByName = Map.fromList (reverse [ (fnName fn, m) | (fn, m) <- zip functions0 mentions ])
        mentions1 = mentions ++ [ Map.findWithDefault (Set.empty, Set.empty) (fnName c) mentionsByName | c <- copies ]
        callGraph1 = if null copies then callGraph0 else mkCallGraph (zip functions1 (map fst mentions1))
        withCopies = knownRegistered { envCopies = callbackCopies, envClosed = envClosed knownRegistered <> Set.fromList (map fnKey copies) }
        supersededAt = Set.fromList [ i | (i, fn) <- zip [0 ..] marked, fnSuperseded fn ]
        reCopied i = i >= length functions0 || Set.member i supersededAt || reRegistered i
        (firstCopied, knownCopied, copiedChgAgain)
            | null copies = (firstRegistered, knownRegistered, regChgAgain)
            | otherwise = let (p, e, c, _) = calleesFirstWith withCopies callGraph1 reCopied (const False) firstRegistered in (p, e, c)
        settledFirst = summaries initialised blocked externalStructs functions1 callGraph1 mentions1 FirstRound knownCopied copiedChgAgain summaryRounds firstCopied
        -- Verify candidate field bounds ('comparedBounds', 'countedFromZero') after initial
        -- convergence so nothing depends on unverified bounds, then re-settle
        -- with surviving bounds.
        bounds = Map.unionWith (\(Range lo _) (Range _ hi) -> Range lo hi)
            (Map.fromSet (const (Range (Just 0) Nothing)) (countedFromZero functions1))
            (Range Nothing . Just <$> Map.fromListWith max (concat (parMap rseq (\fn -> let !xs = comparedBounds fn in length xs `seq` xs) functions1)))
        bounded' = boundFields blocked callGraph1 mentions1 bounds settledFirst
        settleAgain (env', pass', chg') = summaries initialised blocked externalStructs functions1 callGraph1 mentions1 Safe env' chg' summaryRounds pass'
        settledBounds = maybe settledFirst settleAgain bounded'
        settledAll = let (p, _, _) = maybe settledBounds settleAgain (smallerNeeds (zip functions1 (map fst mentions1)) settledBounds) in p
        analysed = [ (anFunction a, anCfg a, anFacts a) | (a, _) <- Map.elems (psDone settledAll), not (fnSuperseded (anFunction a)) ]
    in Sizes analysed storeSummaries outside closed' counted (neverRun (closed' `Set.difference` fst asValues) unnamed functions0) withBytes externalStructs desugared
  where
    -- Balanced pairwise 'Map.unionWith' reduction so merging thousands of small
    -- per-function summary maps stays O(entries * log N).
    mergeMaps :: Ord k => (v -> v -> v) -> [Map k v] -> Map k v
    mergeMaps _ []  = Map.empty
    mergeMaps _ [m] = m
    mergeMaps f ms  = mergeMaps f (pair ms)
      where
        pair (a : b : rest) = Map.unionWith f a b : pair rest
        pair rest           = rest
    -- Iterate interprocedural summaries (returns, field ranges/sizes, caller
    -- arguments, and requirements) to fixpoint, re-analysing only functions
    -- affected by changed summaries. Any pointer field assigned an unknown
    -- size drops its size summary.
    summaries initialised withBytes externalStructs functions0 callGraph mentions = go Map.empty
      where
        calledByName = Set.fromList [ f | fn <- functions0, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes (fnDefn fn) ]
        -- Specialised copy keys ('planCopies').
        copyKeys = Set.fromList [ fnKey fn | fn <- functions0, fnKey fn /= fnName fn ]
        staticClosed = calledByName <> copyKeys
        go improved phase env changedNames n pass
            | not changed = (pass, env, changedNames)
            | n <= 1, Checking safe _ _ <- phase = go improved' (FallingBack safe) envNext changedAll' summaryRounds pass'
            | n <= 1 =
                let fallback = case phase of
                        FallingBack safe -> safe
                        _                -> Map.empty
                    safeEnv = envNext
                        { envFieldRanges = fallback
                        , envFields = Map.empty
                        , envGiven = Map.empty
                        , envGivenSums = Map.empty
                        , envUnreached = Set.empty
                        , envStored = Map.empty
                        , envStoredSums = Map.empty
                        , envSlots = Map.empty
                        }
                    (passFb, envFb, chgFb, _) = calleesFirstWith safeEnv callGraph (const True) (const False) pass'
                in (passFb, envFb, chgFb)
            | otherwise = go improved' phase' envNext changedAll' (n - 1) pass'
          where
            analysed = filter (not . fnSuperseded . anFunction) (map fst (Map.elems (psDone pass)))
            -- Combine integer field ranges across stores (including 0, or
            -- 'suMadeFields' for 'envFollowed' structs, skipping @withBytes@).
            -- Round 1 tries optimistic non-wrapping ranges; once other summaries
            -- settle, any exceeded range is dropped (falling back to the safe
            -- round-1 ranges if we hit 'summaryRounds').
            ranges pick = Map.filterWithKey (\(st, _) _ -> Set.notMember (plainName st) withBytes) $ everyHolder $
                Map.fromListWith hull $
                    [ (k, if Set.member (fst k) followed then pick (r, h) else hull (exactly 0) (pick (r, h))) | a <- analysed, (k, r, h) <- suFields (anSummary a) ]
                    ++ [ (k, r) | a <- analysed, (k, r) <- suMadeFields (anSummary a), Set.member (fst k) followed ]
            -- Synchronise qualified held-array keys ('heldKey') with their
            -- unqualified struct key: unqualified writes apply to every held
            -- array, and unqualified reads see the hull across all held arrays.
            everyHolder m =
                let name = plainName
                    held = Map.fromListWith hull [ ((name st, f), r) | ((st, f), r) <- Map.toList m, T.any (== '@') st ]
                    plain k = Map.lookup k m
                in Map.mapWithKey (\(st, f) r ->
                        if T.any (== '@') st then maybe r (hull r) (plain (name st, f))
                        else maybe r (hull r) (Map.lookup (st, f) held)) m
                   `Map.union` held
            followed = envFollowed env
            -- Watch a field written from an unmodified parameter when its inferred
            -- range stops at @typeMax - 1@, returning that upper bound.
            watch k@(st, f) g = do
                t <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env
                top <- rHigh (itCanHold t)
                hi <- rHigh g
                guard (hi == top - 1)
                guard (any (storesParam k . anFunction) analysed)
                return hi
            -- Accelerate slow countdown convergence (e.g. a caller passing
            -- @field - 1@ to a setter, shaving 1 off @hi@ each round) by jumping
            -- straight to the hull of non-setter stores and constant comparisons;
            -- subsequent checking rounds drop the jump if any store exceeds it.
            below k hi g = do
                guard (rHigh g == Just (hi - 1))
                let rest = givenBy k (not . storesParam k) ++ [ Range (Just 0) (Just (maximum cs)) | let cs = comparedWith k, not (null cs) ]
                guard (not (null rest))
                return (foldr1 hull rest)
            -- Non-negative constants compared against field @k@ anywhere in the
            -- program.
            comparedWith k =
                [ c
                | a <- analysed
                , let ctx = fnCtx (anFunction a)
                , Fix (BinaryExpr x op y) <- subnodes (fnDefn (anFunction a))
                , isJust (comparison op)
                , (field, other) <- [(x, y), (y, x)]
                , fieldKey ctx field == Just k
                , Range (Just c) (Just c') <- [rangeOf ctx noFacts other]
                , c == c', c >= 0
                ]
            givenBy k wanted =
                [ if Set.member (fst k) followed then r else hull (exactly 0) r
                | a <- analysed, wanted (anFunction a), (k', r, _) <- suFields (anSummary a), k' == k ]
                ++ [ r | a <- analysed, (k', r) <- suMadeFields (anSummary a), k' == k, Set.member (fst k) followed ]
            storesParam k fn = or
                [ fieldKey (fnCtx fn) lhs == Just k
                | Fix (AssignExpr lhs C.AopEq (Fix (VarExpr (L _ _ p)))) <- subnodes (fnDefn fn)
                , p `elem` fnArgs fn
                , Set.notMember p (assignedVars (fnDefn fn)) ]
            (fieldRanges', phase') = case phase of
                FirstRound -> (ranges snd, Checking (ranges fst) Set.empty Map.empty)
                -- Once other summaries settle, drop any optimistic field range
                -- exceeded by actual stores and tighten each field at most once
                -- (accelerating watched decrement chains) so iteration terminates.
                Checking safe tightened watched
                    | Set.null changedNames && Set.null changedGiven && envFields env == fields ->
                        let given' = ranges fst
                            kept = Map.filterWithKey (\k r -> maybe True (`within` r) (Map.lookup k given')) (envFieldRanges env)
                            tighter = Map.filterWithKey (\k g -> Set.notMember k tightened && g /= unknownRange && maybe False (\r -> g `within` r && g /= r) (Map.lookup k kept)) given'
                            -- Watched field upper bound dropped by 1 again;
                            -- accelerate via 'below'.
                            lower = Map.mapMaybeWithKey (\k hi -> below k hi =<< Map.lookup k given') (Map.intersection watched kept)
                            early = Map.mapMaybeWithKey (\k g -> watch k g >>= \hi -> guard (any (< hi) (comparedWith k)) >> below k (hi + 1) g) tighter
                        in (Map.unions [lower, early, tighter, kept], Checking safe (tightened <> Map.keysSet tighter) (Map.mapMaybeWithKey watch (tighter `Map.difference` early)))
                    | otherwise -> (envFieldRanges env, Checking safe tightened watched)
                FallingBack safe -> (safe, Safe)
                Safe -> (envFieldRanges env, Safe)
            -- Recompute caller argument ranges, sums, callback stores, and
            -- field sizes in parallel across the current round's summaries.
            (fields, given, sumsNow, stored, storedSums, slots) = runEval $ do
                fld <- rpar (let !m = Map.filterWithKey (\(st, _) _ -> Set.notMember (plainName st) externalStructs && Set.notMember (plainName st) (envOverwritten env)) $
                                        Map.mapMaybe id $ Map.fromListWith (\a b -> min <$> a <*> b)
                                            (initialised ++ concatMap (suStores . anSummary) analysed)
                             in m)
                gv <- rpar (let !m = Map.filter (not . Map.null) $ Map.map (Map.filter (/= unknownRange)) $ (`Map.restrictKeys` envClosed env) $
                                        givenThrough (envThrough env) (Map.intersectionWith hull)
                                            (mergeMaps (Map.unionWith hull) [ m' | a <- analysed, let m' = suGives (anSummary a), not (Map.null m') ])
                            in m)
                sn <- rpar (let !m = (`Map.restrictKeys` envClosed env) $
                                        givenThrough (envThrough env) (Map.intersectionWith min)
                                            (mergeMaps (Map.intersectionWith min) [ m' | a <- analysed, let m' = suGivesSums (anSummary a), not (Map.null m') ])
                            in m)
                st <- rpar (let !m = mergeMaps (Map.unionWith (Map.unionWith hull)) [ m' | a <- analysed, let m' = suStored (anSummary a), not (Map.null m') ] in m)
                ss <- rpar (let !m = mergeMaps Map.union [ m' | a <- analysed, let m' = suStoredSums (anSummary a), not (Map.null m') ] in m)
                sl <- rseq (let !m = mergeMaps hull [ m' | a <- analysed, let m' = suSlots (anSummary a), not (Map.null m') ] in m)
                return (fld, gv, sn, st, ss, sl)
            -- A loop that removes elements can make a bound 1 larger in each
            -- round. We keep the old one after a few times, as it still holds.
            improved' = Map.unionWith (Map.unionWith (+)) improved $
                Map.intersectionWith (\old now -> Map.mapMaybe id (Map.intersectionWith (\a b -> 1 <$ guard (b > a)) (Map.fromList old) now)) (envGivenSums env) sumsNow
            givenSums = Map.map Map.toList $ Map.filter (not . Map.null) $ Map.mapWithKey lasting sumsNow
            lasting f now = Map.unionWith min now $
                Map.fromList (Map.findWithDefault [] f (envGivenSums env)) `Map.restrictKeys` often
              where
                often = Map.keysSet now `Set.intersection` Map.keysSet (Map.filter (> maxImproved) (Map.findWithDefault Map.empty f improved'))
            -- Closed functions (named callees, specialised copies, or unused)
            -- without reachable call sites in this round.
            unreached = (envClosed env `Set.intersection` (staticClosed <> envUnnamed env)) `Set.difference` foldMap (Map.keysSet . suGives . anSummary) analysed
            writtenFields = Set.fromList [ (plainName st, f) | a <- analysed, ((st, f), _, _) <- suFields (anSummary a) ]
            env' = env { envFields = fields, envFieldRanges = fieldRanges', envWrittenFields = writtenFields, envGiven = given, envGivenSums = givenSums, envUnreached = unreached, envStored = stored, envStoredSums = storedSums, envSlots = slots }
            -- Invalidate callback dispatch sites whenever stored callback values,
            -- sums, or table slots change.
            changedStored = Set.fromList
                [ (st, f)
                | st <- map fst (Set.toList (changedKeys (envStored env) stored)) ++ map fst (Set.toList (changedKeys (envSlots env) slots))
                     ++ Set.toList (changedKeys (envStoredSums env) storedSums)
                , f <- maybe [] Set.toList (Map.lookup st (rdStructs (envRegistered env))) ]
            -- Caller-supplied facts and reachability affect only the target
            -- function.
            changedGiven = changedKeys (envGiven env) given <> changedKeys (envGivenSums env) givenSums
                <> ((envUnreached env `Set.difference` unreached) <> (unreached `Set.difference` envUnreached env))
            changedFields = changedKeys (envFields env) fields <> changedKeys (envFieldRanges env) fieldRanges' <> changedStored
            changed = not (Set.null changedNames && Set.null changedGiven && Set.null changedFields)
            -- 'calleesFirstWith' checks per-name callee summary changes itself;
            -- separating field changes from caller-supplied 'changedGiven'
            -- allows skipping re-analysis when 'fnInit' did not change.
            changedFieldFor
                | Set.null changedFields = const False
                | otherwise = (Map.fromList (zip [0 ..] (map (\(_, used) -> not (Set.disjoint changedFields used)) mentions)) Map.!)
            changedGivenFor
                | Set.null changedGiven = const False
                | otherwise = (Map.fromList (zip [0 ..] (map (\fn0 -> Set.member (fnName fn0) changedGiven || Set.member (fnKey fn0) changedGiven) functions0)) Map.!)
            (pass', envNext, _, changedAll') = calleesFirstWith env' callGraph changedFieldFor changedGivenFor pass

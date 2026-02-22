{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Identify access paths that refer to the same object. For example, a TCP
-- connection stores the @Ev@ from the owning @TCP_Connections@, so
-- @tcp_c->tcp_connections[i].connection->ev@ refers to the same object as
-- @tcp_c->ev@. Values read through the longer path match the shorter path and
-- change only when the shorter path changes.
module Language.Hic.Refined.SameObjects
    ( Same (..)
    , Alias (..)
    , SameFacts (..)
    , sameFacts
    , canonicalFor
    , keptSteps
    , zeroIn
      -- * Whole-program analysis helpers
    , Fn (..)
    , functions
    , changedIn
    , declCount
    , declCounts
    , hasControl
    , Store
    , Stores (..)
    , storesOf
    , fieldOf
    , structName
    , pathStep
    , byteCopiers
    , copiedArgs
    , onlyValue
    , returns
    , fieldsOn
    , smallerPath
    , buildFnCFG
    ) where

import           Control.Monad                            (foldM)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.List                                (elemIndex, nub,
                                                           partition, sortOn,
                                                           tails)
import qualified Data.List                                as List
import qualified Data.Map.Lazy                            as LazyMap
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Data.Text.Read                           as TR
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.CFG                    (CFG, CFGNode (..),
                                                           buildCFG)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           ParamPlace (..),
                                                           addressedRoot,
                                                           changesNothing,
                                                           declType,
                                                           envConstRange,
                                                           functionDefns,
                                                           isConstType,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           resolveType,
                                                           stripped, subnodes,
                                                           topSubnodes,
                                                           typeOfDecl,
                                                           typeOfExpr, typesIn,
                                                           unaryFields)
import           Language.Hic.Refined.BufferSize.Integers (Range (..))
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..),
                                                           lexCmpSteps,
                                                           pathVars, readPathOf)
import qualified Language.Hic.Refined.Inference.Platform  as Platform

type Node = C.Node (Lexeme Text)

-- | A struct field identified by @(structName, fieldName)@.
type Field = (Text, Text)

-- | Two access paths from a struct instance ('saStruct') that reach the same
-- object. Steps begin at the struct value (after dereferencing a pointer to
-- it); index steps in 'saLong' are wildcarded so the equivalence holds at any
-- index.
data Same = Same
    { saStruct :: Text
    , saLong   :: [Step]
    , saShort  :: [Step]
    }
    deriving (Show, Eq, Ord)

-- | A variable that aliases a path, either by holding its address ('Address')
-- or by holding a copy of the pointer value stored there ('Value').
data Alias
    = Address Path
    | Value Path
    deriving (Show, Eq)

-- | Whole-program facts about access paths that refer to the same object.
data SameFacts = SameFacts
    { sfSames    :: Map Text [Same]
      -- ^ Equivalent path pairs with a non-empty 'saShort', keyed by
      -- 'saStruct'.
    , sfSameEnds :: Map Step [Same]
      -- ^ The same non-back pairs, keyed by the last step of 'saLong'.
    , sfBacks    :: [Same]
      -- ^ Paths from a struct instance back to itself ('saShort' is empty).
    , sfKept     :: Set Field
      -- ^ Fields written only when their enclosing struct is constructed
      -- (either exclusively through freshly allocated locals, or from a
      -- constructor parameter with all other stores writing zero/null). Never
      -- address-taken, and the enclosing struct is never copied whole.
    , sfKeeps    :: Map Text [(Text, Int)]
      -- ^ Maps each constructor name to @(fieldName, paramIndex)@ pairs for
      -- kept fields initialised once from a 0-based parameter.
    , sfReturned :: Map Text ParamPlace
      -- ^ Functions known to return the address of a place under one of their
      -- parameters.
    , sfParams   :: Map Text (Map Text Alias)
      -- ^ Per-function parameter aliases inferred by 'paramAliases'.
    , sfZeros    :: Set Text
      -- ^ @const@ globals initialised solely to zero/null and never assigned.
    }

-- Functions and variables

data Fn = Fn
    { fnName    :: Text
    , fnStatic  :: Bool
    , fnParams  :: [Text]
    , fnTypes   :: Map Text CType
    , fnBody    :: Node
    , fnChanged :: Set Text
      -- ^ Variables assigned, incremented, decremented, or address-taken with
      -- @&@ after declaration.
    }

functions :: Env -> [Node] -> [Fn]
functions env nodes =
    [ Fn
        { fnName = name
        , fnStatic = scope == C.Static
        , fnParams = map fst (mapMaybe (declType env) params)
        , fnTypes = typesIn env params body
        , fnBody = body
        , fnChanged = changedInWith env (typesIn env params body) body
        }
    | Fix (FunctionDefn scope (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap functionDefns nodes
    ]

changedIn :: Node -> Set Text
changedIn = changedInWith' (const True)

changedInWith :: Env -> Map Text CType -> Node -> Set Text
changedInWith env types = changedInWith' (\v -> maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v types))

changedInWith' :: (Text -> Bool) -> Node -> Set Text
changedInWith' isPtr body = Set.fromList $
    [ v | Fix (AssignExpr lhs _ _) <- subnodes body, Fix (VarExpr (L _ _ v)) <- [stripped lhs] ]
    ++ [ v | Fix (UnaryExpr o x) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
    ++ [ v | Fix (UnaryExpr C.UopAddress x) <- subnodes body, Just v <- [addressedRoot isPtr x] ]

-- | Count the declarations of @v@ in @body@, in any block.
declCount :: Node -> Text -> Int
declCount body v = Map.findWithDefault 0 v (declCounts body)

-- | Count the declarations of each local in @body@, in any block.
declCounts :: Node -> Map Text Int
declCounts body = Map.fromListWith (+)
    [ (v, 1) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _) <- subnodes body ]

-- | Check whether @s@ has a call, a jump (@return@, @break@, @continue@,
-- @goto@), or a label anywhere in it.
hasControl :: Node -> Bool
hasControl s = not $ null
    [ ()
    | Fix n <- subnodes s
    , case n of
        FunctionCall{} -> True
        Return{}       -> True
        Break          -> True
        Continue       -> True
        Goto{}         -> True
        Label{}        -> True
        _              -> False
    ]

-- | Initialiser expression of a local declared once with an initialiser and
-- never modified or address-taken.
onlyValue :: Fn -> Text -> Maybe Node
onlyValue fn v
    | Set.member v (fnChanged fn) = Nothing
    | otherwise = case [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ] of
        [e] -> Just e
        _   -> Nothing

-- Paths and types

anyIndex :: Step -> Step
anyIndex s
    | isIndex s = Index "*" True
    | otherwise = s

isIndex :: Step -> Bool
isIndex = \case
    Index{}   -> True
    IndexAt{} -> True
    _         -> False

-- | Type reached by applying one path 'Step' to a value of the given type.
pathStep :: Env -> CType -> Step -> Maybe CType
pathStep env t0 step = case step of
    Field f | ctPointers t == 0, null (ctDims t) -> Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
    Deref | not (null (ctDims t)) -> Just t { ctDims = drop 1 (ctDims t) }
          | ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ | isIndex step, not (null (ctDims t)) -> Just t { ctDims = drop 1 (ctDims t) }
      | isIndex step, ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ -> Nothing
  where
    t = resolveType env t0

-- | Compute all types along a path from the initial type through the final
-- step.
typesAlong :: Env -> Maybe CType -> [Step] -> [Maybe CType]
typesAlong env = scanl (\mt s -> mt >>= \t -> pathStep env t s)

-- | Name of the struct if the resolved type is a direct (non-pointer,
-- non-array) struct value.
structName :: Env -> CType -> Maybe Text
structName env t0
    | ctPointers t == 0, null (ctDims t), Map.member (ctName t) (envStructs env) = Just (ctName t)
    | otherwise = Nothing
  where
    t = resolveType env t0

-- | If a path dereferences a pointer to a struct, returns the struct name and
-- the remaining steps.
fromObject :: Env -> Map Text CType -> Path -> Maybe (Text, [Step])
fromObject env types (Path r (Deref : rest)) = do
    t <- Map.lookup r types
    pointee <- pathStep env t Deref
    st <- structName env pointee
    Just (st, rest)
fromObject _ _ _ = Nothing

-- | Expands the root variable of a path through @aliases@, following up to 4
-- chained aliases.
substitute :: Map Text Alias -> Path -> Path
substitute aliases = go (4 :: Int)
  where
    go 0 p = p
    go n p@(Path r steps) = case (Map.lookup r aliases, steps) of
        (Just (Address (Path r' s')), Deref : rest) -> go (n - 1) (Path r' (s' ++ rest))
        (Just (Value (Path r' s')), _)              -> go (n - 1) (Path r' (s' ++ steps))
        _                                           -> p

------------------------------------------------------------------------------
-- Variable aliases
------------------------------------------------------------------------------

-- | Collects path aliases for the locals and parameters of a function. A local
-- aliases a path if it is declared once, never modified or address-taken, and
-- initialised to the address of a path, the result of a function in
-- @returned@, or a pointer read from a path, provided no variable in that path
-- changes within the declaring block.
aliasesIn :: Env -> Map Text ParamPlace -> Map Text Alias -> Fn -> Map Text Alias
aliasesIn env returned params fn = Map.fromList locals <> params
  where
    -- Require a single declaration of the local and no mutation of any path
    -- variable inside the declaring block. Because a @for@-loop step lives
    -- outside the body's compound statement, a local declared in the loop body
    -- can still alias a path indexed by the loop variable.
    locals =
        [ (v, a)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , let changed = changedIn (Fix (CompoundStmt stmts))
        , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)) <- stmts
        , Set.notMember v (fnChanged fn)
        , Map.findWithDefault 0 v declared == (1 :: Int)
        , Just a <- [aliasOf e]
        , all (`Set.notMember` changed) (pathVars (aliasPath a))
        ]
    declared = Map.fromListWith (+) [ (v, 1) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- subnodes (fnBody fn) ]
    aliasPath = \case
        Address p -> p
        Value p -> p
    aliasOf e = case unFix (stripped e) of
        UnaryExpr C.UopAddress x -> Address <$> readPathOf x
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Just (ParamPlace k steps) <- Map.lookup f returned -> do
                Path r rs <- readPathOf . stripped =<< lookup k (zip [0 ..] args)
                Just (Address (Path r (rs ++ map (argIndex args) steps)))
        FunctionCall{} -> Nothing
        _ -> case resolveType env <$> typeOfExpr env (fnTypes fn) e of
            Just t | ctPointers t > 0 -> Value <$> readPathOf (stripped e)
            _                         -> Nothing
    -- Substitute a parameter-referencing index (@#@ plus 0-based parameter
    -- index) with the corresponding argument variable, or @"*"@ if the
    -- argument is not a plain variable.
    argIndex args = \case
        Index i True | Just s <- T.stripPrefix "#" i, Right (k, rest) <- TR.decimal s, T.null rest ->
            case lookup (k :: Int) (zip [0 ..] args) of
                Just (Fix (VarExpr (L _ _ v))) -> Index v True
                _                              -> Index "*" True
        s -> s

-- | Finds parameters of non-escaping @static@ functions that are always passed
-- the address of a subobject under another parameter. For example, if every
-- call @init_gc_tcp_connection(c, chat)@ passes @&c->chats[...]@ for @chat@,
-- @chat@ is recorded as an 'Address' alias under @c@.
paramAliases :: Env -> Map Text ParamPlace -> [Fn] -> [Node] -> Map Text (Map Text Alias)
paramAliases env returned fns nodes = Map.fromList
    [ (fnName fn, Map.fromList found)
    | fn <- fns, fnStatic fn, Set.notMember (fnName fn) escaping
    , let calls = Map.findWithDefault [] (fnName fn) callsTo
          found = [ (p, Address (Path q (Deref : steps)))
                  | not (null calls)
                  , (j, p) <- zip [0 :: Int ..] (fnParams fn)
                  , Just (i, steps) <- [agreed [ placeIn caller args j | (caller, args) <- calls ]]
                  , i /= j
                  , Just q <- [lookup i (zip [0 ..] (fnParams fn))]
                  ]
    , not (null found)
    ]
  where
    names = Set.fromList (map fnName fns)
    callsTo = Map.fromListWith (++)
        [ (g, [(caller, args)])
        | caller <- fns
        , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes (fnBody caller)
        , Set.member g names
        ]
    callerAliases = Map.fromList [ (fnName fn, aliasesIn env returned Map.empty fn) | fn <- fns ]
    -- Functions referenced outside a direct call may escape and be called
    -- indirectly.
    escaping = Map.keysSet $ Map.filter (> 0) $ List.foldl' countEsc Map.empty (concatMap subnodes nodes)
      where
        countEsc acc (Fix (VarExpr (L _ _ f)))
            | Set.member f names = Map.insertWith (+) f (1 :: Int) acc
        countEsc acc (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _))
            | Set.member f names = Map.insertWith (+) f (-1) acc
        countEsc acc _ = acc
    -- If argument @j@ is the address of a path rooted at a dereference of
    -- caller variable @r@ passed uniquely as argument @i@, returns
    -- @(i, wildcardedSteps)@.
    placeIn caller args j = do
        arg <- stripped <$> lookup j (zip [0 ..] args)
        let aliases = Map.findWithDefault Map.empty (fnName caller) callerAliases
        Path r steps <- substitute aliases <$> case arg of
            Fix (UnaryExpr C.UopAddress x) -> readPathOf x
            Fix (VarExpr (L _ _ v))        -> case Map.lookup v aliases of
                Just (Address q) -> Just q
                _                -> Nothing
            _                              -> Nothing
        Deref : rest <- Just steps
        [i] <- Just [ k | (k, a) <- zip [0 ..] args, Fix (VarExpr (L _ _ v)) <- [stripped a], v == r ]
        Just (i, map anyIndex rest)
    agreed = \case
        Just x : rest | all (== Just x) rest -> Just x
        _                                    -> Nothing

------------------------------------------------------------------------------
-- Program stores
------------------------------------------------------------------------------

-- | An assignment site: @(function, lhs, rhs)@.
type Store = (Fn, Node, Node)

data Stores = Stores
    { stByField     :: Map Field [Store]
      -- ^ Direct assignments to a struct field, keyed by @(struct, field)@.
    , stThrough     :: Map (Text, Int) [Store]
      -- ^ Assignments through a pointer dereference or array subscript, keyed
      -- by @(resolvedTypeName, pointerDepth)@ of the LHS.
    , stAddressed   :: Set Field
      -- ^ Fields that are address-taken (@&@), incremented, or decremented
      -- (@++@/@--@).
    , stInitialised :: Map Field [(Maybe Text, Node)]
      -- ^ Non-zero field values from initialiser lists and compound literals
      -- (not recorded in 'stByField', which only scans 'AssignExpr'), tagged
      -- with the enclosing function name or 'Nothing' at file scope.
    , stWhole       :: Map Text [Store]
      -- ^ Whole-struct assignments, keyed by struct name.
    , stCopied      :: Set Text
      -- ^ Structs copied whole from a non-zero value, either by struct
      -- assignment or by a byte-copy call (e.g. @memcpy@/@memmove@).
    , stShifted     :: Set Text
      -- ^ Those of 'stCopied' that are only copied to move the elements of an array
      -- up by one ('shiftsIn').
    , stZeros       :: Set Text
      -- ^ @const@ globals initialised solely to zero/null and never assigned.
    , stFresh       :: Map Text (Set Text)
      -- ^ Per-function non-parameter locals that are never address-taken and
      -- are only initialised or assigned freshly allocated memory or @nullptr@.
    }

-- | Find the functions that copy bytes from one parameter to another with
-- @memcpy@ or @memmove@, directly or through another such function, with the
-- positions of the two.
byteCopiers :: [Fn] -> Map Text [(Int, Int)]
byteCopiers fns = go Map.empty
  where
    go known =
        let known' = Map.fromList [ (fnName fn, copies) | fn <- fns, let copies = nub (concatMap (copiedBy known fn) (subnodes (fnBody fn))), not (null copies) ]
        in if known' == known then known else go known'
    copiedBy known fn = \case
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) | Map.notMember f (fnTypes fn) ->
            [ (i, j) | (to, from) <- copiedArgs known f, Just i <- [paramAt fn args to], Just j <- [paramAt fn args from] ]
        _ -> []
    paramAt fn args k = lookup k (zip [0 ..] args) >>= \arg -> case stripped arg of
        Fix (VarExpr (L _ _ v)) -> elemIndex v (fnParams fn)
        _                       -> Nothing

-- | Get the argument positions that a call copies bytes to and from.
copiedArgs :: Map Text [(Int, Int)] -> Text -> [(Int, Int)]
copiedArgs known f = maybe (Map.findWithDefault [] f known) pure (Platform.copiesBytes f)

-- | Find assignments that move the elements of an array up by one. No two elements
-- have the same pointers after that:
--
-- @
-- for (uint8_t i = first; i + 1 < N; ++i) { a[i] = a[i + 1]; }
-- a[N - 1] = empty;
-- @
shiftsIn :: Env -> Set Text -> Node -> [Node]
shiftsIn env nulls body = concat
    [ [to, end]
    | Fix (CompoundStmt stmts) <- subnodes body
    , Fix (ForStmt ini cond step (Fix (CompoundStmt [Fix (ExprStmt (Fix (AssignExpr to C.AopEq from)))]))) : rest <- tails stmts
    , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ i) [])) _) <- [ini]
    , Fix (BinaryExpr next C.BopLt n) <- [cond], after i next
    , Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ i')))) <- [step], i' == i
    , Fix (ArrayAccess a (Fix (VarExpr (L _ _ i'')))) <- [to], i'' == i
    , Fix (ArrayAccess a' next') <- [from], same a' a, after i next'
    , (empties, Fix (ExprStmt (Fix (AssignExpr end C.AopEq e))) : _) <- [case rest of
        Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ z) [])) (Just v)) : rest' | zeroIn nulls v -> (Set.singleton z, rest')
        _                                                                                 -> (Set.empty, rest)]
    , zeroIn (nulls <> empties) e
    , Fix (ArrayAccess a'' final) <- [end], same a'' a, final `isBefore` n
    , changesNothing a
    ]
  where
    same x y = showNodePlain x == showNodePlain y
    after i e = case stripped e of
        Fix (BinaryExpr (Fix (VarExpr (L _ _ v))) C.BopPlus one) -> v == i && isOne one
        _                                                        -> False
    isBefore x n = case stripped x of
        Fix (BinaryExpr n' C.BopMinus one) | isOne one, same n' n -> True
        _ -> isJust (number x) && fmap (+ 1) (number x) == number n
    number e = let range = envConstRange env (stripped e) in if rLow range == rHigh range then rLow range else Nothing
    isOne e = case stripped e of
        Fix (LiteralExpr C.Int (L _ _ "1")) -> True
        _                                   -> False

storesOf :: Env -> [Fn] -> [Node] -> Stores
storesOf env fns nodes = Stores
        { stByField = Map.fromListWith (++)
            [ (field, [s]) | s@(fn, lhs, _) <- all', Just field <- [fieldOf env (fnTypes fn) lhs] ]
        , stThrough = Map.fromListWith (++)
            [ ((ctName t, ctPointers t), [s])
            | s@(fn, lhs, _) <- all', isThrough lhs
            , Just t <- [resolveType env <$> typeOfExpr env (fnTypes fn) lhs]
            ]
        , stAddressed = unaryFields env [C.UopAddress, C.UopIncr, C.UopDecr]
            (\types x -> maybe [] pure (fieldOf env types x)) [ (fnTypes fn, fnBody fn) | fn <- fns ] nodes
        , stInitialised = Map.fromListWith (++)
            [ (field, [(mFn, val)])
            | (mFn, ns) <- (Nothing, concatMap topSubnodes nodes) : [ (Just (fnName fn), bNodes) | (fn, bNodes) <- fnBodyNodes ]
            , (field, val) <- initScan ns
            ]
        , stWhole = whole
        , stCopied = copied (const True)
        , stShifted = copied (const True) `Set.difference` copied (\(fn, lhs, _) -> lhs `notElem` Map.findWithDefault [] (fnName fn) shifts)
        , stZeros = zeroGlobals
        , stFresh = Map.fromList [ (fnName fn, freshIn fn bNodes) | (fn, bNodes) <- fnBodyNodes ]
        }
  where
    copied counts = Set.fromList $
        [ st | (st, ss) <- Map.toList whole, or [ not (zeroIn zeroGlobals rhs) | s@(_, _, rhs) <- ss, counts s ] ]
        ++ [ st
           | (_, bNodes) <- fnBodyNodes
           , Fix (VarDeclStmt (Fix (VarDecl ty _ [])) (Just rhs)) <- bNodes
           , case unFix (stripped rhs) of { InitialiserList{} -> False; CompoundLiteral{} -> False; _ -> True }
           , not (zeroIn zeroGlobals rhs)
           , Just st <- [structName env (typeOfDecl ty)]
           ]
        ++ [ st
           | (fn, bNodes) <- fnBodyNodes
           , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- bNodes
           , (to, _) <- copiedArgs copiers f
           , Just arg <- [lookup to (zip [0 ..] args)]
           , Just t <- [typeOfExpr env (fnTypes fn) (stripped arg)]
           , Just st <- [structName env =<< pathStep env t Deref]
           ]
    shifts = Map.fromListWith (++) [ (fnName fn, shiftsIn env zeroGlobals (fnBody fn)) | fn <- fns ]
    copiers = byteCopiers fns
    fnBodyNodes = [ (fn, subnodes (fnBody fn)) | fn <- fns ]
    zeroGlobals = Set.fromList
        [ g
        | n <- nodes
        , (ty, g, e) <- [ (ty, g, e) | Fix (ConstDefn _ ty (L _ _ g) e) <- topSubnodes n ]
            ++ [ (ty, g, e) | Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ g) [])) (Just e)) <- n : concat [ ns | Fix (Group ns) <- [n] ] ]
        -- Indirect writes through a pointer can mutate a non-@const@ global.
        , isConstType ty
        , zeros e
        , Set.notMember g stored
        ]
    all' = [ (fn, lhs, rhs) | (fn, bNodes) <- fnBodyNodes, Fix (AssignExpr lhs _ rhs) <- bNodes ]
    whole = Map.fromListWith (++)
        [ (st, [s]) | s@(fn, lhs, _) <- all', Just st <- [structName env =<< typeOfExpr env (fnTypes fn) lhs] ]
    stored = Set.fromList [ pathRoot p | (_, lhs, _) <- all', Just p <- [readPathOf lhs] ]
    isThrough = \case
        Fix (UnaryExpr C.UopDeref _) -> True
        Fix (ArrayAccess _ _)        -> True
        Fix (ParenExpr x)            -> isThrough x
        _                            -> False
    freshIn fn bNodes = Set.fromList
        [ v
        | (v, values) <- Map.toList valuesByVar
        , Map.member v (fnTypes fn)
        , Set.notMember v params
        , Set.notMember v addressed
        , all allocated values
        ]
      where
        params = Set.fromList (fnParams fn)
        addressed = Set.fromList [ w | Fix (UnaryExpr C.UopAddress x) <- bNodes, Just w <- [addressedRoot isPtr x] ]
        isPtr v = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v (fnTypes fn))
        valuesByVar = Map.fromListWith (++)
            [ (v, [e])
            | Fix node <- bNodes
            , (v, e) <- case node of
                VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e') -> [(v', e')]
                AssignExpr (Fix (VarExpr (L _ _ v'))) _ e'            -> [(v', e')]
                _                                                     -> []
            ]
    allocated e = isFreshAlloc env e || isNullptr (stripped e)
    initScan ns = concat
        [ case node of
            ConstDefn _ ty _ e                                      -> initOf e (typeOfDecl ty) e
            VarDeclStmt d (Just e) | Just (_, ty) <- declType env d -> initOf e ty e
            -- Every compound literal in @ns@ is visited directly here, so
            -- 'initOf' does not recurse into nested compound literals.
            CompoundLiteral ty e
                | zeroIn zeroGlobals e -> []
                | InitialiserList es <- unFix (stripped e) -> initList orig (typeOfDecl ty) es
                | otherwise -> initList orig (typeOfDecl ty) [e]
            _                                                       -> []
        | orig@(Fix node) <- ns
        ]
    initOf orig ty e
        | zeroIn zeroGlobals e = []
        | otherwise = case unFix (stripped e) of
            InitialiserList es -> initList orig ty es
            _                  -> []
    initList orig ty es
        | not (null (ctDims t)) = concatMap (initOf orig t { ctDims = drop 1 (ctDims t) }) es
        | ctPointers t == 0, Just fields <- Map.lookup (ctName t) (envStructs env) =
            case Map.lookup (ctName t) (envFieldOrder env) of
                Just order -> concat
                    [ [ ((ctName t, f), e') | not (zeroIn zeroGlobals e') ] ++ initOf e' ft e'
                    | (f, e') <- zip order es
                    , Just ft <- [Map.lookup f fields]
                    ]
                Nothing -> [ ((ctName t, f), orig) | not (all (zeroIn zeroGlobals) es), f <- Map.keys fields ]
        | otherwise = []
      where
        t = resolveType env ty

-- | Returns @(structName, fieldName)@ for a direct (@.@) or pointer (@->@)
-- struct member access.
fieldOf :: Env -> Map Text CType -> Node -> Maybe Field
fieldOf env types e = case unFix e of
    ParenExpr x -> fieldOf env types x
    PointerAccess b (L _ _ f) -> do
        t <- typeOfExpr env types b
        st <- structName env =<< pathStep env t Deref
        Just (st, f)
    MemberAccess b (L _ _ f) -> do
        st <- structName env =<< typeOfExpr env types b
        Just (st, f)
    _ -> Nothing

-- | Return 'True' for @nullptr@, @0@, zero initialisers, zero compound
-- literals, or zero-initialised @const@ globals.
isZero :: Stores -> Node -> Bool
isZero = zeroIn . stZeros

zeroIn :: Set Text -> Node -> Bool
zeroIn globals e = case stripped e of
    Fix (VarExpr (L _ _ g)) -> Set.member g globals
    e'                      -> zeros e'

zeros :: Node -> Bool
zeros e = case stripped e of
    e' | isNullptr e'                        -> True
    Fix (LiteralExpr C.Int (L _ _ "0"))      -> True
    Fix (LiteralExpr C.Bool (L _ _ "false")) -> True
    Fix (InitialiserList es)                 -> all zeros es
    Fix (CompoundLiteral _ es)               -> zeros es
    _                                        -> False

------------------------------------------------------------------------------
-- Fields
------------------------------------------------------------------------------

-- | Returns 'True' if every non-@nullptr@ return value in @fn@ is @v@.
returns :: Fn -> Text -> Bool
returns fn v = and
    [ isNullptr e || case stripped e of { Fix (VarExpr (L _ _ w)) -> w == v; _ -> False }
    | Fix (Return (Just e)) <- subnodes (fnBody fn) ]

-- | If a store copies an unchanged parameter into a field of a freshly
-- allocated local returned by @fn@, returns that parameter's 0-based index.
keptParam :: Stores -> Store -> Maybe Int
keptParam stores (fn, lhs, rhs) = case (lhs, stripped rhs) of
    (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _), Fix (VarExpr (L _ _ p)))
        | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        , Set.notMember p (fnChanged fn), returns fn v -> lookup p (zip (fnParams fn) [0 ..])
    _ -> Nothing

-- | Find fields written only by constructors from an unchanged parameter or
-- cleared to zero/null. Exclude address-taken fields, non-zero initialisers,
-- and whole-struct copies. Map fields to @(constructorName, paramIndex)@
-- initialiser pairs.
keptFields :: Stores -> Map Field [(Text, Int)]
keptFields stores = Map.fromList
    [ (field, made)
    | (field@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember field (stAddressed stores)
    , Map.notMember field (stInitialised stores)
    , Set.notMember st (stCopied stores)
    , let made = [ (fnName fn, k) | s@(fn, _, rhs) <- ss, not (isZero stores rhs), Just k <- [keptParam stores s] ]
    , not (null made)
    , all (\s@(_, _, rhs) -> isZero stores rhs || isJust (keptParam stores s)) ss
    ]

-- | Fields that are never address-taken, have no non-zero initialisers, and
-- are written only through freshly allocated locals.
madeFields :: Stores -> Set Field
madeFields stores = Set.fromList
    [ field
    | (field, ss) <- Map.toList (stByField stores)
    , Set.notMember field (stAddressed stores)
    , Map.notMember field (stInitialised stores)
    , all fresh ss
    ]
  where
    fresh (fn, lhs, _) = case lhs of
        Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _) -> Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        _                                                -> False

-- Equivalent object paths

-- | Finds pairs of paths from a struct instance that refer to the same object.
-- Combines pairs from 'withinNew' with pairs inferred across all stores to
-- each non-addressed pointer field: every non-zero store must establish a
-- common set of equivalences (via direct copy @x->a = x->b@, constructor
-- argument forwarding @x->a = make(x->b)@ giving @x->a->f == x->b@, or a
-- back-pointer @x->a = make(x)@ giving @x->a->f == x@), while zero/null stores
-- are ignored.
sameObjects :: Env -> Map Text ParamPlace -> Map Text (Map Text Alias) -> Stores -> Map Field [(Text, Int)] -> Set Field -> [Node] -> [Fn] -> [Same]
sameObjects env returned params stores keptBy made nodes fns = Set.toList $ Set.unions $
    Set.fromList (withinNew env cfgOf stores keptBy made nodes fns) :
    [ foldr1 Set.intersection sets
    | (field, ss) <- Map.toList (stByField stores)
    , isPointerField field
    , Set.notMember field (stAddressed stores)
    , Map.notMember field (stInitialised stores)
    , Just given <- [traverse (pairsOf env cfgOf stores made kept aliases) ss]
    , let sets = [ set | Just set <- given ]
    , not (null sets)
    ]
  where
    cfgs = LazyMap.fromList [ ((fnName fn, fnBody fn), buildFnCFG fn) | fn <- fns ]
    cfgOf fn = LazyMap.findWithDefault Map.empty (fnName fn, fnBody fn) cfgs
    kept = Map.fromListWith (++) [ (c, [(f, k)]) | ((_, f), ctors) <- Map.toList keptBy, (c, k) <- ctors ]
    aliases fn = Map.findWithDefault Map.empty (fnName fn) aliasesByFn
    aliasesByFn = Map.fromList
        [ (fnName fn, aliasesIn env returned (Map.findWithDefault Map.empty (fnName fn) params) fn) | fn <- fns ]
    isPointerField (st, f) =
        maybe False ((> 0) . ctPointers . resolveType env) (Map.lookup st (envStructs env) >>= Map.lookup f)

-- | Infers the path equivalences established by a single store. Returns
-- @Just Nothing@ for a zero/null store (ignored when intersecting across
-- stores), @Just (Just ps)@ when valid equivalences are found, or 'Nothing' if
-- the stored value cannot be verified.
pairsOf :: Env -> (Fn -> CFG Text) -> Stores -> Set Field -> Map Text [(Text, Int)] -> (Fn -> Map Text Alias) -> Store -> Maybe (Maybe (Set Same))
pairsOf env cfgOf stores made kept aliasesOf (fn, lhs, rhs) = pairsFor Set.empty False rhs
  where
    aliases = aliasesOf fn
    bNodes = subnodes (fnBody fn)
    objectPath e = do
        p@(Path r _) <- substitute aliases <$> readPathOf (stripped e)
        (st, rest) <- fromObject env (fnTypes fn) p
        Just (r, st, rest, pathVars p)
    target = objectPath lhs
    isPtr v = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v (fnTypes fn))
    -- Return all expressions assigned to a single-declaration non-array local
    -- via initialiser or plain @=@, rejecting parameters, globals, redeclared
    -- locals, address-taken locals, compound assignments, and @++@/@--@.
    localValues v
        | v `elem` fnParams fn || declCount (fnBody fn) v /= 1 || isArray || other = Nothing
        | null es = Nothing
        | otherwise = Just es
      where
        isArray = maybe True (not . null . ctDims . resolveType env) (Map.lookup v (fnTypes fn))
        other = or $
            [ op /= C.AopEq | Fix (AssignExpr l op _) <- bNodes, Fix (VarExpr (L _ _ v')) <- [stripped l], v' == v ]
            ++ [ True | Fix (UnaryExpr o x) <- bNodes, o `elem` [C.UopIncr, C.UopDecr], Fix (VarExpr (L _ _ v')) <- [stripped x], v' == v ]
            ++ [ True | Fix (UnaryExpr C.UopAddress x) <- bNodes, addressedRoot isPtr x == Just v ]
        es = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- bNodes, v' == v ]
            ++ [ e | Fix (AssignExpr l C.AopEq e) <- bNodes, Fix (VarExpr (L _ _ v')) <- [stripped l], v' == v ]
    -- Evaluate equivalences for @expr@, expanding non-alias local variables
    -- across all of their assigned expressions and intersecting across every
    -- non-zero assignment.
    pairsFor seen viaLocal expr
        | isZero stores expr = Just Nothing
        | Fix (VarExpr (L _ _ v)) <- stripped expr
        , Set.notMember v seen
        , Map.notMember v aliases
        , Just es <- localValues v =
            case traverse (pairsFor (Set.insert v seen) True) es of
                Nothing -> Nothing
                Just msets -> case [ s | Just s <- msets ] of
                    [] -> Just Nothing
                    sets ->
                        let inter = foldr1 Set.intersection sets
                        in if Set.null inter then Nothing else Just (Just inter)
        | otherwise =
            let atNode = if viaLocal then expr else lhs
                valid s = holds env stores made s && settled env cfgOf stores fn atNode s
            in Just . Set.fromList <$> nonEmpty (filter valid (direct viaLocal expr ++ given viaLocal expr ++ back viaLocal expr))
    stable viaLocal r vars = not viaLocal || all (`Set.notMember` fnChanged fn) (r : vars)
    -- Direct copy of a path rooted at the same object: @x->a = x->b@.
    direct viaLocal expr =
        [ Same st (map anyIndex l1) a1
        | Just (r, st, l1, _) <- [target]
        , Just (r', st', a1, vars) <- [objectPath expr]
        , r == r', st == st', stable viaLocal r vars
        ]
    -- Constructor call forwarding a path from the same object:
    -- @x->a = make(x->b)@.
    given viaLocal expr =
        [ Same st (map anyIndex (l1 ++ [Deref, Field f])) a1
        | Just (r, st, l1, _) <- [target]
        , Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args) <- [stripped expr]
        , (f, k) <- Map.findWithDefault [] c kept
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Just (r', st', a1, vars) <- [objectPath arg]
        , r == r', st == st', stable viaLocal r vars
        ]
    -- Constructor call passed the enclosing object itself, creating a
    -- back-pointer: @x->a = make(x)@.
    back viaLocal expr =
        [ Same st (map anyIndex (l1 ++ [Deref, Field f])) []
        | Just (r, st, l1, _) <- [target]
        , Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args) <- [stripped expr]
        , (f, k) <- Map.findWithDefault [] c kept
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Fix (VarExpr (L _ _ r')) <- [stripped arg]
        , r' == r, Map.notMember r' aliases, stable viaLocal r []
        ]
    nonEmpty = \case
        [] -> Nothing
        xs -> Just xs

-- | Finds transitive path equivalences across paired constructor calls. If a
-- constructor initialises kept fields @a@ and @b@ from two parameters, and
-- every call passes for @a@ a local constructed by another constructor that
-- stored the same @b@ argument into its kept field @z@, then @a->z@ equals @b@
-- on every instance of the struct:
--
-- @
-- Onion_Client *onion_c = new_onion_client(..., m->dht, ...);
-- fr_c = new_friend_connections(..., onion_c, m->dht, ...);
-- @
withinNew :: Env -> (Fn -> CFG Text) -> Stores -> Map Field [(Text, Int)] -> Set Field -> [Node] -> [Fn] -> [Same]
withinNew env cfgOf stores keptBy made nodes fns =
    [ s
    | (st, fields) <- Map.toList byStruct
    , (a, ctorsA) <- fields
    , Just sa <- [Map.lookup st (envStructs env) >>= Map.lookup a >>= \t -> pathStep env t Deref >>= structName env]
    , (z, ctorsZ) <- Map.findWithDefault [] sa byStruct
    , (b, ctorsB) <- fields
    , b /= a
    , map fst ctorsA == map fst ctorsB
    , let s = Same st [Field a, Deref, Field z] [Field b]
    , holds env stores made s
    , once cfgOf stores (st, b)
    , and [ agree c i j ctorsZ | ((c, i), (_, j)) <- zip ctorsA ctorsB ]
    ]
  where
    byStruct = Map.fromListWith (++) [ (st, [(f, sortOn fst cs)]) | ((st, f), cs) <- Map.toList keptBy ]
    ctors = Set.fromList (concatMap (map fst) (Map.elems keptBy))
    -- Direct call sites of each constructor and total identifier references
    -- (to detect escaping), also in constants.
    calls = Map.fromListWith (++)
        [ (c, [(fn, e, args)]) | fn <- fns, e@(Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args)) <- subnodes (fnBody fn), Set.member c ctors ]
    named = Map.fromListWith (+)
        [ (c, 1 :: Int) | ns <- concatMap topSubnodes nodes : [ subnodes (fnBody fn) | fn <- fns ], Fix (VarExpr (L _ _ c)) <- ns, Set.member c ctors ]
    -- Require at least one call, no non-call references, and agreement at
    -- every call site.
    agree c i j ctorsZ = case Map.findWithDefault [] c calls of
        [] -> False
        cs -> Map.lookup c named == Just (length cs) && all (\(fn, _, args) -> agrees fn args i j ctorsZ) cs
    agrees fn args i j ctorsZ = fromMaybe False $ do
        Fix (VarExpr (L _ _ v)) <- stripped <$> lookup i (zip [0 ..] args)
        made2@(Fix (FunctionCall (Fix (VarExpr (L _ _ c2))) args2)) <- stripped <$> onlyValue fn v
        k <- lookup c2 ctorsZ
        kept2 <- readPathOf . stripped =<< lookup k (zip [0 ..] args2)
        given <- readPathOf . stripped =<< lookup j (zip [0 ..] args)
        (st, steps) <- fromObject env (fnTypes fn) given
        let fields = fieldsOn env st steps
        Just
            ( kept2 == given
            && all (`Set.notMember` fnChanged fn) (pathVars given)
            && not (null fields)
            && all (`Set.member` made) fields
            && all (once cfgOf stores) fields
            -- Every store to the shared argument must run before the first
            -- constructor call (or before the fresh object escapes if written
            -- in another function).
            && and
                [ if sameFn fn' fn then dominates (cfgOf fn') lhs made2 else writtenBeforeEscape env (cfgOf fn') stores fn' lhs
                | f <- fields, (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores) ]
            )

sameFn :: Fn -> Fn -> Bool
sameFn a b = fnName a == fnName b && fnBody a == fnBody b

buildFnCFG :: Fn -> CFG Text
buildFnCFG fn = buildCFG (Fix (FunctionDefn C.Static (Fix (FunctionPrototype (Fix (TyStd (L z C.IdStdType "void"))) (L z C.IdVar (fnName fn)) [])) (fnBody fn)))
  where
    z = C.AlexPn 0 0 0

isAssume :: Node -> Bool
isAssume (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) [_])))) =
    f `elem` ["__tokstyle_assume_true", "__tokstyle_assume_false"]
isAssume _ = False

stmtLocs :: Bool -> CFG Text -> Node -> [(Int, Int)]
stmtLocs includeAssume cfg target =
    [ (bid, idx)
    | (bid, blk) <- Map.toList cfg
    , (idx, st) <- zip [0 ..] (cfgStmts blk)
    , includeAssume || not (isAssume st)
    , target `elem` subnodes st
    ]

reachableFrom :: CFG Text -> Set Int -> [Int] -> Set Int
reachableFrom cfg blocked = go Set.empty
  where
    go seen [] = seen
    go seen (b : bs)
        | Set.member b seen || Set.member b blocked = go seen bs
        | otherwise =
            let succs = maybe [] cfgSuccs (Map.lookup b cfg)
            in go (Set.insert b seen) (succs ++ bs)

dominatesLoc :: CFG Text -> (Int, Int) -> (Int, Int) -> Bool
dominatesLoc cfg (bx, ix) (by, iy)
    | bx == by  = ix < iy
    | otherwise = bx == 0 || Set.notMember by (reachableFrom cfg (Set.singleton bx) [0])

-- | Return 'True' if every occurrence of @y@ in @cfg@ is strictly dominated by
-- an occurrence of @x@ (ignoring synthetic branch assumptions).
dominates :: CFG Text -> Node -> Node -> Bool
dominates cfg x y =
    not (null xs) && not (null ys) && all (\py -> any (\px -> dominatesLoc cfg px py) xs) ys
  where
    xs = stmtLocs False cfg x
    ys = stmtLocs False cfg y

-- | Check that @x@ never runs after @y@. It may not run at all.
neverAfter :: CFG Text -> Node -> Node -> Bool
neverAfter cfg x y =
    not (null xs) && not (null ys) && and [ not (later at to) | at <- ys, to <- xs ]
  where
    xs = stmtLocs False cfg x
    ys = stmtLocs False cfg y
    later (by, iy) (bx, ix) = bx == by && ix >= iy
        || Set.member bx (reachableFrom cfg Set.empty (maybe [] cfgSuccs (Map.lookup by cfg)))

-- | Return 'True' if @lhs@ writes a field of a fresh local @v@ and strictly
-- dominates every CFG statement where @v@ (or an address inside @v@) may
-- escape @fn@. Any use of @v@ counts as an escape except reading or writing
-- a non-array place reached through @v->@, comparing @v@ with @==@ or @!=@,
-- testing @v@ alone, measuring @v@ with @sizeof@, assigning to @v@ itself, and
-- passing @v@ to a callee that only releases that argument.
writtenBeforeEscape :: Env -> CFG Text -> Stores -> Fn -> Node -> Bool
writtenBeforeEscape env cfg stores fn lhs = case stripped lhs of
    Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _)
        | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        , not (null xs) ->
            all (\py -> any (\px -> dominatesLoc cfg px py) xs) (escapeLocs v)
    _ -> False
  where
    xs = stmtLocs False cfg lhs
    escapeLocs v =
        [ (bid, idx)
        | (bid, blk) <- Map.toList cfg
        , (idx, st) <- zip [0 ..] (cfgStmts blk)
        , stmtEscapes v st
        ]
    stmtEscapes v st = case unFix (stripped st) of
        UnaryExpr C.UopNot x -> not (isVar v x) && leaks v st
        _                    -> not (isVar v st) && leaks v st
    leaks v e@(Fix n)
        | Just indices <- placeOf v e = isArrayExpr e || any (leaks v) indices
        | otherwise = case n of
            VarExpr (L _ _ w) -> w == v
            UnaryExpr C.UopAddress x -> mentions v x || leaks v x
            UnaryExpr C.UopNot x | isVar v x -> False
            BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe], isVar v a || isVar v b ->
                (not (isVar v a) && leaks v a) || (not (isVar v b) && leaks v b)
            AssignExpr l _ r | isVar v l -> leaks v r
            SizeofExpr _ -> False
            FunctionCall callee@(Fix (VarExpr (L _ _ f))) args ->
                leaks v callee || or [ leaks v a | (k, a) <- zip [0 ..] args, not (isVar v a && Platform.onlyReleases f k) ]
            _ -> any (leaks v) n
    -- A place reached through @v->@ (then @.@, @[]@, or @->@), with the index
    -- expressions along the way.
    placeOf v (Fix n) = case n of
        PointerAccess x _ | isVar v x -> Just []
        PointerAccess x _             -> placeOf v x
        MemberAccess x _              -> placeOf v x
        ArrayAccess x i               -> (i :) <$> placeOf v x
        ParenExpr x                   -> placeOf v x
        _                             -> Nothing
    isVar v x = case unFix (stripped x) of
        VarExpr (L _ _ w) -> w == v
        _                 -> False
    mentions v x = case unFix x of
        VarExpr (L _ _ w)      -> w == v
        ParenExpr y            -> mentions v y
        CastExpr _ y           -> mentions v y
        PointerAccess y _      -> mentions v y
        MemberAccess y _       -> mentions v y
        ArrayAccess y _        -> mentions v y
        UnaryExpr C.UopDeref y -> mentions v y
        _                      -> False
    isArrayExpr node = maybe False (not . null . ctDims) (typeOfExpr env (fnTypes fn) node)

-- | Returns 'True' if every function that stores a non-zero value to @field@
-- does so at a single site outside any loop body, @for@-loop step, or
-- backward-@goto@ CFG cycle.
once :: (Fn -> CFG Text) -> Stores -> Field -> Bool
once cfgOf stores field = all single (Map.elems byFn)
  where
    byFn = Map.fromListWith (++)
        [ (fnName fn, [(fn, lhs)]) | (fn, lhs, rhs) <- Map.findWithDefault [] field (stByField stores), not (isZero stores rhs) ]
    single = \case
        [(fn, lhs)] -> not (or [ lhs `elem` subnodes body | body <- loops (fnBody fn) ]) && not (inGotoLoop fn lhs)
        _           -> False
    inGotoLoop fn lhs
        | hasGoto (fnBody fn) =
            let cfg = cfgOf fn
                locs = stmtLocs False cfg lhs
            in any (\(bx, _) -> Set.member bx (reachableFrom cfg Set.empty (maybe [] cfgSuccs (Map.lookup bx cfg)))) locs
        | otherwise = False
    hasGoto body = not $ null [ () | Fix n <- subnodes body, case n of { Goto{} -> True; Label{} -> True; _ -> False } ]
    loops body = concat
        [ case n of
            WhileStmt _ b   -> [b]
            DoWhileStmt b _ -> [b]
            ForStmt _ _ s b -> [s, b]
            _               -> []
        | Fix n <- subnodes body ]

-- | Check that every field along 'saShort' is written at most once per function
-- outside loops ('once'). No store in @fn@ may run after @at@. A store in another
-- function must dominate every escape of the fresh object.
settled :: Env -> (Fn -> CFG Text) -> Stores -> Fn -> Node -> Same -> Bool
settled env cfgOf stores fn at (Same st _ short) = and
    [ once cfgOf stores f && and
        [ if sameFn fn' fn then neverAfter (cfgOf fn') lhs at else writtenBeforeEscape env (cfgOf fn') stores fn' lhs
        | (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores) ]
    | f <- fieldsOn env st short ]

-- | Check whether the steps of the first path come before those of the
-- second: fewer steps first, then in 'Step' order. Canonical names are the
-- smallest in this order.
smallerPath :: Path -> Path -> Bool
smallerPath (Path _ a) (Path _ b) = (compare (length a) (length b) <> lexCmpSteps a b) == LT

-- | Struct fields traversed by @steps@ starting from an instance of @st@,
-- paired with their enclosing struct name.
fieldsOn :: Env -> Text -> [Step] -> [Field]
fieldsOn env st steps =
    [ (s, f) | (Just s, Field f) <- zip (map (>>= structName env) (typesAlong env (Just (CType st 0 [])) steps)) steps ]

-- | Verify an equivalence pair: all 'saShort' fields are in @made@, no 'saLong'
-- struct is copied whole, and indexed 'saLong' array fields only receive new
-- memory, @nullptr@, or in-place reallocations.
holds :: Env -> Stores -> Set Field -> Same -> Bool
holds env stores made (Same st long short) =
    all (`Set.member` made) (fieldsAlong short)
    && not (any (`Set.member` stCopied stores) (structsAlong long))
    && all arrayKept (arraysAlong long)
  where
    structs steps = map (>>= structName env) (typesAlong env (Just (CType st 0 [])) steps)
    fieldsAlong = fieldsOn env st
    structsAlong steps = [ s | Just s <- structs steps ]
    arraysAlong steps = [ (s, f) | (Just s, Field f, i) <- zip3 (structs steps) steps (drop 1 steps), isIndex i ]
    -- Check direct stores to the field and indirect stores through pointers of
    -- the field's type (which could alias @&obj->field@).
    arrayKept field@(s, f) =
        all (\st'@(_, _, rhs) -> isZero stores rhs || reallocated st')
            (Map.findWithDefault [] field (stByField stores) ++ throughPointers (Map.lookup s (envStructs env) >>= Map.lookup f))
    throughPointers mt = case resolveType env <$> mt of
        Just t  -> Map.findWithDefault [] (ctName t, ctPointers t) (stThrough stores)
        Nothing -> []
    -- Accept @nullptr@, fresh allocation, or reallocation of the same place,
    -- following single-assignment locals with a cycle guard. Size arguments
    -- (1-based in 'envAllocSizes') are skipped; every other argument must be
    -- @lhs@ itself (with a readable path), @nullptr@, a non-pointer literal or
    -- @sizeof@, or a known non-@void *@ type distinct from @lhs@ (without
    -- opaque casts).
    reallocated = go Set.empty
      where
        go seen (fn, lhs, rhs) = case stripped rhs of
            Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)
                | Just sizeArgs <- Map.lookup f (envAllocSizes env) ->
                    all (\(i, a) -> (i + 1) `elem` sizeArgs || safeArg fn lhs a) (zip [0 ..] args)
            Fix (VarExpr (L _ _ v))
                | Set.notMember v seen, Just e <- onlyValue fn v -> go (Set.insert v seen) (fn, lhs, e)
            e -> isNullptr e
        safeArg fn lhs a =
            let a' = stripped a
                target = readPathOf lhs
            in (isJust target && readPathOf a' == target)
                || isNullptr a'
                || nonPointerExpr a'
                || (not (any (opaqueCast fn) (subnodes a'))
                    && case (typeOfExpr env (fnTypes fn) a', typeOfExpr env (fnTypes fn) lhs) of
                        (Just ta, Just tb) -> not (isVoidPtr ta) && key ta /= key tb
                        _                  -> False)
        nonPointerExpr e = case unFix e of
            LiteralExpr C.Int _  -> True
            LiteralExpr C.Bool _ -> True
            SizeofType{}         -> True
            SizeofExpr{}         -> True
            _                    -> False
        opaqueCast fn (Fix (CastExpr _ x)) = case typeOfExpr env (fnTypes fn) (stripped x) of
            Nothing -> True
            Just t  -> isVoidPtr t
        opaqueCast _ _ = False
        isVoidPtr t = let t' = resolveType env t in ctName t' == "void" && (ctPointers t' > 0 || not (null (ctDims t')))
        key t = let t' = resolveType env t in (ctName t', ctPointers t', ctDims t')

------------------------------------------------------------------------------
-- Canonicalising paths
------------------------------------------------------------------------------

sameFacts :: Env -> Map Text ParamPlace -> [Node] -> SameFacts
sameFacts env returned nodes = SameFacts
    { sfSames = Map.fromListWith (++) [ (saStruct s, [s]) | s <- sames ]
    , sfSameEnds = Map.fromListWith (++) [ (last (saLong s), [s]) | s <- sames, not (null (saLong s)) ]
    , sfBacks = backs
    , sfKept = Map.keysSet kept <> Set.filter ((`Set.notMember` stCopied stores) . fst) made
    , sfKeeps = Map.fromListWith (++)
        [ (c, [(f, k)])
        | (field@(_, f), ctors) <- Map.toList kept
        , (c, k) <- ctors
        , length [ () | (fn, _, _) <- Map.findWithDefault [] field (stByField stores), fnName fn == c ] == 1
        ]
    , sfReturned = returned
    , sfParams = params
    , sfZeros = stZeros stores
    }
  where
    (backs, sames) = partition (null . saShort) (sameObjects env returned params stores kept made nodes fns)
    fns = functions env nodes
    params = paramAliases env returned fns nodes
    stores = storesOf env fns nodes
    kept = keptFields stores
    made = madeFields stores

-- | Rewrite a path to the shortest equivalent form using the function name,
-- variable types, and body.
canonicalFor :: Env -> SameFacts -> Text -> Map Text CType -> Node -> Path -> Path
canonicalFor env sf name types body = canonicalWith env types (sfSames sf) aliases
  where
    aliases = aliasesIn env (sfReturned sf) (Map.findWithDefault Map.empty name (sfParams sf)) (Fn name False [] types body (changedIn body))

-- | Rewrites a path to its smallest equivalent form. Expands root aliases
-- first and then repeatedly replaces a matching 'saLong' sub-path with
-- 'saShort' while the path gets smaller ('smallerPath'). Each step makes the
-- path smaller, so rewriting ends, and both sides of a symmetric pair get the
-- same name. If no 'Same' pair matches, returns the original path unchanged
-- (discarding the alias expansion).
canonicalWith :: Env -> Map Text CType -> Map Text [Same] -> Map Text Alias -> Path -> Path
canonicalWith env types byStruct aliases p = fromMaybe p (rewritten (substitute aliases p))
  where
    rewritten q = case filter (`smallerPath` q) (shorter q) of
        q' : _ -> Just (fromMaybe q' (rewritten q'))
        []     -> Nothing
    shorter (Path r steps) =
        [ Path r (before ++ saShort s ++ drop (length (saLong s)) after)
        | (before, after) <- zip (map (`take` steps) [0 ..]) (tails steps)
        , Just st <- [structName env =<< (Map.lookup r types >>= \t -> foldM (pathStep env) t before)]
        , s <- Map.findWithDefault [] st byStruct
        , matches (saLong s) after
        ]
    matches long after = length long <= length after && and (zipWith step long after)
    step a b = case a of
        Index "*" True -> isIndex b
        _              -> a == b

-- | Finds intermediate 'sfKept' fields traversed by a path via pointer
-- dereference (@->@). For each match at step index @j@, returns
-- @(j - 1, j + 1)@: the prefix length up to the pointer to the enclosing
-- struct, and the prefix length through the field itself. A path ending at the
-- field is excluded, since overwriting the enclosing struct changes the field
-- itself.
keptSteps :: Env -> Map Text CType -> Set Field -> Path -> [(Int, Int)]
keptSteps env types kept (Path r steps)
    | Set.null kept = []
    | otherwise =
        [ (j - 1, j + 1)
        | (j, Just t, Field f) <- zip3 [0 ..] (typesAlong env (Map.lookup r types) steps) steps
        , j > 0, j + 1 < length steps, steps !! (j - 1) == Deref
        , Just st <- [structName env t]
        , Set.member (st, f) kept
        ]

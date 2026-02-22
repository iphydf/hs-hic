{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Identifies access paths that refer to the same object. For example, every
-- TCP connection holds the @Ev@ of its owning @TCP_Connections@, so
-- @tcp_c->tcp_connections[i].connection->ev@ refers to the same object as
-- @tcp_c->ev@. Any value read through the longer path equals the value read
-- through the shorter path and changes only where the shorter path does.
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
    , Stores (..)
    , storesOf
    , fieldOf
    , structName
    , pathStep
    , onlyValue
    , returns
    , fieldsOn
    ) where

import           Control.Monad                           (foldM)
import           Data.Fix                                (Fix (..), unFix)
import           Data.List                               (partition, sortOn,
                                                          tails)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe, isJust,
                                                          mapMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import qualified Data.Text                               as T
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Core.AstUtils              (getLexeme)
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          ParamPlace (..),
                                                          declType, isConstType,
                                                          isNullptr,
                                                          resolveType, stripped,
                                                          subnodes, typeOfExpr,
                                                          typesIn)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          pathVars, readPathOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import           Text.Read                               (readMaybe)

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
      -- kept fields initialized once from a 0-based parameter.
    , sfReturned :: Map Text ParamPlace
      -- ^ Functions known to return the address of a place under one of their
      -- parameters.
    , sfParams   :: Map Text (Map Text Alias)
      -- ^ Per-function parameter aliases inferred by 'paramAliases'.
    , sfZeros    :: Set Text
      -- ^ @const@ globals initialized solely to zero/null and never assigned
      -- to.
    }

------------------------------------------------------------------------------
-- Functions and their variables
------------------------------------------------------------------------------

data Fn = Fn
    { fnName    :: Text
    , fnStatic  :: Bool
    , fnParams  :: [Text]
    , fnTypes   :: Map Text CType
    , fnBody    :: Node
    , fnChanged :: Set Text
      -- ^ Variables modified after declaration (assigned, incremented, or
      -- decremented) or address-taken with @&@.
    }

functions :: Env -> [Node] -> [Fn]
functions env nodes =
    [ Fn
        { fnName = name
        , fnStatic = scope == C.Static
        , fnParams = map fst (mapMaybe (declType env) params)
        , fnTypes = typesIn env params body
        , fnBody = body
        , fnChanged = changedIn body
        }
    | Fix (FunctionDefn scope (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap subnodes nodes
    ]

changedIn :: Node -> Set Text
changedIn body = Set.fromList $
    [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes body ]
    ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes body, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]

-- | Initializer expression of a local declared once with an initializer and
-- never modified or address-taken.
onlyValue :: Fn -> Text -> Maybe Node
onlyValue fn v
    | Set.member v (fnChanged fn) = Nothing
    | otherwise = case [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ] of
        [e] -> Just e
        _   -> Nothing

------------------------------------------------------------------------------
-- Paths and their types
------------------------------------------------------------------------------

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
    Deref | ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ | isIndex step, not (null (ctDims t)) -> Just t { ctDims = drop 1 (ctDims t) }
      | isIndex step, ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ -> Nothing
  where
    t = resolveType env t0

-- | Types along a path, starting with the initial type and ending with the
-- type after the last step.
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
-- initialized to the address of a path, the result of a function in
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
        Index i True | Just k <- T.stripPrefix "#" i >>= readMaybe . T.unpack ->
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
          found = [ (p, Address (Path (fnParams fn !! i) (Deref : steps)))
                  | not (null calls)
                  , (j, p) <- zip [0 ..] (fnParams fn)
                  , Just (i, steps) <- [agreed [ placeIn caller args j | (caller, args) <- calls ]]
                  , i /= j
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
    escaping = Map.keysSet $ Map.filter (> 0) $ Map.unionWith (+)
        (Map.fromListWith (+) [ (f, 1 :: Int) | n <- nodes, Fix (VarExpr (L _ _ f)) <- subnodes n, Set.member f names ])
        (Map.fromListWith (+) [ (f, -1) | n <- nodes, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes n ])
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
    { stByField   :: Map Field [Store]
      -- ^ Direct assignments to a struct field, keyed by @(struct, field)@.
    , stThrough   :: Map (Text, Int) [Store]
      -- ^ Assignments through a pointer dereference or array subscript, keyed
      -- by @(resolvedTypeName, pointerDepth)@ of the LHS.
    , stAddressed :: Set Field
      -- ^ Fields whose address is taken (@&@) or that are incremented or
      -- decremented (@++@/@--@).
    , stWhole     :: Map Text [Store]
      -- ^ Whole-struct assignments, keyed by struct name.
    , stCopied    :: Set Text
      -- ^ Structs copied whole from a non-zero value, either by struct
      -- assignment or by a byte-copy call (e.g. @memcpy@/@memmove@).
    , stZeros     :: Set Text
      -- ^ @const@ globals initialized solely to zero/null and never assigned
      -- to.
    , stFresh     :: Map Text (Set Text)
      -- ^ Per-function non-parameter locals that are never address-taken and
      -- are only initialized or assigned freshly allocated memory or @nullptr@.
    }

storesOf :: Env -> [Fn] -> [Node] -> Stores
storesOf env fns nodes = Stores
        { stByField = Map.fromListWith (++)
            [ (field, [s]) | s@(fn, lhs, _) <- all', Just field <- [fieldOf env (fnTypes fn) lhs] ]
        , stThrough = Map.fromListWith (++)
            [ ((ctName t, ctPointers t), [s])
            | s@(fn, lhs, _) <- all', isThrough lhs
            , Just t <- [resolveType env <$> typeOfExpr env (fnTypes fn) lhs]
            ]
        , stAddressed = Set.fromList
            [ field
            | fn <- fns
            , Fix (UnaryExpr o x) <- subnodes (fnBody fn)
            , o `elem` [C.UopAddress, C.UopIncr, C.UopDecr]
            , Just field <- [fieldOf env (fnTypes fn) x]
            ]
        , stWhole = whole
        , stCopied = Set.fromList $
            [ st | (st, ss) <- Map.toList whole, or [ not (zeroIn zeroGlobals rhs) | (_, _, rhs) <- ss ] ]
            ++ [ st
               | fn <- fns
               , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn)
               , Just (to, _) <- [Platform.copiesBytes f]
               , Just arg <- [lookup to (zip [0 ..] args)]
               , Just t <- [typeOfExpr env (fnTypes fn) (stripped arg)]
               , Just st <- [structName env =<< pathStep env t Deref]
               ]
        , stZeros = zeroGlobals
        , stFresh = Map.fromList [ (fnName fn, freshIn fn) | fn <- fns ]
        }
  where
    zeroGlobals = Set.fromList
        [ g
        | n <- nodes
        , (ty, g, e) <- [ (ty, g, e) | Fix (ConstDefn _ ty (L _ _ g) e) <- subnodes n ]
            ++ [ (ty, g, e) | Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ g) [])) (Just e)) <- n : concat [ ns | Fix (Group ns) <- [n] ] ]
        -- A non-@const@ global could be mutated indirectly through its address.
        , isConstType ty
        , zeros e
        , Set.notMember g stored
        ]
    all' = [ (fn, lhs, rhs) | fn <- fns, Fix (AssignExpr lhs _ rhs) <- subnodes (fnBody fn) ]
    whole = Map.fromListWith (++)
        [ (st, [s]) | s@(fn, lhs, _) <- all', Just st <- [structName env =<< typeOfExpr env (fnTypes fn) lhs] ]
    stored = Set.fromList [ pathRoot p | (_, lhs, _) <- all', Just p <- [readPathOf lhs] ]
    isThrough = \case
        Fix (UnaryExpr C.UopDeref _) -> True
        Fix (ArrayAccess _ _)        -> True
        Fix (ParenExpr x)            -> isThrough x
        _                            -> False
    freshIn fn = Set.fromList
        [ v
        | v <- Map.keys (fnTypes fn)
        , v `notElem` fnParams fn
        , Set.notMember v (addressedIn fn)
        , let values = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ]
                ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- subnodes (fnBody fn), v' == v ]
        , not (null values)
        , all allocated values
        ]
    addressedIn fn = Set.fromList [ w | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ w)))) <- subnodes (fnBody fn) ]
    allocated e = case stripped e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) -> Map.member f (envAllocSizes env)
        e'                                             -> isNullptr e'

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

-- | Returns 'True' if an expression is @nullptr@, @0@, a zero initializer or
-- compound literal, or a zero-initialized @const@ global.
isZero :: Stores -> Node -> Bool
isZero = zeroIn . stZeros

zeroIn :: Set Text -> Node -> Bool
zeroIn globals e = case stripped e of
    Fix (VarExpr (L _ _ g)) -> Set.member g globals
    e'                      -> zeros e'

zeros :: Node -> Bool
zeros e = case stripped e of
    e' | isNullptr e'                   -> True
    Fix (LiteralExpr C.Int (L _ _ "0")) -> True
    Fix (InitialiserList es)            -> all zeros es
    Fix (CompoundLiteral _ es)          -> zeros es
    _                                   -> False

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

-- | Finds fields that are only written by constructors (from an unchanged
-- parameter) or cleared to zero/null, with no address taken and no
-- whole-struct copy. Maps each field to the @(constructorName, paramIndex)@
-- pairs that initialize it.
keptFields :: Stores -> Map Field [(Text, Int)]
keptFields stores = Map.fromList
    [ (field, made)
    | (field@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember field (stAddressed stores)
    , Set.notMember st (stCopied stores)
    , let made = [ (fnName fn, k) | s@(fn, _, rhs) <- ss, not (isZero stores rhs), Just k <- [keptParam stores s] ]
    , not (null made)
    , all (\s@(_, _, rhs) -> isZero stores rhs || isJust (keptParam stores s)) ss
    ]

-- | Fields that are never address-taken and are written only through freshly
-- allocated locals.
madeFields :: Stores -> Set Field
madeFields stores = Set.fromList
    [ field
    | (field, ss) <- Map.toList (stByField stores)
    , Set.notMember field (stAddressed stores)
    , all fresh ss
    ]
  where
    fresh (fn, lhs, _) = case lhs of
        Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _) -> Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        _                                                -> False

------------------------------------------------------------------------------
-- Paths to the same object
------------------------------------------------------------------------------

-- | Finds pairs of paths from a struct instance that refer to the same object.
-- Combines pairs from 'withinNew' with pairs inferred across all stores to
-- each non-addressed pointer field: every non-zero store must establish a
-- common set of equivalences (via direct copy @x->a = x->b@, constructor
-- argument forwarding @x->a = make(x->b)@ giving @x->a->f == x->b@, or a
-- back-pointer @x->a = make(x)@ giving @x->a->f == x@), while zero/null stores
-- are ignored.
sameObjects :: Env -> Map Text ParamPlace -> Map Text (Map Text Alias) -> Stores -> Map Field [(Text, Int)] -> Set Field -> [Fn] -> [Same]
sameObjects env returned params stores keptBy made fns = Set.toList $ Set.unions $
    Set.fromList (withinNew env stores keptBy made fns) :
    [ foldr1 Set.intersection sets
    | (field, ss) <- Map.toList (stByField stores)
    , isPointerField field
    , Set.notMember field (stAddressed stores)
    , Just given <- [traverse (pairsOf env stores made kept aliases) ss]
    , let sets = [ set | Just set <- given ]
    , not (null sets)
    ]
  where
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
pairsOf :: Env -> Stores -> Set Field -> Map Text [(Text, Int)] -> (Fn -> Map Text Alias) -> Store -> Maybe (Maybe (Set Same))
pairsOf env stores made kept aliasesOf (fn, lhs, rhs)
    | isZero stores rhs = Just Nothing
    | otherwise = Just . Set.fromList <$> nonEmpty (filter (\s -> holds env stores made s && settled env stores fn lhs s) (direct ++ given ++ back))
  where
    aliases = aliasesOf fn
    object e = do
        Path r steps <- substitute aliases <$> readPathOf (stripped e)
        (st, rest) <- fromObject env (fnTypes fn) (Path r steps)
        Just (r, st, rest)
    target = object lhs
    -- Direct copy of a path rooted at the same object: @x->a = x->b@.
    direct =
        [ Same st (map anyIndex l1) a1
        | Just (r, st, l1) <- [target], Just (r', st', a1) <- [object rhs], r == r', st == st' ]
    -- Constructor call forwarding a path from the same object:
    -- @x->a = make(x->b)@.
    given =
        [ Same st (map anyIndex (l1 ++ [Deref, Field f])) a1
        | Just (r, st, l1) <- [target]
        , Just (c, args) <- [madeBy rhs]
        , (f, k) <- Map.findWithDefault [] c kept
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Just (r', st', a1) <- [object arg], r == r', st == st'
        ]
    -- Constructor call passed the enclosing object itself, creating a
    -- back-pointer: @x->a = make(x)@.
    back =
        [ Same st (map anyIndex (l1 ++ [Deref, Field f])) []
        | Just (r, st, l1) <- [target]
        , Just (c, args) <- [madeBy rhs]
        , (f, k) <- Map.findWithDefault [] c kept
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Fix (VarExpr (L _ _ r')) <- [stripped arg]
        , r' == r, Map.notMember r' aliases
        ]
    -- Unwrap a constructor call, following single-assignment locals.
    madeBy e = case stripped e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args)   -> Just (c, args)
        Fix (VarExpr (L _ _ v)) | Just e' <- onlyValue fn v -> madeBy e'
        _                                                   -> Nothing
    nonEmpty = \case
        [] -> Nothing
        xs -> Just xs

-- | Finds transitive path equivalences across paired constructor calls. If a
-- constructor initializes kept fields @a@ and @b@ from two parameters, and
-- every call passes for @a@ a local constructed by another constructor that
-- stored the same @b@ argument into its kept field @z@, then @a->z@ equals @b@
-- on every instance of the struct:
--
-- @
-- Onion_Client *onion_c = new_onion_client(..., m->dht, ...);
-- fr_c = new_friend_connections(..., onion_c, m->dht, ...);
-- @
withinNew :: Env -> Stores -> Map Field [(Text, Int)] -> Set Field -> [Fn] -> [Same]
withinNew env stores keptBy made fns =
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
    , once stores (st, b)
    , and [ agree c i j ctorsZ | ((c, i), (_, j)) <- zip ctorsA ctorsB ]
    ]
  where
    byStruct = Map.fromListWith (++) [ (st, [(f, sortOn fst cs)]) | ((st, f), cs) <- Map.toList keptBy ]
    ctors = Set.fromList (concatMap (map fst) (Map.elems keptBy))
    -- Direct call sites of each constructor and total identifier references
    -- (to detect escaping).
    calls = Map.fromListWith (++)
        [ (c, [(fn, e, args)]) | fn <- fns, e@(Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args)) <- subnodes (fnBody fn), Set.member c ctors ]
    named = Map.fromListWith (+)
        [ (c, 1 :: Int) | fn <- fns, Fix (VarExpr (L _ _ c)) <- subnodes (fnBody fn), Set.member c ctors ]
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
            && all (once stores) fields
            -- No store in the caller modifies the shared argument after the
            -- first constructor call.
            && and [ startsBefore lhs made2 | f <- fields, (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores), fnName fn' == fnName fn ]
            )

-- | Returns 'True' if every function that stores a non-zero value to @field@
-- does so at a single site outside any loop body or @for@-loop step.
once :: Stores -> Field -> Bool
once stores field = all single (Map.elems byFn)
  where
    byFn = Map.fromListWith (++)
        [ (fnName fn, [(fn, lhs)]) | (fn, lhs, rhs) <- Map.findWithDefault [] field (stByField stores), not (isZero stores rhs) ]
    single = \case
        [(fn, lhs)] -> not (or [ lhs `elem` subnodes body | body <- loops (fnBody fn) ])
        _           -> False
    loops body = concat
        [ case n of
            WhileStmt _ b   -> [b]
            DoWhileStmt b _ -> [b]
            ForStmt _ _ s b -> [s, b]
            _               -> []
        | Fix n <- subnodes body ]

-- | Checks that every field along 'saShort' is written at most once per
-- function outside loops ('once'), and that any store to it in @fn@ appears
-- earlier in the file than @at@.
settled :: Env -> Stores -> Fn -> Node -> Same -> Bool
settled env stores fn at (Same st _ short) = and
    [ once stores f && and [ startsBefore lhs at | (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores), fnName fn' == fnName fn ]
    | f <- fieldsOn env st short ]

-- | Returns 'True' if the first AST node starts at an earlier source offset
-- than the second.
startsBefore :: Node -> Node -> Bool
startsBefore x y = fromMaybe False ((<) <$> offset x <*> offset y)
  where
    offset e = (\(L (C.AlexPn o _ _) _ _) -> o) <$> getLexeme e

-- | Struct fields traversed by @steps@ starting from an instance of @st@,
-- paired with their enclosing struct name.
fieldsOn :: Env -> Text -> [Step] -> [Field]
fieldsOn env st steps =
    [ (s, f) | (Just s, Field f) <- zip (map (>>= structName env) (typesAlong env (Just (CType st 0 [])) steps)) steps ]

-- | Checks whether an equivalence pair holds: every field along 'saShort' is
-- in @made@, no struct along 'saLong' is copied whole, and every indexed array
-- field along 'saLong' only receives fresh memory, @nullptr@, or a
-- reallocation of the same place.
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
    -- Accept @nullptr@, fresh allocation, or reallocation of the same place
    -- (any argument of the same type must be @lhs@ itself), following
    -- single-assignment locals.
    reallocated (fn, lhs, rhs) = case stripped rhs of
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) | Map.member f (envAllocSizes env) ->
            all (\a -> not (sameType fn a lhs) || readPathOf (stripped a) == readPathOf lhs) args
        Fix (VarExpr (L _ _ v)) | Just e <- onlyValue fn v -> reallocated (fn, lhs, e)
        e -> isNullptr e
    -- Arguments whose type cannot be resolved are assumed not to have @lhs@'s
    -- type.
    sameType fn a b = case (typeOfExpr env (fnTypes fn) (stripped a), typeOfExpr env (fnTypes fn) b) of
        (Just ta, Just tb) -> key ta == key tb
        _                  -> False
    key t = let t' = resolveType env t in (ctName t', ctPointers t')

------------------------------------------------------------------------------
-- Canonicalizing paths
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
    (backs, sames) = partition (null . saShort) (sameObjects env returned params stores kept made fns)
    fns = functions env nodes
    params = paramAliases env returned fns nodes
    stores = storesOf env fns nodes
    kept = keptFields stores
    made = madeFields stores

-- | Rewrites a path to its canonical (shortest equivalent) form within a
-- function, given its name, variable types, and body.
canonicalFor :: Env -> SameFacts -> Text -> Map Text CType -> Node -> Path -> Path
canonicalFor env sf name types body = canonicalWith env types (sfSames sf) aliases
  where
    aliases = aliasesIn env (sfReturned sf) (Map.findWithDefault Map.empty name (sfParams sf)) (Fn name False [] types body (changedIn body))

-- | Rewrites a path to a shorter equivalent form. Expands root aliases first
-- and then repeatedly replaces any matching 'saLong' sub-path with 'saShort'.
-- If no 'Same' pair matches, returns the original path unchanged (discarding
-- the alias expansion).
canonicalWith :: Env -> Map Text CType -> Map Text [Same] -> Map Text Alias -> Path -> Path
canonicalWith env types byStruct aliases p = fromMaybe p (rewritten (substitute aliases p))
  where
    rewritten q = (\q' -> fromMaybe q' (rewritten q')) <$> shorter q
    shorter (Path r steps) = case
        [ Path r (before ++ saShort s ++ drop (length (saLong s)) after)
        | (before, after) <- zip (map (`take` steps) [0 ..]) (tails steps)
        , Just st <- [structName env =<< (Map.lookup r types >>= \t -> foldM (pathStep env) t before)]
        , s <- Map.findWithDefault [] st byStruct
        , matches (saLong s) after
        ] of
        q : _ -> Just q
        []    -> Nothing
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

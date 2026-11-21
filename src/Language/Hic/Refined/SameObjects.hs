{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Paths to the same object. Every TCP connection holds the @Ev@ of the
-- @TCP_Connections@ it's in: @tcp_c->tcp_connections[i].connection->ev@ is
-- @tcp_c->ev@. A number read through the longer path is the one read
-- through the shorter, and only changes where that does.
module Language.Hic.Refined.SameObjects
    ( Same (..)
    , Alias (..)
    , SameFacts (..)
    , sameFacts
    , canonicalFor
    , keptSteps
    , zeroIn
      -- * For other facts of the whole program
    , Fn (..)
    , functions
    , Stores (..)
    , storesOf
    , fieldOf
    , structName
    , pathStep
    ) where

import           Control.Monad                           (foldM)
import           Data.Fix                                (Fix (..), unFix)
import           Data.List                               (sortOn, tails)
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

-- | A field, by struct and name.
type Field = (Text, Text)

-- | Two paths from an object of a struct that lead to one object. The steps
-- start after the object, and hold at any index.
data Same = Same
    { saStruct :: Text
    , saLong   :: [Step]
    , saShort  :: [Step]
    }
    deriving (Show, Eq, Ord)

-- | A variable standing for a place: holding the address of the place, or
-- the pointer in the place.
data Alias
    = Address Path
    | Value Path
    deriving (Show, Eq)

-- | Facts of the whole program about paths to the same objects.
data SameFacts = SameFacts
    { sfSames    :: Map Text [Same]
      -- ^ The pairs of paths. The key is the struct they start from.
    , sfSameEnds :: Map Step [Same]
      -- ^ The same pairs. The key is the last step of the longer path.
    , sfKept     :: Set Field
      -- ^ Fields that keep pointing to one object once the object holding
      -- them is made: stored to only where that is made, or else only given
      -- zeros, in structs never copied whole.
    , sfKeeps    :: Map Text [(Text, Int)]
      -- ^ For each constructor, the fields of the object it makes that hold
      -- a parameter, by the number of the parameter. The constructor stores
      -- to each of them once.
    , sfReturned :: Map Text ParamPlace
    , sfParams   :: Map Text (Map Text Alias)
    , sfZeros    :: Set Text
      -- ^ Constant globals given only zeros, and never stored to.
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
      -- ^ Variables stored to after they're declared, or given to @&@.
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

-- | The value a local is given where it's declared, if that's the only one.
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

-- | The type a step from a value of a type leads to.
pathStep :: Env -> CType -> Step -> Maybe CType
pathStep env t0 step = case step of
    Field f | ctPointers t == 0, null (ctDims t) -> Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
    Deref | ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ | isIndex step, not (null (ctDims t)) -> Just t { ctDims = drop 1 (ctDims t) }
      | isIndex step, ctPointers t > 0 -> Just t { ctPointers = ctPointers t - 1 }
    _ -> Nothing
  where
    t = resolveType env t0

-- | The types along the steps of a path, and the type after the last step.
typesAlong :: Env -> Maybe CType -> [Step] -> [Maybe CType]
typesAlong env = scanl (\mt s -> mt >>= \t -> pathStep env t s)

-- | The struct a value of a type is, if it's one.
structName :: Env -> CType -> Maybe Text
structName env t0
    | ctPointers t == 0, null (ctDims t), Map.member (ctName t) (envStructs env) = Just (ctName t)
    | otherwise = Nothing
  where
    t = resolveType env t0

-- | A path starts with a pointer to a struct: this gives the struct and the
-- steps after.
fromObject :: Env -> Map Text CType -> Path -> Maybe (Text, [Step])
fromObject env types (Path r (Deref : rest)) = do
    t <- Map.lookup r types
    pointee <- pathStep env t Deref
    st <- structName env pointee
    Just (st, rest)
fromObject _ _ _ = Nothing

-- | The path from the place the first variable stands for, if it stands
-- for one. Up to four such variables in a row are followed.
substitute :: Map Text Alias -> Path -> Path
substitute aliases = go (4 :: Int)
  where
    go 0 p = p
    go n p@(Path r steps) = case (Map.lookup r aliases, steps) of
        (Just (Address (Path r' s')), Deref : rest) -> go (n - 1) (Path r' (s' ++ rest))
        (Just (Value (Path r' s')), _)              -> go (n - 1) (Path r' (s' ++ steps))
        _                                           -> p

------------------------------------------------------------------------------
-- Variables standing for places
------------------------------------------------------------------------------

-- | The places a function's locals and parameters stand for. A local given
-- only the address of a place, or a returned place, stands for that place
-- while the variables in the place don't change.
aliasesIn :: Env -> Map Text ParamPlace -> Map Text Alias -> Fn -> Map Text Alias
aliasesIn env returned params fn = Map.fromList locals <> params
  where
    -- Declared once, in a block where the variables in the place don't
    -- change. The step of a loop changes the index outside the body of the
    -- loop.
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
    -- An index at a parameter ("#" and its number) at the argument.
    argIndex args = \case
        Index i True | Just k <- T.stripPrefix "#" i >>= readMaybe . T.unpack ->
            case lookup (k :: Int) (zip [0 ..] args) of
                Just (Fix (VarExpr (L _ _ v))) -> Index v True
                _                              -> Index "*" True
        s -> s

-- | For each static function only called by name, the parameters that
-- every call gives the address of a place under another parameter. @chat@
-- is @&c->chats[...]@ at every call of @init_gc_tcp_connection(c, chat)@.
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
    -- Functions named anywhere but where they're called may be called from
    -- anywhere.
    escaping = Map.keysSet $ Map.filter (> 0) $ Map.unionWith (+)
        (Map.fromListWith (+) [ (f, 1 :: Int) | n <- nodes, Fix (VarExpr (L _ _ f)) <- subnodes n, Set.member f names ])
        (Map.fromListWith (+) [ (f, -1) | n <- nodes, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) <- subnodes n ])
    -- If argument j is the address of a place under argument i, a variable
    -- of the caller: i and the steps.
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
-- The program's stores
------------------------------------------------------------------------------

-- | A store: the function, the place stored to, and the value.
type Store = (Fn, Node, Node)

data Stores = Stores
    { stByField   :: Map Field [Store]
    , stThrough   :: Map (Text, Int) [Store]
      -- ^ The stores through a pointer or into an array element. They go by
      -- the type of the value.
    , stAddressed :: Set Field
      -- ^ Something takes the address of these fields, or counts them up or
      -- down.
    , stWhole     :: Map Text [Store]
      -- ^ The stores to a struct as a whole. The key is the name of the
      -- struct.
    , stCopied    :: Set Text
      -- ^ Structs copied whole from anything but zeros: stored whole, or
      -- copied as bytes.
    , stZeros     :: Set Text
      -- ^ Constant globals given only zeros, and never stored to.
    , stFresh     :: Map Text (Set Text)
      -- ^ The locals of each function only given new memory.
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
        -- One that isn't constant may get values through its address.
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

-- | The struct and name of the field a place is.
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

-- | nullptr, 0, or a constant of zeros.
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

-- | Whether a function returns a local wherever it doesn't return
-- nullptr.
returns :: Fn -> Text -> Bool
returns fn v = and
    [ isNullptr e || case stripped e of { Fix (VarExpr (L _ _ w)) -> w == v; _ -> False }
    | Fix (Return (Just e)) <- subnodes (fnBody fn) ]

-- | The parameter a store in a constructor gives the object it makes and
-- returns.
keptParam :: Stores -> Store -> Maybe Int
keptParam stores (fn, lhs, rhs) = case (lhs, stripped rhs) of
    (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _), Fix (VarExpr (L _ _ p)))
        | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        , Set.notMember p (fnChanged fn), returns fn v -> lookup p (zip (fnParams fn) [0 ..])
    _ -> Nothing

-- | The fields only constructors store to, a parameter they're given into
-- the object they make, but for zeros. Such a field never points to another
-- object: for each, the constructors and the parameter.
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

-- | The fields only given a value in the function making their object.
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

-- | Paths from objects of a struct to the same object. One comes from
-- every store of a pointer to a field: of a field reached from the same
-- object, or of what a constructor makes, given such a field for the
-- field of the new object it keeps. Every other store to that field is of
-- nullptr.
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

-- | The paths a store makes the same: nothing for nullptr, or Nothing
-- where it isn't known what it stores.
pairsOf :: Env -> Stores -> Set Field -> Map Text [(Text, Int)] -> (Fn -> Map Text Alias) -> Store -> Maybe (Maybe (Set Same))
pairsOf env stores made kept aliasesOf (fn, lhs, rhs)
    | isZero stores rhs = Just Nothing
    | otherwise = Just . Set.fromList <$> nonEmpty (filter (\s -> holds env stores made s && settled env stores fn lhs s) (direct ++ given))
  where
    aliases = aliasesOf fn
    object e = do
        Path r steps <- substitute aliases <$> readPathOf (stripped e)
        (st, rest) <- fromObject env (fnTypes fn) (Path r steps)
        Just (r, st, rest)
    target = object lhs
    -- A field reached from the same object.
    direct =
        [ Same st (map anyIndex l1) a1
        | Just (r, st, l1) <- [target], Just (r', st', a1) <- [object rhs], r == r', st == st' ]
    -- A field reached from the same object given to the constructor of what
    -- the field gets.
    given =
        [ Same st (map anyIndex (l1 ++ [Deref, Field f])) a1
        | Just (r, st, l1) <- [target]
        , Just (c, args) <- [madeBy rhs]
        , (f, k) <- Map.findWithDefault [] c kept
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Just (r', st', a1) <- [object arg], r == r', st == st'
        ]
    -- A constructor call, or a local only given one.
    madeBy e = case stripped e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args)   -> Just (c, args)
        Fix (VarExpr (L _ _ v)) | Just e' <- onlyValue fn v -> madeBy e'
        _                                                   -> Nothing
    nonEmpty = \case
        [] -> Nothing
        xs -> Just xs

-- | Paths from a new object to the same object. A constructor gives two of
-- its parameters to fields of the object it makes, @a@ and @b@. Every call
-- gives it a local for @a@ that holds what another constructor made, and
-- that one was given the argument for @b@ to keep in its field @z@. Then
-- @a->z@ is @b@ in every object of the struct.
--
-- Onion_Client *onion_c = new_onion_client(..., m->dht, ...);
-- fr_c = new_friend_connections(..., onion_c, m->dht, ...);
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
    -- The calls of each constructor, and how often it's named.
    calls = Map.fromListWith (++)
        [ (c, [(fn, e, args)]) | fn <- fns, e@(Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args)) <- subnodes (fnBody fn), Set.member c ctors ]
    named = Map.fromListWith (+)
        [ (c, 1 :: Int) | fn <- fns, Fix (VarExpr (L _ _ c)) <- subnodes (fnBody fn), Set.member c ctors ]
    -- Every use of the constructor is a call, and each agrees.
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
            -- No store changes the argument once the first constructor
            -- got it.
            && and [ startsBefore lhs made2 | f <- fields, (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores), fnName fn' == fnName fn ]
            )

-- | Whether a function gives a field at most one value that isn't zero, and
-- not in a loop. The object it makes then keeps that value.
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

-- | Whether the fields on the shorter path of a pair have their values
-- where a store makes the pair: each is stored once, and before it in the
-- same function.
settled :: Env -> Stores -> Fn -> Node -> Same -> Bool
settled env stores fn at (Same st _ short) = and
    [ once stores f && and [ startsBefore lhs at | (fn', lhs, _) <- Map.findWithDefault [] f (stByField stores), fnName fn' == fnName fn ]
    | f <- fieldsOn env st short ]

-- | Whether one piece of code starts before another in the file.
startsBefore :: Node -> Node -> Bool
startsBefore x y = fromMaybe False ((<) <$> offset x <*> offset y)
  where
    offset e = (\(L (C.AlexPn o _ _) _ _) -> o) <$> getLexeme e

-- | The fields along the steps from an object of a struct, each with the
-- struct it's in.
fieldsOn :: Env -> Text -> [Step] -> [Field]
fieldsOn env st steps =
    [ (s, f) | (Just s, Field f) <- zip (map (>>= structName env) (typesAlong env (Just (CType st 0 [])) steps)) steps ]

-- | Whether a pair of paths holds. The fields on the shorter path only get
-- values where the object holding them is made. No object on the longer
-- path is copied whole. The arrays on it only get new memory, nullptr, or
-- the same memory reallocated.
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
    -- Stores to the field, and stores through pointers to the type of the
    -- field, as a pointer given the address of the field may be one.
    arrayKept field@(s, f) =
        all (\st'@(_, _, rhs) -> isZero stores rhs || reallocated st')
            (Map.findWithDefault [] field (stByField stores) ++ throughPointers (Map.lookup s (envStructs env) >>= Map.lookup f))
    throughPointers mt = case resolveType env <$> mt of
        Just t  -> Map.findWithDefault [] (ctName t, ctPointers t) (stThrough stores)
        Nothing -> []
    -- New memory, or the old memory of the place reallocated: every
    -- argument of the type of the place is the place.
    reallocated (fn, lhs, rhs) = case stripped rhs of
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) | Map.member f (envAllocSizes env) ->
            all (\a -> not (sameType fn a lhs) || readPathOf (stripped a) == readPathOf lhs) args
        Fix (VarExpr (L _ _ v)) | Just e <- onlyValue fn v -> reallocated (fn, lhs, e)
        e -> isNullptr e
    -- An argument of a type hic doesn't know is never the place.
    sameType fn a b = case (typeOfExpr env (fnTypes fn) (stripped a), typeOfExpr env (fnTypes fn) b) of
        (Just ta, Just tb) -> key ta == key tb
        _                  -> False
    key t = let t' = resolveType env t in (ctName t', ctPointers t')

------------------------------------------------------------------------------
-- Naming paths
------------------------------------------------------------------------------

sameFacts :: Env -> Map Text ParamPlace -> [Node] -> SameFacts
sameFacts env returned nodes = SameFacts
    { sfSames = Map.fromListWith (++) [ (saStruct s, [s]) | s <- sames ]
    , sfSameEnds = Map.fromListWith (++) [ (last (saLong s), [s]) | s <- sames, not (null (saLong s)) ]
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
    sames = sameObjects env returned params stores kept made fns
    fns = functions env nodes
    params = paramAliases env returned fns nodes
    stores = storesOf env fns nodes
    kept = keptFields stores
    made = madeFields stores

-- | The name of a path in a function, by its name, variables and body.
canonicalFor :: Env -> SameFacts -> Text -> Map Text CType -> Node -> Path -> Path
canonicalFor env sf name types body = canonicalWith env types (sfSames sf) aliases
  where
    aliases = aliasesIn env (sfReturned sf) (Map.findWithDefault Map.empty name (sfParams sf)) (Fn name False [] types body (changedIn body))

-- | A path through the shorter of each pair of paths to the same object
-- (by the struct they start from) where one applies to it, once the
-- variables are put in. Otherwise the path as it is.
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

-- | The fields that keep pointing to one object ('sfKept') a path goes
-- through: for each, the number of steps to the pointer to the object
-- holding the field, and to the field. A path ending at the field doesn't go
-- through it, as a wipe changes the field itself.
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

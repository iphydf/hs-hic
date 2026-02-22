{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Interprocedural write-effect analysis: computes the memory locations each
-- function may modify so downstream analyses can preserve facts across calls
-- that cannot affect them.
--
-- A write target is a struct field, an object of a type accessed through a
-- pointer, an owned heap buffer ('envOwnedFields'), an escaped variable, a
-- local array, or a dereference of a pointer parameter (instantiated to each
-- call site's argument). A typed pointer may alias any object of its type, any
-- escaped variable of that type, and a struct field only when the program takes
-- the field's address or the field is an array. Function summaries are computed
-- as a fixpoint over the call graph.
--
-- External and indirect calls are modelled as follows. An undeclared
-- library/OS function is assumed to store only through its pointer arguments
-- (and invoke any function-pointer arguments), whereas a function declared in
-- the program but not defined in the analysed files ('smUnseen') may modify
-- anything. An indirect call targets the program functions assigned to that
-- function-pointer type (or owner-specific handlers where known); if none
-- exist, it is treated as a client callback that may invoke the public API,
-- except for callbacks forbidden from calling back ('callsNothingBack').
module Language.Hic.Refined.Effects
    ( Loc (..)
    , Effects (..)
    , Summaries
    , summarise
    , expandIn
    , scopeMacros
    , mayChange
    , typeKey
    , storeAt
    , footprint
    , callEffects
    , ownArrayIn
    , targetsOf
    , functionTargets
    , slotFlows
    , bytesThrough
    , rawStructs
    , releasedAt
    ) where

import           Control.Monad                           (join)
import qualified Control.Monad.State.Strict              as State
import           Data.Fix                                (Fix (..))
import           Data.Foldable                           (toList)
import           Data.List                               (elemIndex, mapAccumL)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe, isJust,
                                                          listToMaybe, mapMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import qualified Data.Text                               as T
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          Param (..),
                                                          ParamPlace,
                                                          Signature (..),
                                                          declType, integerType,
                                                          isPointerType,
                                                          resolveType, stripped,
                                                          subnodes, typeOfDecl,
                                                          typeOfExpr, typesIn)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          pathOf)
import           Language.Hic.Refined.Handlers           (Field, Handlers (..),
                                                          handlersOf, ownerOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import qualified Language.Hic.Refined.SameObjects        as Same

-- | Coarse type key used for alias and effect matching: resolved type name and
-- pointer indirection depth. Array dimensions are ignored (an array maps to
-- its element type), and byte types (@char@, @uint8_t@, @int8_t@) are
-- normalised to @"byte"@.
type TypeKey = (Text, Int)

typeKey :: Env -> CType -> TypeKey
typeKey env t =
    let t' = resolveType env t
        name = if ctName t' `elem` ["char", "uint8_t", "int8_t"] then "byte" else ctName t'
    in (name, ctPointers t')

-- | An abstract memory location a store may modify or a path may depend on.
data Loc
    = LField Text Text TypeKey
      -- ^ Struct field: struct name, field name, and field type.
    | LObject TypeKey
      -- ^ Heap or pointed-to object accessed through a pointer of this type.
    | LVar Text TypeKey
      -- ^ Escaped variable (a global, an address-taken local, or an array) and
      -- its type.
    | LOwn Text
      -- ^ Non-escaping local array; only calls explicitly passed this array
      -- can modify it.
    | LBuffer Text Text TypeKey
      -- ^ Memory pointed to by an owned buffer field ('envOwnedFields'):
      -- struct name, field name, and element type.
    | LParam Int
      -- ^ Pointee of an unmodified pointer parameter (0-based index), resolved
      -- to the argument at each call site.
    | LSomewhere
      -- ^ Unknown location in a footprint (caused by an unresolved type along
      -- the access path), invalidated by any non-empty write effect.
    deriving (Show, Eq, Ord)

data Effects
    = Anything
    | AnythingBut (Set Text)
      -- ^ Anything except objects, fields, and owned buffers of these structs.
    | Only Stores
    deriving (Show, Eq)

-- | Concrete write-effect sets indexed for footprint matching.
data Stores = Stores
    { stFields  :: Set (Text, Text)
      -- ^ Written struct fields, keyed by @(struct, field)@.
    , stObjects :: Set TypeKey
      -- ^ Pointee types written through pointers.
    , stVars    :: Set Text
      -- ^ Escaped variables and non-escaping local arrays written to.
    , stTypes   :: Set TypeKey
      -- ^ Types of written addressable fields and escaped variables, which a
      -- pointer of the same type may alias.
    , stParams  :: Set Int
      -- ^ 0-based indices of pointer parameters written through.
    , stBuffers :: Set (Text, Text, TypeKey)
      -- ^ Owned buffer fields ('envOwnedFields') written through: struct name,
      -- field name, and element type.
    }
    deriving (Show, Eq)

instance Semigroup Effects where
    Only a <> Only b = Only (Stores (u stFields) (u stObjects) (u stVars) (u stTypes) (u stParams) (u stBuffers))
      where
        u :: Ord x => (Stores -> Set x) -> Set x
        u field = Set.union (field a) (field b)
    AnythingBut a <> AnythingBut b = AnythingBut (Set.intersection a b)
    AnythingBut a <> Only st = AnythingBut (spared a st)
    Only st <> AnythingBut a = AnythingBut (spared a st)
    _ <> _           = Anything

-- | Exclude writes to objects, fields, and owned buffers of the given structs.
spare :: Set Text -> Effects -> Effects
spare a = \case
    Anything -> AnythingBut a
    AnythingBut b -> AnythingBut (a <> b)
    Only st -> Only st
        { stFields = Set.filter ((`Set.notMember` a) . fst) (stFields st)
        , stObjects = Set.filter kept (stObjects st)
        , stTypes = Set.filter kept (stTypes st)
        , stBuffers = Set.filter (\(s, _, _) -> Set.notMember s a) (stBuffers st)
        }
  where
    kept (s, n) = n /= 0 || Set.notMember s a

-- | Retain only structs that the given 'Stores' cannot modify.
spared :: Set Text -> Stores -> Set Text
spared a st = Set.filter untouched a
  where
    untouched s = Set.null (Set.filter ((== s) . fst) (stFields st))
        && Set.notMember (s, 0) (stObjects st) && Set.notMember (s, 0) (stTypes st)
        && Set.null (Set.filter (\(b, _, _) -> b == s) (stBuffers st))
        && not (Set.member ("byte", 0) (stObjects st) || Set.member ("void", 0) (stObjects st))

instance Monoid Effects where
    mempty = Only noStores

noStores :: Stores
noStores = Stores
    { stFields = Set.empty
    , stObjects = Set.empty
    , stVars = Set.empty
    , stTypes = Set.empty
    , stParams = Set.empty
    , stBuffers = Set.empty
    }

-- | Construct an 'Effects' value for a store to a single location.
single :: Summaries -> Loc -> Effects
single sm = \case
    LField st f t -> Only none { stFields = Set.singleton (st, f), stTypes = if addressable sm st f then Set.singleton t else Set.empty }
    LObject t     -> Only none { stObjects = Set.singleton t }
    LVar v t      -> Only none { stVars = Set.singleton v, stTypes = Set.singleton t }
    LOwn v        -> Only none { stVars = Set.singleton v }
    LParam k      -> Only none { stParams = Set.singleton k }
    LBuffer st f t -> Only none { stBuffers = Set.singleton (st, f, t) }
    LSomewhere    -> Anything
  where
    none = noStores

-- | Check whether a pointer may alias a struct field (true if its address is
-- taken anywhere in the program or the field has an array type).
addressable :: Summaries -> Text -> Text -> Bool
addressable sm st f = Set.member (st, f) (smAddressable sm)

-- | Check whether write effects may modify a location, given its 'footprint'.
-- An empty footprint belongs to a non-escaping local variable (never affected
-- externally), while an 'LOwn' local array is only affected by calls passed
-- that array ('ownArrayIn').
mayChange :: Summaries -> Effects -> [Loc] -> Bool
mayChange _ Anything foot = any (\case LOwn{} -> False; _ -> True) foot
mayChange _ (AnythingBut a) foot = any (\case
    LOwn{}           -> False
    LField s _ _     -> Set.notMember s a
    LObject (s, 0)   -> Set.notMember s a
    LBuffer s _ _    -> Set.notMember s a
    _                -> True) foot
mayChange sm (Only st) foot = any hit foot
  where
    -- Untyped (void*/byte*) writes alias byte objects and any type in smRaw.
    bytes = Set.member ("void", 0) (stObjects st) || Set.member ("byte", 0) (stObjects st)
    raw t = bytes && (t == ("byte", 0) || Set.member t (smRaw sm))
    hit = \case
        LField s f t -> Set.member (s, f) (stFields st) || (addressable sm s f && (Set.member t (stObjects st) || raw t)) || raw (s, 0)
        LObject t    -> Set.member t (stObjects st) || Set.member t (stTypes st) || raw t || inBuffers t
        LVar v t     -> Set.member v (stVars st) || Set.member t (stObjects st) || raw t
        LOwn v       -> Set.member v (stVars st)
        LBuffer s f t -> Set.member (s, f, t) (stBuffers st) || Set.member t (stObjects st) || raw t
        LParam _     -> False
        LSomewhere   -> st /= noStores
    -- A typed (or byte/void) pointer may alias an owned buffer of matching
    -- element type.
    inBuffers t = any (\(_, _, u) -> u == t || t `elem` [("byte", 0), ("void", 0)]) (stBuffers st)

------------------------------------------------------------------------------
-- Macros
------------------------------------------------------------------------------

-- | Function-like macro definitions: parameter names, whether the macro is
-- variadic (@...@), and the body AST.
type Macros = Map Text ([Text], Bool, C.Node (Lexeme Text))

macros :: [C.Node (Lexeme Text)] -> Macros
macros nodes = Map.fromList
    [ (name, ([ p | Fix (MacroParam (L _ _ p)) <- params ], any isEllipsis params, body))
    | Fix (PreprocDefineMacro (L _ _ name) params body) <- concatMap subnodes nodes ]
  where
    isEllipsis (Fix Ellipsis) = True
    isEllipsis _              = False

-- | Disambiguate macros defined more than once across the program by giving
-- subsequent definitions unique suffixed names (@name#2@, @name#3@, ...).
-- Uses within the same file are rewritten to the active definition's name
-- until @#undef@ or end of file, so every reference maps unambiguously to its
-- definition.
scopeMacros :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
scopeMacros = snd . mapAccumL file Map.empty
  where
    file seen (path, nodes) =
        let (nodes', (seen', _)) = State.runState (traverse go nodes) (seen, Map.empty)
        in (seen', (path, nodes'))
    -- State: (definition count per macro across files, active name in file).
    go :: C.Node (Lexeme Text) -> State.State (Map Text Int, Map Text Text) (C.Node (Lexeme Text))
    go (Fix node) = case node of
        PreprocDefineMacro (L p c name) params body -> do
            (seen, current) <- State.get
            let n = Map.findWithDefault 0 name seen
                name' = if n == 0 then name else name <> "#" <> T.pack (show (n + 1 :: Int))
            State.put (Map.insert name (n + 1) seen, Map.insert name name' current)
            Fix . PreprocDefineMacro (L p c name') params <$> go body
        PreprocUndef (L p c name) -> do
            (seen, current) <- State.get
            State.put (seen, Map.delete name current)
            return (Fix (PreprocUndef (L p c (Map.findWithDefault name name current))))
        LiteralExpr C.ConstId (L p c name) -> do
            current <- State.gets snd
            return (Fix (LiteralExpr C.ConstId (L p c (Map.findWithDefault name name current))))
        _ -> Fix <$> traverse go node

-- | Expand a macro call using the definitions recorded in 'Summaries'.
expandIn :: Summaries -> Text -> [C.Node (Lexeme Text)] -> Maybe (C.Node (Lexeme Text))
expandIn = expandMacro . smMacros

-- | Substitute call arguments (including @__VA_ARGS__@ for variadic macros)
-- into a macro's body.
expandMacro :: Macros -> Text -> [C.Node (Lexeme Text)] -> Maybe (C.Node (Lexeme Text))
expandMacro ms name args = do
    (params, variadic, body) <- Map.lookup name ms
    let given = Map.fromList (zip params args)
        rest = drop (length params) args
        go (Fix node) = case node of
            VarExpr (L _ _ v) | Just a <- Map.lookup v given -> a
            FunctionCall f as -> Fix (FunctionCall (go f) (concatMap spread as))
            _ -> Fix (fmap go node)
        spread a
            | variadic, isVaArgs a = rest
            | otherwise = [go a]
        isVaArgs (Fix a) = case a of
            VarExpr (L _ _ "__VA_ARGS__")               -> True
            LiteralExpr C.ConstId (L _ _ "__VA_ARGS__") -> True
            _                                           -> False
    return (go body)

------------------------------------------------------------------------------
-- Summaries
------------------------------------------------------------------------------

data Summaries = Summaries
    { smEnv         :: Env
    , smFunctions   :: Map Text Effects
    , smTargets     :: Map Text [Text]
      -- ^ Candidate target functions for each function-pointer typedef.
    , smMacros      :: Macros
    , smAddressable :: Set (Text, Text)
      -- ^ Struct fields a pointer may alias (address-taken fields and array
      -- fields), keyed by @(struct, field)@.
    , smUnseen      :: Set Text
      -- ^ Functions declared in the program but not defined in the analysed
      -- files (assumed to modify anything).
    , smBytes       :: Map Text (Set Int)
      -- ^ 0-based pointer parameter indices through which each function may
      -- write raw bytes (via non-field stores, escaping pointers, or calls
      -- that write bytes through them).
    , smKeptWritten :: Bool
      -- ^ Whether raw bytes may be written through a pointer stored as
      -- @void *@ (via a callback receiving it or directly when read back).
    , smRaw         :: Set TypeKey
      -- ^ Types whose objects may be overwritten via raw byte writes (types
      -- whose pointers are converted to/from another pointer type at a
      -- byte-writing site or cast from byte pointers, plus structs embedded
      -- in them).
    , smReleases    :: Map Text (Set Int)
      -- ^ 0-based pointer parameter indices that a function only passes to
      -- release/deallocation sinks without reading or writing their pointees
      -- ('releases').
    , smClient      :: Maybe (Map Text [Maybe TypeKey])
      -- ^ Public API functions that client callbacks may invoke (when the set
      -- of externally callable functions is known), mapped to each parameter's
      -- pointee type.
    , smHandlers    :: Handlers
      -- ^ Callback handlers grouped by the owning struct field of their object.
    , smOwned       :: Map Text Same.Fn
      -- ^ Function table used by 'ownerOf' to resolve local variable ownership.
    , smCopied      :: Set Text
      -- ^ Functions with owner-specialised summary copies in 'smFunctions'.
    , smCallbacks   :: Set Text
      -- ^ Callback field names with owner-keyed entries in 'smHandlers'.
    , smShared      :: Set Field
      -- ^ Owner fields of structs that have more than one owner; only these
      -- trigger owner-specialised summaries.
    }

-- | Function metadata collected for effect summarisation.
data Function = Function
    { fnName   :: Text
    , fnParams :: [Text]
    , fnTypes  :: Map Text CType
    , fnBody   :: C.Node (Lexeme Text)
    }

functionsOf :: Env -> C.Node (Lexeme Text) -> [Function]
functionsOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body ->
        [Function name (map fst (mapMaybe (declType env) params)) (typesIn env params body) body]
    FunctionDefn{} -> []
    _ -> concatMap (functionsOf env) (toList node)

-- | Resolve candidate target functions for each function-pointer typedef.
-- If a function only ever flows into known function-pointer slots (fields,
-- variables, parameters, or return values), it is matched only to those
-- typedefs and any typedefs transitively connected to them by value flow
-- (with matching prototypes). A function that escapes elsewhere matches every
-- typedef with the same prototype.
functionTargets :: Env -> [C.Node (Lexeme Text)] -> Map Text [Text]
functionTargets env nodes = Map.fromList
    [ (t, [ f | f <- Set.toList asValues, Map.lookup f protos == Just ty, givenAs f t ])
    | t <- Set.toList typedefs, Just ty <- [Map.lookup t protos] ]
  where
    flows = slotFlows env nodes
    puts = Map.fromListWith (<>) [ (f, Set.singleton slot) | (Left f, slot) <- flows ]
    joined = Map.fromListWith (<>) (concat [ [(a, Set.singleton b), (b, Set.singleton a)] | (Right a, Just b) <- flows, a /= b ])
    reach t = grow (Set.singleton t)
      where
        grow set = let set' = set <> foldMap (\x -> Map.findWithDefault Set.empty x joined) set in if set' == set then set else grow set'
    givenAs f t = case Map.lookup f puts of
        Just slots | Set.notMember Nothing slots -> any (maybe False (`Set.member` reach t)) (Set.toList slots)
        _ -> True
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap subnodes nodes ]
    asValues = Set.fromList [ v | n <- nodes, v <- valuesIn n, Set.member v defined ]
    protos = Map.fromListWith (\_ old -> old)
        [ (name, protoType env ret params) | Fix (FunctionPrototype ret (L _ _ name) params) <- concatMap subnodes nodes ]
    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- concatMap subnodes nodes ]
    -- Function names referenced as values (not as direct call targets).
    valuesIn (Fix node) = case node of
        FunctionCall (Fix (VarExpr _)) args -> concatMap valuesIn args
        VarExpr (L _ _ v)                   -> [v]
        _                                   -> concatMap valuesIn (toList node)

-- | Collect all value-flow edges for functions and function-pointer values.
-- Each entry pairs a source (function name as 'Left', or function-pointer
-- typedef as 'Right') with the destination slot's function-pointer typedef
-- ('Just'), or 'Nothing' when the destination is untyped, cast, or an
-- argument to an unknown callee.
slotFlows :: Env -> [C.Node (Lexeme Text)] -> [(Either Text Text, Maybe Text)]
slotFlows env nodes = concatMap top nodes
  where
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap subnodes nodes ]
    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- concatMap subnodes nodes ]
    globals = envGlobals env
    top n@(Fix node) = case node of
        FunctionDefn _ (Fix (FunctionPrototype ret _ params)) body ->
            walk (typesIn env params body) (Just (typeOfDecl ret)) body
        ConstDefn _ ty _ e -> initialised globals (typeOfDecl ty) e
        VarDeclStmt d (Just e) | Just (_, ty) <- declType env d -> initialised globals ty e
        _ -> walk globals Nothing n
    slotOf ty = let u = resolveType env ty in
        if ctPointers u == 1 && null (ctDims u) && Set.member (ctName u) typedefs then Just (ctName u) else Nothing
    function types v = Set.member v defined && Map.notMember v types
    walk types ret = go
      where
        go (Fix node) = case node of
            FunctionCall f args -> callee f ++ concat (zipWith (value types) (paramSlots f) args)
            AssignExpr lhs C.AopEq rhs -> go lhs ++ value types (typeOfExpr env types lhs >>= slotOf) rhs
            VarDeclStmt d (Just e) | Just (_, ty) <- declType env d -> initialised types ty e
            Return (Just e) -> value types (ret >>= slotOf) e
            CompoundLiteral ty e -> initialised types (typeOfDecl ty) e
            -- Casts may change the target type, so treat as escaping.
            CastExpr _ x -> value types Nothing x
            -- Equality comparisons do not store the function pointer.
            BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe] -> compared a ++ compared b
            VarExpr (L _ _ v) | function types v -> [(Left v, Nothing)]
            _ -> concatMap go (toList node)
        callee f = case unFix f of
            VarExpr{} -> []
            _         -> go f
        compared e = case unFix e of
            VarExpr (L _ _ v) | function types v -> []
            _                                    -> go e
        paramSlots f = case sigOf f of
            Just sig -> map (>>= slotOf . paramType) (sigParams sig) ++ repeat Nothing
            Nothing  -> repeat Nothing
        sigOf f = case unFix f of
            VarExpr (L _ _ name) | Map.notMember name types -> Map.lookup name (envFunctions env)
            _ -> typeOfExpr env types f >>= \t -> Map.lookup (ctName t) (envFunctions env)
    -- Record flow of a function or function-pointer value into a target slot.
    value types slot e = case unFix e of
        ParenExpr x -> value types slot x
        UnaryExpr C.UopAddress x | isName x -> value types slot x
        TernaryExpr c a b -> walk types Nothing c ++ value types slot a ++ value types slot b
        VarExpr (L _ _ v) | function types v -> [(Left v, slot)]
        _ -> [ (Right t, slot) | Just t <- [typeOfExpr env types e >>= slotOf] ] ++ walk types Nothing e
      where
        isName x = case unFix x of
            VarExpr (L _ _ v) -> function types v
            _                 -> False
    initialised types ty e = case unFix e of
        InitialiserList es
            | not (null (ctDims t)) -> concatMap (initialised types t { ctDims = drop 1 (ctDims t) }) es
            | ctPointers t == 0
            , Just order <- Map.lookup (ctName t) (envFieldOrder env)
            , Just fields <- Map.lookup (ctName t) (envStructs env) ->
                concat [ initialised types ft e' | (f, e') <- zip order es, Just ft <- [Map.lookup f fields] ]
            | otherwise -> concatMap (walk types Nothing) es
        _ -> value types (slotOf t) e
      where
        t = resolveType env ty

-- | Compute interprocedural write-effect 'Summaries' for all functions,
-- optionally given the set of externally callable functions (for bounding
-- client callbacks) and the map of functions returning a parameter's object.
summarise :: Env -> Maybe (Set Text) -> Map Text ParamPlace -> [C.Node (Lexeme Text)] -> Summaries
summarise env outside returned nodes =
    let fns = concatMap (functionsOf env) nodes
        handlers = handlersOf env (Same.sfBacks (Same.sameFacts env returned nodes)) nodes
        byName = Map.fromList [ (Same.fnName fn, fn) | fn <- Same.functions env nodes ]
        defined = Set.fromList (map fnName fns)
        targets = functionTargets env nodes
        declared = Set.fromList [ f | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ f) _))) <- concatMap subnodes nodes ]
        addressed = Set.fromList
            [ (ctName (resolveType env t), f)
            | fn <- fns
            , Fix (UnaryExpr C.UopAddress x) <- subnodes (fnBody fn)
            , (b, f, through) <- fieldOf (stripped x)
            , Just t0 <- [typeOfExpr env (fnTypes fn) b]
            , let t = if through then elementOf (resolveType env t0) else t0
            ]
        arrays = Set.fromList [ (st, f) | (st, fields) <- Map.toList (envStructs env), (f, ft) <- Map.toList fields, not (null (ctDims ft)) ]
        start = Summaries
            { smEnv = env
            , smFunctions = Map.fromList [ (f, mempty) | f <- Set.toList defined ]
            , smTargets = targets
            , smMacros = macros nodes
            , smAddressable = addressed <> arrays
            , smUnseen = declared `Set.difference` defined
            , smBytes = Map.fromList [ (f, Set.empty) | f <- Set.toList defined ]
            , smKeptWritten = False
            , smRaw = Set.empty
            , smReleases = releases env targets fns
            , smClient = client
            , smHandlers = handlers
            , smOwned = byName
            , smCopied = Set.empty
            , smCallbacks = Set.fromList (map snd (Map.keys (hdCallbacks handlers)))
            , smShared = Set.fromList
                [ o
                | os <- Map.elems (Map.fromListWith (++) [ (st, [o]) | (o, st) <- Map.toList (hdOwners handlers) ])
                , length os > 1
                , o <- os
                ]
            }
        statics = Set.fromList [ name | Fix (FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap subnodes nodes ]
        client = (\out -> Map.fromList
            [ (fnName fn, [ pointsTo <$> Map.lookup p (fnTypes fn) | p <- fnParams fn ])
            | fn <- fns, Set.member (fnName fn) out, Set.notMember (fnName fn) statics, Set.notMember (fnName fn) forbidden ]) <$> outside
        -- Functions forbidden inside callbacks, plus their transitive callers.
        forbidden = calling (Set.fromList notFromCallbacks)
        calling set =
            let set' = set <> Map.keysSet (Map.filter (not . Set.disjoint set) callsOf)
            in if set' == set then set else calling set'
        callsOf = Map.fromListWith (<>) [ (fnName fn, Set.fromList [ g | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- subnodes (fnBody fn) ]) | fn <- fns ]
        pointsTo t = typeKey env (elementOf (resolveType env t))
        -- Identify functions to clone and summarise per owning struct field.
        owned = ownedCopies start fns
        withCopies = start
            { smFunctions = smFunctions start <> Map.fromList [ (ownedName (fnName fn) o ks, mempty) | (fn, o, ks) <- owned ]
            , smCopied = Set.fromList [ fnName fn | (fn, _, _) <- owned ]
            }
        prepared = [ (fn, prepare withCopies Nothing fn) | fn <- fns ]
            ++ [ (fn { fnName = ownedName (fnName fn) o ks }, prepare withCopies (Just (o, ks)) fn) | (fn, o, ks) <- owned ]
        stored = go (64 :: Int) prepared withCopies
        preparedBytes = [ (fn, prepareBytes start fn) | fn <- fns ]
        -- First compute byte-writing parameters assuming void* storage is not
        -- written through; only include kept void* escapes if a callback or
        -- direct read-back actually writes bytes through one.
        withoutKept = bytesRound (64 :: Int) [ (fnName fn, (own, calls, ps)) | (fn, (own, _, calls, ps)) <- preparedBytes ] stored
        keptGiven = Set.fromList
            [ (ctName (resolveType env t), j)
            | fn <- fns
            , Fix (FunctionCall f args) <- subnodes (fnBody fn)
            , case f of
                Fix (VarExpr (L _ _ g)) -> Map.member g (fnTypes fn)
                Fix LiteralExpr{}       -> False
                _                       -> True
            , Just t <- [typeOfExpr env (fnTypes fn) f]
            , (j, arg) <- zip [0 ..] args
            , isKept (fnTypes fn) (stripped arg)
            ]
        isKept types x = isVoidPointer types x && case unFix x of
            PointerAccess{}   -> True
            MemberAccess{}    -> True
            VarExpr (L _ _ v) -> isGlobal env types v
            _                 -> False
        isVoidPointer types x = case resolveType env <$> typeOfExpr env types x of
            Just t  -> ctName t == "void" && ctPointers t == 1 && null (ctDims t)
            Nothing -> False
        callbacksWrite = or
            [ Set.member j (Map.findWithDefault Set.empty g withoutKept)
            | (name, j) <- Set.toList keptGiven
            , g <- Map.findWithDefault [] name targets ]
            || any (Set.member keptParam) (Map.elems withoutKept)
        bytes
            | callbacksWrite = bytesRound (64 :: Int) [ (fnName fn, (own <> kept, calls, ps)) | (fn, (own, kept, calls, ps)) <- preparedBytes ] stored
            | otherwise = withoutKept
        withBytes = stored { smBytes = bytes, smKeptWritten = callbacksWrite }
    in withBytes { smRaw = rawTypes withBytes fns }
  where
    -- Iterate byte-write summaries to a fixpoint; any non-converging function
    -- conservatively writes through all its pointer parameters.
    bytesRound n prepared sm =
        let next = Map.fromListWith Set.union
                [ (name, own <> Set.fromList [ k | (k, check) <- calls, check sm ]) | (name, (own, calls, _)) <- prepared ]
            everyPointer = Map.fromListWith Set.union [ (name, ps) | (name, (_, _, ps)) <- prepared ]
        in if next == smBytes sm then next
           else if n <= 1 then Map.mapWithKey (\f ks -> if Map.lookup f (smBytes sm) == Just ks then ks else Map.findWithDefault ks f everyPointer) next
           else bytesRound (n - 1) prepared sm { smBytes = next }
    -- Iterate write-effect summaries to a fixpoint; any non-converging
    -- function conservatively maps to Anything.
    go n prepared sm =
        let next = Map.fromListWith (<>) [ (fnName fn, own <> foldMap (\call -> call sm) calls) | (fn, (own, calls)) <- prepared ]
            sm' = sm { smFunctions = next }
        in if next == smFunctions sm then sm
           else if n <= 1 then sm' { smFunctions = Map.mapWithKey (\f e -> if Map.lookup f (smFunctions sm) == Just e then e else Anything) next }
           else go (n - 1) prepared sm'
    -- Extract base object and field name from a field address-of operand.
    fieldOf (Fix x) = case x of
        MemberAccess b (L _ _ f)  -> [(b, f, False)]
        PointerAccess b (L _ _ f) -> [(b, f, True)]
        ArrayAccess b _           -> fieldOf (stripped b)
        _                         -> []

-- | Collect a function's direct write effects and lazy call-effect thunks
-- evaluated against updated 'Summaries' on each fixpoint round. Macro calls
-- are expanded in place.
prepare :: Summaries -> Maybe (Field, Set Int) -> Function -> (Effects, [Summaries -> Effects])
prepare sm given fn = foldMap here (subnodes (fnBody fn))
  where
    env = smEnv sm
    types = fnTypes fn
    owner = ownerIn sm given fn
    here (Fix node) = case node of
        AssignExpr lhs _ _ -> (store lhs, [])
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> (store x, [])
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Just body <- expandMacro (smMacros sm) m args -> foldMap here (subnodes body)
        FunctionCall f args -> (mempty, [\sm' -> callEffectsWith owner sm' types (isGlobal env types) param f args])
        _ -> mempty
    store lhs
        | intoNew lhs = mempty
        | otherwise = maybe mempty (single sm) (storeLoc env types (isGlobal env types) param lhs)
    -- Stores into fields of freshly allocated zeroed objects cannot affect
    -- pre-existing caller memory.
    intoNew (Fix e) = case e of
        ParenExpr x                               -> intoNew x
        MemberAccess x _                          -> intoNew x
        PointerAccess (Fix (VarExpr (L _ _ v))) _ -> Set.member v new
        _                                         -> False
    -- Locals initialised from a zeroing allocator and never reassigned or
    -- address-taken.
    new = Set.fromList
        [ v
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- subnodes (fnBody fn)
        , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- [stripped rhs]
        , Set.member g (envZeroed env)
        ]
        `Set.difference` Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes (fnBody fn) ]
        `Set.difference` Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes (fnBody fn), o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]
    -- Pointer parameters never reassigned or address-taken in the function.
    unchanged = Set.fromList [ v | v <- fnParams fn, maybe False isPointerType (resolveType env <$> Map.lookup v types) ]
        `Set.difference` Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes (fnBody fn) ]
        `Set.difference` Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes (fnBody fn), o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]
    param v
        | Set.member v unchanged = elemIndex v (fnParams fn)
        | otherwise = Nothing

-- | Classify a function's pointer parameters by how raw bytes may be written
-- through them, returning
-- @(directWrites, keptVoidEscapes, callChecks, allPtrs)@:
--
-- 1. Parameters written through directly (or escaping to non-@void *@ sinks).
-- 2. Parameters stored into @void *@ locations (only byte-written if kept
--    @void *@ values are written through).
-- 3. Deferred checks for parameters passed to callees.
-- 4. All pointer parameters of the function.
--
-- Local pointer aliases derived from a parameter map back to that parameter.
prepareBytes :: Summaries -> Function -> (Set Int, Set Int, [(Int, Summaries -> Bool)], Set Int)
prepareBytes sm fn = (Set.fromList written, Set.fromList kept, calls, Set.fromList (Map.elems pointers))
  where
    env = smEnv sm
    types = fnTypes fn
    pointers = Map.fromList
        [ (v, k) | (k, v) <- zip [0 ..] (fnParams fn), maybe False isPointerType (resolveType env <$> Map.lookup v types) ]
    -- Synthetic root representing pointers read back from void* storage.
    keptRoot = "<kept>"
    index v = Set.toList (Map.findWithDefault Set.empty v aliases)
    nodes = expanded (fnBody fn)
    -- Traverse all subnodes, expanding known macro calls inline.
    expanded n = n : case unFix n of
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Just body <- expandMacro (smMacros sm) m args -> expanded body
        node -> concatMap expanded (toList node)
    -- Map each local pointer variable to the parameter indices (or keptParam)
    -- it may alias.
    aliases = grow (Map.insert keptRoot (Set.singleton keptParam) (Map.map Set.singleton pointers))
      where
        grow m =
            let m' = Map.unionWith Set.union m $ Map.fromListWith Set.union
                    [ (v, ks) | (v, e) <- givenTo, let ks = Set.fromList (concatMap (\r -> Set.toList (Map.findWithDefault Set.empty r m)) (roots e)), not (Set.null ks) ]
            in if m' == m then m else grow m'
    givenTo = [ (v, e) | Fix node <- nodes, (v, e) <- case node of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just e) -> [(v, e)]
        AssignExpr (Fix (VarExpr (L _ _ v))) _ e | own v   -> [(v, e)]
        _                                                  -> [] ]
    own v = not (isGlobal env types v) && Map.member v types
    escapes = concatMap escapeOf nodes
    -- Struct initialiser lists mapped to their field types in order.
    structInits = Map.fromList
        [ (es, map fieldType fs ++ repeat Nothing)
        | Fix (VarDeclStmt (Fix (VarDecl ty _ [])) (Just (Fix (InitialiserList es)))) <- nodes
        , let t = resolveType env (typeOfDecl ty)
        , ctPointers t == 0, null (ctDims t)
        , Just fs <- [Map.lookup (ctName t) (envFieldOrder env)]
        , let fieldType f = Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
        ]
    written = concatMap index ([ r | (False, r) <- escapes ] ++ concatMap storeOf nodes)
    kept = concatMap index [ r | (True, r) <- escapes ]
    -- Pointers escaping beyond the function's locals, tagged with whether the
    -- sink has type void*.
    escapeOf (Fix node) = case node of
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _ | own v -> []
        AssignExpr lhs _ rhs -> map ((,) (isVoidPointer lhs)) (roots rhs)
        Return (Just e) -> map ((,) returnsVoidPointer) (roots e)
        -- Struct initialisers: mark an element as kept if its field is void*.
        InitialiserList es | Just fields <- Map.lookup es structInits ->
            concat [ map ((,) (maybe False isVoidType ft)) (roots e) | (e, ft) <- zip es fields ]
        InitialiserList es -> map ((,) False) (concatMap roots es)
        _ -> []
    isVoidPointer x = maybe False isVoidType (typeOfExpr env types x)
    isVoidType t0 = let t = resolveType env t0 in ctName t == "void" && ctPointers t == 1 && null (ctDims t)
    -- True for expressions reading a potentially kept void* (field, global,
    -- or non-allocator call result).
    isKeptRead = \case
        PointerAccess{}   -> True
        MemberAccess{}    -> True
        VarExpr (L _ _ v) -> isGlobal env types v
        FunctionCall f _  -> not (isAllocator f)
        _                 -> False
    isAllocator f = case unFix f of
        VarExpr (L _ _ name) | not (Map.member name types) -> Map.member name (envAllocSizes env)
        _ -> maybe False (\t -> Map.member (ctName (resolveType env t)) (envAllocSizes env)) (typeOfExpr env types f)
    -- Returning a void* lets the caller retain it.
    returnsVoidPointer = maybe False (\sig -> let t = resolveType env (sigReturn sig) in ctName t == "void" && ctPointers t == 1)
        (Map.lookup (fnName fn) (envFunctions env))
    -- Whole-struct assignment writes typed struct fields, not raw bytes.
    storeOf (Fix node) = case node of
        AssignExpr lhs _ _ | not (isStruct lhs)         -> storedThrough lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> storedThrough x
        _                                               -> []
    isStruct x = case resolveType env <$> typeOfExpr env types x of
        Just t -> ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs env)
        Nothing -> False
    calls =
        [ (k, \sm' -> bytesThrough sm' types g args j)
        | Fix (FunctionCall g args) <- nodes
        , case g of
            Fix (LiteralExpr C.ConstId _) -> False
            _                             -> True
        , (j, arg) <- zip [0 ..] args
        , k <- concatMap index (roots arg)
        ]
    -- Underlying variable roots (or keptRoot) a pointer expression derives
    -- from.
    roots e@(Fix node)
        | Just t <- typeOfExpr env types e, not (isPointerType (resolveType env t)) = []
        | isVoidPointer e, isKeptRead node = [keptRoot]
        | otherwise = case node of
            VarExpr (L _ _ v)                        -> [v]
            ParenExpr x                              -> roots x
            CastExpr _ x                             -> roots x
            BinaryExpr a o b | o `elem` [C.BopPlus, C.BopMinus] -> roots a ++ roots b
            TernaryExpr _ a b                        -> roots a ++ roots b
            UnaryExpr C.UopAddress x                 -> addressRoots x
            _                                        -> []
    addressRoots (Fix node) = case node of
        ParenExpr x            -> addressRoots x
        ArrayAccess b _        -> roots b
        UnaryExpr C.UopDeref x -> roots x
        _                      -> []
    -- Underlying pointer roots written through via dereference or array
    -- indexing (excluding direct field accesses).
    storedThrough (Fix node) = case node of
        ParenExpr x            -> storedThrough x
        ArrayAccess b _        -> roots b
        UnaryExpr C.UopDeref x -> roots x
        _                      -> []

-- | Check whether a call may write raw bytes through argument @j@ (0-based).
bytesThrough :: Summaries -> Map Text CType -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Int -> Bool
bytesThrough sm types f args j = case f of
    Fix (VarExpr (L _ _ name))
        | not (Map.member name types), Just ks <- Map.lookup name (smBytes sm) -> Set.member j ks
        | not (Map.member name types) -> external name
    Fix (LiteralExpr C.ConstId _) -> False
    _ -> case typeOfExpr (smEnv sm) types f of
        Just t | name <- ctName (resolveType (smEnv sm) t) ->
            -- Client callbacks obeying the API (callsNothingBack) do not write
            -- bytes into toxcore-owned buffers.
            not (callsNothingBack name) && any (\g -> maybe True (Set.member j) (Map.lookup g (smBytes sm)))
                (Map.findWithDefault [] name (smTargets sm))
        Nothing -> True
  where
    external name
        | Set.member name (smUnseen sm) = True
        | Platform.writesOnlyZeros name args = False
        | Just ks <- Platform.bytesWrittenThrough name = j `elem` ks
        | otherwise = True

-- | Sentinel parameter index representing writes through a pointer read back
-- from @void *@ storage.
keptParam :: Int
keptParam = -1

-- | Struct types whose instances may be overwritten via raw byte writes.
rawStructs :: Summaries -> Set Text
rawStructs sm = Set.fromList [ st | (st, 0) <- Set.toList (smRaw sm), Map.member st (envStructs (smEnv sm)) ]

-- | Compute the set of types whose objects may be overwritten via raw byte
-- writes: pointees whose pointers are converted to a different pointer type
-- at a byte-writing call site or in a cast/assignment/initialiser (converting
-- to @void *@ counts only when 'smKeptWritten' is true), types cast from byte
-- pointers, and all structs transitively embedded by value inside them.
rawTypes :: Summaries -> [Function] -> Set TypeKey
rawTypes sm fns = grow (Set.fromList (concatMap own fns))
  where
    env = smEnv sm
    grow set =
        let set' = set <> Set.fromList
                [ (ctName u, 0)
                | (st, 0) <- Set.toList set
                , ft <- maybe [] Map.elems (Map.lookup st (envStructs env))
                , let u = resolveType env ft
                , ctPointers u == 0
                , Map.member (ctName u) (envStructs env) ]
        in if set' == set then set else grow set'
    own fn = go (fnBody fn)
      where
        types = fnTypes fn
        go (Fix node) = case node of
            FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
                | Just body <- expandMacro (smMacros sm) m args -> go body
            FunctionCall f args -> concat (zipWith (argument f args) [0 ..] args) ++ concatMap (go . inside) args ++ go f
            CastExpr ty x -> converted (typeOfDecl ty) x ++ go x
            VarDeclStmt (Fix (VarDecl ty _ [])) (Just e) -> converted (typeOfDecl ty) e ++ go e
            AssignExpr lhs C.AopEq rhs -> maybe [] (`converted` rhs) (typeOfExpr env types lhs) ++ go lhs ++ go rhs
            _ -> concatMap go (toList node)
        -- Check whether an argument undergoes a pointer-type conversion at a
        -- byte-writing parameter (variadic args excluded; unknown prototypes
        -- assumed converted).
        argument f args j a = case pointee =<< typeOfExpr env types (inside a) of
            Just k | isConverted, bytesThrough sm types f args j -> [k]
              where
                isConverted = case signatureOf f of
                    Just sig -> case drop j (sigParams sig) of
                        Just pt : _ -> maybe True (not . samePointer (paramType pt)) (typeOfExpr env types (inside a))
                        _           -> False
                    Nothing -> True
            _ -> []
        signatureOf f = case unFix f of
            VarExpr (L _ _ name) | Just sig <- Map.lookup name (envFunctions env) -> Just sig
            _ -> typeOfExpr env types f >>= \t -> Map.lookup (ctName (resolveType env t)) (envFunctions env)
        converted to x = case typeOfExpr env types (inside x) of
            Just from
                | Just k <- pointee from, not (samePointer to from), not (isVoid to) || smKeptWritten sm -> [k]
                | Just k <- pointee to, isBytes from -> [k]
            _ -> []
    inside x@(Fix node) = case node of
        ParenExpr y  -> inside y
        CastExpr _ y -> inside y
        _            -> x
    -- Pointee (or array element) TypeKey, excluding void and byte pointers.
    pointee t0 =
        let t = resolveType env t0
        in if not (isPointerType t) then Nothing
           else case typeKey env (elementOf t) of
               k | k `elem` [("void", 0), ("byte", 0)] -> Nothing
                 | otherwise -> Just k
    isBytes t0 = let t = resolveType env t0 in isPointerType t && typeKey env (elementOf t) == ("byte", 0)
    isVoid t0 = let t = resolveType env t0 in ctName t == "void" && ctPointers t == 1 && null (ctDims t)
    samePointer a b = typeKey env a == typeKey env b && length (ctDims (resolveType env a)) == length (ctDims (resolveType env b))

-- | Check whether a variable resolves to a global (unshadowed by a local of a
-- different type).
isGlobal :: Env -> Map Text CType -> Text -> Bool
isGlobal env types v = Map.member v (envGlobals env) && Map.lookup v types == Map.lookup v (envGlobals env)

-- | Canonical function signature key for matching function-pointer types:
-- return and parameter types without names or nullability/owner/bitwise/force
-- qualifiers. Array parameters decay to pointers, and typedefs of integer
-- types resolve to their underlying integer type.
protoType :: Env -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> (Text, [Text])
protoType env ret params = (written ret, mapMaybe param params)
  where
    param (Fix p) = case p of
        VarDecl ty _ dims -> Just (written ty <> T.replicate (length dims) "*")
        NonNullParam d    -> param d
        NullableParam d   -> param d
        Commented _ d     -> param d
        Ellipsis          -> Just "..."
        _                 -> Nothing
    written (Fix t) = case t of
        TyConst x               -> "(const " <> written x <> ")"
        TyPointer x             -> written x <> "*"
        TyNonnull x             -> written x
        TyNullable x            -> written x
        TyOwner x               -> written x
        TyBitwise x             -> written x
        TyForce x               -> written x
        TyStruct (L _ _ n)      -> "struct " <> n
        TyUnion (L _ _ n)       -> "union " <> n
        TyStd (L _ _ n)         -> n
        TyUserDefined (L _ _ n)
            | ct@(CType m 0 []) <- resolveType env (CType n 0 []), isJust (integerType env ct) -> m
            | otherwise -> n
        TyFunc (L _ _ n)        -> n
        _                       -> "?"

-- | Return the 'LBuffer' location if an expression points into an owned
-- buffer field ('envOwnedFields'), allowing pointer arithmetic (@+@/@-@)
-- and parentheses but not pointer casts.
ownedBuffer :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe Loc
ownedBuffer env types e@(Fix node) = case node of
    ParenExpr x -> ownedBuffer env types x
    BinaryExpr x op _ | op `elem` [C.BopPlus, C.BopMinus] -> ownedBuffer env types x
    PointerAccess b (L _ _ f) -> owned f . elementOf . resolveType env =<< typeOfExpr env types b
    MemberAccess b (L _ _ f) -> owned f . resolveType env =<< typeOfExpr env types b
    _ -> Nothing
  where
    owned f st
        | Set.member (ctName st, f) (envOwnedFields env) = LBuffer (ctName st) f . typeKey env . elementOf . resolveType env <$> typeOfExpr env types e
        | otherwise = Nothing

-- | Strip casts, parentheses, and pointer arithmetic (@+@/@-@) to recover the
-- base pointer expression pointing into the same object.
movedFrom :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
movedFrom e = case unFix (stripped e) of
    BinaryExpr x op _ | op `elem` [C.BopPlus, C.BopMinus] -> movedFrom x
    _                                                     -> stripped e

-- | Return the variable name if an argument is (or points into) a
-- non-escaping local array. The @reached@ predicate identifies variables
-- accessible outside the function.
ownArrayIn :: Env -> Map Text CType -> (Text -> Bool) -> C.Node (Lexeme Text) -> Maybe Text
ownArrayIn env types reached a = case unFix (stripped a) of
    VarExpr (L _ _ v) | isArray v, not (reached v) -> Just v
    BinaryExpr x op _ | op `elem` [C.BopPlus, C.BopMinus] -> ownArrayIn env types reached x
    UnaryExpr C.UopAddress x
        | Just (Path v (Index{} : _)) <- pathOf x, isArray v, not (reached v) -> Just v
    _ -> Nothing
  where
    isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)

-- | Determine the abstract 'Loc' modified by a store to an lvalue expression,
-- or 'Nothing' for a non-escaping local variable or unrecognised lvalue.
-- @reached@ identifies variables accessible outside the function; @param@
-- maps unmodified pointer parameters to their 0-based indices.
storeLoc :: Env -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> Maybe Loc
storeLoc env types reached param e@(Fix node) = case node of
    ParenExpr x -> storeLoc env types reached param x
    VarExpr (L _ _ v)
        | reached v -> LVar v . typeKey env <$> Map.lookup v types
        | otherwise -> Nothing
    MemberAccess b (L _ _ f) -> field f <$> typeOfExpr env types b <*> typeOfExpr env types e
    PointerAccess b (L _ _ f) -> field f . elementOf . resolveType env <$> typeOfExpr env types b <*> typeOfExpr env types e
    UnaryExpr C.UopDeref b -> through b
    ArrayAccess b _
        | isArray b -> storeLoc env types reached param b
        | otherwise -> through b
    _ -> Nothing
  where
    field f s t = LField (ctName (resolveType env s)) f (typeKey env t)
    isArray b = maybe False (not . null . ctDims) (resolveType env <$> typeOfExpr env types b)
    through b = case movedFrom b of
        Fix (VarExpr (L _ _ v)) | Just k <- param v -> Just (LParam k)
        _ | Just l <- ownedBuffer env types b -> Just l
        _ -> LObject . typeKey env . elementOf . resolveType env <$> typeOfExpr env types b

-- | Compute the write 'Effects' of storing to an lvalue expression, returning
-- 'Nothing' for a non-escaping local variable or an unrecognised lvalue.
storeAt :: Summaries -> Map Text CType -> (Text -> Bool) -> C.Node (Lexeme Text) -> Maybe Effects
storeAt sm types reached = fmap (single sm) . storeLoc (smEnv sm) types reached (const Nothing)

-- | Compute the memory locations a 'Path' depends on (its footprint); a store
-- to any of them may change the path's value. Includes the root variable (if
-- escaped, or 'LOwn' when indexing a non-escaping local array), every field
-- and dereferenced object along the path, and the footprints of any index
-- expressions. When a path ends at an array itself (without indexing into it),
-- the array adds no location since its base address cannot be overwritten by
-- element stores. An unresolved type along the path yields 'LSomewhere'.
footprint :: Env -> Map Text CType -> (Text -> Bool) -> Path -> [Loc]
footprint env types reached (Path root steps) = rootLocs ++ go Nothing rootType steps
    -- Also include footprints of dynamic index expressions: modifying an index
    -- changes which element is addressed.
    ++ concat [ footprint env types reached q | IndexAt q <- steps ]
  where
    rootType = Map.lookup root types
    rootLocs
        | null steps && maybe False isArray rootType = []
        | not (reached root) = [ LOwn root | maybe False isArray rootType ]
        | otherwise = maybe [LSomewhere] (\t -> [LVar root (typeKey env t)]) rootType
    isArray = not . null . ctDims . resolveType env
    -- Walk path steps, carrying the owning (struct, field) when stepping
    -- through an owned buffer field.
    go _ _ [] = []
    go _ Nothing _ = [LSomewhere]
    go owner (Just t0) (step : rest) =
        let t = resolveType env t0
        in case step of
            Field f -> case Map.lookup (ctName t) (envStructs env) >>= Map.lookup f of
                Just ft
                    | null rest && isArray ft -> []
                    | otherwise -> LField (ctName t) f (typeKey env ft) : go (owned (ctName t) f) (Just ft) rest
                Nothing -> [LSomewhere]
            _ | isIndex step, not (null (ctDims t)) -> go Nothing (Just t { ctDims = drop 1 (ctDims t) }) rest
            _ -> let e = elementOf t in maybe (LObject (typeKey env e)) (\(s, f) -> LBuffer s f (typeKey env e)) owner : go Nothing (Just e) rest
    owned s f = if Set.member (s, f) (envOwnedFields env) then Just (s, f) else Nothing
    isIndex = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Strip one array dimension, or one pointer indirection if there are no
-- array dimensions.
elementOf :: CType -> CType
elementOf t = case ctDims t of
    _ : ds -> t { ctDims = ds }
    []     -> t { ctPointers = max 0 (ctPointers t - 1) }

-- | Compute the write 'Effects' of a call, instantiating the callee's
-- parameter writes to the call's arguments. @reached@ identifies variables
-- accessible outside the caller; @param@ maps unmodified caller pointer
-- parameters to their 0-based indices.
callEffects :: Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Effects
callEffects sm types = callEffectsWith (ownerOf (smEnv sm) (smHandlers sm) Nothing (Same.Fn "" False [] types (Fix (Group [])) Set.empty)) sm types

-- | Like 'callEffects', parameterised by an ownership resolver for
-- expressions in the caller. Uses owner-specialised callee summaries when
-- available and narrows calls through callback fields to handlers registered
-- for the receiver's owner.
callEffectsWith :: (C.Node (Lexeme Text) -> Maybe Field) -> Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Effects
callEffectsWith owner sm types reached param f args = case f of
    Fix (VarExpr (L _ _ name))
        | not (Map.member name types), Just e <- Map.lookup (calledAs sm owner name args) (smFunctions sm) -> given e
        | not (Map.member name types) -> external name
    Fix (LiteralExpr C.ConstId (L _ _ name))
        | Just body <- expandMacro (smMacros sm) name args ->
            foldMap here (subnodes body)
        | otherwise -> mempty
    _ -> throughPointer
  where
    env = smEnv sm
    here (Fix node) = case node of
        AssignExpr lhs _ _ -> stored lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> stored x
        FunctionCall g as -> callEffectsWith owner sm types reached param g as
        _ -> mempty
    stored x = maybe mempty (single sm) (storeLoc env types reached param x)
    -- Instantiate callee writes through pointer parameters to call arguments.
    given = \case
        Anything -> Anything
        AnythingBut a -> AnythingBut a
        Only st -> Only st { stParams = Set.empty } <> foldMap through (Set.toList (stParams st))
    through k = case drop k args of
        arg : _ -> pointee arg
        []      -> Anything
    -- Abstract location written through a pointer argument: a non-escaping
    -- local array, an owned buffer, an address-of target, an array field/var
    -- (reported as the field/var itself), a caller parameter, or an object of
    -- the pointee type. String literals are read-only and never written to.
    pointee arg | Fix (LiteralExpr C.String _) <- stripped arg = mempty
    pointee arg | Just v <- ownArrayIn env types reached arg = single sm (LOwn v)
    pointee arg | Just l <- ownedBuffer env types arg = single sm l
    pointee arg = case stripped arg of
        Fix (UnaryExpr C.UopAddress x) -> stored x
        x@(Fix MemberAccess{}) | fieldArray x -> stored x
        x@(Fix PointerAccess{}) | fieldArray x -> stored x
        Fix (VarExpr (L _ _ v))
            | Just k <- param v -> single sm (LParam k)
            | isArray v -> stored (stripped arg)
        _ | Fix (VarExpr (L _ _ v)) <- movedFrom arg, Just k <- param v -> single sm (LParam k)
        _ -> case resolveType env <$> typeOfExpr env types arg of
            Just t | isPointerType t ->
                let t' = elementOf t
                in single sm (LObject (typeKey env t'))
            _ -> mempty
    isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)
    fieldArray x = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types x)
    -- External library functions store only through their pointer arguments
    -- (or the known subset in Platform.bytesWrittenThrough) and may invoke
    -- any function-pointer arguments.
    external name
        | Platform.storesNothing name = mempty
        | Set.member name (smUnseen sm) = Anything
        | Just ks <- Platform.bytesWrittenThrough name = foldMap argument [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
        | otherwise = foldMap argument args
    argument a = case stripped a of
        Fix (VarExpr (L _ _ g)) | not (Map.member g types), Just e <- Map.lookup g (smFunctions sm) -> e
        _ -> pointee a
    throughPointer = case typeOfExpr env types f of
        Just t | name <- ctName (resolveType env t) ->
            if callsNothingBack name then mempty
            else case handlersAt sm owner types f of
              Just handlers -> foldMap called handlers
              Nothing -> case Map.findWithDefault [] name (smTargets sm) of
                [] | Just a <- callbackSpares name -> maybe (AnythingBut a) (spare a . client) (smClient sm)
                []      -> maybe Anything client (smClient sm)
                targets -> foldMap called targets
        Nothing -> Anything
    called g = given (fromMaybe Anything (Map.lookup (calledAs sm owner g args) (smFunctions sm)))
    -- Client callbacks may write through their pointer arguments and invoke
    -- any permitted public API function with arbitrary pointer arguments.
    client fns = foldMap argument args <> foldMap (uncurry calledBy) (Map.toList fns)
    calledBy g ps = case Map.findWithDefault Anything g (smFunctions sm) of
        Only st -> Only st { stParams = Set.empty } <> foldMap (\k -> maybe Anything (single sm . LObject) (join (listToMaybe (drop k ps)))) (Set.toList (stParams st))
        e -> e

-- | Find pointer parameter indices (0-based) that each function only passes to
-- deallocation/release sinks without reading or writing their pointees,
-- seeded from 'Platform.onlyReleases'. A parameter qualifies if it is never
-- reassigned and is used only as a release-position argument or in
-- null/equality checks (@==@, @!=@, @!p@, @if (p)@). An indirect call
-- qualifies only if it has known targets and all of them release that
-- parameter. Iterated to a fixpoint.
releases :: Env -> Map Text [Text] -> [Function] -> Map Text (Set Int)
releases env targets fns = go (64 :: Int) Map.empty
  where
    go n known
        | n <= 0 || next == known = known
        | otherwise = go (n - 1) next
      where
        next = Map.filter (not . Set.null) $ Map.fromList
            [ (fnName fn, Set.fromList [ k | (k, p) <- zip [0 ..] (fnParams fn), onlyGivenBack known fn p ])
            | fn <- fns ]
    onlyGivenBack known fn p = Set.notMember p (assignedIn (fnBody fn)) && ok (fnBody fn)
      where
        isP x = case stripped x of
            Fix (VarExpr (L _ _ v)) -> v == p
            _                       -> False
        ok (Fix node) = case node of
            VarExpr (L _ _ v) -> v /= p
            FunctionCall f args -> ok f && and [ isP a && givenBackWith env targets known (fnTypes fn) f k || ok a | (k, a) <- zip [0 ..] args ]
            BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe], isP a || isP b -> all (\x -> isP x || ok x) [a, b]
            UnaryExpr C.UopNot x | isP x -> True
            IfStmt c t e | isP c -> ok t && all ok e
            _ -> all ok (toList node)
    assignedIn body = Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes body ]

-- | Check whether a call only releases argument @k@ (0-based) without reading
-- or writing its pointee ('releases').
releasedAt :: Summaries -> Map Text CType -> C.Node (Lexeme Text) -> Int -> Bool
releasedAt sm = givenBackWith (smEnv sm) (smTargets sm) (smReleases sm)

givenBackWith :: Env -> Map Text [Text] -> Map Text (Set Int) -> Map Text CType -> C.Node (Lexeme Text) -> Int -> Bool
givenBackWith env targets known types f k = case f of
    Fix (VarExpr (L _ _ g))
        | not (Map.member g types) -> Platform.onlyReleases g k || maybe False (Set.member k) (Map.lookup g known)
    _ -> case ctName . resolveType env <$> typeOfExpr env types f of
        Just name | gs@(_ : _) <- Map.findWithDefault [] name targets -> all (\g -> maybe False (Set.member k) (Map.lookup g known)) gs
        _ -> False

-- | Return the candidate target functions for a function-pointer typedef.
targetsOf :: Summaries -> Text -> [Text]
targetsOf sm name = Map.findWithDefault [] name (smTargets sm)

-- | Check for a client callback typedef forbidden by the API from calling
-- back into toxcore, so it cannot modify toxcore state. The log callback
-- (named @tox_log_cb@ prior to 0.3.0) is such a callback because it may be
-- invoked mid-operation from any function.
callsNothingBack :: Text -> Bool
callsNothingBack = (`elem` ["tox_options_log_cb", "tox_log_cb"])

-- | Public functions forbidden to be called from client callbacks (running
-- the event loop or destroying the instance).
notFromCallbacks :: [Text]
notFromCallbacks = ["tox_iterate", "tox_iterate_with_options", "tox_events_iterate", "ev_run", "tox_kill"]

-- | Struct types that a client callback is guaranteed by the API not to
-- modify: dispatch callbacks (@tox_dispatch_*_cb@) modify neither the event
-- container (@Tox_Events@) nor individual events (@Tox_Event@) being
-- dispatched (@tox_dispatch_invoke@).
callbackSpares :: Text -> Maybe (Set Text)
callbackSpares name
    | "tox_dispatch_" `T.isPrefixOf` name, "_cb" `T.isSuffixOf` name = Just (Set.fromList ["Tox_Events", "Tox_Event"])
    | otherwise = Nothing

------------------------------------------------------------------------------
-- Owners
------------------------------------------------------------------------------

-- | Synthetic summary key for a function specialised to an owner field
-- @(struct, field)@ on the given 0-based parameter positions.
ownedName :: Text -> Field -> Set Int -> Text
ownedName name (st, f) ks = name <> "@" <> st <> "." <> f <> "#" <> T.intercalate "," (map (T.pack . show) (Set.toList ks))

-- | Resolve the owning struct field of an expression inside a function,
-- optionally specialised to a known owner for a set of parameter positions.
ownerIn :: Summaries -> Maybe (Field, Set Int) -> Function -> C.Node (Lexeme Text) -> Maybe Field
ownerIn sm given fn = case Map.lookup (fnName fn) (smOwned sm) of
    Just fn' -> ownerOf (smEnv sm) (smHandlers sm) given fn'
    Nothing  -> const Nothing

-- | Find the shared owner field ('smShared') carried by a call's arguments
-- and the 0-based positions of those arguments. Returns 'Nothing' if no
-- argument has a shared owner or if arguments belong to different owners.
ownedArgs :: Summaries -> (C.Node (Lexeme Text) -> Maybe Field) -> [C.Node (Lexeme Text)] -> Maybe (Field, Set Int)
ownedArgs sm owner args = case [ (o, k) | (k, a) <- zip [0 ..] args, Just o <- [owner a], Set.member o (smShared sm) ] of
    given@((o, _) : _) | all ((== o) . fst) given -> Just (o, Set.fromList (map snd given))
    _ -> Nothing

-- | Return the summary key (owner-specialised if available, otherwise the
-- base name) under which a callee is looked up for a given argument list.
calledAs :: Summaries -> (C.Node (Lexeme Text) -> Maybe Field) -> Text -> [C.Node (Lexeme Text)] -> Text
calledAs sm owner name args
    | Set.notMember name (smCopied sm) = name
    | otherwise = case ownedArgs sm owner args of
        Just (o, ks) | let name' = ownedName name o ks, Map.member name' (smFunctions sm) -> name'
        _ -> name

-- | Resolve the callback handlers reachable via a callback field access on an
-- owned object. Returns 'Nothing' unless the field has owner-keyed handlers
-- and the receiver's owner is known.
handlersAt :: Summaries -> (C.Node (Lexeme Text) -> Maybe Field) -> Map Text CType -> C.Node (Lexeme Text) -> Maybe [Text]
handlersAt sm owner types f = case stripped f of
    Fix (PointerAccess x (L _ _ name)) | Set.member name (smCallbacks sm) -> do
        field <- Same.fieldOf (smEnv sm) types (stripped f)
        byOwner <- Map.lookup field (hdCallbacks (smHandlers sm))
        o <- owner x
        Just (Set.toList (Map.findWithDefault Set.empty o byOwner))
    _ -> Nothing

-- | Discover @(function, ownerField, paramPositions)@ specialisations to
-- summarise by transitively following direct and indirect calls that pass
-- objects with a shared owner. Caps the total number of specialisations at
-- @4 * length fns@ (falling back to the generic summary for remaining calls).
ownedCopies :: Summaries -> [Function] -> [(Function, Field, Set Int)]
ownedCopies sm fns = [ (fn, o, ks) | (name, o, ks) <- Set.toList found, Just fn <- [Map.lookup name byName] ]
  where
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    found = grow Set.empty (Set.fromList (concatMap (callsIn Nothing) fns))
    grow seen new
        | Set.null new || Set.size seen > 4 * length fns = seen
        | otherwise =
            let seen' = seen <> new
                next = Set.fromList (concat [ callsIn (Just (o, ks)) fn | (name, o, ks) <- Set.toList new, Just fn <- [Map.lookup name byName] ])
            in grow seen' (next `Set.difference` seen')
    callsIn given fn =
        [ (g, o, ks)
        | Fix (FunctionCall f args) <- subnodes (fnBody fn)
        , let owner = ownerIn sm given fn
        , Just (o, ks) <- [ownedArgs sm owner args]
        , g <- callees owner (fnTypes fn) f
        , Map.member g byName
        ]
    callees owner types f = case f of
        Fix (VarExpr (L _ _ name)) | not (Map.member name types) -> [name]
        _ -> case handlersAt sm owner types f of
            Just handlers -> handlers
            Nothing -> maybe [] (\t -> Map.findWithDefault [] (ctName (resolveType (smEnv sm) t)) (smTargets sm)) (typeOfExpr (smEnv sm) types f)

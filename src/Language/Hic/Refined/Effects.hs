{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Interprocedural write-effect analysis. Compute the memory locations a
-- function may modify so downstream analyses can preserve facts across
-- unaffected calls.
--
-- A write target is a struct field, a pointer-accessed object, an owned heap
-- buffer ('envOwnedFields'), an escaped variable, a local array or a pointer
-- parameter dereference (instantiated to the call argument). A typed pointer
-- may alias any object or escaped variable of the same type. It aliases a
-- struct field only when the program references that field by address or the
-- field is an array. We compute function summaries as a fixpoint over the call
-- graph.
--
-- We model external and indirect calls as follows. An undeclared library or OS
-- function stores only through pointer arguments and invokes any
-- function-pointer arguments. A function declared in the program but undefined
-- in the analysed files ('smUnseen') may modify anything. An indirect call
-- targets program functions assigned to that function-pointer type (or
-- owner-specific handlers where known). If none exist, we treat it as a client
-- callback that may invoke the public API, except for callbacks listed in
-- 'callsNothingBack'.
module Language.Hic.Refined.Effects
    ( Loc (..)
    , Effects (..)
    , Summaries
    , summarise
    , summariseWith
    , expandIn
    , scopeMacros
    , mayChange
    , typeKey
    , storeAt
    , footprint
    , callEffects
    , targetsOf
    , functionTargets
    , slotFlows
    , bytesThrough
    , rawStructs
    , publicStructs
    , IndirectTargets (..)
    , indirectTargets
    , releasedAt
    ) where

import           Control.Applicative                     ((<|>))
import           Control.Monad                           (join)
import qualified Control.Monad.State.Strict              as State
import           Data.Fix                                (Fix (..), unFix)
import           Data.Foldable                           (toList)
import           Data.List                               (elemIndex, isSuffixOf,
                                                          mapAccumL)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe,
                                                          listToMaybe, mapMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import qualified Data.Text                               as T
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Core.AstUtils              (unwrapParam)
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          Param (..),
                                                          ParamPlace,
                                                          Signature (..),
                                                          declSubnodes,
                                                          declType,
                                                          functionDefns,
                                                          isNullptr,
                                                          isPointerType,
                                                          resolveType, stripped,
                                                          structsAround,
                                                          subnodes, topSubnodes,
                                                          typeOfDecl,
                                                          typeOfExpr, typesIn,
                                                          unaryFields)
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

-- | Abstract memory location that a store may modify or a path may read.
data Loc
    = LField Text Text TypeKey
      -- ^ Struct field: struct name, field name, and field type.
    | LObject TypeKey
      -- ^ Heap or pointed-to object accessed through a pointer of this type.
    | LVar Text TypeKey
      -- ^ Escaped variable (global, address-taken local or array) paired with
      -- the variable type.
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
    = Anything (Set Text) (Set Text)
      -- ^ Arbitrary writes except to objects, fields, and owned buffers of the
      -- structs in the first set, plus writes to any non-escaping local arrays
      -- ('LOwn') in the second set.
    | Only Stores
    deriving (Show, Eq)

-- | Arbitrary writes to all non-local memory (no structs spared, no local
-- arrays directly touched).
anything :: Effects
anything = Anything Set.empty Set.empty

-- | Concrete write-effect sets indexed for footprint matching.
data Stores = Stores
    { stFields      :: Set (Text, Text)
      -- ^ Written struct fields, keyed by @(struct, field)@.
    , stObjects     :: Set TypeKey
      -- ^ Pointee types written through pointers.
    , stVars        :: Set Text
      -- ^ Escaped variables and non-escaping local arrays written to.
    , stTypes       :: Set TypeKey
      -- ^ Store types of written addressable fields and escaped variables that
      -- a matching pointer may alias.
    , stParams      :: Set Int
      -- ^ 0-based indices of pointer parameters written through.
    , stBuffers     :: Set (Text, Text, TypeKey)
      -- ^ Owned buffer fields ('envOwnedFields') written through: struct name,
      -- field name, and element type.
    , stBufferTypes :: Set TypeKey
      -- ^ Element types present in 'stBuffers', cached for O(log n) lookup in
      -- 'mayChange'.
    , stBytes       :: !Bool
      -- ^ Cached check for @("void", 0)@ or @("byte", 0)@ in 'stObjects'.
    , stEmpty       :: !Bool
      -- ^ Cached check that all concrete store sets are empty.
    }
    deriving (Show, Eq)

instance Semigroup Effects where
    Only a <> Only b
        | stEmpty a = Only b
        | stEmpty b = Only a
        | otherwise = Only (Stores (u stFields) (u stObjects) (u stVars) (u stTypes) (u stParams) (u stBuffers) (u stBufferTypes) (stBytes a || stBytes b) False)
      where
        u :: Ord x => (Stores -> Set x) -> Set x
        u field =
            let sa = field a
                sb = field b
            in if Set.null sa then sb else if Set.null sb then sa else Set.union sa sb
    Anything a oa <> Anything b ob = Anything (Set.intersection a b) (Set.union oa ob)
    Anything a oa <> Only st
        | stEmpty st = Anything a oa
        | otherwise  = Anything (spared a st) (if Set.null (stVars st) then oa else Set.union oa (stVars st))
    Only st <> Anything a oa
        | stEmpty st = Anything a oa
        | otherwise  = Anything (spared a st) (if Set.null (stVars st) then oa else Set.union oa (stVars st))

-- | Clear parameter-write indices from 'Stores', keeping 'stEmpty' consistent.
clearParams :: Stores -> Stores
clearParams st
    | Set.null (stParams st) = st
    | otherwise = st
        { stParams = Set.empty
        , stEmpty = Set.null (stFields st) && Set.null (stObjects st) && Set.null (stVars st)
            && Set.null (stTypes st) && Set.null (stBuffers st)
        }

-- | Exclude writes to objects, fields, and owned buffers of the given structs.
spare :: Set Text -> Effects -> Effects
spare a = \case
    Anything b own -> Anything (a <> b) own
    Only st
        | Set.null a || stEmpty st -> Only st
        | otherwise ->
            let fs = Set.filter ((`Set.notMember` a) . fst) (stFields st)
                os = Set.filter kept (stObjects st)
                ts = Set.filter kept (stTypes st)
                bs = Set.filter (\(s, _, _) -> Set.notMember s a) (stBuffers st)
                bts = if Set.size bs == Set.size (stBuffers st) then stBufferTypes st else Set.map (\(_, _, u) -> u) bs
                by = stBytes st && (Set.member ("void", 0) os || Set.member ("byte", 0) os)
                em = Set.null fs && Set.null os && Set.null (stVars st) && Set.null ts && Set.null (stParams st) && Set.null bs
            in Only st { stFields = fs, stObjects = os, stTypes = ts, stBuffers = bs, stBufferTypes = bts, stBytes = by, stEmpty = em }
  where
    kept (s, n) = n /= 0 || Set.notMember s a

-- | Retain only structs that the given 'Stores' cannot modify.
spared :: Set Text -> Stores -> Set Text
spared a st
    | Set.null a || stBytes st = Set.empty
    | otherwise = Set.filter untouched a
  where
    untouched s = not (hasField s)
        && Set.notMember (s, 0) (stObjects st) && Set.notMember (s, 0) (stTypes st)
        && not (hasBuffer s)
    hasField s = case Set.lookupGE (s, "") (stFields st) of
        Just (s', _) -> s' == s
        Nothing      -> False
    hasBuffer s = case Set.lookupGE (s, "", ("", minBound)) (stBuffers st) of
        Just (b, _, _) -> b == s
        Nothing        -> False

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
    , stBufferTypes = Set.empty
    , stBytes = False
    , stEmpty = True
    }

-- | Construct an 'Effects' value for a store to a single location.
single :: Summaries -> Loc -> Effects
single sm = \case
    LField st f t -> Only none { stFields = Set.singleton (st, f), stTypes = if addressable sm st f then Set.singleton t else Set.empty, stEmpty = False }
    LObject t     -> Only none { stObjects = Set.singleton t, stBytes = t == ("void", 0) || t == ("byte", 0), stEmpty = False }
    LVar v t      -> Only none { stVars = Set.singleton v, stTypes = Set.singleton t, stEmpty = False }
    LOwn v        -> Only none { stVars = Set.singleton v, stEmpty = False }
    LParam k      -> Only none { stParams = Set.singleton k, stEmpty = False }
    LBuffer st f t -> Only none { stBuffers = Set.singleton (st, f, t), stBufferTypes = Set.singleton t, stEmpty = False }
    LSomewhere    -> anything
  where
    none = noStores

-- | Check whether a pointer may alias a struct field. True if the program
-- references the field by address or the field is an array.
addressable :: Summaries -> Text -> Text -> Bool
addressable sm st f = Set.member (st, f) (smAddressable sm)

-- | Check whether write effects may modify a location, given its 'footprint'.
-- An empty footprint belongs to a non-escaping local variable (never affected
-- externally), while an 'LOwn' local array is only affected by calls passed
-- that array.
mayChange :: Summaries -> Effects -> [Loc] -> Bool
mayChange _ (Anything a own) foot = any (\case
    LOwn v           -> Set.member v own
    LField s _ _     -> Set.notMember s a
    LObject (s, 0)   -> Set.notMember s a
    LBuffer s _ _    -> Set.notMember s a
    _                -> True) foot
mayChange sm (Only st) foot
    | stEmpty st = False
    | otherwise = any hit foot
  where
    -- Untyped (void*/byte*) writes alias byte objects and any type in smRaw.
    bytes = stBytes st
    raw t = bytes && (t == ("byte", 0) || Set.member t (smRaw sm))
    hit = \case
        LField s f t -> Set.member (s, f) (stFields st) || (addressable sm s f && (Set.member t (stObjects st) || raw t)) || raw (s, 0)
        LObject t    -> Set.member t (stObjects st) || Set.member t (stTypes st) || raw t || inBuffers t
        LVar v t     -> Set.member v (stVars st) || Set.member t (stObjects st) || raw t
        LOwn v       -> Set.member v (stVars st)
        LBuffer s f t -> Set.member (s, f, t) (stBuffers st) || Set.member t (stObjects st) || raw t
        LParam _     -> False
        LSomewhere   -> True
    -- A typed (or byte/void) pointer may alias an owned buffer of matching
    -- element type.
    inBuffers t = not (Set.null (stBuffers st))
        && (t == ("byte", 0) || t == ("void", 0) || Set.member t (stBufferTypes st))

------------------------------------------------------------------------------
-- Macros
------------------------------------------------------------------------------

-- | Store function-like macro definitions: parameter names, variadic flag
-- (@...@) and body AST.
type Macros = Map Text ([Text], Bool, C.Node (Lexeme Text))

macros :: [C.Node (Lexeme Text)] -> Macros
macros nodes = Map.fromList
    [ (name, ([ p | Fix (MacroParam (L _ _ p)) <- params ], any isEllipsis params, body))
    | Fix (PreprocDefineMacro (L _ _ name) params body) <- concatMap topSubnodes nodes ]
  where
    isEllipsis (Fix Ellipsis) = True
    isEllipsis _              = False

-- | Disambiguate macros defined multiple times by assigning unique suffixed
-- names (@name#2@, @name#3@, ...). Rewrite uses in the same file to the active
-- name until @#undef@ or end of file. Every reference then maps to a single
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
-- into the macro body.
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
    { smEnv          :: Env
    , smFunctions    :: Map Text Effects
    , smTargets      :: Map Text [Text]
      -- ^ Candidate target functions for each function-pointer typedef.
    , smMacros       :: Macros
    , smAddressable  :: Set (Text, Text)
      -- ^ Store addressable or array struct fields that pointers may alias as
      -- @(struct, field)@ pairs.
    , smUnseen       :: Set Text
      -- ^ Functions declared in the program but not defined in the analysed
      -- files (assumed to modify anything).
    , smBytes        :: Map Text (Set Int)
      -- ^ 0-based pointer parameter indices through which each function may
      -- write raw bytes (via non-field stores, escaping pointers, or calls
      -- that write bytes through them).
    , smWrittenSlots :: Set VoidSlot
      -- ^ @void *@ storage locations (struct fields, globals, return values,
      -- or locals) through which raw bytes may be written when read back.
    , smRaw          :: Set TypeKey
      -- ^ Store types that raw byte writes may overwrite. Includes pointer
      -- types converted at a byte-writing site or cast from byte pointers, plus
      -- embedded structs.
    , smReleases     :: Map Text (Set Int)
      -- ^ 0-based pointer parameter indices that a function only passes to
      -- release/deallocation sinks without reading or writing their pointees
      -- ('releases').
    , smClient       :: Maybe (Map Text [Maybe TypeKey])
      -- ^ Public API functions that client callbacks may invoke (when the set
      -- of externally callable functions is known), mapped to each parameter's
      -- pointee type.
    , smClientEffect :: Effects
      -- ^ Cached union of write effects across all functions in 'smClient'
      -- (or 'anything' when 'smClient' is 'Nothing').
    , smPublic       :: Maybe (Set Text)
      -- ^ Struct and union tags defined in public headers (headers declaring an
      -- externally callable function or callback typedef, plus headers they
      -- transitively include), or 'Nothing' in open-world mode.
    , smHandlers     :: Handlers
      -- ^ Callback handlers grouped by the owning struct field of their object.
    , smOwned        :: Map Text Same.Fn
      -- ^ Function table used by 'ownerOf' to resolve local variable ownership.
    , smCopied       :: Set Text
      -- ^ Functions with owner-specialised summary copies in 'smFunctions'.
    , smCallbacks    :: Set Text
      -- ^ Callback field names with owner-keyed entries in 'smHandlers'.
    , smShared       :: Set Field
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

-- | Collect all function names defined or declared in the given AST nodes,
-- including callback declarations.
knownFunctions :: [C.Node (Lexeme Text)] -> Set Text
knownFunctions nodes = Set.fromList
    ([ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- allNodes ]
     ++ [ name | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ name) _))) <- allNodes ]
     ++ [ name | Fix (CallbackDecl _ (L _ _ name)) <- allNodes ])
  where
    allNodes = concatMap declSubnodes nodes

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
    known = knownFunctions nodes
    asValues = Set.fromList [ v | n <- nodes, v <- valuesIn n, Set.member v known ]
    declNodes = concatMap declSubnodes nodes
    protoMap = Map.fromListWith (\_ old -> old)
        [ (name, protoType env ret params) | Fix (FunctionPrototype ret (L _ _ name) params) <- declNodes ]
    cbProtos = Map.fromList
        [ (name, ty) | Fix (CallbackDecl (L _ _ t) (L _ _ name)) <- declNodes, Just ty <- [Map.lookup t protoMap] ]
    protos = Map.union protoMap cbProtos
    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- declNodes ]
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
slotFlows env nodes = concatMap (walk globals Nothing) nodes
  where
    known = knownFunctions nodes
    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- concatMap topSubnodes nodes ]
    globals = envGlobals env
    slotOf ty = let u = resolveType env ty in
        if ctPointers u == 1 && null (ctDims u) && Set.member (ctName u) typedefs then Just (ctName u) else Nothing
    function types v = Set.member v known && Map.notMember v types
    protoOf (Fix n) = case n of
        FunctionPrototype ret _ params -> Just (ret, params)
        Commented _ p                  -> protoOf p
        _                              -> Nothing
    walk types ret = go
      where
        go (Fix node) = case node of
            FunctionDefn _ proto body | Just (r, params) <- protoOf proto ->
                walk (typesIn env params body) (Just (typeOfDecl r)) body
            ConstDefn _ ty _ e -> initialised types (typeOfDecl ty) e
            FunctionCall f args -> callee f ++ concat (zipWith (value types) (paramSlots f) args)
            AssignExpr lhs C.AopEq rhs -> go lhs ++ value types (typeOfExpr env types lhs >>= slotOf) rhs
            VarDeclStmt d (Just e) | Just (_, ty) <- declType env d -> initialised types ty e
            Return (Just e) -> value types (ret >>= slotOf) e
            CompoundLiteral ty e -> initialised types (typeOfDecl ty) e
            -- A cast may change the target type. Mark it escaping.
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

-- | Collect struct and union tags from public headers. Public headers are @.h@
-- files declaring a function or callback typedef in @outside@ plus transitively
-- included headers.
publicStructsOf :: Set Text -> [(FilePath, [C.Node (Lexeme Text)])] -> Set Text
publicStructsOf out files = Set.fromList
    [ name
    | (path, ns) <- headers
    , Set.member path publicHeaders
    , name <- definedStructs ns
    ]
  where
    headers = [ (path, ns) | (path, ns) <- files, ".h" `isSuffixOf` path ]
    headerPaths = Set.fromList (map fst headers)
    incMap = Map.fromList
        [ (path, Set.fromList [ dst | Fix (PreprocInclude (L _ C.LitString inc)) <- concatMap subnodes ns, let dst = T.unpack (T.dropAround (== '"') inc), Set.member dst headerPaths ])
        | (path, ns) <- headers
        ]
    declaresPublic ns = any (`Set.member` out)
        ([ f | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ f) _))) <- allNodes ]
         ++ [ f | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ f) _)) _) <- allNodes ]
         ++ [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- allNodes ]
         ++ [ f | Fix (CallbackDecl _ (L _ _ f)) <- allNodes ])
      where
        allNodes = concatMap subnodes ns
    publicHeaders = grow (Set.fromList [ path | (path, ns) <- headers, declaresPublic ns ])
      where
        grow set =
            let set' = set <> foldMap (\p -> Map.findWithDefault Set.empty p incMap) set
            in if set' == set then set else grow set'
    definedStructs ns =
        [ name | Fix (Struct (L _ _ name) _) <- allNodes ]
        ++ [ name | Fix (Union (L _ _ name) _) <- allNodes ]
      where
        allNodes = concatMap subnodes ns

-- | Compute interprocedural write-effect 'Summaries' for all functions,
-- optionally given the set of externally callable functions (for bounding
-- client callbacks) and the map of functions returning a parameter's object.
summarise :: Env -> Maybe (Set Text) -> Map Text ParamPlace -> [(FilePath, [C.Node (Lexeme Text)])] -> Summaries
summarise env outside returned files =
    summariseWith env outside returned (functionTargets env (concatMap snd files)) files

-- | Like 'summarise', reusing precomputed 'functionTargets' for @files@.
summariseWith :: Env -> Maybe (Set Text) -> Map Text ParamPlace -> Map Text [Text] -> [(FilePath, [C.Node (Lexeme Text)])] -> Summaries
summariseWith env outside returned targets files =
    let nodes = concatMap snd files
        fns = concatMap (functionsOf env) nodes
        handlers = handlersOf env outside (Same.sfBacks (Same.sameFacts env returned nodes)) nodes
        byName = Map.fromList [ (Same.fnName fn, fn) | fn <- Same.functions env nodes ]
        defined = Set.fromList (map fnName fns)
        declared = Set.fromList [ f | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ f) _))) <- concatMap topSubnodes nodes ]
        addressed = unaryFields env [C.UopAddress] addressedField [ (fnTypes fn, fnBody fn) | fn <- fns ] nodes
        addressedField types x =
            [ (ctName (resolveType env t), f)
            | (b, f, through) <- fieldOf (stripped x)
            , Just t0 <- [typeOfExpr env types b]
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
            , smWrittenSlots = Set.empty
            , smRaw = Set.empty
            , smReleases = releases env targets fns
            , smClient = client
            , smClientEffect = anything
            , smPublic = (`publicStructsOf` files) <$> outside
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
        statics = Set.fromList [ name | Fix (FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ]
        client = (\out -> Map.fromList
            [ (fnName fn, [ pointsTo <$> Map.lookup p (fnTypes fn) | p <- fnParams fn ])
            | fn <- fns, Set.member (fnName fn) out, Set.notMember (fnName fn) statics, Set.notMember (fnName fn) forbidden ]) <$> outside
        -- Collect functions forbidden inside callbacks and transitive callers.
        forbidden = calling (Set.fromList notFromCallbacks)
        calling set =
            let set' = set <> Map.keysSet (Map.filter (not . Set.disjoint set) callsOf)
            in if set' == set then set else calling set'
        callsOf = Map.fromListWith (<>) [ (fnName fn, Set.fromList [ g | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- subnodes (fnBody fn) ]) | fn <- fns ]
        pointsTo t = typeKey env (elementOf (resolveType env t))
        -- Identify functions to clone and summarise per owning struct field.
        owned = ownedCopies start fns
        withCopies0 = start
            { smFunctions = smFunctions start <> Map.fromList [ (ownedName (fnName fn) o ks, mempty) | (fn, o, ks) <- owned ]
            , smCopied = Set.fromList [ fnName fn | (fn, _, _) <- owned ]
            }
        withCopies = withCopies0 { smClientEffect = clientEffectOf withCopies0 (smFunctions withCopies0) }
        freshFns = freshFunctions env fns
        preparedBytes = [ (fnName fn, prepareBytes start fn) | fn <- fns ]
        everyPointer = Map.fromListWith Set.union [ (name, ps) | (name, (_, _, _, _, _, ps)) <- preparedBytes ]
        runWith rawSet =
            let sole = soleFreshFields env withCopies nodes fns freshFns rawSet
                prepared = [ (fnName fn, prepare withCopies freshFns sole Nothing fn) | fn <- fns ]
                    ++ [ (ownedName (fnName fn) o ks, prepare withCopies freshFns sole (Just (o, ks)) fn) | (fn, o, ks) <- owned ]
                stored = solveEffects (64 :: Int) prepared withCopies
                (bytes, writtenSlots) = bytesRound (64 :: Int) everyPointer preparedBytes stored
                withBytes = stored { smBytes = bytes, smWrittenSlots = writtenSlots }
                raw = rawTypes withBytes fns
                rawNames = Set.fromList [ s | (s, 0) <- Set.toList raw ]
            in if Set.disjoint (Set.map fst sole) rawNames
                then withBytes { smRaw = raw }
                else runWith (rawSet <> rawNames)
    in runWith Set.empty
  where
    -- Iterate byte-write parameter and void*-slot summaries to a fixpoint;
    -- any non-converging function conservatively writes through all its
    -- pointer parameters.
    bytesRound n everyPointer prepared sm =
        let ws = smWrittenSlots sm
            nextSlots = Set.unions
                [ ownSlots
                  <> Set.fromList [ s | (s, dst) <- slotCopy, slotWritten ws dst ]
                  <> Set.fromList [ s | (Right s, check) <- calls, check sm ]
                | (_, (_, _, ownSlots, slotCopy, calls, _)) <- prepared ]
            nextBytes = Map.fromListWith Set.union
                [ (name, own
                    <> Set.fromList [ k | (k, dst) <- kept, slotWritten nextSlots dst ]
                    <> Set.fromList [ k | (Left k, check) <- calls, check sm ])
                | (name, (own, kept, _, _, calls, _)) <- prepared ]
        in if nextBytes == smBytes sm && nextSlots == ws then (nextBytes, nextSlots)
           else if n <= 1 then
               ( Map.mapWithKey (\f ks -> if Map.lookup f (smBytes sm) == Just ks then ks else Map.findWithDefault ks f everyPointer) nextBytes
               , Set.insert VAny nextSlots )
           else bytesRound (n - 1) everyPointer prepared sm { smBytes = nextBytes, smWrittenSlots = nextSlots }
    -- Iterate write-effect summaries to a fixpoint using reverse-dependency
    -- dirty tracking; any non-converging function conservatively maps to
    -- Anything.
    solveEffects maxRounds prepared sm0 = go maxRounds (Map.keysSet grouped) sm0
      where
        grouped = Map.fromListWith (\(o1, d1) (o2, d2) -> (o1 <> o2, d1 ++ d2)) prepared
        revDeps = Map.fromListWith Set.union
            [ (dep, Set.singleton caller)
            | (caller, (_, deps)) <- Map.toList grouped
            , dep <- concatMap depTargets deps
            ]
        clientCallers = Set.fromList
            [ caller
            | (caller, (_, deps)) <- Map.toList grouped
            , any isClientDep deps
            ]
        clientKeys = maybe Set.empty Map.keysSet (smClient sm0)
        depTargets = \case
            CallFn g _ _       -> [g]
            CallArgFn g _      -> [g]
            CallClient _ _ gs _ -> gs
        isClientDep = \case
            CallClient{} -> True
            _            -> False
        go n dirty sm
            | Set.null dirty = sm
            | null updates = sm
            | n <= 1 =
                let widenFns = foldl' (\m (k, _) -> Map.insert k anything m) nextFns updates
                in sm { smFunctions = widenFns, smClientEffect = clientEffectOf sm widenFns }
            | otherwise =
                let changedSet = Set.fromList (map fst updates)
                    clientEff' = if Set.disjoint changedSet clientKeys
                        then smClientEffect sm
                        else clientEffectOf sm nextFns
                    nextDirty = foldMap (\k -> Map.findWithDefault Set.empty k revDeps) changedSet
                        <> if clientEff' /= smClientEffect sm then clientCallers else Set.empty
                in go (n - 1) nextDirty sm { smFunctions = nextFns, smClientEffect = clientEff' }
          where
            curFns = smFunctions sm
            updates =
                [ (name, eff)
                | name <- Set.toList dirty
                , Just (own, deps) <- [Map.lookup name grouped]
                , let eff = own <> foldMap (evalDep sm) deps
                , Map.lookup name curFns /= Just eff
                ]
            nextFns = foldl' (\m (k, v) -> Map.insert k v m) curFns updates
    -- Extract base object and field name from a field address-of operand.
    fieldOf (Fix x) = case x of
        MemberAccess b (L _ _ f)  -> [(b, f, False)]
        PointerAccess b (L _ _ f) -> [(b, f, True)]
        ArrayAccess b _           -> fieldOf (stripped b)
        _                         -> []

-- | Compute the combined write effects of all public API functions callable
-- from client callbacks ('smClient').
clientEffectOf :: Summaries -> Map Text Effects -> Effects
clientEffectOf sm fnsMap = case smClient sm of
    Nothing  -> anything
    Just fns -> foldMap (uncurry calledBy) (Map.toList fns)
  where
    calledBy g ps = case Map.findWithDefault anything g fnsMap of
        Only st -> Only (clearParams st)
            <> foldMap (\k -> maybe anything (single sm . LObject) (join (listToMaybe (drop k ps)))) (Set.toList (stParams st))
        Anything a _ -> Anything a Set.empty

-- | Precompiled call dependency within 'summarise': separates call-site
-- resolution (computed once per function) from summary instantiation
-- (evaluated only when a dependency changes).
data CallDep
    = CallFn Text [Effects] (Set Text)
    | CallArgFn Text (Set Text)
    | CallClient (Maybe (Set Text)) Effects [Text] (Set Text)

evalDep :: Summaries -> CallDep -> Effects
evalDep sm = \case
    CallFn key argEffs own -> withOwn own $ case Map.findWithDefault anything key (smFunctions sm) of
        Anything a _ -> Anything a Set.empty
        Only st -> Only (clearParams st) <> foldMap paramAt (Set.toList (stParams st))
      where
        paramAt k = case drop k argEffs of
            e : _ -> e
            []    -> anything
    CallArgFn key own -> withOwn own $ case Map.findWithDefault anything key (smFunctions sm) of
        Anything sp _ -> Anything sp Set.empty
        e             -> e
    CallClient mSpared argEff argFns own ->
        let argFnEff g = case Map.findWithDefault anything g (smFunctions sm) of
                Anything sp _ -> Anything sp Set.empty
                e             -> e
            raw = argEff <> foldMap argFnEff argFns <> smClientEffect sm
        in withOwn own (maybe raw (`spare` raw) mSpared)
  where
    withOwn own = \case
        Anything a oa -> Anything a (oa <> own)
        e             -> e

-- | Collect a function's direct write effects and precompiled call
-- dependencies. Macro calls are expanded in place.
prepare :: Summaries -> Set Text -> Set Field -> Maybe (Field, Set Int) -> Function -> (Effects, [CallDep])
prepare sm freshFns soleFresh given fn = foldMap here (subnodes (fnBody fn))
  where
    env = smEnv sm
    types = fnTypes fn
    owner = ownerIn sm given fn
    reached = isGlobal env types
    here (Fix node) = case node of
        AssignExpr lhs _ _ -> (store lhs, [])
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> (store x, [])
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Just body <- expandMacro (smMacros sm) m args -> foldMap here (subnodes body)
        FunctionCall f args -> prepCall f args
        _ -> mempty
    store lhs
        | intoNew lhs = mempty
        | otherwise = foldMap (single sm) (storeLocs env types reached param lhs)
    pointee = pointeeOf sm types reached param
    withOwn own = \case
        Anything a oa -> Anything a (oa <> own)
        e             -> e
    prepCall f args = case f of
        Fix (VarExpr (L _ _ name))
            | not (Map.member name types) ->
                let key = calledAs sm owner name args
                in if Map.member key (smFunctions sm)
                   then (mempty, [CallFn key (map pointee args) ownArgs])
                   else prepExternal name
        Fix (LiteralExpr C.ConstId _) -> mempty
        _ -> prepIndirect
      where
        ownArgs = Set.fromList [ v | a <- args, v <- ownArraysIn env types reached a ]
        prepArg a = case stripped a of
            Fix (VarExpr (L _ _ g)) | not (Map.member g types), Map.member g (smFunctions sm) ->
                (mempty, [CallArgFn g ownArgs])
            _ -> (withOwn ownArgs (pointee a), [])
        prepExternal name
            | Platform.storesNothing name = mempty
            | Set.member name (smUnseen sm) = (Anything Set.empty ownArgs, [])
            | Just ks <- Platform.bytesWrittenThrough name = foldMap prepArg [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
            | otherwise = foldMap prepArg args
        prepIndirect = case typeOfExpr env types f of
            Just t | name <- ctName (resolveType env t) ->
                if callsNothingBack name then mempty
                else case handlersAt sm owner types f of
                    Just handlers ->
                        let argEffs = map pointee args
                        in (mempty, [ CallFn (calledAs sm owner g args) argEffs ownArgs | g <- handlers ])
                    Nothing -> case Map.findWithDefault [] name (smTargets sm) of
                        [] -> case smClient sm of
                            Nothing -> (Anything (fromMaybe Set.empty (callbackSpares name)) ownArgs, [])
                            Just _  ->
                                let cArgs = filter (not . isOpaqueStructArg sm types) args
                                    (argEff, argFns) = foldMap splitClientArg cArgs
                                in (mempty, [CallClient (callbackSpares name) argEff argFns ownArgs])
                        targets ->
                            let argEffs = map pointee args
                            in (mempty, [ CallFn (calledAs sm owner g args) argEffs ownArgs | g <- targets ])
            Nothing -> (Anything Set.empty ownArgs, [])
        splitClientArg a = case stripped a of
            Fix (VarExpr (L _ _ g)) | not (Map.member g types), Map.member g (smFunctions sm) -> (mempty, [g])
            _ -> (pointee a, [])
    -- Stores into fields of freshly allocated objects (or through private
    -- fresh-only pointer fields of freshly allocated objects) cannot affect
    -- pre-existing caller memory.
    intoNew (Fix e) = case e of
        ParenExpr x                               -> intoNew x
        MemberAccess x _                          -> intoNew x
        PointerAccess (Fix (VarExpr (L _ _ v))) _ -> Set.member v new
        PointerAccess (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ fld))) _ ->
            Set.member v new && maybe False (\st -> Set.member (st, fld) soleFresh) (structOfVar v)
        _                                         -> False
    structOfVar v = case resolveType env <$> Map.lookup v types of
        Just t | ctPointers t == 1, null (ctDims t) -> Just (ctName t)
        _                                           -> Nothing
    localDecls = Same.declCounts (fnBody fn)
    changed = Same.changedIn (fnBody fn)
    new = freshLocalsWith env localDecls changed freshFns fn
    -- Pointer parameters never shadowed, reassigned, or address-taken in the
    -- function.
    unchanged = Set.fromList [ v | v <- fnParams fn, maybe False isPointerType (resolveType env <$> Map.lookup v types) ]
        `Set.difference` Map.keysSet localDecls
        `Set.difference` changed
    param v
        | Set.member v unchanged = elemIndex v (fnParams fn)
        | otherwise = Nothing

-- | Find locals declared once from a call in @freshFns@ that shadow nothing
-- and are never reassigned or address-taken.
freshLocals :: Env -> Set Text -> Function -> Set Text
freshLocals env freshFns fn = freshLocalsWith env (Same.declCounts (fnBody fn)) (Same.changedIn (fnBody fn)) freshFns fn

freshLocalsWith :: Env -> Map Text Int -> Set Text -> Set Text -> Function -> Set Text
freshLocalsWith env localDecls changed freshFns fn = Set.fromList
    [ v
    | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- subnodes (fnBody fn)
    , Map.lookup v localDecls == Just 1
    , Set.notMember v paramNames
    , Map.notMember v (envGlobals env)
    , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- [stripped rhs]
    , Map.notMember g (fnTypes fn)
    , Set.member g freshFns
    ]
    `Set.difference` changed
  where
    paramNames = Set.fromList (fnParams fn)

-- | Functions that return either @nullptr@ or freshly allocated memory, seeded
-- from 'envFreshAllocs' and closed over pointer-returning constructors whose
-- returns are all @nullptr@, fresh calls, or 'freshLocals'.
freshFunctions :: Env -> [Function] -> Set Text
freshFunctions env fns = grow (Map.keysSet (envFreshAllocs env))
  where
    byName = Map.fromListWith (++) [ (fnName fn, [fn]) | fn <- fns ]
    grow cur =
        let next = cur <> Map.keysSet (Map.filterWithKey (allFresh cur) byName)
        in if next == cur then cur else grow next
    allFresh cur name defs =
        Set.notMember name cur
        && maybe False (isPointerType . resolveType env . sigReturn) (Map.lookup name (envFunctions env))
        && all (returnsFresh cur) defs
    returnsFresh cur fn =
        let rets = [ m | Fix (Return m) <- subnodes (fnBody fn) ]
            locals = freshLocals env cur fn
            ok = \case
                Nothing -> False
                Just e ->
                    let e' = stripped e
                    in isNullptr e' || case unFix e' of
                        VarExpr (L _ _ v) -> Set.member v locals
                        FunctionCall (Fix (VarExpr (L _ _ g))) _ -> Map.notMember g (fnTypes fn) && Set.member g cur
                        _ -> False
        in not (null rets) && all ok rets

-- | Pointer fields @(struct, field)@ on private, non-raw, never-whole-written,
-- non-addressed structs that are written only via @v->field = w@ (or
-- @nullptr@) where both @v@ and @w@ are 'freshLocals'.
soleFreshFields :: Env -> Summaries -> [C.Node (Lexeme Text)] -> [Function] -> Set Text -> Set Text -> Set Field
soleFreshFields env sm nodes fns freshFns rawSet = case smPublic sm of
    Nothing -> Set.empty
    Just pub -> Set.fromList
        [ fldKey
        | (fldKey@(st, _), okList) <- Map.toList writes
        , Set.notMember st pub
        , Set.notMember st rawSet
        , Set.notMember fldKey (smAddressable sm)
        , Set.disjoint (structsAround env (Set.singleton st)) wholeWritten
        , and okList
        ]
  where
    writes = Map.fromListWith (++) [ (fldKey, [ok]) | fn <- fns, (fldKey, ok) <- scanFn fn ]
    wholeWritten = Set.fromList $
        [ st
        | fn <- fns
        , Fix nd <- expanded (fnBody fn)
        , Just st <- [case nd of
            AssignExpr lhs _ _     -> Same.structName env =<< typeOfExpr env (fnTypes fn) lhs
            CompoundLiteral ty _   -> Same.structName env (typeOfDecl ty)
            VarDeclStmt d (Just _) -> Same.structName env . snd =<< declType env d
            _                      -> Nothing]
        ]
        ++ [ st
           | Fix nd <- concatMap subnodes nodes
           , Just st <- [case nd of
               ConstDefn _ ty _ _ -> Same.structName env (typeOfDecl ty)
               _                  -> Nothing]
           ]
    expanded root = concatMap expand (subnodes root)
      where
        expand n@(Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ mac))) args))
            | Just body <- expandMacro (smMacros sm) mac args = n : expanded body
        expand n = [n]
    scanFn fn =
        let locals = freshLocals env freshFns fn
            types = fnTypes fn
            isFreshPtr e =
                let e' = stripped e
                in isNullptr e' || case unFix e' of
                    VarExpr (L _ _ w) -> Set.member w locals
                    _                 -> False
            isFreshLhs lhs fld = case unFix (stripped lhs) of
                PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ f') -> f' == fld && Set.member v locals
                _                                                  -> False
        in [ (fldKey, ok)
           | Fix nd <- expanded (fnBody fn)
           , (fldKey, ok) <- case nd of
               AssignExpr lhs op rhs
                   | Just fldKey@(_, fld) <- Same.fieldOf env types lhs ->
                       [(fldKey, op == C.AopEq && isFreshLhs lhs fld && isFreshPtr rhs)]
               UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr]
                   , Just fldKey <- Same.fieldOf env types x ->
                       [(fldKey, False)]
               _ -> []
           ]

-- | Storage location that holds an opaque @void *@ pointer across statements
-- or functions. Tracking byte-writes per slot avoids tainting unrelated
-- structs when a client callback writes through its own @void *userdata@ field.
data VoidSlot
    = VField Text Text
      -- ^ @(struct, field)@ of type @void *@.
    | VGlobal Text
      -- ^ Global variable of type @void *@.
    | VReturn Text
      -- ^ @void *@ returned by function @name@ (or @""@ for an indirect call).
    | VLocal Text Text
      -- ^ Local @void *@ variable @(fnName, var)@.
    | VAny
      -- ^ Any other @void *@ storage (e.g. @void **@ deref or unresolved field).
    deriving (Show, Eq, Ord)

slotWritten :: Set VoidSlot -> VoidSlot -> Bool
slotWritten ws = \case
    VAny      -> True
    VReturn g -> Set.member (VReturn g) ws || Set.member (VReturn "") ws || Set.member VAny ws
    s         -> Set.member s ws || Set.member VAny ws

isVoidType :: Env -> CType -> Bool
isVoidType env t0 = let t = resolveType env t0 in ctName t == "void" && ctPointers t == 1 && null (ctDims t)

-- | If @f@ is a known reallocator ('envReallocs'), return its pointer argument
-- from @args@.
reallocArg :: Env -> Map Text CType -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Maybe (C.Node (Lexeme Text))
reallocArg env types f args = do
    j <- case unFix f of
        VarExpr (L _ _ name) | not (Map.member name types) -> Map.lookup name (envReallocs env)
        _ -> typeOfExpr env types f >>= \t -> Map.lookup (ctName (resolveType env t)) (envReallocs env)
    lookup j (zip [0 ..] args)

-- | Extract the concrete 'VoidSlot' of a @void *@ field, global, or
-- non-allocator call expression.
voidSlotOf :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe VoidSlot
voidSlotOf env types e = case unFix e of
    ParenExpr x -> voidSlotOf env types x
    PointerAccess b (L _ _ f) | isVoidExpr ->
        Just (maybe VAny (\t -> VField (ctName (elementOf (resolveType env t))) f) (typeOfExpr env types b))
    MemberAccess b (L _ _ f) | isVoidExpr ->
        Just (maybe VAny (\t -> VField (ctName (resolveType env t)) f) (typeOfExpr env types b))
    VarExpr (L _ _ v) | isVoidExpr, isGlobal env types v -> Just (VGlobal v)
    FunctionCall f _ | isVoidExpr, not (isAllocator f) ->
        Just (case unFix f of
            VarExpr (L _ _ g) | not (Map.member g types) -> VReturn g
            _                                            -> VReturn "")
    _ -> Nothing
  where
    isVoidExpr = maybe False (isVoidType env) (typeOfExpr env types e)
    isAllocator f = case unFix f of
        VarExpr (L _ _ name) | not (Map.member name types) -> Map.member name (envFreshAllocs env)
        _ -> maybe False (\t -> Map.member (ctName (resolveType env t)) (envFreshAllocs env)) (typeOfExpr env types f)

-- | Classify a function's pointer parameters and @void *@ slots by how raw
-- bytes may be written through them, returning
-- @(ownParams, paramToSlot, ownSlots, slotToSlot, callChecks, allPtrs)@.
--
-- Local pointer aliases propagate both parameter indices and 'VoidSlot' reads.
prepareBytes
    :: Summaries -> Function
    -> (Set Int, [(Int, VoidSlot)], Set VoidSlot, [(VoidSlot, VoidSlot)], [(Either Int VoidSlot, Summaries -> Bool)], Set Int)
prepareBytes sm fn =
    ( Set.fromList [ k | Left k <- directSources ]
    , [ (k, dst) | (Just dst, src) <- escapedSources, Left k <- [src] ]
    , Set.fromList [ s | Right s <- directSources ]
    , [ (s, dst) | (Just dst, src) <- escapedSources, Right s <- [src], s /= dst ]
    , calls
    , Set.fromList (Map.elems pointers)
    )
  where
    env = smEnv sm
    types = fnTypes fn
    pointers = Map.fromList
        [ (v, k) | (k, v) <- zip [0 ..] (fnParams fn), maybe False isPointerType (resolveType env <$> Map.lookup v types) ]
    voidVars = Map.fromList
        [ (v, Set.singleton (Right (VLocal (fnName fn) v)))
        | (v, ty) <- Map.toList types
        , isVoidType env ty
        , not (isGlobal env types v)
        ]
    nodes = expanded (fnBody fn)
    -- Traverse all subnodes, expanding known macro calls inline.
    expanded n = n : case unFix n of
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Just body <- expandMacro (smMacros sm) m args -> expanded body
        node -> concatMap expanded (toList node)
    -- Map each local pointer variable to the parameter indices and VoidSlots
    -- it may alias.
    aliases = grow (Map.unionWith Set.union (Map.map (Set.singleton . Left) pointers) voidVars)
      where
        grow m =
            let m' = Map.unionWith Set.union m $ Map.fromListWith Set.union
                    [ (v, ks) | (v, e) <- givenTo, let ks = sources m e, not (Set.null ks) ]
            in if m' == m then m else grow m'
    sources m e = Set.unions [ either (\v -> Map.findWithDefault Set.empty v m) (Set.singleton . Right) r | r <- roots e ]
    givenTo = [ (v, e) | Fix node <- nodes, (v, e) <- case node of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just e) -> [(v, e)]
        AssignExpr (Fix (VarExpr (L _ _ v))) _ e | own v   -> [(v, e)]
        _                                                  -> [] ]
    own v = not (isGlobal env types v) && Map.member v types
    escapes = concatMap escapeOf nodes
    -- Map struct initialiser lists to ordered @(fieldName, fieldType)@ pairs.
    structInits = Map.fromList
        [ (es, (ctName t, map (\f -> (f, Map.lookup (ctName t) (envStructs env) >>= Map.lookup f)) fs))
        | (ty, es) <-
            [ (ty, es) | Fix (VarDeclStmt (Fix (VarDecl ty _ [])) (Just (Fix (InitialiserList es)))) <- nodes ]
            ++ [ (ty, es) | Fix (CompoundLiteral ty (Fix (InitialiserList es))) <- nodes ]
        , let t = resolveType env (typeOfDecl ty)
        , ctPointers t == 0, null (ctDims t)
        , Just fs <- [Map.lookup (ctName t) (envFieldOrder env)]
        ]
    escapedSources = [ (mDst, src) | (mDst, r) <- escapes, src <- resolveRoot r ]
    directSources = [ src | (Nothing, src) <- escapedSources ] ++ concatMap resolveRoot (concatMap storeOf nodes)
    resolveRoot = either (\v -> Set.toList (Map.findWithDefault Set.empty v aliases)) (pure . Right)
    -- Collect pointers escaping local scope. Tag @void *@ stores with 'Just'
    -- and the destination 'VoidSlot'. Use 'Nothing' for other pointer sinks.
    escapeOf (Fix node) = case node of
        AssignExpr (Fix (VarExpr (L _ _ v))) _ _ | own v -> []
        AssignExpr lhs _ rhs -> map ((,) (writeSlot lhs)) (roots rhs)
        Return (Just e) -> map ((,) (if returnsVoidPointer then Just (VReturn (fnName fn)) else Nothing)) (roots e)
        InitialiserList es | Just (st, fields) <- Map.lookup es structInits ->
            concat [ map ((,) (if maybe False (isVoidType env) ft then Just (VField st f) else Nothing)) (roots e) | (e, (f, ft)) <- zip es fields ]
        InitialiserList es -> map ((,) Nothing) (concatMap roots es)
        _ -> []
    writeSlot lhs
        | Just s <- voidSlotOf env types lhs = Just s
        | isVoidPointer lhs = Just VAny
        | otherwise = Nothing
    readSlot e = voidSlotOf env types e <|> case unFix (stripped e) of
        UnaryExpr C.UopDeref _ | isVoidPointer e -> Just VAny
        ArrayAccess _ _        | isVoidPointer e -> Just VAny
        _                                        -> Nothing
    isVoidPointer x = maybe False (isVoidType env) (typeOfExpr env types x)
    returnsVoidPointer = maybe False (isVoidType env . sigReturn) (Map.lookup (fnName fn) (envFunctions env))
    -- Whole-struct assignment writes typed struct fields, not raw bytes.
    storeOf (Fix node) = case node of
        AssignExpr lhs _ _ | not (isStruct lhs)         -> storedThrough lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> storedThrough x
        _                                               -> []
    isStruct x = case resolveType env <$> typeOfExpr env types x of
        Just t -> ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs env)
        Nothing -> False
    calls =
        [ (src, \sm' -> bytesThrough sm' types g args j)
        | Fix (FunctionCall g args) <- nodes
        , case g of
            Fix (LiteralExpr C.ConstId _) -> False
            _                             -> True
        , (j, arg) <- zip [0 ..] args
        , src <- Set.toList (sources aliases arg)
        ]
    -- Underlying variable roots ('Left') or 'VoidSlot' reads ('Right') a
    -- pointer expression derives from.
    roots e@(Fix node)
        | Just t <- typeOfExpr env types e, not (isPointerType (resolveType env t)) = []
        | FunctionCall f args <- node
        , Just arg <- reallocArg env types f args = roots arg
        | Just s <- readSlot e = [Right s]
        | otherwise = case node of
            VarExpr (L _ _ v)                        -> [Left v]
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
    _ -> case typeOfExpr env types f of
        Just t | name <- ctName (resolveType env t) ->
            -- Callbacks in 'callsNothingBack' do not write bytes into toxcore
            -- buffers. Other unknown callbacks may write bytes through any
            -- pointer argument except opaque structs without a public header
            -- definition (mutated only via public API calls in 'smClient').
            not (callsNothingBack name) && case Map.findWithDefault [] name (smTargets sm) of
                [] -> not (maybe False (isOpaqueStructArg sm types) (listToMaybe (drop j args)))
                gs -> any (\g -> maybe True (Set.member j) (Map.lookup g (smBytes sm))) gs
        Nothing -> True
  where
    env = smEnv sm
    external name
        | Set.member name (smUnseen sm) = True
        | Platform.writesOnlyZeros name args = False
        | Just ks <- Platform.bytesWrittenThrough name = j `elem` ks
        | otherwise = True

-- | Struct types that raw byte writes may overwrite.
rawStructs :: Summaries -> Set Text
rawStructs sm = Set.fromList [ st | (st, 0) <- Set.toList (smRaw sm), Map.member st (envStructs (smEnv sm)) ]

-- | Struct and union tags defined in public headers when analysing under
-- 'ClosedExcept', or 'Nothing' under 'OpenWorld'.
publicStructs :: Summaries -> Maybe (Set Text)
publicStructs = smPublic

-- | Compute types that raw byte writes may overwrite. Include pointees
-- converted to another pointer type at a byte-writing call, cast, assignment or
-- initialiser (a @void *@ conversion counts if the destination 'VoidSlot' is in
-- 'smWrittenSlots'). Also include types cast from byte pointers and structs
-- transitively embedded by value.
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
            FunctionCall f args -> concat (zipWith (argument f args) [0 ..] args) ++ concatMap (go . stripped) args ++ go f
            CastExpr ty x -> converted Nothing (typeOfDecl ty) x ++ go x
            CompoundLiteral ty (Fix (InitialiserList es)) -> initStruct (typeOfDecl ty) es ++ concatMap go es
            VarDeclStmt (Fix (VarDecl ty (L _ _ v) [])) (Just e) -> case unFix e of
                InitialiserList es -> initStruct (typeOfDecl ty) es ++ concatMap go es
                _ -> converted (Just (VLocal (fnName fn) v)) (typeOfDecl ty) e ++ go e
            AssignExpr lhs C.AopEq rhs -> maybe [] (\t -> converted (lhsSlot lhs) t rhs) (typeOfExpr env types lhs) ++ go lhs ++ go rhs
            Return (Just e) -> maybe [] (\sig -> converted (Just (VReturn (fnName fn))) (sigReturn sig) e) (Map.lookup (fnName fn) (envFunctions env)) ++ go e
            _ -> concatMap go (toList node)
        lhsSlot lhs = case unFix lhs of
            ParenExpr x -> lhsSlot x
            VarExpr (L _ _ v) | not (isGlobal env types v) -> Just (VLocal (fnName fn) v)
            _ -> voidSlotOf env types lhs <|> Just VAny
        initStruct ty es =
            let t = resolveType env ty
            in if ctPointers t /= 0 || not (null (ctDims t)) then []
               else case Map.lookup (ctName t) (envFieldOrder env) of
                   Just fs -> concat
                       [ converted (Just (VField (ctName t) f)) ft e
                       | (f, e) <- zip fs es
                       , Just ft <- [Map.lookup (ctName t) (envStructs env) >>= Map.lookup f] ]
                   Nothing -> []
        -- Check whether an argument undergoes a pointer-type conversion at a
        -- byte-writing parameter (variadic args excluded; unknown prototypes
        -- assumed converted).
        argument f args j a = case unFix (stripped a) of
            TernaryExpr _ x y -> argument f args j x ++ argument f args j y
            _ -> case pointee =<< typeOfExpr env types (stripped a) of
                Just k | isConverted, bytesThrough sm types f args j -> [k]
                  where
                    isConverted = case signatureOf f of
                        Just sig -> case drop j (sigParams sig) of
                            Just pt : _ -> maybe True (not . samePointer (paramType pt)) (typeOfExpr env types (stripped a))
                            _           -> False
                        Nothing -> True
                _ -> []
        signatureOf f = case unFix f of
            VarExpr (L _ _ name) | Just sig <- Map.lookup name (envFunctions env) -> Just sig
            _ -> typeOfExpr env types f >>= \t -> Map.lookup (ctName (resolveType env t)) (envFunctions env)
        converted mSlot to x = case unFix (stripped x) of
            TernaryExpr _ a b -> converted mSlot to a ++ converted mSlot to b
            FunctionCall f args | Just arg <- reallocArg env types f args -> converted mSlot to arg
            _ -> case typeOfExpr env types (stripped x) of
                Just from
                    | Just k <- pointee from, not (samePointer to from)
                    , not (isVoid to) || maybe False (slotWritten (smWrittenSlots sm)) mSlot -> [k]
                    | Just k <- pointee to, isBytes from -> [k]
                _ -> []
    -- Pointee (or array element) TypeKey, excluding void and byte pointers.
    pointee t0 =
        let t = resolveType env t0
        in if not (isPointerType t) then Nothing
           else case typeKey env (elementOf t) of
               k | k `elem` [("void", 0), ("byte", 0)] -> Nothing
                 | otherwise -> Just k
    isBytes t0 = let t = resolveType env t0 in isPointerType t && typeKey env (elementOf t) == ("byte", 0)
    isVoid = isVoidType env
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
protoType env ret params = (written (topLevel ret), mapMaybe param params)
  where
    param p = case unFix (unwrapParam p) of
        VarDecl ty _ dims ->
            let t = if null dims then topLevel ty else ty
            in Just (written t <> T.replicate (length dims) "*")
        Ellipsis          -> Just "..."
        _                 -> Nothing
    -- Strip top-level qualifiers on parameter/return types (C11 6.7.6.3p15),
    -- preserving @const@ on array typedefs where it qualifies the elements.
    topLevel ty = case unwrapQual ty of
        Fix (TyConst x) | null (ctDims (resolveType env (typeOfDecl x))) -> topLevel x
        t -> t
    written (Fix t) = case t of
        TyConst x               -> case unFix (unwrapQual x) of
            TyUserDefined (L _ _ n)
                | CType m ptrs dims@(_ : _) <- resolveType env (CType n 0 []) ->
                    "(const " <> m <> ")" <> T.replicate (ptrs + length dims) "*"
            _ -> "(const " <> written x <> ")"
        TyPointer x             -> written x <> "*"
        TyNonnull x             -> written x
        TyNullable x            -> written x
        TyOwner x               -> written x
        TyBitwise x             -> written x
        TyForce x               -> written x
        TyStruct (L _ _ n)      -> n
        TyUnion (L _ _ n)       -> n
        TyStd (L _ _ n)         -> n
        TyUserDefined (L _ _ n) ->
            let CType m ptrs dims = resolveType env (CType n 0 [])
            in m <> T.replicate (ptrs + length dims) "*"
        TyFunc (L _ _ n)        -> n
        _                       -> "?"
    unwrapQual (Fix t) = case t of
        TyNonnull x  -> unwrapQual x
        TyNullable x -> unwrapQual x
        TyOwner x    -> unwrapQual x
        TyBitwise x  -> unwrapQual x
        TyForce x    -> unwrapQual x
        _            -> Fix t

-- | Return the 'LBuffer' location if an expression points into an owned
-- buffer field ('envOwnedFields'), allowing pointer arithmetic (@+@/@-@)
-- and parentheses but not pointer casts.
ownedBuffer :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe Loc
ownedBuffer env types e@(Fix node) = case node of
    ParenExpr x -> ownedBuffer env types x
    BinaryExpr x C.BopPlus y -> ownedBuffer env types x <|> ownedBuffer env types y
    BinaryExpr x C.BopMinus _ -> ownedBuffer env types x
    PointerAccess b (L _ _ f) -> owned f . elementOf . resolveType env =<< typeOfExpr env types b
    MemberAccess b (L _ _ f) -> owned f . resolveType env =<< typeOfExpr env types b
    _ -> Nothing
  where
    owned f st
        | Set.member (ctName st, f) (envOwnedFields env) = LBuffer (ctName st) f . typeKey env . elementOf . resolveType env <$> typeOfExpr env types e
        | otherwise = Nothing

-- | Strip casts, parentheses, and pointer arithmetic (@p + i@, @i + p@,
-- @p - i@) to recover the base pointer expression pointing into the same
-- object.
movedFrom :: Env -> Map Text CType -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
movedFrom env types e = case unFix (stripped e) of
    BinaryExpr x C.BopPlus y
        | maybe False (isPointerType . resolveType env) (typeOfExpr env types y) -> movedFrom env types y
        | otherwise -> movedFrom env types x
    BinaryExpr x C.BopMinus _ -> movedFrom env types x
    _                         -> stripped e

-- | Return all non-escaping local array variable names that an argument may
-- point into (including through pointer arithmetic, @&arr[i]@, and ternaries).
ownArraysIn :: Env -> Map Text CType -> (Text -> Bool) -> C.Node (Lexeme Text) -> [Text]
ownArraysIn env types reached = go
  where
    go a = case unFix (stripped a) of
        VarExpr (L _ _ v) | isArray v, not (reached v) -> [v]
        BinaryExpr x C.BopPlus y -> go x ++ go y
        BinaryExpr x C.BopMinus _ -> go x
        TernaryExpr _ x y -> go x ++ go y
        UnaryExpr C.UopAddress x
            | Just (Path v _) <- pathOf x, isArray v, not (reached v) -> [v]
        _ -> []
    isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)

-- | Determine the abstract 'Loc's modified by a store to an lvalue expression,
-- or @[]@ for a non-escaping local variable or unrecognised lvalue.
-- @reached@ identifies variables accessible outside the function; @param@
-- maps unmodified pointer parameters to their 0-based indices.
storeLocs :: Env -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> [Loc]
storeLocs env types reached param e@(Fix node) = case node of
    ParenExpr x -> storeLocs env types reached param x
    VarExpr (L _ _ v)
        | reached v -> [ LVar v (typeKey env t) | Just t <- [Map.lookup v types] ]
        | otherwise -> []
    MemberAccess b (L _ _ f) -> [ field f s t | Just s <- [typeOfExpr env types b], Just t <- [typeOfExpr env types e] ]
    PointerAccess b (L _ _ f) -> [ field f (elementOf (resolveType env s)) t | Just s <- [typeOfExpr env types b], Just t <- [typeOfExpr env types e] ]
    UnaryExpr C.UopDeref b -> through b
    ArrayAccess b _
        | isArray b -> storeLocs env types reached param b
        | otherwise -> through b
    _ -> []
  where
    field f s t = LField (ctName (resolveType env s)) f (typeKey env t)
    isArray b = maybe False (not . null . ctDims) (resolveType env <$> typeOfExpr env types b)
    through b = case unFix (stripped b) of
        TernaryExpr _ x y -> through x ++ through y
        _ -> case movedFrom env types b of
            Fix (VarExpr (L _ _ v)) | Just k <- param v -> [LParam k]
            _ | Just l <- ownedBuffer env types b -> [l]
            _ -> [ LObject (typeKey env (elementOf (resolveType env t))) | Just t <- [typeOfExpr env types b] ]

-- | Compute the write 'Effects' of storing to an lvalue expression, returning
-- 'Nothing' for a non-escaping local variable or an unrecognised lvalue.
storeAt :: Summaries -> Map Text CType -> (Text -> Bool) -> C.Node (Lexeme Text) -> Maybe Effects
storeAt sm types reached e = case storeLocs (smEnv sm) types reached (const Nothing) e of
    [] -> single sm . LOwn <$> ownArrayRoot e
    ls -> Just (foldMap (single sm) ls)
  where
    env = smEnv sm
    ownArrayRoot (Fix n) = case n of
        ParenExpr x     -> ownArrayRoot x
        ArrayAccess b _ -> ownArrayRoot b
        VarExpr (L _ _ v)
            | not (reached v), maybe False (not . null . ctDims . resolveType env) (Map.lookup v types) -> Just v
        _ -> Nothing

-- | Compute the memory footprint for a 'Path'. A store to any returned location
-- may change the path value. Include the root variable (if escaped or 'LOwn'
-- for a non-escaping local array), every field and dereferenced object on the
-- path and index expression footprints. If a path ends at an unindexed array,
-- add no location because element stores cannot overwrite the base address.
-- Return 'LSomewhere' for any unresolved type.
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

-- | Compute write 'Effects' for a call by instantiating callee parameter writes
-- with call arguments. @reached@ identifies variables accessible outside the
-- caller. @param@ maps unmodified caller pointer parameters to 0-based indices.
callEffects :: Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Effects
callEffects sm types = callEffectsWith (ownerOf (smEnv sm) (smHandlers sm) Nothing (Same.Fn "" False [] types (Fix (Group [])) Set.empty)) sm types

-- | Like 'callEffects', parameterised by an ownership resolver for
-- expressions in the caller. Uses owner-specialised callee summaries when
-- available and narrows calls through callback fields to handlers registered
-- for the receiver's owner.
callEffectsWith :: (C.Node (Lexeme Text) -> Maybe Field) -> Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Effects
callEffectsWith owner sm types reached param f args = case f of
    Fix (VarExpr (L _ _ name))
        | not (Map.member name types), Just e <- Map.lookup (calledAs sm owner name args) (smFunctions sm) -> withOwn (given e)
        | not (Map.member name types) -> withOwn (external name)
    Fix (LiteralExpr C.ConstId (L _ _ name))
        | Just body <- expandMacro (smMacros sm) name args ->
            foldMap here (subnodes body)
        | otherwise -> mempty
    _ -> withOwn throughPointer
  where
    env = smEnv sm
    ownArgs = Set.fromList [ v | a <- args, v <- ownArraysIn env types reached a ]
    withOwn = \case
        Anything a own -> Anything a (own <> ownArgs)
        e              -> e
    here (Fix node) = case node of
        AssignExpr lhs _ _ -> stored lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> stored x
        FunctionCall g as -> callEffectsWith owner sm types reached param g as
        _ -> mempty
    stored x = foldMap (single sm) (storeLocs env types reached param x)
    -- Instantiate callee writes through pointer parameters to call arguments.
    -- Drop callee-local array names from 'Anything'; the caller's own local
    -- arrays passed into the call are added by 'withOwn'.
    given = \case
        Anything a _ -> Anything a Set.empty
        Only st -> Only (clearParams st) <> foldMap through (Set.toList (stParams st))
    through k = case drop k args of
        arg : _ -> pointee arg
        []      -> anything
    pointee = pointeeOf sm types reached param
    -- External library functions store only through their pointer arguments
    -- (or the known subset in Platform.bytesWrittenThrough) and may invoke
    -- any function-pointer arguments.
    external name
        | Platform.storesNothing name = mempty
        | Set.member name (smUnseen sm) = anything
        | Just ks <- Platform.bytesWrittenThrough name = foldMap argument [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
        | otherwise = foldMap argument args
    argument a = case stripped a of
        Fix (VarExpr (L _ _ g)) | not (Map.member g types), Just e <- Map.lookup g (smFunctions sm) -> case e of
            Anything sp _ -> Anything sp Set.empty
            _             -> e
        _ -> pointee a
    throughPointer = case typeOfExpr env types f of
        Just t | name <- ctName (resolveType env t) ->
            if callsNothingBack name then mempty
            else case handlersAt sm owner types f of
              Just handlers -> foldMap called handlers
              Nothing -> case Map.findWithDefault [] name (smTargets sm) of
                [] | Just a <- callbackSpares name -> maybe (Anything a Set.empty) (const (spare a client)) (smClient sm)
                []      -> maybe anything (const client) (smClient sm)
                targets -> foldMap called targets
        Nothing -> anything
    called g = given (fromMaybe anything (Map.lookup (calledAs sm owner g args) (smFunctions sm)))
    -- Client callbacks may write through their pointer arguments (except
    -- pointers to opaque structs whose definitions are absent from public
    -- headers) and invoke any permitted public API function with arbitrary
    -- pointer arguments (precomputed in 'smClientEffect').
    client = foldMap clientArg args <> smClientEffect sm
    clientArg a
        | isOpaqueStructArg sm types a = mempty
        | otherwise                    = argument a

-- | Abstract location written through a pointer argument: a non-escaping
-- local array, an owned buffer, an address-of target, an array field/var
-- (reported as the field/var itself), a caller parameter, or an object of
-- the pointee type. String literals are read-only and never written to.
pointeeOf :: Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> Effects
pointeeOf sm types reached param = go
  where
    env = smEnv sm
    stored x = foldMap (single sm) (storeLocs env types reached param x)
    isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)
    fieldArray x = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types x)
    go arg | Fix (TernaryExpr _ x y) <- stripped arg = go x <> go y
    go arg | Fix (LiteralExpr C.String _) <- stripped arg = mempty
    go arg | vs@(_ : _) <- ownArraysIn env types reached arg = foldMap (single sm . LOwn) vs
    go arg | Just l <- ownedBuffer env types arg = single sm l
    go arg = case stripped arg of
        Fix (UnaryExpr C.UopAddress x) -> stored x
        x@(Fix MemberAccess{}) | fieldArray x -> stored x
        x@(Fix PointerAccess{}) | fieldArray x -> stored x
        Fix (VarExpr (L _ _ v))
            | Just k <- param v -> single sm (LParam k)
            | isArray v -> stored (stripped arg)
        _ | Fix (VarExpr (L _ _ v)) <- movedFrom env types arg, Just k <- param v -> single sm (LParam k)
        _ -> case resolveType env <$> typeOfExpr env types arg of
            Just t | isPointerType t ->
                let t' = elementOf t
                in single sm (LObject (typeKey env t'))
            _ -> mempty

-- | True when @arg@ (and every arm of a ternary) is a pointer to an opaque
-- struct whose layout is hidden from public headers ('smPublic').
isOpaqueStructArg :: Summaries -> Map Text CType -> C.Node (Lexeme Text) -> Bool
isOpaqueStructArg sm types arg = case smPublic sm of
    Just pub -> go (stripped arg)
      where
        env = smEnv sm
        go e = case unFix e of
            TernaryExpr _ x y -> go (stripped x) && go (stripped y)
            _ -> case resolveType env <$> typeOfExpr env types e of
                Just t | isPointerType t ->
                    let elemT = resolveType env (elementOf t)
                        st = ctName elemT
                    in ctPointers elemT == 0 && null (ctDims elemT)
                       && Map.member st (envStructs env) && Set.notMember st pub
                _ -> False
    Nothing -> False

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

-- | Result of resolving an indirect call target inside a function: internal
-- candidate functions (via owner-keyed handlers or function-pointer type),
-- a client callback with no internal targets (carrying spared struct tags and
-- callable public API names under 'ClosedExcept'), or a non-reentrant callback
-- forbidden from calling back ('callsNothingBack').
data IndirectTargets
    = KnownTargets [Text]
    | ClientCallback (Set Text) (Maybe [Text])
    | NoBackcall
    deriving (Show, Eq)

-- | Resolve an indirect call expression @f@ occurring inside function @fn@.
indirectTargets :: Summaries -> Text -> Map Text CType -> C.Node (Lexeme Text) -> IndirectTargets
indirectTargets sm fn types f = case typeOfExpr (smEnv sm) types f of
    Just t | name <- ctName (resolveType (smEnv sm) t) ->
        if callsNothingBack name then NoBackcall
        else case handlersAt sm owner types f of
            Just hs -> KnownTargets hs
            Nothing -> case Map.findWithDefault [] name (smTargets sm) of
                [] -> ClientCallback (fromMaybe Set.empty (callbackSpares name)) (Map.keys <$> smClient sm)
                ts -> KnownTargets ts
    Nothing -> ClientCallback Set.empty (Map.keys <$> smClient sm)
  where
    owner = case Map.lookup fn (smOwned sm) of
        Just fn' -> ownerOf (smEnv sm) (smHandlers sm) Nothing fn'
        Nothing  -> const Nothing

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

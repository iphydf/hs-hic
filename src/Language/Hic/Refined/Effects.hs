{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Interprocedural write-effect analysis. Compute the memory locations a
-- function may modify so downstream analyses can preserve facts across
-- unaffected calls.
--
-- A write target is a struct field, a pointer-accessed object, an owned heap
-- buffer ('envOwnedFields'), an escaped variable, a local array, or a pointer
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
-- owner-specific handlers where known). If none exist, or if code outside the
-- program can supply a pointer of that type ('typesFromOutside'), it may also be
-- a client callback that may invoke the public API, except for callbacks listed
-- in 'storesOnlyThrough'.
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
    , everyTargetOf
    , functionTargets
    , typesFromOutside
    , slotFlows
    , bytesThrough
    , rawStructs
    , forgedStructs
    , publicStructs
    , IndirectTargets (..)
    , OutsideCallback (..)
    , indirectTargets
    , releasedAt
    , notFromCallbacks
    , keepsObjects
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard, join)
import qualified Control.Monad.State.Strict               as State
import           Control.Parallel.Strategies              (parMap, rpar, rseq,
                                                           runEval)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.Graph                               (flattenSCCs,
                                                           stronglyConnComp)
import           Data.List                                (elemIndex,
                                                           isSuffixOf,
                                                           mapAccumL)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           listToMaybe,
                                                           mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (unwrapParam)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Param (..),
                                                           ParamPlace,
                                                           Signature (..),
                                                           declSubnodes,
                                                           declType,
                                                           functionDefns,
                                                           isNullptr,
                                                           isPointerType,
                                                           partOfVar,
                                                           resolveType,
                                                           stripped,
                                                           structsAround,
                                                           subnodes,
                                                           topSubnodes,
                                                           typeOfDecl,
                                                           typeOfExpr, typesIn,
                                                           unaryFields)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           intTypes)
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..),
                                                           pathOf)
import           Language.Hic.Refined.Handlers            (Field, Handlers (..),
                                                           handlersOf, ownerOf)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import qualified Language.Hic.Refined.SameObjects         as Same

-- | Coarse type key used for alias and effect matching: resolved type name and
-- pointer indirection depth. Array dimensions are ignored (an array maps to
-- its element type), and byte types (@char@, @uint8_t@, @int8_t@) are
-- normalised to @"byte"@. Other integer types have one name for each size and
-- sign, because @int *@ may point to an @int32_t@.
type TypeKey = (Text, Int)

typeKey :: Env -> CType -> TypeKey
typeKey env t =
    let t' = resolveType env t
    in (maybe (ctName t') (sameInteger (ctName t')) (Map.lookup (ctName t') intTypes), ctPointers t')

-- | Get the name that stands for all integer types with the same size and sign.
-- A type that isn't always the same as another keeps its own name. We take
-- @long@ to have 64 bits, since only there can it be @int64_t@.
sameInteger :: Text -> IntType -> Text
sameInteger name t = case (itRank t, itSigned t) of
    (1, _)                        -> "byte"
    _ | itFamily t `notElem` ["fixed", "long"] -> name
    (2, signed)                   -> if signed then "int16_t" else "uint16_t"
    (3, signed)                   -> if signed then "int" else "uint32_t"
    (_, signed)                   -> if signed then "int64_t" else "uint64_t"

-- | Abstract memory location that a store may modify or a path may read.
data Loc
    = LField Text Text TypeKey
      -- ^ Struct field: struct name, field name, and field type.
    | LObject TypeKey
      -- ^ Heap or pointed-to object accessed through a pointer of this type.
    | LVar Text TypeKey
      -- ^ Escaped variable (global, address-taken local, or array) paired with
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
      -- ^ Written escaped variables and non-escaping local arrays.
    , stTypes       :: Set TypeKey
      -- ^ Store types of written addressable fields and escaped variables that
      -- a matching pointer may alias, and of the parts of structs written whole
      -- ('smParts').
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
    LField st f t -> Only none { stFields = Set.singleton (st, f), stTypes = (if addressable sm st f then Set.insert t else id) (partsOf t) <> besideOf st f, stEmpty = False }
    LObject t     -> Only none { stObjects = Set.singleton t, stTypes = partsOf t, stBytes = t == ("void", 0) || t == ("byte", 0), stEmpty = False }
    LVar v t      -> Only none { stVars = Set.singleton v, stTypes = Set.insert t (partsOf t), stEmpty = False }
    LOwn v        -> Only none { stVars = Set.singleton v, stEmpty = False }
    LParam k      -> Only none { stParams = Set.singleton k, stEmpty = False }
    LBuffer st f t -> Only none { stBuffers = Set.singleton (st, f, t), stBufferTypes = Set.singleton t, stTypes = partsOf t, stEmpty = False }
    LSomewhere    -> anything
  where
    none = noStores
    -- Pointed-to union fields that overlap this one.
    besideOf st f = Set.fromList [ t | (s, g, t) <- sharedWith (smEnv sm) st f, Set.member (s, g) (smPointed sm), not (isStructKey (smEnv sm) t) ]
    partsOf (st, n) = if n == 0 then Map.findWithDefault Set.empty st (smParts sm) else Set.empty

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
        LField s f t -> Set.member (s, f) (stFields st) || ((Set.member t (stObjects st) || raw t) && addressable sm s f) || raw (s, 0)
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

-- | Function-like macro definitions: parameter names, variadic flag (@...@),
-- and body AST.
type Macros = Map Text ([Text], Bool, C.Node (Lexeme Text))

macros :: [C.Node (Lexeme Text)] -> Macros
macros nodes = Map.fromList
    [ (name, ([ p | Fix (MacroParam (L _ _ p)) <- params ], any isEllipsis params, body))
    | Fix (PreprocDefineMacro (L _ _ name) params body) <- concatMap topSubnodes nodes ]
  where
    isEllipsis (Fix Ellipsis) = True
    isEllipsis _              = False

-- | Give macros defined more than once unique suffixed names (@name#2@,
-- @name#3@, ...). Rewrites uses in the same file to the active name until
-- @#undef@ or end of file, so every reference maps to a single definition.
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
      -- ^ Candidate targets per function-pointer typedef.
    , smEveryTarget  :: Map Text [Text]
      -- ^ 'smTargets' without the typedefs whose pointers may also hold a
      -- client's function ('typesFromOutside').
    , smMacros       :: Macros
    , smAddressable  :: Set (Text, Text)
      -- ^ Address-taken or array struct fields a pointer may alias.
    , smUnseen       :: Set Text
      -- ^ Declared functions missing from the analysed files (assumed to write anything).
    , smBytes        :: Map Text (Set Int)
      -- ^ Pointer parameter indices (0-based) a function may write raw bytes
      -- through (non-field stores, escaping pointers, or calls that write bytes
      -- through them).
    , smWrittenSlots :: Set VoidSlot
      -- ^ @void *@ slots (fields, globals, returns, locals) that may get raw byte writes.
    , smRaw          :: Set TypeKey
      -- ^ Types raw byte writes may overwrite (converted at a byte-write site,
      -- cast from byte pointers, or embedded by value inside one).
    , smForged       :: Set TypeKey
      -- ^ Like 'smRaw', ignoring calls that write whole objects ('keepsWhole'),
      -- so the struct's fields stay consistent after those.
    , smPointed      :: Set Field
      -- ^ Fields whose address is taken and may be kept. Unlike 'smAddressable',
      -- arrays only count if they're used as a pointer.
    , smParts        :: Map Text (Set TypeKey)
      -- ^ Pointed-to field types inside each struct (including embedded structs),
      -- so a write to the whole struct hits pointers to those fields.
    , smReleases     :: Map Text (Set Int)
      -- ^ Pointer parameter indices (0-based) only passed to free/release calls
      -- without reading or writing their pointee ('releases').
    , smClient       :: Maybe (Map Text [Maybe TypeKey])
      -- ^ Public API functions a client callback can call (when known), with
      -- each parameter's pointee type.
    , smClientEffect :: Effects
      -- ^ Union of effects across 'smClient', or 'anything' if it's 'Nothing'.
    , smPublic       :: Maybe (Set Text)
      -- ^ Struct and union tags from public headers (those declaring an outside
      -- function or callback typedef, plus anything they include), or 'Nothing'
      -- in open-world mode.
    , smHandlers     :: Handlers
      -- ^ Callback handlers grouped by owner field.
    , smOwned        :: Map Text Same.Fn
      -- ^ Lookup table for 'ownerOf'.
    , smCopied       :: Set Text
      -- ^ Functions with owner-specialised copies in 'smFunctions'.
    , smCallbacks    :: Set Text
      -- ^ Callback field names present in 'smHandlers'.
    , smShared       :: Set Field
      -- ^ Owner fields of structs with more than one owner (the only ones that
      -- get specialised summaries).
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
            -- A cast may change the target type. Mark it escaping, but also
            -- follow a function-pointer value into the new type.
            CastExpr ty x -> value types Nothing x ++
                [ (Right a, Just b) | Just b <- [slotOf (typeOfDecl ty)], Just a <- [typeOfExpr env types x >>= slotOf], a /= b ]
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

-- | Find the function-pointer typedefs that may hold a function from outside the
-- program. @outside@ has the names that code outside uses. It can pass a function
-- pointer to a function, set a global, or set a field of a header struct. A
-- function without a definition can return one, and so can a function pointer from
-- outside. We follow values from there into slots of other typedefs
-- ('slotFlows').
typesFromOutside :: Env -> Maybe (Set Text) -> [(FilePath, [C.Node (Lexeme Text)])] -> Set Text
typesFromOutside env outside files = maybe Set.empty (\out -> grow out Set.empty) outside
  where
    nodes = concatMap snd files
    public = foldMap (`publicStructsOf` files) outside
    flows = [ (a, b) | (Right a, Just b) <- slotFlows env nodes, a /= b ]
    grow out set =
        let set' = set <> Set.fromList [ b | (a, b) <- flows, Set.member a set ] <> supplied out set
        in if set' == set then set else grow out set'
    supplied out set = Set.fromList $
        concat [ held ty | (f, sig) <- signatures, Set.member f out, Set.notMember f statics, Just p <- sigParams sig, ty <- [paramType p] ]
        ++ concat [ held (sigReturn sig) | (f, sig) <- signatures, Set.member f undefined' ]
        ++ concat [ held ty | (v, ty) <- Map.toList (envGlobals env), Set.member v out, Set.notMember v statics ]
        ++ concat
            [ held ty
            | let named = within (shared `Set.intersection` out)
                  got = within (named <> given out set)
            , st <- Set.toList (shared `Set.intersection` (named <> got))
            , (f, ty) <- maybe [] Map.toList (Map.lookup st (envStructs env))
            -- Code that names the struct can fill in one without naming the
            -- field. It can also be given one and set the field.
            , Set.member st named || Set.member f out ]
        ++ concat [ held (sigReturn sig) | sig <- clients set ]
    -- The signatures of the callbacks that code outside supplies.
    clients set = [ sig | t <- Set.toList set, Just sig <- [Map.lookup t (envFunctions env)] ]
    -- Add the public structs that others have by value in their fields.
    within sts =
        let sts' = sts <> Set.fromList [ ctName t | st <- Set.toList sts, ty <- maybe [] Map.elems (Map.lookup st (envStructs env)), let t = resolveType env ty, ctPointers t == 0, Set.member (ctName t) public ]
        in if sts' == sts then sts else within sts'
    held ty = let t = resolveType env ty in [ ctName t | ctPointers t >= 1, Set.member (ctName t) typedefs ]
    -- The structs that code outside gets from a function or in a callback.
    given out set = Set.fromList $
        [ ctName (resolveType env (sigReturn sig)) | (f, sig) <- signatures, Set.member f out, Set.notMember f statics ]
        ++ [ ctName (resolveType env (paramType p)) | sig <- clients set, Just p <- sigParams sig ]
    signatures = Map.toList (envFunctions env)
    declNodes = concatMap topSubnodes nodes
    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- declNodes ]
    shared = Set.fromList [ st | (path, ns) <- files, ".h" `isSuffixOf` path, Fix (Struct (L _ _ st) _) <- concatMap subnodes ns ]
    definitions = [ (scope, name) | Fix (FunctionDefn scope (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ]
    statics = Set.fromList
        ([ name | (C.Static, name) <- definitions ] ++ [ name | Fix (ConstDefn C.Static _ (L _ _ name) _) <- declNodes ])
    undefined' = Set.fromList [ f | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ f) _))) <- declNodes ]
        `Set.difference` Set.fromList (map snd definitions)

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
    -- An include has a path relative to some directory.
    incMap = Map.fromList
        [ (path, Set.fromList [ dst | Fix (PreprocInclude (L _ C.LitString inc)) <- concatMap subnodes ns, let name = T.unpack (T.dropAround (== '"') inc), dst <- map fst headers, dst == name || ('/' : name) `isSuffixOf` dst ])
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
    summariseWith env outside returned (functionTargets env (concatMap snd files)) (typesFromOutside env outside files) files

-- | Like 'summarise', reusing precomputed 'functionTargets' and
-- 'typesFromOutside' for @files@.
summariseWith :: Env -> Maybe (Set Text) -> Map Text ParamPlace -> Map Text [Text] -> Set Text -> [(FilePath, [C.Node (Lexeme Text)])] -> Summaries
summariseWith env outside returned targets fromOutside files =
    let nodes = concatMap snd files
        fns = concat $ parMap rseq (\(_, ns) -> forceList id (concatMap (functionsOf env) ns)) files
        everyTarget = Map.withoutKeys targets fromOutside
        (handlers, byName, addressed, pointed, freshFns, declared, statics, callsOf, rels) = runEval $ do
            hd <- rpar (let !h = handlersOf env outside (Same.sfBacks (Same.sameFacts env returned nodes)) nodes in h)
            bn <- rpar (let !m = Map.fromList [ (Same.fnName fn, fn) | fn <- Same.functions env nodes ] in m)
            ad <- rpar (let !s = unaryFields env [C.UopAddress] addressedField [ (fnTypes fn, fnBody fn) | fn <- fns ] nodes in s)
            pt <- rpar (let held' = [ (fnTypes fn, unheld env defined (fnTypes fn) (fnBody fn)) | fn <- fns ]
                            !s = unaryFields env [C.UopAddress] addressedField held' nodes <> foldMap (uncurry (decayedFields env)) held'
                        in s)
            ff <- rpar (let !s = freshFunctions env fns in s)
            dc <- rpar (let !s = Set.fromList [ f | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ f) _))) <- concatMap topSubnodes nodes ] in s)
            st <- rpar (let !s = Set.fromList [ name | Fix (FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ] in s)
            rl <- rpar (let !m = releases env everyTarget fns in Map.size m `seq` m)
            co <- rseq (let !m = Map.fromListWith (<>) [ (fnName fn, Set.fromList [ g | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- subnodes (fnBody fn) ]) | fn <- fns ] in m)
            return (hd, bn, ad, pt, ff, dc, st, co, rl)
        defined = Set.fromList (map fnName fns)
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
            , smEveryTarget = everyTarget
            , smMacros = macros nodes
            , smAddressable = addressed <> arrays
            , smUnseen = declared `Set.difference` defined
            , smBytes = Map.fromList [ (f, Set.empty) | f <- Set.toList defined ]
            , smWrittenSlots = Set.empty
            , smRaw = Set.empty
            , smForged = Set.empty
            , smPointed = pointed
            , smParts = partsWithin env pointed
            , smReleases = rels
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
        client = (\out -> Map.fromList
            [ (fnName fn, [ pointsTo <$> Map.lookup p (fnTypes fn) | p <- fnParams fn ])
            | fn <- fns, Set.member (fnName fn) out, Set.notMember (fnName fn) statics, Set.notMember (fnName fn) forbidden ]) <$> outside
        -- Collect functions forbidden inside callbacks and transitive callers.
        forbidden = calling (Set.fromList notFromCallbacks)
        calling set =
            let set' = set <> Map.keysSet (Map.filter (not . Set.disjoint set) callsOf)
            in if set' == set then set else calling set'
        pointsTo t = typeKey env (elementOf (resolveType env t))
        -- Identify functions to clone and summarise per owning struct field.
        owned = ownedCopies start fns
        withCopies0 = start
            { smFunctions = smFunctions start <> Map.fromList [ (ownedName (fnName fn) o ks, mempty) | (fn, o, ks) <- owned ]
            , smCopied = Set.fromList [ fnName fn | (fn, _, _) <- owned ]
            }
        withCopies = withCopies0 { smClientEffect = clientEffectOf withCopies0 (smFunctions withCopies0) }
        preparedBytes = concat $ parMap rseq (forceList snd . map (\fn ->
            let !r@(a, b, c, d, e) = prepareBytes start fn
            in a `seq` length b `seq` c `seq` length d `seq` length e `seq` (fnName fn, r)))
            (chunksOf 32 fns)
        soleBase = soleFreshBase env withCopies nodes fns freshFns
        forceDep = \case
            CallFn _ argEffs _ -> List.foldl' (\() ef -> ef `seq` ()) () argEffs
            d                  -> d `seq` ()
        runWith rawSet =
            let sole = soleFreshWith env withCopies soleBase rawSet
                prepFn fn = let !r@(e, ds) = prepare withCopies freshFns sole Nothing fn
                            in e `seq` List.foldl' (\() d -> forceDep d) () ds `seq` (fnName fn, r)
                prepOwned (fn, o, ks) = let !r@(e, ds) = prepare withCopies freshFns sole (Just (o, ks)) fn
                                        in e `seq` List.foldl' (\() d -> forceDep d) () ds `seq` (ownedName (fnName fn) o ks, r)
                prepared = concat (parMap rseq (forceList snd . map prepFn) (chunksOf 32 fns))
                    ++ concat (parMap rseq (forceList snd . map prepOwned) (chunksOf 32 owned))
                stored = solveEffects prepared withCopies
                (bytes, writtenSlots) = bytesRound preparedBytes stored
                withBytes = stored { smBytes = bytes, smWrittenSlots = writtenSlots }
                (raw, forged) = rawAndForgedTypes withBytes fns
                rawNames = Set.fromList [ s | (s, 0) <- Set.toList raw ]
            in if Set.disjoint (Set.map fst sole) rawNames
                then withBytes { smRaw = raw, smForged = forged }
                else runWith (rawSet <> rawNames)
    in runWith Set.empty
  where
    -- Iterate byte-write parameter and void*-slot summaries to a fixpoint. The
    -- sets only grow, so this ends.
    bytesRound prepared sm =
        let ws = smWrittenSlots sm
            chunks = chunksOf 64 prepared
            nextSlots = Set.unions $ parMap rseq (\chunk ->
                let !s = Set.unions
                        [ ownSlots
                          <> Set.fromList [ sl | (sl, dst) <- slotCopy, slotWritten ws dst ]
                          <> Set.fromList [ sl | (Right sl, check) <- calls, check sm ]
                        | (_, (_, _, ownSlots, slotCopy, calls)) <- chunk ]
                in Set.size s `seq` s) chunks
            nextBytes = Map.unionsWith Set.union $ parMap rseq (\chunk ->
                let !m = Map.fromListWith Set.union
                        [ (name, own
                            <> Set.fromList [ k | (k, dst) <- kept, slotWritten nextSlots dst ]
                            <> Set.fromList [ k | (Left k, check) <- calls, check sm ])
                        | (name, (own, kept, _, _, calls)) <- chunk ]
                in Map.size m `seq` m) chunks
        in if nextBytes == smBytes sm && nextSlots == ws then (nextBytes, nextSlots)
           else bytesRound prepared sm { smBytes = nextBytes, smWrittenSlots = nextSlots }
    -- Work out write-effect summaries, callees first. A function is done again
    -- when one that it calls changes. If that takes too many steps, we don't
    -- know what any function changes.
    solveEffects prepared sm0 = go (64 * Map.size grouped) (Map.keysSet byRank) sm0
      where
        byRank = Map.fromList (zip [0 :: Int ..] (flattenSCCs (stronglyConnComp [ (name, name, concatMap depTargets deps) | (name, (_, deps)) <- Map.toList grouped ])))
        ranks = Map.fromList [ (name, k) | (k, name) <- Map.toList byRank ]
        ranked = Set.fromList . mapMaybe (`Map.lookup` ranks) . Set.toList
        grouped = Map.fromListWith (\(o1, d1) (o2, d2) -> (o1 <> o2, d1 ++ d2)) prepared
        revDeps = Map.map ranked $ Map.fromListWith Set.union
            [ (dep, Set.singleton caller)
            | (caller, (_, deps)) <- Map.toList grouped
            , dep <- concatMap depTargets deps
            ]
        clientCallers = ranked $ Set.fromList
            [ caller
            | (caller, (_, deps)) <- Map.toList grouped
            , any isClientDep deps
            ]
        depTargets = \case
            CallFn g _ _       -> [g]
            CallArgFn g _      -> [g]
            CallClient _ _ gs _ -> gs
        isClientDep = \case
            CallClient{} -> True
            _            -> False
        go :: Int -> Set Int -> Summaries -> Summaries
        go n dirty sm = case Set.minView dirty of
            Nothing
                | clientEff == smClientEffect sm -> sm
                | otherwise                      -> go n clientCallers sm { smClientEffect = clientEff }
            Just (k, rest)
                | n <= 0 -> sm { smFunctions = Map.map (const anything) (smFunctions sm), smClientEffect = anything }
                | Map.lookup name (smFunctions sm) == Just eff -> go (n - 1) rest sm
                | otherwise -> go (n - 1) (rest <> Map.findWithDefault Set.empty name revDeps) sm { smFunctions = Map.insert name eff (smFunctions sm) }
              where
                name = byRank Map.! k
                (own, deps) = grouped Map.! name
                eff = own <> foldMap (evalDep sm) deps
          where
            clientEff = clientEffectOf sm (smFunctions sm)
    -- Extract base object and field name from a field address-of operand.
    fieldOf (Fix x) = case x of
        MemberAccess b (L _ _ f)  -> [(b, f, False)]
        PointerAccess b (L _ _ f) -> [(b, f, True)]
        ArrayAccess b _           -> fieldOf (stripped b)
        _                         -> []

-- | Replace pointers like @&x->n@ in @memcpy(&x->n, p, 4);@ by the object
-- behind them. The pointer only exists for this call and the function doesn't
-- keep it.
unheld :: Env -> Set Text -> Map Text CType -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unheld env defined types = go
  where
    go (Fix node) = case node of
        ExprStmt (Fix (FunctionCall f@(Fix (VarExpr (L _ _ g))) args))
            | Platform.keepsNothing g, Set.notMember g defined, Map.notMember g types -> Fix (ExprStmt (Fix (FunctionCall f (map (go . place) args))))
        _ -> Fix (fmap go node)
    place a = case unFix (stripped a) of
        UnaryExpr C.UopAddress x      -> x
        MemberAccess b _ | isArray a  -> b
        PointerAccess b _ | isArray a -> b
        _                             -> a
    isArray = maybe False (not . null . ctDims) . typeOfExpr env types . stripped

-- | Find the array fields that are used as a pointer to their elements, so not
-- only indexed. An index into a field of several dimensions gives an array, too.
decayedFields :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Set Field
decayedFields env types = go
  where
    go e@(Fix node) = case node of
        SizeofExpr _    -> Set.empty
        ArrayAccess b i -> decayed e <> indexed b <> go i
        MemberAccess{}  -> decayed e <> foldMap go node
        PointerAccess{} -> decayed e <> foldMap go node
        _               -> foldMap go node
    indexed e = case unFix (stripped e) of
        ArrayAccess b i   -> indexed b <> go i
        MemberAccess b _  -> go b
        PointerAccess b _ -> go b
        _                 -> go e
    decayed e
        | maybe False (not . null . ctDims) (typeOfExpr env types e) = maybe Set.empty Set.singleton (Same.fieldOf env types (base e))
        | otherwise = Set.empty
    base e = case unFix (stripped e) of
        ArrayAccess b _ -> base b
        _               -> e

-- | Find the types of the given fields within each struct, and within the
-- structs that it has by value.
partsWithin :: Env -> Set Field -> Map Text (Set TypeKey)
partsWithin env fields = Map.filter (not . Set.null) (Map.mapWithKey (\st _ -> within st) (envStructs env))
  where
    within st = Set.unions
        [ (if Set.member (st, f) fields then Set.insert (typeKey env ft) else id) (if ctPointers (resolveType env ft) == 0 then within (ctName (resolveType env ft)) else Set.empty)
        | (f, ft) <- maybe [] Map.toList (Map.lookup st (envStructs env)) ]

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
prepare sm freshFns soleFresh given fn = foldMap (here Set.empty) (subnodes (fnBody fn))
  where
    env = smEnv sm
    types = fnTypes fn
    owner = ownerIn sm given fn
    reached = isGlobal env types
    here active (Fix node) = case node of
        AssignExpr lhs _ _ -> (store lhs, [])
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> (store x, [])
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Set.notMember m active, Just body <- expandMacro (smMacros sm) m args ->
                foldMap (here (Set.insert m active)) (subnodes body)
        FunctionCall f args -> prepCall f args
        _ -> mempty
    store lhs
        | intoNew lhs || ownPart lhs = mempty
        | otherwise = foldMap (single sm) (storeLocs env types reached param lhs)
    -- The caller doesn't see changes to our variables. An array parameter
    -- points to memory of the caller.
    ownPart lhs = case partOfVar env types lhs of
        Just v  -> not (reached v) && (v `notElem` fnParams fn || maybe False (null . ctDims . resolveType env) (Map.lookup v types))
        Nothing -> False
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
        prepArg a = case functionsIn sm owner types a of
            Just (gs, client) -> (mempty, [ CallArgFn g ownArgs | g <- gs ]) <> maybe mempty prepClient client
            Nothing           -> (withOwn ownArgs (pointee a), [])
        prepExternal name
            | Platform.storesNothing name = mempty
            | Set.member name (smUnseen sm) = (Anything Set.empty ownArgs, [])
            | Just ks <- Platform.bytesWrittenThrough name = foldMap prepArg [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
            | otherwise = foldMap prepArg args
        prepIndirect = case typeOfExpr env types f of
            Just t | name <- ctName (resolveType env t) ->
                let (gs, client) = calledThrough sm owner types f name
                    argEffs = map pointee args
                in (mempty, [ CallFn (calledAs sm owner g args) argEffs ownArgs | g <- gs ])
                    <> if client then prepClient name else mempty
            Nothing -> (Anything Set.empty ownArgs, [])
        prepClient name = case storesOnlyThrough name of
            Just ks -> foldMap prepArg [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
            Nothing -> case smClient sm of
                Nothing -> (Anything (fromMaybe Set.empty (callbackSpares name)) ownArgs, [])
                Just _  ->
                    let cArgs = filter (not . isOpaqueStructArg sm types) args
                        (argEff, argFns) = foldMap splitClientArg cArgs
                    in (mempty, [CallClient (callbackSpares name) argEff argFns ownArgs])
        splitClientArg a = maybe (pointee a, []) ((,) mempty . fst) (functionsIn sm owner types a)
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
-- from 'envFreshAllocs' and closed over pointer-returning constructors
-- returning only @nullptr@, fresh calls, or 'freshLocals'.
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

-- | Split a list into fixed-size chunks for coarse-grained parallel maps.
chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf k xs = let (h, t) = splitAt k xs in h : chunksOf k t

-- | Force a list spine and evaluate each element via @f@ inside a spark.
forceList :: (a -> b) -> [a] -> [a]
forceList f xs = List.foldl' (\() x -> f x `seq` ()) () xs `seq` xs

-- | Precompute per-field freshness write checks and whole-written structs once
-- across all functions in parallel so 'soleFreshWith' can filter against
-- 'rawSet' without re-walking the AST.
soleFreshBase :: Env -> Summaries -> [C.Node (Lexeme Text)] -> [Function] -> Set Text -> (Map Field Bool, Set Text)
soleFreshBase env sm nodes fns freshFns = case smPublic sm of
    Nothing -> (Map.empty, Set.empty)
    Just _ ->
        let perChunk = parMap rseq (\chunk ->
                let !w = Map.fromListWith (&&) [ (fldKey, ok) | fn <- chunk, (fldKey, ok) <- scanFn fn ]
                    !wh = Set.fromList [ st | fn <- chunk, st <- wholeInFn fn ]
                in Map.size w `seq` Set.size wh `seq` (w, wh)) (chunksOf 32 fns)
            writes = Map.unionsWith (&&) (map fst perChunk)
            constWhole = Set.fromList
                [ st
                | Fix nd <- concatMap subnodes nodes
                , Just st <- [case nd of
                    ConstDefn _ ty _ _ -> Same.structName env (typeOfDecl ty)
                    _                  -> Nothing]
                ]
            wholeWritten = Set.unions (constWhole : map snd perChunk)
        in (writes, wholeWritten)
  where
    wholeInFn fn =
        [ st
        | Fix nd <- expanded (fnBody fn)
        , Just st <- [case nd of
            AssignExpr lhs _ _     -> Same.structName env =<< typeOfExpr env (fnTypes fn) lhs
            CompoundLiteral ty _   -> Same.structName env (typeOfDecl ty)
            VarDeclStmt d (Just _) -> Same.structName env . snd =<< declType env d
            FunctionCall (Fix (VarExpr (L _ _ f))) (to : _)
                | Map.notMember f (fnTypes fn), Just (0, _) <- Platform.copiesBytes f ->
                    Same.structName env . elementOf =<< (resolveType env <$> typeOfExpr env (fnTypes fn) (stripped to))
            _                      -> Nothing]
        ]
    expanded = expandedWith Set.empty
    expandedWith active root = concatMap expand (subnodes root)
      where
        expand n@(Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ mac))) args))
            | Set.notMember mac active, Just body <- expandMacro (smMacros sm) mac args =
                n : expandedWith (Set.insert mac active) body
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

-- | Pointer fields @(struct, field)@ on private, non-raw, never-whole-written,
-- non-addressed structs that are written only via @v->field = w@ (or @nullptr@)
-- where both @v@ and @w@ are 'freshLocals'.
soleFreshWith :: Env -> Summaries -> (Map Field Bool, Set Text) -> Set Text -> Set Field
soleFreshWith env sm (writes, wholeWritten) rawSet = case smPublic sm of
    Nothing -> Set.empty
    Just pub -> Set.fromList
        [ fldKey
        | (fldKey@(st, _), ok) <- Map.toList writes
        , ok
        , Set.notMember st pub
        , Set.notMember st rawSet
        , Set.notMember fldKey (smAddressable sm)
        , Set.disjoint (structsAround env (Set.singleton st)) wholeWritten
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
-- @(ownParams, paramToSlot, ownSlots, slotToSlot, callChecks)@.
--
-- Local pointer aliases propagate both parameter indices and 'VoidSlot' reads.
prepareBytes
    :: Summaries -> Function
    -> (Set Int, [(Int, VoidSlot)], Set VoidSlot, [(VoidSlot, VoidSlot)], [(Either Int VoidSlot, Summaries -> Bool)])
prepareBytes sm fn =
    ( Set.fromList [ k | Left k <- directSources ]
    , [ (k, dst) | (Just dst, src) <- escapedSources, Left k <- [src] ]
    , Set.fromList [ s | Right s <- directSources ]
    , [ (s, dst) | (Just dst, src) <- escapedSources, Right s <- [src], s /= dst ]
    , calls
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
    nodes = expanded Set.empty (fnBody fn)
    -- Traverse all subnodes, expanding known macro calls inline.
    expanded active n = n : case unFix n of
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
            | Set.notMember m active, Just body <- expandMacro (smMacros sm) m args ->
                expanded (Set.insert m active) body
        node -> concatMap (expanded active) (toList node)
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
        AssignExpr lhs _ rhs -> map ((,) (writeSlot lhs)) (filter (not . sameStruct lhs) (roots rhs))
        Return (Just e) -> map ((,) (if returnsVoidPointer then Just (VReturn (fnName fn)) else Nothing)) (roots e)
        InitialiserList es | Just (st, fields) <- Map.lookup es structInits ->
            concat [ map ((,) (if maybe False (isVoidType env) ft then Just (VField st f) else Nothing)) (roots e) | (e, (f, ft)) <- zip es fields ]
        InitialiserList es -> map ((,) Nothing) (concatMap roots es)
        _ -> []
    -- Check whether a pointer parameter to a struct is stored where a pointer to
    -- that struct goes. If the program converts it later on, we look at it there.
    sameStruct lhs = \case
        Left v | Just [Left k] <- Set.toList <$> Map.lookup v aliases, Map.lookup v pointers == Just k
               , Just t <- resolveType env <$> Map.lookup v types
               , ctPointers t == 1, null (ctDims t), Map.member (ctName t) (envStructs env)
               -> fmap (typeKey env . elementOf . resolveType env) (typeOfExpr env types lhs) == Just (typeKey env (elementOf t))
        _ -> False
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
    -- Underlying variable roots ('Left') or 'VoidSlot' reads ('Right') for a
    -- pointer expression.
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
            -- Callbacks in 'storesOnlyThrough' write bytes through the
            -- arguments listed there. Other unknown callbacks may write bytes
            -- through any pointer argument except opaque structs without a
            -- public header definition (mutated only via public API calls in
            -- 'smClient').
            let gs = targetsOf sm name
            in any (\g -> maybe True (Set.member j) (Map.lookup g (smBytes sm))) gs
                || mayBeClient sm name && maybe (clientBytes gs) (j `elem`) (storesOnlyThrough name)
        Nothing -> True
  where
    env = smEnv sm
    arg = listToMaybe (drop j args)
    -- A client callback gets the @void *@ that the client registered. If the
    -- program has handlers too, their @void *@ never goes to the client.
    clientBytes gs = not (maybe False (isOpaqueStructArg sm types) arg)
        && (null gs || not (maybe False (isVoidType env) (arg >>= typeOfExpr env types)))
    external name
        | Set.member name (smUnseen sm) = True
        | Platform.writesOnlyZeros name args = False
        | Just ks <- Platform.bytesWrittenThrough name = j `elem` ks
        | otherwise = True

-- | Struct types that raw byte writes may overwrite.
rawStructs :: Summaries -> Set Text
rawStructs sm = Set.fromList [ st | (st, 0) <- Set.toList (smRaw sm), Map.member st (envStructs (smEnv sm)) ]

-- | Struct types whose fields may get values that don't belong together, because
-- raw byte writes other than copies of whole objects may overwrite them.
forgedStructs :: Summaries -> Set Text
forgedStructs sm = Set.fromList [ st | (st, 0) <- Set.toList (smForged sm), Map.member st (envStructs (smEnv sm)) ]

-- | Check whether a call only writes whole objects, like
-- @memcpy(to, from, n * sizeof(T))@ with two pointers of the same type. Sorting
-- an array does that as well.
keepsWhole :: Env -> Map Text CType -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Bool
keepsWhole env types f args = case (f, args) of
    (Fix (VarExpr (L _ _ name)), [to, from, size])
        | Map.notMember name types, Just (0, 1) <- Platform.copiesBytes name
        , Just t <- object to, object from == Just t -> sized t size
    (Fix (VarExpr (L _ _ "qsort")), [array, _, size, _])
        | Map.notMember "qsort" types, Just t <- object array -> sized t size
    (Fix (VarExpr (L _ _ name)), _) -> Map.notMember name types && Platform.fillsStructs name
    _ -> False
  where
    object x = do
        t <- resolveType env <$> typeOfExpr env types (stripped x)
        guard (isPointerType t)
        return (typeKey env (elementOf t))
    sized t (Fix e) = case e of
        ParenExpr x             -> sized t x
        BinaryExpr x C.BopMul y -> sized t x || sized t y
        SizeofType ty           -> typeKey env (typeOfDecl ty) == t
        SizeofExpr x            -> (typeKey env <$> typeOfExpr env types x) == Just t
        _                       -> False

-- | Struct and union tags from public headers (under @ClosedExcept@), or
-- 'Nothing' under @OpenWorld@.
publicStructs :: Summaries -> Maybe (Set Text)
publicStructs = smPublic

-- | Compute both 'smRaw' and 'smForged' in a single parallel pass over @fns@:
-- pointees converted to another pointer type at a byte-writing call, cast,
-- assignment, return, or initialiser (for @void *@, only if the target
-- 'VoidSlot' is in 'smWrittenSlots'), types cast from byte pointers, and
-- structs embedded by value (recursively). 'smForged' excludes call arguments
-- accepted by 'keepsWhole'.
rawAndForgedTypes :: Summaries -> [Function] -> (Set TypeKey, Set TypeKey)
rawAndForgedTypes sm fns = (grow (Set.unions (map fst chunks)), grow (Set.unions (map snd chunks)))
  where
    env = smEnv sm
    chunks = parMap rseq (\chunk ->
        let (!rs, !fgs) = List.foldl' (\(!ra, !fa) fn -> let (r, fg) = own fn in (r ++ ra, fg ++ fa)) ([], []) chunk
            !rSet = Set.fromList rs
            !fgSet = Set.fromList fgs
        in Set.size rSet `seq` Set.size fgSet `seq` (rSet, fgSet)) (chunksOf 32 fns)
    grow set =
        let set' = set <> Set.fromList
                [ (ctName u, 0)
                | (st, 0) <- Set.toList set
                , ft <- maybe [] Map.elems (Map.lookup st (envStructs env))
                , let u = resolveType env ft
                , ctPointers u == 0
                , Map.member (ctName u) (envStructs env) ]
        in if set' == set then set else grow set'
    prepend (r1, f1) (r2, f2) = (r1 ++ r2, f1 ++ f2)
    same xs = (xs, xs)
    own fn = go Set.empty (fnBody fn)
      where
        types = fnTypes fn
        foldChildren active = List.foldl' (\(!ra, !fa) x -> let (r, fg) = go active x in (r ++ ra, fg ++ fa))
        go active (Fix node) = case node of
            FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) args
                | Set.notMember m active, Just body <- expandMacro (smMacros sm) m args ->
                    go (Set.insert m active) body
            FunctionCall f args ->
                let argKs = concat (zipWith (argument f args) [0 ..] args)
                    fgArgKs = if null argKs || keepsWhole env types f args then [] else argKs
                    rest = foldChildren active (go active f) (map stripped args)
                in prepend (argKs, fgArgKs) rest
            CastExpr ty x -> prepend (same (converted Nothing (typeOfDecl ty) x)) (go active x)
            CompoundLiteral ty (Fix (InitialiserList es)) -> foldChildren active (same (initStruct (typeOfDecl ty) es)) es
            VarDeclStmt (Fix (VarDecl ty (L _ _ v) [])) (Just e) -> case unFix e of
                InitialiserList es -> foldChildren active (same (initStruct (typeOfDecl ty) es)) es
                _ -> prepend (same (converted (Just (VLocal (fnName fn) v)) (typeOfDecl ty) e)) (go active e)
            AssignExpr lhs C.AopEq rhs ->
                prepend (same (maybe [] (\t -> converted (lhsSlot lhs) t rhs) (typeOfExpr env types lhs)))
                    (prepend (go active lhs) (go active rhs))
            Return (Just e) ->
                prepend (same (maybe [] (\sig -> converted (Just (VReturn (fnName fn))) (sigReturn sig) e) (Map.lookup (fnName fn) (envFunctions env))))
                    (go active e)
            _ -> foldChildren active ([], []) (toList node)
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
            VarExpr (L _ _ name) | Just sig <- Map.lookup name (envFunctions env) <|> Map.lookup name (envLibrary env) -> Just sig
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
        | isArray b -> case unFix (stripped b) of
            VarExpr (L _ _ v) | Just k <- param v -> [LParam k]
            _                                     -> storeLocs env types reached param b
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
-- path, and index expression footprints. If a path ends at an unindexed array,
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
                    | otherwise -> LField (ctName t) f (typeKey env ft) : beside (ctName t) f ft ++ go (owned (ctName t) f) (Just ft) rest
                Nothing -> [LSomewhere]
            _ | isIndex step, not (null (ctDims t)) -> go Nothing (Just t { ctDims = drop 1 (ctDims t) }) rest
            _ -> let e = elementOf t in maybe (LObject (typeKey env e)) (\(s, f) -> LBuffer s f (typeKey env e)) owner : go Nothing (Just e) rest
    -- For a struct in a struct, the fields in it say what a store changes.
    beside st f ft
        | isStructKey env (typeKey env ft) = []
        | otherwise                     = [ LField s g t | (s, g, t) <- sharedWith env st f ]
    owned s f = if Set.member (s, f) (envOwnedFields env) then Just (s, f) else Nothing
    isIndex = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Check whether this is a struct or union itself, not a pointer to one.
isStructKey :: Env -> TypeKey -> Bool
isStructKey env (st, pointers) = pointers == 0 && Map.member st (envStructs env)

-- | Get the fields that may overlap a field because of a union. A store to one
-- changes the others.
sharedWith :: Env -> Text -> Text -> [(Text, Text, TypeKey)]
sharedWith env st f = [ (s, g, typeKey env t) | (s, g, t) <- Map.findWithDefault [] (st, f) (envUnions env) ]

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
            foldMap (here (Set.singleton name)) (subnodes body)
        | otherwise -> mempty
    _ -> withOwn throughPointer
  where
    env = smEnv sm
    ownArgs = Set.fromList [ v | a <- args, v <- ownArraysIn env types reached a ]
    withOwn = \case
        Anything a own -> Anything a (own <> ownArgs)
        e              -> e
    here active (Fix node) = case node of
        AssignExpr lhs _ _ -> stored lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> stored x
        FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) as
            | Set.notMember m active, Just body <- expandMacro (smMacros sm) m as ->
                foldMap (here (Set.insert m active)) (subnodes body)
            | Set.member m active -> mempty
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
    argument a = case functionsIn sm owner types a of
        Just (gs, outside) -> foldMap passed gs <> maybe mempty clientThrough outside
        Nothing            -> pointee a
    passed g = case Map.lookup g (smFunctions sm) of
        Just (Only st)       -> Only st
        Just (Anything sp _) -> Anything sp Set.empty
        Nothing              -> anything
    throughPointer = case typeOfExpr env types f of
        Just t | name <- ctName (resolveType env t) ->
            let (gs, mayBeOutside) = calledThrough sm owner types f name
            in foldMap called gs <> if mayBeOutside then clientThrough name else mempty
        Nothing -> anything
    clientThrough name = case storesOnlyThrough name of
        Just ks -> foldMap argument [ a | (j, a) <- zip [0 ..] args, j `elem` ks ]
        Nothing -> case callbackSpares name of
            Just a  -> maybe (Anything a Set.empty) (const (spare a client)) (smClient sm)
            Nothing -> maybe anything (const client) (smClient sm)
    called g = given (fromMaybe anything (Map.lookup (calledAs sm owner g args) (smFunctions sm)))
    -- Client callbacks may write through pointer arguments (except pointers to
    -- opaque structs absent from public headers) and invoke any permitted
    -- public API function with arbitrary pointer arguments (precomputed in
    -- 'smClientEffect').
    client = foldMap clientArg args <> smClientEffect sm
    clientArg a
        | isOpaqueStructArg sm types a = mempty
        | otherwise                    = maybe (pointee a) (foldMap passed . fst) (functionsIn sm owner types a)

-- | Find the functions that a function pointer argument may hold, like
-- 'calledThrough'. For a client's function, the second part has the typedef,
-- unless such a function can't call back. Returns 'Nothing' for other arguments.
functionsIn :: Summaries -> (C.Node (Lexeme Text) -> Maybe Field) -> Map Text CType -> C.Node (Lexeme Text) -> Maybe ([Text], Maybe Text)
functionsIn sm owner types = go . stripped
  where
    env = smEnv sm
    named g = Map.notMember g types && Map.member g (smFunctions sm)
    go x = case unFix x of
        VarExpr (L _ _ g) | named g                                -> Just ([g], Nothing)
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ g))) | named g -> Just ([g], Nothing)
        TernaryExpr _ a b                                          -> (\(gs, c) (hs, d) -> (gs <> hs, c <|> d)) <$> go (stripped a) <*> go (stripped b)
        _ | isNullptr x                                            -> Just ([], Nothing)
        _ -> do
            t <- resolveType env <$> typeOfExpr env types x
            guard (ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (smTargets sm))
            let (gs, client) = calledThrough sm owner types x (ctName t)
            Just (gs, ctName t <$ guard (client && not (isJust (storesOnlyThrough (ctName t)))))

-- | Abstract location written through a pointer argument: a non-escaping
-- local array, an owned buffer, an address-of target, an array field/var
-- (reported as the field/var itself), a caller parameter, or an object of
-- the pointee type. String literals are read-only and never modified.
pointeeOf :: Summaries -> Map Text CType -> (Text -> Bool) -> (Text -> Maybe Int) -> C.Node (Lexeme Text) -> Effects
pointeeOf sm types reached param = go
  where
    env = smEnv sm
    stored x = foldMap (single sm) (storeLocs env types reached param x)
    isArray v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)
    fieldArray x = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types x)
    go arg | Fix (TernaryExpr _ x y) <- stripped arg = go x <> go y
    go arg | Fix (LiteralExpr C.String _) <- stripped arg = mempty
    go arg | vs@(_ : _) <- ownArraysIn env types (\v -> reached v || isJust (param v)) arg = foldMap (single sm . LOwn) vs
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
-- struct with layout hidden from public headers ('smPublic').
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
releasedAt sm = givenBackWith (smEnv sm) (smEveryTarget sm) (smReleases sm)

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

-- | Like 'targetsOf', but empty if a client's function may be called too. Use
-- this for facts that every target has to agree on.
everyTargetOf :: Summaries -> Text -> [Text]
everyTargetOf sm name = Map.findWithDefault [] name (smEveryTarget sm)

-- | Check whether a call through a function-pointer typedef may reach a client
-- callback.
mayBeClient :: Summaries -> Text -> Bool
mayBeClient sm = null . everyTargetOf sm

-- | Get the program functions that a call through typedef @name@ may reach (via
-- owner-keyed handlers or the typedef). The 'Bool' is whether it may also reach a
-- client callback.
calledThrough :: Summaries -> (C.Node (Lexeme Text) -> Maybe Field) -> Map Text CType -> C.Node (Lexeme Text) -> Text -> ([Text], Bool)
calledThrough sm owner types f name = case handlersAt sm owner types f of
    Just handlers -> (handlers, False)
    Nothing       -> (targetsOf sm name, mayBeClient sm name)

-- | The functions that an indirect call may reach. 'itInternal' has those of the
-- program. 'itOutside' is set if the call may reach a client callback.
data IndirectTargets = IndirectTargets
    { itInternal :: [Text]
    , itOutside  :: Maybe OutsideCallback
    }
    deriving (Show, Eq)

data OutsideCallback
    = StoresOnly
      -- ^ Forbidden from calling back ('storesOnlyThrough').
    | MayCallBack (Set Text)
      -- ^ May call the public API, but spares these structs
      -- ('callbackSpares').
    deriving (Show, Eq)

-- | Resolve an indirect call expression @f@ occurring inside function @fn@.
indirectTargets :: Summaries -> Text -> Map Text CType -> C.Node (Lexeme Text) -> IndirectTargets
indirectTargets sm fn types f = case typeOfExpr (smEnv sm) types f of
    Just t | name <- ctName (resolveType (smEnv sm) t)
           , (gs, client) <- calledThrough sm owner types f name ->
        IndirectTargets gs $ if not client then Nothing else Just $
            if isJust (storesOnlyThrough name) then StoresOnly
            else MayCallBack (fromMaybe Set.empty (callbackSpares name))
    Nothing -> IndirectTargets [] (Just (MayCallBack Set.empty))
  where
    owner = case Map.lookup fn (smOwned sm) of
        Just fn' -> ownerOf (smEnv sm) (smHandlers sm) Nothing fn'
        Nothing  -> const Nothing

-- | Return the 0-based argument indices a client callback may write through,
-- for callbacks forbidden by the API from calling back into toxcore. They
-- don't modify any other toxcore state. The log callback (named @tox_log_cb@
-- prior to 0.3.0, and @logger_cb@ inside toxcore) may be called mid-operation
-- from any function, as may the clock. @Tox_Machine@ callbacks replace sockets,
-- and only the random callback writes to an output buffer. The @tox_av_send_*@
-- callbacks only send packets.
storesOnlyThrough :: Text -> Maybe [Int]
storesOnlyThrough = \case
    "tox_options_log_cb"        -> Just []
    "tox_log_cb"                -> Just []
    "logger_cb"                 -> Just []
    "tox_mono_time_cb"          -> Just []
    "mono_time_current_time_cb" -> Just []
    "tox_machine_random_cb"     -> Just [0]
    "tox_machine_send_cb"       -> Just []
    "tox_machine_open_cb"       -> Just []
    "tox_machine_write_cb"      -> Just []
    "tox_machine_close_cb"      -> Just []
    "tox_av_send_lossy_packet_cb"    -> Just []
    "tox_av_send_lossless_packet_cb" -> Just []
    _                           -> Nothing

-- | Public functions forbidden to be called from client callbacks (running
-- the event loop or destroying the instance).
notFromCallbacks :: [Text]
notFromCallbacks =
    [ "tox_iterate", "tox_iterate_with_options", "tox_iterate_internal", "tox_events_iterate", "ev_run", "tox_kill"
    , "toxav_iterate", "toxav_audio_iterate", "toxav_video_iterate", "toxav_kill"
    , "tox_av_iterate", "tox_av_audio_iterate", "tox_av_video_iterate", "tox_av_kill"
    , "tox_av_receive_packet", "tox_av_friend_connection_status", "tox_events_dispatch", "tox_dispatch_invoke"
    ]

-- | Callbacks that run while the program uses its objects. The API forbids
-- deleting any of them there.
keepsObjects :: [Text]
keepsObjects = ["audio_data_cb", "toxav_audio_data_cb", "toxav_group_audio_cb"]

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
    initFound = Set.unions $ parMap rseq (\chunk ->
        let !s = Set.fromList (concatMap (callsIn Nothing) chunk)
        in Set.size s `seq` s) (chunksOf 32 fns)
    found = grow Set.empty initFound
    grow seen new
        | Set.null new || Set.size seen > 4 * length fns = seen
        | otherwise =
            let seen' = seen <> new
                next = Set.fromList (concat [ callsIn (Just (o, ks)) fn | (name, o, ks) <- Set.toList new, Just fn <- [Map.lookup name byName] ])
            in grow seen' (next `Set.difference` seen')
    callsIn given fn =
        let owner = ownerIn sm given fn
        in [ (g, o, ks)
           | Fix (FunctionCall f args) <- subnodes (fnBody fn)
           , Just (o, ks) <- [ownedArgs sm owner args]
           , g <- callees owner (fnTypes fn) f
           , Map.member g byName
           ]
    callees owner types f = case f of
        Fix (VarExpr (L _ _ name)) | not (Map.member name types) -> [name]
        _ -> case handlersAt sm owner types f of
            Just handlers -> handlers
            Nothing -> maybe [] (\t -> Map.findWithDefault [] (ctName (resolveType (smEnv sm) t)) (smTargets sm)) (typeOfExpr (smEnv sm) types f)

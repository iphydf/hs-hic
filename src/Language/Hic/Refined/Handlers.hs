{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Resolves callback handlers by the owner of the object they are registered
-- on (@doc/project/callbacks-by-object.md@). Net_crypto and group chats each
-- own a @TCP_Connections@ instance and register separate handlers, so a call
-- through a callback field only reaches handlers registered on objects with
-- the same owner.
module Language.Hic.Refined.Handlers
    ( Field
    , Handlers (..)
    , handlersOf
    , ownerOf
    ) where

import           Control.Monad                         (foldM, guard)
import           Data.Fix                              (Fix (..), unFix)
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import           Data.Maybe                            (isJust, mapMaybe)
import           Data.Set                              (Set)
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Cimple                       (Lexeme (..), NodeF (..))
import qualified Language.Cimple                       as C
import           Language.Hic.Refined.BufferSize.Env   (CType (..), Env (..),
                                                        isNullptr, resolveType,
                                                        stripped, structsWithin,
                                                        subnodes, typeOfDecl,
                                                        typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths (Step (..), readPathOf)
import           Language.Hic.Refined.SameObjects      (Fn (..), Same (..),
                                                        Stores (..), declCount,
                                                        fieldOf, fieldsOn,
                                                        functions, onlyValue,
                                                        pathStep, returns,
                                                        storesOf, structName,
                                                        zeroIn)

type Node = C.Node (Lexeme Text)

-- | A struct field identified by @(structName, fieldName)@.
type Field = (Text, Text)

-- | Whole-program ownership and callback registration facts for resolving
-- indirect calls through callback fields.
data Handlers = Handlers
    { hdOwners       :: Map Field Text
      -- ^ Owner fields mapped to the struct type they point to. An owner
      -- field is never address-taken, belongs to an uncopied struct, and only
      -- ever receives zero/null or a freshly constructed object from a maker.
    , hdGetters      :: Map Text Field
      -- ^ Single-parameter getter functions that directly return an owner
      -- field of their parameter.
    , hdSelves       :: Set Field
      -- ^ Pointer fields that always point to their enclosing object (every
      -- non-zero store occurs in a non-escaping setter called with the same
      -- object path for both receiver and value).
    , hdCarry        :: Map Field (Set Text)
      -- ^ Map back-pointer fields along 'sfBacks' paths to the root struct
      -- types ('saStruct') with preserved owners.
    , hdCarriers     :: Map Text Int
      -- ^ Map functions to a 0-based parameter index when every non-@nullptr@
      -- return value preserves the owner of that parameter.
    , hdCarrierRoots :: Map Text (Set Text)
      -- ^ Optional root-struct constraint on a carrier function: when present,
      -- the carried owner must belong to one of these structs.
    , hdCallbacks    :: Map Field (Map Field (Set Text))
      -- ^ Maps each callback field on an owned struct to the set of handler
      -- function names registered per owner. Omitted if any registration's
      -- owner cannot be resolved (falling back to all handlers of that type).
    }
    deriving (Show, Eq)

-- | Sentinel owner field used to tag a parameter when detecting 'hdCarriers'.
probe :: Field
probe = ("", "")

-- | Computes owner fields, owner-preserving getters/carriers, and per-owner
-- callback registrations across the program.
handlersOf :: Env -> Maybe (Set Text) -> [Same] -> [Node] -> Handlers
handlersOf env outside backs nodes = Handlers
    { hdOwners = owners
    , hdGetters = getters
    , hdSelves = selves
    , hdCarry = carry
    , hdCarriers = Map.map fst carriers
    , hdCarrierRoots = Map.mapMaybe snd carriers
    , hdCallbacks = Map.fromList
        [ (field, Map.fromListWith (<>) placed)
        | (field@(st, _), ss) <- Map.toList (stByField stores)
        , Set.member st owned
        , isCallback field
        , Set.notMember field (stAddressed stores)
        , Set.notMember st copied
        , Set.notMember field initFields
        , Just placed <- [concat <$> traverse registered ss]
        ]
    }
  where
    fns = functions env nodes
    stores = storesOf env fns nodes
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    owned = Set.fromList (Map.elems owners)
    partial = Handlers owners getters selves carry Map.empty Map.empty Map.empty
    carriers = Map.fromList
        [ (fnName fn, (k, constraint))
        | fn <- fns
        , let results = [ e | Fix (Return (Just e)) <- subnodes (fnBody fn), not (isNullptr e) ]
        , not (null results)
        , (k, constraint) : _ <-
            [[ (k, c)
             | k <- [0 .. length (fnParams fn) - 1]
             , Just res <- [traverse (ownerWith env partial (Just (probe, Set.singleton k)) fn) results]
             , all ((== probe) . fst) res
             , Just c <- [foldM narrow Nothing (map snd res)]
             ]]
        ]
    allNodes = concatMap subnodes nodes
    -- Structs copied whole (directly, via byte copy, via non-zero value
    -- initialisation, or transitively embedded by value in a copied struct).
    copied = structsWithin env (stCopied stores <> copyInits)
      where
        copyInits = Set.fromList
            [ st
            | Fix node <- allNodes
            , (ty, e) <- case node of
                ConstDefn _ ty _ e                           -> [(ty, e)]
                VarDeclStmt (Fix (VarDecl ty _ [])) (Just e) -> [(ty, e)]
                _                                            -> []
            , isValueCopy e
            , Just st <- [structName env (typeOfDecl ty)]
            ]
        isValueCopy e = not (zeroIn (stZeros stores) e) && case unFix (stripped e) of
            InitialiserList{} -> False
            CompoundLiteral{} -> False
            _                 -> True
    -- Struct fields initialised to a non-zero value via an initialiser list or
    -- compound literal.
    initFields = Map.keysSet (stInitialised stores)
    -- Accept a back-pointer path only if every intermediate dereference before
    -- the final back-pointer step traverses an owner field (preventing shared
    -- intermediate pointers from mixing owners).
    validBack b = case reverse (saLong b) of
        Field _ : Deref : revPrefix ->
            let prefix = reverse revPrefix
                structs = map (>>= structName env) (scanl (\mt s -> mt >>= \t -> pathStep env t s) (Just (CType (saStruct b) 0 [])) prefix)
                derefFields = [ (st, f) | (Just st, Field f, Deref) <- zip3 structs prefix (drop 1 prefix) ]
            in all (`Map.member` owners) derefFields
        _ -> False
    carry = Map.fromListWith Set.union
        [ (field, Set.singleton (saStruct b))
        | b <- backs
        , validBack b
        , field <- fieldsOn env (saStruct b) (saLong b)
        ]
    selves = Set.fromList
        [ field
        | (field@(st, _), ss) <- Map.toList (stByField stores)
        , Set.notMember field (stAddressed stores)
        , Set.notMember st copied
        , Set.notMember field initFields
        , any (\(_, _, rhs) -> not (zeroIn (stZeros stores) rhs)) ss
        , all self ss
        ]
    -- Accept zero/null stores or stores inside a non-escaping setter always
    -- called with the same path for receiver and value.
    self (fn, lhs, rhs)
        | zeroIn (stZeros stores) rhs = True
        | Just (j, k) <- setter fn lhs rhs, not (null (callsOf (fnName fn))) =
            and [ maybe False (\(x, v) -> isJust (readPathOf (stripped x)) && readPathOf (stripped x) == readPathOf (stripped v)) ((,) <$> lookup j (zip [0 ..] args) <*> lookup k (zip [0 ..] args)) | (_, args) <- callsOf (fnName fn) ]
        | otherwise = False

    -- Functions that allocate and return a fresh struct instance on every
    -- non-@nullptr@ return path, mapped to the struct name.
    makers = Map.fromList
        [ (fnName fn, st)
        | fn <- fns
        , v <- Set.toList (Map.findWithDefault Set.empty (fnName fn) (stFresh stores))
        , any (\case { Fix (Return (Just e)) -> not (isNullptr e); _ -> False }) (subnodes (fnBody fn))
        , returns fn v
        , Just st <- [Map.lookup v (fnTypes fn) >>= pointee]
        ]
    pointee t = pathStep env t Deref >>= structName env

    owners = Map.fromList
        [ (field, st)
        | (field@(holder, f), ss) <- Map.toList (stByField stores)
        , Set.notMember field (stAddressed stores)
        , Set.notMember holder copied
        , Set.notMember field initFields
        , Just st <- [Map.lookup holder (envStructs env) >>= Map.lookup f >>= pointee . resolveType env]
        , let made = mapMaybe (madeFor st) ss
        , not (null made)
        , length made == length [ () | (_, _, rhs) <- ss, not (zeroIn (stZeros stores) rhs) ]
        ]
    -- Match storing a single-assignment local with a maker result for @st@ used
    -- elsewhere only in @nullptr@ checks.
    madeFor st (fn, _, rhs) = case stripped rhs of
        Fix (VarExpr (L _ _ v))
            | Just e <- onlyValue fn v
            , Fix (FunctionCall (Fix (VarExpr (L _ _ c))) _) <- stripped e
            , Map.lookup c makers == Just st
            , uses fn v == 1 + nullTests fn v
            -> Just c
        _ -> Nothing
    uses fn v = length [ () | Fix (VarExpr (L _ _ w)) <- subnodes (fnBody fn), w == v ]
    nullTests fn v = length
        [ ()
        | Fix (BinaryExpr a op b) <- subnodes (fnBody fn)
        , op `elem` [C.BopEq, C.BopNe]
        , (x, y) <- [(a, b), (b, a)]
        , isNullptr y
        , Fix (VarExpr (L _ _ w)) <- [stripped x]
        , w == v
        ]

    getters = Map.fromList
        [ (fnName fn, field)
        | fn <- fns
        , [p] <- [fnParams fn]
        , Set.notMember p (fnChanged fn)
        , [Fix (Return (Just e))] <- [[ r | r@(Fix Return{}) <- subnodes (fnBody fn) ]]
        , Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _) <- [stripped e]
        , v == p
        , Just field <- [fieldOf env (fnTypes fn) (stripped e)]
        , Map.member field owners
        ]

    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- allNodes ]
    isCallback (st, f) = maybe False (\t -> Set.member (ctName (resolveType env t)) typedefs)
        (Map.lookup st (envStructs env) >>= Map.lookup f)
    defined = Map.keysSet byName

    -- Resolves @(owner, handler)@ registrations for a store to a callback
    -- field, returning 'Nothing' if any handler or owner cannot be determined.
    registered :: (Fn, Node, Node) -> Maybe [(Field, Set Text)]
    registered (fn, lhs, rhs)
        | zeroIn (stZeros stores) rhs = Just []
        | Just h <- handler fn rhs = (\o -> [(o, Set.singleton h)]) <$> (objectOf lhs >>= ownerOf env partial Nothing fn)
        | Just (j, k) <- setter fn lhs rhs = concat <$> traverse (call j k) (callsOf (fnName fn))
        | otherwise = Nothing
    objectOf lhs = case unFix lhs of
        ParenExpr x       -> objectOf x
        PointerAccess b _ -> Just b
        _                 -> Nothing
    -- Resolve a function reference without optional @&@ and ignore names
    -- shadowed by locals or parameters.
    handler fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> handler fn x
        Fix (VarExpr (L _ _ h)) | Set.member h defined, Map.notMember h (fnTypes fn) -> Just h
        _ -> Nothing
    -- Match @x->field = p@ for unchanged parameters @x@ and @p@ and return the
    -- 0-based parameter indices.
    setter fn lhs rhs = do
        Fix (VarExpr (L _ _ x)) <- stripped <$> objectOf lhs
        Fix (VarExpr (L _ _ p)) <- Just (stripped rhs)
        j <- lookup x (zip (fnParams fn) [0 :: Int ..])
        k <- lookup p (zip (fnParams fn) [0 :: Int ..])
        if Set.member x (fnChanged fn) || Set.member p (fnChanged fn) then Nothing else Just (j, k)
    -- Direct call sites of @name@. If @name@ is referenced outside a direct
    -- call (including in global tables) or callable from outside, returns a
    -- dummy empty-argument entry so callers fail their argument lookups
    -- instead of succeeding vacuously on @[]@.
    callsOf name
        | outsideCallable name = [(byName Map.! name, [])]
        | Map.findWithDefault 0 name named == length called = called
        | otherwise = [(byName Map.! name, [])]
      where
        called = Map.findWithDefault [] name calls
    outsideCallable name = case (outside, Map.lookup name byName) of
        (Just out, Just fn) -> not (fnStatic fn) && Set.member name out
        _                   -> False
    -- Direct call sites of each defined function and total identifier
    -- references across all top-level and function ASTs (to detect escaping).
    calls = Map.fromListWith (flip (++))
        [ (c, [(fn, args)]) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args) <- subnodes (fnBody fn), Set.member c defined ]
    named = Map.fromListWith (+)
        [ (c, 1 :: Int) | Fix (VarExpr (L _ _ c)) <- allNodes, Set.member c defined ]
    call j k (fn, args) = case (lookup j (zip [0 ..] args), lookup k (zip [0 ..] args)) of
        (Just x, Just h)
            | isNullptr (stripped h) -> Just []
            | Just name <- handler fn h -> (\o -> [(o, Set.singleton name)]) <$> ownerOf env partial Nothing fn x
        _ -> Nothing

narrow :: Maybe (Set Text) -> Maybe (Set Text) -> Maybe (Maybe (Set Text))
narrow Nothing y         = Just y
narrow x Nothing         = Just x
narrow (Just a) (Just b) = let c = Set.intersection a b in if Set.null c then Nothing else Just (Just c)

-- | Resolve the owner field for an expression up to depth 6. Follow member,
-- dereference, index and address steps along with 'hdSelves', root-checked
-- 'hdCarry' fields, 'hdGetters', 'hdCarriers' and locals with a single shared
-- owner. When @given@ provides @(owner, paramIndices)@, those unchanged
-- parameters carry @owner@.
ownerOf :: Env -> Handlers -> Maybe (Field, Set Int) -> Fn -> Node -> Maybe Field
ownerOf env hd given fn e = fst <$> ownerWith env hd given fn e

ownerWith :: Env -> Handlers -> Maybe (Field, Set Int) -> Fn -> Node -> Maybe (Field, Maybe (Set Text))
ownerWith env hd given fn = go (6 :: Int)
  where
    go :: Int -> Node -> Maybe (Field, Maybe (Set Text))
    go 0 _ = Nothing
    go n e = case unFix (stripped e) of
        PointerAccess x _ -> field n x
        MemberAccess x _  -> field n x
        ArrayAccess x _ | isStructValue e -> go n x
        UnaryExpr C.UopAddress x -> go n x
        UnaryExpr C.UopDeref x | isStructValue e -> go n x
        VarExpr (L _ _ v)
            | Just (o, ks) <- given
            , Just k <- lookup v (zip (fnParams fn) [0 ..])
            , Set.member k ks, Set.notMember v (fnChanged fn) -> Just (o, Nothing)
            | otherwise -> case valuesOf fn v of
                e' : es -> do
                    (o, c) <- go (n - 1) e'
                    rest <- traverse (go (n - 1)) es
                    guard (all ((== o) . fst) rest)
                    merged <- foldM narrow c (map snd rest)
                    Just (o, merged)
                [] -> Nothing
        FunctionCall (Fix (VarExpr (L _ _ g))) args
            | Just f <- Map.lookup g (hdGetters hd), [_] <- args -> Just (f, Nothing)
            | Just k <- Map.lookup g (hdCarriers hd), Just a <- lookup k (zip [0 ..] args) -> do
                (o, c) <- go (n - 1) a
                case Map.lookup g (hdCarrierRoots hd) of
                    Just roots -> restrict roots o c
                    Nothing    -> Just (o, c)
        _ -> Nothing
      where
        isStructValue x = isJust (typeOfExpr env (fnTypes fn) (stripped x) >>= structName env)
        field m x = do
            f <- fieldOf env (fnTypes fn) (stripped e)
            if Map.member f (hdOwners hd) then Just (f, Nothing)
            else if Set.member f (hdSelves hd) then go m x
            else case Map.lookup f (hdCarry hd) of
                Just roots -> go m x >>= uncurry (restrict roots)
                Nothing    -> Nothing
        restrict roots o c
            | o == probe = (\m -> (o, m)) <$> narrow c (Just roots)
            | maybe False (`Set.member` roots) (Map.lookup o (hdOwners hd)) = Just (o, c)
            | otherwise = Nothing

-- | Return all expressions assigned to a single-declaration local in @fn@ via
-- initialiser or plain @=@. Return @[]@ for parameters, globals, redeclared
-- locals or variables with compound assignments, increments, decrements or @&@.
valuesOf :: Fn -> Text -> [Node]
valuesOf fn v
    | v `elem` fnParams fn || declCount (fnBody fn) v /= 1 || other = []
    | otherwise = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- nodes, v' == v ]
        ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) C.AopEq e) <- nodes, v' == v ]
  where
    nodes = subnodes (fnBody fn)
    other = or $
        [ op /= C.AopEq | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) op _) <- nodes, v' == v ]
        ++ [ True | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v')))) <- nodes, v' == v, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]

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
                                                        stripped, subnodes)
import           Language.Hic.Refined.BufferSize.Paths (Step (..), readPathOf)
import           Language.Hic.Refined.SameObjects      (Fn (..), Same (..),
                                                        Stores (..), fieldOf,
                                                        fieldsOn, functions,
                                                        onlyValue, pathStep,
                                                        returns, storesOf,
                                                        structName, zeroIn)

type Node = C.Node (Lexeme Text)

-- | A struct field identified by @(structName, fieldName)@.
type Field = (Text, Text)

-- | Whole-program ownership and callback registration facts for resolving
-- indirect calls through callback fields.
data Handlers = Handlers
    { hdOwners    :: Map Field Text
      -- ^ Owner fields mapped to the struct type they point to. An owner
      -- field is never address-taken, belongs to an uncopied struct, and only
      -- ever receives zero/null or a freshly constructed object from a maker.
    , hdGetters   :: Map Text Field
      -- ^ Single-parameter getter functions that directly return an owner
      -- field of their parameter.
    , hdSelves    :: Set Field
      -- ^ Pointer fields that always point to their enclosing object (every
      -- non-zero store occurs in a non-escaping setter called with the same
      -- object path for both receiver and value).
    , hdCarry     :: Set Field
      -- ^ Fields that preserve the owner of their enclosing object: all
      -- fields along back-pointer paths ('sfBacks') plus 'hdSelves'.
    , hdCarriers  :: Map Text Int
      -- ^ Functions whose every non-@nullptr@ return value preserves the
      -- owner of a specific parameter, mapped to that parameter's 0-based
      -- index.
    , hdCallbacks :: Map Field (Map Field (Set Text))
      -- ^ Maps each callback field on an owned struct to the set of handler
      -- function names registered per owner. Omitted if any registration's
      -- owner cannot be resolved (falling back to all handlers of that type).
    }
    deriving (Show, Eq)

-- | Computes owner fields, owner-preserving getters/carriers, and per-owner
-- callback registrations across the program.
handlersOf :: Env -> [Same] -> [Node] -> Handlers
handlersOf env backs nodes = Handlers
    { hdOwners = owners
    , hdGetters = getters
    , hdSelves = selves
    , hdCarry = carry
    , hdCarriers = Map.fromList
        [ (fnName fn, k)
        | fn <- fns
        , let results = [ e | Fix (Return (Just e)) <- subnodes (fnBody fn), not (isNullptr e) ]
        , not (null results)
        , k : _ <- [[ k | k <- [0 .. length (fnParams fn) - 1], all (isJust . ownerOf env partial (Just (probe, Set.singleton k)) fn) results ]]
        ]
    , hdCallbacks = Map.fromList
        [ (field, Map.fromListWith (<>) placed)
        | (field@(st, _), ss) <- Map.toList (stByField stores)
        , Set.member st owned
        , isCallback field
        , Just placed <- [concat <$> traverse registered ss]
        ]
    }
  where
    fns = functions env nodes
    stores = storesOf env fns nodes
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    owned = Set.fromList (Map.elems owners)
    partial = Handlers owners getters selves carry Map.empty Map.empty
    -- Sentinel owner field used to tag a parameter when detecting
    -- 'hdCarriers'.
    probe = ("", "")
    carry = selves <> Set.fromList (concat [ fieldsOn env (saStruct b) (saLong b) | b <- backs ])
    selves = Set.fromList
        [ field
        | (field@(st, _), ss) <- Map.toList (stByField stores)
        , Set.notMember field (stAddressed stores)
        , Set.notMember st (stCopied stores)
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
        , Set.notMember holder (stCopied stores)
        , Just st <- [Map.lookup holder (envStructs env) >>= Map.lookup f >>= pointee . resolveType env]
        , let made = mapMaybe (madeFor st) ss
        , not (null made)
        , length made == length [ () | (_, _, rhs) <- ss, not (zeroIn (stZeros stores) rhs) ]
        ]
    -- Matches a store of a single-assignment local holding a maker's result
    -- for @st@, used nowhere else except @nullptr@ checks.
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

    typedefs = Set.fromList [ t | Fix (TypedefFunction (Fix (FunctionPrototype _ (L _ _ t) _))) <- concatMap subnodes nodes ]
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
    -- Resolves a function reference (stripping optional @&@), ignoring names
    -- shadowed by a local or parameter.
    handler fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> handler fn x
        Fix (VarExpr (L _ _ h)) | Set.member h defined, Map.notMember h (fnTypes fn) -> Just h
        _ -> Nothing
    -- Matches @x->field = p@ where both @x@ and @p@ are unchanged parameters,
    -- returning their 0-based parameter indices.
    setter fn lhs rhs = do
        Fix (VarExpr (L _ _ x)) <- stripped <$> objectOf lhs
        Fix (VarExpr (L _ _ p)) <- Just (stripped rhs)
        j <- lookup x (zip (fnParams fn) [0 :: Int ..])
        k <- lookup p (zip (fnParams fn) [0 :: Int ..])
        if Set.member x (fnChanged fn) || Set.member p (fnChanged fn) then Nothing else Just (j, k)
    -- Direct call sites of @name@. If @name@ is referenced outside a direct
    -- call (so it may escape), returns a dummy empty-argument entry so callers
    -- fail their argument lookups instead of succeeding vacuously on @[]@.
    callsOf name
        | Map.findWithDefault 0 name named == length called = called
        | otherwise = [(byName Map.! name, [])]
      where
        called = Map.findWithDefault [] name calls
    -- Direct call sites of each defined function and total identifier
    -- references (to detect escaping).
    calls = Map.fromListWith (flip (++))
        [ (c, [(fn, args)]) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ c))) args) <- subnodes (fnBody fn), Set.member c defined ]
    named = Map.fromListWith (+)
        [ (c, 1 :: Int) | fn <- fns, Fix (VarExpr (L _ _ c)) <- subnodes (fnBody fn), Set.member c defined ]
    call j k (fn, args) = case (lookup j (zip [0 ..] args), lookup k (zip [0 ..] args)) of
        (Just x, Just h)
            | isNullptr (stripped h) -> Just []
            | Just name <- handler fn h -> (\o -> [(o, Set.singleton name)]) <$> ownerOf env partial Nothing fn x
        _ -> Nothing

-- | Resolves the owner field of the object an expression refers to (up to
-- depth 6), following member/array/dereference/address steps, 'hdCarry'
-- fields, 'hdGetters', 'hdCarriers', and local variables whose assigned values
-- all share the same owner. When @given@ supplies @(owner, paramIndices)@,
-- those unchanged parameters carry @owner@.
ownerOf :: Env -> Handlers -> Maybe (Field, Set Int) -> Fn -> Node -> Maybe Field
ownerOf env hd given fn = go (6 :: Int)
  where
    go :: Int -> Node -> Maybe Field
    go 0 _ = Nothing
    go n e = case unFix (stripped e) of
        PointerAccess x _ -> field n x
        MemberAccess x _  -> field n x
        ArrayAccess x _ -> go n x
        UnaryExpr o x | o `elem` [C.UopAddress, C.UopDeref] -> go n x
        VarExpr (L _ _ v)
            | Just (o, ks) <- given
            , Just k <- lookup v (zip (fnParams fn) [0 ..])
            , Set.member k ks, Set.notMember v (fnChanged fn) -> Just o
            | otherwise -> case valuesOf fn v of
                e' : es | Just o <- go (n - 1) e', all ((== Just o) . go (n - 1)) es -> Just o
                _ -> Nothing
        FunctionCall (Fix (VarExpr (L _ _ g))) args
            | Just f <- Map.lookup g (hdGetters hd), [_] <- args -> Just f
            | Just k <- Map.lookup g (hdCarriers hd), Just a <- lookup k (zip [0 ..] args) -> go (n - 1) a
        _ -> Nothing
      where
        field m x = do
            f <- fieldOf env (fnTypes fn) (stripped e)
            if Map.member f (hdOwners hd) then Just f
            else if Set.member f (hdCarry hd) then go m x
            else Nothing

-- | Returns all expressions assigned to a local variable via its initializer
-- or plain @=@ assignments, or @[]@ if the variable is a parameter, uses a
-- compound assignment, or is incremented, decremented, or address-taken.
valuesOf :: Fn -> Text -> [Node]
valuesOf fn v
    | v `elem` fnParams fn || other = []
    | otherwise = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- nodes, v' == v ]
        ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) C.AopEq e) <- nodes, v' == v ]
  where
    nodes = subnodes (fnBody fn)
    other = or $
        [ op /= C.AopEq | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) op _) <- nodes, v' == v ]
        ++ [ True | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v')))) <- nodes, v' == v, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]

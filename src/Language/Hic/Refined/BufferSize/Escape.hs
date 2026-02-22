{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Escape analysis for pointer arguments. Determines which pointer parameters
-- a function may retain past a call by storing, returning, or forwarding them
-- to retaining callees. Passing a variable address only to non-retaining
-- functions limits modifications to those calls.
module Language.Hic.Refined.BufferSize.Escape
    ( Keeps
    , Targets
    , keptParams
    , mayKeep
    , throughWith
    , addressesKept
    ) where

import           Data.Fix                                (Fix (..))
import           Data.Foldable                           (toList)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Refined.BufferSize.Env
import qualified Language.Hic.Refined.Inference.Platform as Platform

-- | Map from defined function name to the 0-based indices of parameters it may
-- retain past a call.
type Keeps = Map Text (Set Int)

-- | Map from function type name to the program functions used with that type.
type Targets = Map Text [Text]

-- | Return 'True' if calling @f@ may retain its @i@-th argument (0-based).
-- Undefined functions are assumed to retain arguments unless excluded by
-- 'Platform.keepsNothing' (known libc/libsodium functions). Calls through a
-- function pointer retain an argument if any candidate target returned by
-- @through@ may retain it, or if no targets are known.
mayKeep :: Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Int -> Bool
mayKeep keeps through f i = case f of
    Fix (VarExpr (L _ _ g))
        | Just kept <- Map.lookup g keeps -> Set.member i kept
        | Platform.keepsNothing g -> False
    _ -> case through f of
        [] -> True
        gs -> any (\g -> maybe True (Set.member i) (Map.lookup g keeps)) gs

-- | Find candidate target functions for indirect call @f@ via @targetsFor@
-- using the type in @types@.
throughWith :: Env -> (Text -> [Text]) -> Map Text CType -> C.Node (Lexeme Text) -> [Text]
throughWith env targetsFor types f = maybe [] (targetsFor . ctName) (typeOfExpr env types f)

-- | Compute the least fixpoint of retained parameter indices for all defined
-- functions. If a function has multiple definitions, it retains the union of
-- what any definition retains.
keptParams :: Env -> Targets -> [C.Node (Lexeme Text)] -> Keeps
keptParams env targets nodes = go (Map.fromList [ (name, Set.empty) | (name, _, _, _, _) <- defns ])
  where
    defns = concatMap definitions nodes
    definitions (Fix node) = case node of
        FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body ->
            let own = [ d | Just d <- map (declType env) params ]
                types = typesIn env params body
            in [(name, map fst own, types, body, throughWith env (\t -> Map.findWithDefault [] t targets) types)]
        _ -> concatMap definitions (toList node)
    go keeps =
        let keeps' = Map.fromListWith Set.union
                [ (name, Set.fromList [ i | (i, p) <- zip [0 ..] params, p `Set.member` kept ])
                | (name, params, types, body, through) <- defns
                , let kept = keptIn env types keeps through body
                ]
        in if keeps' == keeps then keeps else go keeps'

-- | Collect variables with pointer values that may escape a function body via
-- assignments, initialisers, returns, or retaining calls.
keptIn :: Env -> Map Text CType -> Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Set Text
keptIn env types keeps through = go
  where
    go (Fix node) = rootsKept node <> foldMap go node
    rootsKept = \case
        AssignExpr _ _ rhs                -> roots env types rhs
        VarDeclStmt _ (Just e)            -> roots env types e
        Return (Just e)                   -> roots env types e
        InitialiserList es                -> foldMap (roots env types) es
        FunctionCall f args               -> mconcat [ roots env types a | (i, a) <- zip [0 ..] args, mayKeep keeps through f i ] <> copied f args
        _                                 -> Set.empty
    -- Copying the bytes of a pointer variable stores its value elsewhere.
    copied f args = case unFix f of
        VarExpr (L _ _ g)
            | Map.notMember g types, Just (_, from) <- Platform.copiesBytes g
            , a : _ <- drop from args, Fix (UnaryExpr C.UopAddress x) <- stripped a -> roots env types x
        _ -> Set.empty

-- | Base variables contributing to a pointer expression (the variable itself,
-- the root of an address-of expression, decaying struct array fields, or
-- operands of casts, ternaries, and pointer arithmetic).
roots :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Set Text
roots env types e@(Fix node) = case node of
    VarExpr (L _ _ v)          -> Set.singleton v
    ParenExpr x                -> roots env types x
    CastExpr _ x               -> roots env types x
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> roots env types a <> roots env types b
    TernaryExpr _ a b          -> roots env types a <> roots env types b
    MemberAccess b _  | isArrExpr e -> rootsAddr b
    PointerAccess b _ | isArrExpr e -> rootsAddr b
    UnaryExpr C.UopAddress x   -> rootsAddr x
    _                          -> Set.empty
  where
    isArrExpr x = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types x)
    rootsAddr (Fix x) = case x of
        VarExpr (L _ _ v)      -> Set.singleton v
        ParenExpr y            -> rootsAddr y
        CastExpr _ y           -> rootsAddr y
        MemberAccess b _       -> rootsAddr b
        PointerAccess b _      -> roots env types b
        ArrayAccess b _        -> rootsAddr b
        UnaryExpr C.UopDeref b -> roots env types b
        _                      -> Set.empty

-- | Collect variables with an escaping storage address, either passed to a
-- retaining call or used outside a direct non-retained call argument.
-- Referencing a pointee address (@&p->f@ or @&p[i]@ for pointer @p@) does not
-- escape @p@. An array (including an inline array field @s.arr@) decays to a
-- pointer address everywhere except direct indexing or @sizeof@.
addressesKept :: Env -> Map Text CType -> (Text -> Bool) -> (Text -> Bool) -> Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Set Text
addressesKept env types isPointer isArray keeps through = go
  where
    isArrExpr e = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types e)
    go e@(Fix node) = case node of
        FunctionCall f args -> go f <> mconcat
            [ if mayKeep keeps through f i then go a else inner a | (i, a) <- zip [0 ..] args ]
        UnaryExpr C.UopAddress x -> own x <> go x
        VarExpr (L _ _ v) | isArray v -> Set.singleton v
        ArrayAccess (Fix (VarExpr (L _ _ v))) i | isArray v -> go i
        ArrayAccess b i | isArrExpr b -> maybe (go b) (const Set.empty) (addressedRoot isPointer b) <> go i
        MemberAccess x _
            | isArrExpr e -> own x <> go x
            | otherwise   -> foldMap go node
        SizeofExpr{} -> Set.empty
        _ -> foldMap go node
    -- A non-retained call argument: ignore a top-level address-of, array
    -- decay, or pointer arithmetic on one, since the callee won't retain it.
    inner e@(Fix node) = case node of
        ParenExpr x              -> inner x
        CastExpr _ x             -> inner x
        UnaryExpr C.UopAddress x -> go x
        VarExpr (L _ _ v) | isArray v -> Set.empty
        MemberAccess x _ | isArrExpr e -> go x
        BinaryExpr a op b
            | op `elem` [C.BopPlus, C.BopMinus] -> inner a <> inner b
        _                        -> go (Fix node)
    own x = maybe Set.empty Set.singleton (addressedRoot isPointer x)

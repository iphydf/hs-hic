{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Escape analysis for pointer arguments: determines which pointer parameters
-- a function may retain past a call (by storing, returning, or passing them to
-- a function that may retain them). A variable whose address is only passed to
-- non-retaining functions can only be modified during those calls.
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
import           Language.Hic.Refined.BufferSize.Paths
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

-- | Candidate target functions for an indirect call expression @f@, looked up
-- via @targetsFor@ from the expression's type in @types@.
throughWith :: Env -> (Text -> [Text]) -> Map Text CType -> C.Node (Lexeme Text) -> [Text]
throughWith env targetsFor types f = maybe [] (targetsFor . ctName) (typeOfExpr env types f)

-- | Compute the least fixpoint of retained parameter indices for all defined
-- functions. If a function has multiple definitions, it retains the union of
-- what any definition retains.
keptParams :: Env -> Targets -> [C.Node (Lexeme Text)] -> Keeps
keptParams env targets nodes = go (Map.fromList [ (name, Set.empty) | (name, _, _, _) <- defns ])
  where
    defns = concatMap definitions nodes
    definitions (Fix node) = case node of
        FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body ->
            let own = [ d | Just d <- map (declType env) params ]
            in [(name, map fst own, body, throughWith env (\t -> Map.findWithDefault [] t targets) (typesIn env params body))]
        _ -> concatMap definitions (toList node)
    go keeps =
        let keeps' = Map.fromListWith Set.union
                [ (name, Set.fromList [ i | (i, p) <- zip [0 ..] params, p `Set.member` kept ])
                | (name, params, body, through) <- defns
                , let kept = keptIn keeps through body
                ]
        in if keeps' == keeps then keeps else go keeps'

-- | Variables whose pointer value may escape in a function body (via
-- assignments, initialisers, returns, or calls that may retain the argument).
keptIn :: Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Set Text
keptIn keeps through = go
  where
    go (Fix node) = rootsKept node <> foldMap go node
    rootsKept = \case
        AssignExpr _ _ rhs                -> roots rhs
        VarDeclStmt _ (Just e)            -> roots e
        Return (Just e)                   -> roots e
        InitialiserList es                -> foldMap roots es
        FunctionCall f args               -> mconcat [ roots a | (i, a) <- zip [0 ..] args, mayKeep keeps through f i ]
        _                                 -> Set.empty

-- | Base variables contributing to a pointer expression (the variable itself,
-- the root of an address-of path, or operands of casts, ternaries, and pointer
-- arithmetic).
roots :: C.Node (Lexeme Text) -> Set Text
roots (Fix node) = case node of
    VarExpr (L _ _ v)          -> Set.singleton v
    ParenExpr e                -> roots e
    CastExpr _ e               -> roots e
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> roots a <> roots b
    TernaryExpr _ a b          -> roots a <> roots b
    UnaryExpr C.UopAddress x   -> maybe Set.empty (Set.singleton . pathRoot) (pathOf x)
    _                          -> Set.empty

-- | Variables whose own storage address may escape: either passed to a call
-- that may retain it, or used anywhere other than directly as a non-retained
-- call argument. Taking the address of a pointee (e.g. @&p->f@ or @&p[i]@ for
-- a pointer @p@) does not escape @p@ itself. An array decays to its address
-- everywhere except when directly indexed or inside @sizeof@.
addressesKept :: (Text -> Bool) -> (Text -> Bool) -> Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Set Text
addressesKept isPointer isArray keeps through = go
  where
    go (Fix node) = case node of
        FunctionCall f args -> go f <> mconcat
            [ if mayKeep keeps through f i then go a else inner a | (i, a) <- zip [0 ..] args ]
        UnaryExpr C.UopAddress x -> own x <> go x
        VarExpr (L _ _ v) | isArray v -> Set.singleton v
        ArrayAccess (Fix (VarExpr (L _ _ v))) i | isArray v -> go i
        SizeofExpr{} -> Set.empty
        _ -> foldMap go node
    -- A non-retained call argument: ignore a top-level address-of, array
    -- decay, or pointer arithmetic on one, since the callee won't retain it.
    inner (Fix node) = case node of
        ParenExpr e              -> inner e
        CastExpr _ e             -> inner e
        UnaryExpr C.UopAddress x -> go x
        VarExpr (L _ _ v) | isArray v -> Set.empty
        BinaryExpr a op b
            | op `elem` [C.BopPlus, C.BopMinus] -> inner a <> inner b
        _                        -> go (Fix node)
    own x = case pathOf x of
        Just (Path root steps)
            | Deref `notElem` steps
            , case steps of
                Index{} : _ -> not (isPointer root)
                _           -> True
            -> Set.singleton root
        _ -> Set.empty

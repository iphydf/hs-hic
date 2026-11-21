{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Which pointers a function may keep past a call: put somewhere, returned,
-- or given to a function that may keep them. A variable whose address is
-- only given to functions that don't keep it changes only in those calls.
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

-- | For each function defined in the program, the pointer parameters (by
-- position) it may keep.
type Keeps = Map Text (Set Int)

-- | For each function type, the program's functions given as one.
type Targets = Map Text [Text]

-- | Whether a call may keep what's given as an argument: a function that
-- isn't defined in the program may, unless it's one of the libc or
-- libsodium functions known not to. A call through a pointer may if one
-- of the functions given as its type does, or none is known ('through').
mayKeep :: Keeps -> (C.Node (Lexeme Text) -> [Text]) -> C.Node (Lexeme Text) -> Int -> Bool
mayKeep keeps through f i = case f of
    Fix (VarExpr (L _ _ g))
        | Just kept <- Map.lookup g keeps -> Set.member i kept
        | Platform.keepsNothing g -> False
    _ -> case through f of
        [] -> True
        gs -> any (\g -> maybe True (Set.member i) (Map.lookup g keeps)) gs

-- | The functions a call through a pointer may be to, with the types of
-- the variables it's in: those given as the pointer's type.
throughWith :: Env -> (Text -> [Text]) -> Map Text CType -> C.Node (Lexeme Text) -> [Text]
throughWith env targetsFor types f = maybe [] (targetsFor . ctName) (typeOfExpr env types f)

-- | Starting from no function keeping anything, what each one keeps given
-- what the others do, until nothing changes. A function defined more than
-- once keeps what any of its definitions does.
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

-- | The variables whose pointer value a function body may keep.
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

-- | The variables a pointer value is made from: itself, an address in it,
-- or pointer arithmetic on it.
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

-- | Variables whose memory may be reached past where its address is taken:
-- given to a function that may keep it, or put anywhere but an argument.
-- The address of what a pointer points to isn't the pointer's. An array
-- named anywhere but where it's indexed or measured is its address.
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
    -- An address given straight to a call that doesn't keep it, or an
    -- array, or somewhere in one.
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

{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Finds the functions that return null only if a condition on their arguments
-- holds, like getters that check an index:
--
-- @
-- Item *get(const List *l, uint32_t i)
-- {
--     if (i >= l->count) {
--         return nullptr;
--     }
--
--     return &l->items[i];
-- }
-- @
--
-- The result isn't null where the caller knows that @i < l->count@.
module Language.Hic.Refined.NullReturns
    ( NullOnlyIf (..)
    , nullOnlyIfs
    , nullConditions
    ) where

import           Control.Monad                          (guard)
import           Data.Fix                               (Fix (..), unFix)
import           Data.Map.Strict                        (Map)
import qualified Data.Map.Strict                        as Map
import           Data.Maybe                             (isJust)
import qualified Data.Set                               as Set
import           Data.Text                              (Text)
import           Language.Cimple                        (Lexeme (..),
                                                         NodeF (..))
import qualified Language.Cimple                        as C
import           Language.Hic.Core.AstUtils             (unwrapParam)
import           Language.Hic.Refined.BufferSize.Checks (putIn)
import           Language.Hic.Refined.BufferSize.Env    (CType (..), Env (..),
                                                         changesNothing,
                                                         functionDefns,
                                                         integerType,
                                                         isFloatType, isNullptr,
                                                         isPointerType,
                                                         resolveType, subnodes,
                                                         typeOfDecl)

type Node = C.Node (Lexeme Text)

-- | The function returns null only if one of the conditions holds. They read
-- nothing but the parameters, memory behind them, and constants.
data NullOnlyIf = NullOnlyIf
    { noParams     :: [(Text, Node)]
      -- ^ The names and types of the parameters.
    , noConditions :: [Node]
    }
    deriving (Eq)

-- | Known facts about a local variable.
data Local
    = NullIf [Node]
      -- ^ A pointer that is null only if one of the conditions holds.
    | Is Node
      -- ^ Has the value of an expression on the parameters.

-- | Looks through a few levels of functions that call each other.
nullOnlyIfs :: Env -> [Node] -> Map Text NullOnlyIf
nullOnlyIfs env nodes = settle (4 :: Int) Map.empty
  where
    -- A function defined more than once may be any of them.
    defns = Map.mapMaybe id $ Map.fromListWith (\_ _ -> Nothing)
        [ (name, Just defn)
        | defn@(Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _)) <- concatMap functionDefns nodes ]
    settle n known
        | n <= 0 || known' == known = known'
        | otherwise = settle (n - 1) known'
      where
        known' = Map.mapMaybe (nullOnlyIf env known) defns

-- | The conditions with a call's arguments in place of the parameters.
nullConditions :: Env -> NullOnlyIf -> [Node] -> [Node]
nullConditions env (NullOnlyIf params conds) args = map (putIn (givenTo env params args)) conds

-- | The value each parameter gets.
givenTo :: Env -> [(Text, Node)] -> [Node] -> [(Text, Node)]
givenTo env params args = [ (p, storedAs env ty a) | ((p, ty), a) <- zip params args ]

-- | Get the value that a variable of a type has after an expression was stored
-- in it. Numbers are converted to its type.
storedAs :: Env -> Node -> Node -> Node
storedAs env ty e
    | isJust (integerType env t) || isFloatType env t = Fix (CastExpr ty (Fix (ParenExpr e)))
    | otherwise = e
  where
    t = typeOfDecl ty

-- | Infer NullOnlyIf for simple functions (pure tests, asserts, local inits,
-- and returns); Nothing for anything else.
nullOnlyIf :: Env -> Map Text NullOnlyIf -> Node -> Maybe NullOnlyIf
nullOnlyIf env known (Fix (FunctionDefn _ (Fix (FunctionPrototype ret _ params)) body)) = do
    guard (isPointerType (resolveType env (typeOfDecl ret)))
    ps <- traverse param params
    guard (not (any (isFunction . fst) ps))
    conds <- returned (Set.fromList (map fst ps)) Map.empty [body]
    guard (always `notElem` conds)
    return (NullOnlyIf ps conds)
  where
    param p = case unFix (unwrapParam p) of
        VarDecl ty (L _ _ name) [] -> Just (name, ty)
        _                          -> Nothing

    isFunction v = Map.member v known || Map.member v (envReturnsExpr env)

    -- The conditions for the statements to return null. Block-local variable
    -- bindings in a 'CompoundStmt' do not leak into subsequent statements.
    returned ps ls ss = returnedWith ps ls ss []

    returnedWith _ _ [] [] = Nothing
    returnedWith ps _ [] (outer : restStack) = uncurry (returnedWith ps) outer restStack
    returnedWith ps ls (s : rest) stack = case unFix s of
        CompoundStmt ss -> returnedWith ps ls ss ((ls, rest) : stack)
        Commented _ x -> returnedWith ps ls (x : rest) stack
        Comment{} -> returnedWith ps ls rest stack
        ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [c]))
            | pure' ls c -> returnedWith ps ls rest stack
        VarDeclStmt (Fix (VarDecl ty (L _ _ v) [])) (Just e)
            | Set.member v ps || isFunction v -> Nothing
            | isPointerType (resolveType env (typeOfDecl ty)) -> do
                conds <- nullIf ps ls e
                returnedWith ps (Map.insert v (NullIf conds) ls) rest stack
            | pure' ls e -> returnedWith ps (Map.insert v (Is (storedAs env ty (expand ls e))) ls) rest stack
        IfStmt c t Nothing | pure' ls c -> do
            taken <- returned ps ls [t]
            (map (both (implied ps ls True c)) taken ++) <$> returnedWith ps ls rest stack
        IfStmt c t (Just f) | pure' ls c -> do
            taken <- returned ps ls [t]
            other <- returned ps ls [f]
            return (map (both (implied ps ls True c)) taken ++ map (both (implied ps ls False c)) other)
        Return (Just e) -> nullIf ps ls e
        _ -> Nothing

    -- The conditions for a pointer expression to be null.
    nullIf ps ls e@(Fix node) = case node of
        _ | isNullptr e -> Just [always]
        ParenExpr x -> nullIf ps ls x
        CastExpr _ x -> nullIf ps ls x
        UnaryExpr C.UopAddress x | pure' ls x -> Just []
        LiteralExpr C.String _ -> Just []
        VarExpr (L _ _ v) | Just (NullIf conds) <- Map.lookup v ls -> Just conds
        TernaryExpr c a b | pure' ls c -> do
            whenTrue <- nullIf ps ls a
            whenFalse <- nullIf ps ls b
            return (map (both (implied ps ls True c)) whenTrue ++ map (both (implied ps ls False c)) whenFalse)
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Just callee <- Map.lookup f known, length args == length (noParams callee), all (pure' ls) args ->
                Just (map (orAlways ps) (nullConditions env callee (map (expand ls) args)))
        VarExpr{} -> Just [isNull]
        PointerAccess{} | pure' ls e -> Just [isNull]
        MemberAccess{} | pure' ls e -> Just [isNull]
        ArrayAccess{} | pure' ls e -> Just [isNull]
        UnaryExpr C.UopDeref _ | pure' ls e -> Just [isNull]
        _ -> Nothing
      where
        isNull = implied ps ls True (Fix (BinaryExpr e C.BopEq nullptr))

    -- A condition that holds at least whenever @e@ evaluates to @truth@.
    implied ps ls truth e@(Fix node) = case node of
        ParenExpr x -> implied ps ls truth x
        UnaryExpr C.UopNot x -> implied ps ls (not truth) x
        CastExpr ty x | resolveType env (typeOfDecl ty) == CType "bool" 0 [] -> implied ps ls truth x
        BinaryExpr a C.BopAnd b -> (if truth then both else either') (implied ps ls truth a) (implied ps ls truth b)
        BinaryExpr a C.BopOr b -> (if truth then either' else both) (implied ps ls truth a) (implied ps ls truth b)
        BinaryExpr a op b
            | Just conds <- nullLocal ls a, isNullptr b, op `elem` [C.BopEq, C.BopNe] -> whenNull (truth == (op == C.BopEq)) conds
            | Just conds <- nullLocal ls b, isNullptr a, op `elem` [C.BopEq, C.BopNe] -> whenNull (truth == (op == C.BopEq)) conds
            | Just (c, x, y) <- choice (expand ls a) -> oneOf c (Fix (BinaryExpr x op b)) (Fix (BinaryExpr y op b))
            | Just (c, x, y) <- choice (expand ls b) -> oneOf c (Fix (BinaryExpr a op x)) (Fix (BinaryExpr a op y))
        VarExpr{} | Just conds <- nullLocal ls e -> whenNull (not truth) conds
        VarExpr (L _ _ v) | Just (Is x) <- Map.lookup v ls -> implied ps (Map.delete v ls) truth x
        FunctionCall{} | Fix x <- expand ls e, not (isCall x) -> implied ps ls truth (Fix x)
        _ -> orAlways ps (if truth then expand ls e else Fix (UnaryExpr C.UopNot (Fix (ParenExpr (expand ls e)))))
      where
        oneOf c x y = either'
            (both (implied ps ls True c) (implied ps ls truth x))
            (both (implied ps ls False c) (implied ps ls truth y))
        -- We only know when the variable may be null, not when it is.
        whenNull yes conds = if yes then foldr either' never conds else always
        isCall x = case x of
            FunctionCall{} -> True
            _              -> False

    nullLocal ls (Fix node) = case node of
        ParenExpr x                                              -> nullLocal ls x
        VarExpr (L _ _ v) | Just (NullIf conds) <- Map.lookup v ls -> Just conds
        _                                                        -> Nothing

    choice (Fix node) = case node of
        ParenExpr x       -> choice x
        CastExpr ty x     -> (\(c, a, b) -> (c, Fix (CastExpr ty (Fix (ParenExpr a))), Fix (CastExpr ty (Fix (ParenExpr b))))) <$> choice x
        TernaryExpr c a b -> Just (c, a, b)
        _                 -> Nothing

    -- An expression that isn't on the parameters may have any value.
    orAlways ps e
        | changesNothing e, and [ Set.member v ps | Fix (VarExpr (L _ _ v)) <- subnodes e ] = e
        | otherwise = always

    pure' ls = changesNothing . expand ls

    -- Puts in the values of locals and of functions that are one expression.
    expand ls (Fix node) = case node of
        VarExpr (L _ _ v) | Just (Is x) <- Map.lookup v ls -> Fix (ParenExpr x)
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Just (params', e) <- Map.lookup f (envReturnsExpr env), length params' == length args ->
                Fix (ParenExpr (putIn (givenTo env params' (map (expand ls) args)) e))
        _ -> Fix (fmap (expand ls) node)
nullOnlyIf _ _ _ = Nothing

both :: Node -> Node -> Node
both a b
    | a == always = b
    | b == always = a
    | otherwise = Fix (BinaryExpr (Fix (ParenExpr a)) C.BopAnd (Fix (ParenExpr b)))

either' :: Node -> Node -> Node
either' a b
    | a == never = b
    | b == never = a
    | always `elem` [a, b] = always
    | otherwise = Fix (BinaryExpr (Fix (ParenExpr a)) C.BopOr (Fix (ParenExpr b)))

always, never, nullptr :: Node
always = Fix (LiteralExpr C.Bool (lexeme "true"))
never = Fix (LiteralExpr C.Bool (lexeme "false"))
nullptr = Fix (LiteralExpr C.ConstId (lexeme "nullptr"))

lexeme :: Text -> Lexeme Text
lexeme = L (C.AlexPn 0 0 0) C.IdVar

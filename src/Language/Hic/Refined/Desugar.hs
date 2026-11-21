{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Rewrites of the program the refined analyses look at, so that what they
-- know of a form written one way they also know of the same written
-- another.
module Language.Hic.Refined.Desugar
    ( desugar
    , inlineGetters
    , nameConditionCalls
    , unrollSmallLoops
    ) where

import           Data.Fix               (Fix (..), unFix)
import           Data.Map.Strict        (Map)
import qualified Data.Map.Strict        as Map
import           Data.Text              (Text)
import qualified Data.Text              as T
import           Language.Cimple        (Lexeme (..), NodeF (..))
import qualified Language.Cimple        as C
import           Language.Cimple.Pretty (showNodePlain)

-- | Every rewrite, in order.
desugar :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
desugar = unrollSmallLoops . nameConditionCalls . inlineGetters

-- | The most steps of a loop 'unrollSmallLoops' writes out.
mostUnrolled :: Int
mostUnrolled = 4

-- | Unroll a loop with a small number of steps known from the code (@j <
-- 2@, or the length of an array initialised earlier in the same block). The
-- counter must start at 0, go up by 1, and change nowhere else, and the
-- body must have no break or continue. Each copy of the body gets the
-- counter as a constant, so each step is analysed separately.
unrollSmallLoops :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
unrollSmallLoops files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    go (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (block Map.empty stmts))
        _                  -> Fix (fmap go node)
    -- Statements in order, with the arrays declared so far in the block.
    block _ [] = []
    block arrays (s : rest) = case unFix s of
        VarDeclStmt (Fix (VarDecl _ (L _ _ a) (_ : _))) (Just (Fix (InitialiserList xs))) ->
            go s : block (Map.insert a (length xs) arrays) rest
        ForStmt (Fix (VarDeclStmt (Fix (VarDecl ty lj@(L _ _ j) [])) (Just (Fix (LiteralExpr C.Int (L _ _ "0"))))))
                cond (Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ j'))))) body
            | j' == j
            , Just n <- steps arrays j cond
            , n <= mostUnrolled
            , free j body ->
                let body' = go body
                    one k = Fix (CompoundStmt
                        [ Fix (VarDeclStmt (Fix (VarDecl (Fix (TyConst ty)) lj []))
                              (Just (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger (T.pack (show k)))))))
                        , body' ])
                in Fix (CompoundStmt (map one [0 .. n - 1])) : block arrays rest
        _ -> go s : block arrays rest
    steps arrays j (Fix c) = case c of
        BinaryExpr (Fix (VarExpr (L _ _ j'))) C.BopLt bound | j' == j -> count arrays bound
        _                                                            -> Nothing
    count arrays (Fix b) = case b of
        LiteralExpr C.Int (L _ _ t) | [(n, "")] <- reads (T.unpack t) -> Just n
        BinaryExpr (Fix (SizeofExpr (Fix (VarExpr (L _ _ a)))))
                   C.BopDiv
                   (Fix (SizeofExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ a'))) (Fix (LiteralExpr C.Int (L _ _ "0")))))))
            | a == a' -> Map.lookup a arrays
        ParenExpr x -> count arrays x
        _ -> Nothing
    -- Nothing in it moves the counter or leaves the loop early.
    free j body = null
        [ ()
        | Fix n <- universe body
        , case n of
            Break                                            -> True
            Continue                                         -> True
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _         -> v == j
            UnaryExpr o (Fix (VarExpr (L _ _ v)))            -> v == j && o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
            _                                                -> False
        ]
    universe n@(Fix node) = n : concatMap universe node

-- | A call of a function that only gives back a field of what its one
-- parameter points to, given something that changes nothing, is that
-- field: @get_data(o)@ is @o->data@, the same each time.
inlineGetters :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
inlineGetters files = [ (path, map (fmap' expr) nodes) | (path, nodes) <- files ]
  where
    getters :: Map Text Text
    getters = Map.fromList
        [ (name, field)
        | (_, nodes) <- files
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) [Fix (VarDecl _ (L _ _ p) [])])) body) <- concatMap universe nodes
        , Fix (CompoundStmt [Fix (Return (Just e))]) <- [body]
        , Fix (PointerAccess (Fix (VarExpr (L _ _ p'))) (L _ _ field)) <- [unparen e]
        , p' == p
        ]
    unparen (Fix (ParenExpr x)) = unparen x
    unparen x                   = x
    -- Bottom up, so an argument is already rewritten.
    fmap' f (Fix node) = f (Fix (fmap (fmap' f) node))
    expr e@(Fix node) = case node of
        FunctionCall (Fix (VarExpr (L pos _ f))) [arg]
            | Just field <- Map.lookup f getters, plain arg -> Fix (PointerAccess arg (L pos C.IdVar field))
        _ -> e
    plain (Fix e) = case e of
        VarExpr{}         -> True
        ParenExpr x       -> plain x
        PointerAccess x _ -> plain x
        MemberAccess x _  -> plain x
        _                 -> False
    universe n@(Fix node) = n : concatMap universe node

-- | A condition that compares a call's result with something that changes
-- nothing is the same as one comparing a variable the result is kept in:
-- @if (i >= size(x))@ is @const uint32_t s = size(x); if (i >= s)@. The
-- operands of a comparison may be worked out in either order, so the call
-- may come first. The variable is named as the call is written. Only
-- where the call is compared with a variable.
nameConditionCalls :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
nameConditionCalls files = [ (path, map defn nodes) | (path, nodes) <- files ]
  where
    returns :: Map Text (C.Node (Lexeme Text))
    returns = Map.fromList
        [ (name, ret)
        | (_, nodes) <- files
        , n <- nodes
        , Fix (FunctionPrototype ret (L _ _ name) _) <- universe n
        , not (isVoid ret)
        ]
    defn n@(Fix node) = case node of
        FunctionDefn scope proto body -> Fix (FunctionDefn scope proto (stmt body))
        _ -> n
    stmt (Fix node) = case node of
        IfStmt c t e
            | Just (call, ret, c') <- named c ->
                let name = showNodePlain call
                    l = case call of
                        Fix (FunctionCall (Fix (VarExpr (L pos _ _))) _) -> L pos C.IdVar name
                        _                                                -> L (C.AlexPn 0 0 0) C.IdVar name
                    decl = Fix (VarDeclStmt (Fix (VarDecl (Fix (TyConst ret)) l [])) (Just call))
                in Fix (CompoundStmt [decl, Fix (IfStmt (c' (Fix (VarExpr l))) (stmt t) (stmt <$> e))])
        _ -> Fix (fmap stmt node)
    -- A comparison of a call of a function the program declares with
    -- something that changes nothing: the call, its type, and the
    -- condition with something else in its place.
    named (Fix c) = case c of
        ParenExpr x -> fmap (\(call, ret, k) -> (call, ret, Fix . ParenExpr . k)) (named x)
        BinaryExpr a op b | op `elem` comparisons -> case (callOf a, callOf b) of
            (Just ret, Nothing) | pure' b, variable b -> Just (a, ret, \v -> Fix (BinaryExpr v op b))
            (Nothing, Just ret) | pure' a, variable a -> Just (b, ret, \v -> Fix (BinaryExpr a op v))
            _                                         -> Nothing
        _ -> Nothing
    comparisons = [C.BopEq, C.BopNe, C.BopLt, C.BopLe, C.BopGt, C.BopGe]
    callOf (Fix e) = case e of
        FunctionCall (Fix (VarExpr (L _ _ f))) args | all pure' args -> Map.lookup f returns
        _                                                           -> Nothing
    -- Names a variable: a call compared with a number alone says what it
    -- did where it says it did, which is known as it's written.
    variable (Fix e) = case e of
        VarExpr{} -> True
        _         -> any variable e
    -- Changes nothing: no call, store or step.
    pure' (Fix e) = case e of
        VarExpr{}         -> True
        LiteralExpr{}     -> True
        SizeofExpr{}      -> True
        SizeofType{}      -> True
        ParenExpr x       -> pure' x
        CastExpr _ x      -> pure' x
        PointerAccess x _ -> pure' x
        MemberAccess x _  -> pure' x
        ArrayAccess x i   -> pure' x && pure' i
        UnaryExpr o x     -> o `notElem` [C.UopIncr, C.UopDecr] && pure' x
        BinaryExpr x _ y  -> pure' x && pure' y
        _                 -> False
    isVoid (Fix t) = case t of
        TyStd (L _ _ "void") -> True
        TyConst x            -> isVoid x
        _                    -> False
    universe n@(Fix node) = n : concatMap universe node

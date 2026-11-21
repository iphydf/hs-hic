{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Rewrites of the program the refined analyses look at, so that what they
-- know of a form written one way they also know of the same written
-- another.
module Language.Hic.Refined.Desugar
    ( desugar
    , inlineGetters
    , settleDefined
    , nameConditionCalls
    , unrollSmallLoops
    ) where

import           Data.Fix               (Fix (..), unFix)
import           Data.Map.Strict        (Map)
import qualified Data.Map.Strict        as Map
import qualified Data.Set               as Set
import           Data.Text              (Text)
import qualified Data.Text              as T
import           Language.Cimple        (Lexeme (..), NodeF (..))
import qualified Language.Cimple        as C
import           Language.Cimple.Pretty (showNodePlain)

-- | Every rewrite, in order.
desugar :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
desugar = unrollSmallLoops . nameConditionCalls . inlineGetters . storeInitialisers . settleDefined . dropDisabled

-- | Take out the code under @#if 0@. No build has it. The code under its
-- @#else@ stays.
dropDisabled :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
dropDisabled files =
    [ (path, if or [ off c | Fix (PreprocIf c _ _) <- concatMap directives nodes ] then block nodes else nodes)
    | (path, nodes) <- files
    ]
  where
    off (Fix c) = case c of
        ParenExpr x                   -> off x
        LiteralExpr C.Int (L _ _ "0") -> True
        _                             -> False
    block = concatMap one
    one n = case unFix n of
        PreprocIf c _ e | off c -> block (rest e)
        _                       -> [go n]
    rest e = case unFix e of
        PreprocElse xs         -> xs
        PreprocElif c thens e' -> [Fix (PreprocIf c thens e')]
        _                      -> [e]
    go (Fix node) = case node of
        CompoundStmt stmts      -> Fix (CompoundStmt (block stmts))
        ExternC decls           -> Fix (ExternC (block decls))
        PreprocIfdef l thens e  -> Fix (PreprocIfdef l (block thens) (go e))
        PreprocIfndef l thens e -> Fix (PreprocIfndef l (block thens) (go e))
        PreprocIf c thens e     -> Fix (PreprocIf c (block thens) (go e))
        PreprocElif c thens e   -> Fix (PreprocElif c (block thens) (go e))
        PreprocElse xs          -> Fix (PreprocElse (block xs))
        _                       -> Fix (fmap go node)

-- | The @#if@, @#ifdef@, @#ifndef@ and @#undef@ lines among declarations
-- and statements. None is inside an expression.
directives :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
directives n@(Fix node) = case node of
    PreprocIfdef _ thens e     -> n : concatMap directives thens ++ directives e
    PreprocIfndef _ thens e    -> n : concatMap directives thens ++ directives e
    PreprocIf _ thens e        -> n : concatMap directives thens ++ directives e
    PreprocElif _ thens e      -> concatMap directives thens ++ directives e
    PreprocElse xs             -> concatMap directives xs
    PreprocUndef{}             -> [n]
    PreprocScopedDefine _ xs u -> u : concatMap directives xs
    ExternC xs                 -> concatMap directives xs
    Commented _ x              -> directives x
    FunctionDefn _ _ body      -> directives body
    CompoundStmt xs            -> concatMap directives xs
    IfStmt _ t e               -> directives t ++ maybe [] directives e
    WhileStmt _ b              -> directives b
    DoWhileStmt b _            -> directives b
    ForStmt _ _ _ b            -> directives b
    SwitchStmt _ cases         -> concatMap directives cases
    Case _ s                   -> directives s
    Default s                  -> directives s
    Label _ s                  -> directives s
    _                          -> []

-- | Take the branch of an @#ifdef@ that a file always has. The macro is
-- defined with no value earlier in the file, or in a header the file
-- includes by name. The definition is outside every @#if@ but the guard
-- of its header, and nothing in the program undefines the macro. An
-- @#ifndef@ on such a macro takes its other branch.
settleDefined :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
settleDefined files =
    [ (path, if any (uncurry (has defs)) tested then block defs nodes else nodes)
    | ((path, nodes), tested) <- zip files tests
    , let defs = always nodes
    ]
  where
    -- The macros each file tests, and those the program undefines.
    tests = [ [ (x, o) | Fix n <- concatMap directives nodes, Just (L (C.AlexPn o _ _) _ x) <- [testOf n] ] | (_, nodes) <- files ]
    testOf = \case
        PreprocIfdef l _ _  -> Just l
        PreprocIfndef l _ _ -> Just l
        _                   -> Nothing
    undefined'
        | all null tests = Set.empty
        | otherwise = Set.fromList [ x | (_, nodes) <- files, Fix (PreprocUndef (L _ _ x)) <- concatMap directives nodes ]
    -- The nodes of a file outside every @#if@ but its guard. Those in
    -- @extern "C"@ are among them, and those with a comment.
    top nodes = concat
        [ n : case unFix n of
            PreprocIfndef (L _ _ g) body _ | or [ g' == g | Fix (PreprocDefine (L _ _ g')) <- body ] -> top body
            ExternC body                                                                             -> top body
            Commented _ x                                                                            -> top [x]
            _                                                                                        -> []
        | n <- nodes ]
    definesOf nodes = [ (x, o) | Fix (PreprocDefine (L (C.AlexPn o _ _) _ x)) <- top nodes, Set.notMember x undefined' ]
    -- The macros each header defines. The key is the name of the file
    -- without the directory. If two headers have the same name, neither
    -- is in the map.
    byName = Map.mapMaybe id $ Map.fromListWith (\_ _ -> Nothing)
        [ (baseName (T.pack path), Just (map fst (definesOf nodes))) | (path, nodes) <- files ]
    baseName = snd . T.breakOnEnd "/"
    -- The macros a file has, each with where it has it from (0 for one
    -- from a header).
    always nodes = Map.fromListWith min $ definesOf nodes ++
        [ (x, 0)
        | Fix (PreprocInclude (L _ _ inc)) <- top nodes
        , x <- Map.findWithDefault [] (baseName (T.dropAround (== '"') inc)) byName
        ]
    has defs x o = maybe False (< o) (Map.lookup x defs)
    block defs = concatMap (one defs)
    one defs n = case unFix n of
        PreprocIfdef (L (C.AlexPn o _ _) _ x) thens _ | has defs x o -> block defs thens
        PreprocIfndef (L (C.AlexPn o _ _) _ x) _ (Fix (PreprocElse xs)) | has defs x o -> block defs xs
        _ -> [go defs n]
    go defs (Fix node) = case node of
        CompoundStmt stmts      -> Fix (CompoundStmt (block defs stmts))
        ExternC decls           -> Fix (ExternC (block defs decls))
        PreprocIfdef l thens e  -> Fix (PreprocIfdef l (block defs thens) (go defs e))
        PreprocIfndef l thens e -> Fix (PreprocIfndef l (block defs thens) (go defs e))
        PreprocIf c thens e     -> Fix (PreprocIf c (block defs thens) (go defs e))
        PreprocElif c thens e   -> Fix (PreprocElif c (block defs thens) (go defs e))
        PreprocElse xs          -> Fix (PreprocElse (block defs xs))
        _                       -> Fix (fmap (go defs) node)

-- | Follow the list a struct variable starts with by a store of each
-- value to its field:
--
-- struct Ctx ctx = {buf, 8, 0};
-- ctx.buf = buf;
-- ctx.size = 8;
-- ctx.used = 0;
--
-- The stores change nothing, so what the analyses know of stores they know
-- of the list. Only for values that are a number or a pointer and change
-- nothing, in fields that are one too.
storeInitialisers :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
storeInitialisers files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    structs = Map.fromList (concatMap fieldsOf (concatMap universe (concatMap snd files)))
    fieldsOf (Fix node) = case node of
        Typedef (Fix (Struct _ members)) (L _ _ name) _ -> [(name, map field members)]
        Struct (L _ _ tag) members                      -> [(tag, map field members)]
        _                                               -> []
    -- Get the name of a number or pointer field.
    field (Fix (MemberDecl (Fix (VarDecl ty (L _ _ f) [])) Nothing)) | scalar ty = Just f
    field _ = Nothing
    scalar (Fix ty) = case ty of
        TyConst t    -> scalar t
        TyNonnull t  -> scalar t
        TyNullable t -> scalar t
        TyPointer _  -> True
        TyStd _      -> True
        _            -> False
    typeName (Fix ty) = case ty of
        TyConst t                  -> typeName t
        TyStruct (L _ _ name)      -> Just name
        TyUserDefined (L _ _ name) -> Just name
        _                          -> Nothing
    go (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (concatMap (\s -> go s : stores s) stmts))
        _                  -> Fix (fmap go node)
    stores (Fix (VarDeclStmt (Fix (VarDecl ty x@(L p _ v) [])) (Just (Fix (InitialiserList es)))))
        | Just fs <- typeName ty >>= (`Map.lookup` structs)
        , length es <= length fs
        , Just named <- sequence (take (length es) fs)
        , all (plain v) es
        , not (all zero es) =
            [ Fix (ExprStmt (Fix (AssignExpr (Fix (MemberAccess (Fix (VarExpr x)) (L p C.IdVar f))) C.AopEq e)))
            | (f, e) <- zip named es ]
    stores _ = []
    zero (Fix (LiteralExpr C.Int (L _ _ "0")))           = True
    zero (Fix (LiteralExpr C.ConstId (L _ _ "nullptr"))) = True
    zero _                                               = False
    -- Check that the value has no call, store or list in it, and doesn't
    -- read the variable.
    plain v e = null
        [ ()
        | Fix n <- universe e
        , case n of
            FunctionCall{}     -> True
            AssignExpr{}       -> True
            InitialiserList{}  -> True
            CompoundLiteral{}  -> True
            UnaryExpr o _      -> o `elem` [C.UopIncr, C.UopDecr]
            VarExpr (L _ _ v') -> v' == v
            _                  -> False
        ]
    universe n@(Fix node) = n : concatMap universe node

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

{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Source-to-source desugaring passes run before the refined analyses.
-- Each pass lowers a syntactic construct into an equivalent simpler form so
-- downstream analyses only need to handle the core forms (for example,
-- inlining getter calls to field accesses and expanding statement macros).
module Language.Hic.Refined.Desugar
    ( desugar
    , inlineGetters
    , settleDefined
    , nameConditionCalls
    , unrollSmallLoops
    , writeOutMacros
    ) where

import qualified Control.Monad.State    as State
import           Data.Bifunctor         (bimap)
import           Data.Fix               (Fix (..), unFix)
import           Data.Map.Strict        (Map)
import qualified Data.Map.Strict        as Map
import qualified Data.Set               as Set
import           Data.Text              (Text)
import qualified Data.Text              as T
import           Language.Cimple        (Lexeme (..), NodeF (..))
import qualified Language.Cimple        as C
import           Language.Cimple.Pretty (showNodePlain)

-- | Apply all desugaring passes in order.
desugar :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
desugar = unrollSmallLoops . nameConditionCalls . inlineGetters . storeInitialisers . settleDefined . writeOutMacros . splitBuilds . dropDisabled

-- | Expand statement-macro calls in place, substituting arguments for
-- parameters. Only expands macros whose body assigns, increments/decrements,
-- takes an address, dereferences, indexes an array, or accesses a pointer
-- member, since a regular function call cannot perform those operations
-- directly on a caller's argument (for example,
-- @VALUE_MEMBER(data, temp->status);@ advances @data@).
--
-- Uses the most recent active definition earlier in the same file (respecting
-- @#undef@ and non-statement redefinitions), or falls back to a program-wide
-- definition when the macro is defined exactly once. Expanded nodes inherit
-- the call site's source position.
writeOutMacros :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
writeOutMacros files = [ (path, State.evalState (traverse go nodes) global) | (path, nodes) <- files ]
  where
    defined = [ (name, (params, body)) | (_, nodes) <- files, Fix (PreprocDefineMacro (L _ _ name) params (Fix (MacroBodyStmt body))) <- concatMap universe nodes ]
    counts = Map.fromListWith (+) [ (name, 1 :: Int) | (_, nodes) <- files, Fix (PreprocDefineMacro (L _ _ name) _ _) <- concatMap universe nodes ]
    global = Map.fromList [ d | d@(name, _) <- defined, Map.lookup name counts == Just 1 ]
    go :: C.Node (Lexeme Text) -> State.State (Map Text ([C.Node (Lexeme Text)], C.Node (Lexeme Text))) (C.Node (Lexeme Text))
    go n@(Fix node) = case node of
        PreprocDefineMacro (L _ _ name) params (Fix (MacroBodyStmt body)) -> n <$ State.modify (Map.insert name (params, body))
        PreprocDefineMacro (L _ _ name) _ _ -> n <$ State.modify (Map.delete name)
        PreprocUndef (L _ _ name) -> n <$ State.modify (Map.delete name)
        ExprStmt (Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L pos _ name))) args)) -> do
            current <- State.get
            case Map.lookup name current of
                Just (params, body)
                    | names <- [ p | Fix (MacroParam (L _ _ p)) <- params ]
                    , length names == length params, length names == length args
                    , doesMore body ->
                        -- Recursively expand nested macro calls in the body.
                        go (putIn (Map.fromList (zip names args)) (moved pos body))
                _ -> Fix <$> traverse go node
        _ -> Fix <$> traverse go node
    moved pos (Fix node) = Fix (bimap (\(L _ c t) -> L pos c t) (moved pos) node)
    putIn given (Fix node) = case node of
        VarExpr (L _ _ v) | Just a <- Map.lookup v given -> bracketed a
        _                                                -> Fix (fmap (putIn given) node)
    bracketed a = case unFix a of
        VarExpr{}     -> a
        LiteralExpr{} -> a
        ParenExpr{}   -> a
        _             -> Fix (ParenExpr a)
    doesMore body = or
        [ case unFix x of
            AssignExpr{}    -> True
            UnaryExpr o _   -> o `elem` [C.UopIncr, C.UopDecr, C.UopAddress, C.UopDeref]
            ArrayAccess{}   -> True
            PointerAccess{} -> True
            _               -> False
        | x <- universe body ]
    universe n@(Fix node) = n : concatMap universe node

-- | Split a function whose body contains @#ifdef@ or @#ifndef@ directives on
-- a macro that also gates struct fields into two definitions: one under
-- @#ifdef@ (macro defined) and one under @#else@ (macro undefined). Each
-- build then pairs a consistent set of struct fields with the matching
-- statements, never mixing both sides.
splitBuilds :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
splitBuilds files = [ (path, map top nodes) | (path, nodes) <- files ]
  where
    macros = Set.fromList
        [ m
        | (_, nodes) <- files, Fix (Struct _ members) <- concatMap universe nodes
        , d <- concatMap directives members, Just (L _ _ m) <- [macroOf d]
        ]
    macroOf (Fix d) = case d of
        PreprocIfdef l _ _  -> Just l
        PreprocIfndef l _ _ -> Just l
        _                   -> Nothing
    top n@(Fix node) = case node of
        FunctionDefn scope proto body
            | l@(L _ _ m) : _ <- [ l | d <- directives body, Just l@(L _ _ x) <- [macroOf d], Set.member x macros ] ->
                let build on = top (Fix (FunctionDefn scope proto (only m on body)))
                in Fix (PreprocIfdef l [build True] (Fix (PreprocElse [build False])))
        FunctionDefn{} -> n
        _ -> Fix (fmap top node)
    -- Keep only the branch where macro m is defined (on = True) or
    -- undefined (on = False).
    only m on = go
      where
        block = concatMap one
        one n = case unFix n of
            PreprocIfdef (L _ _ x) thens e | x == m  -> block (if on then thens else rest e)
            PreprocIfndef (L _ _ x) thens e | x == m -> block (if on then rest e else thens)
            _                                        -> [go n]
        rest e = case unFix e of
            PreprocElse xs         -> xs
            PreprocElif c thens e' -> [Fix (PreprocIf c thens e')]
            _                      -> [e]
        go (Fix node) = case node of
            CompoundStmt stmts      -> Fix (CompoundStmt (block stmts))
            PreprocIfdef l thens e  -> Fix (PreprocIfdef l (block thens) (go e))
            PreprocIfndef l thens e -> Fix (PreprocIfndef l (block thens) (go e))
            PreprocIf c thens e     -> Fix (PreprocIf c (block thens) (go e))
            PreprocElif c thens e   -> Fix (PreprocElif c (block thens) (go e))
            PreprocElse xs          -> Fix (PreprocElse (block xs))
            _                       -> Fix (fmap go node)
    universe n@(Fix node) = n : concatMap universe node

-- | Remove dead code guarded by @#if 0@, keeping any @#else@ branch and
-- promoting any @#elif@ branch to @#if@.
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

-- | Collect all @#if@, @#ifdef@, @#ifndef@, and @#undef@ directives among
-- declarations and statements (directives do not appear inside expressions).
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

-- | Simplify @#ifdef@ directives whose macro is unconditionally defined
-- earlier in the same file (via valueless @#define M@) or in an included
-- header matched by basename. Only definitions outside @#if@ blocks (other
-- than a header's include guard) count, and only if the macro is never
-- @#undef@ed anywhere in the program. An @#ifndef@ on such a macro with an
-- @#else@ branch is replaced by its @#else@ branch.
settleDefined :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
settleDefined files =
    [ (path, if any (uncurry (has defs)) tested then block defs nodes else nodes)
    | ((path, nodes), tested) <- zip files tests
    , let defs = always nodes
    ]
  where
    -- Macros tested by #ifdef/#ifndef in each file, and macros undefined
    -- anywhere in the program.
    tests = [ [ (x, o) | Fix n <- concatMap directives nodes, Just (L (C.AlexPn o _ _) _ x) <- [testOf n] ] | (_, nodes) <- files ]
    testOf = \case
        PreprocIfdef l _ _  -> Just l
        PreprocIfndef l _ _ -> Just l
        _                   -> Nothing
    undefined'
        | all null tests = Set.empty
        | otherwise = Set.fromList [ x | (_, nodes) <- files, Fix (PreprocUndef (L _ _ x)) <- concatMap directives nodes ]
    -- Top-level nodes outside any #if except the file's include guard,
    -- descending into extern "C" blocks and commented declarations.
    top nodes = concat
        [ n : case unFix n of
            PreprocIfndef (L _ _ g) body _ | or [ g' == g | Fix (PreprocDefine (L _ _ g')) <- body ] -> top body
            ExternC body                                                                             -> top body
            Commented _ x                                                                            -> top [x]
            _                                                                                        -> []
        | n <- nodes ]
    definesOf nodes = [ (x, o) | Fix (PreprocDefine (L (C.AlexPn o _ _) _ x)) <- top nodes, Set.notMember x undefined' ]
    -- Unconditional macros defined by each file, keyed by basename. Files
    -- sharing a basename are excluded to avoid ambiguity.
    byName = Map.mapMaybe id $ Map.fromListWith (\_ _ -> Nothing)
        [ (baseName (T.pack path), Just (map fst (definesOf nodes))) | (path, nodes) <- files ]
    baseName = snd . T.breakOnEnd "/"
    -- Unconditional macros in scope for a file, mapped to their byte offset
    -- (0 for definitions from included headers).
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

-- | Follow a struct variable's initialiser list with explicit field
-- assignments so downstream analyses can handle it using their normal
-- assignment logic:
--
-- @
-- struct Ctx ctx = {buf, 8, 0};
-- ctx.buf = buf;
-- ctx.size = 8;
-- ctx.used = 0;
-- @
--
-- Only applies when every initialised field has a scalar (standard or
-- pointer) non-bitfield type, every initialiser expression is
-- side-effect-free and does not reference the variable itself, and the
-- initialiser list is not all zeroes (@0@ / @nullptr@).
storeInitialisers :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
storeInitialisers files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    structs = Map.fromList (concatMap fieldsOf (concatMap universe (concatMap snd files)))
    fieldsOf (Fix node) = case node of
        Typedef (Fix (Struct _ members)) (L _ _ name) _ -> [(name, map field members)]
        Struct (L _ _ tag) members                      -> [(tag, map field members)]
        _                                               -> []
    -- Extract the name of a scalar (standard or pointer) non-bitfield field.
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
    -- Check that the expression has no side effects (calls, assignments,
    -- increments/decrements), no nested initialisers or compound literals,
    -- and does not reference the variable being declared.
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

-- | Maximum iteration count that 'unrollSmallLoops' will unroll.
mostUnrolled :: Int
mostUnrolled = 4

-- | Unroll a @for@ loop with a small statically known trip count (at most
-- 'mostUnrolled'), where the bound is either an integer literal (@j < 2@)
-- or @sizeof(a) / sizeof(a[0])@ for an array initialised earlier in the
-- same block. The counter must start at 0, increment by 1 in the step, and
-- never be modified or have its address taken in the body, and the body
-- must not contain @break@ or @continue@. Each unrolled copy binds the
-- counter as a @const@ literal so each iteration is analysed separately.
unrollSmallLoops :: [(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])]
unrollSmallLoops files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    go (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (block Map.empty stmts))
        _                  -> Fix (fmap go node)
    -- Process statements in order, tracking sizes of initialised local arrays.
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
    -- True if the body neither mutates (or takes the address of) j nor exits
    -- early via break/continue.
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

-- | Inline calls to trivial getter functions into direct field accesses:
-- @get_data(o)@ becomes @o->data@. A getter is a single-parameter function
-- whose body is simply @return p->field;@. Only calls whose argument is a
-- plain variable or field-access chain (possibly parenthesised) are inlined.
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
    -- Rewrite bottom-up so nested getter calls in arguments are inlined first.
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

-- | Hoist a function call out of an @if@ comparison into a @const@ local
-- variable so analyses treat its result like any other variable:
-- @if (i >= size(x))@ becomes @const uint32_t s = size(x); if (i >= s)@
-- (using the printed call text as the variable name).
--
-- Only applies when the callee is a declared non-void function called with
-- pure arguments and compared against a pure expression containing at least
-- one variable. Either operand may be the call; hoisting it first is valid
-- because C leaves the evaluation order of comparison operands unspecified.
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
    -- Match a comparison where one operand is a call to a declared non-void
    -- function (with pure arguments) and the other is a pure expression
    -- containing at least one variable. Returns the call, its return type,
    -- and a builder that substitutes a replacement into the comparison.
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
    -- Check whether an expression references a variable. Comparisons of a
    -- call against a constant alone are left intact because downstream
    -- analyses handle those conditions directly.
    variable (Fix e) = case e of
        VarExpr{} -> True
        _         -> any variable e
    -- True if the expression is side-effect-free (no calls, assignments, or
    -- increments/decrements).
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

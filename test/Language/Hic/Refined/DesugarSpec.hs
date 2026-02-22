{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.DesugarSpec (spec) where

import           Control.Exception                   (evaluate)
import           Data.Fix                            (Fix (..))
import           Data.Text                           (Text)
import qualified Data.Text                           as T
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Cimple.Pretty              (showNodePlain)
import qualified Language.Cimple.Program             as C
import           Language.Hic.Core.Errors            (ErrorInfo (..),
                                                      NullUse (..),
                                                      TypeError (..))
import           Language.Hic.Refined.BufferSize     (analyseBufferSizes)
import           Language.Hic.Refined.BufferSize.Env (subnodes)
import           Language.Hic.Refined.Desugar        (desugar, distinctLocals,
                                                      inlineGetters,
                                                      nameConditionCalls,
                                                      pointerParams,
                                                      settleDefined,
                                                      unreadMacros,
                                                      unrollSmallLoops,
                                                      writeOutMacros)
import           Language.Hic.Refined.Nullability    (checkNullability)
import           Language.Hic.TestUtils              (mustParseFiles,
                                                      mustParseNodes)
import           System.Timeout                      (timeout)
import           Test.Hspec

runPass
    :: ([(FilePath, [C.Node (Lexeme Text)])] -> [(FilePath, [C.Node (Lexeme Text)])])
    -> [Text] -> IO [C.Node (Lexeme Text)]
runPass pass code = do
    nodes <- mustParseNodes code
    case lookup "test.c" (pass [("test.c", nodes)]) of
        Just out -> return out
        Nothing  -> fail "missing test.c"

allNodes :: [C.Node (Lexeme Text)] -> [C.Node (Lexeme Text)]
allNodes = concatMap subnodes

hasFor :: [C.Node (Lexeme Text)] -> Bool
hasFor ns = not $ null [ () | Fix ForStmt{} <- allNodes ns ]

rendered :: [C.Node (Lexeme Text)] -> Text
rendered = T.unlines . map showNodePlain

nullErrors :: [Text] -> IO [Text]
nullErrors code = do
    nodes <- mustParseNodes code
    let files = [("test.c", nodes)]
        sizes = analyseBufferSizes files
    return [ showErr (errType ei) | ei <- checkNullability sizes files ]
  where
    showErr (MayBeNull what Dereferenced _) = "deref " <> what
    showErr (MayBeNull what (StoredIn f) _) = "store " <> what <> " in " <> f
    showErr e                               = T.pack (show e)

spec :: Spec
spec = describe "Desugar" $ do
    describe "unrollSmallLoops" $ do
        it "does not unroll a loop over an explicitly sized partially initialised array" $ do
            out <- runPass unrollSmallLoops
                [ "int f(void) {"
                , "  int a[10] = {1, 2};"
                , "  int s = 0;"
                , "  for (size_t i = 0; i < sizeof(a) / sizeof(a[0]); ++i) { s += a[i]; }"
                , "  return s;"
                , "}"
                ]
            hasFor out `shouldBe` True

        it "does not unroll a loop containing a label" $ do
            out <- runPass unrollSmallLoops
                [ "int f(int x) {"
                , "  for (int i = 0; i < 2; ++i) { HERE: ++x; }"
                , "  return x;"
                , "}"
                ]
            hasFor out `shouldBe` True

        it "does not unroll a loop containing a goto" $ do
            out <- runPass unrollSmallLoops
                [ "int f(int x) {"
                , "  for (int i = 0; i < 2; ++i) { if (x > 0) { goto DONE; } ++x; }"
                , "DONE:"
                , "  return x;"
                , "}"
                ]
            hasFor out `shouldBe` True

        it "does not unroll a loop with a bool counter" $ do
            out <- runPass unrollSmallLoops
                [ "int f(int x) {"
                , "  for (bool i = 0; i < 2; ++i) { ++x; }"
                , "  return x;"
                , "}"
                ]
            hasFor out `shouldBe` True

        it "still unrolls a loop over an unsized initialised array" $ do
            out <- runPass unrollSmallLoops
                [ "int f(void) {"
                , "  const int a[] = {1, 2};"
                , "  int s = 0;"
                , "  for (size_t i = 0; i < sizeof(a) / sizeof(a[0]); ++i) { s += a[i]; }"
                , "  return s;"
                , "}"
                ]
            hasFor out `shouldBe` False

    describe "splitBuilds" $ do
        it "terminates when a struct-gating #ifdef is wrapped in a comment" $ do
            res <- timeout 2000000 $ do
                out <- runPass desugar
                    [ "struct Rec {"
                    , "#ifdef M"
                    , "  int a;"
                    , "#endif /* M */"
                    , "  int b;"
                    , "};"
                    , "int f(const struct Rec *_Nonnull s, int c) {"
                    , "  /* branch */"
                    , "#ifdef M"
                    , "  return s->a;"
                    , "#else"
                    , "  return s->b;"
                    , "#endif /* M */"
                    , "}"
                    ]
                evaluate (length out)
            res `shouldNotBe` Nothing

    describe "inlineGetters" $ do
        it "does not inline when shadowed by a function-pointer parameter" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { int x; } Rec;"
                , "typedef int get_cb(const Rec *_Nonnull s);"
                , "int get(const Rec *_Nonnull s) { return s->x; }"
                , "int use(const Rec *_Nonnull s, get_cb *_Nonnull get) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` [()]

        it "does not inline a narrowing getter" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { uint32_t big; } Rec;"
                , "uint8_t get(const Rec *_Nonnull s) { return s->big; }"
                , "uint8_t use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` [()]

        it "does not inline a signedness-changing getter" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { uint32_t u; } Rec;"
                , "int get(const Rec *_Nonnull s) { return s->u; }"
                , "int use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` [()]

        it "does not inline a getter that changes pointer nullability" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { int *_Nullable p; } Rec;"
                , "int *_Nonnull get(const Rec *_Nonnull s) { return s->p; }"
                , "int *_Nonnull use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` [()]

        it "still inlines a getter with matching field and return types" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { int x; } Rec;"
                , "int get(const Rec *_Nonnull s) { return s->x; }"
                , "int use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` []

        it "inlines a getter whose header prototype supplies the matching _Nullable qualifier" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { const uint8_t *_Nullable p; } Rec;"
                , "const uint8_t *_Nullable get(const Rec *_Nonnull s);"
                , "const uint8_t *get(const Rec *s) { return s->p; }"
                , "const uint8_t *_Nullable use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` []

        it "does not inline a getter whose header prototype conflicts with field nullability" $ do
            out <- runPass inlineGetters
                [ "typedef struct Rec { const uint8_t *_Nullable p; } Rec;"
                , "const uint8_t *_Nonnull get(const Rec *_Nonnull s);"
                , "const uint8_t *get(const Rec *s) { return s->p; }"
                , "const uint8_t *_Nonnull use(const Rec *_Nonnull s) { return get(s); }"
                ]
            [ () | Fix (FunctionCall (Fix (VarExpr (L _ _ "get"))) [_]) <- allNodes out ] `shouldBe` [()]

    describe "storeInitialisers" $ do
        it "zero-initialises trailing omitted scalar fields so nullability catches null storage" $
            nullErrors
                [ "typedef struct Rec { int x; int *_Nonnull p; } Rec;"
                , "int f(void) { Rec s = { 1 }; return *s.p; }"
                ] `shouldReturn` ["store nullptr in s.p"]

        it "does not expand a struct with conflicting #ifdef definitions" $ do
            out <- runPass desugar
                [ "#ifdef USE_ALT"
                , "typedef struct Rec { int a; } Rec;"
                , "#else"
                , "typedef struct Rec { int b; } Rec;"
                , "#endif /* USE_ALT */"
                , "int f(void) { Rec s = { 1 }; return s.b; }"
                ]
            [ () | Fix (AssignExpr _ C.AopEq _) <- allNodes out ] `shouldBe` []

    describe "distinctLocals" $ do
        let declared out = [ v | Fix (VarDecl _ (L _ _ v) _) <- allNodes [ body | Fix (FunctionDefn _ _ body) <- out ] ]

        it "tells locals of different types in separate blocks apart" $ do
            out <- runPass distinctLocals
                [ "int f(int k) {"
                , "  if (k > 3) { uint8_t n = 1; return n; }"
                , "  if (k > 2) { int n = 2; return n; }"
                , "  if (k > 1) { const uint8_t n = 3; return n; }"
                , "  return 0;"
                , "}"
                ]
            declared out `shouldBe` ["n", "n₁", "n"]
            [ v | Fix (Return (Just (Fix (VarExpr (L _ _ v))))) <- allNodes out ] `shouldBe` ["n", "n₁", "n"]

        it "keeps the name of loop counters of the same type" $ do
            out <- runPass distinctLocals
                [ "int f(int n) {"
                , "  int s = 0;"
                , "  for (int i = 0; i < n; ++i) { s += i; }"
                , "  for (int i = 0; i < n; ++i) { s += i; }"
                , "  return s;"
                , "}"
                ]
            declared out `shouldBe` ["s", "i", "i"]

        it "tells a local apart from what it hides" $ do
            out <- runPass distinctLocals
                [ "int len(void) { return 1; }"
                , "int f(int n) {"
                , "  int s = n;"
                , "  for (int n = 0; n < s; ++n) { int s = n; int len = s; s = len; }"
                , "  return s + n + len();"
                , "}"
                ]
            declared out `shouldBe` ["s", "n₁", "s₁", "len₁"]
            last [ showNodePlain e | Fix (Return (Just e)) <- allNodes out ] `shouldBe` "s + n + len()"

        it "tells a parameter apart from a function it hides" $ do
            out <- runPass distinctLocals
                [ "int len(void);"
                , "int f(int len);"
                , "int f(int len) { if (len > 3) { int len = 2; return len; } return len; }"
                ]
            [ v | Fix (FunctionPrototype _ _ params) <- allNodes out, Fix (VarDecl _ (L _ _ v) _) <- params ] `shouldBe` ["len₁", "len₁"]
            [ v | Fix (Return (Just (Fix (VarExpr (L _ _ v))))) <- allNodes out ] `shouldBe` ["len₂", "len₁"]

        it "tells arrays apart whose size isn't in their type" $ do
            out <- runPass distinctLocals
                [ "int f(int n) {"
                , "  if (n > 3) { const int a[] = {1, 2}; return a[0]; }"
                , "  const int a[] = {1, 2, 3};"
                , "  return a[2];"
                , "}"
                ]
            declared out `shouldBe` ["a", "a₁"]

        it "takes a variable declared in both branches of an #ifdef to be one" $ do
            out <- runPass distinctLocals
                [ "int f(int k) {"
                , "  if (k > 3) { uint8_t n = 1; return n; }"
                , "#ifdef WIDE"
                , "  int n = 1;"
                , "#else"
                , "  int16_t n = 2;"
                , "#endif /* WIDE */"
                , "  return n;"
                , "}"
                ]
            declared out `shouldBe` ["n", "n₁", "n₁"]
            [ v | Fix (Return (Just (Fix (VarExpr (L _ _ v))))) <- allNodes out ] `shouldBe` ["n", "n₁"]

        it "reports with the name as written" $
            nullErrors
                [ "int f(int k) {"
                , "  if (k > 3) { int p = 1; return p; }"
                , "  int *p = nullptr;"
                , "  return *p;"
                , "}"
                ] `shouldReturn` ["deref p"]

    describe "pointerParams" $
        it "takes the size of a parameter written as an array to be that of a pointer" $ do
            out <- runPass pointerParams
                [ "int f(uint8_t a[4]) { uint8_t b[4] = {0}; return sizeof(a) + sizeof(b) + sizeof(a[0]); }" ]
            [ showNodePlain e | Fix (Return (Just e)) <- allNodes out ] `shouldBe` ["sizeof(uint8_t*) + sizeof(b) + sizeof(a[0])"]

    describe "writeOutMacros" $ do
        let written code = do
                out <- runPass writeOutMacros code
                return [ showNodePlain e | Fix (FunctionDefn _ _ body) <- out, Fix (ExprStmt e) <- allNodes [body] ]

        it "expands a macro that only makes calls" $
            written
                [ "#define DROP(x) do { free(x); } while (0)"
                , "void g(int *_Nullable p) { DROP(p); }"
                ] `shouldReturn` ["free(p)"]

        it "expands a macro that is a call" $
            written
                [ "#define TWICE(n) id(n * 2)"
                , "int id(int n);"
                , "void g(int n) { n = TWICE(n) + 1; }"
                ] `shouldReturn` ["n = id(n * 2) + 1"]

        it "expands a call of the macro in its own argument" $
            written
                [ "#define NEXT(n) id(n)"
                , "int id(int n);"
                , "void g(int n) { n = NEXT(NEXT(n)); }"
                ] `shouldReturn` ["n = id(id(n))"]

        it "groups an argument as the preprocessor does" $ do
            out <- runPass writeOutMacros
                [ "#define MAKE(p, n) do { p = n * 2; } while (0)"
                , "void g(int p) { MAKE(p, 10 + 4); }"
                ]
            [ (showNodePlain a, showNodePlain b) | Fix (FunctionDefn _ _ body) <- out, Fix (BinaryExpr a C.BopPlus b) <- allNodes [body] ] `shouldBe` [("10", "4 * 2")]

        it "puts arguments in for the names of fields" $
            written
                [ "#define UNSET(o, field) do { o->field = 0; } while (0)"
                , "typedef struct Foo { int field; int d; } Foo;"
                , "void g(Foo *_Nonnull f) { UNSET(f, d); }"
                ] `shouldReturn` ["f->d = 0"]

        it "puts in every argument for the dots" $
            written
                [ "#define TELL(f, ...) do { f = tell(f, __VA_ARGS__, 1); } while (0)"
                , "#define TELL_IT(f, ...) TELL(f, __VA_ARGS__)"
                , "int tell(int f, int a, int b, int c);"
                , "void g(int n) { TELL_IT(n, n + 1, 2); }"
                ] `shouldReturn` ["n = tell(n, (n + 1), 2, 1)"]

        it "keeps a minus in front of a negative number apart" $ do
            out <- runPass writeOutMacros
                [ "#define SUBTRACT(n, a, b) do { n = -b + a; } while (0)"
                , "void g(int n, int k) { SUBTRACT(n, k * 2, -1); }"
                ]
            [ () | Fix (UnaryExpr C.UopDecr _) <- allNodes out ] `shouldBe` []

        it "keeps a break in the loop of the macro" $ do
            out <- runPass writeOutMacros
                [ "#define STOP(c) do { if (c) { break; } } while (0)"
                , "void g(int n) { while (n > 0) { STOP(n == 2); --n; } }"
                ]
            length [ () | Fix (FunctionDefn _ _ body) <- out, Fix DoWhileStmt{} <- allNodes [body] ] `shouldBe` 1

        it "gives equal statements of a macro different positions" $ do
            out <- runPass writeOutMacros
                [ "#define TWICE(n) do { ++n; ++n; } while (0)"
                , "void g(int x) { TWICE(x); }"
                ]
            case [ s | Fix (FunctionDefn _ _ body) <- out, s@(Fix (ExprStmt _)) <- allNodes [body] ] of
                [a, b] -> do
                    a `shouldNotBe` b
                    C.removeSloc a `shouldBe` C.removeSloc b
                ss     -> expectationFailure (show (length ss) <> " statements")

        it "terminates on a directly recursive statement macro" $ do
            nodes <- mustParseNodes
                [ "#define F(x) do { ++x; F(x); } while (0)"
                , "void g(int x) { F(x); }"
                ]
            res <- timeout 1000000 (evaluate (T.length (rendered . concatMap snd $ writeOutMacros [("test.c", nodes)])))
            res `shouldNotBe` Nothing

        it "does not leak a macro definition across #ifdef/#else or past #endif" $ do
            out <- runPass writeOutMacros
                [ "#ifdef HAS_FOO"
                , "#define M(v) do { v = 1; } while (0)"
                , "#else"
                , "#define M(v) do { v = 2; } while (0)"
                , "#endif /* HAS_FOO */"
                , "void g(int x) {"
                , "  M(x);"
                , "}"
                ]
            [ () | Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ "M"))) [_]) <- allNodes out ] `shouldBe` [()]

        it "does not expand a macro before its #define" $ do
            out <- runPass writeOutMacros
                [ "void g(int x) { M(x); }"
                , "#define M(v) do { v = 1; } while (0)"
                ]
            [ () | Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ "M"))) [_]) <- allNodes out ] `shouldBe` [()]

    describe "settleDefined" $ do
        it "does not settle #ifdef before the #include that defines it" $ do
            prog <- mustParseFiles
                [ ("a.h", ["#ifndef HDR_A_H", "#define HDR_A_H", "#define HAS_FOO", "#endif /* HDR_A_H */"])
                , ("a.c", ["#ifdef HAS_FOO", "int x(void) { return 1; }", "#endif /* HAS_FOO */", "#include \"a.h\"", "int y(void) { return 2; }"])
                ]
            let out = settleDefined (C.toList prog)
            case lookup "a.c" out of
                Just ns -> [ () | Fix PreprocIfdef{} <- allNodes ns ] `shouldBe` [()]
                Nothing -> expectationFailure "missing a.c"

        it "distinguishes included headers sharing a basename" $ do
            prog <- mustParseFiles
                [ ("a/h.h", ["#ifndef HDR_A_H", "#define HDR_A_H", "#define HAS_FOO", "#endif /* HDR_A_H */"])
                , ("b/h.h", ["#ifndef HDR_B_H", "#define HDR_B_H", "#endif /* HDR_B_H */"])
                , ("a.c", ["#include \"a/h.h\"", "#ifdef HAS_FOO", "int x(void) { return 1; }", "#endif /* HAS_FOO */"])
                , ("b.c", ["#include \"b/h.h\"", "#ifdef HAS_FOO", "int y(void) { return 1; }", "#endif /* HAS_FOO */"])
                ]
            let out = settleDefined (C.toList prog)
            case (lookup "a.c" out, lookup "b.c" out) of
                (Just aNs, Just bNs) -> do
                    [ () | Fix PreprocIfdef{} <- allNodes aNs ] `shouldBe` []
                    [ () | Fix PreprocIfdef{} <- allNodes bNs ] `shouldBe` [()]
                _ -> expectationFailure "missing a.c or b.c"

        it "promotes #elif when settling #ifndef on a defined macro" $ do
            out <- runPass settleDefined
                [ "#define HAS_FOO"
                , "#ifndef HAS_FOO"
                , "int a(void) { return 1; }"
                , "#elif HAS_BAR"
                , "int b(void) { return 2; }"
                , "#endif /* HAS_FOO */"
                ]
            [ () | Fix PreprocIfndef{} <- allNodes out ] `shouldBe` []
            [ () | Fix PreprocIf{} <- allNodes out ] `shouldBe` [()]

        it "settles #ifdef inside a struct definition" $ do
            out <- runPass settleDefined
                [ "#define HAS_FOO"
                , "typedef struct Rec {"
                , "#ifdef HAS_FOO"
                , "  int a;"
                , "#endif /* HAS_FOO */"
                , "  int b;"
                , "} Rec;"
                ]
            [ () | Fix PreprocIfdef{} <- allNodes out ] `shouldBe` []

        it "respects #undef inside a comment section" $ do
            out <- runPass settleDefined
                [ "#define HAS_FOO"
                , "/** @{ */"
                , "void clear(void) {"
                , "#define HAS_FOO 1"
                , "  return;"
                , "#undef HAS_FOO"
                , "}"
                , "/** @} */"
                , "#ifdef HAS_FOO"
                , "int a(void) { return 1; }"
                , "#endif /* HAS_FOO */"
                ]
            [ () | Fix PreprocIfdef{} <- allNodes out ] `shouldBe` [()]

    describe "nameConditionCalls" $ do
        it "does not hoist a side-effecting call ahead of an expression it may mutate" $ do
            out <- runPass nameConditionCalls
                [ "int mut(int *_Nullable *_Nonnull p) { *p = nullptr; return 1; }"
                , "int f(int *_Nonnull x) { if (*x == mut(&x)) { return 1; } return 0; }"
                ]
            [ () | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ n) [])) _) <- allNodes out, "mut(" `T.isPrefixOf` n ] `shouldBe` []

        it "does not hoist a call shadowed by a function-pointer parameter" $ do
            out <- runPass nameConditionCalls
                [ "int g(void) { return 1; }"
                , "typedef int fn_cb(void);"
                , "int f(fn_cb *_Nonnull g, int x) { if (x == g()) { return 1; } return 0; }"
                ]
            [ () | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ n) [])) _) <- allNodes out, n == "g()" ] `shouldBe` []

        it "still hoists a read-only call compared against a pure expression" $ do
            out <- runPass nameConditionCalls
                [ "int pure_sz(const int *_Nonnull p) { return *p; }"
                , "int f(const int *_Nonnull p, int x) { if (x < pure_sz(p)) { return 1; } return 0; }"
                ]
            [ () | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ n) [])) _) <- allNodes out, n == "pure_sz(p)" ] `shouldBe` [()]

    describe "macros that only log" $ do
        let logger = ["GNU_PRINTF(2, 3) void log_it(const char *_Nonnull file, const char *_Nonnull format, ...);", "void stop(int n);", "GNU_PRINTF(2, 3) void log_to(char *_Nonnull to, const char *_Nonnull format, ...);"]
            macrosLeft code = do
                out <- runPass writeOutMacros (logger ++ code)
                return [ m | Fix (FunctionDefn _ _ body) <- out, Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) _) <- allNodes [body] ]
        it "stay as they are" $
            macrosLeft
                [ "#define LOG_IT(level, ...) do { if (level >= 2) { log_it(__FILE__, __VA_ARGS__); } } while (0)"
                , "#define WARN(level, ...) LOG_IT(level, __VA_ARGS__)"
                , "void g(int n) { WARN(3, \"%d\", n); }"
                ] `shouldReturn` ["WARN"]

        it "are written out if they do more" $
            mapM_ (\body -> macrosLeft
                [ "#define LOG_IT(level, ...) do { " <> body <> " } while (0)"
                , "void g(int n, int *_Nonnull p, char *_Nonnull s) { LOG_IT(n, \"%d\", n); }"
                ] `shouldReturn` [])
                [ "log_it(__FILE__, __VA_ARGS__); stop(level);"
                , "log_it(s, __VA_ARGS__); ++level;"
                , "if (p[level] > 0) { log_it(__FILE__, __VA_ARGS__); }"
                , "log_to(s, __VA_ARGS__);"
                ]

    describe "unreadMacros" $ do
        let unread code = do
                nodes <- mustParseNodes code
                return [ m | (_, L _ _ m) <- unreadMacros (desugar [("test.c", nodes)]) ]
            use = "void g(int *_Nonnull p) { DROP(p); }"
        it "finds a macro that differs between builds" $
            unread ["#ifdef HAVE_BIG", "#define DROP(p) do { free(p); } while (0)", "#else", "#define DROP(p) do { *p = 1; } while (0)", "#endif /* HAVE_BIG */", use] `shouldReturn` ["DROP"]

        it "finds a macro that only one build has" $
            unread ["#ifdef HAVE_BIG", "#define DROP(p) do { free(p); } while (0)", "#endif /* HAVE_BIG */", use] `shouldReturn` ["DROP"]

        it "finds a macro that calls itself" $
            unread ["#define DROP(p) DROP(p)", use] `shouldReturn` ["DROP"]

        it "leaves out what is written out and what isn't defined here" $ do
            unread ["#define DROP(p) do { free(p); } while (0)", use] `shouldReturn` []
            unread [use] `shouldReturn` []

    describe "max bounds, AttrPrintf and #ifdef under labels" $ do
        it "does not unroll or delete loops with uint64_t max bounds" $ do
            out <- runPass unrollSmallLoops
                [ "void f(int *_Nullable p) {"
                , "    for (uint64_t i = 0; i < 0xffffffffffffffff; ++i) { *p = 1; }"
                , "}"
                ]
            hasFor out `shouldBe` True

        it "expands AttrPrintf macros taking a const pointer to mutable memory (T *const)" $ do
            nodes <- mustParseNodes
                [ "GNU_PRINTF(2, 3) void log_to(char *const to, const char *_Nonnull format, ...);"
                , "#define LOG_TO(buf, ...) do { log_to(buf, __VA_ARGS__); } while (0)"
                , "void f(char *_Nullable buf) { LOG_TO(buf, \"%d\", 1); }"
                ]
            let out = maybe [] id (lookup "test.c" (writeOutMacros [("test.c", nodes)]))
                left = [ m | Fix (FunctionDefn _ _ body) <- out, Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) _) <- allNodes [body] ]
            left `shouldBe` []

        it "terminates in splitBuilds when a struct-gating #ifdef appears directly under a label" $ do
            nodes <- mustParseNodes
                [ "typedef struct Box {"
                , "#ifdef HAVE_M"
                , "    int a;"
                , "#endif /* HAVE_M */"
                , "    int b;"
                , "} Box;"
                , "void f(Box *s) {"
                , "DONE:"
                , "#ifdef HAVE_M"
                , "    s->a = 1;"
                , "#endif /* HAVE_M */"
                , "}"
                ]
            res <- timeout 2000000 (evaluate (length (show (desugar [("test.c", nodes)]))))
            res `shouldSatisfy` (/= Nothing)

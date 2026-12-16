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
import           Language.Hic.Refined.Desugar        (desugar, inlineGetters,
                                                      nameConditionCalls,
                                                      settleDefined,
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

        it "does not unroll a loop modifying a parenthesised counter" $ do
            out <- runPass unrollSmallLoops
                [ "int f(int x) {"
                , "  for (int i = 0; i < 2; ++i) { ++(i); x += i; }"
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

    describe "writeOutMacros" $ do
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

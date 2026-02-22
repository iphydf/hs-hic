{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.UnionsSpec (spec) where

import           Data.Text                        (Text)
import           Language.Hic.Core.Errors         (ErrorInfo (..),
                                                   TypeError (..))
import           Language.Hic.Refined.BufferSize  (analyseBufferSizes,
                                                   sizeDesugared, sizeSummaries)
import           Language.Hic.Refined.Nullability (analyseNullability, nullEnv)
import           Language.Hic.Refined.Unions      (checkUnions)
import           Language.Hic.TestUtils           (mustParseNodes)
import           Test.Hspec

-- | Checks functions on a tagged union of two pointers.
unionErrors :: HasCallStack => [Text] -> IO [Text]
unionErrors code = do
    nodes <- mustParseNodes (types ++ code)
    let files = [("test.c", nodes)]
        sizes = analyseBufferSizes files
    return [ e | ErrorInfo _ _ (CustomError e) _ <- checkUnions (nullEnv (analyseNullability sizes files)) (sizeSummaries sizes) (sizeDesugared sizes) ]
  where
    types =
        [ "typedef enum Kind { KIND_A, KIND_B, KIND_C } Kind;"
        , "typedef struct Aty { int n; } Aty;"
        , "typedef struct Bty { uint8_t b[64]; } Bty;"
        , "typedef union Udata { Aty *_Nonnull a; Bty *_Nonnull b; } Udata;"
        , "typedef struct Eve { Kind kind; Udata data; int more; } Eve;"
        , "int use_a(Aty *_Nonnull a);"
        , "int use_b(Bty *_Nonnull b);"
        , "void out_a(Eve *_Nonnull e, Aty *_Nonnull a) { e->kind = KIND_A; e->data.a = a; }"
        , "void out_b(Eve *_Nonnull e, Bty *_Nonnull b) { e->data.b = b; e->kind = KIND_B; }"
        ]

shouldReport :: HasCallStack => [Text] -> [Text] -> Expectation
shouldReport code expected = unionErrors code >>= (`shouldMatchList` expected)

unknown, wrong :: Text -> Text
unknown m = "union member " <> m <> " is used where the tag of the union isn't known"
wrong m = "union member " <> m <> " is used where the tag of the union belongs to another member"

lone :: Text
lone = "the tag of a union is set without the member that belongs to it"

spec :: Spec
spec = describe "Unions" $ do
    let body code = ["int f(Eve *_Nonnull e, Eve *_Nonnull o, Aty *_Nonnull a, Kind k) { " <> code <> " return 0; }"]
    describe "a use of a member" $ do
        it "is fine where the code checks the tag" $
            mapM_ (\code -> body code `shouldReport` [])
                [ "switch (e->kind) { case KIND_A: { return use_a(e->data.a); } case KIND_B: { use_b(e->data.b); break; } default: { break; } }"
                , "if (e->kind == KIND_B) { e->data.b->b[3] = 1; use_b(e->data.b); }"
                , "if (KIND_B == e->kind && e->more > 0) { return use_b(e->data.b); }"
                , "if (e->kind != KIND_B) { return 1; } e->more = 1; use_b(e->data.b);"
                , "if (e->kind != KIND_B || use_b(e->data.b) > 0) { return 1; }"
                , "const Aty *const q = e->kind == KIND_A ? e->data.a : nullptr;"
                , "e->kind = KIND_A; e->data.a = a; use_a(e->data.a);"
                , "Eve x; x.kind = KIND_A; x.data.a = a; use_a(x.data.a);"
                ]

        it "is reported where the code doesn't check it" $ do
            body "use_b(e->data.b);" `shouldReport` [unknown "b"]
            body "if (e->kind != KIND_C) { use_b(e->data.b); }" `shouldReport` [unknown "b"]
            body "if (o->kind == KIND_B) { use_b(e->data.b); }" `shouldReport` [unknown "b"]
            body "if (e->kind == KIND_B || e->more > 0) { use_b(e->data.b); }" `shouldReport` [unknown "b"]
            body "switch (e->kind) { case KIND_A: { break; } default: { use_b(e->data.b); break; } }" `shouldReport` [unknown "b"]
            body "e->data = o->data;" `shouldReport` [unknown "data", unknown "data"]
            ["int g(Udata *_Nonnull u) { return use_b(u->b); }"] `shouldReport` [unknown "b"]

        it "is reported where the tag belongs to another member" $ do
            body "if (e->kind == KIND_A) { use_b(e->data.b); }" `shouldReport` [wrong "b"]
            body "switch (e->kind) { case KIND_B: case KIND_A: { use_b(e->data.b); break; } }" `shouldReport` [wrong "b"]
            body "switch (e->kind) { case KIND_A: { e->more = 1; } case KIND_B: { use_b(e->data.b); break; } }" `shouldReport` [wrong "b"]

        it "is reported where the case before may have changed the tag" $
            body "switch (e->kind) { case KIND_A: { use_a(e->data.a); } case KIND_B: { use_b(e->data.b); break; } }" `shouldReport` [unknown "b"]

        it "is reported where the tag may have changed" $ do
            let changing = "void out_other(Eve *_Nonnull e, Bty *_Nonnull b) { out_b(e, b); }"
                in' first = [changing, "int g(Eve *_Nonnull e, Eve *_Nonnull o, Bty *_Nonnull b) { if (e->kind == KIND_A) { " <> first <> " return use_a(e->data.a); } return 0; }"]
            in' "out_other(e, b);" `shouldReport` [unknown "a"]
            in' "*e = *o;" `shouldReport` [unknown "a"]
            in' "e = o;" `shouldReport` [unknown "a"]
            in' "o->kind = KIND_B; o->data.b = b;" `shouldReport` [unknown "a"]
            in' "o->more = 1;" `shouldReport` []

    describe "a store to the tag" $ do
        it "is reported without one to the member" $ do
            body "e->kind = KIND_B;" `shouldReport` [lone]
            body "e->kind = k; e->data.a = a;" `shouldReport` [lone]
            body "const Eve x = {KIND_B, {a}, 0};" `shouldReport` [lone]
            body "const Eve x = {KIND_B};" `shouldReport` [lone]

        it "is fine for a tag that no member belongs to" $
            body "e->kind = KIND_C; Eve x = {0}; Eve y = {KIND_C}; e->more = x.more + y.more;" `shouldReport` []

        it "is reported where the member belongs to another tag" $
            body "e->kind = KIND_B; e->data.a = a;" `shouldReport` [wrong "a", wrong "b"]

    describe "a union of numbers" $
        it "can be read through any member" $
            ["typedef union Num { uint32_t n; uint8_t b[4]; } Num;", "uint8_t g(uint32_t n) { Num u; u.n = n; return u.b[0]; }"] `shouldReport` []

    describe "side effects in conditions" $ do
        it "invalidates tags on side effects in if/&&/||/?: conditions" $ do
            let mut = "static bool mutate_to_b(Eve *_Nonnull e, Bty *_Nonnull b) { out_b(e, b); return true; }"
            [mut, "int g(Eve *_Nonnull e, Bty *_Nonnull b) { if (e->kind == KIND_A) { if (mutate_to_b(e, b)) { return use_a(e->data.a); } } return 0; }"]
                `shouldReport` [unknown "a"]
            [mut, "int g(Eve *_Nonnull e, Bty *_Nonnull b) { if (e->kind == KIND_A) { if (mutate_to_b(e, b) && use_a(e->data.a) > 0) { return 1; } } return 0; }"]
                `shouldReport` [unknown "a"]

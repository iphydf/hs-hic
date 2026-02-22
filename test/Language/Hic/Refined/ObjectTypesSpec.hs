{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.ObjectTypesSpec (spec) where

import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import           Language.Hic.Refined.BufferSize.Env (collectEnv)
import           Language.Hic.Refined.Desugar        (desugar)
import           Language.Hic.Refined.ObjectTypes    (Mismatch (..),
                                                      objectMismatches)
import           Language.Hic.TestUtils              (mustParseNodes)
import           Test.Hspec

-- | Get each wrong object with its type, the function with the cast, and the
-- cast type. External code can call @f@, @g@, and @tox_set_av_object@.
wrong :: [Text] -> IO [(Text, Text, Text, Text)]
wrong code = do
    nodes <- mustParseNodes (types ++ code)
    let files = desugar [("test.c", nodes)]
    return [ (what, given, by, taken) | (_, Mismatch _ what given by taken) <- objectMismatches (collectEnv (concatMap snd files)) (Just (Set.fromList ["f", "g", "tox_set_av_object"])) files ]
  where
    types =
        [ "typedef struct Big { uint8_t v[64]; } Big;"
        , "typedef struct Small { uint8_t v; } Small;"
        , "typedef uint8_t get_cb(void *_Nonnull o);"
        , "typedef struct Hook { get_cb *_Nullable cb; void *_Nullable o; } Hook;"
        , "static uint8_t big(void *_Nonnull o) { const Big *b = (const Big *)o; return b->v[63]; }"
        , "static uint8_t small(void *_Nonnull o) { const Small *s = (const Small *)o; return s->v; }"
        , "static uint8_t run(const Hook *_Nonnull h) { return h->cb == nullptr ? 0 : h->cb(h->o); }"
        ]

spec :: Spec
spec = describe "ObjectTypes" $ do
    it "follows an object through a call" $ do
        wrong ["uint8_t f(Small *_Nonnull s) { return big(s); }"] >>= (`shouldBe` [("s", "Small", "big", "Big")])
        wrong ["uint8_t f(Big *_Nonnull b) { return big(b); }"] >>= (`shouldBe` [])

    it "follows an object through a function that's given the callback" $ do
        let through = "static uint8_t call(get_cb *_Nonnull cb, void *_Nonnull o) { return cb(o); }"
        wrong [through, "uint8_t f(Small *_Nonnull s) { return call(big, s); }"] >>= (`shouldBe` [("s", "Small", "big", "Big")])
        wrong [through, "uint8_t f(Small *_Nonnull s, Big *_Nonnull b) { return call(small, s) + call(&big, b); }"] >>= (`shouldBe` [])

    it "checks an object stored next to its callback" $ do
        let reg = "static void reg(Hook *_Nonnull h, get_cb *_Nullable cb, void *_Nullable o) { h->cb = cb; h->o = o; }"
        wrong [reg, "void f(Hook *_Nonnull h, Small *_Nonnull s) { reg(h, big, s); }"] >>= (`shouldBe` [("s", "Small", "big", "Big")])
        wrong [reg, "void f(Hook *_Nonnull h, Small *_Nonnull s, Big *_Nonnull b) { reg(h, big, b); reg(h, small, s); }"] >>= (`shouldBe` [])

    it "takes the objects of two branches apart" $ do
        let reg first second = "void f(Hook *_Nonnull h, bool c, Small *_Nonnull s, Big *_Nonnull b) { if (c) { h->cb = big; h->o = " <> first <> "; } else { h->cb = small; h->o = " <> second <> "; } }"
        wrong [reg "b" "s"] >>= (`shouldBe` [])
        wrong [reg "s" "s"] >>= (`shouldBe` [("s", "Small", "big", "Big")])

    it "takes any object of the field where none is stored next to the callback" $
        wrong ["void f(Hook *_Nonnull h) { h->cb = big; }", "void g(Hook *_Nonnull h, Small *_Nonnull s) { h->o = s; }"]
            >>= (`shouldBe` [("big", "Small", "big", "Big")])

    it "finds the functions in a constant struct" $ do
        let table =
                [ "typedef struct Funcs { get_cb *_Nonnull get; } Funcs;"
                , "static const Funcs big_funcs = {big};"
                , "static uint8_t use(void *_Nonnull o, const Funcs *_Nonnull funcs) { return funcs->get(o); }"
                ]
        wrong (table ++ ["uint8_t f(Small *_Nonnull s) { return use(s, &big_funcs); }"]) >>= (`shouldBe` [("s", "Small", "big", "Big")])
        wrong (table ++ ["uint8_t f(Big *_Nonnull b) { return use(b, &big_funcs); }"]) >>= (`shouldBe` [])

    it "checks an object that the callback takes from the struct it's stored in" $ do
        let own =
                [ "typedef struct Ctx Ctx;"
                , "typedef uint8_t ctx_cb(Ctx *_Nonnull c);"
                , "struct Ctx { void *_Nullable buf; ctx_cb *_Nullable cb; };"
                , "static uint8_t read_big(Ctx *_Nonnull c) { const Big *b = (const Big *)c->buf; return b == nullptr ? 0 : b->v[63]; }"
                , "static uint8_t read_small(Ctx *_Nonnull c) { const Small *s = (const Small *)c->buf; return s == nullptr ? 0 : s->v; }"
                , "static void init(Ctx *_Nonnull c, ctx_cb *_Nonnull cb, void *_Nonnull buf) { c->buf = buf; c->cb = cb; }"
                , "static uint8_t go(Ctx *_Nonnull c) { return c->cb == nullptr ? 0 : c->cb(c); }"
                ]
        wrong (own ++ ["uint8_t f(Ctx *_Nonnull c, Small *_Nonnull s, Big *_Nonnull b) { init(c, read_small, s); init(c, read_big, b); return go(c); }"]) >>= (`shouldBe` [])
        wrong (own ++ ["uint8_t f(Ctx *_Nonnull c, Small *_Nonnull s) { init(c, read_big, s); return go(c); }"]) >>= (`shouldBe` [("s", "Small", "read_big", "Big")])

    it "doesn't know the type of a client's object" $
        wrong ["void f(Hook *_Nonnull h, void *_Nonnull user_data) { h->cb = big; h->o = user_data; }"]
            >>= (`shouldBe` [("user_data", "client's object", "big", "Big")])

    it "knows the type of an object that only our own libraries may set" $ do
        let setter name =
                [ "void " <> name <> "(Hook *_Nonnull h, void *_Nonnull object) { h->o = object; }"
                , "static void *_Nullable get(const Hook *_Nonnull h) { return h->o; }"
                , "void init(Hook *_Nonnull h, Big *_Nonnull b) { " <> name <> "(h, b); }"
                , "uint8_t f(const Hook *_Nonnull h) { const Big *b = (const Big *)get(h); return b == nullptr ? 0 : b->v[63]; }"
                ]
        wrong (setter "tox_set_av_object") >>= (`shouldBe` [])
        wrong (setter "g") >>= (`shouldNotBe` [])

    it "keeps the objects of two callbacks in a struct apart" $ do
        let two =
                [ "typedef struct Two { get_cb *_Nullable a; void *_Nullable a_data; get_cb *_Nullable b; void *_Nullable b_data; } Two;"
                , "static void init(Two *_Nonnull t, get_cb *_Nonnull a, void *_Nonnull a_data, get_cb *_Nonnull b, void *_Nonnull b_data) { t->a = a; t->a_data = a_data; t->b = b; t->b_data = b_data; }"
                , "static uint8_t go(const Two *_Nonnull t) { return t->a == nullptr || t->b == nullptr ? 0 : t->a(t->a_data) + t->b(t->b_data); }"
                ]
        wrong (two ++ ["void f(Two *_Nonnull t, Big *_Nonnull b, Small *_Nonnull s) { init(t, big, b, small, s); go(t); }"]) >>= (`shouldBe` [])
        wrong (two ++ ["void f(Two *_Nonnull t, Big *_Nonnull b, Small *_Nonnull s) { init(t, big, s, small, b); go(t); }"])
            >>= (`shouldBe` [("s", "Small", "big", "Big"), ("b", "Big", "small", "Small")])

    it "tells a pointer to a pointer from a pointer" $
        wrong ["uint8_t f(Big *_Nonnull b) { return big(&b); }"] >>= (`shouldBe` [("&b", "Big*", "big", "Big")])

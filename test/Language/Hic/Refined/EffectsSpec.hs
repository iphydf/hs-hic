{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.EffectsSpec (spec) where

import           Control.Exception                   (evaluate)
import           Data.Fix                            (Fix (..))
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import qualified Data.Text                           as T
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple.Program             as C
import           Language.Hic.Refined.BufferSize     (returnedPlaces)
import           Language.Hic.Refined.BufferSize.Env (collectEnv, subnodes,
                                                      typesIn)
import           Language.Hic.Refined.Effects        (Loc (..), bytesThrough,
                                                      callEffects, mayChange,
                                                      rawStructs, summarise,
                                                      targetsOf)
import           Language.Hic.TestUtils              (mustParseFiles,
                                                      mustParseNodes)
import           System.Timeout                      (timeout)
import           Test.Hspec

-- | Returns whether the single call in the named function may write to the
-- given 'Loc' (computing local types in the caller so array/pointer args
-- resolve accurately).
changesLoc :: [Text] -> Text -> Loc -> IO Bool
changesLoc code caller loc = do
    nodes <- mustParseNodes code
    let env = collectEnv nodes
        sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
        fns = [ (typesIn env params body, [ (g, args) | Fix (FunctionCall g args) <- subnodes body ])
              | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap subnodes nodes
              , name == caller ]
    case fns of
        [(types, [(g, args)])] ->
            return (mayChange sm (callEffects sm types (const False) (const Nothing) g args) [loc])
        _ -> fail "expected one function with one call"

-- | Returns whether the single call in the named function may write to the
-- given @int@ struct field.
changes :: [Text] -> Text -> (Text, Text) -> IO Bool
changes code caller (st, f) = changesLoc code caller (LField st f ("int", 0))

-- | Fixture with two structs (@Crypto@ and @Chat@) that each own a @Conns@
-- and register a distinct callback writing to a field of its owning struct.
conns :: [Text] -> [Text]
conns rest =
    [ "typedef int data_cb(void *_Nullable object, int n);"
    , "typedef struct Conns { data_cb *_Nullable data_callback; void *_Nullable data_object; } Conns;"
    , "Conns *_Nullable new_conns(void) { Conns *temp = (Conns *)calloc(1, sizeof(Conns)); if (temp == nullptr) { return nullptr; } return temp; }"
    , "void set_data_callback(Conns *_Nonnull c, data_cb *_Nullable data_callback, void *_Nullable object) { c->data_callback = data_callback; c->data_object = object; }"
    , "void conns_do(Conns *_Nonnull c) { if (c->data_callback != nullptr) { c->data_callback(c->data_object, 1); } }"
    , "typedef struct Crypto { Conns *_Nullable conns; int crypto_seen; } Crypto;"
    , "typedef struct Chat { Conns *_Nullable conns; int chat_seen; } Chat;"
    , "static int crypto_data(void *_Nullable object, int n) { Crypto *c = (Crypto *)object; if (c != nullptr) { c->crypto_seen = n; } return n; }"
    , "static int chat_data(void *_Nullable object, int n) { Chat *chat = (Chat *)object; if (chat != nullptr) { chat->chat_seen = n; } return n; }"
    , "bool crypto_init(Crypto *_Nonnull c) { Conns *const conns = new_conns(); if (conns == nullptr) { return false; } c->conns = conns; set_data_callback(c->conns, &crypto_data, c); return true; }"
    , "bool chat_init(Chat *_Nonnull chat) { Conns *conns = new_conns(); if (conns == nullptr) { return false; } chat->conns = conns; set_data_callback(chat->conns, &chat_data, chat); return true; }"
    , "void chat_do(Chat *_Nonnull chat) { if (chat->conns != nullptr) { conns_do(chat->conns); } }"
    , "void crypto_do(Crypto *_Nonnull c) { if (c->conns != nullptr) { conns_do(c->conns); } }"
    , "void any_do(Conns *_Nonnull c) { conns_do(c); }"
    , "void run_chat(Chat *_Nonnull chat) { chat_do(chat); }"
    , "void run_crypto(Crypto *_Nonnull c) { crypto_do(c); }"
    , "void run_any(Conns *_Nonnull c) { any_do(c); }"
    ] ++ rest

spec :: Spec
spec = describe "Effects" $ do
    describe "callbacks by the owner of their object" $ do
        it "reaches the handler registered for the owner" $ do
            changes (conns []) "run_chat" ("Chat", "chat_seen") `shouldReturn` True
            changes (conns []) "run_crypto" ("Crypto", "crypto_seen") `shouldReturn` True

        it "doesn't reach the handler of another owner" $ do
            changes (conns []) "run_chat" ("Crypto", "crypto_seen") `shouldReturn` False
            changes (conns []) "run_crypto" ("Chat", "chat_seen") `shouldReturn` False

        it "reaches every handler for an object with no owner shown" $ do
            changes (conns []) "run_any" ("Chat", "chat_seen") `shouldReturn` True
            changes (conns []) "run_any" ("Crypto", "crypto_seen") `shouldReturn` True

        it "keeps the owner in a variable given the same owner twice" $ do
            let again =
                    [ "void twice(Chat *_Nonnull chat) { Conns *c = chat->conns; if (c == nullptr) { return; } c = chat->conns; conns_do(c); }"
                    , "void run_twice(Chat *_Nonnull chat) { twice(chat); }"
                    ]
            changes (conns again) "run_twice" ("Chat", "chat_seen") `shouldReturn` True
            changes (conns again) "run_twice" ("Crypto", "crypto_seen") `shouldReturn` False

        it "reaches every handler where a registration has no owner shown" $ do
            let late = ["void late_init(Conns *_Nonnull c) { set_data_callback(c, &crypto_data, nullptr); }"]
            changes (conns late) "run_chat" ("Crypto", "crypto_seen") `shouldReturn` True

    describe "tracking writes and callbacks" $ do
        it "marks non-escaping local arrays passed to unseen or Anything calls as changed" $ do
            let code =
                    [ "void clobber(uint8_t *p);"
                    , "void wrap(uint8_t *p) { clobber(p); }"
                    , "void f_direct(void) { uint8_t arr[4]; uint8_t other[4]; clobber(arr); }"
                    , "void f_wrap(void) { uint8_t arr[4]; uint8_t other[4]; wrap(arr); }"
                    , "void f_at(void) { uint8_t arr[4]; uint8_t other[4]; clobber(1 + arr); }"
                    , "void f_either(bool c) { uint8_t arr[4]; uint8_t other[4]; uint8_t third[4]; clobber(c ? arr : other); }"
                    ]
            changesLoc code "f_direct" (LOwn "arr") `shouldReturn` True
            changesLoc code "f_direct" (LOwn "other") `shouldReturn` False
            changesLoc code "f_wrap" (LOwn "arr") `shouldReturn` True
            changesLoc code "f_wrap" (LOwn "other") `shouldReturn` False
            changesLoc code "f_at" (LOwn "arr") `shouldReturn` True
            changesLoc code "f_at" (LOwn "other") `shouldReturn` False
            changesLoc code "f_either" (LOwn "arr") `shouldReturn` True
            changesLoc code "f_either" (LOwn "other") `shouldReturn` True
            changesLoc code "f_either" (LOwn "third") `shouldReturn` False

        it "preserves LOwn array writes when combined with Anything via <>" $ do
            nodes <- mustParseNodes
                [ "void clobber(void);"
                , "void f(void) { uint8_t arr[4]; uint8_t other[4]; memset(arr, 0, sizeof(arr)); clobber(); }"
                ]
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
                fns =
                    [ (typesIn env params body, [ (g, args) | Fix (FunctionCall g args) <- subnodes body ])
                    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ "f") params)) body) <- concatMap subnodes nodes ]
            case fns of
                [(types, calls)] -> do
                    let combined = foldMap (uncurry (callEffects sm types (const False) (const Nothing))) calls
                    mayChange sm combined [LOwn "arr"] `shouldBe` True
                    mayChange sm combined [LOwn "other"] `shouldBe` False
                _ -> expectationFailure "expected one function f"

        it "tracks parameter writes through ternaries in what a call is given" $ do
            let code =
                    [ "void write_at(int *p, int i) { p[i] = 1; }"
                    , "void write_either(bool c, int *p, int *q) { if (c) { p[0] = 1; } else { q[0] = 1; } }"
                    , "void pass_tern(bool c, int *p, int *q) { write_at(c ? p : q, 0); }"
                    , "void f_at(void) { int arr[4]; int other[4]; write_at(arr, 1); }"
                    , "void f_either(bool c) { int a[4]; int b[4]; int other[4]; write_either(c, a, b); }"
                    , "void f_pass(bool c) { int a[4]; int b[4]; int other[4]; pass_tern(c, a, b); }"
                    ]
            changesLoc code "f_at" (LOwn "arr") `shouldReturn` True
            changesLoc code "f_at" (LOwn "other") `shouldReturn` False
            changesLoc code "f_either" (LOwn "a") `shouldReturn` True
            changesLoc code "f_either" (LOwn "b") `shouldReturn` True
            changesLoc code "f_either" (LOwn "other") `shouldReturn` False
            changesLoc code "f_pass" (LOwn "a") `shouldReturn` True
            changesLoc code "f_pass" (LOwn "b") `shouldReturn` True
            changesLoc code "f_pass" (LOwn "other") `shouldReturn` False

        it "does not drop writes when a block-local calloc shadows another variable or parameter" $ do
            let sibling =
                    [ "typedef struct Box { int x; } Box;"
                    , "void f(Box *caller_box) {"
                    , "    { Box *p = (Box *)calloc(1, sizeof(Box)); free(p); }"
                    , "    { Box *p = caller_box; p->x = 99; }"
                    , "}"
                    , "void run(Box *b) { f(b); }"
                    ]
                shadowParam =
                    [ "typedef struct Box { int x; } Box;"
                    , "void f(Box *p, bool cond) {"
                    , "    if (cond) { Box *p = (Box *)calloc(1, sizeof(Box)); free(p); }"
                    , "    p->x = 99;"
                    , "}"
                    , "void run(Box *b, bool cond) { f(b, cond); }"
                    ]
                shadowUnchanged =
                    [ "static int g = 0;"
                    , "void f(int *p) { { int *p = &g; *p = 1; } }"
                    , "void run(int *a) { f(a); }"
                    ]
            changes sibling "run" ("Box", "x") `shouldReturn` True
            changes shadowParam "run" ("Box", "x") `shouldReturn` True
            changesLoc shadowUnchanged "run" (LVar "g" ("int", 0)) `shouldReturn` True

        it "includes declared-only functions in functionTargets and marks indirect calls as Anything" $ do
            let code =
                    [ "typedef struct Box { int x; } Box;"
                    , "typedef void work_cb(int *x);"
                    , "void ext_work(int *x);"
                    , "static void noop(int *x) { return; }"
                    , "void run(work_cb *cb, int *x) { cb(x); }"
                    , "void setup(int *x) { run(noop, x); run(ext_work, x); }"
                    ]
            nodes <- mustParseNodes code
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
            targetsOf sm "work_cb" `shouldMatchList` ["noop", "ext_work"]
            changes code "run" ("Box", "x") `shouldReturn` True

        it "normalises struct typedefs and top-level parameter const in protoType" $ do
            let code =
                    [ "typedef struct Box { int x; } Box;"
                    , "typedef void work_cb(struct Box *b, int n);"
                    , "static void worker(Box *const b, const int n) { b->x = n; }"
                    , "void run(work_cb *cb, Box *b) { cb(b, 1); }"
                    , "void setup(Box *b) { run(worker, b); }"
                    ]
            nodes <- mustParseNodes code
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
            targetsOf sm "work_cb" `shouldMatchList` ["worker"]
            changes code "run" ("Box", "x") `shouldReturn` True

        it "treats struct fields whose address is taken in top-level initialisers as addressable" $ do
            let code =
                    [ "typedef struct Box { int x; } Box;"
                    , "static Box g = {0};"
                    , "static int *gp = &g.x;"
                    , "void clobber(void) { *gp = 42; }"
                    , "void run(void) { clobber(); }"
                    ]
            changes code "run" ("Box", "x") `shouldReturn` True

        it "treats client callbacks with no program targets as potentially writing bytes" $ do
            let code =
                    [ "typedef struct Item { uint16_t n; } Item;"
                    , "typedef void fill_cb(void *p);"
                    , "typedef void tox_log_cb(void *p);"
                    , "void g(fill_cb *cb, Item *it) { cb(it); }"
                    , "void h(tox_log_cb *cb, Item *it) { cb(it); }"
                    ]
            nodes <- mustParseNodes code
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
                callIn fnName' =
                    [ (typesIn env params body, f, args)
                    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap subnodes nodes
                    , name == fnName'
                    , Fix (FunctionCall f args) <- subnodes body ]
            case (callIn "g", callIn "h") of
                ([(gTypes, gF, gArgs)], [(hTypes, hF, hArgs)]) -> do
                    bytesThrough sm gTypes gF gArgs 0 `shouldBe` True
                    bytesThrough sm hTypes hF hArgs 0 `shouldBe` False
                    Set.member "Item" (rawStructs sm) `shouldBe` True
                _ -> expectationFailure "expected one call in g and h"

        it "treats the random callback of a machine as writing only its bytes" $ do
            let code =
                    [ "typedef struct Item { uint8_t key[32]; uint16_t n; } Item;"
                    , "typedef struct Other { uint16_t n; } Other;"
                    , "typedef void tox_machine_random_cb(uint8_t *bytes, uint32_t bytes_size, void *user_data);"
                    , "void f(tox_machine_random_cb *cb, Item *it, void *user_data) { cb(it->key, 32, user_data); }"
                    ]
            changesLoc code "f" (LField "Item" "key" ("byte", 0)) `shouldReturn` True
            changesLoc code "f" (LField "Other" "n" ("uint16_t", 0)) `shouldReturn` False

        it "tracks byte writes per void* slot without tainting unrelated structs" $ do
            let code =
                    [ "typedef struct Bad { uint16_t n; } Bad;"
                    , "typedef struct LocalBad { uint16_t n; } LocalBad;"
                    , "typedef struct ParamBad { uint16_t n; } ParamBad;"
                    , "typedef struct TernBad { uint16_t n; } TernBad;"
                    , "typedef struct CompBad { uint16_t n; } CompBad;"
                    , "typedef struct Safe { uint16_t n; } Safe;"
                    , "typedef void client_cb(void *userdata);"
                    , "typedef void safe_cb(void *object);"
                    , "typedef struct Holder { client_cb *cb; void *userdata; } Holder;"
                    , "typedef struct Guarded { safe_cb *cb; void *object; } Guarded;"
                    , "static void read_only(void *object) { const Safe *s = (const Safe *)object; if (s->n == 0) { return; } }"
                    , "void store_bad(Holder *h, Bad *b) { h->userdata = b; }"
                    , "void run_bad(const Holder *h) { h->cb(h->userdata); }"
                    , "void store_safe(Guarded *g, Safe *s) { g->cb = &read_only; g->object = s; }"
                    , "void run_safe(const Guarded *g) { g->cb(g->object); }"
                    , "void local_write(LocalBad *b) { void *v = b; memset(v, 0xff, 1); }"
                    , "void param_write(void *p, ParamBad *b) { p = b; memset(p, 0xff, 1); }"
                    , "void tern_write(bool c, void *p, TernBad *b) { void *v = c ? (void *)b : p; memset(v, 0xff, 1); }"
                    , "void comp_write(Holder *h, CompBad *b, client_cb *cb) { Holder tmp = { cb, b }; *h = tmp; }"
                    ]
            nodes <- mustParseNodes code
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
            Set.member "Bad" (rawStructs sm) `shouldBe` True
            Set.member "LocalBad" (rawStructs sm) `shouldBe` True
            Set.member "ParamBad" (rawStructs sm) `shouldBe` True
            Set.member "TernBad" (rawStructs sm) `shouldBe` True
            Set.member "CompBad" (rawStructs sm) `shouldBe` True
            Set.member "Safe" (rawStructs sm) `shouldBe` False

        it "does not leak callee local array names across Anything summaries" $ do
            let code =
                    [ "typedef void ext_cb(uint8_t *p);"
                    , "void helper(ext_cb *cb) { uint8_t buf[8]; cb(buf); }"
                    , "void caller(ext_cb *cb) { uint8_t buf[8]; helper(cb); }"
                    ]
            changesLoc code "caller" (LOwn "buf") `shouldReturn` False

        it "spares opaque structs passed to client callbacks under closed-world mode, but not public structs or open-world mode" $ do
            prog <- mustParseFiles
                [ ("pub/types.h",
                    [ "typedef struct PubInc { uint16_t n; } PubInc;"
                    ])
                , ("priv/types.h",
                    [ "struct PrivSameName { uint16_t n; };"
                    ])
                , ("pub/api.h",
                    [ "#include \"types.h\""
                    , "typedef struct Opaque Opaque;"
                    , "typedef struct PrivSameName PrivSameName;"
                    , "typedef struct Pub { uint16_t n; } Pub;"
                    , "typedef void client_cb(void *p);"
                    , "void api_entry(Opaque *o, PrivSameName *ps, Pub *p, PubInc *pi, client_cb *cb);"
                    ])
                , ("priv/opaque.h",
                    [ "struct Opaque { uint16_t n; };"
                    ])
                , ("impl.c",
                    [ "#include \"pub/api.h\""
                    , "#include \"priv/opaque.h\""
                    , "#include \"priv/types.h\""
                    , "void api_entry(Opaque *o, PrivSameName *ps, Pub *p, PubInc *pi, client_cb *cb) { cb(o); cb(ps); cb(p); cb(pi); }"
                    ])
                ]
            let files = C.toList prog
                nodes = concatMap snd files
                env = collectEnv nodes
                closed = summarise env (Just (Set.singleton "api_entry")) (returnedPlaces nodes) files
                open = summarise env Nothing (returnedPlaces nodes) files
            Set.member "Opaque" (rawStructs closed) `shouldBe` False
            Set.member "PrivSameName" (rawStructs closed) `shouldBe` False
            Set.member "Pub" (rawStructs closed) `shouldBe` True
            Set.member "PubInc" (rawStructs closed) `shouldBe` True
            Set.member "Opaque" (rawStructs open) `shouldBe` True

        it "propagates raw byte writes through realloc back to the reallocated struct" $ do
            nodes <- mustParseNodes
                [ "typedef struct Bad { uint16_t n; } Bad;"
                , "void f(Bad *b) { void *p = realloc(b, sizeof(Bad)); if (p != nullptr) { memset(p, 0xff, 1); } }"
                ]
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
            Set.member "Bad" (rawStructs sm) `shouldBe` True

        it "respects parameter shadowing inside doc-commented functions in slotFlows" $ do
            nodes <- mustParseNodes
                [ "typedef int outer_cb(void *obj);"
                , "typedef int inner_cb(void *obj);"
                , "typedef struct Box { outer_cb *outer; inner_cb *inner; } Box;"
                , "static int shared_name(void *obj) { return obj != nullptr ? 1 : 0; }"
                , "static int real_outer(void *obj) { return obj == nullptr ? 1 : 0; }"
                , "/** Set outer callback using a parameter with the same name as a static function. */"
                , "void set_outer(Box *b, outer_cb *shared_name) { b->outer = shared_name; }"
                , "void set_inner(Box *b, inner_cb *cb) { b->inner = cb; }"
                , "void init(Box *b) { set_inner(b, &shared_name); set_outer(b, &real_outer); }"
                ]
            let env = collectEnv nodes
                sm = summarise env Nothing (returnedPlaces nodes) [("", nodes)]
            targetsOf sm "outer_cb" `shouldBe` ["real_outer"]
            targetsOf sm "inner_cb" `shouldBe` ["shared_name"]

        it "ignores constructor writes through a private fresh-only pointer field in a fresh struct" $ do
            let check files = do
                    parsed <- C.toList <$> mustParseFiles files
                    let nodes = concatMap snd parsed
                        env = collectEnv nodes
                        out = Just (Set.fromList ["make_outer", "invoke_user"])
                        sm = summarise env out (returnedPlaces nodes) parsed
                        types = case [ typesIn env ps body | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ "invoke_user") ps)) body) <- concatMap subnodes nodes ] of
                            t : _ -> t
                            []    -> error "missing invoke_user"
                        call = case [ (g, args) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ "invoke_user") _)) body) <- concatMap subnodes nodes, Fix (FunctionCall g args) <- subnodes body ] of
                            c : _ -> c
                            []    -> error "missing call in invoke_user"
                    return (mayChange sm (uncurry (callEffects sm types (const False) (const Nothing)) call) [LField "Inner" "x" ("int", 0)])
                baseCode =
                    [ "#include \"pub.h\""
                    , "#include \"priv.h\""
                    , "static Inner *new_inner(void) {"
                    , "    Inner *in = (Inner *)calloc(1, sizeof(Inner));"
                    , "    if (in == nullptr) { return nullptr; }"
                    , "    return in;"
                    , "}"
                    , "Outer *make_outer(void) {"
                    , "    Outer *o = (Outer *)calloc(1, sizeof(Outer));"
                    , "    if (o == nullptr) { return nullptr; }"
                    , "    Inner *tmp = new_inner();"
                    , "    if (tmp == nullptr) { free(o); return nullptr; }"
                    , "    o->m = tmp;"
                    , "    o->m->x = 42;"
                    , "    return o;"
                    , "}"
                    , "void invoke_user(user_cb *cb) { cb(); }"
                    ]
                privH =
                    [ "typedef struct Inner { int x; } Inner;"
                    , "struct Outer { Inner *m; };"
                    ]
                pubH =
                    [ "typedef struct Outer Outer;"
                    , "typedef void user_cb(void);"
                    , "Outer *make_outer(void);"
                    , "void invoke_user(user_cb *cb);"
                    ]
                pubExposedH =
                    [ "typedef struct Inner { int x; } Inner;"
                    , "typedef struct Outer { Inner *m; } Outer;"
                    , "typedef void user_cb(void);"
                    , "Outer *make_outer(void);"
                    , "void invoke_user(user_cb *cb);"
                    ]
            check [("pub.h", pubH), ("priv.h", privH), ("code.c", baseCode)] `shouldReturn` False
            check [("pub.h", pubH), ("priv.h", privH), ("code.c", baseCode ++ ["void alias_outer(Outer *o, Inner *existing) { o->m = existing; }"])] `shouldReturn` True
            check [("pub.h", pubExposedH), ("code.c", filter (/= "#include \"priv.h\"") baseCode)] `shouldReturn` True

        it "spares opaque struct pointers passed to client callbacks in callEffects" $ do
            let check files = do
                    parsed <- C.toList <$> mustParseFiles files
                    let nodes = concatMap snd parsed
                        env = collectEnv nodes
                        out = Just (Set.fromList ["run_opaque"])
                        sm = summarise env out (returnedPlaces nodes) parsed
                        types = case [ typesIn env ps body | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ "run_opaque") ps)) body) <- concatMap subnodes nodes ] of
                            t : _ -> t
                            []    -> error "missing run_opaque"
                        call = case [ (g, args) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ "run_opaque") _)) body) <- concatMap subnodes nodes, Fix (FunctionCall g args) <- subnodes body ] of
                            c : _ -> c
                            []    -> error "missing call in run_opaque"
                    return (mayChange sm (uncurry (callEffects sm types (const False) (const Nothing)) call) [LObject ("Opaque", 0)])
                pubH =
                    [ "typedef struct Opaque Opaque;"
                    , "typedef void opaque_cb(Opaque *o);"
                    , "void run_opaque(Opaque *o, opaque_cb *cb);"
                    ]
                pubExposedH =
                    [ "typedef struct Opaque { int x; } Opaque;"
                    , "typedef void opaque_cb(Opaque *o);"
                    , "void run_opaque(Opaque *o, opaque_cb *cb);"
                    ]
                privH = ["struct Opaque { int x; };"]
                code =
                    [ "#include \"pub.h\""
                    , "#include \"priv.h\""
                    , "void run_opaque(Opaque *o, opaque_cb *cb) { cb(o); }"
                    ]
            check [("pub.h", pubH), ("priv.h", privH), ("code.c", code)] `shouldReturn` False
            check [("pub.h", pubExposedH), ("code.c", filter (/= "#include \"priv.h\"") code)] `shouldReturn` True

    describe "structs written whole" $ do
        let code =
                [ "typedef struct In { int32_t used; int32_t own; } In;"
                , "typedef struct Out { In in; In direct; uint16_t ids[4]; uint32_t lone[4]; } Out;"
                , "void take(const uint16_t *p);"
                , "const In *in_of(const Out *o) { return &o->in; }"
                , "const int32_t *used_of(const In *i) { return &i->used; }"
                , "void ids_of(const Out *o) { take(o->ids); }"
                , "uint32_t lone_of(const Out *o) { return o->lone[1]; }"
                , "static void put(Out *o, const Out *from) { *o = *from; }"
                , "void run(Out *o, const Out *from) { put(o, from); }"
                ]
        it "changes what pointers to its fields point to" $
            mapM_ (\t -> changesLoc code "run" (LObject t) `shouldReturn` True) [("Out", 0), ("In", 0), ("int", 0), ("uint16_t", 0)]

        it "leaves the types of fields that no pointer points to" $
            changesLoc code "run" (LObject ("uint32_t", 0)) `shouldReturn` False

    describe "integer types with two names" $
        it "takes them as the same memory" $ do
            let code ty = ["static void put(" <> ty <> " *p) { " <> ty <> " *q = p; *q = 1; }", "void run(" <> ty <> " *p) { put(p); }"]
            changesLoc (code "unsigned int") "run" (LObject ("uint32_t", 0)) `shouldReturn` True
            changesLoc (code "int32_t") "run" (LObject ("int", 0)) `shouldReturn` True
            changesLoc (code "int32_t") "run" (LObject ("uint32_t", 0)) `shouldReturn` False

    describe "functions given to a library in a variable" $
        it "runs what the variable may hold" $ do
            let code f =
                    [ "typedef int cmp_cb(const void *a, const void *b);"
                    , "typedef struct Count { int calls; int other; } Count;"
                    , "static Count count = {0, 0};"
                    , "static int cmp(const void *a, const void *b) { ++count.calls; return 0; }"
                    , "static void sort(uint32_t *w, cmp_cb *f) { qsort(w, 4, sizeof(uint32_t), " <> f <> "); }"
                    , "void run(uint32_t *w) { sort(w, cmp); }"
                    ]
            mapM_ (\f -> changes (code f) "run" ("Count", "calls") `shouldReturn` True) ["f", "cmp", "&cmp"]
            changes (code "f") "run" ("Count", "other") `shouldReturn` False

    describe "long chains of calls" $
        it "changes what the last function changes" $ do
            let chain n = "typedef struct Foo { int i; int j; } Foo;" : "static void c0(Foo *f) { Foo *g = f; g->i = 1; }"
                    : [ "static void c" <> T.pack (show k) <> "(Foo *f) { c" <> T.pack (show (k - 1)) <> "(f); }" | k <- [1 .. n :: Int] ]
                    ++ ["void run(Foo *f) { c" <> T.pack (show n) <> "(f); }"]
            changes (chain 200) "run" ("Foo", "i") `shouldReturn` True
            changes (chain 200) "run" ("Foo", "j") `shouldReturn` False

    describe "array parameters and recursive macros" $ do
        it "tracks writes through array-syntax parameters (T a[N])" $ do
            changesLoc
                [ "static void fill(int a[4]) { a[0] = 1; }"
                , "void run(int *p) { fill(p); }"
                ] "run" (LObject ("int", 0)) `shouldReturn` True
            changesLoc
                [ "static void wrap(uint8_t buf[4]) { memset(buf, 0xff, 4); }"
                , "void run(uint8_t *q) { wrap(q); }"
                ] "run" (LObject ("byte", 0)) `shouldReturn` True

        it "terminates on directly recursive macros" $ do
            nodes <- mustParseNodes
                [ "#define DROP(p) DROP(p)"
                , "void g(int *_Nonnull p) { DROP(p); }"
                ]
            let env = collectEnv nodes
            res <- timeout 2000000 (evaluate (rawStructs (summarise env Nothing (returnedPlaces nodes) [("test.c", nodes)])))
            res `shouldSatisfy` (/= Nothing)

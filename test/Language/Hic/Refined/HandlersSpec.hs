{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.HandlersSpec (spec) where

import           Data.Fix                            (Fix (..))
import qualified Data.Map.Strict                     as Map
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import           Language.Cimple                     (NodeF (..))
import           Language.Hic.Refined.BufferSize     (returnedPlaces)
import           Language.Hic.Refined.BufferSize.Env (collectEnv, subnodes)
import           Language.Hic.Refined.Handlers       (Handlers (..), handlersOf,
                                                      ownerOf)
import           Language.Hic.Refined.SameObjects    (Fn (..), SameFacts (..),
                                                      functions, sameFacts)
import           Language.Hic.TestUtils              (mustParseNodes)
import           Test.Hspec

handlersWith :: Maybe (Set.Set Text) -> [Text] -> IO Handlers
handlersWith outside code = do
    nodes <- mustParseNodes code
    let env = collectEnv nodes
    return (handlersOf env outside (sfBacks (sameFacts env (returnedPlaces nodes) nodes)) nodes)

handlers :: [Text] -> IO Handlers
handlers = handlersWith Nothing

-- | Fixture defining @Conns@ with a callback field, two owning structs
-- (@Crypto@ and @Chat@), and @crypto_init@ registering @crypto_data@.
-- Callers append @chat_init@ or extra definitions.
conns :: [Text] -> [Text]
conns rest =
    [ "typedef int data_cb(void *_Nullable object, int n);"
    , "typedef struct Conns { data_cb *_Nullable data_callback; void *_Nullable data_object; } Conns;"
    , "Conns *_Nullable new_conns(void) { Conns *temp = (Conns *)calloc(1, sizeof(Conns)); if (temp == nullptr) { return nullptr; } return temp; }"
    , "void set_data_callback(Conns *_Nonnull c, data_cb *_Nullable data_callback, void *_Nullable object) { c->data_callback = data_callback; c->data_object = object; }"
    , "typedef struct Crypto { Conns *_Nullable conns; } Crypto;"
    , "typedef struct Chat { Conns *_Nullable conns; int id; } Chat;"
    , "static int crypto_data(void *_Nullable object, int n) { return n; }"
    , "static int chat_data(void *_Nullable object, int n) { return n + 1; }"
    , "Conns *_Nullable crypto_conns(const Crypto *_Nonnull c) { return c->conns; }"
    , "bool crypto_init(Crypto *_Nonnull c) { Conns *const conns = new_conns(); if (conns == nullptr) { return false; } c->conns = conns; set_data_callback(c->conns, &crypto_data, c); return true; }"
    ] ++ rest

chatInit :: Text
chatInit = "bool chat_init(Chat *_Nonnull chat) { Conns *conns = new_conns(); if (conns == nullptr) { return false; } chat->conns = conns; set_data_callback(chat->conns, &chat_data, chat); return true; }"

spec :: Spec
spec = describe "Handlers" $ do
    it "finds the fields that only hold an object made for them" $ do
        hd <- handlers (conns [chatInit])
        hdOwners hd `shouldBe` Map.fromList [(("Chat", "conns"), "Conns"), (("Crypto", "conns"), "Conns")]

    it "keeps the handlers of each owner apart" $ do
        hd <- handlers (conns [chatInit])
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Just (Map.fromList
            [ (("Chat", "conns"), Set.singleton "chat_data")
            , (("Crypto", "conns"), Set.singleton "crypto_data")
            ])

    it "takes a registration through a getter to be for the owner it returns" $ do
        hd <- handlers (conns [chatInit, "static int late_data(void *_Nullable object, int n) { return 0; }", "void crypto_late(Crypto *_Nonnull c) { set_data_callback(crypto_conns(c), &late_data, c); }"])
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Just (Map.fromList
            [ (("Chat", "conns"), Set.singleton "chat_data")
            , (("Crypto", "conns"), Set.fromList ["crypto_data", "late_data"])
            ])

    it "takes no field as an owner where the object made goes somewhere else too" $ do
        hd <- handlers (conns ["typedef struct Keep { Conns *_Nullable last; } Keep;", "bool chat_init(Chat *_Nonnull chat, Keep *_Nonnull keep) { Conns *conns = new_conns(); if (conns == nullptr) { return false; } chat->conns = conns; keep->last = conns; return true; }"])
        Map.keys (hdOwners hd) `shouldBe` [("Crypto", "conns")]

    it "keeps owner and handlers when callbacks are registered on the freshly-made local" $ do
        hd <- handlers (conns
            [ "bool chat_init(Chat *_Nonnull chat) {"
            , "  Conns *conns = new_conns();"
            , "  if (conns == nullptr) { return false; }"
            , "  chat->conns = conns;"
            , "  set_data_callback(conns, &chat_data, chat);"
            , "  return true;"
            , "}"
            ])
        hdOwners hd `shouldBe` Map.fromList [(("Chat", "conns"), "Conns"), (("Crypto", "conns"), "Conns")]
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Just (Map.fromList
            [ (("Chat", "conns"), Set.singleton "chat_data")
            , (("Crypto", "conns"), Set.singleton "crypto_data")
            ])

    it "drops ownership when the freshly-made local is passed to a function that stores it elsewhere" $ do
        hd <- handlers (conns
            [ "typedef struct Keep { Conns *_Nullable last; } Keep;"
            , "static void stash(Keep *_Nonnull keep, Conns *_Nonnull c) { keep->last = c; }"
            , "bool chat_init(Chat *_Nonnull chat, Keep *_Nonnull keep) {"
            , "  Conns *conns = new_conns();"
            , "  if (conns == nullptr) { return false; }"
            , "  chat->conns = conns;"
            , "  stash(keep, conns);"
            , "  set_data_callback(conns, &chat_data, chat);"
            , "  return true;"
            , "}"
            ])
        Map.keys (hdOwners hd) `shouldBe` [("Crypto", "conns")]
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

    it "knows no handlers by owner where a registration has no owner shown" $ do
        hd <- handlers (conns [chatInit, "void any_init(Conns *_Nonnull c) { set_data_callback(c, &chat_data, nullptr); }"])
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

    it "knows none where the setter is used as a value" $ do
        hd <- handlers (conns [chatInit, "typedef void set_cb(Conns *_Nonnull c, data_cb *_Nullable cb, void *_Nullable object);", "set_cb *_Nonnull the_setter(void) { return set_data_callback; }"])
        Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

    it "knows a field every setter call gives the object itself" $ do
        hd <- handlers
            [ "typedef int data_cb(void *_Nullable object, int n);"
            , "typedef struct Con { data_cb *_Nullable data_callback; void *_Nullable data_object; void *_Nullable other_object; } Con;"
            , "void data_handler(Con *_Nonnull con, data_cb *_Nullable cb, void *_Nullable object) { con->data_callback = cb; con->data_object = object; }"
            , "void other_handler(Con *_Nonnull con, void *_Nullable object) { con->other_object = object; }"
            , "static int on_data(void *_Nullable object, int n) { return n; }"
            , "void con_init(Con *_Nonnull con, int *_Nonnull x) { data_handler(con, &on_data, con); other_handler(con, x); }"
            , "void con_again(Con *_Nonnull con) { data_handler(con, &on_data, con); other_handler(con, con); }"
            ]
        hdSelves hd `shouldBe` Set.singleton ("Con", "data_object")

    it "knows the functions that return what has the owner of an argument" $ do
        hd <- handlers
            [ "typedef struct Con { void *_Nullable parent; int id; } Con;"
            , "typedef struct Slot { Con *_Nullable con; } Slot;"
            , "typedef struct Conns { Slot slots[4]; int n; } Conns;"
            , "Con *_Nullable new_con(void *_Nullable parent) { Con *temp = (Con *)calloc(1, sizeof(Con)); if (temp == nullptr) { return nullptr; } temp->parent = parent; return temp; }"
            , "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "void *_Nullable con_parent(const Con *_Nonnull con) { return con->parent; }"
            , "Slot *_Nullable get_slot(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return nullptr; } return &c->slots[i]; }"
            , "int con_id(const Con *_Nonnull con) { return con->id; }"
            ]
        hdCarriers hd `shouldBe` Map.fromList [("con_parent", 0), ("get_slot", 0)]

    describe "cases that drop handlers or owners" $ do
        it "does not mark a function as a carrier when it returns a different owner" $ do
            hd <- handlers (conns [chatInit, "Conns *_Nullable pick(Conns *_Nonnull unused, Crypto *_Nonnull c) { return c->conns; }"])
            Map.lookup "pick" (hdCarriers hd) `shouldBe` Nothing

        it "drops callback handlers when the callback field's address is taken" $ do
            hdBody <- handlers (conns [chatInit, "void take_addr(Conns *_Nonnull c) { data_cb **p = &c->data_callback; *p = &chat_data; }"])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hdBody) `shouldBe` Nothing
            hdTop <- handlers (conns [chatInit, "static Conns g_conns = {nullptr};", "static void *gp = &g_conns.data_callback;"])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hdTop) `shouldBe` Nothing

        it "drops callback handlers and owners when structs or enclosing wrappers are copied" $ do
            hdDirect <- handlers (conns [chatInit, "void copy_conns(Conns *_Nonnull a, const Conns *_Nonnull b) { *a = *b; }"])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hdDirect) `shouldBe` Nothing
            hdWrap <- handlers (conns
                [ chatInit
                , "typedef struct Wrap { Conns inner; } Wrap;"
                , "void copy_wrap(Wrap *_Nonnull a, const Wrap *_Nonnull b) { *a = *b; }"
                ])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hdWrap) `shouldBe` Nothing
            hdOwnerWrap <- handlers (conns
                [ chatInit
                , "typedef struct WrapChat { Chat ch; } WrapChat;"
                , "void copy_chat(WrapChat *_Nonnull a, const WrapChat *_Nonnull b) { *a = *b; }"
                ])
            Map.member ("Chat", "conns") (hdOwners hdOwnerWrap) `shouldBe` False

        it "drops callback handlers when the field has a non-zero initialiser" $ do
            hd <- handlers (conns [chatInit, "void sneak(void) { Conns tmp = { &chat_data, nullptr }; if (tmp.data_callback != nullptr) { return; } }"])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

        it "drops callback handlers when the setter escapes via a global table" $ do
            hd <- handlers (conns
                [ chatInit
                , "typedef void set_cb(Conns *_Nonnull c, data_cb *_Nullable cb, void *_Nullable object);"
                , "typedef struct Setter_Table { set_cb *_Nonnull fn; } Setter_Table;"
                , "static const Setter_Table tbl = { set_data_callback };"
                ])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

        it "drops callback handlers when a non-static setter is callable from outside" $ do
            hd <- handlersWith (Just (Set.singleton "set_data_callback")) (conns [chatInit])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

        it "does not treat globals as local variables in valuesOf" $ do
            hd <- handlers (conns
                [ chatInit
                , "static Conns *_Nullable g_conns = nullptr;"
                , "void store_crypto(Crypto *_Nonnull cr) { g_conns = cr->conns; }"
                , "void reg_global(Chat *_Nonnull ch) { g_conns = ch->conns; set_data_callback(g_conns, &chat_data, ch); }"
                ])
            Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing

        it "does not step through pointer-to-pointer deref or pointer-array indexing in ownerOf" $ do
            hd <- handlers (conns
                [ chatInit
                , "Conns *_Nullable via_pp(Conns *_Nullable *_Nonnull pp) { return *pp; }"
                , "Conns *_Nullable via_arr(Conns *_Nullable arr[_Nonnull 4], uint32_t i) { if (i >= 4) { return nullptr; } return arr[i]; }"
                ])
            Map.lookup "via_pp" (hdCarriers hd) `shouldBe` Nothing
            Map.lookup "via_arr" (hdCarriers hd) `shouldBe` Nothing

        it "does not carry an unrelated struct's owner across a back-pointer field" $ do
            let code = conns
                    [ chatInit
                    , "typedef struct Con { void *_Nullable parent; } Con;"
                    , "typedef struct Slot { Con *_Nullable con; } Slot;"
                    , "typedef struct Hub { Slot slots[4]; } Hub;"
                    , "typedef struct Other { Con *_Nullable con; } Other;"
                    , "Con *_Nullable new_con(void *_Nullable parent) { Con *temp = (Con *)calloc(1, sizeof(Con)); if (temp == nullptr) { return nullptr; } temp->parent = parent; return temp; }"
                    , "void add_slot(Hub *_Nonnull h, uint32_t i) { if (i >= 4) { return; } Slot *slot = &h->slots[i]; slot->con = new_con(h); }"
                    , "void *_Nullable con_parent(const Con *_Nonnull con) { return con->parent; }"
                    , "void other_init(Other *_Nonnull o, Crypto *_Nonnull cr) { Con *c = new_con(cr->conns); if (c == nullptr) { return; } o->con = c; }"
                    , "void sneak_reg(Other *_Nonnull o) { Conns *c = (Conns *)o->con->parent; if (c != nullptr) { set_data_callback(c, &chat_data, nullptr); } }"
                    , "void *via_carrier(Other *_Nonnull o) { return con_parent(o->con); }"
                    ]
            nodes <- mustParseNodes code
            let env = collectEnv nodes
                hd = handlersOf env Nothing (sfBacks (sameFacts env (returnedPlaces nodes) nodes)) nodes
            Map.lookup ("Conns", "data_callback") (hdCallbacks hd) `shouldBe` Nothing
            case [ (fn, e) | fn <- functions env nodes, fnName fn == "via_carrier", Fix (Return (Just e)) <- subnodes (fnBody fn) ] of
                [(fn, e)] -> ownerOf env hd Nothing fn e `shouldBe` Nothing
                _         -> expectationFailure "expected return in via_carrier"

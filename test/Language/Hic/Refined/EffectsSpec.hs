{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.EffectsSpec (spec) where

import           Data.Fix                            (Fix (..))
import qualified Data.Map.Strict                     as Map
import           Data.Text                           (Text)
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import           Language.Hic.Refined.BufferSize     (returnedPlaces)
import           Language.Hic.Refined.BufferSize.Env (CType (..), collectEnv,
                                                      subnodes)
import           Language.Hic.Refined.Effects        (Loc (..), callEffects,
                                                      mayChange, summarise,
                                                      typeKey)
import           Language.Hic.TestUtils              (mustParseNodes)
import           Test.Hspec

-- | Returns whether the single call in the named function may write to the
-- given @int@ struct field.
changes :: [Text] -> Text -> (Text, Text) -> IO Bool
changes code caller (st, f) = do
    nodes <- mustParseNodes code
    let env = collectEnv nodes
        sm = summarise env Nothing (returnedPlaces nodes) nodes
        calls = [ (g, args) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) body) <- concatMap subnodes nodes, name == caller, Fix (FunctionCall g args) <- subnodes body ]
    case calls of
        [(g, args)] -> return (mayChange sm (callEffects sm Map.empty (const False) (const Nothing) g args) [LField st f (typeKey env (CType "int" 0 []))])
        _ -> fail "expected one call"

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

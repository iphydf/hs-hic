{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.SameObjectsSpec (spec) where

import           Data.Text                             (Text)
import           Language.Hic.Refined.BufferSize       (returnedPlaces)
import           Language.Hic.Refined.BufferSize.Env   (collectEnv)
import           Language.Hic.Refined.BufferSize.Paths (Step (..))
import           Language.Hic.Refined.SameObjects      (Same (..),
                                                        SameFacts (..),
                                                        sameFacts)
import           Language.Hic.TestUtils                (mustParseNodes)
import           Test.Hspec

backs :: [Text] -> IO [Same]
backs code = do
    nodes <- mustParseNodes code
    return (sfBacks (sameFacts (collectEnv nodes) (returnedPlaces nodes) nodes))

-- | Fixture with @Conns@ holding an array of connection slots and @new_con@
-- storing its @parent@ argument on the allocated @Con@.
slots :: [Text] -> [Text]
slots rest =
    [ "typedef struct Con { void *_Nullable parent; int id; } Con;"
    , "typedef struct Slot { Con *_Nullable con; } Slot;"
    , "typedef struct Conns { Slot slots[4]; int n; } Conns;"
    , "Con *_Nullable new_con(void *_Nullable parent) { Con *temp = (Con *)calloc(1, sizeof(Con)); if (temp == nullptr) { return nullptr; } temp->parent = parent; return temp; }"
    ] ++ rest

spec :: Spec
spec = describe "SameObjects" $ do
    it "knows an object made with the one holding it to point back to that" $
        backs (slots ["bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"])
            `shouldReturn` [Same "Conns" [Field "slots", Index "*" True, Field "con", Deref, Field "parent"] []]

    it "knows nothing of it where one store gives it another object" $
        backs (slots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "bool lend(Conns *_Nonnull c, Conns *_Nonnull other) { c->slots[0].con = new_con(other); return c->slots[0].con != nullptr; }"
            ]) `shouldReturn` []

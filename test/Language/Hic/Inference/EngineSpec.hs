{-# LANGUAGE FlexibleContexts  #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Inference.EngineSpec
    ( checkInference
    , checkRefactoring
    , mustParse
    , mustParseNodes
    , spec
    ) where

import qualified Data.Map.Strict               as Map
import           Data.Text                     (Text)
import qualified Data.Text                     as T
import           GHC.Stack                     (HasCallStack)
import           Test.Hspec                    (Spec, it, shouldBe,
                                                shouldContain)

import qualified Language.Cimple                                 as C
import qualified Language.Cimple.Program                         as Program
import           Language.Hic.Inference                          (lower)
import           Language.Hic.Inference.Engine                   (inferProgram)
import           Language.Hic.Inference.Program                  (fromCimple,
                                                                  fromCimpleWith,
                                                                  progAsts,
                                                                  progDiagnostics,
                                                                  toCimple)
import           Language.Hic.Pretty                             (showNodePlain)
import           Language.Hic.TestUtils                          (mustParse,
                                                                  mustParseNodes)
import           Language.Hic.TypeSystem.Ordered.HotspotAnalysis (garTypeSystem,
                                                                  runGlobalStructuralAnalysis)

checkInference :: HasCallStack => [Text] -> [Text] -> Spec
checkInference input expectedHic = checkRefactoring input expectedHic input

checkRefactoring :: HasCallStack => [Text] -> [Text] -> [Text] -> Spec
checkRefactoring input expectedHic expectedRefactored =
    let desc = case input of
            (x:_) -> T.unpack x
            []    -> "empty input"
    in it desc $ do
    prog <- mustParse input
    let (hicAsts, diags) = inferProgram prog
    diags `shouldBe` []
    hicNodes <- case Map.lookup "test.c" hicAsts of
        Just nodes | not (null nodes) -> return nodes
        _                             -> fail "expected at least one hic node"

    -- Check pretty-printed Hic
    let printed = T.intercalate "\n" $ map showNodePlain hicNodes
    printed `shouldBe` T.intercalate "\n" expectedHic

    -- Check reversibility against refactored version
    let lowered = map lower hicNodes
    refactoredNodes <- mustParseNodes expectedRefactored
    map (C.removeSloc . C.elideGroups) lowered `shouldBe` map (C.removeSloc . C.elideGroups) refactoredNodes

spec :: Spec
spec = do
    it "combines multiple inference features" $ do
        prog <- mustParse
            [ "typedef enum Tox_Event_Type { TOX_EVENT_FRIEND_MESSAGE } Tox_Event_Type;"
            , "typedef union Tox_Event_Data { struct Tox_Event_Friend_Message *friend_message; } Tox_Event_Data;"
            , "struct Tox_Event { Tox_Event_Type type; Tox_Event_Data data; };"
            , "void handle_events(struct Tox_Event *events, int count) {"
            , "    for (int i = 0; i < count; ++i) {"
            , "        switch (events[i].type) {"
            , "            case TOX_EVENT_FRIEND_MESSAGE: {"
            , "                handle_message(events[i].data.friend_message);"
            , "                break;"
            , "            }"
            , "        }"
            , "    }"
            , "}"
            ]
        let (hicAsts, diags) = inferProgram prog
        diags `shouldBe` []
        hicNodes <- case Map.lookup "test.c" hicAsts of
            Just nodes -> return nodes
            _          -> fail "expected test.c in program"

        let printed = T.unpack $ T.intercalate "\n" $ map showNodePlain hicNodes
        -- We expect a ForEach containing a Match
        printed `shouldContain` "for_each i in events"
        printed `shouldContain` "match i {"
        printed `shouldContain` "TOX_EVENT_FRIEND_MESSAGE => {"
        printed `shouldContain` "handle_message(i.friend_message);"

        -- Round-trip back to Cimple via Program.fromCimple / toCimple must be lossless
        let hicProg = fromCimple prog
        progDiagnostics hicProg `shouldBe` []
        let normalize = map (C.removeSloc . C.elideGroups)
        map (\(f, ns) -> (f, normalize ns)) (Program.toList (toCimple hicProg))
            `shouldBe` map (\(f, ns) -> (f, normalize ns)) (Program.toList prog)

    it "fromCimpleWith matches fromCimple when reusing a precomputed TypeSystem" $ do
        prog <- mustParse
            [ "typedef enum Tox_Event_Type { TOX_EVENT_FRIEND_MESSAGE } Tox_Event_Type;"
            , "typedef union Tox_Event_Data { struct Tox_Event_Friend_Message *friend_message; } Tox_Event_Data;"
            , "struct Tox_Event { Tox_Event_Type type; Tox_Event_Data data; };"
            , "void f(struct Tox_Event event) {"
            , "    switch (event.type) {"
            , "        case TOX_EVENT_FRIEND_MESSAGE: {"
            , "            handle_message(event.data.friend_message);"
            , "            break;"
            , "        }"
            , "    }"
            , "}"
            ]
        let ts = garTypeSystem (runGlobalStructuralAnalysis prog)
            p1 = fromCimple prog
            p2 = fromCimpleWith ts prog
        progDiagnostics p2 `shouldBe` progDiagnostics p1
        progAsts p2 `shouldBe` progAsts p1

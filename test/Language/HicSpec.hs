{-# LANGUAGE OverloadedStrings #-}
module Language.HicSpec (spec) where

import           Data.IORef                                (modifyIORef',
                                                            newIORef, readIORef)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (isJust, isNothing)
import           Language.Hic                              (HicState (..),
                                                            Phase (..),
                                                            emptyState,
                                                            executePhase)
import           Language.Hic.Core.Pretty                  (showType)
import           Language.Hic.TestUtils                    (mustParse)
import           Language.Hic.TypeSystem.Ordered.Base      (OrderedSolverResult (..))
import           Language.Hic.TypeSystem.Ordered.CallGraph (CallGraphResult (..))
import           Test.Hspec

spec :: Spec
spec = describe "Language.Hic.executePhase" $ do
    it "runs dependencies automatically when jumping straight to PhaseSolving" $ do
        prog <- mustParse
            [ "int inc(int x) { return x + 1; }"
            , "int call_inc(int y) { return inc(y); }"
            ]
        logRef <- newIORef []
        let logger msg = modifyIORef' logRef (msg :)

        let s0 = emptyState prog
        hsGlobalStruct s0 `shouldSatisfy` isNothing
        hsOrderedResult s0 `shouldSatisfy` isNothing

        s1 <- executePhase logger s0 PhaseSolving
        hsGlobalStruct s1 `shouldSatisfy` isJust
        hsArrayUsage s1 `shouldSatisfy` isJust
        hsCallGraph s1 `shouldSatisfy` isJust
        hsInvariants s1 `shouldSatisfy` isJust
        hsNullability s1 `shouldSatisfy` isJust
        hsConstraintGen s1 `shouldSatisfy` isJust
        case hsOrderedResult s1 of
            Nothing -> expectationFailure "expected hsOrderedResult to be populated"
            Just res -> do
                osrErrors res `shouldSatisfy` null
                fmap showType (Map.lookup "inc" (osrInferredSigs res))
                    `shouldBe` Just "int32_t(int32_t x)"
                fmap showType (Map.lookup "call_inc" (osrInferredSigs res))
                    `shouldBe` Just "int32_t(int32_t y)"

        logs1 <- readIORef logRef
        logs1 `shouldSatisfy` (not . null)

        -- Re-executing an already completed phase is a no-op.
        writeCountBefore <- length <$> readIORef logRef
        _ <- executePhase logger s1 PhaseSolving
        writeCountAfter <- length <$> readIORef logRef
        writeCountAfter `shouldBe` writeCountBefore

    it "stops cleanly at an intermediate phase without running later phases" $ do
        prog <- mustParse ["int f(int x) { return x; }"]
        s1 <- executePhase (\_ -> return ()) (emptyState prog) PhaseCallGraph
        hsCallGraph s1 `shouldSatisfy` isJust
        maybe [] cgrSccs (hsCallGraph s1) `shouldSatisfy` (not . null)
        hsGlobalStruct s1 `shouldSatisfy` isNothing
        hsConstraintGen s1 `shouldSatisfy` isNothing
        hsOrderedResult s1 `shouldSatisfy` isNothing

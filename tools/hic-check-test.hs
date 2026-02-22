{-# LANGUAGE LambdaCase #-}
-- | Tests the command line of @hic-check@: exit codes, messages, and options.
-- @test/programs@ is for what the checks report.
--
-- usage: hic-check-test HIC_CHECK
module Main (main) where

import           Control.Monad      (forM_)
import           Data.List          (isInfixOf)
import           Data.Maybe         (fromMaybe)
import           System.Directory   (getTemporaryDirectory)
import           System.Environment (getArgs, lookupEnv, withArgs)
import           System.Exit        (ExitCode (..))
import           System.FilePath    ((</>))
import           System.Process     (readProcessWithExitCode)
import           System.Timeout     (timeout)
import           Test.Hspec

main :: IO ()
main = getArgs >>= \case
    [hic] -> do
        work <- maybe getTemporaryDirectory return =<< lookupEnv "TEST_TMPDIR"
        withArgs [] (hspec (spec hic work))
    _ -> error "usage: hic-check-test HIC_CHECK"

spec :: FilePath -> FilePath -> Spec
spec hic work = describe "hic-check" $ do
    let -- Write a file for the test and return its path.
        file name content = do
            writeFile (work </> name) (unlines content)
            return (work </> name)
        run args = do
            (code, out, err) <- fromMaybe (error "hic-check didn't end") <$>
                timeout 2000000 (readProcessWithExitCode hic args "")
            return (code, out ++ err)
        accepts args = do
            (code, out) <- run args
            (code, out) `shouldSatisfy` ((== ExitSuccess) . fst)
            return out
        rejects args = do
            (code, out) <- run args
            (code, out) `shouldSatisfy` ((/= ExitSuccess) . fst)
            return out
        says out text = out `shouldSatisfy` (text `isInfixOf`)
        doesn'tSay out text = out `shouldSatisfy` (not . (text `isInfixOf`))
        solvers = ["simple", "ordered", "refined"]
        ok = file "ok.c"
            [ "int32_t identity(int32_t a) {"
            , "    return a;"
            , "}"
            ]
        badCast = file "bad_cast.c"
            [ "void f(int32_t *p) {"
            , "    float *fp = (float *)p;"
            , "}"
            ]
        closed = file "closed.c"
            [ "uint8_t read_first(const uint8_t *_Nonnull buf, uint32_t len) {"
            , "    return buf[0];"
            , "}"
            , "uint8_t entry(void) {"
            , "    uint8_t data[4] = {0};"
            , "    return read_first(data, 4);"
            , "}"
            ]

    describe "--solver" $ do
        forM_ solvers $ \solver -> do
            it ("accepts a valid file with " ++ solver) $ do
                path <- ok
                out <- accepts ["--solver", solver, path]
                if solver == "refined"
                    then do
                        out `says` "Refined check successful."
                        out `doesn'tSay` "Type check successful."
                    else out `says` "Type check successful."

            it ("rejects a type error with " ++ solver) $ do
                path <- file "bad_assign.c"
                    [ "void f(int32_t *p) {"
                    , "    int32_t x = p;"
                    , "}"
                    ]
                out <- rejects ["--solver", solver, path]
                out `doesn'tSay` "check successful."

    describe "--allow-casts" $ do
        it "is needed for a cast between incompatible types" $ do
            path <- badCast
            out <- rejects [path]
            out `says` "cast between incompatible types"

        it "accepts the casts in the named file" $ do
            path <- badCast
            _ <- accepts ["--allow-casts", "bad_cast.c", path]
            return ()

        it "doesn't accept those in other files" $ do
            path <- badCast
            out <- rejects ["--allow-casts", "other.c", path]
            out `says` "cast between incompatible types"

    describe "--called-outside" $ do
        it "lets us trust the calls in the program" $ do
            path <- closed
            outside <- file "outside.txt" ["entry"]
            _ <- accepts ["--called-outside", outside, path]
            return ()

        it "is needed for that" $ do
            path <- closed
            out <- rejects [path]
            out `says` "0 may be out of bounds of buf"

    describe "--stop-after" $
        it "stops early and writes the results so far" $ do
            path <- ok
            let base = work </> "dump"
            out <- accepts ["--solver", "ordered", "--stop-after", "nullability", "--dump-json", base, path]
            out `doesn'tSay` "Type check successful."
            json <- readFile (base ++ "-nullability.json")
            json `says` "nrFunctionFacts"
            json `says` "nrStatementFacts"

    it "reports errors in a file without types" $ do
        path <- file "bad_macro.c" ["#define BAD_COPY(a, b) do { strcpy(a, b); } while (0)"]
        out <- rejects [path]
        out `says` "Refined check failed."

    it "shows a valid default solver in --help without printing Total time" $ do
        out <- accepts ["--help"]
        out `says` "(default: refined)"
        out `doesn'tSay` "SolverRefined"
        out `doesn'tSay` "Total time:"

    it "treats negative --max-errors as unlimited without a bogus elided count" $ do
        path <- file "bad_macro_unlim.c" ["#define BAD_COPY(a, b) do { strcpy(a, b); } while (0)"]
        out <- rejects ["--max-errors", "-1", path]
        out `says` "Refined check failed."
        out `doesn'tSay` "more errors elided"

    it "ends on a struct that contains itself, which isn't C" $ do
        path <- file "self.c"
            [ "struct Self { struct Self x; };"
            , "void f(struct Self *_Nonnull a) { a->x = a->x; }"
            ]
        _ <- run [path]
        return ()

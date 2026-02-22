{-# LANGUAGE OverloadedStrings #-}
-- | Checks the programs in @test/programs@ like @hic-check@ does. A comment
-- @// error: text@ at the end of a line says what we must report for that line.
-- We must accept everything else. A directory is one program.
module Language.Hic.ProgramsSpec (spec) where

import           Control.Exception                               (evaluate)
import           Control.Monad                                   (forM, forM_)
import           Data.List                                       (isPrefixOf,
                                                                  isSuffixOf,
                                                                  nub, partition,
                                                                  sort)
import           Data.Maybe                                      (fromMaybe,
                                                                  listToMaybe)
import           Data.Text                                       (Text)
import qualified Data.Text                                       as T
import qualified Data.Text.IO                                    as T
import           Language.Hic.Core.Errors                        (Context (..),
                                                                  ErrorInfo (..))
import           Language.Hic.Core.Pretty                        (ppErrorInfo,
                                                                  renderPlain)
import           Language.Hic.Inference.Program                  (changedByRoundTrip,
                                                                  fromCimpleWith)
import           Language.Hic.Refined.Inference                  (inferRefined,
                                                                  rrErrors)
import           Language.Hic.TestUtils                          (mustParseFiles)
import           Language.Hic.TypeSystem.Ordered.HotspotAnalysis (garTypeSystem,
                                                                  runGlobalStructuralAnalysis)
import           System.Directory                                (doesDirectoryExist,
                                                                  listDirectory)
import           System.FilePath                                 ((</>))
import           System.Timeout                                  (timeout)
import           Test.Hspec

-- | Name of a program and its files, headers first.
type Source = (String, [(FilePath, [Text])])

examples :: IO [Source]
examples = do
    -- Bazel runs tests in the directory above this one.
    inBazel <- doesDirectoryExist ("hs-hic" </> "test" </> "programs")
    let dir = (if inBazel then "hs-hic" else ".") </> "test" </> "programs"
    names <- sort . filter (not . ("." `isPrefixOf`)) <$> listDirectory dir
    forM names $ \name -> do
        isDir <- doesDirectoryExist (dir </> name)
        files <- if isDir then map (name </>) . sort <$> listDirectory (dir </> name) else return [name]
        let (headers, sources) = partition (".h" `isSuffixOf`) files
        contents <- mapM (fmap T.lines . T.readFile . (dir </>)) (headers ++ sources)
        -- We only find included files by absolute paths.
        return (name, zip (map ("/" </>) (headers ++ sources)) contents)

-- | Split a line into the code and the reports that we expect for it.
expectations :: Text -> (Text, [Text])
expectations line = case T.splitOn " // error: " line of
    code : errors -> (code, errors)
    []            -> (line, [])

-- | A report as @file:line: text@, without the details below it.
summary :: ErrorInfo p -> Text
summary err = T.takeWhile (/= '\n') (renderPlain (ppErrorInfo path err Nothing))
  where
    path = fromMaybe "unknown" (listToMaybe [ file | InFile file <- errContext err ])

spec :: Spec
spec = describe "Programs" $ do
    programs <- runIO examples
    it "are there" $ programs `shouldSatisfy` (not . null)
    forM_ programs $ \(name, files) -> it name $ do
        program <- mustParseFiles [ (path, map (fst . expectations) code) | (path, code) <- files ]
        let types = garTypeSystem (runGlobalStructuralAnalysis program)
            hic = fromCimpleWith types program
            reports = nub (map summary (rrErrors (inferRefined types hic)))
            expected =
                [ T.pack path <> ":" <> T.pack (show n) <> ": " <> err
                | (path, code) <- files, (n, line) <- zip [1 :: Int ..] code, err <- snd (expectations line) ]
        [ path | (path, _, _) <- changedByRoundTrip program hic ] `shouldBe` []
        done <- timeout 10000000 (evaluate (sum (map T.length reports)))
        done `shouldSatisfy` (/= Nothing)
        reports `shouldMatchList` expected

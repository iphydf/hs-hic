{-# LANGUAGE FlexibleContexts  #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.TestUtils
    ( mustParse
    , mustParseFiles
    , mustParseNodes
    , wrapParamAt
    ) where

import           Data.Fix                (Fix (..), foldFix)
import           Data.Text               (Text)
import qualified Data.Text               as T
import           GHC.Stack               (HasCallStack)

import qualified Language.Cimple         as C
import qualified Language.Cimple.IO      as C
import qualified Language.Cimple.Program as C

mustParse :: (HasCallStack, MonadFail m) => [Text] -> m (C.Program Text)
mustParse code =
    case C.parseText $ T.unlines code of
        Left err -> fail err
        Right nodes -> case C.fromList [("test.c", nodes)] of
            Left err -> fail err
            Right ok -> return ok

mustParseFiles :: (HasCallStack, MonadFail m) => [(FilePath, [Text])] -> m (C.Program Text)
mustParseFiles files = do
    asts <- mapM (\(path, code) -> either fail (return . (,) path) (C.parseText (T.unlines code))) files
    either fail return (C.fromList asts)

mustParseNodes :: (HasCallStack, MonadFail m) => [Text] -> m [C.Node (C.Lexeme Text)]
mustParseNodes code = do
    prog <- mustParse code
    case lookup "test.c" (C.toList prog) of
        Just nodes -> return nodes
        Nothing    -> fail "expected test.c in program"

-- | Wrap parameter @k@ (0-based) of function @fn@ in the given AST wrapper
-- (e.g. 'C.NonNullParam' or 'C.NullableParam').
wrapParamAt
    :: Text -> Int
    -> (C.Node (C.Lexeme Text) -> C.NodeF (C.Lexeme Text) (C.Node (C.Lexeme Text)))
    -> [C.Node (C.Lexeme Text)] -> [C.Node (C.Lexeme Text)]
wrapParamAt fn k wrap = map (foldFix step)
  where
    step (C.FunctionPrototype ret name@(C.L _ _ n) params)
        | n == fn = Fix (C.FunctionPrototype ret name (zipWith (\i p -> if i == k then Fix (wrap p) else p) [0 ..] params))
    step node = Fix node

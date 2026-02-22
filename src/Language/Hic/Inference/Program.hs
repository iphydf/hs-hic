{-# LANGUAGE RecordWildCards     #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StrictData          #-}
module Language.Hic.Inference.Program
    ( Program (..)
    , fromCimple
    , fromCimpleWith
    , toCimple
    , changedByRoundTrip
    ) where

import           Data.Fix                             (Fix (..))
import           Data.Functor.Identity                (Identity, runIdentity)
import           Data.Map.Strict                      (Map)
import qualified Data.Map.Strict                      as Map
import           Data.Text                            (Text)
import qualified Language.Cimple                      as C
import qualified Language.Cimple.Program              as Program
import           Language.Hic.Ast                     (Node)
import           Language.Hic.Inference               (lower)
import           Language.Hic.Inference.Engine        (inferProgram,
                                                       inferProgramWith)
import           Language.Hic.Inference.Program.Types (Program (..))
import qualified Language.Hic.TypeSystem.Core.Base    as TS

-- | Converts a standard Cimple Program to a high-level Hic Program.
-- This is where global inference happens.
fromCimple :: Program.Program Text -> Program (C.Lexeme Text)
fromCimple = fromResult . inferProgram

-- | Like 'fromCimple', reusing a precomputed 'TS.TypeSystem'.
fromCimpleWith :: TS.TypeSystem -> Program.Program Text -> Program (C.Lexeme Text)
fromCimpleWith typeSystem = fromResult . inferProgramWith typeSystem

fromResult :: (Map FilePath [Node (C.Lexeme Text)], [Text]) -> Program (C.Lexeme Text)
fromResult (hicAsts, diags) = Program
    { progAsts = hicAsts
    , progDiagnostics = diags
    }

-- | Lowers a Hic Program back to a standard Cimple Program.
toCimple :: Program (C.Lexeme Text) -> Program.Program Text
toCimple Program{..} =
    case Program.fromList (Map.toList $ Map.map (map lower) progAsts) of
        Left err -> error $ "Hic.toCimple: " ++ err
        Right p  -> p

-- | The files that lowering doesn't give back as they were, with the code before
-- and after it. We ignore source positions and 'C.Group's.
changedByRoundTrip :: Program.Program Text -> Program (C.Lexeme Text) -> [(FilePath, [C.Node (C.Lexeme Text)], [C.Node (C.Lexeme Text)])]
changedByRoundTrip program hic =
    [ (path, before, after)
    | (path, nodes) <- Program.toList program
    , let before = comparable nodes
          after = comparable (Map.findWithDefault [] path lowered)
    , before /= after ]
  where
    lowered = Map.fromList (Program.toList (toCimple hic))

-- | Normalise AST nodes for round-trip comparison by stripping source
-- locations and flattening 'C.Group' nodes in a single pass (equivalent to
-- @'C.removeSloc' . 'C.elideGroups'@).
comparable :: [C.Node (C.Lexeme Text)] -> [C.Node (C.Lexeme Text)]
comparable = map (runIdentity . C.mapAst actions)
  where
    actions :: C.IdentityActions Identity Text
    actions = C.identityActions
        { C.doLexeme = \_ (C.L _ c t) _ -> pure (C.L (C.AlexPn 0 0 0) c t)
        , C.doNodes = \_ _ next -> concatMap flatten <$> next
        }
    flatten (Fix (C.Group ns)) = concatMap flatten ns
    flatten n                  = [n]

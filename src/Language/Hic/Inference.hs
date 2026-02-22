{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
module Language.Hic.Inference
    ( lower
    , withoutGroups
    ) where

import           Data.Fix                                  (Fix (..), foldFix,
                                                            unFix)
import           Data.Maybe                                (listToMaybe,
                                                            mapMaybe)
import qualified Language.Cimple                           as C
import           Language.Hic.Ast
import           Language.Hic.Inference.Feature            (featureLower)
import qualified Language.Hic.Inference.Passes.Iteration   as Iteration
import qualified Language.Hic.Inference.Passes.Raise       as Raise
import qualified Language.Hic.Inference.Passes.Scoped      as Scoped
import qualified Language.Hic.Inference.Passes.TaggedUnion as TaggedUnion

-- | Lowers a Hic AST back to a standard Cimple AST.
lower :: Node lexeme -> C.Node lexeme
lower = foldFix $ \case
    CimpleNode f -> Fix f
    HicNode h    -> lowerHic h

-- | Put the statements in a 'C.Group' into the block around it. Lowering and the
-- parser make these groups. The checks look at the statements of a block one
-- after the other.
withoutGroups :: C.Node lexeme -> C.Node lexeme
withoutGroups = foldFix $ \case
    C.CompoundStmt ss          -> Fix (C.CompoundStmt (flat ss))
    C.SwitchStmt c ss          -> Fix (C.SwitchStmt c (flat ss))
    C.PreprocIf c ss e         -> Fix (C.PreprocIf c (flat ss) e)
    C.PreprocIfdef c ss e      -> Fix (C.PreprocIfdef c (flat ss) e)
    C.PreprocIfndef c ss e     -> Fix (C.PreprocIfndef c (flat ss) e)
    C.PreprocElif c ss e       -> Fix (C.PreprocElif c (flat ss) e)
    C.PreprocElse ss           -> Fix (C.PreprocElse (flat ss))
    C.PreprocScopedDefine d ss u -> Fix (C.PreprocScopedDefine d (flat ss) u)
    f                          -> Fix f
  where
    flat = concatMap (\s -> case unFix s of { C.Group ss -> flat ss; _ -> [s] })

lowerHic :: HicNode lexeme (C.Node lexeme) -> C.Node lexeme
lowerHic h =
    let features = [TaggedUnion.feature, Scoped.feature, Raise.feature, Iteration.feature]
        applyLower f = featureLower f h
    in case listToMaybe $ mapMaybe applyLower features of
        Just n  -> n
        Nothing -> error "lowerHic: No feature could lower this node"

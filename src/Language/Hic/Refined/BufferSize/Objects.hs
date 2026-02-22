{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Find the struct fields that say how many channels an @OpusDecoder *@ or
-- @OpusEncoder *@ in the same struct has.
--
-- We only find the fields here. The buffer checks make sure that they have the
-- right number.
module Language.Hic.Refined.BufferSize.Objects
    ( numbersOf
    ) where

import           Control.Monad                            (guard)
import           Data.Fix                                 (Fix (..))
import           Data.List                                (elemIndex)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (mapMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Refined.BufferSize.Env      (Env, isNullptr,
                                                           stripped, subnodes)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries
import           Language.Hic.Refined.SameObjects         (Fn (..), fieldOf,
                                                           functions)

type Node = C.Node (Lexeme Text)

-- | Get the field with the number for each @(struct, field)@ with an object.
-- Every function that stores the object has to store the number, too.
numbersOf :: Env -> [Node] -> Map (Text, Text) Text
numbersOf env nodes = Map.mapMaybe Set.lookupMin $ Map.fromListWith Set.intersection
    [ found
    | fn <- fns
    , Fix (AssignExpr lhs C.AopEq rhs) <- subnodes (fnBody fn)
    , Just (st, f) <- [fieldOf env (fnTypes fn) lhs]
    , Just n <- [madeFor makers fn rhs]
    , let found = ((st, f), besides fn st n) ]
  where
    fns = functions env nodes
    makers = makersIn fns Libraries.objectMakers
    -- The fields of the same struct with this number.
    besides :: Fn -> Text -> Node -> Set Text
    besides fn st n = Set.fromList $
        [ c | Just (st', c) <- [fieldOf env (fnTypes fn) n], st' == st ]
        ++ [ c
           | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes (fnBody fn)
           , Just (st', c) <- [fieldOf env (fnTypes fn) lhs], st' == st
           , showNodePlain (stripped rhs) == showNodePlain n ]

-- | Add the functions that return a new object and take the number in a parameter.
makersIn :: [Fn] -> Map Text Int -> Map Text Int
makersIn fns known
    | known' == known = known
    | otherwise       = makersIn fns known'
  where
    known' = Map.union known $ Map.fromList
        [ (fnName fn, k)
        | fn <- fns
        , Just (Fix (VarExpr (L _ _ p)) : ns) <- [traverse (madeFor known fn) [ e | Fix (Return (Just e)) <- subnodes (fnBody fn), not (isNullptr (stripped e)) ]]
        , all ((== p) . showNodePlain) ns
        , Just k <- [elemIndex p (fnParams fn)] ]

-- | Get the number that an object was made for.
madeFor :: Map Text Int -> Fn -> Node -> Maybe Node
madeFor makers fn = go True
  where
    go local e = case stripped e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) -> do
            k <- Map.lookup f makers
            stripped <$> lookup k (zip [0 ..] args)
        Fix (VarExpr (L _ _ v)) | local -> case mapMaybe (go False) (valuesOf v) of
            n : ns -> n <$ guard (all ((== showNodePlain n) . showNodePlain) ns)
            []     -> Nothing
        _ -> Nothing
    valuesOf v = concat
        [ case n of
            Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) (Just e)) | w == v -> [e]
            Fix (AssignExpr (Fix (VarExpr (L _ _ w))) C.AopEq e) | w == v -> [e]
            _ -> []
        | n <- subnodes (fnBody fn) ]

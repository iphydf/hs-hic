{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Memory locations tracked like variables: struct fields, array elements
-- indexed by a variable, constant, or another path, and pointer dereferences.
module Language.Hic.Refined.BufferSize.Paths
    ( Step (..)
    , Path (..)
    , pathOf
    , readPathOf
    , pathName
    , pathVars
    , isPartOf
    , isThrough
    ) where

import           Data.Fix        (Fix (..))
import           Data.List       (isPrefixOf)
import           Data.Text       (Text)
import           Language.Cimple (Lexeme (..), NodeF (..))
import qualified Language.Cimple as C

data Step
    = Field Text
    | Deref
    | Index Text Bool
      -- ^ Array element at a variable ('True') or literal ('False') index.
    | IndexAt Path
      -- ^ Array element indexed by a compound path ('readPathOf').
    deriving (Show, Eq, Ord)

data Path = Path
    { pathRoot  :: Text
    , pathSteps :: [Step]
    }
    deriving (Show, Eq, Ord)

pathOf :: C.Node (Lexeme Text) -> Maybe Path
pathOf (Fix node) = case node of
    VarExpr (L _ _ v)                             -> Just (Path v [])
    ParenExpr e                                   -> pathOf e
    PointerAccess b (L _ _ f)                     -> step [Deref, Field f] b
    MemberAccess b (L _ _ f)                      -> step [Field f] b
    UnaryExpr C.UopDeref b                        -> step [Deref] b
    ArrayAccess b (Fix (VarExpr (L _ _ i)))       -> step [Index i True] b
    ArrayAccess b (Fix (LiteralExpr _ (L _ _ i))) -> step [Index i False] b
    _                                             -> Nothing
  where
    step s b = (\p -> p { pathSteps = pathSteps p ++ s }) <$> pathOf b

-- | Extract a path, allowing array indices that are themselves compound paths
-- (e.g. @a[b->i]@, referring to the same element while neither path changes).
readPathOf :: C.Node (Lexeme Text) -> Maybe Path
readPathOf (Fix node) = case node of
    ParenExpr e                -> readPathOf e
    PointerAccess b (L _ _ f)  -> step [Deref, Field f] b
    MemberAccess b (L _ _ f)   -> step [Field f] b
    UnaryExpr C.UopDeref b     -> step [Deref] b
    ArrayAccess b i            -> case unFix i of
        VarExpr (L _ _ v)       -> step [Index v True] b
        LiteralExpr _ (L _ _ v) -> step [Index v False] b
        _                       -> readPathOf i >>= \q -> if null (pathSteps q) then Nothing else step [IndexAt q] b
    _                          -> pathOf (Fix node)
  where
    step s b = (\p -> p { pathSteps = pathSteps p ++ s }) <$> readPathOf b

-- | Format a path in C syntax.
pathName :: Path -> Text
pathName (Path root steps) = go root steps
  where
    go acc = \case
        Deref : Field f : rest -> go (acc <> "->" <> f) rest
        [Deref]                -> "*" <> acc
        Deref : rest           -> go ("(*" <> acc <> ")") rest
        Field f : rest         -> go (acc <> "." <> f) rest
        Index i _ : rest       -> go (acc <> "[" <> i <> "]") rest
        IndexAt q : rest       -> go (acc <> "[" <> pathName q <> "]") rest
        []                     -> acc

-- | All variables whose values determine the location of a path (the root
-- variable and any variable indices).
pathVars :: Path -> [Text]
pathVars (Path root steps) = root : concat [ case s of { Index i True -> [i]; IndexAt q -> pathVars q; _ -> [] } | s <- steps ]

-- | @isPartOf q p@ is 'True' when @q@ equals @p@ or extends @p@.
isPartOf :: Path -> Path -> Bool
isPartOf q p = pathRoot q == pathRoot p && pathSteps p `isPrefixOf` pathSteps q

-- | @isThrough q p@ is 'True' when @q@ dereferences or indexes through @p@
-- (reaches memory pointed to or indexed by @p@, rather than @p@ itself or a
-- direct struct field of @p@).
isThrough :: Path -> Path -> Bool
isThrough q p = q `isPartOf` p && case drop (length (pathSteps p)) (pathSteps q) of
    Deref : _     -> True
    Index{} : _   -> True
    IndexAt{} : _ -> True
    _             -> False

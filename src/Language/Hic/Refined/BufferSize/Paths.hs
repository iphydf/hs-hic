{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE MagicHash         #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE StrictData        #-}

-- | Memory locations tracked like variables: struct fields, array elements
-- indexed by a variable, constant, or another path, and pointer dereferences.
module Language.Hic.Refined.BufferSize.Paths
    ( Step (Field, Deref, Index, IndexAt)
    , Path (..)
    , stepHash
    , stepsHash
    , eqSteps
    , cmpSteps
    , lexCmpSteps
    , pathOf
    , readPathOf
    , pathName
    , pathVars
    , isPartOf
    , isThrough
    ) where

import           Data.Fix        (Fix (..))
import           Data.Hashable   (hashWithSalt)
import           Data.List       (isPrefixOf)
import qualified Data.List       as List
import           Data.Text       (Text)
import           GHC.Exts        (isTrue#, reallyUnsafePtrEquality#)
import           Language.Cimple (Lexeme (..), NodeF (..))
import qualified Language.Cimple as C

-- | One access step in a memory path. The constructors that hold data store
-- an unpacked hash so 'Eq', 'Ord' and compound-key hashing don't keep
-- rescanning 'Text'.
data Step
    = Field# {-# UNPACK #-} !Int Text
    | Deref
    | Index# {-# UNPACK #-} !Int Text Bool
      -- ^ Array element at a variable ('True') or literal ('False') index.
    | IndexAt# {-# UNPACK #-} !Int Path
      -- ^ Array element indexed by a compound path ('readPathOf').

stepHash :: Step -> Int
stepHash = \case
    Field# h _     -> h
    Deref          -> 12
    Index# h _ _   -> h
    IndexAt# h _   -> h
{-# INLINE stepHash #-}

stepsHash :: Int -> [Step] -> Int
stepsHash = List.foldl' (\h s -> hashWithSalt h (stepHash s))
{-# INLINE stepsHash #-}

pattern Field :: Text -> Step
pattern Field f <- Field# _ f
  where Field f = Field# (hashWithSalt 11 f) f

pattern Index :: Text -> Bool -> Step
pattern Index t b <- Index# _ t b
  where Index t b = Index# (hashWithSalt (hashWithSalt 13 t) b) t b

pattern IndexAt :: Path -> Step
pattern IndexAt p <- IndexAt# _ p
  where IndexAt p@(Path r st) = IndexAt# (stepsHash (hashWithSalt 14 r) st) p

{-# COMPLETE Field, Deref, Index, IndexAt #-}

instance Show Step where
    showsPrec d = \case
        Field# _ f   -> showParen (d > 10) $ showString "Field " . showsPrec 11 f
        Deref        -> showString "Deref"
        Index# _ t b -> showParen (d > 10) $ showString "Index " . showsPrec 11 t . showChar ' ' . showsPrec 11 b
        IndexAt# _ p -> showParen (d > 10) $ showString "IndexAt " . showsPrec 11 p

instance Eq Step where
    a == b
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | stepHash a /= stepHash b = False
        | otherwise = eqStep a b
    {-# INLINE (==) #-}

eqStep :: Step -> Step -> Bool
eqStep (Field# _ a) (Field# _ b)       = isTrue# (reallyUnsafePtrEquality# a b) || a == b
eqStep Deref Deref                     = True
eqStep (Index# _ t b) (Index# _ t' b') = b == b' && (isTrue# (reallyUnsafePtrEquality# t t') || t == t')
eqStep (IndexAt# _ a) (IndexAt# _ b)   = a == b
eqStep _ _                             = False

instance Ord Step where
    compare a b
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = case compare (stepHash a) (stepHash b) of
            EQ -> cmpStep a b
            o  -> o
    {-# INLINE compare #-}

cmpStep :: Step -> Step -> Ordering
cmpStep (Field# _ a) (Field# _ b)       = if isTrue# (reallyUnsafePtrEquality# a b) then EQ else compare a b
cmpStep Deref Deref                     = EQ
cmpStep (Index# _ t b) (Index# _ t' b') = (if isTrue# (reallyUnsafePtrEquality# t t') then EQ else compare t t') <> compare b b'
cmpStep (IndexAt# _ a) (IndexAt# _ b)   = lexCmpPath a b
cmpStep a b                             = compare (stepTag a) (stepTag b)
  where
    stepTag :: Step -> Int
    stepTag = \case
        Field#{}   -> 0
        Deref      -> 1
        Index#{}   -> 2
        IndexAt#{} -> 3

-- | Compare two step lists by constructor and payload (ignoring hashes), so
-- picking a single representative path is deterministic.
lexCmpSteps :: [Step] -> [Step] -> Ordering
lexCmpSteps a b
    | isTrue# (reallyUnsafePtrEquality# a b) = EQ
    | otherwise = go a b
  where
    go [] []             = EQ
    go [] _              = LT
    go _ []              = GT
    go (x : xs) (y : ys) = case cmpStep x y of
        EQ -> go xs ys
        o  -> o

lexCmpPath :: Path -> Path -> Ordering
lexCmpPath (Path r s) (Path r' s') = compare r r' <> lexCmpSteps s s'

eqSteps :: [Step] -> [Step] -> Bool
eqSteps a b
    | isTrue# (reallyUnsafePtrEquality# a b) = True
    | otherwise = go a b
  where
    go [] []             = True
    go (x : xs) (y : ys) = x == y && (isTrue# (reallyUnsafePtrEquality# xs ys) || go xs ys)
    go _ _               = False
{-# INLINE eqSteps #-}

cmpSteps :: [Step] -> [Step] -> Ordering
cmpSteps a b
    | isTrue# (reallyUnsafePtrEquality# a b) = EQ
    | otherwise = go a b
  where
    go [] []             = EQ
    go [] _              = LT
    go _ []              = GT
    go (x : xs) (y : ys) = case compare x y of
        EQ -> if isTrue# (reallyUnsafePtrEquality# xs ys) then EQ else go xs ys
        o  -> o
{-# INLINE cmpSteps #-}

data Path = Path
    { pathRoot  :: Text
    , pathSteps :: [Step]
    }
    deriving (Show)

instance Eq Path where
    a@(Path r s) == b@(Path r' s')
        | isTrue# (reallyUnsafePtrEquality# a b) = True
        | otherwise = (isTrue# (reallyUnsafePtrEquality# r r') || r == r') && eqSteps s s'
    {-# INLINE (==) #-}

instance Ord Path where
    compare a@(Path r s) b@(Path r' s')
        | isTrue# (reallyUnsafePtrEquality# a b) = EQ
        | otherwise = case (if isTrue# (reallyUnsafePtrEquality# r r') then EQ else compare r r') of
            EQ -> cmpSteps s s'
            o  -> o
    {-# INLINE compare #-}

pathOf :: C.Node (Lexeme Text) -> Maybe Path
pathOf = go []
  where
    go acc (Fix node) = case node of
        VarExpr (L _ _ v)                             -> Just (Path v acc)
        ParenExpr e                                   -> go acc e
        PointerAccess b (L _ _ f)                     -> go (Deref : Field f : acc) b
        MemberAccess b (L _ _ f)                      -> go (Field f : acc) b
        UnaryExpr C.UopDeref b                        -> go (Deref : acc) b
        ArrayAccess b (Fix (VarExpr (L _ _ i)))       -> go (Index i True : acc) b
        ArrayAccess b (Fix (LiteralExpr _ (L _ _ i))) -> go (Index i False : acc) b
        _                                             -> Nothing

-- | Extract a path, allowing array indices that are themselves compound paths
-- (e.g. @a[b->i]@, referring to the same element while neither path changes).
readPathOf :: C.Node (Lexeme Text) -> Maybe Path
readPathOf = go []
  where
    go acc (Fix node) = case node of
        VarExpr (L _ _ v)         -> Just (Path v acc)
        ParenExpr e               -> go acc e
        PointerAccess b (L _ _ f) -> go (Deref : Field f : acc) b
        MemberAccess b (L _ _ f)  -> go (Field f : acc) b
        UnaryExpr C.UopDeref b    -> go (Deref : acc) b
        ArrayAccess b i           -> case unFix i of
            VarExpr (L _ _ v)       -> go (Index v True : acc) b
            LiteralExpr _ (L _ _ v) -> go (Index v False : acc) b
            _                       -> readPathOf i >>= \q -> if null (pathSteps q) then Nothing else go (IndexAt q : acc) b
        _                         -> Nothing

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

-- | Collect variables that determine a path location (the root variable and
-- index variables).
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

{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Lists linked both ways. The next of a node points back to it, so does
-- the previous, and the first has none before it. A node taken out of such
-- a list is then in none of its fields.
module Language.Hic.Refined.Linked
    ( Linked (..)
    , linkedLists
    , unlinksIn
    ) where

import           Data.Fix                              (Fix (..))
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Cimple                       (Lexeme (..), NodeF (..))
import qualified Language.Cimple                       as C
import           Language.Hic.Refined.BufferSize.Env   (CType, Env, isNullptr,
                                                        stripped, subnodes,
                                                        typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths (Path (..), Step (..),
                                                        readPathOf)
import           Language.Hic.Refined.SameObjects      (Fn (..), Stores (..),
                                                        fieldOf, functions,
                                                        pathStep, storesOf,
                                                        structName, zeroIn)

type Node = C.Node (Lexeme Text)

-- | A list: the struct of the nodes, the fields to the next and previous
-- node, and the field of another struct holding the first node.
data Linked = Linked
    { lkNode   :: Text
    , lkNext   :: Text
    , lkPrev   :: Text
    , lkHolder :: Text
    , lkFirst  :: Text
    }
    deriving (Show, Eq, Ord)

-- | A node taken out in a function: the list, and the variables holding
-- the holder and the node.
type Unlink = (Linked, Text, Text)

-- | The lists of the program, with the fields only getting values in two
-- shapes: adding a new node first, and taking a node out before giving it
-- to a call. A field with its address taken doesn't count, nor does a
-- struct copied whole.
linkedLists :: Env -> [Node] -> [Linked]
linkedLists env nodes =
    [ lk
    | lk <- Set.toList (Set.fromList [ lk | fn <- fns, (lk, _, _) <- unlinks env (fnTypes fn) (fnBody fn) ])
    , all (`Set.notMember` stCopied stores) [lkNode lk, lkHolder lk]
    , all (`Set.notMember` stAddressed stores) (fieldsOf lk)
    , all (kept lk) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf lk ])
    , not (any (wipes lk) fns)
    ]
  where
    fns = functions env nodes
    stores = storesOf env fns nodes
    fieldsOf lk = [(lkNode lk, lkNext lk), (lkNode lk, lkPrev lk), (lkHolder lk, lkFirst lk)]
    fresh fn = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
    -- A store in one of the shapes, nulls in a new node, or nulls in the
    -- holder, which leave the list empty.
    kept lk (fn, lhs, rhs) =
        (pathOf lhs, pathOf rhs) `elem` map just (concat [ takeStores lk h x | (lk', h, x) <- unlinks env (fnTypes fn) (fnBody fn), lk' == lk ]
            ++ concat [ addStores lk h v | (h, v) <- adds lk fn ])
        || zeroIn (stZeros stores) rhs && (Set.member (rootOf lhs) (fresh fn) || fieldOf env (fnTypes fn) lhs == Just (lkHolder lk, lkFirst lk))
    just (a, b) = (Just a, Just b)
    pathOf = readPathOf . stripped
    -- A whole node given a value but where it's made.
    wipes lk fn = or
        [ Set.notMember (rootOf lhs) (fresh fn)
        | Fix (AssignExpr lhs C.AopEq _) <- subnodes (fnBody fn)
        , (structName env =<< typeOfExpr env (fnTypes fn) lhs) == Just (lkNode lk)
        ]
    rootOf e = maybe "" pathRoot (readPathOf (stripped e))
    -- Both links to the old first are made before the new node becomes the
    -- first.
    adds lk fn =
        [ (h, v)
        | v <- Set.toList (fresh fn)
        , (k, (Just (Path h [Deref, Field r]), rhs)) <- assigns fn, r == lkFirst lk
        , rhs == Just (Path v [])
        , let (before, last') = splitAt 2 (addStores lk h v)
        , all (\st -> maybe False (< k) (lookup (just st) (map swap (assigns fn)))) before
        , all (\st -> just st `elem` map snd (assigns fn)) last'
        ]
    assigns fn = zip [0 :: Int ..] [ (pathOf lhs, pathOf rhs) | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes (fnBody fn) ]
    swap (a, b) = (b, a)

-- | The stores of adding a new node first, as places and values. The new
-- node gets the old first as next, the old first gets the new node as
-- previous, and then the first is the new node.
addStores :: Linked -> Text -> Text -> [(Path, Path)]
addStores lk h v =
    [ (Path v [Deref, Field (lkNext lk)], Path h [Deref, Field (lkFirst lk)])
    , (Path h [Deref, Field (lkFirst lk), Deref, Field (lkPrev lk)], Path v [])
    , (Path h [Deref, Field (lkFirst lk)], Path v [])
    ]

-- | The stores of taking a node out, as places and values. The node before
-- (or the field holding the first) gets the node after, and the node after
-- gets the node before.
takeStores :: Linked -> Text -> Text -> [(Path, Path)]
takeStores lk h x =
    [ (Path x [Deref, Field (lkPrev lk), Deref, Field (lkNext lk)], Path x [Deref, Field (lkNext lk)])
    , (Path h [Deref, Field (lkFirst lk)], Path x [Deref, Field (lkNext lk)])
    , (Path x [Deref, Field (lkNext lk), Deref, Field (lkPrev lk)], Path x [Deref, Field (lkPrev lk)])
    ]

-- | The nodes a function takes out of a list, from the types of the
-- variables and the body. The two tests are on the top level of the body,
-- with a call given the node after both.
unlinksIn :: Env -> [Linked] -> Map Text CType -> Node -> [Unlink]
unlinksIn env lists types body = [ u | u@(lk, _, _) <- unlinks env types body, lk `elem` lists ]

unlinks :: Env -> Map Text CType -> Node -> [Unlink]
unlinks env types body = case body of
    Fix (CompoundStmt stmts) ->
        [ (lk, h, x)
        | (i, s1) <- zip [0 :: Int ..] stmts
        , Just (x, g, f, h, r) <- [pastPrevious s1]
        , (j, s2) <- zip [0 ..] stmts, j > i
        , pastNext x f g s2
        , any (givenTo x) (drop (max i j + 1) stmts)
        , Just node <- [pointee x]
        , Just holder <- [pointee h]
        , let lk = Linked node f g holder r
        ]
    _ -> []
  where
    pointee v = Map.lookup v types >>= \t -> pathStep env t Deref >>= structName env
    -- if (x->g) { x->g->f = x->f; } else { h->r = x->f; }
    pastPrevious = \case
        Fix (IfStmt c t (Just e))
            | Just (Path x [Deref, Field g]) <- notNull c
            , Just (Path x' [Deref, Field g', Deref, Field f], Path x'' [Deref, Field f']) <- store t
            , x' == x, x'' == x, g' == g, f' == f
            , Just (Path h [Deref, Field r], Path x3 [Deref, Field f'']) <- store e
            , x3 == x, f'' == f
            -> Just (x, g, f, h, r)
        _ -> Nothing
    -- if (x->f) { x->f->g = x->g; }
    pastNext x f g = \case
        Fix (IfStmt c t Nothing)
            | notNull c == Just (Path x [Deref, Field f])
            , Just (Path x' [Deref, Field f', Deref, Field g'], Path x'' [Deref, Field g'']) <- store t
            -> x' == x && x'' == x && f' == f && g' == g && g'' == g
        _ -> False
    givenTo x = \case
        Fix (ExprStmt (Fix (FunctionCall _ args))) -> any (isVar x) args
        _ -> False

-- | The path a condition tests isn't null.
notNull :: Node -> Maybe Path
notNull c = case stripped c of
    Fix (BinaryExpr a C.BopNe b) | isNullptr b -> readPathOf (stripped a)
                                 | isNullptr a -> readPathOf (stripped b)
    e -> readPathOf e

-- | The place and value of a single store.
store :: Node -> Maybe (Path, Path)
store = \case
    Fix (CompoundStmt [s]) -> store s
    Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) -> (,) <$> readPathOf lhs <*> readPathOf (stripped rhs)
    _ -> Nothing

isVar :: Text -> Node -> Bool
isVar v e = case stripped e of
    Fix (VarExpr (L _ _ w)) -> w == v
    _                       -> False

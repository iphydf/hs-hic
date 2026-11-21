{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Lists linked both ways. The next of a node points back to it, so does
-- the previous, and the first has none before it. A node taken out of such
-- a list is then in none of its fields.
--
-- Queues: lists with a field holding the last node. The next of that node
-- is null.
module Language.Hic.Refined.Linked
    ( Linked (..)
    , linkedLists
    , unlinksIn
    , Queue (..)
    , queues
    , Flagged (..)
    , flagged
    , breaks
    , sweptIn
    , around
    ) where

import           Data.Fix                                (Fix (..))
import           Data.List                               (zip4)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Core.Errors                (ListBreak (..))
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          isNullptr,
                                                          resolveType, stripped,
                                                          subnodes, typeOfDecl,
                                                          typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          readPathOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import           Language.Hic.Refined.SameObjects        (Fn (..), Stores (..),
                                                          fieldOf, pathStep,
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
linkedLists :: Env -> [Fn] -> Stores -> [Linked]
linkedLists env fns stores =
    [ lk
    | lk <- Set.toList (Set.fromList [ lk | fn <- fns, (lk, _, _) <- unlinks env (fnTypes fn) (fnBody fn) ])
    , all (`Set.notMember` stCopied stores) [lkNode lk, lkHolder lk]
    , all (`Set.notMember` stAddressed stores) (fieldsOf lk)
    , all (kept lk) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf lk ])
    , not (any (wipes lk) fns)
    ]
  where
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
        -- A call that sets the bytes of a node counts as well.
        || or
        [ Set.notMember (rootOf d) (fresh fn)
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn)
        , d <- bytesSet f args
        , (typeOfExpr env (fnTypes fn) (stripped d) >>= \t -> pathStep env t Deref >>= structName env) == Just (lkNode lk)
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

-- | The arguments of a call that have the bytes they point to set: those
-- the C library writes through, and the memory @crypto_memzero@ clears.
bytesSet :: Text -> [Node] -> [Node]
bytesSet f args =
    [ a | (k, a) <- zip [0 ..] args, k `elem` fromMaybe [] (Platform.bytesWrittenThrough f) ]
    ++ [ a | f == "crypto_memzero", a <- take 1 args ]

-- | The structs with one of these in them, not behind a pointer.
around :: Env -> Set Text -> [Text]
around env sts
    | more `Set.isSubsetOf` sts = Set.toList sts
    | otherwise = around env (sts <> more)
  where
    more = Set.fromList
        [ st
        | (st, fields) <- Map.toList (envStructs env)
        , any (\t -> ctPointers t == 0 && maybe False (`Set.member` sts) (structName env t)) (Map.elems fields)
        ]

-- | A queue: the struct and fields holding the first and the last node,
-- and the struct of the nodes and the field to the next node.
data Queue = Queue
    { quHolder :: Text
    , quFirst  :: Text
    , quLast   :: Text
    , quNode   :: Text
    , quNext   :: Text
    }
    deriving (Show, Eq, Ord)

-- | The queues of the program. A node is added at the end in one shape: a
-- new node gets null as next, the node that was last gets the new one as
-- next, and then the new one is the last, with no call or return on the
-- way. The two fields get no other value but null. A field with its
-- address taken doesn't count, nor does a node copied whole. A struct with
-- the field holding the last node is only copied whole as a move, so no
-- two of them hold the same node.
--
-- Nodes only leave from the front ('fronted'), so the last node is never
-- one that was freed. Then the next of a last node is null wherever a
-- function starts, ends or calls another.
queues :: Env -> [Fn] -> Stores -> [Queue]
queues env fns stores =
    [ q
    | q <- Set.toList (Set.fromList [ q | fn <- fns, (q, _, _, _, _) <- appends fn ])
    , all (`Set.notMember` stAddressed stores) ((quHolder q, quFirst q) : fieldsOf q)
    , Set.notMember (quNode q) (stCopied stores)
    , all (kept q) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf q ])
    , all onlyMoved (around env (Set.singleton (quHolder q)))
    , fronted q
    ]
  where
    zero = zeroIn (stZeros stores)
    pathOf = readPathOf . stripped
    fieldsOf q = [(quNode q, quNext q), (quHolder q, quLast q)]
    fresh fn = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
    structOf fn e = structName env =<< typeOfExpr env (fnTypes fn) e
    -- A null, or one of the two stores of adding a node.
    kept q (fn, lhs, rhs) = zero rhs || or
        [ q' == q && (pathOf lhs, pathOf rhs) `elem` [ (Just l, Just (Path v [])) | l <- ls ] | (q', ls, v, _, _) <- appends fn ]
    -- The nodes a function adds. Each has the queue, the places of the two
    -- stores and the variable holding the node. The last two are the place
    -- of the node in an empty queue, and the statements before the null
    -- store.
    appends fn =
        [ (Queue holder firstF lastF node nextF, [link, held], v, to, take j stmts)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , (i, s) <- zip [0 ..] stmts
        , (lhs, link@(Path p [Deref, Field nextF]), v) <- linksIn fn s
        , Just (node, nextF') <- [fieldOf env (fnTypes fn) lhs]
        , nextF' == nextF
        , (Map.lookup v (fnTypes fn) >>= \t -> pathStep env t Deref >>= structName env) == Just node
        , not (any ends (subnodes s))
        -- p only has the value of the field for the last node.
        , p `notElem` fnParams fn
        , Fix (ExprStmt (Fix (AssignExpr l C.AopEq r))) : _ <- [drop (i + 1) stmts]
        , pathOf r == Just (Path v [])
        -- Nothing changes the pointer to the struct with the field.
        , Just held@(Path h [Deref, Field _]) <- [pathOf l]
        , Set.notMember h (fnChanged fn)
        , map pathOf (valuesOf fn p) == [Just held]
        , Just (holder, lastF) <- [fieldOf env (fnTypes fn) l]
        , Just (firstF, to) <- [emptyStore p v held s]
        -- The node is made in the same block, and its next is null from
        -- there to the store.
        , [made] <- [valuesOf fn v]
        , made `elem` concatMap valueIn (take i stmts)
        , j : _ <- [[ j | (j, t) <- reverse (zip [0 ..] (take i stmts)), nullsNext v nextF t ]]
        , all (fills v) (drop (j + 1) (take i stmts))
        -- No other store of the node to the two fields.
        , length [ () | Fix (AssignExpr l' _ r') <- subnodes (fnBody fn), pathOf r' == Just (Path v []), fieldOf env (fnTypes fn) l' `elem` [Just (node, nextF), Just (holder, lastF)] ] == 2
        ]
    -- if (p != nullptr) { p->next = v; } else { h->first = v; }
    emptyStore p v (Path h steps) = \case
        Fix (IfStmt c t (Just e))
            | notNull c == Just (Path p [])
            , Just (_, Path v' []) <- store t, v' == v
            , Just (to@(Path h' steps'), Path v'' []) <- store e, v'' == v
            , h' == h, not (null steps), not (null steps'), init steps' == init steps
            , Field f <- last steps'
            -> Just (f, to)
        _ -> Nothing
    only f = length (filter (Map.member f) (Map.elems (envStructs env))) == 1
    pointee fn e = typeOfExpr env (fnTypes fn) (stripped e) >>= \t -> pathStep env t Deref >>= structName env
    -- Whether nodes only leave a queue from the front. The field for the
    -- first node gets nothing but null, a node added to an empty queue and
    -- the cursor of a walk. A node is only given to a call once a walk has
    -- passed it, and no other place of the program holds a node.
    fronted q =
        only (quFirst q) && only (quLast q)
        && all (firstKept q) (Map.findWithDefault [] (quHolder q, quFirst q) (stByField stores))
        && all (nodesKept q) fns
        && and [ (st, fld) `elem` (quHolder q, quFirst q) : fieldsOf q && ctPointers t == 1 && null (ctDims t)
               | (st, fields) <- Map.toList (envStructs env), (fld, t) <- Map.toList fields, ctPointers t > 0, structName env t { ctPointers = 0, ctDims = [] } == Just (quNode q) ]
        && null [ () | t <- Map.elems (envGlobals env), ctPointers t > 0, structName env t { ctPointers = 0, ctDims = [] } == Just (quNode q) ]
    walksOf q fn = [ w | w@(holder, firstF, lastF, node, nextF, _, _, _, _) <- walks fn, Queue holder firstF lastF node nextF == q ]
    firstKept q (fn, lhs, rhs) = zero rhs || (pathOf lhs, pathOf rhs) `elem`
        ([ (Just to, Just (Path v [])) | (q', _, v, to, _) <- appends fn, q' == q ]
            ++ [ (Just first, Just (Path p [])) | (_, _, _, _, _, first, p, _, _) <- walksOf q fn ])
    -- The walks of a function that take nodes from the front: the queue by
    -- its structs and fields, the place of the first node, the cursor, the
    -- copy behind it and the body of the loop.
    --
    -- N *p = h->first;
    -- while (p != nullptr) { ... N *pp = p; p = p->next; ... }
    -- h->first = p;
    -- if (p == nullptr) { h->last = nullptr; }
    walks fn =
        [ (holder, firstF, lastF, node, nextF, first, p, pp, body)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , ( Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ p) [])) (Just e0))
          , Fix (WhileStmt c body@(Fix (CompoundStmt bs)))
          , Fix (ExprStmt (Fix (AssignExpr l1 C.AopEq r1)))
          , s3
          ) <- zip4 stmts (drop 1 stmts) (drop 2 stmts) (drop 3 stmts)
        , notNull c == Just (Path p [])
        , Just first@(Path h steps@[Deref, Field firstF]) <- [pathOf e0]
        , Set.notMember h (fnChanged fn)
        , Just (holder, firstF') <- [fieldOf env (fnTypes fn) (stripped e0)]
        , firstF' == firstF
        , pathOf l1 == Just first
        , let broken = or [ True | Fix Break <- subnodes body ]
        , pathOf r1 == Just (Path p []) || not broken && zero r1
        , Just lastF <- [lastReset (Path h (init steps)) p broken s3]
        , (Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ pp) [])) (Just e1)), Fix (ExprStmt (Fix (AssignExpr lp C.AopEq rp)))) <- zip bs (drop 1 bs)
        , pathOf e1 == Just (Path p [])
        , pathOf lp == Just (Path p [])
        , Just (Path p' [Deref, Field nextF]) <- [pathOf rp]
        , p' == p
        , Just node <- [pointee fn e0]
        , valuesOf fn p == [e0, rp]
        , valuesOf fn pp == [e1]
        , null [ () | Fix Return{} <- subnodes body ] && null [ () | Fix Goto{} <- subnodes body ]
        ]
    -- The store of null to the field for the last node once a walk has
    -- passed every node: the field.
    lastReset (Path h steps) p broken = \case
        Fix (IfStmt c (Fix (CompoundStmt (s : _))) _) | isNull c == Just (Path p []) -> nulled s
        s | not broken -> nulled s
        _ -> Nothing
      where
        nulled = \case
            Fix (ExprStmt (Fix (AssignExpr l C.AopEq r))) | zero r, Just (Path h' steps') <- pathOf l, h' == h, not (null steps'), init steps' == steps, Field f <- last steps' -> Just f
            _ -> Nothing
    isNull c = case stripped c of
        Fix (BinaryExpr a C.BopEq b) | isNullptr b -> pathOf a
                                     | isNullptr a -> pathOf b
        _ -> Nothing
    -- Whether a function keeps the nodes of a queue in the fields of the
    -- queue and in local variables. No node is a parameter, returned, kept
    -- anywhere else or reached through the address of a variable. A call
    -- only gets the node behind the cursor of a walk, or a new node right
    -- before a return that doesn't add the node.
    nodesKept q fn =
        not (any ((== Just (quNode q)) . pointeeOf) (fnParams fn))
        && null [ () | Fix (Return (Just e)) <- subnodes (fnBody fn), isNode e ]
        && null [ () | Fix (UnaryExpr C.UopAddress e) <- subnodes (fnBody fn), isNode e ]
        && and [ holds lhs | Fix (AssignExpr lhs _ rhs) <- subnodes (fnBody fn), isNode rhs ]
        && and [ isNode (Fix (VarExpr name)) | Fix (VarDeclStmt (Fix (VarDecl _ name [])) (Just e)) <- subnodes (fnBody fn), isNode e ]
        && and [ given call arg | call@(Fix (FunctionCall _ args)) <- subnodes (fnBody fn), arg <- args, isNode arg ]
      where
        isNode e = pointee fn e == Just (quNode q)
        pointeeOf v = Map.lookup v (fnTypes fn) >>= \t -> pathStep env t Deref >>= structName env
        holds lhs = case stripped lhs of
            Fix (VarExpr (L _ _ v)) -> Map.notMember v (envGlobals env) && pointeeOf v == Just (quNode q)
            e                       -> fieldOf env (fnTypes fn) e `elem` map Just ((quHolder q, quFirst q) : fieldsOf q)
        given call arg =
            or [ pathOf arg == Just (Path pp []) && call `elem` subnodes body | (_, _, _, _, _, _, _, pp, body) <- walksOf q fn ]
            || or [ pathOf arg == Just (Path v []) && dropped call before | (q', _, v, _, before) <- appends fn, q' == q ]
        dropped call before = or
            [ True
            | Fix (CompoundStmt stmts) <- concatMap subnodes before
            , (Fix (ExprStmt call'), Fix Return{}) <- zip stmts (drop 1 stmts)
            , call' == call
            ]
    linksIn fn s =
        [ (lhs, path, v)
        | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes s
        , Just path@(Path _ [Deref, Field _]) <- [pathOf lhs]
        , Just (Path v []) <- [pathOf rhs]
        , Set.member v (fresh fn)
        ]
    ends = \case
        Fix FunctionCall{} -> True
        Fix Return{}       -> True
        Fix Break          -> True
        Fix Continue       -> True
        Fix Goto{}         -> True
        _                  -> False
    nullsNext v nextF = \case
        Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) -> pathOf lhs == Just (Path v [Deref, Field nextF]) && zero rhs
        _ -> False
    -- A field of the node given a value without a call.
    fills v = \case
        Fix (ExprStmt e@(Fix (AssignExpr lhs C.AopEq _))) | Just (Path v' [Deref, Field _]) <- pathOf lhs -> v' == v && not (any ends (subnodes e))
        _ -> False
    valueIn = \case
        Fix (VarDeclStmt _ (Just e))            -> [e]
        Fix (ExprStmt (Fix (AssignExpr _ _ e))) -> [e]
        _                                       -> []
    valuesOf fn v =
        [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ]
        ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- subnodes (fnBody fn), v' == v ]
    -- Whether every whole copy of a struct is a move: the store of one to
    -- another, with the one copied from set to zero right after. None is
    -- copied as bytes, declared with a copy, or a parameter.
    onlyMoved st =
        length [ () | fn <- fns, Fix (AssignExpr lhs _ rhs) <- subnodes (fnBody fn), structOf fn lhs == Just st, not (zero rhs) ]
            == length [ () | fn <- fns, Fix (CompoundStmt stmts) <- subnodes (fnBody fn), (s, next) <- zip stmts (drop 1 stmts), moves fn st s next ]
        && null [ () | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn), Just (to, _) <- [Platform.copiesBytes f], Just arg <- [lookup to (zip [0 ..] args)], (typeOfExpr env (fnTypes fn) (stripped arg) >>= \t -> pathStep env t Deref >>= structName env) == Just st ]
        && null [ () | fn <- fns, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)) <- subnodes (fnBody fn), plain fn v st, not (zero e), not (listed e) ]
        && null [ () | fn <- fns, v <- fnParams fn, plain fn v st ]
    plain fn v st = maybe False (\t -> ctPointers t == 0 && null (ctDims t) && structName env t == Just st) (resolveType env <$> Map.lookup v (fnTypes fn))
    listed = \case
        Fix InitialiserList{} -> True
        _                     -> False
    moves fn st s next = case (s, next) of
        (Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))), Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))))
            | structOf fn lhs == Just st, not (zero rhs), Just (d, n) <- zeroing f args ->
                fmap (\(Path r steps) -> Path r (steps ++ [Deref])) (pathOf d) == pathOf rhs && sized fn n == Just st
        _ -> False
    zeroing f args = case (f, args) of
        ("memset", [d, Fix (LiteralExpr _ (L _ _ "0")), n])             -> Just (d, n)
        (_, [d, n]) | f `elem` ["crypto_memzero", "sodium_memzero"] -> Just (d, n)
        _                                                              -> Nothing
    sized fn n = case stripped n of
        Fix (SizeofType t) -> structName env (resolveType env (typeOfDecl t))
        Fix (SizeofExpr x) -> structOf fn x
        _                  -> Nothing

-- | A list of nodes that say they're on it: the struct and field holding
-- the first node, and the struct of the nodes with the fields to the next
-- node and for the flag.
data Flagged = Flagged
    { flHolder :: Text
    , flFirst  :: Text
    , flNode   :: Text
    , flNext   :: Text
    , flFlag   :: Text
    , flOnly   :: Bool
      -- ^ No other struct has a pointer field with the name of either
      -- link, so a pointer at a step of that name is a link of this list.
    }
    deriving (Show, Eq, Ord)

-- | The lists of the program with a flag in each node. A node is put first
-- in one shape. The flag is set, then the node gets the old first as next,
-- then the field for the first gets the node. So every node a field of the
-- list points to has the flag set, unless a statement breaks the list
-- ('breaks').
flagged :: Env -> [Fn] -> [Flagged]
flagged env fns = Set.toList (Set.fromList [ fl | fn <- fns, (fl, _, _) <- pushesIn env fn ])

-- | The statements that may break a list with flags, by function. The flag
-- gets a value other than true. A link gets something other than null, the
-- stores of a push, or the next of the first where a sweep moves on. A
-- field of the list has its address taken. A whole node is stored to.
breaks :: Env -> [Fn] -> Stores -> [Flagged] -> Map Text [(Node, Flagged, ListBreak)]
breaks env fns stores lists = Map.fromListWith (++) $
    [ (fnName fn, [(lhs, fl, ClearsFlag)])
    | fl <- lists
    , s@(fn, lhs, rhs) <- Map.findWithDefault [] (flNode fl, flFlag fl) (stByField stores)
    , not (isTrue rhs && plain s)
    ]
    ++ [ (fnName fn, [(lhs, fl, StoresLink)])
       | fl <- lists
       , field <- [(flNode fl, flNext fl), (flHolder fl, flFirst fl)]
       , s@(fn, lhs, _) <- Map.findWithDefault [] field (stByField stores)
       , not (linkKept fl s && plain s)
       ]
    ++ [ (fnName fn, [(e, fl, TakesAddress)])
       | fl <- lists
       , let fields = [(flNode fl, flFlag fl), (flNode fl, flNext fl), (flHolder fl, flFirst fl)]
       , any (`Set.member` stAddressed stores) fields
       , fn <- fns
       , e@(Fix (UnaryExpr o x)) <- subnodes (fnBody fn)
       , o `elem` [C.UopAddress, C.UopIncr, C.UopDecr]
       , Just field <- [fieldOf env (fnTypes fn) x]
       , field `elem` fields
       ]
    ++ [ (fnName fn, [(lhs, fl, Overwrites)])
       | fl <- lists
       , st <- holding fl
       , (fn, lhs, _) <- Map.findWithDefault [] st (stWhole stores)
       ]
    ++ [ (fnName fn, [(d, fl, Overwrites)])
       | not (null lists)
       , fn <- fns
       , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn)
       , d <- bytesSet f args
       , Just st <- [typeOfExpr env (fnTypes fn) (stripped d) >>= \t -> pathStep env t Deref >>= structName env]
       , fl <- lists
       , st `elem` holding fl
       ]
  where
    zero = zeroIn (stZeros stores)
    pathOf = readPathOf . stripped
    -- A store with @=@, not one that works out the value from the old one.
    plain (fn, lhs, rhs) = Fix (AssignExpr lhs C.AopEq rhs) `elem` subnodes (fnBody fn)
    -- The node, and the structs with a node in them.
    holding fl = around env (Set.singleton (flNode fl))
    linkKept fl (fn, lhs, rhs) = zero rhs
        || or [ fl' == fl && (pathOf lhs, pathOf rhs) `elem` map just (pushStores fl x h) | (fl', x, h) <- pushesIn env fn ]
        || or [ pathOf lhs == Just (firstOf fl h) && pathOf rhs == Just (Path nx []) | (_, h, nx, _) <- sweeps env [fl] (fnTypes fn) (fnBody fn) ]
    just (a, b) = (Just a, Just b)

firstOf :: Flagged -> Text -> Path
firstOf fl h = Path h [Deref, Field (flFirst fl)]

-- | The stores of a push after the flag is set, as places and values.
pushStores :: Flagged -> Text -> Text -> [(Path, Path)]
pushStores fl x h =
    [ (Path x [Deref, Field (flNext fl)], firstOf fl h)
    , (firstOf fl h, Path x [])
    ]

isTrue :: Node -> Bool
isTrue e = case stripped e of
    Fix (LiteralExpr C.Bool (L _ _ "true")) -> True
    Fix (LiteralExpr C.Int (L _ _ "1"))     -> True
    _                                       -> False

-- | The pushes of a function: the list, and the variables holding the node
-- and the holder, which nothing changes.
--
-- x->flag = true;
-- x->next = h->first;
-- h->first = x;
pushesIn :: Env -> Fn -> [(Flagged, Text, Text)]
pushesIn env fn =
    [ (fl, x, h)
    | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
    , (Fix (ExprStmt (Fix (AssignExpr l1 C.AopEq r1))), Fix (ExprStmt (Fix (AssignExpr l2 C.AopEq r2))), Fix (ExprStmt (Fix (AssignExpr l3 C.AopEq r3))))
        <- zip3 stmts (drop 1 stmts) (drop 2 stmts)
    , isTrue r1
    , Just (Path x [Deref, Field flag]) <- [pathOf l1]
    , Just (Path h [Deref, Field first]) <- [pathOf l3]
    , Just (node, flag') <- [fieldOf env (fnTypes fn) l1]
    , Just (node', next) <- [fieldOf env (fnTypes fn) l2]
    , Just (holder, first') <- [fieldOf env (fnTypes fn) l3]
    , flag' == flag, first' == first, node' == node
    , let fl = Flagged holder first node next flag (only holder first && only node next)
    , [(pathOf l2, pathOf r2), (pathOf l3, pathOf r3)] == [ (Just a, Just b) | (a, b) <- pushStores fl x h ]
    , all (`Set.notMember` fnChanged fn) [x, h]
    , pointee l2 == Just node, pointee l3 == Just node
    ]
  where
    pathOf = readPathOf . stripped
    pointee e = typeOfExpr env (fnTypes fn) (stripped e) >>= \t -> pathStep env t Deref >>= structName env
    only st f = null [ () | (st', fields) <- Map.toList (envStructs env), st' /= st, Just t <- [Map.lookup f fields], ctPointers t > 0 ]

-- | The sweeps in the body of a function with variables of these types: the
-- list, the holder, the variable for the next node, and the call given the
-- first node.
--
-- while (h->first != nullptr) {
--     N *next = h->first->next;
--     free(h->first);
--     h->first = next;
-- }
sweeps :: Env -> [Flagged] -> Map Text CType -> Node -> [(Flagged, Text, Text, Node)]
sweeps env lists types body =
    [ (fl, h, nx, call)
    | Fix (WhileStmt c (Fix (CompoundStmt [s1, Fix (ExprStmt call@(Fix (FunctionCall _ args))), Fix (ExprStmt (Fix (AssignExpr l3 C.AopEq r3)))]))) <- subnodes body
    , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ nx) [])) (Just e1)) <- [s1]
    , Just first@(Path h [Deref, Field f]) <- [notNull c]
    , Just (holder, _) <- [fieldOf env types l3]
    , fl <- lists
    , (holder, f) == (flHolder fl, flFirst fl)
    , pathOf e1 == Just (Path h [Deref, Field f, Deref, Field (flNext fl)])
    , length (filter ((== Just first) . pathOf) args) == 1
    , pathOf l3 == Just first
    , pathOf r3 == Just (Path nx [])
    , h `notElem` [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes body ]
    ]
  where
    pathOf = readPathOf . stripped

-- | The calls in a function's body that free the first node of a list in a
-- sweep: the node is on the list there.
sweptIn :: Env -> [Flagged] -> Map Text CType -> Node -> [Node]
sweptIn env lists types body = [ call | (_, _, _, call) <- sweeps env lists types body ]

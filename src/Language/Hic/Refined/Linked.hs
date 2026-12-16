{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Whole-program analysis of intrusive linked data structures:
--
-- * Doubly linked lists ('Linked'): adjacent nodes point back to the node, the
-- head has no previous node and unlinking removes all list references.
--
-- * Singly linked queues ('Queue'): head/tail lists where the tail node has a
-- null @next@ pointer at function entry, exit and call sites.
--
-- * Flagged singly linked lists ('Flagged'): lists with an in-node flag
-- recording whether the node is currently linked.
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
    ) where

import           Data.Fix                                (Fix (..))
import           Data.List                               (tails, zip4)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe, isJust,
                                                          isNothing, mapMaybe)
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
                                                          structsAround,
                                                          subnodes, topSubnodes,
                                                          typeOfDecl,
                                                          typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          pathVars, readPathOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import           Language.Hic.Refined.SameObjects        (Fn (..), Stores (..),
                                                          changedIn, declCount,
                                                          fieldOf, hasControl,
                                                          pathStep, structName,
                                                          zeroIn)

type Node = C.Node (Lexeme Text)

-- | A doubly linked list: node struct, @next@ and @prev@ link fields, holder
-- struct, and head-pointer field.
data Linked = Linked
    { lkNode   :: Text
    , lkNext   :: Text
    , lkPrev   :: Text
    , lkHolder :: Text
    , lkFirst  :: Text
    }
    deriving (Show, Eq, Ord)

-- | An unlink site within a function: @(list, holderVar, nodeVar)@.
type Unlink = (Linked, Text, Text)

-- | Finds valid doubly linked lists in the program. Link fields may only be
-- written when prepending a fresh node, unlinking a node before passing it to
-- a call, or storing null into a fresh node or the head pointer. Lists are
-- excluded if any link field is address-taken, if nodes or holders are copied
-- whole, or if any non-fresh node is overwritten whole or via a byte-writing
-- call.
linkedLists :: Env -> [Fn] -> Stores -> [Linked]
linkedLists env fns stores =
    [ lk
    | lk <- Set.toList (Set.fromList [ lk | fn <- fns, (lk, _, _, _) <- unlinks env (fnTypes fn) (fnBody fn) ])
    , Set.disjoint (stCopied stores) (structsAround env (Set.fromList [lkNode lk, lkHolder lk]))
    , all (`Set.notMember` stAddressed stores) (fieldsOf lk)
    , all (`Map.notMember` stInitialised stores) (fieldsOf lk)
    , all (kept lk) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf lk ])
    , not (any (wipes lk) fns)
    ]
  where
    zero = zeroIn (stZeros stores)
    fieldsOf lk = [(lkNode lk, lkNext lk), (lkNode lk, lkPrev lk), (lkHolder lk, lkFirst lk)]
    fresh fn = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
    pointee fn v = Map.lookup v (fnTypes fn) >>= \t -> pathStep env t Deref >>= structName env
    -- Allow only the exact AST nodes of prepend/unlink stores, plain null
    -- writes into a fresh node, or plain null writes to the head field.
    kept lk (fn, lhs, rhs) =
        (lhs, rhs) `elem`
            (concat [ ss | (lk', _, _, ss) <- unlinks env (fnTypes fn) (fnBody fn), lk' == lk ]
             ++ concat [ ss | (_, ss) <- adds lk fn ])
        || (plainAssign fn lhs rhs && zero rhs && (Set.member (rootOf lhs) (fresh fn) || fieldOf env (fnTypes fn) lhs == Just (lkHolder lk, lkFirst lk)))
    -- Reject whole-struct overwrites of any non-fresh node (or enclosing struct).
    wipes lk fn = or
        [ Set.notMember (rootOf lhs) (fresh fn)
        | Fix (AssignExpr lhs C.AopEq _) <- subnodes (fnBody fn)
        , maybe False (`Set.member` nodeAround) (structName env =<< typeOfExpr env (fnTypes fn) lhs)
        ]
        -- Byte-writing calls (e.g. @memset@, @crypto_memzero@) on a non-fresh
        -- node (or enclosing struct) also count as wipes.
        || or
        [ Set.notMember (rootOf d) (fresh fn)
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn)
        , d <- bytesSet f args
        , maybe False (`Set.member` nodeAround) (typeOfExpr env (fnTypes fn) (stripped d) >>= \t -> pathStep env t Deref >>= structName env)
        ]
      where
        nodeAround = structsAround env (Set.singleton (lkNode lk))
    rootOf e = maybe "" pathRoot (readPathOf (stripped e))
    -- Require all four prepend stores in the same block after allocating @v@:
    -- @v->prev = nullptr@, @if (h->first != nullptr) { h->first->prev = v; }@,
    -- @v->next = h->first@ and @h->first = v@. Forbid jumps, calls or
    -- intervening link writes and forbid prepending @v@ twice.
    adds lk fn =
        [ (v, ss)
        | (v, ss) <- rawAdds
        , length [ () | (v', _) <- rawAdds, v' == v ] == 1
        ]
      where
        forbidden = Set.fromList (fieldsOf lk)
        rawAdds =
            [ (v, [pStore, hpStore, nStore, (lkLhs, lkRhs)])
            | v <- Set.toList (fresh fn)
            , [made] <- [valuesOf fn v]
            , declCount (fnBody fn) v == 1
            , pointee fn v == Just (lkNode lk)
            , Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
            , let indexed = zip [0 :: Int ..] stmts
            , (k, headStmt) <- indexed
            , Just (lkLhs, lkRhs, Path h [Deref, Field r], Path v' []) <- [storeNode headStmt]
            , r == lkFirst lk, v' == v
            , Set.notMember h (fnChanged fn)
            , pointee fn h == Just (lkHolder lk)
            , (iPrev, pStmt) <- indexed, iPrev < k
            , Just pStore <- [nullsPrev v (lkPrev lk) pStmt]
            , (iHeadPrev, hpStmt) <- indexed, iHeadPrev < k
            , Just hpStore <- [setsHeadPrev h (lkFirst lk) (lkPrev lk) v hpStmt]
            , (iNext, nStmt) <- indexed, iNext < k
            , Just nStore <- [setsNext v (lkNext lk) h (lkFirst lk) nStmt]
            , let start = min iPrev (min iHeadPrev iNext)
            , any (\(d, s) -> d < start && made `elem` valueIn s && not (any hasLabel (slice (d + 1) (k + 1) stmts))) indexed
            , all (plainBetween env (fnTypes fn) forbidden)
                [ s | (idx, s) <- indexed, idx > start, idx < k, idx `notElem` [iPrev, iHeadPrev, iNext] ]
            ]
    nullsPrev v prevF = nullsField (stZeros stores) v prevF
    setsHeadPrev h firstF prevF v = \case
        Fix (IfStmt c t Nothing) | notNull c == Just (Path h [Deref, Field firstF]) -> matchHeadPrev t
        s -> matchHeadPrev s
      where
        matchHeadPrev s = case storeNode s of
            Just (l, rhs, lp, rp)
                | lp == Path h [Deref, Field firstF, Deref, Field prevF] && rp == Path v [] -> Just (l, rhs)
            _ -> Nothing
    setsNext v nextF h firstF s = case storeNode s of
        Just (l, rhs, lp, rp)
            | lp == Path v [Deref, Field nextF] && rp == Path h [Deref, Field firstF] -> Just (l, rhs)
        _ -> Nothing
    hasLabel s = not (null [ () | Fix Label{} <- subnodes s ])

-- | Finds nodes unlinked from any of @lists@ at the top level of a function
-- body. Both unlink conditionals (updating the predecessor/head, then the
-- successor) and a subsequent call receiving the node must be top-level
-- statements of @body@, with no control-flow jumps, calls, or link/pointer
-- writes between them.
unlinksIn :: Env -> [Linked] -> Map Text CType -> Node -> [Unlink]
unlinksIn env lists types body = [ (lk, h, x) | (lk, h, x, _) <- unlinks env types body, lk `elem` lists ]

unlinks :: Env -> Map Text CType -> Node -> [(Linked, Text, Text, [(Node, Node)])]
unlinks env types body = case body of
    Fix (CompoundStmt stmts) ->
        let indexed = zip [0 :: Int ..] stmts
            changed = changedIn body
        in [ (lk, h, x, s3 : prevStores)
           | (i, s1) <- indexed
           , Just (x, g, f, h, r, prevStores) <- [pastPrevious s1]
           , Set.notMember x changed
           , Set.notMember h changed
           , (j, s2) <- indexed, j > i
           , Just s3 <- [pastNext x f g s2]
           , (k, callStmt) <- indexed, k > j
           , givenTo x callStmt
           , Just node <- [pointee x]
           , Just holder <- [pointee h]
           , let lk = Linked node f g holder r
                 forbidden = Set.fromList [(node, f), (node, g), (holder, r)]
           , all (plainBetween env types forbidden) (slice (i + 1) j stmts)
           , all (plainBetween env types forbidden) (slice (j + 1) k stmts)
           ]
    _ -> []
  where
    pointee v = Map.lookup v types >>= \t -> pathStep env t Deref >>= structName env
    -- Match: if (x->g) { x->g->f = x->f; } else { h->r = x->f; }
    pastPrevious = \case
        Fix (IfStmt c t (Just e))
            | Just (Path x [Deref, Field g]) <- notNull c
            , Just (l1, r1, Path x' [Deref, Field g', Deref, Field f], Path x'' [Deref, Field f']) <- storeNode t
            , x' == x, x'' == x, g' == g, f' == f
            , Just (l2, r2, Path h [Deref, Field r], Path x3 [Deref, Field f'']) <- storeNode e
            , x3 == x, f'' == f
            -> Just (x, g, f, h, r, [(l1, r1), (l2, r2)])
        _ -> Nothing
    -- Match: if (x->f) { x->f->g = x->g; }
    pastNext x f g = \case
        Fix (IfStmt c t Nothing)
            | notNull c == Just (Path x [Deref, Field f])
            , Just (l, r, Path x' [Deref, Field f', Deref, Field g'], Path x'' [Deref, Field g'']) <- storeNode t
            , x' == x && x'' == x && f' == f && g' == g && g'' == g
            -> Just (l, r)
        _ -> Nothing
    givenTo x = \case
        Fix (ExprStmt (Fix (FunctionCall _ args))) -> any (isVar x) args
        _ -> False

pathOf :: Node -> Maybe Path
pathOf = readPathOf . stripped

plainAssign :: Fn -> Node -> Node -> Bool
plainAssign fn lhs rhs = Fix (AssignExpr lhs C.AopEq rhs) `elem` subnodes (fnBody fn)

slice :: Int -> Int -> [a] -> [a]
slice from to = take (to - from) . drop from

valueIn :: Node -> [Node]
valueIn = \case
    Fix (VarDeclStmt _ (Just e))            -> [e]
    Fix (ExprStmt (Fix (AssignExpr _ _ e))) -> [e]
    _                                       -> []

valuesOf :: Fn -> Text -> [Node]
valuesOf fn v =
    [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ]
    ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- subnodes (fnBody fn), v' == v ]

-- | True if @s@ has no calls, control-flow jumps, labels, or address-taking,
-- and writes only scalar non-pointer fields outside @forbidden@.
plainBetween :: Env -> Map Text CType -> Set (Text, Text) -> Node -> Bool
plainBetween env types forbidden s = not (hasControl s) && all okNode (subnodes s)
  where
    okNode (Fix n) = case n of
        AssignExpr lhs _ _                                -> scalarOther lhs
        UnaryExpr o lhs | o `elem` [C.UopIncr, C.UopDecr] -> scalarOther lhs
        UnaryExpr C.UopAddress _                          -> False
        _                                                 -> True
    scalarOther lhs = case fieldOf env types lhs of
        Just fld@(st, f) | Set.notMember fld forbidden ->
            maybe False (\t -> let t' = resolveType env t in ctPointers t' == 0 && null (ctDims t') && isNothing (structName env t'))
                (Map.lookup st (envStructs env) >>= Map.lookup f)
        _ -> False

-- | Extracts the path tested as non-null in a condition (@p != nullptr@,
-- @nullptr != p@, or bare @p@).
notNull :: Node -> Maybe Path
notNull c = case stripped c of
    Fix (BinaryExpr a C.BopNe b) | isNullptr b -> readPathOf (stripped a)
                                 | isNullptr a -> readPathOf (stripped b)
    e -> readPathOf e

-- | Extracts @(lhs, rhs, lhsPath, rhsPath)@ from a single plain assignment
-- statement (unwrapping a singleton block).
storeNode :: Node -> Maybe (Node, Node, Path, Path)
storeNode = \case
    Fix (CompoundStmt [s]) -> storeNode s
    Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) -> (\lp rp -> (lhs, rhs, lp, rp)) <$> readPathOf lhs <*> readPathOf (stripped rhs)
    _ -> Nothing

nullsField :: Set Text -> Text -> Text -> Node -> Maybe (Node, Node)
nullsField zeros v f = \case
    Fix (ExprStmt (Fix (AssignExpr l C.AopEq rhs)))
        | pathOf l == Just (Path v [Deref, Field f]) && zeroIn zeros rhs -> Just (l, rhs)
    _ -> Nothing

isVar :: Text -> Node -> Bool
isVar v e = case stripped e of
    Fix (VarExpr (L _ _ w)) -> w == v
    _                       -> False

-- | Arguments through which a call writes raw bytes, combining
-- 'Platform.bytesWrittenThrough' with @crypto_memzero@'s first argument.
bytesSet :: Text -> [Node] -> [Node]
bytesSet f args =
    [ a | (k, a) <- zip [0 ..] args, k `elem` fromMaybe [] (Platform.bytesWrittenThrough f) ]
    ++ [ a | f == "crypto_memzero", a <- take 1 args ]

-- | A singly linked queue: holder struct, head and tail fields, node struct,
-- and @next@ link field.
data Queue = Queue
    { quHolder :: Text
    , quFirst  :: Text
    , quLast   :: Text
    , quNode   :: Text
    , quNext   :: Text
    }
    deriving (Show, Eq, Ord)

-- | Finds singly linked queues in the program. Nodes may only be appended at
-- the tail by nulling @v->next@, linking the old tail's @next@ (or @first@
-- when empty) to @v@, and setting @last = v@, with no call or control-flow
-- jump between. The @next@ and @last@ fields may otherwise only be set to
-- zero/null. Queues are excluded if any queue field is address-taken, if nodes
-- are copied whole, or if the holder (or any struct embedding it) is copied
-- whole other than as a destructive move.
--
-- Nodes may only leave from the front, so the tail node is never freed while
-- still referenced and its @next@ pointer is always null at function entry,
-- exit, and call sites.
queues :: Env -> [Fn] -> Stores -> [Queue]
queues env fns stores =
    [ q
    | q <- Set.toList (Set.fromList [ q | fn <- fns, (q, _, _, _, _) <- appends fn ])
    , all (`Set.notMember` stAddressed stores) ((quHolder q, quFirst q) : fieldsOf q)
    , all (`Map.notMember` stInitialised stores) ((quHolder q, quFirst q) : fieldsOf q)
    , Set.disjoint (stCopied stores) (structsAround env (Set.singleton (quNode q)))
    , all (kept q) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf q ])
    , all onlyMoved (Set.toList (structsAround env (Set.singleton (quHolder q))))
    , fronted q
    ]
  where
    zero = zeroIn (stZeros stores)
    fieldsOf q = [(quNode q, quNext q), (quHolder q, quLast q)]
    fresh fn = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
    structOf fn e = structName env =<< typeOfExpr env (fnTypes fn) e
    -- Allow only plain zero/null or the exact AST nodes of the two append
    -- stores (@p->next = v@, @h->last = v@).
    kept q (fn, lhs, rhs) = (plainAssign fn lhs rhs && zero rhs) || or
        [ q' == q && (lhs, rhs) `elem` ss | (q', ss, _, _, _) <- appends fn ]
    -- Recognized queue appends in @fn@: @(queue, [nextStore, lastStore],
    -- nodeVar, emptyFirstStore, stmtsBeforeNullNext)@.
    appends fn =
        [ (Queue holder firstF lastF node nextF, [linkStore, (l, r)], v, emptyFirst, take j stmts)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , (i, s) <- zip [0 ..] stmts
        , (lhs, link@(Path p [Deref, Field nextF]), v) <- linksIn fn s
        , Just (node, nextF') <- [fieldOf env (fnTypes fn) lhs]
        , nextF' == nextF
        , (Map.lookup v (fnTypes fn) >>= \t -> pathStep env t Deref >>= structName env) == Just node
        , not (hasControl s)
        -- @p@ is a local assigned only @h->last@.
        , p `notElem` fnParams fn
        , declCount (fnBody fn) p == 1
        , declCount (fnBody fn) v == 1
        , Fix (ExprStmt (Fix (AssignExpr l C.AopEq r))) : _ <- [drop (i + 1) stmts]
        , pathOf r == Just (Path v [])
        -- The path to @h->last@ accesses a struct field through a pointer with
        -- invariant variables.
        , Just held <- [pathOf l]
        , inStruct held, unchanged fn held
        , map pathOf (valuesOf fn p) == [Just held]
        , Just (holder, lastF) <- [fieldOf env (fnTypes fn) l]
        , Just (firstF, linkStore, emptyFirst) <- [emptyStore p v link held s]
        -- Allocate @v@ in the same block and null @v->next@ before appending.
        -- Allow only side-effect-free field fills or declarations between them.
        , [made] <- [valuesOf fn v]
        , made `elem` concatMap valueIn (take i stmts)
        , j : _ <- [[ j | (j, t) <- reverse (zip [0 ..] (take i stmts)), nullsNext v nextF t ]]
        , all (fills v) (drop (j + 1) (take i stmts))
        -- No other assignment stores @v@ into @node->next@ or @holder->last@.
        , length [ () | Fix (AssignExpr l' _ r') <- subnodes (fnBody fn), pathOf r' == Just (Path v []), fieldOf env (fnTypes fn) l' `elem` [Just (node, nextF), Just (holder, lastF)] ] == 2
        ]
    -- True if the path dereferences a pointer and ends in a field access.
    inStruct (Path _ steps) = Deref `elem` steps && case reverse steps of
        Field _ : _ -> True
        _           -> False
    -- True if no variable appearing in the path is modified in @fn@.
    unchanged fn q = all (`Set.notMember` fnChanged fn) (pathVars q)
    -- Match: if (p != nullptr) { p->next = v; } else { h->first = v; }
    -- (or with the condition negated and branches swapped).
    emptyStore p v link held = \case
        Fix (IfStmt c t (Just e))
            | notNull c == Just (Path p []) -> emptyStores v link held t e
            | isNull c == Just (Path p []) -> emptyStores v link held e t
        _ -> Nothing
    emptyStores v link (Path h steps) t e = case () of
        _   | Just (tL, tR, tLp, Path v' []) <- storeNode t, tLp == link, v' == v
            , Just (eL, eR, Path h' steps', Path v'' []) <- storeNode e, v'' == v
            , h' == h, not (null steps), not (null steps'), init steps' == init steps
            , Field f <- last steps'
            -> Just (f, (tL, tR), (eL, eR))
            | otherwise -> Nothing
    only f = length (filter (Map.member f) (Map.elems (envStructs env))) == 1
    pointee fn e = typeOfExpr env (fnTypes fn) (stripped e) >>= \t -> pathStep env t Deref >>= structName env
    -- Check that nodes leave the queue only from the front. Allow @first@ to
    -- receive only zero/null, an empty-queue append or a walk cursor. Pass a
    -- node to a call only after advancing past it or on an early return before
    -- appending. Forbid other struct fields or globals from storing node
    -- pointers.
    fronted q =
        only (quFirst q) && only (quLast q)
        && all (firstKept q) (Map.findWithDefault [] (quHolder q, quFirst q) (stByField stores))
        && all (nodesKept q) fns
        && and [ (st, fld) `elem` (quHolder q, quFirst q) : fieldsOf q && ctPointers t == 1 && null (ctDims t)
               | (st, fields) <- Map.toList (envStructs env), (fld, t) <- Map.toList fields, ctPointers t > 0, structName env t { ctPointers = 0, ctDims = [] } == Just (quNode q) ]
        && null [ () | t <- Map.elems (envGlobals env), ctPointers t > 0, structName env t { ctPointers = 0, ctDims = [] } == Just (quNode q) ]
    walksOf q fn = [ w | w@(holder, firstF, lastF, node, nextF, _, _, _) <- walks fn, Queue holder firstF lastF node nextF == q ]
    firstKept q (fn, lhs, rhs) = (plainAssign fn lhs rhs && zero rhs) || (lhs, rhs) `elem`
        ([ s | (q', _, _, s, _) <- appends fn, q' == q ]
            ++ [ s | (_, _, _, _, _, ss, _, _) <- walksOf q fn, s <- ss ])
    -- Front-draining loops in @fn@. Each entry gives the queue's structs and
    -- fields, the exact AST nodes written back to @first@, the unlinked node
    -- variable passed to calls, and the AST region where calls may receive
    -- that node.
    --
    -- Form 1 (advance cursor, then process trailing copy):
    -- @
    -- N *p = h->first;
    -- while (p != nullptr) { ... N *pp = p; p = p->next; ... }
    -- h->first = p;
    -- if (p == nullptr) { h->last = nullptr; }
    -- @
    walks fn =
        [ (holder, firstF, lastF, node, nextF, [ (l1, r1) | pathOf r1 == Just (Path p []) ], pp, body)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , ( Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ p) [])) (Just e0))
          , Fix (WhileStmt c body@(Fix (CompoundStmt bs)))
          , Fix (ExprStmt (Fix (AssignExpr l1 C.AopEq r1)))
          , s3
          ) <- zip4 stmts (drop 1 stmts) (drop 2 stmts) (drop 3 stmts)
        , notNull c == Just (Path p [])
        , Just (first@(Path h steps), holder, firstF) <- [walkStart fn e0]
        , pathOf l1 == Just first
        , let broken = or [ True | Fix Break <- subnodes body ]
        , pathOf r1 == Just (Path p []) || not broken && zero r1
        , Just lastF <- [lastReset (Path h (init steps)) (Path p []) broken s3]
        , (Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ pp) [])) (Just e1)), Fix (ExprStmt (Fix (AssignExpr lp C.AopEq rp)))) <- zip bs (drop 1 bs)
        , pathOf e1 == Just (Path p [])
        , pathOf lp == Just (Path p [])
        , Just (Path p' [Deref, Field nextF]) <- [pathOf rp]
        , p' == p
        , Just node <- [pointee fn e0]
        , valuesOf fn p == [e0, rp]
        , valuesOf fn pp == [e1]
        , declCount (fnBody fn) p == 1
        , declCount (fnBody fn) pp == 1
        , null [ () | Fix Return{} <- subnodes body ] && null [ () | Fix Goto{} <- subnodes body ]
        ]
        -- Form 2 (save @p->next@, free @p@, optionally update @h->first@ each
        -- iteration):
        -- @
        -- N *p = h->first;
        -- while (p != nullptr) {
        --     ... N *t = p->next; free(p); h->first = t; p = t;
        -- }
        -- if (h->first == nullptr) { h->last = nullptr; }
        -- @
        -- Without the in-loop @h->first@ store, both @first@ and @last@ are
        -- cleared after the loop (requiring no @break@ in the body).
        ++
        [ (holder, firstF, lastF, node, nextF, stored, p, call)
        | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
        , ( Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ p) [])) (Just e0))
          , Fix (WhileStmt c body@(Fix (CompoundStmt bs)))
          , after
          ) <- zip3 stmts (drop 1 stmts) (drop 2 (tails stmts))
        , notNull c == Just (Path p [])
        , Just (first@(Path h steps), holder, firstF) <- [walkStart fn e0]
        , Just node <- [pointee fn e0]
        , ( Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ t) [])) (Just e1))
          , call@(Fix (ExprStmt (Fix (FunctionCall _ args))))
          , rest
          ) <- zip3 bs (drop 1 bs) (drop 2 (tails bs))
        , Just (Path p' [Deref, Field nextF]) <- [pathOf e1]
        , p' == p
        , length (filter ((== Just (Path p [])) . pathOf) args) == 1
        , (inLoop, [Fix (ExprStmt (Fix (AssignExpr lp C.AopEq rp)))]) <- [span (isJust . storesTo first t) rest]
        , let inLoopStores = mapMaybe (storesTo first t) inLoop
        , length inLoopStores <= 1
        , pathOf lp == Just (Path p [])
        , pathOf rp == Just (Path t [])
        , valuesOf fn p == [e0, rp]
        , valuesOf fn t == [e1]
        , declCount (fnBody fn) p == 1
        , declCount (fnBody fn) t == 1
        , null [ () | Fix Return{} <- subnodes body ] && null [ () | Fix Goto{} <- subnodes body ]
        , let broken = or [ True | Fix Break <- subnodes body ]
        , Just (lastF, stored) <- [case (inLoopStores, after) of
            (_ : _, s3 : _) -> (\f -> (f, inLoopStores)) <$> lastReset (Path h (init steps)) first True s3
            ([], Fix (ExprStmt (Fix (AssignExpr l1 C.AopEq r1))) : s3 : _)
                | not broken, pathOf l1 == Just first, zero r1 -> (\f -> (f, [])) <$> lastReset (Path h (init steps)) first False s3
            _ -> Nothing]
        ]
    storesTo first t = \case
        Fix (ExprStmt (Fix (AssignExpr l C.AopEq r))) | pathOf l == Just first && pathOf r == Just (Path t []) -> Just (l, r)
        _ -> Nothing
    -- Extract @(firstPath, holderStruct, firstField)@ from the initial
    -- @h->first@ walk expression.
    walkStart fn e0 = case pathOf e0 of
        Just first@(Path _ steps)
            | inStruct first, unchanged fn first
            , Field firstF : _ <- reverse steps
            , Just (holder, firstF') <- fieldOf env (fnTypes fn) (stripped e0)
            , firstF' == firstF
            -> Just (first, holder, firstF)
        _ -> Nothing
    -- Extract the @last@ field cleared to zero/null after a walk finishes
    -- (guarded by @tested == nullptr@ when the loop can @break@).
    lastReset (Path h steps) tested broken = \case
        Fix (IfStmt c (Fix (CompoundStmt (s : _))) _) | isNull c == Just tested -> nulled s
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
    -- Check that @fn@ never leaks node pointers. Forbid node pointers as
    -- parameters, return values, address-of operands or stores outside locals
    -- and queue fields. Allow passing a node only behind a walk cursor or right
    -- before an early return prior to appending.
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
            or [ pathOf arg == Just (Path pp []) && call `elem` subnodes body | (_, _, _, _, _, _, pp, body) <- walksOf q fn ]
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
    nullsNext v nextF = isJust . nullsField (stZeros stores) v nextF
    -- Allow only side-effect-free assignments to fields of @v@ or local
    -- declarations with no calls or control-flow jumps.
    fills v = \case
        Fix (ExprStmt e@(Fix (AssignExpr lhs C.AopEq _))) | Just (Path v' [Deref, Field _]) <- pathOf lhs -> v' == v && not (hasControl e)
        s@(Fix VarDeclStmt{}) -> not (hasControl s)
        _ -> False
    -- Checks that every whole-struct copy of @st@ is a destructive move
    -- (struct assignment immediately followed by zeroing the source), with no
    -- byte-copy calls targeting @st@, no non-zero/non-initializer-list copying
    -- declarations, and no by-value parameters of type @st@.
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

-- | A singly linked list where an in-node flag records membership.
data Flagged = Flagged
    { flHolder :: Text
      -- ^ Struct holding the head pointer.
    , flFirst  :: Text
      -- ^ Field on 'flHolder' pointing to the first node.
    , flNode   :: Text
      -- ^ Struct type of the list nodes.
    , flNext   :: Text
      -- ^ Field on 'flNode' pointing to the next node.
    , flFlag   :: Text
      -- ^ Field on 'flNode' holding the membership flag.
    , flOnly   :: Bool
      -- ^ True if no other struct defines a pointer field named 'flFirst' or
      -- 'flNext', so any pointer step with either name belongs to this list.
    }
    deriving (Show, Eq, Ord)

-- | Find flagged singly linked lists by matching the push pattern: set the flag
-- to true, link @x->next = h->first@ and update @h->first = x@. Every node in
-- the list then has the flag set unless a statement breaks the invariant (see
-- 'breaks').
flagged :: Env -> [Fn] -> [Flagged]
flagged env fns = Set.toList (Set.fromList [ fl | fn <- fns, (fl, _) <- pushesIn env fn ])

-- | Find statements that may break flagged list invariants, grouped by
-- enclosing function (or 'Nothing' at file scope). Flag non-true or compound
-- flag writes, non-zero link writes outside a recognised push or sweep step and
-- non-zero list initialisers. Also flag address-of or increment/decrement on
-- list fields and whole-node or raw byte overwrites.
breaks :: Env -> [Fn] -> [Node] -> Stores -> [Flagged] -> Map (Maybe Text) [(Node, Flagged, ListBreak)]
breaks env fns nodes stores lists = Map.fromListWith (++) $
    [ (Just (fnName fn), [(lhs, fl, ClearsFlag)])
    | fl <- lists
    , (fn, lhs, rhs) <- Map.findWithDefault [] (flNode fl, flFlag fl) (stByField stores)
    , not (isTrue rhs && plainAssign fn lhs rhs)
    ]
    ++ [ (mFn, [(val, fl, ClearsFlag)])
       | fl <- lists
       , let field = (flNode fl, flFlag fl)
       , (mFn, val) <- Map.findWithDefault [] field (stInitialised stores)
       , not (isTrue val)
       , not (alreadyStored field val)
       ]
    ++ [ (Just (fnName fn), [(lhs, fl, StoresLink)])
       | fl <- lists
       , field <- [(flNode fl, flNext fl), (flHolder fl, flFirst fl)]
       , s@(fn, lhs, rhs) <- Map.findWithDefault [] field (stByField stores)
       , not (linkKept fl s && plainAssign fn lhs rhs)
       ]
    ++ [ (mFn, [(val, fl, StoresLink)])
       | fl <- lists
       , field <- [(flNode fl, flNext fl), (flHolder fl, flFirst fl)]
       , (mFn, val) <- Map.findWithDefault [] field (stInitialised stores)
       , not (alreadyStored field val)
       ]
    ++ [ (mFn, [(e, fl, TakesAddress)])
       | fl <- lists
       , let fields = [(flNode fl, flFlag fl), (flNode fl, flNext fl), (flHolder fl, flFirst fl)]
       , any (`Set.member` stAddressed stores) fields
       , (mFn, types, ns) <- (Nothing, envGlobals env, concatMap topSubnodes nodes)
           : [ (Just (fnName fn), fnTypes fn, subnodes (fnBody fn)) | fn <- fns ]
       , e@(Fix (UnaryExpr o x)) <- ns
       , o `elem` [C.UopAddress, C.UopIncr, C.UopDecr]
       , Just field <- [fieldOf env types x]
       , field `elem` fields
       ]
    ++ [ (Just (fnName fn), [(lhs, fl, Overwrites)])
       | fl <- lists
       , st <- Set.toList (holding fl)
       , (fn, lhs, _) <- Map.findWithDefault [] st (stWhole stores)
       ]
    ++ [ (Just (fnName fn), [(d, fl, Overwrites)])
       | not (null lists)
       , fn <- fns
       , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn)
       , d <- bytesSet f args
       , Just st <- [typeOfExpr env (fnTypes fn) (stripped d) >>= \t -> pathStep env t Deref >>= structName env]
       , fl <- lists
       , Set.member st (holding fl)
       ]
  where
    zero = zeroIn (stZeros stores)
    -- Skip initialiser expressions already emitted as field stores by
    -- 'Desugar.storeInitialisers'.
    alreadyStored field val = any (\(_, _, rhs) -> rhs == val) (Map.findWithDefault [] field (stByField stores))
    -- The node struct and any struct embedding it by value (including arrays).
    holding fl = structsAround env (Set.singleton (flNode fl))
    linkKept fl (fn, lhs, rhs) = zero rhs
        || (lhs, rhs) `elem`
            ([ st | (fl', ss) <- pushesIn env fn, fl' == fl, st <- ss ]
             ++ [ st | (_, _, _, st) <- sweeps env [fl] (fnTypes fn) (fnBody fn) ])

firstOf :: Flagged -> Text -> Path
firstOf fl h = Path h [Deref, Field (flFirst fl)]

isTrue :: Node -> Bool
isTrue e = case stripped e of
    Fix (LiteralExpr C.Bool (L _ _ "true")) -> True
    Fix (LiteralExpr C.Int (L _ _ "1"))     -> True
    _                                       -> False

-- | Recognizes list pushes in @fn@, returning @(list, [(l2, r2), (l3, r3)])@
-- for the exact AST link stores where neither variable is modified in @fn@:
--
-- @
-- x->flag = true;
-- x->next = h->first;
-- h->first = x;
-- @
pushesIn :: Env -> Fn -> [(Flagged, [(Node, Node)])]
pushesIn env fn =
    [ (fl, [(l2, r2), (l3, r3)])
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
    , pathOf l2 == Just (Path x [Deref, Field next])
    , pathOf r2 == Just (firstOf fl h)
    , pathOf l3 == Just (firstOf fl h)
    , pathOf r3 == Just (Path x [])
    , all (`Set.notMember` fnChanged fn) [x, h]
    , pointee l2 == Just node, pointee l3 == Just node
    ]
  where
    pointee e = typeOfExpr env (fnTypes fn) (stripped e) >>= \t -> pathStep env t Deref >>= structName env
    only st f = null [ () | (st', fields) <- Map.toList (envStructs env), st' /= st, Just t <- [Map.lookup f fields], ctPointers t > 0 ]

-- | Recognizes loops in @body@ that drain a flagged list from the front,
-- returning @(list, call, headArgIndex, (l3, r3))@ where @call@ receives
-- @h->first@ at @headArgIndex@, @h@ and @nx@ are never modified or
-- address-taken in the loop body, and @(l3, r3)@ is the exact advance store:
--
-- @
-- while (h->first != nullptr) {
--     N *next = h->first->next;
--     free(h->first);
--     h->first = next;
-- }
-- @
sweeps :: Env -> [Flagged] -> Map Text CType -> Node -> [(Flagged, Node, Int, (Node, Node))]
sweeps env lists types body =
    [ (fl, call, argIdx, (l3, r3))
    | Fix (WhileStmt c loopBody@(Fix (CompoundStmt [s1, Fix (ExprStmt call@(Fix (FunctionCall _ args))), Fix (ExprStmt (Fix (AssignExpr l3 C.AopEq r3)))]))) <- subnodes body
    , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ nx) [])) (Just e1)) <- [s1]
    , Just first@(Path h [Deref, Field f]) <- [notNull c]
    , Just (holder, _) <- [fieldOf env types l3]
    , fl <- lists
    , (holder, f) == (flHolder fl, flFirst fl)
    , pathOf e1 == Just (Path h [Deref, Field f, Deref, Field (flNext fl)])
    , [argIdx] <- [[ k | (k, arg) <- zip [0 ..] args, pathOf arg == Just first ]]
    , pathOf l3 == Just first
    , pathOf r3 == Just (Path nx [])
    , let changed = changedIn loopBody
    , Set.notMember h changed
    , Set.notMember nx changed
    ]

-- | Call sites in @body@ that process the head node inside a recognized sweep
-- loop (where that specific argument is guaranteed to be on the list):
-- @(list, call, headArgIndex)@.
sweptIn :: Env -> [Flagged] -> Map Text CType -> Node -> [(Flagged, Node, Int)]
sweptIn env lists types body = [ (fl, call, k) | (fl, call, k, _) <- sweeps env lists types body ]

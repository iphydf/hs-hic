{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Whole-program analysis of intrusive linked data structures:
--
-- * Doubly linked lists ('Linked'): adjacent nodes point back to the node, the
-- head has no previous node, and unlinking removes all list references.
--
-- * Flagged singly linked lists ('Flagged'): lists with an in-node flag
-- recording whether the node is currently linked.
module Language.Hic.Refined.Linked
    ( Linked (..)
    , linkedLists
    , unlinksIn
    , detachesIn
    , Flagged (..)
    , flagged
    , breaks
    , sweptIn
    , wipesNode
    , onlyMoved
    ) where

import           Data.Fix                                (Fix (..))
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe, isNothing)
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
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..), readPathOf)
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
-- written when prepending a fresh node, unlinking a node before a call that
-- frees it, or storing null into a fresh node or the head pointer. Lists are
-- excluded if any link field is address-taken, if nodes or holders are copied
-- whole, or if any non-fresh node is overwritten whole or via a byte-writing
-- call.
--
-- @frees@ tells whether a call frees the given argument.
linkedLists :: Env -> (Map Text CType -> Node -> Int -> Bool) -> [Fn] -> Stores -> [Linked]
linkedLists env frees fns stores =
    [ lk
    | lk <- Set.toList (Set.fromList
        ([ lk | fn <- fns, (lk, _, _, _) <- unlinks env frees (fnTypes fn) (fnBody fn) ]
         ++ [ lk | fn <- fns, (lk, _, _, _) <- detaches env (stZeros stores) (fnTypes fn) (fnBody fn) ]))
    , Set.disjoint (stCopied stores) (structsAround env (Set.fromList [lkNode lk, lkHolder lk]))
    , all (`Set.notMember` stAddressed stores) (fieldsOf lk)
    , all (`Map.notMember` stInitialised stores) (fieldsOf lk)
    , all (kept lk) (concat [ Map.findWithDefault [] f (stByField stores) | f <- fieldsOf lk ])
    , not (any (wipesNode env stores (lkNode lk)) fns)
    ]
  where
    zero = zeroIn (stZeros stores)
    fieldsOf lk = [(lkNode lk, lkNext lk), (lkNode lk, lkPrev lk), (lkHolder lk, lkFirst lk)]
    fresh fn = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
    pointee fn v = Map.lookup v (fnTypes fn) >>= \t -> pathStep env t Deref >>= structName env
    -- Allow only the exact AST nodes of prepend/unlink/detach stores, plain
    -- null writes into a fresh node, or plain null writes to the head field.
    kept lk (fn, lhs, rhs) =
        (lhs, rhs) `elem`
            (concat [ ss | (lk', _, _, ss) <- unlinks env frees (fnTypes fn) (fnBody fn), lk' == lk ]
             ++ concat [ ss | (lk', _, _, ss) <- detaches env (stZeros stores) (fnTypes fn) (fnBody fn), lk' == lk ]
             ++ concat [ ss | (_, ss) <- adds lk fn ])
        || (plainAssign fn lhs rhs && zero rhs && (Set.member (rootOf lhs) (fresh fn) || fieldOf env (fnTypes fn) lhs == Just (lkHolder lk, lkFirst lk)))
    -- Require all four prepend stores in the same block after allocating @v@:
    -- @v->prev = nullptr@, @if (h->first != nullptr) { h->first->prev = v; }@,
    -- @v->next = h->first@, and @h->first = v@. Forbid jumps, calls, or
    -- intervening link writes, and forbid prepending @v@ twice.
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
-- successor) and a subsequent call that frees the node must be top-level
-- statements of @body@, with no control-flow jumps, calls, or link/pointer
-- writes between them. A node that lives on would keep its links.
unlinksIn :: Env -> (Map Text CType -> Node -> Int -> Bool) -> [Linked] -> Map Text CType -> Node -> [Unlink]
unlinksIn env frees lists types body = [ (lk, h, x) | (lk, h, x, _) <- unlinks env frees types body, lk `elem` lists ]

-- | Finds nodes detached from any of @lists@ at the top level of a function
-- body without freeing them: both unlink conditionals followed by nulling both
-- link fields of the detached node (@x->prev = nullptr; x->next = nullptr;@).
detachesIn :: Env -> Stores -> [Linked] -> Map Text CType -> Node -> [Unlink]
detachesIn env stores lists types body = [ (lk, h, x) | (lk, h, x, _) <- detaches env (stZeros stores) types body, lk `elem` lists ]

-- | Match: @if (x->g) { x->g->f = x->f; } else { h->r = x->f; }@.
pastPrevious :: Node -> Maybe (Text, Text, Text, Text, Text, [(Node, Node)])
pastPrevious = \case
    Fix (IfStmt c t (Just e))
        | Just (Path x [Deref, Field g]) <- notNull c
        , Just (l1, r1, Path x' [Deref, Field g', Deref, Field f], Path x'' [Deref, Field f']) <- storeNode t
        , x' == x, x'' == x, g' == g, f' == f, f /= g
        , Just (l2, r2, Path h [Deref, Field r], Path x3 [Deref, Field f'']) <- storeNode e
        , x3 == x, f'' == f
        -> Just (x, g, f, h, r, [(l1, r1), (l2, r2)])
    _ -> Nothing

-- | Match: @if (x->f) { x->f->g = x->g; }@.
pastNext :: Text -> Text -> Text -> Node -> Maybe (Node, Node)
pastNext x f g = \case
    Fix (IfStmt c t Nothing)
        | notNull c == Just (Path x [Deref, Field f])
        , Just (l, r, Path x' [Deref, Field f', Deref, Field g'], Path x'' [Deref, Field g'']) <- storeNode t
        , x' == x && x'' == x && f' == f && g' == g && g'' == g
        -> Just (l, r)
    _ -> Nothing

detaches :: Env -> Set Text -> Map Text CType -> Node -> [(Linked, Text, Text, [(Node, Node)])]
detaches env zeros types body = case body of
    Fix (CompoundStmt stmts) ->
        let indexed = zip [0 :: Int ..] stmts
            changed = changedIn body
        in [ (lk, h, x, s3 : nPrev : nNext : prevStores)
           | (i, s1) <- indexed
           , Just (x, g, f, h, r, prevStores) <- [pastPrevious s1]
           , Set.notMember x changed
           , Set.notMember h changed
           , (j, s2) <- indexed, j > i
           , Just s3 <- [pastNext x f g s2]
           , (kPrev, sPrev) <- indexed, kPrev > j
           , Just nPrev <- [nullsField zeros x g sPrev]
           , (kNext, sNext) <- indexed, kNext > j, kNext /= kPrev
           , Just nNext <- [nullsField zeros x f sNext]
           , Just node <- [pointee x]
           , Just holder <- [pointee h]
           , let lk = Linked node f g holder r
                 forbidden = Set.fromList [(node, f), (node, g), (holder, r)]
                 end = max kPrev kNext
           , all (plainBetween env types forbidden) (take i stmts)
           , all (plainBetween env types forbidden) (slice (i + 1) j stmts)
           , all (plainBetween env types forbidden) [ s | (idx, s) <- indexed, idx > j, idx < end, idx `notElem` [kPrev, kNext] ]
           , all (plainBetween env types forbidden) (drop (end + 1) stmts)
           ]
    _ -> []
  where
    pointee v = Map.lookup v types >>= \t -> pathStep env t Deref >>= structName env

unlinks :: Env -> (Map Text CType -> Node -> Int -> Bool) -> Map Text CType -> Node -> [(Linked, Text, Text, [(Node, Node)])]
unlinks env frees types body = case body of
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
           , freedBy x callStmt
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
    freedBy x = \case
        Fix (ExprStmt (Fix (FunctionCall f args))) -> or [ frees types f k | (k, arg) <- zip [0 ..] args, isVar x arg ]
        _ -> False

-- | Check whether a function overwrites a whole node (or a struct around it).
-- Nodes allocated in the same function don't count. We look at assignments and
-- at calls that write bytes (e.g. @memset@, @crypto_memzero@).
wipesNode :: Env -> Stores -> Text -> Fn -> Bool
wipesNode env stores node = \fn ->
    let fresh = Map.findWithDefault Set.empty (fnName fn) (stFresh stores)
        old e = Set.notMember (rootOf e) fresh
        types = fnTypes fn
        wipes = \case
            Fix (AssignExpr lhs C.AopEq _) ->
                old lhs && around (typeOfExpr env types lhs)
            Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) ->
                any (\d -> old d && around (typeOfExpr env types (stripped d) >>= \t -> pathStep env t Deref)) (bytesSet f args)
            _ -> False
    in any wipes (subnodes (fnBody fn))
  where
    nodeAround = structsAround env (Set.singleton node)
    around t = maybe False (`Set.member` nodeAround) (structName env =<< t)

-- | Root variable of a path expression, or @""@ for other expressions.
rootOf :: Node -> Text
rootOf = maybe "" pathRoot . pathOf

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

-- | Check that every whole-struct copy of @st@ is a destructive move
-- (struct assignment immediately followed by zeroing the source), with no
-- byte-copy calls targeting @st@, no non-zero/non-initialiser-list copying
-- declarations, and no by-value parameters of type @st@.
onlyMoved :: Env -> [Fn] -> Stores -> Text -> Bool
onlyMoved env fns stores st =
    length [ () | fn <- fns, Fix (AssignExpr lhs _ rhs) <- subnodes (fnBody fn), structOf fn lhs == Just st, not (zero rhs) ]
        == length [ () | fn <- fns, Fix (CompoundStmt stmts) <- subnodes (fnBody fn), (s, next) <- zip stmts (drop 1 stmts), moves fn s next ]
    && null [ () | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn), Just (to, _) <- [Platform.copiesBytes f], Just arg <- [lookup to (zip [0 ..] args)], (typeOfExpr env (fnTypes fn) (stripped arg) >>= \t -> pathStep env t Deref >>= structName env) == Just st ]
    && null [ () | fn <- fns, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)) <- subnodes (fnBody fn), plain fn v, not (zero e), not (listed e) ]
    && null [ () | fn <- fns, v <- fnParams fn, plain fn v ]
  where
    zero = zeroIn (stZeros stores)
    structOf fn e = structName env =<< typeOfExpr env (fnTypes fn) e
    plain fn v = maybe False (\t -> ctPointers t == 0 && null (ctDims t) && structName env t == Just st) (resolveType env <$> Map.lookup v (fnTypes fn))
    listed = \case
        Fix InitialiserList{} -> True
        _                     -> False
    moves fn s next = case (s, next) of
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
-- to true, link @x->next = h->first@, and update @h->first = x@. Every node in
-- the list then has the flag set unless a statement breaks the invariant (see
-- 'breaks').
flagged :: Env -> [Fn] -> [Flagged]
flagged env fns = Set.toList (Set.fromList [ fl | fn <- fns, (fl, _) <- pushesIn env fn ])

-- | Find statements that may break flagged list invariants, grouped by
-- enclosing function (or 'Nothing' at file scope). Flag non-true or compound
-- flag writes, non-zero link writes outside a recognised push or sweep step,
-- and non-zero list initialisers. Also flag address-of or increment/decrement
-- on list fields and whole-node or raw byte overwrites.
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
    -- Skip initialisers already turned into field stores by Desugar.storeInitialisers.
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

-- | Recognises list pushes in @fn@, returning @(list, [(l2, r2), (l3, r3)])@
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

-- | Recognises loops in @body@ that drain a flagged list from the front,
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

-- | Call sites in @body@ that process the head node inside a recognised sweep
-- loop (where that specific argument is guaranteed to be on the list):
-- @(list, call, headArgIndex)@.
sweptIn :: Env -> [Flagged] -> Map Text CType -> Node -> [(Flagged, Node, Int)]
sweptIn env lists types body = [ (fl, call, k) | (fl, call, k, _) <- sweeps env lists types body ]

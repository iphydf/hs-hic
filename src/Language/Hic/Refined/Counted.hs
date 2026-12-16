{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Counted arrays with heap-owning entries. Entries at or past the count lie
-- outside the array. The buffer-size check rejects reads past the count so
-- trimmed freed memory cannot be accessed.
module Language.Hic.Refined.Counted
    ( Trim (..)
    , trims
    , trimCalls
    ) where

import           Data.Fix                                 (Fix (..))
import           Data.List                                (elemIndex)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           integerType,
                                                           stripped,
                                                           structsAround,
                                                           subnodes)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..))
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..),
                                                           readPathOf)
import           Language.Hic.Refined.SameObjects         (Fn (..), Stores (..),
                                                           declCount, fieldOf,
                                                           hasControl, zeroIn)

type Node = C.Node (Lexeme Text)

-- | A helper function that frees the owned memory of array entries from a
-- starting index up to the current count. Identifies the holder struct, array
-- field, count field, entry's owned-pointer field, function name, and the
-- 0-based parameter indices for the holder and starting index.
data Trim = Trim
    { trHolder   :: Text
    , trArray    :: Text
    , trCount    :: Text
    , trOwned    :: Text
    , trFunction :: Text
    , trHolderAt :: Int
    , trIndexAt  :: Int
    }
    deriving (Show, Eq, Ord)

-- | Find functions with a body consisting solely of a loop freeing owned memory
-- in array entries from a starting index up to @h->count@:
--
-- @ for (uint32_t i = first; i < h->count; ++i) { free(h->array[i].owned); } @
--
-- Accept a candidate only if:
--
-- * @(array, count)@ is a known buffer/length pair in 'envPairs' (the size
-- check rejects reads past @count@). * Neither the holder struct nor an
-- embedding struct is copied whole. * Every direct assignment to @count@
-- immediately follows a matching trim call ('trimCalls'). Every unary operation
-- on @count@ is an increment preceded by a whole-entry assignment with no
-- intervening call:
--
-- @ const uint32_t k = h->count; h->array[k] = value; ++h->count; @
--
-- No live entry below @count@ can then store memory freed by a trim call. The
-- second argument tests whether a callee only frees the argument at the given
-- 0-based position.
trims :: Env -> (Map Text CType -> Node -> Int -> Bool) -> [Fn] -> Stores -> [Trim]
trims env released fns stores = filter kept found
  where
    found =
        [ Trim holder a n p (fnName fn) at first
        | fn <- fns
        , Fix (CompoundStmt [Fix (ForStmt ini cond step (Fix (CompoundStmt [Fix (ExprStmt (Fix (FunctionCall f args)))])))]) <- [fnBody fn]
        , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ i) [])) (Just from)) <- [ini]
        , Just (Path start []) <- [pathOf from]
        , Fix (BinaryExpr (Fix (VarExpr (L _ _ i'))) C.BopLt bound) <- [cond]
        , Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ i'')))) <- [step]
        , i' == i, i'' == i
        , Just (Path h [Deref, Field n]) <- [pathOf bound]
        , [(k, a, p)] <- [[ (k, a, p) | (k, arg) <- zip [0 ..] args, Just (Path h' [Deref, Field a, Index j True, Field p]) <- [pathOf arg], h' == h, j == i ]]
        , released (fnTypes fn) f k
        , Just (holder, _) <- [fieldOf env (fnTypes fn) bound]
        , Just at <- [elemIndex h (fnParams fn)]
        , Just first <- [elemIndex start (fnParams fn)]
        ]
    kept tr =
        any (\pr -> fpBuffer pr == trArray tr && fpLength pr == trCount tr) (Map.findWithDefault [] (trHolder tr) (envPairs env))
        && Set.disjoint (stCopied stores) (structsAround env (Set.singleton (trHolder tr)))
        && Map.notMember count (stInitialised stores)
        && and [ lhs `elem` [ l | (_, _, l) <- callsIn env [tr] fn ] | (fn, lhs, _) <- Map.findWithDefault [] count (stByField stores) ]
        && and
            [ o == C.UopIncr && grows env (stZeros stores) tr fn e
            | fn <- fns
            , e@(Fix (UnaryExpr o x)) <- subnodes (fnBody fn)
            , o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
            , fieldOf env (fnTypes fn) x == Just count
            ]
      where
        count = (trHolder tr, trCount tr)

-- | Return 'True' if count increment @e@ follows local snapshot @k = h->count@
-- and zero-initialising assignment @h->array[k] = zero@ in the same block.
-- Require no intervening calls, jumps, labels or count edits. Also require @h@
-- and @k@ to stay unmodified and unshadowed.
grows :: Env -> Set.Set Text -> Trim -> Fn -> Node -> Bool
grows env zeros tr fn e = or
    [ any (\s -> stored s == Just (Path h [Deref, Field (trArray tr), Index k True])) between
    | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
    , (g, Fix (ExprStmt e'@(Fix (UnaryExpr _ x)))) <- zip [0 ..] stmts
    , e' == e
    , Just count@(Path h [Deref, Field _]) <- [pathOf x]
    , Set.notMember h (fnChanged fn)
    , (d, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ k) [])) (Just from))) <- zip [0 ..] (take g stmts)
    , pathOf from == Just count
    , Set.notMember k (fnChanged fn)
    , declCount (fnBody fn) k == 1
    , let between = take (g - d - 1) (drop (d + 1) stmts)
    , not (any hasControl between)
    , not (any touchesCount between)
    ]
  where
    countField = (trHolder tr, trCount tr)
    touchesCount s = not $ null
        [ ()
        | Fix n <- subnodes s
        , case n of
            AssignExpr lhs _ _                              -> fieldOf env (fnTypes fn) lhs == Just countField
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> fieldOf env (fnTypes fn) x == Just countField
            _                                               -> False
        ]
    stored s = case s of
        Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) | zeroIn zeros rhs -> pathOf lhs
        _                                                                    -> Nothing

-- | Finds valid trim calls in @fn@, paired with the immediately following
-- @h->count = i@ assignment LHS:
--
-- @
-- for (i = h->count; i > 0; --i) {
--     ...
-- }
-- if (...) { // optional guard
--     trim(h, i);
--     h->count = i;
-- }
-- @
--
-- Because @i@ starts at @h->count@, is only decremented, and nothing in the
-- loop or guard makes calls or modifies state, @h->count = i@ cannot grow the
-- count and @trim@ frees exactly the entries from the new count onward.
callsIn :: Env -> [Trim] -> Fn -> [(Trim, Node, Node)]
callsIn env ts fn =
    [ (tr, call, lhs)
    | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
    , (j, Fix (ForStmt ini cond step loop)) <- zip [0 :: Int ..] stmts
    , Fix (AssignExpr (Fix (VarExpr (L _ _ i))) C.AopEq from) <- [expr ini]
    , Just count@(Path h [Deref, Field n]) <- [pathOf from]
    , Fix (UnaryExpr C.UopDecr (Fix (VarExpr (L _ _ i')))) <- [expr step]
    , i' == i
    , quiet cond, quiet loop
    , Map.notMember i (envGlobals env)
    , declCount (fnBody fn) i <= 1
    , guardsUnderflow (nonNeg i from) i cond
    , block <- case drop (j + 1) stmts of
        Fix (IfStmt c (Fix (CompoundStmt b)) Nothing) : _ | quiet c -> [b]
        rest                                                        -> [rest]
    , Fix (ExprStmt call@(Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))) : Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) : _ <- [block]
    , tr <- ts
    , trFunction tr == f, trCount tr == n
    , (pathOf =<< lookup (trHolderAt tr) (zip [0 ..] args)) == Just (Path h [])
    , (pathOf =<< lookup (trIndexAt tr) (zip [0 ..] args)) == Just (Path i [])
    , pathOf lhs == Just count
    , pathOf rhs == Just (Path i [])
    , fieldOf env (fnTypes fn) lhs == Just (trHolder tr, trCount tr)
    , Set.notMember h (fnChanged fn)
    , length [ () | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- subnodes (fnBody fn), v == i ] == 1
    , length [ () | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- subnodes (fnBody fn), v == i, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ] == 1
    ]
  where
    expr s = case s of
        Fix (ExprStmt e) -> e
        _                -> s
    -- True if @i@ is unsigned, or if its guaranteed range fits every value of
    -- a non-negative count expression (so @i != 0@ cannot start negative and
    -- wrap or overflow on @--i@).
    nonNeg i from = case Map.lookup i (fnTypes fn) >>= integerType env of
        Just ti
            | not (itSigned ti) -> True
            | Just (st, f) <- fieldOf env (fnTypes fn) from
            , Just tc <- Map.lookup st (envStructs env) >>= Map.lookup f >>= integerType env ->
                maybe False (>= 0) (rLow (itCanHold tc))
                && fits (itCanHold tc) (itHolds ti)
        _ -> False
    fits small big = fromMaybe False $
        (\sl sh bl bh -> sl >= bl && sh <= bh) <$> rLow small <*> rHigh small <*> rLow big <*> rHigh big
    guardsUnderflow okNe i c = case stripped c of
        Fix (BinaryExpr a C.BopAnd b) -> guardsUnderflow okNe i a || guardsUnderflow okNe i b
        Fix (BinaryExpr a C.BopGt b) -> isVar i a && isLit "0" b
        Fix (BinaryExpr a C.BopLt b) -> isLit "0" a && isVar i b
        Fix (BinaryExpr a C.BopGe b) -> isVar i a && isLit "1" b
        Fix (BinaryExpr a C.BopLe b) -> isLit "1" a && isVar i b
        Fix (BinaryExpr a C.BopNe b) | okNe -> (isVar i a && isLit "0" b) || (isLit "0" a && isVar i b)
        e | okNe -> isVar i e
        _ -> False
    isVar v e = pathOf e == Just (Path v [])
    isLit s e = case stripped e of
        Fix (LiteralExpr C.Int (L _ _ t)) -> t == s
        _                                 -> False

-- | Runs 'callsIn' across all functions, mapping each function name to its
-- @(callNode, trim)@ pairs.
trimCalls :: Env -> [Trim] -> [Fn] -> Map Text [(Node, Trim)]
trimCalls env ts fns = Map.fromListWith (++) [ (fnName fn, [(call, tr)]) | fn <- fns, (tr, call, _) <- callsIn env ts fn ]

-- | Return 'True' if an AST node contains no calls, assignments, increments or
-- decrements.
quiet :: Node -> Bool
quiet s = null [ () | Fix n <- subnodes s, changes n ]
  where
    changes n = case n of
        FunctionCall{}                                  -> True
        AssignExpr{}                                    -> True
        UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
        Return{}                                        -> True
        Goto{}                                          -> True
        Label{}                                         -> True
        _                                               -> False

pathOf :: Node -> Maybe Path
pathOf = readPathOf . stripped

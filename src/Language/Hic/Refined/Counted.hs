{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Counted arrays whose entries own heap memory. Entries at or beyond the
-- count are logically outside the array; the buffer-size check rejects reads
-- past the count, so freed memory in trimmed entries cannot be accessed.
module Language.Hic.Refined.Counted
    ( Trim (..)
    , trims
    , trimCalls
    ) where

import           Data.Fix                              (Fix (..))
import           Data.List                             (elemIndex)
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Cimple                       (Lexeme (..), NodeF (..))
import qualified Language.Cimple                       as C
import           Language.Hic.Refined.BufferSize.Env   (CType (..), Env (..),
                                                        FieldPair (..),
                                                        stripped, subnodes)
import           Language.Hic.Refined.BufferSize.Paths (Path (..), Step (..),
                                                        readPathOf)
import           Language.Hic.Refined.Linked           (around)
import           Language.Hic.Refined.SameObjects      (Fn (..), Stores (..),
                                                        fieldOf)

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

-- | Finds functions whose body consists solely of a loop freeing owned memory
-- in array entries from a starting index up to @h->count@:
--
-- @
-- for (uint32_t i = first; i < h->count; ++i) {
--     free(h->array[i].owned);
-- }
-- @
--
-- A candidate is kept only if:
--
-- * @(array, count)@ is a known buffer/length pair in 'envPairs' (so the size
--   check rejects reads past @count@).
-- * Neither the holder struct nor any struct embedding it is copied whole.
-- * Every direct assignment to @count@ immediately follows a matching trim
--   call ('trimCalls'), and every unary operation on @count@ is an increment
--   preceded by a whole-entry assignment with no intervening call:
--
-- @
-- const uint32_t k = h->count;
-- h->array[k] = value;
-- ++h->count;
-- @
--
-- Consequently, no live entry below @count@ holds memory previously freed by
-- a trim call. The second argument tests whether a callee does nothing but
-- release the argument at the given 0-based position.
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
        && not (any (`Set.member` stCopied stores) (around env (Set.singleton (trHolder tr))))
        && and [ lhs `elem` [ l | (_, _, l) <- callsIn env [tr] fn ] | (fn, lhs, _) <- Map.findWithDefault [] count (stByField stores) ]
        && and
            [ o == C.UopIncr && grows tr fn e
            | fn <- fns
            , e@(Fix (UnaryExpr o x)) <- subnodes (fnBody fn)
            , o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
            , fieldOf env (fnTypes fn) x == Just count
            ]
      where
        count = (trHolder tr, trCount tr)

-- | Returns 'True' if the count increment @e@ follows a local snapshot
-- @k = h->count@ and a whole-entry assignment @h->array[k] = ...@ in the same
-- block, with no function call between them and neither @h@ nor @k@ modified.
grows :: Trim -> Fn -> Node -> Bool
grows tr fn e = or
    [ any (\s -> stored s == Just (Path h [Deref, Field (trArray tr), Index k True])) between
    | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
    , (g, Fix (ExprStmt e'@(Fix (UnaryExpr _ x)))) <- zip [0 ..] stmts
    , e' == e
    , Just count@(Path h [Deref, Field _]) <- [pathOf x]
    , Set.notMember h (fnChanged fn)
    , (d, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ k) [])) (Just from))) <- zip [0 ..] (take g stmts)
    , pathOf from == Just count
    , Set.notMember k (fnChanged fn)
    , let between = take (g - d - 1) (drop (d + 1) stmts)
    , not (any calls between)
    ]
  where
    calls s = not (null [ () | Fix FunctionCall{} <- subnodes s ])
    stored s = case s of
        Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq _))) -> pathOf lhs
        _                                               -> Nothing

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

-- | Runs 'callsIn' across all functions, mapping each function name to its
-- @(callNode, trim)@ pairs.
trimCalls :: Env -> [Trim] -> [Fn] -> Map Text [(Node, Trim)]
trimCalls env ts fns = Map.fromListWith (++) [ (fnName fn, [(call, tr)]) | fn <- fns, (tr, call, _) <- callsIn env ts fn ]

-- | Returns 'True' if an AST node contains no function calls, assignments,
-- increments, or decrements.
quiet :: Node -> Bool
quiet s = null [ () | Fix n <- subnodes s, changes n ]
  where
    changes n = case n of
        FunctionCall{}                                  -> True
        AssignExpr{}                                    -> True
        UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
        _                                               -> False

pathOf :: Node -> Maybe Path
pathOf = readPathOf . stripped

{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Arrays with a count, where each entry owns memory. An entry from the
-- count on isn't in the array. The size check reports a read of one, so
-- nothing reads the memory of such an entry.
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

-- | A function freeing the memory the entries of an array own, from an
-- index on to the count: the struct holding the array, the fields of the
-- array and the count, the field of an entry for the memory, the function,
-- and its parameters for the holder and the index.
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

-- | The functions that only free the memory of the entries from an index
-- on:
--
-- for (uint32_t i = first; i < h->count; ++i) {
--     free(h->array[i].owned);
-- }
--
-- The size check knows the count for the length of the array, so it
-- reports a read past the count. Nothing stores the holder whole, nor a
-- struct with the holder in it. The count only gets a value in two
-- shapes. One is the store after a call of such a function ('trimCalls').
-- The other counts it up by one, after the entry coming in got a value as
-- a whole:
--
-- const uint32_t k = h->count;
-- h->array[k] = value;
-- ++h->count;
--
-- No call is between those. So no entry below the count holds memory a
-- call of the function freed. The first argument says whether a call only
-- gives back its argument at a position.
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

-- | Whether a statement counting the count up comes after a store to the
-- whole entry at the count, with no call between.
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

-- | The calls of such functions in a function that free the memory of the
-- entries leaving the array, each with the store to the count after it:
--
-- for (i = h->count; i > 0; --i) {
--     ...
-- }
-- if (...) {
--     trim(h, i);
--     h->count = i;
-- }
--
-- The index only counts down from the count, and nothing is called or
-- stored between. So the store makes the count no larger, and the entries
-- the call freed the memory of are the ones from the new count on.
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

-- | The calls of each function that free the memory of the entries
-- leaving an array ('callsIn'), by the name of the function.
trimCalls :: Env -> [Trim] -> [Fn] -> Map Text [(Node, Trim)]
trimCalls env ts fns = Map.fromListWith (++) [ (fnName fn, [(call, tr)]) | fn <- fns, (tr, call, _) <- callsIn env ts fn ]

-- | Whether nothing in a statement calls a function or stores a value.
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

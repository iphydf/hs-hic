{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Counted arrays with heap-owning entries. Entries at or past the count lie
-- outside the array. The buffer-size check rejects reads past the count so
-- trimmed freed memory cannot be accessed.
module Language.Hic.Refined.Counted
    ( Trim (..)
    , trims
    , trimCalls
    , safePopPairs
    ) where

import           Control.Monad                            (foldM)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (elemIndex)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           integerType,
                                                           resolveType,
                                                           stripped,
                                                           structsAround,
                                                           subnodes, typeOfExpr,
                                                           unaryFields)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..))
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..),
                                                           readPathOf)
import           Language.Hic.Refined.Effects             (Summaries,
                                                           callEffects,
                                                           footprint, mayChange)
import           Language.Hic.Refined.SameObjects         (Fn (..), Stores (..),
                                                           declCount, fieldOf,
                                                           hasControl, pathStep,
                                                           structName, zeroIn)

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

-- | Buffer/count pairs @(holderStruct, arrayField) -> countField@ from
-- 'envPairs' whose live prefix can only grow after overwriting the newly
-- exposed element as a whole.
--
-- Accept a pair when:
--
-- * Neither the holder struct nor any enclosing struct is copied whole.
-- * The count field is never statically initialised non-zero or address-taken.
-- * Every direct assignment to the count field either writes zero or follows an
--   early-exit guard proving the new value is less than or equal to the old.
-- * Every unary operation on the count field is either a decrement or an
--   increment preceded in the same block by a whole-entry assignment to the
--   slot at the current count (directly or via an immutable temporary array
--   assigned back to the holder before the increment), with no intervening
--   jump/label or modification of the count or array field.
--
-- When these hold, a slot at an index @>= count@ can never be exposed again
-- without first being overwritten, and the buffer-size check rejects reads at
-- @>= count@, so dangling pointers left behind in popped slots stay dead.
safePopPairs :: Env -> Set.Set Text -> Summaries -> [Fn] -> [Node] -> Stores -> Map (Text, Text) Text
safePopPairs env external effects fns nodes stores = Map.fromList
    [ ((holder, arr), cnt)
    | (holder, prs) <- Map.toList (envPairs env)
    , Set.notMember holder external
    , Set.disjoint (stCopied stores) (structsAround env (Set.singleton holder))
    , pr <- prs
    , let arr = fpBuffer pr
          cnt = fromMaybe (fpLength pr) (fpCount pr)
    , Just arrTy <- [Map.lookup holder (envStructs env) >>= Map.lookup arr]
    , let arrTy' = resolveType env arrTy
    , ctPointers arrTy' == 1, null (ctDims arrTy')
    , let elemTy = resolveType env arrTy' { ctPointers = 0 }
    , safe holder arr cnt elemTy
    ]
  where
    zeros = stZeros stores
    addressed = unaryFields env [C.UopAddress] (\types x -> maybe [] pure (fieldOf env types x)) [ (fnTypes fn, fnBody fn) | fn <- fns ] nodes
    safe holder arr cnt elemTy =
        Map.notMember countField (stInitialised stores)
        && Set.notMember countField addressed
        && all (validAssign holder arr cnt) (Map.findWithDefault [] countField (stByField stores))
        && and
            [ case o of
                C.UopDecr -> True
                C.UopIncr -> growsWhole env effects zeros fns holder arr cnt elemTy fn e
                _         -> False
            | fn <- fns
            , e@(Fix (UnaryExpr o x)) <- subnodes (fnBody fn)
            , o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
            , fieldOf env (fnTypes fn) x == Just countField
            ]
      where
        countField = (holder, cnt)
    validAssign holder arr cnt (fn, lhs, rhs) =
        (zeroIn zeros rhs && any (clearedWithNull holder arr cnt fn lhs) blocks)
        || case pathOf rhs of
            Just rp -> any (guardedShrink holder cnt fn lhs rp) blocks
            Nothing -> False
      where
        blocks = [ stmts | Fix (CompoundStmt stmts) <- subnodes (fnBody fn) ]
    clearedWithNull holder arr cnt fn lhs stmts = or
        [ not (any hasJump between)
          && not (any (touchesField env effects (fnTypes fn) (holder, arr)) between)
          && not (any (touchesField env effects (fnTypes fn) (holder, cnt)) between)
        | (a, Fix (ExprStmt (Fix (AssignExpr lhs' C.AopEq rhs')))) <- zip [0 :: Int ..] stmts
        , lhs' == lhs, zeroIn zeros rhs'
        , Just (Path h [Deref, Field _]) <- [pathOf lhs']
        , Set.notMember h (fnChanged fn)
        , (z, Fix (ExprStmt (Fix (AssignExpr alhs C.AopEq arhs)))) <- zip [0 ..] (take a stmts)
        , pathOf alhs == Just (Path h [Deref, Field arr])
        , zeroIn zeros arhs
        , let between = take (a - z - 1) (drop (z + 1) stmts)
        ]
    guardedShrink holder cnt fn lhs rp stmts = or
        [ not (any hasJump between)
          && not (touchesFieldIn subnodes env effects (fnTypes fn) (holder, cnt) cond)
          && not (writesPathIn subnodes env effects (fnTypes fn) rp cond)
          && not (any (touchesField env effects (fnTypes fn) (holder, cnt)) between)
          && not (any (writesPath env effects (fnTypes fn) rp) between)
        | (a, Fix (ExprStmt (Fix (AssignExpr lhs' C.AopEq rhs')))) <- zip [0 :: Int ..] stmts
        , lhs' == lhs
        , Just lp <- [pathOf lhs']
        , pathOf rhs' == Just rp
        , (g, Fix (IfStmt cond thenB Nothing)) <- zip [0 ..] (take a stmts)
        , exitsAlways True True thenB
        , exitsWhenAbove lp rp cond
        , let between = take (a - g - 1) (drop (g + 1) stmts)
        ]
    -- True if @cond@ holds whenever @lp <= rp@, so continuing past the guarded
    -- early exit proves @rp < lp@.
    exitsWhenAbove lp rp c = case stripped c of
        Fix (BinaryExpr a C.BopOr b)  -> exitsWhenAbove lp rp a || exitsWhenAbove lp rp b
        Fix (BinaryExpr a C.BopLe b)  -> pathOf a == Just lp && pathOf b == Just rp
        Fix (BinaryExpr a C.BopLt b)  -> pathOf a == Just lp && pathOf b == Just rp
        Fix (BinaryExpr a C.BopGe b)  -> pathOf a == Just rp && pathOf b == Just lp
        Fix (BinaryExpr a C.BopGt b)  -> pathOf a == Just rp && pathOf b == Just lp
        _                             -> False

growsWhole :: Env -> Summaries -> Set.Set Text -> [Fn] -> Text -> Text -> Text -> CType -> Fn -> Node -> Bool
growsWhole env effects zeros fns holder arr cnt elemTy fn e = or
    [ or [ validWrite stmts (w + 1)
         | (w, Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)))) <- zip [0 ..] (take g stmts)
         , wholeRhs rhs
         , Just lp <- [pathOf lhs]
         , directSlot stmts w lp
         ]
      || or [ validWrite stmts (a + 1)
              && not (any hasJump (slice w a stmts))
              && not (any (touchesField env effects types countField) (slice w a stmts))
            | (w, Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)))) <- zip [0 ..] (take g stmts)
            , wholeRhs rhs
            , Just (Path tmp [ix]) <- [pathOf lhs]
            , Set.notMember tmp (fnChanged fn)
            , declCount (fnBody fn) tmp == 1
            , isCountIndex stmts w ix
            , (a, Fix (ExprStmt (Fix (AssignExpr alhs C.AopEq arhs)))) <- zip [w + 1 ..] (drop (w + 1) (take g stmts))
            , pathOf alhs == Just arrPath
            , pathOf arhs == Just (Path tmp [])
            ]
    | Fix (CompoundStmt stmts) <- subnodes (fnBody fn)
    , (g, Fix (ExprStmt e'@(Fix (UnaryExpr C.UopIncr x)))) <- zip [0 :: Int ..] stmts
    , e' == e
    , Just countPath@(Path h [Deref, Field _]) <- [pathOf x]
    , Set.notMember h (fnChanged fn)
    , let arrPath = Path h [Deref, Field arr]
          validWrite stmts' start =
              let after = take (g - start) (drop start stmts')
              in not (any hasJump after)
                 && not (any (touchesField env effects types countField) after)
                 && not (any (touchesField env effects types arrField) after)
          directSlot stmts' w = \case
              Path h' [Deref, Field a', ix] | h' == h, a' == arr -> isCountIndex stmts' w ix
              -- Also accept writing through an immutable single-declaration
              -- pointer initialized to @&h->arr[ix]@ earlier in the block.
              Path alias [Deref] -> or
                  [ not (any hasJump (slice d w stmts'))
                    && not (any (touchesField env effects types arrField) (slice d w stmts'))
                    && isCountIndex stmts' d ix
                  | Set.notMember alias (fnChanged fn)
                  , declCount (fnBody fn) alias == 1
                  , (d, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ alias') [])) (Just ini))) <- zip [0 ..] (take w stmts')
                  , alias' == alias
                  , Fix (UnaryExpr C.UopAddress target) <- [stripped ini]
                  , Just (Path h' [Deref, Field a', ix]) <- [pathOf target]
                  , h' == h, a' == arr
                  ]
              _ -> False
          isCountIndex stmts' atPos = \case
              IndexAt q    -> q == countPath
              Index k True -> or
                  [ not (any hasJump (slice d atPos stmts'))
                    && not (any (touchesField env effects types countField) (slice d atPos stmts'))
                  | (d, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ k') [])) (Just from))) <- zip [0 ..] (take atPos stmts')
                  , k' == k
                  , pathOf from == Just countPath
                  , Set.notMember k (fnChanged fn)
                  , declCount (fnBody fn) k == 1
                  ]
                  || lockstepFor stmts' atPos k
              _ -> False
          -- True when @k@ is the 0-based @++k@ loop index of a @for@ loop
          -- whose body is @stmts'@, with no @continue@/@goto@ and no other
          -- writes to @k@ or @countField@, entered while @h->cnt == 0@.
          lockstepFor stmts' atPos k =
              atPos < g
              && Map.notMember k (envGlobals env)
              && declCount (fnBody fn) k == 1
              && sameIntType k
              && not (any hasJump stmts')
              && not (any hasOuterContinue stmts')
              && not (any (modifiesVar k) stmts')
              && and [ idx == g || not (touchesField env effects types countField st) | (idx, st) <- zip [0 ..] stmts' ]
              && or
                  [ not (any hasJump (slice zi fi outer))
                    && not (any (touchesField env effects types countField) (slice zi fi outer))
                    && not (modifiesVar k condS)
                    && not (touchesFieldIn subnodes env effects types countField condS)
                    && zeroesCount (2 :: Int) types h zStmt
                  | Fix (CompoundStmt outer) <- subnodes (fnBody fn)
                  , (fi, Fix (ForStmt ini condS stepS (Fix (CompoundStmt bodyStmts)))) <- zip [0 :: Int ..] outer
                  , bodyStmts == stmts'
                  , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ k') [])) (Just initRhs)) <- [ini]
                  , k' == k
                  , zeroIn zeros initRhs
                  , incrementsVar k stepS
                  , (zi, zStmt) <- zip [0 ..] (take fi outer)
                  ]
    ]
  where
    types = fnTypes fn
    countField = (holder, cnt)
    arrField = (holder, arr)
    slice lo hi = take (hi - lo - 1) . drop (lo + 1)
    cntIntType = Map.lookup holder (envStructs env) >>= Map.lookup cnt >>= integerType env
    sameIntType k =
        let kIntType = Map.lookup k types >>= integerType env
        in isJust kIntType && kIntType == cntIntType
    unwrapExpr s = case s of
        Fix (ExprStmt inner) -> inner
        _                    -> s
    incrementsVar k s = case unwrapExpr s of
        Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ k')))) -> k' == k
        Fix (AssignExpr (Fix (VarExpr (L _ _ k'))) C.AopPlus (Fix (LiteralExpr C.Int (L _ _ "1")))) -> k' == k
        _ -> False
    modifiesVar k s = not $ null
        [ ()
        | Fix nd <- subnodes s
        , case nd of
            AssignExpr lhs _ _ -> pathOf lhs == Just (Path k [])
            UnaryExpr o u | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> pathOf u == Just (Path k [])
            _ -> False
        ]
    hasOuterContinue (Fix nd) = case nd of
        Continue      -> True
        ForStmt{}     -> False
        WhileStmt{}   -> False
        DoWhileStmt{} -> False
        _             -> any hasOuterContinue (toList nd)
    canExitEarly s = any (\case { Fix Return{} -> True; Fix Goto{} -> True; _ -> False }) (subnodes s)
    zeroesCount depth curTypes targetVar stmt = case unFix stmt of
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) ->
            zeroIn zeros rhs
            && pathOf lhs `elem` [Just (Path targetVar [Deref, Field cnt]), Just (Path targetVar [Deref])]
        ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ callee))) args))
            | depth > 0, Map.notMember callee curTypes ->
                case [ calleeFn | calleeFn <- fns, fnName calleeFn == callee ] of
                    [calleeFn] | Fix (CompoundStmt cstmts) <- fnBody calleeFn -> or
                        [ Set.notMember p (fnChanged calleeFn)
                          && not (any hasJump cstmts)
                          && not (any canExitEarly (take ci cstmts))
                          && not (any (touchesFieldIn subnodes env effects (fnTypes calleeFn) countField) (drop (ci + 1) cstmts))
                          && zeroesCount (depth - 1) (fnTypes calleeFn) p cs
                        | (k, p) <- zip [0 :: Int ..] (fnParams calleeFn)
                        , (pathOf =<< lookup k (zip [0 ..] args)) == Just (Path targetVar [])
                        , (ci, cs) <- zip [0 :: Int ..] cstmts
                        ]
                    _ -> False
        _ -> False
    wholeRhs rhs =
        zeroIn zeros rhs
        || (not (fromSameArray rhs)
            && maybe True ((== elemTy) . resolveType env) (typeOfExpr env types rhs))
    fromSameArray rhs = case pathOf rhs of
        Just (Path r steps) -> case reverse steps of
            ix : Field a' : pre | isIdx ix, a' == arr ->
                (Map.lookup r types >>= \t -> foldM (pathStep env) t (reverse pre) >>= structName env) == Just holder
            _ -> False
        Nothing -> False
    isIdx = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Return 'True' when executing @node@ always transfers control out of the
-- current statement sequence without falling through. @allowBreak@ and
-- @allowContinue@ control whether bare @break@ / @continue@ leave that
-- sequence (set to 'False' when descending into nested loops or @switch@
-- statements).
exitsAlways :: Bool -> Bool -> Node -> Bool
exitsAlways allowBreak allowContinue = go
  where
    go (Fix nd) = case nd of
        Return{}            -> True
        Goto{}              -> True
        Break               -> allowBreak
        Continue            -> allowContinue
        CompoundStmt ss     -> exitsBlock ss
        Group ss            -> exitsBlock ss
        Commented _ x       -> go x
        IfStmt _ t (Just e) -> go t && go e
        _                   -> False
    exitsBlock [] = False
    exitsBlock (s : rest)
        | go s      = not (any hasLabel rest)
        | otherwise = exitsBlock rest
    hasLabel s = any (\case { Fix Label{} -> True; _ -> False }) (subnodes s)

-- | Subnodes reachable on a path that can fall through out of the current
-- statement sequence. Skips @if@ branches that always exit the outer sequence;
-- inside nested loops and @switch@ statements, @break@ (and for loops,
-- @continue@) only transfers control locally, so those branches are not
-- skipped.
fallthroughNodes :: Node -> [Node]
fallthroughNodes = go True True
  where
    go allowBreak allowContinue s@(Fix nd) = s : case nd of
        IfStmt cond t mElse ->
            go allowBreak allowContinue cond
            ++ (if exitsAlways allowBreak allowContinue t then [] else go allowBreak allowContinue t)
            ++ maybe [] (\el -> if exitsAlways allowBreak allowContinue el then [] else go allowBreak allowContinue el) mElse
        ForStmt ini cond step body ->
            go allowBreak allowContinue ini
            ++ go allowBreak allowContinue cond
            ++ go allowBreak allowContinue step
            ++ go False False body
        WhileStmt cond body ->
            go allowBreak allowContinue cond
            ++ go False False body
        DoWhileStmt body cond ->
            go False False body
            ++ go allowBreak allowContinue cond
        SwitchStmt cond cases ->
            go allowBreak allowContinue cond
            ++ concatMap (go False allowContinue) cases
        _ -> concatMap (go allowBreak allowContinue) (toList nd)

hasJump :: Node -> Bool
hasJump s = not $ null
    [ ()
    | Fix n <- subnodes s
    , case n of
        Goto{}  -> True
        Label{} -> True
        _       -> False
    ]

touchesField :: Env -> Summaries -> Map Text CType -> (Text, Text) -> Node -> Bool
touchesField = touchesFieldIn fallthroughNodes

touchesFieldIn :: (Node -> [Node]) -> Env -> Summaries -> Map Text CType -> (Text, Text) -> Node -> Bool
touchesFieldIn nodesOf env effects types fld@(st, f) s = not $ null
    [ ()
    | Fix n <- nodesOf s
    , case n of
        AssignExpr lhs _ _                              -> fieldOf env types lhs == Just fld
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> fieldOf env types x == Just fld
        FunctionCall fn' args                           -> mayChange effects (callEffects effects types (const True) (const Nothing) fn' args) foot
        _                                               -> False
    ]
  where
    foot = footprint env (Map.insert "$h" (CType st 1 []) types) (const True) (Path "$h" [Deref, Field f])

writesPath :: Env -> Summaries -> Map Text CType -> Path -> Node -> Bool
writesPath = writesPathIn fallthroughNodes

writesPathIn :: (Node -> [Node]) -> Env -> Summaries -> Map Text CType -> Path -> Node -> Bool
writesPathIn nodesOf env effects types p s = case (pathSteps p, Map.lookup (pathRoot p) types) of
    ([], _) -> not $ null
        [ ()
        | Fix n <- nodesOf s
        , case n of
            AssignExpr lhs _ _                              -> pathOf lhs == Just p
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> pathOf x == Just p
            FunctionCall fn' args                           -> mayChange effects (callEffects effects types (const True) (const Nothing) fn' args) (footprint env types (const True) p)
            _                                               -> False
        ]
    (steps, Just ty) -> case reverse steps of
        Field f : pre -> case foldM (pathStep env) ty (reverse pre) >>= structName env of
            Just st -> touchesFieldIn nodesOf env effects types (st, f) s
            Nothing -> True
        _ -> True
    _ -> True

pathOf :: Node -> Maybe Path
pathOf = readPathOf . stripped

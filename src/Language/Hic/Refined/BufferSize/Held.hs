{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Lookup tables: structs with an integer array field whose numbers are
-- indices into a buffer of the struct that has the table. What functions
-- put in such an array, what they give back from it, and which tables
-- index which buffers, from how what they give back is used.
module Language.Hic.Refined.BufferSize.Held
    ( withHeld
    ) where

import           Data.Fix                            (Fix (..))
import           Data.List                           (nub)
import           Data.Map.Strict                     (Map)
import qualified Data.Map.Strict                     as Map
import           Data.Maybe                          (mapMaybe)
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import qualified Data.Text                           as T
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Hic.Refined.BufferSize.Env
import           Text.Read                           (readMaybe)

-- | A function definition: its name, parameters (name and type, by
-- position, and as written) and body.
data Defn = Defn Text [(Text, CType)] [C.Node (Lexeme Text)] (C.Node (Lexeme Text))

withHeld :: [C.Node (Lexeme Text)] -> Env -> Env
withHeld nodes env = env
    { envHeldPuts = puts
    , envHeldReturns = returns
    , envHeldIndexes = nub (concatMap (indexesIn env returns) defns)
    }
  where
    defns =
        [ Defn name (mapMaybe (declType env) params) params body
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- subnodes node
        ]
    -- Only of the arrays something gives back numbers from.
    arrays = Set.fromList (map hrArray (Map.elems returns))
    puts = settle (\known -> Map.fromList [ (name, m) | d@(Defn name _ _ _) <- defns, let m = putsOf env arrays known d, not (Map.null m) ])
    returns = settle (\known -> Map.fromList [ (name, r) | d@(Defn name _ _ _) <- defns, Just r <- [returnOf env known d] ])

-- | What's worked out from what's known of the functions called, from
-- nothing until it stops changing: a call of one not known (in a cycle,
-- or after so many rounds) is of one that may do anything.
settle :: (Eq k, Eq v) => (Map k v -> Map k v) -> Map k v
settle f = go (8 :: Int) Map.empty
  where
    go n known
        | n <= 0 || known' == known = known
        | otherwise = go (n - 1) known'
      where
        known' = f known

-- | The integer array fields of the struct a type points to.
arraysOf :: Env -> CType -> [Text]
arraysOf env t0 =
    let t = resolveType env t0
    in if ctPointers t /= 1 || not (null (ctDims t)) then [] else
        [ f
        | (f, ft0) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env))
        , let ft = resolveType env ft0
        , case ctDims ft of
            _ : ds -> isIntegerType env ft { ctDims = ds }
            []     -> ctPointers ft == 1 && isIntegerType env ft { ctPointers = 0 }
        ]

-- | Of each parameter pointing to a struct and each of its integer array
-- fields, the parameters whose numbers the function may put there, where
-- that's all it may put: copies of what's there are fine, and so is a
-- buffer replaced by one allocated from it (which keeps what it had), or
-- given up (given to a call and replaced right after). What's in a new
-- buffer is taken to be written before it's read.
putsOf :: Env -> Set.Set Text -> Map Text (Map (Int, Text) [Int]) -> Defn -> Map (Int, Text) [Int]
putsOf env arrays known (Defn _ params _ body) = Map.fromList
    [ ((k, e), ps)
    | (k, (p, t)) <- zip [0 ..] params
    , e <- arraysOf env t
    , Set.member e arrays
    , Just ps <- [nub <$> walk p e body]
    ]
  where
    paramIndex v = lookup v (zip (map fst params) [0 ..])
    -- Calls whose statement is followed by one replacing the array.
    givenUp p e = Set.fromList
        [ c
        | Fix (CompoundStmt ss) <- subnodes body
        , (Fix (ExprStmt c@(Fix FunctionCall{})), Fix (ExprStmt (Fix (AssignExpr l C.AopEq _)))) <- zip ss (drop 1 ss)
        , isArray p e l
        ]
    walk p e node = go node
      where
        dropped = givenUp p e
        go n@(Fix x) = case x of
            ParenExpr y -> go y
            AssignExpr l op r
                -- A new buffer.
                | isArray p e l, op == C.AopEq, newBuffer r -> go r
                | isArray p e l -> Nothing
                | Just _ <- elementOf p e l -> case (op, unwrap r) of
                    (C.AopEq, Fix (VarExpr (L _ _ v))) | Just j <- paramIndex v -> Just [j]
                    (C.AopEq, r') | Just _ <- elementOf p e r' -> go r
                    _ -> Nothing
                | mentions l -> Nothing
            UnaryExpr o y
                | o `elem` [C.UopIncr, C.UopDecr], mentions y -> Nothing
                | o == C.UopAddress, mentions y || isParam y -> Nothing
            FunctionCall f args -> concat <$> traverse (arg f n args) (zip [0 ..] args)
            VarExpr (L _ _ v) | v == p -> Nothing
            PointerAccess (Fix (VarExpr (L _ _ v))) _ | v == p -> if isArray p e n then Nothing else Just []
            ArrayAccess a i | isArray p e a -> go i
            BinaryExpr a o b | o `elem` [C.BopEq, C.BopNe], any (\y -> isParam y || isArray p e y) [a, b] -> concat <$> traverse go [ y | y <- [a, b], not (isParam y || isArray p e y) ]
            UnaryExpr C.UopNot y | isParam y || isArray p e y -> Just []
            _ -> concat <$> traverse go (toListF x)
          where
            isParam y = case unwrap y of
                Fix (VarExpr (L _ _ v)) -> v == p
                _                       -> False
            newBuffer y = case unwrap y of
                Fix (VarExpr (L _ _ v)) -> v /= p && Map.notMember v (Map.fromList params)
                Fix FunctionCall{}      -> True
                y'                      -> isNullptr y'
            mentions y = any (isArray p e) (subnodes y)
        arg f call args (i, a)
            -- The struct itself, to a function known to put only what it's
            -- given for some of its parameters: what this one gives for them.
            | isParam' a = case f of
                Fix (VarExpr (L _ _ g)) | Just ps <- Map.lookup g known >>= Map.lookup (i, e) ->
                    traverse (\j -> case unwrap <$> lookup j (zip [0 ..] args) of
                                        Just (Fix (VarExpr (L _ _ v))) -> paramIndex v
                                        _                              -> Nothing) ps
                _ -> Nothing
            | readsOnly a = walk p e a
            | otherwise = case f of
                Fix (VarExpr (L _ _ g))
                    -- Copies within the array, or out of it.
                    | g `elem` ["memmove", "memcpy"] -> case args of
                        [_, src, n] | i == 0 -> if any (isArray p e) (subnodes src) then walk p e n else Nothing
                                      | otherwise -> walk p e n
                        _ -> Nothing
                    | isArray p e a, Map.member g (envAllocSizes env) -> Just []
                _ | isArray p e a, Set.member call dropped -> Just []
                _ -> Nothing
          where
            isParam' y = case unwrap y of
                Fix (VarExpr (L _ _ v)) -> v == p
                _                       -> False
            -- Only elements' numbers, not where they are.
            readsOnly y =
                length (filter (isArray p e) (subnodes y)) == length [ () | Fix (ArrayAccess b _) <- subnodes y, isArray p e b ]
                && null [ () | Fix (UnaryExpr C.UopAddress z) <- subnodes y, any (isArray p e) (subnodes z) ]

-- | Whether an expression is the array field through a parameter: @p->e@.
isArray :: Text -> Text -> C.Node (Lexeme Text) -> Bool
isArray p e n = case unwrap n of
    Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ f)) -> v == p && f == e
    _                                                       -> False

-- | An element of the array field through a parameter, @p->e[i]@: its index.
elementOf :: Text -> Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text))
elementOf p e n = case unwrap n of
    Fix (ArrayAccess a i) | isArray p e a -> Just i
    _                                     -> Nothing

unwrap :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unwrap (Fix (ParenExpr x))  = unwrap x
unwrap (Fix (CastExpr _ x)) = unwrap x
unwrap x                    = x

toListF :: NodeF a b -> [b]
toListF = foldr (:) []

-- | A function every return of which is a number below 0 or an element of
-- an integer array field of a struct a parameter leads to: directly, or
-- what a function like it gives for that struct.
returnOf :: Env -> Map Text HeldReturn -> Defn -> Maybe HeldReturn
returnOf env known (Defn _ params _ body) = do
    sides <- traverse side [ e | Fix (Return (Just e)) <- subnodes body ]
    (k, fs, e) <- case nub (concatMap snd sides) of
        [h] -> Just h
        _   -> Nothing
    return (HeldReturn k fs e (nub (concatMap fst sides)))
  where
    paramIndex v = lookup v (zip (map fst params) [0 ..])
    -- The numbers below 0 a return may be, and where it may be from.
    side r = case unwrap r of
        Fix (UnaryExpr C.UopMinus (Fix (LiteralExpr C.Int (L _ _ n)))) | Just c <- readMaybe (T.unpack n), c > 0 -> Just ([negate c], [])
        Fix (ArrayAccess (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ e))) _)
            | Just k <- paramIndex v
            , Just (_, t) <- lookup k (zip [0 ..] params)
            , e `elem` arraysOf env t -> Just ([], [(k, [], e)])
        -- What a function like it gives back, which may be its numbers
        -- below 0 too.
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) | Just (HeldReturn k' fs' e none) <- Map.lookup g known -> do
            a <- lookup k' (zip [0 ..] args)
            (k, fs) <- case unwrap a of
                Fix (VarExpr (L _ _ v)) -> (\k -> (k, fs')) <$> paramIndex v
                Fix (UnaryExpr C.UopAddress (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ f)))) -> (\k -> (k, f : fs')) <$> paramIndex v
                _ -> Nothing
            Just (none, [(k, fs, e)])
        _ -> Nothing

-- | The lookup tables whose numbers a function uses as indices into a
-- buffer of the same struct: @v = find(&s->table, ...)@ then @s->buf[v]@.
indexesIn :: Env -> Map Text HeldReturn -> Defn -> [HeldIndex]
indexesIn env returns (Defn _ _ params body) =
    [ HeldIndex st f e x (fpLength pr)
    | (v, Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- bound
    , Just (HeldReturn k fs e _) <- [Map.lookup g returns]
    , Just a <- [lookup k (zip [0 ..] args)]
    , Just (s, f) <- [case (fs, unwrap a) of
                         ([], Fix (UnaryExpr C.UopAddress (Fix (PointerAccess (Fix (VarExpr (L _ _ s))) (L _ _ f))))) -> Just (s, f)
                         ([f], Fix (VarExpr (L _ _ s))) -> Just (s, f)
                         _ -> Nothing]
    , Just t <- [resolveType env <$> Map.lookup s types]
    , ctPointers t == 1
    , let st = ctName t
    , Fix (ArrayAccess (Fix (PointerAccess (Fix (VarExpr (L _ _ s'))) (L _ _ x))) i) <- subnodes body
    , s' == s
    , case unwrap i of
        Fix (VarExpr (L _ _ v')) -> v' == v
        _                        -> False
    , pr <- Map.findWithDefault [] st (envPairs env)
    , fpBuffer pr == x
    ]
  where
    types = typesIn env params body
    bound =
        [ (v, unwrap c) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just c)) <- subnodes body ]
        ++ [ (v, unwrap c) | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq c) <- subnodes body ]

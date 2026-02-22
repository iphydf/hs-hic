{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Lookup-table index analysis. Tracks structs with integer array fields
-- storing indices into an enclosing struct buffer, and computes functions that
-- insert parameter values, functions that return stored values, and tables
-- that index buffers.
module Language.Hic.Refined.BufferSize.Held
    ( withHeld
    , keepsIndex
    ) where

import           Control.Monad                            (guard)
import           Control.Parallel.Strategies              (parMap, rseq)
import           Data.Fix                                 (Fix (..))
import           Data.List                                (nub)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (parseInteger)
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..), within)
import           Language.Hic.Refined.BufferSize.Paths    (readPathOf)

-- | Parsed function definition: name, return type, typed parameters (in
-- positional order), raw parameter AST nodes, and body.
data Defn = Defn Text CType [(Text, CType)] [C.Node (Lexeme Text)] (C.Node (Lexeme Text))

withHeld :: [C.Node (Lexeme Text)] -> Env -> Env
withHeld nodes env = env
    { envHeldPuts = puts
    , envHeldReturns = returns
    , envHeldIndexes = nub (concat (parMap rseq (\chunk -> let xs = concatMap (indexesIn env returns) chunk in length xs `seq` xs) defnChunks))
    }
  where
    defns =
        [ Defn name (typeOfDecl ret) (mapMaybe (declType env) params) params body
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype ret (L _ _ name) params)) body) <- functionDefns node
        ]
    defnChunks = chunksOf 32 defns
    chunksOf _ [] = []
    chunksOf k xs = let (h, t) = splitAt k xs in h : chunksOf k t
    -- Restrict insertion tracking to array fields returned by some function.
    arrays = Set.fromList (map hrArray (Map.elems returns))
    -- Preserve right-biased 'Map.fromList' precedence across chunks via
    -- 'reverse' (since 'Map.unions' is left-biased).
    puts = settle (\known -> Map.unions . reverse $ parMap rseq (\chunk ->
        Map.fromList [ (name, p) | d@(Defn name _ _ _ _) <- chunk, let p = putsOf env arrays known d, not (Map.null p) ]) defnChunks)
    returns = settle (\known -> Map.unions . reverse $ parMap rseq (\chunk ->
        Map.fromList [ (name, r) | d@(Defn name _ _ _ _) <- chunk, Just r <- [returnOf env known d] ]) defnChunks)

-- | Iterate up to 8 rounds from an empty map until it stops changing. Anything
-- still missing (from a recursion cycle or hitting the limit) is treated as
-- unknown.
settle :: (Eq k, Eq v) => (Map k v -> Map k v) -> Map k v
settle f = go (8 :: Int) Map.empty
  where
    go n known
        | n <= 0 || known' == known = known
        | otherwise = go (n - 1) known'
      where
        known' = f known

-- | Names of integer array (or integer pointer) fields in the struct pointed
-- to by a single-indirection pointer type.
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

-- | Type of the elements of an integer array field in the struct pointed to by
-- a type.
elementType :: Env -> CType -> Text -> Maybe IntType
elementType env t0 f = do
    ft <- resolveType env <$> (Map.lookup (ctName (resolveType env t0)) (envStructs env) >>= Map.lookup f)
    integerType env (case ctDims ft of
        _ : ds -> ft { ctDims = ds }
        []     -> ft { ctPointers = 0 })

-- | Check whether an index in an integer of the first type stays the same in all
-- the others, one after the other. The same has to be true for the negative
-- results that mean there's no index.
keepsIndex :: [Integer] -> Maybe IntType -> [Maybe IntType] -> Bool
keepsIndex none from ts = and (zipWith kept (from : ts) ts)
  where
    kept (Just a) (Just b) = Range (Just (minimum (0 : none))) (rHigh (itCanHold a)) `within` itHolds b || a == b && itSigned b
    kept _ _               = False

-- | For a struct-pointer parameter @k@ and tracked integer array field @e@,
-- find parameter indices that the function may store into @p->e@. Return an
-- entry only if nothing else can write there; copying existing elements,
-- reallocating, freeing right before replacement, and assigning a new buffer
-- are allowed.
putsOf :: Env -> Set.Set Text -> Map Text (Map (Int, Text) [Int]) -> Defn -> Map (Int, Text) [Int]
putsOf env arrays known (Defn _ _ params _ body) = Map.fromList
    [ ((k, e), ps)
    | (k, (p, t)) <- zip [0 ..] params
    , Set.notMember p changed
    , Map.notMember p decls
    , e <- arraysOf env t
    , Set.member e arrays
    , Just ps <- [nub <$> walk p e body]
    ]
  where
    bodyNodes = subnodes body
    changed = Set.fromList $
        [ v | Fix (AssignExpr lhs _ _) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- [stripped lhs] ]
        ++ [ v | Fix (UnaryExpr o x) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
    decls = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- bodyNodes ]
    localNames = Set.fromList [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- bodyNodes ]
    initsOf = Map.fromListWith (++) [ (v, [ini]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just ini)) <- bodyNodes ]
    paramIndex v
        | Set.notMember v changed, Map.notMember v decls = lookup v (zip (map fst params) [0 ..])
        | otherwise = Nothing
    paramType' v = lookup v params >>= integerType env
    castsOf = map (integerType env) . castTypes
    -- Find calls followed immediately in the block by an assignment to @p->e@.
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
                | isArray p e l, op == C.AopEq, newBuffer l r -> go r
                | isArray p e l -> Nothing
                | Just _ <- elementOf p e l -> case (op, unwrap r) of
                    (C.AopEq, Fix (VarExpr (L _ _ v)))
                        | Just j <- paramIndex v
                        , keepsIndex [] (paramType' v) (castsOf r ++ [lookup p params >>= \t -> elementType env t e]) -> Just [j]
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
            newBuffer l y = isNullptr y' || isFreshAlloc env y' || isReallocTo l y' || case y' of
                Fix (VarExpr (L _ _ v))
                    | v /= p, Set.member v localNames, Set.notMember v changed
                    , Map.lookup v decls == Just 1, Just [ini] <- Map.lookup v initsOf ->
                        isNullptr (stripped ini) || isFreshAlloc env ini || isReallocTo l ini
                _ -> False
              where
                y' = stripped y
            isReallocTo l e' = maybe False (\ap -> isReallocOf env ap e') (readPathOf (stripped l))
            mentions y = any (isArray p e) (subnodes y)
        arg f call args (i, a)
            -- When passing the struct to a callee with a summary for @(i, e)@,
            -- map callee parameter positions back to caller parameters.
            | isParam' a = case f of
                Fix (VarExpr (L _ _ g)) | Just ps <- Map.lookup g known >>= Map.lookup (i, e) ->
                    traverse (\j -> do
                        x <- lookup j (zip [0 ..] args)
                        Fix (VarExpr (L _ _ v)) <- Just (unwrap x)
                        guard (keepsIndex [] (paramType' v) (castsOf x ++ [givenType g j]))
                        paramIndex v) ps
                _ -> Nothing
            | readsOnly a = walk p e a
            | otherwise = case f of
                Fix (VarExpr (L _ _ g))
                    -- Allow @memcpy@/@memmove@ within @p->e@ or out of it.
                    | g `elem` ["memmove", "memcpy"] -> case args of
                        [_, src, n] | i == 0 -> if withinArray src then walk p e n else Nothing
                                      | otherwise -> walk p e n
                        _ -> Nothing
                    | isArray p e a, Map.member g (envAllocSizes env) -> Just []
                _ | isArray p e a, Set.member call dropped -> Just []
                _ -> Nothing
          where
            givenType g j = do
                sig <- Map.lookup g (envFunctions env)
                Just param <- lookup j (zip [0 ..] (sigParams sig))
                integerType env (paramType param)
            isParam' y = case unwrap y of
                Fix (VarExpr (L _ _ v)) -> v == p
                _                       -> False
            withinArray x = case stripped x of
                y | isArray p e y -> True
                Fix (UnaryExpr C.UopAddress y) | Just _ <- elementOf p e y -> True
                Fix (BinaryExpr lhs' C.BopPlus _) -> withinArray lhs'
                Fix (BinaryExpr lhs' C.BopMinus _) -> withinArray lhs'
                _ -> False
            -- True if @p->e@ appears only in element reads and never in an
            -- address-of expression.
            readsOnly y =
                length (filter (isArray p e) (subnodes y)) == length [ () | Fix (ArrayAccess b _) <- subnodes y, isArray p e b ]
                && null [ () | Fix (UnaryExpr C.UopAddress z) <- subnodes y, any (isArray p e) (subnodes z) ]

-- | Return 'True' if an expression (unwrapped) is the field access @p->e@.
isArray :: Text -> Text -> C.Node (Lexeme Text) -> Bool
isArray p e n = case unwrap n of
    Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ f)) -> v == p && f == e
    _                                                       -> False

-- | Match an indexed element @p->e[i]@ and return the index expression @i@.
elementOf :: Text -> Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text))
elementOf p e n = case unwrap n of
    Fix (ArrayAccess a i) | isArray p e a -> Just i
    _                                     -> Nothing

unwrap :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unwrap (Fix (ParenExpr x))  = unwrap x
unwrap (Fix (CastExpr _ x)) = unwrap x
unwrap x                    = x

-- | Get the types that an expression is cast to, innermost first.
castTypes :: C.Node (Lexeme Text) -> [CType]
castTypes (Fix (ParenExpr x))   = castTypes x
castTypes (Fix (CastExpr ty x)) = castTypes x ++ [typeOfDecl ty]
castTypes _                     = []

toListF :: NodeF a b -> [b]
toListF = foldr (:) []

-- | Summarise a function if every return value is either a negative integer
-- literal or an element of one specific integer array field reached from a
-- parameter (directly via @p->e[i]@ or by forwarding a call to another
-- summarised function). The return type has to hold all of them.
returnOf :: Env -> Map Text HeldReturn -> Defn -> Maybe HeldReturn
returnOf env known (Defn _ ret params _ body) = do
    sides <- traverse side [ e | Fix (Return (Just e)) <- subnodes body ]
    guard (and [ keepsIndex (concatMap fst sides) t (map (integerType env) (castTypes e) ++ [integerType env ret])
               | Fix (Return (Just e)) <- subnodes body, Just t <- [from (unwrap e)] ])
    (k, fs, e) <- case nub (concatMap snd sides) of
        [h] -> Just h
        _   -> Nothing
    return (HeldReturn k fs e (nub (concatMap fst sides)))
  where
    bodyNodes = subnodes body
    changed = Set.fromList $
        [ v | Fix (AssignExpr lhs _ _) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- [stripped lhs] ]
        ++ [ v | Fix (UnaryExpr o x) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
    decls = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- bodyNodes ]
    paramIndex v
        | Set.notMember v changed, Map.notMember v decls = lookup v (zip (map fst params) [0 ..])
        | otherwise = Nothing
    -- Get the type of what a return expression reads.
    from r = case r of
        Fix (ArrayAccess (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ e))) _) -> Just (lookup v params >>= \t -> elementType env t e)
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) -> Just (Map.lookup g (envFunctions env) >>= integerType env . sigReturn)
        _ -> Nothing
    -- Classify a return expression into negative sentinels and array sources.
    side r = case unwrap r of
        Fix (UnaryExpr C.UopMinus (Fix (LiteralExpr C.Int (L _ _ n)))) | Just c <- parseInteger n, c > 0 -> Just ([negate c], [])
        Fix (ArrayAccess (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ e))) _)
            | Just k <- paramIndex v
            , Just (_, t) <- lookup k (zip [0 ..] params)
            , e `elem` arraysOf env t -> Just ([], [(k, [], e)])
        -- Forwarded call to a summarised function, inheriting its sentinels.
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) | Just (HeldReturn k' fs' e none) <- Map.lookup g known -> do
            a <- lookup k' (zip [0 ..] args)
            (k, fs) <- case unwrap a of
                Fix (VarExpr (L _ _ v)) -> (\k -> (k, fs')) <$> paramIndex v
                Fix (UnaryExpr C.UopAddress (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L _ _ f)))) -> (\k -> (k, f : fs')) <$> paramIndex v
                _ -> Nothing
            Just (none, [(k, fs, e)])
        _ -> Nothing

-- | Find lookup-table fields that return indices into a paired buffer in the
-- same struct (e.g. @v = find(&s->table, ...)@ or @v = find(s, ...)@ followed
-- by @s->buf[v]@).
indexesIn :: Env -> Map Text HeldReturn -> Defn -> [HeldIndex]
indexesIn env returns (Defn _ _ _ params body) =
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

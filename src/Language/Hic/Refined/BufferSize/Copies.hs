{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Specialise functions for each constant function table (or direct function
-- pointer argument) passed to them. In each specialised copy, indirect calls
-- through the table become direct calls to the concrete handler, and @void *@
-- parameters or locals that only existed for type erasure are narrowed to the
-- concrete types the table's handlers use. Checking each copy as if written
-- directly for that table lets handler requirements propagate to callers.
module Language.Hic.Refined.BufferSize.Copies
    ( copiesPerTable
    ) where

import           Control.Monad                       (guard)
import           Data.Bifunctor                      (first)
import           Data.Fix                            (Fix (..), foldFix, unFix)
import           Data.List                           (nub)
import           Data.Map.Strict                     (Map)
import qualified Data.Map.Strict                     as Map
import           Data.Maybe                          (fromMaybe, listToMaybe,
                                                      mapMaybe)
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import qualified Data.Text                           as T
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Hic.Core.AstUtils          (getParamName, unwrapParam)
import           Language.Hic.Refined.BufferSize.Env (subnodes)

type Node = C.Node (Lexeme Text)

-- | Map from struct field name to handler function name (or @""@ for a single
-- function passed directly by name).
type Table = Map Text Text

-- | Specialise the program for eligible function 'Table' values. Insert copies
-- beside the original function, rewrite calls to invoke the copy without the
-- table argument, remove the table definition, retype handlers to concrete
-- pointer types, and remove unreferenced @static@ originals. Leave tables
-- unchanged if uses are untraceable or calls pass multiple tables.
copiesPerTable :: [(FilePath, [Node])] -> [(FilePath, [Node])]
copiesPerTable files
    | Map.null copies = files
    | otherwise = [ (file, map (foldFix dropped) ns) | (file, ns) <- copied ]
  where
    namedByOrig = Map.fromListWith (++) [ (T.takeWhile (/= '@') k, [d]) | (k, d) <- Map.toList named ]
    copied =
        [ (file, map rewrite (ns ++ concatMap (\g -> Map.findWithDefault [] g namedByOrig) (definedIn ns)))
        | (file, ns) <- files ]
    -- Drop static originals once they are no longer reachable from anywhere
    -- outside other unreferenced originals; their specialised copies are
    -- checked instead.
    after = concatMap subnodes (concatMap snd copied)
    copiedFrom = Map.fromList
        [ (g, [ v | Fix (VarExpr (L _ _ v)) <- subnodes d ])
        | d@(Fix (FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ g) _)) _)) <- after
        , Map.member g namedByOrig ]
    named' = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarExpr (L _ _ v)) <- after ]
    inCopied = Map.fromListWith (+) [ (v, 1 :: Int) | vs <- Map.elems copiedFrom, v <- vs ]
    called = go (Map.keysSet (Map.filterWithKey (\v n -> n > Map.findWithDefault 0 v inCopied) named'))
      where
        go live =
            let live' = live <> Set.fromList (concat (Map.elems (Map.restrictKeys copiedFrom live)))
            in if live' == live then live else go live'
    dropped = \case
        FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ g) _)) _
            | Map.member g copiedFrom, Set.notMember g called -> Fix (Group [])
        n -> Fix n
    nodes = concatMap subnodes (concatMap snd files)
    defs = Map.fromList [ (name, d) | d <- nodes, Just name <- [defnName d] ]
    structs = Map.fromList (concatMap structFields nodes)
    -- Treat a uniquely defined function passed by name as a single-entry table
    -- keyed by @""@, excluding names shadowed by any variable declaration.
    declared = Set.fromList [ v | Fix (VarDecl _ (L _ _ v) _) <- nodes ]
    defined = Map.fromListWith (+) [ (name, 1 :: Int) | d <- nodes, Just name <- [defnName d] ]
    alone = Set.fromList
        [ v
        | Fix (FunctionCall (Fix (VarExpr _)) args) <- nodes
        , Fix (VarExpr (L _ _ v)) <- args
        , Map.lookup v defined == Just 1
        , Set.notMember v declared ]
    tables = Map.fromList (mapMaybe (tableOf defs structs) nodes) <> Map.fromSet (Map.singleton "") alone
    -- Total identifier occurrences and call sites (callee, argument index)
    -- where a table address or standalone function is passed.
    uses = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarExpr (L _ _ v)) <- nodes ]
    given = Map.fromListWith (++)
        [ (v, [(f, i)])
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- nodes
        , (i, arg) <- zip [0 ..] args
        , Just v <- [tableArg (`Set.member` alone) arg] ]
    protos = Map.fromList [ (name, params) | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ name) params))) <- nodes ]
    found = Map.mapMaybeWithKey (copiesFor defs protos uses given) tables
    -- Exclude tables that appear together as arguments in the same call, since
    -- we only specialise for one table at a time.
    together = Set.fromList $ concat
        [ cs
        | Fix (FunctionCall _ args) <- nodes
        , let cs = [ c | Just c <- map (tableArg (`Set.member` alone)) args, Map.member c found ]
        , length cs > 1 ]
    copies = Map.withoutKeys found together
    named = Map.unions (map fst (Map.elems copies))
    handlers = Set.unions (map snd (Map.elems copies))
    definedIn ns = [ g | n <- concatMap subnodes ns, Just g <- [defnName n] ]
    -- Remove specialised table definitions, redirect calls to the specialised
    -- copy (dropping the table argument), and retype table handlers.
    rewrite = foldFix $ \case
        ConstDefn _ _ (L _ _ name) _ | Map.member name copies -> Fix (Group [])
        FunctionCall (Fix (VarExpr (L p k g))) args
            | (c, i) : _ <- [ (c, i) | (i, arg) <- zip [0 ..] args, Just c <- [tableArg (`Set.member` alone) arg], Map.member c copies ] ->
                let target = if Map.member (copyName True c i g) named then copyName True c i g else copyName False c i g
                in Fix (FunctionCall (Fix (VarExpr (L p k target))) (dropAt i args))
        n | Just f <- defnName (Fix n), Set.member f handlers -> retypedHandler (Fix n)
          | otherwise -> Fix n

-- | Extract the table name from a call argument: either @&c@ or a bare
-- function name @c@ accepted by the @alone@ predicate.
tableArg :: (Text -> Bool) -> Node -> Maybe Text
tableArg alone = \case
    Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ c)))) -> Just c
    Fix (VarExpr (L _ _ c)) | alone c                      -> Just c
    _                                                      -> Nothing

defnName :: Node -> Maybe Text
defnName (Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _)) = Just name
defnName _ = Nothing

-- | Ordered field names for a struct, keyed by its struct tag or typedef name.
structFields :: Node -> [(Text, [Text])]
structFields (Fix node) = case node of
    Typedef (Fix (Struct _ members)) (L _ _ name) _ -> [(name, fields members)]
    Struct (L _ _ tag) members                      -> [(tag, fields members)]
    _                                               -> []
  where
    fields members = [ f | Fix (MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _) <- members ]

-- | Match a @static@ @const@ struct initialiser with all fields in @defs@ and
-- return @(tableName, fieldToFunc)@.
tableOf :: Map Text Node -> Map Text [Text] -> Node -> Maybe (Text, Table)
tableOf defs structs (Fix (ConstDefn C.Static ty (L _ _ c) (Fix (InitialiserList es)))) = do
    fields <- typeName ty >>= (`Map.lookup` structs)
    fns <- traverse (\case
                        Fix (VarExpr (L _ _ f)) | Map.member f defs -> Just f
                        _ -> Nothing) es
    guard (length fns == length fields && not (null fns))
    return (c, Map.fromList (zip fields fns))
tableOf _ _ _ = Nothing

-- | Extract the type name from a @TyStruct@ or @TyUserDefined@, stripping
-- @const@ qualifiers.
typeName :: Node -> Maybe Text
typeName (Fix node) = case node of
    TyConst t                  -> typeName t
    TyUserDefined (L _ _ name) -> Just name
    TyStruct (L _ _ name)      -> Just name
    _                          -> Nothing

-- | Build specialised copies (keyed by copy name) and the set of retyped
-- handler names for one table. Returns 'Nothing' if any use of the table
-- cannot be tracked, if a carrier uses the table parameter in any way other
-- than calling through it or forwarding it, or if a struct-table handler is
-- referenced outside the table.
copiesFor :: Map Text Node -> Map Text [Node] -> Map Text Int -> Map Text [(Text, Int)] -> Text -> Table -> Maybe (Map Text Node, Set.Set Text)
copiesFor defs protos uses given c table = do
    entries <- Map.lookup c given
    -- Every reference to @c@ must be a tracked call argument.
    guard (Map.lookup c uses == Just (length entries))
    carriers <- carried defs (Set.fromList entries)
    -- For struct tables, each handler must only be referenced in the table
    -- initialiser (standalone functions are already checked above).
    guard (Map.member c defs || and [ Map.lookup f uses == Just 1 | f <- nub (Map.elems table) ])
    let handlers = Map.fromList [ (f, retypedHandler d) | f <- nub (Map.elems table), Just d <- [Map.lookup f defs] ]
        multiParam = Set.fromList [ g | (g, i) <- Set.toList carriers, any (\(g', j) -> g' == g && j /= i) (Set.toList carriers) ]
        nameOf g i = copyName (Set.member g multiParam) c i g
        named = retypeCopies (Map.map signature handlers) $ Map.fromList
            [ (nameOf g i, copyOf nameOf table carriers i (annotated d))
            | (g, i) <- Set.toList carriers, Just d <- [Map.lookup g defs] ]
    return (named, Map.keysSet handlers)
  where
    -- Adopt parameter declarations from a matching prototype so annotations
    -- (e.g. nullability) omitted from the definition are preserved.
    annotated d@(Fix (FunctionDefn s (Fix (FunctionPrototype ret n@(L _ _ name) params)) body)) = case Map.lookup name protos of
        Just ps | map getParamName ps == map getParamName params -> Fix (FunctionDefn s (Fix (FunctionPrototype ret n ps)) body)
        _ -> d
    annotated d = d

copyName :: Bool -> Text -> Int -> Text -> Text
copyName multi c i g
    | multi     = g <> "@" <> c <> "@" <> T.pack (show i)
    | otherwise = g <> "@" <> c

dropAt :: Int -> [a] -> [a]
dropAt i xs = take i xs ++ drop (i + 1) xs

-- | Transitively collect all @(function, paramIndex)@ pairs that receive the
-- table, starting from direct call sites. Returns 'Nothing' if any callee is
-- undefined or uses the table parameter for anything other than calling
-- through it or passing it to another defined function.
carried :: Map Text Node -> Set.Set (Text, Int) -> Maybe (Set.Set (Text, Int))
carried defs = go Set.empty . Set.toList
  where
    go seen [] = Just seen
    go seen ((g, i) : rest)
        | Set.member (g, i) seen = go seen rest
        | otherwise = do
            Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- Map.lookup g defs
            p <- getParamName =<< listToMaybe (drop i params)
            next <- passedOn p body
            go (Set.insert (g, i) seen) (rest ++ next)
    -- Verify every occurrence of @p@ is a call through @p@ or a forwarded arg.
    passedOn p body =
        let throughs = length [ () | Fix (FunctionCall f _) <- subnodes body, Just v <- [calledThrough f], v == p ]
            passes = [ (h, j) | Fix (FunctionCall (Fix (VarExpr (L _ _ h))) args) <- subnodes body, Map.member h defs
                              , (j, Fix (VarExpr (L _ _ v))) <- zip [0 ..] args, v == p ]
            all' = length [ () | Fix (VarExpr (L _ _ v)) <- subnodes body, v == p ]
        in if throughs + length passes == all' then Just passes else Nothing

-- | Extract the base variable of an indirect callee: @v@ from @v->field@
-- (function table call) or bare @v@ (function pointer parameter call).
calledThrough :: Node -> Maybe Text
calledThrough = \case
    Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _) -> Just v
    Fix (VarExpr (L _ _ v))                         -> Just v
    _                                               -> Nothing

-- | Create a @static@ specialised copy of a carrier function for table @c@:
-- rename it with 'copyName', drop parameter @i@, replace calls through the
-- table parameter with direct calls to the table's handlers, and redirect
-- forwarded calls to the corresponding specialised copies.
copyOf :: (Text -> Int -> Text) -> Table -> Set.Set (Text, Int) -> Int -> Node -> Node
copyOf nameOf table carriers i (Fix (FunctionDefn _ (Fix (FunctionPrototype ret (L p k g) params)) body)) =
    Fix (FunctionDefn C.Static (Fix (FunctionPrototype ret (L p k (nameOf g i)) (dropAt i params))) (foldFix call body))
  where
    tableParam = listToMaybe (drop i params) >>= getParamName
    call = \case
        FunctionCall (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L q kk field))) args
            | Just v == tableParam, Just f <- Map.lookup field table -> Fix (FunctionCall (Fix (VarExpr (L q kk f))) args)
        FunctionCall (Fix (VarExpr (L q kk v))) args
            | Just v == tableParam, Just f <- Map.lookup "" table -> Fix (FunctionCall (Fix (VarExpr (L q kk f))) args)
        FunctionCall (Fix (VarExpr (L q kk h))) args
            | (j : _) <- [ j | (h', j) <- Set.toList carriers, h' == h, Just (Fix (VarExpr (L _ _ v))) <- [listToMaybe (drop j args)], Just v == tableParam ] ->
                Fix (FunctionCall (Fix (VarExpr (L q kk (nameOf h j)))) (dropAt j args))
        n -> Fix n
copyOf _ _ _ _ n = n

-- | Return 'True' if a type is a single-level pointer to @void@, ignoring
-- qualifiers.
voidPointer :: Node -> Bool
voidPointer (Fix node) = case node of
    TyPointer t  -> isQualVoid t
    TyConst t    -> voidPointer t
    TyNonnull t  -> voidPointer t
    TyNullable t -> voidPointer t
    _            -> False
  where
    isQualVoid (Fix n) = case n of
        TyStd (L _ _ "void") -> True
        TyConst t            -> isQualVoid t
        TyNonnull t          -> isQualVoid t
        TyNullable t         -> isQualVoid t
        _                    -> False

-- | Pointee type of a pointer, stripping outer qualifiers and inner @const@.
pointee :: Node -> Maybe Node
pointee (Fix node) = case node of
    TyPointer t  -> Just (base t)
    TyConst t    -> pointee t
    TyNonnull t  -> pointee t
    TyNullable t -> pointee t
    _            -> Nothing
  where
    base (Fix (TyConst t)) = base t
    base t                 = t

isVoid :: Node -> Bool
isVoid (Fix (TyStd (L _ _ "void"))) = True
isVoid _                            = False

-- | Replace @void@ in a @void *@ type with a concrete pointee type, preserving
-- qualifiers.
retype :: Node -> Node -> Node
retype to = foldFix $ \case
    TyStd (L _ _ "void") -> to
    n                    -> Fix n

-- | Known non-@void@ pointee types of a function's pointer parameters and
-- return type ('Nothing' for non-pointers or @void *@).
data Signature = Signature [Maybe Node] (Maybe Node)

signature :: Node -> Signature
signature (Fix (FunctionDefn _ (Fix (FunctionPrototype ret _ params)) _)) =
    Signature [ declType p >>= typed | p <- params ] (typed ret)
  where
    typed t = do
        to <- pointee t
        guard (not (isVoid to))
        return to
signature _ = Signature [] Nothing

declType :: Node -> Maybe Node
declType p = case unFix (unwrapParam p) of
    VarDecl ty _ _ -> Just ty
    _              -> Nothing

-- | Narrow handler @void *@ parameters to the single concrete pointee type cast
-- in the body. Narrow a @void *@ return type when all non-literal returns share
-- a single local pointer pointee type.
retypedHandler :: Node -> Node
retypedHandler (Fix (FunctionDefn s (Fix (FunctionPrototype ret name params)) body)) =
    Fix (FunctionDefn s (Fix (FunctionPrototype ret' name (map param params))) body)
  where
    param p = fromMaybe p $ do
        ty <- declType p
        guard (voidPointer ty)
        v <- getParamName p
        to <- one [ t | Fix (CastExpr cty (Fix (VarExpr (L _ _ x)))) <- subnodes body, x == v, Just t <- [pointee cty] ]
        return (setType (retype to ty) p)
    locals = Map.fromList [ (v, ty) | Fix (VarDecl ty (L _ _ v) _) <- subnodes body ]
    ret' = fromMaybe ret $ do
        guard (voidPointer ret)
        to <- one (concat [ returned e | Fix (Return (Just e)) <- subnodes body ])
        return (retype to ret)
    returned (Fix e) = case e of
        UnaryExpr C.UopAddress (Fix (ArrayAccess (Fix (VarExpr (L _ _ x))) _)) -> typeOf x
        VarExpr (L _ _ x) -> typeOf x
        LiteralExpr _ _ -> []
        _ -> [Fix (TyStd (L (C.AlexPn 0 0 0) C.IdStdType "void"))]
    typeOf x = maybe [Fix (TyStd (L (C.AlexPn 0 0 0) C.IdStdType "void"))] (maybe [] pure . pointee) (Map.lookup x locals)
retypedHandler n = n

-- | Return the unique element if all items have the same AST shape (ignoring
-- source locations), or 'Nothing' if the list is empty or elements differ.
one :: [Node] -> Maybe Node
one ts = case nub (map shape ts) of
    [_] -> listToMaybe ts
    _   -> Nothing
  where
    shape = foldFix (Fix . first (\(L _ k t) -> L (C.AlexPn 0 0 0) k t))

setType :: Node -> Node -> Node
setType ty (Fix node) = case node of
    NonNullParam p  -> Fix (NonNullParam (setType ty p))
    NullableParam p -> Fix (NullableParam (setType ty p))
    Commented c p   -> Fix (Commented c (setType ty p))
    VarDecl _ n ds  -> Fix (VarDecl ty n ds)
    _               -> Fix node

-- | Iteratively narrow @void *@ parameters and locals in specialised copies
-- (up to 8 rounds) when all calls passing or returning them agree on a single
-- concrete pointee type.
retypeCopies :: Map Text Signature -> Map Text Node -> Map Text Node
retypeCopies handlers = go (8 :: Int)
  where
    go n copies
        | n <= 0 || copies' == copies = copies
        | otherwise = go (n - 1) copies'
      where
        sigs = handlers <> Map.map signature copies
        copies' = Map.map (retypeIn sigs) copies
    retypeIn sigs (Fix (FunctionDefn s (Fix (FunctionPrototype ret name params)) body)) =
        let types v = one (concat [ passedAs sigs v x | Fix x <- subnodes body ])
            param p = fromMaybe p $ do
                ty <- declType p
                guard (voidPointer ty)
                v <- getParamName p
                to <- types v
                return (setType (retype to ty) p)
            local = \case
                VarDecl ty (L q k v) ds | voidPointer ty, Just to <- types v -> Fix (VarDecl (retype to ty) (L q k v) ds)
                x -> Fix x
        in Fix (FunctionDefn s (Fix (FunctionPrototype ret name (map param params))) (foldFix local body))
    retypeIn _ n = n
    -- Concrete pointee types inferred for @v@ from calls it is passed to or
    -- initialised/assigned from.
    passedAs sigs v = \case
        FunctionCall (Fix (VarExpr (L _ _ f))) args | Just (Signature ps _) <- Map.lookup f sigs ->
            [ t | (Fix (VarExpr (L _ _ x)), Just t) <- zip args ps, x == v ]
        VarDeclStmt (Fix (VarDecl _ (L _ _ x) _)) (Just (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _)))
            | x == v, Just (Signature _ (Just t)) <- Map.lookup f sigs -> [t]
        AssignExpr (Fix (VarExpr (L _ _ x))) C.AopEq (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _))
            | x == v, Just (Signature _ (Just t)) <- Map.lookup f sigs -> [t]
        _ -> []

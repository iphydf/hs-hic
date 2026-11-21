{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Functions given a constant table of functions, copied for each table
-- they're given: in a copy, a call through the table is a call of the
-- function in it, and what's only @void *@ because the table's functions
-- take any type is the type they take. Each copy is checked as code written
-- for that table, as if by hand, so what the table's functions need of
-- what they're given goes to its callers.
module Language.Hic.Refined.BufferSize.Copies
    ( copiesPerTable
    ) where

import           Control.Monad                       (guard)
import           Data.Bifunctor                      (first)
import           Data.Fix                            (Fix (..), foldFix)
import           Data.List                           (nub)
import           Data.Map.Strict                     (Map)
import qualified Data.Map.Strict                     as Map
import           Data.Maybe                          (fromMaybe, listToMaybe,
                                                      mapMaybe)
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Hic.Refined.BufferSize.Env (subnodes)

type Node = C.Node (Lexeme Text)

-- | A table: a constant struct whose fields are all functions, by field.
type Table = Map Text Text

-- | The program with each table's users copied for it ('Table'): the
-- copies in the file of what they're copied from, calls given the table
-- calls of its copy, the table gone and its functions taking the types
-- they cast what they're given to. A table some use of which can't be
-- followed stays as it is.
copiesPerTable :: [(FilePath, [Node])] -> [(FilePath, [Node])]
copiesPerTable files
    | Map.null copies = files
    | otherwise = [ (file, map (foldFix dropped) ns) | (file, ns) <- copied ]
  where
    copied =
        [ (file, map rewrite (ns ++ [ d | g <- definedIn ns, (c, _) <- Map.toList copies, Just d <- [Map.lookup (copyName c g) named] ]))
        | (file, ns) <- files ]
    -- Drop each copied static function with no calls left. The copies
    -- are checked instead.
    after = concatMap subnodes (concatMap snd copied)
    copiedFrom = Map.fromList
        [ (g, [ v | Fix (VarExpr (L _ _ v)) <- subnodes d ])
        | d@(Fix (FunctionDefn C.Static (Fix (FunctionPrototype _ (L _ _ g) _)) _)) <- after
        , any (\c -> Map.member (copyName c g) named) (Map.keys copies) ]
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
    -- A function given by name to a call is a table of itself, with no
    -- field. A variable of its name would be taken for it.
    declared = Set.fromList [ v | Fix (VarDecl _ (L _ _ v) _) <- nodes ]
    defined = Map.fromListWith (+) [ (name, 1 :: Int) | d <- nodes, Just name <- [defnName d] ]
    alone = Set.fromList
        [ v
        | Fix (FunctionCall (Fix (VarExpr _)) args) <- nodes
        , Fix (VarExpr (L _ _ v)) <- args
        , Map.lookup v defined == Just 1
        , Set.notMember v declared ]
    tables = Map.fromList (mapMaybe (tableOf defs structs) nodes) <> Map.fromSet (Map.singleton "") alone
    -- How many times each name is used, and where an address is given
    -- to a call: the function and the position.
    uses = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarExpr (L _ _ v)) <- nodes ]
    given = Map.fromListWith (++)
        [ (v, [(f, i)])
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- nodes
        , (i, arg) <- zip [0 ..] args
        , Just v <- [tableArg (`Set.member` alone) arg] ]
    protos = Map.fromList [ (name, params) | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ name) params))) <- nodes ]
    found = Map.mapMaybeWithKey (copiesFor defs protos uses given) tables
    -- A call given two tables has no copy for both.
    together = Set.fromList $ concat
        [ cs
        | Fix (FunctionCall _ args) <- nodes
        , let cs = [ c | Just c <- map (tableArg (`Set.member` alone)) args, Map.member c found ]
        , length cs > 1 ]
    copies = Map.withoutKeys found together
    named = Map.unions (map fst (Map.elems copies))
    handlers = Set.unions (map snd (Map.elems copies))
    definedIn ns = [ g | n <- concatMap subnodes ns, Just g <- [defnName n] ]
    -- The tables gone, their functions retyped, and calls given one calls
    -- of its copy, without it.
    rewrite = foldFix $ \case
        ConstDefn _ _ (L _ _ name) _ | Map.member name copies -> Fix (Group [])
        FunctionCall (Fix (VarExpr (L p k g))) args
            | (c, i) : _ <- [ (c, i) | (i, arg) <- zip [0 ..] args, Just c <- [tableArg (`Set.member` alone) arg], Map.member c copies ] ->
                Fix (FunctionCall (Fix (VarExpr (L p k (copyName c g)))) (dropAt i args))
        n | Just f <- defnName (Fix n), Set.member f handlers -> retypedHandler (Fix n)
          | otherwise -> Fix n

-- | The table an argument gives: the address of a constant, or a function
-- by its name. The first argument says whether a name is such a function.
tableArg :: (Text -> Bool) -> Node -> Maybe Text
tableArg alone = \case
    Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ c)))) -> Just c
    Fix (VarExpr (L _ _ c)) | alone c                      -> Just c
    _                                                      -> Nothing

defnName :: Node -> Maybe Text
defnName (Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _)) = Just name
defnName _ = Nothing

-- | Each struct's fields in order, by its tag and its typedef name.
structFields :: Node -> [(Text, [Text])]
structFields (Fix node) = case node of
    Typedef (Fix (Struct _ members)) (L _ _ name) _ -> [(name, fields members)]
    Struct (L _ _ tag) members                      -> [(tag, fields members)]
    _                                               -> []
  where
    fields members = [ f | Fix (MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _) <- members ]

-- | A static constant struct each field of which is given a function this
-- program defines.
tableOf :: Map Text Node -> Map Text [Text] -> Node -> Maybe (Text, Table)
tableOf defs structs (Fix (ConstDefn C.Static ty (L _ _ c) (Fix (InitialiserList es)))) = do
    fields <- typeName ty >>= (`Map.lookup` structs)
    fns <- traverse (\case
                        Fix (VarExpr (L _ _ f)) | Map.member f defs -> Just f
                        _ -> Nothing) es
    guard (length fns == length fields && not (null fns))
    return (c, Map.fromList (zip fields fns))
tableOf _ _ _ = Nothing

-- | The name of a struct type, under its qualifiers.
typeName :: Node -> Maybe Text
typeName (Fix node) = case node of
    TyConst t                  -> typeName t
    TyUserDefined (L _ _ name) -> Just name
    TyStruct (L _ _ name)      -> Just name
    _                          -> Nothing

-- | The copies for one table, by their names, and its functions retyped:
-- what's given the table and what it's passed on to, where the table is
-- only called through and passed on. Nothing where a use of it can't be
-- followed, or a function in it is used elsewhere.
copiesFor :: Map Text Node -> Map Text [Node] -> Map Text Int -> Map Text [(Text, Int)] -> Text -> Table -> Maybe (Map Text Node, Set.Set Text)
copiesFor defs protos uses given c table = do
    entries <- Map.lookup c given
    -- Every use of it is giving its address to a call.
    guard (Map.lookup c uses == Just (length entries))
    carriers <- carried defs (Set.fromList entries)
    -- The table's functions are only in it.
    guard (Map.member c defs || and [ Map.lookup f uses == Just 1 | f <- nub (Map.elems table) ])
    let handlers = Map.fromList [ (f, retypedHandler d) | f <- nub (Map.elems table), Just d <- [Map.lookup f defs] ]
        named = retypeCopies (Map.map signature handlers) $ Map.fromList
            [ (copyName c g, copyOf c table carriers i (annotated d))
            | (g, i) <- Set.toList carriers, Just d <- [Map.lookup g defs] ]
    return (named, Map.keysSet handlers)
  where
    -- What a function's declaration says of its parameters, which its
    -- definition needn't say again.
    annotated d@(Fix (FunctionDefn s (Fix (FunctionPrototype ret n@(L _ _ name) params)) body)) = case Map.lookup name protos of
        Just ps | map paramName ps == map paramName params -> Fix (FunctionDefn s (Fix (FunctionPrototype ret n ps)) body)
        _ -> d
    annotated d = d

copyName :: Text -> Text -> Text
copyName c g = g <> "@" <> c

dropAt :: Int -> [a] -> [a]
dropAt i xs = take i xs ++ drop (i + 1) xs

-- | The functions given the table and the positions they're given it at,
-- with those they pass it on to: Nothing where one uses it other than to
-- call through it or pass it on.
carried :: Map Text Node -> Set.Set (Text, Int) -> Maybe (Set.Set (Text, Int))
carried defs = go Set.empty . Set.toList
  where
    go seen [] = Just seen
    go seen ((g, i) : rest)
        | Set.member (g, i) seen = go seen rest
        | otherwise = do
            Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- Map.lookup g defs
            p <- paramName =<< listToMaybe (drop i params)
            next <- passedOn p body
            go (Set.insert (g, i) seen) (rest ++ next)
    -- Each use of the parameter is a call through it or passing it on.
    passedOn p body =
        let throughs = length [ () | Fix (FunctionCall f _) <- subnodes body, Just v <- [calledThrough f], v == p ]
            passes = [ (h, j) | Fix (FunctionCall (Fix (VarExpr (L _ _ h))) args) <- subnodes body, Map.member h defs
                              , (j, Fix (VarExpr (L _ _ v))) <- zip [0 ..] args, v == p ]
            all' = length [ () | Fix (VarExpr (L _ _ v)) <- subnodes body, v == p ]
        in if throughs + length passes == all' then Just passes else Nothing

-- | Get the variable a call goes through. This is the table for a call
-- of a field, and the parameter for a call of a function given.
calledThrough :: Node -> Maybe Text
calledThrough = \case
    Fix (PointerAccess (Fix (VarExpr (L _ _ v))) _) -> Just v
    Fix (VarExpr (L _ _ v))                         -> Just v
    _                                               -> Nothing

paramName :: Node -> Maybe Text
paramName (Fix node) = case node of
    NonNullParam p           -> paramName p
    NullableParam p          -> paramName p
    VarDecl _ (L _ _ name) _ -> Just name
    _                        -> Nothing

-- | A function given the table, for it: static, named for it, without the
-- table, calling what's in it and the copies of what it passes it on to.
copyOf :: Text -> Table -> Set.Set (Text, Int) -> Int -> Node -> Node
copyOf c table carriers i (Fix (FunctionDefn _ (Fix (FunctionPrototype ret (L p k g) params)) body)) =
    Fix (FunctionDefn C.Static (Fix (FunctionPrototype ret (L p k (copyName c g)) (dropAt i params))) (foldFix call body))
  where
    tableParam = listToMaybe (drop i params) >>= paramName
    call = \case
        FunctionCall (Fix (PointerAccess (Fix (VarExpr (L _ _ v))) (L q kk field))) args
            | Just v == tableParam, Just f <- Map.lookup field table -> Fix (FunctionCall (Fix (VarExpr (L q kk f))) args)
        FunctionCall (Fix (VarExpr (L q kk v))) args
            | Just v == tableParam, Just f <- Map.lookup "" table -> Fix (FunctionCall (Fix (VarExpr (L q kk f))) args)
        FunctionCall (Fix (VarExpr (L q kk h))) args
            | (j : _) <- [ j | (h', j) <- Set.toList carriers, h' == h, Just (Fix (VarExpr (L _ _ v))) <- [listToMaybe (drop j args)], Just v == tableParam ] ->
                Fix (FunctionCall (Fix (VarExpr (L q kk (copyName c h)))) (dropAt j args))
        n -> Fix n
copyOf _ _ _ _ n = n

-- | Whether a type is a pointer to @void@, under qualifiers.
voidPointer :: Node -> Bool
voidPointer = go False
  where
    go seen (Fix node) = case node of
        TyPointer t          -> go True t
        TyConst t            -> go seen t
        TyNonnull t          -> go seen t
        TyNullable t         -> go seen t
        TyStd (L _ _ "void") -> seen
        _                    -> False

-- | The type a pointer type is to, under qualifiers.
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

-- | A @void *@ type as one to another type, keeping its qualifiers.
retype :: Node -> Node -> Node
retype to = foldFix $ \case
    TyStd (L _ _ "void") -> to
    n                    -> Fix n

-- | What each parameter of a function that's @void *@ is to, and what it
-- returns, where known: the types it's given and returns.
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
declType (Fix node) = case node of
    NonNullParam p  -> declType p
    NullableParam p -> declType p
    VarDecl ty _ _  -> Just ty
    _               -> Nothing

-- | A function of a table taking each @void *@ it's given as the one type
-- it casts it to, and returning the type of what it returns where that's
-- one type.
retypedHandler :: Node -> Node
retypedHandler (Fix (FunctionDefn s (Fix (FunctionPrototype ret name params)) body)) =
    Fix (FunctionDefn s (Fix (FunctionPrototype ret' name (map param params))) body)
  where
    param p = fromMaybe p $ do
        ty <- declType p
        guard (voidPointer ty)
        v <- paramName p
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

-- | The one thing in a list, by shape.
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
    VarDecl _ n ds  -> Fix (VarDecl ty n ds)
    _               -> Fix node

-- | The copies with each @void *@ parameter and variable they have taking
-- the one type of what it's given to and from: so many times round, as
-- each copy's types are what others pass to.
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
                v <- paramName p
                to <- types v
                return (setType (retype to ty) p)
            local = \case
                VarDecl ty (L q k v) ds | voidPointer ty, Just to <- types v -> Fix (VarDecl (retype to ty) (L q k v) ds)
                x -> Fix x
        in Fix (FunctionDefn s (Fix (FunctionPrototype ret name (map param params))) (foldFix local body))
    retypeIn _ n = n
    -- What a variable is given to and from: an argument of a function whose
    -- parameter is to a type, and what's given what a function returning
    -- one returns.
    passedAs sigs v = \case
        FunctionCall (Fix (VarExpr (L _ _ f))) args | Just (Signature ps _) <- Map.lookup f sigs ->
            [ t | (Fix (VarExpr (L _ _ x)), Just t) <- zip args ps, x == v ]
        VarDeclStmt (Fix (VarDecl _ (L _ _ x) _)) (Just (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _)))
            | x == v, Just (Signature _ (Just t)) <- Map.lookup f sigs -> [t]
        AssignExpr (Fix (VarExpr (L _ _ x))) C.AopEq (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _))
            | x == v, Just (Signature _ (Just t)) <- Map.lookup f sigs -> [t]
        _ -> []

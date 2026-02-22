{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Check that objects passed as @void *@ are cast back to the right type.
--
-- A callback gets its object as @void *@ and casts it back. The two are stored
-- together (@h->cb = cb; h->object = object@) or passed together
-- (@cb(object)@), often through several functions. For each function we collect
-- the needed types of the @void *@ parameters ('Req') and compare them with the
-- arguments in the callers. We start with the callees.
module Language.Hic.Refined.ObjectTypes
    ( checkObjects
    , Mismatch (..)
    , objectMismatches
    ) where

import           Data.Fix                                 (Fix (..), unFix)
import           Data.List                                (nub)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe,
                                                           listToMaybe)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme,
                                                           parseInteger)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           ErrorInfo (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Sizes, sizeDesugared,
                                                           sizeOutside)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           Param (..),
                                                           Signature (..),
                                                           fieldsGiven,
                                                           integerType,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           resolveType,
                                                           stripped, subnodes,
                                                           topSubnodes,
                                                           typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..))
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.SameObjects         (Fn (..), fieldOf,
                                                           functions)

type Node = C.Node (Lexeme Text)

-- | Private functions that take an object for our own libraries. Clients may not
-- call them.
ownSetters :: [Text]
ownSetters = ["tox_set_av_object"]

type Field = (Text, Text)

-- | Name of a type and the number of pointers to it.
type Object = (Text, Int)

-- | An object used as the wrong type: location, expression, object type,
-- function doing the cast, and target type.
data Mismatch = Mismatch
    { mmAt    :: Maybe (Lexeme Text)
    , mmWhat  :: Text
    , mmGiven :: Text
    , mmBy    :: Text
    , mmTaken :: Text
    }
    deriving (Show, Eq, Ord)

-- | Origin of a pointer.
data Source
    = Known Object
      -- ^ A pointer to an object of this type.
    | Named Text
      -- ^ The function of this name.
    | Table Text
      -- ^ The address of a constant struct.
    | FromParam Int
    | Through Int Text
      -- ^ A field of the struct that a parameter points to.
    | Held Text Field
      -- ^ A field of any other struct, with the expression for the struct.
    | Client
      -- ^ Passed by code outside the program. That code knows the type.
    deriving (Show, Eq, Ord)

-- | A parameter or a field of the struct behind it.
type Place = (Int, Maybe Text)

-- | Requirement of a function on the parameters.
data Req
    = IsA Place Object Text
      -- ^ The pointer is cast to a pointer to this type, in this function.
    | GivenTo Int Place Place
      -- ^ The function passes the parameter to a function pointer as this
      -- argument.
    | Takes Place Place Object
      -- ^ The function pointer is given a pointer to this type.
    deriving (Show, Eq, Ord)

-- | Report the objects that are used as another type than they have.
checkObjects :: Env -> Sizes -> [ErrorInfo p]
checkObjects env sizes =
    [ ErrorInfo at [InFile file] (WrongObject (unscopeStatic what) given (unscopeStatic by) taken) []
    | (file, Mismatch at what given by taken) <- objectMismatches env (sizeOutside sizes) files ]
  where files = sizeDesugared sizes

-- | Find the objects that are used as another type than they have. @outside@ has
-- the names that code outside the program uses, if we know them.
objectMismatches :: Env -> Maybe (Set Text) -> [(FilePath, [Node])] -> [(FilePath, Mismatch)]
objectMismatches env outside files =
    [ (path, m) | (path, ns) <- files, fn <- functions env ns, m <- nub (snd (inFunction fn)) ]
  where
    nodes = concatMap snd files
    fns = functions env nodes
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    reqs = settle Map.empty
    settle found
        | next == found = next
        | otherwise = settle next
      where next = Map.fromList [ (fnName fn, Set.fromList (fst (checkFn found fn))) | fn <- fns ]
    inFunction = checkFn reqs

    -- Constant structs with functions in them.
    tables = Map.fromList
        [ (v, Map.fromList [ (f, g) | (f, _, Just e) <- given, Named g <- Set.toList (plainName e) ])
        | Fix (ConstDefn _ ty (L _ _ v) (Fix (InitialiserList es))) <- concatMap topSubnodes nodes
        , Just given <- [fieldsGiven env (const Nothing) (resolveType env (typeOfDecl ty)) es] ]
    plainName e = case unFix (stripped e) of
        VarExpr (L _ _ g) | isFunction g -> Set.singleton (Named g)
        UnaryExpr C.UopAddress x         -> plainName x
        _                                -> Set.empty
    isFunction g = Map.member g byName

    -- Every value stored in a field with a @void *@ or a function pointer, with
    -- the function and the struct it's stored in.
    stores = Map.fromListWith (++)
        [ (field, [(fn, rhs)])
        | fn <- fns, (_, _, field, rhs) <- storesIn fn ]
    storesIn fn =
        [ (at, base, field, rhs)
        | (at, Fix (AssignExpr lhs C.AopEq rhs)) <- inBranches (fnBody fn)
        , Just field <- [fieldOf env (fnTypes fn) lhs]
        , Just base <- [baseOf lhs]
        , interesting (typeIn fn lhs) ]
        ++
        [ (at, v, (ctName t, f), e)
        | (at, Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ v) [])) (Just (Fix (InitialiserList es))))) <- inBranches (fnBody fn)
        , let t = resolveType env (typeOfDecl ty)
        , Just given <- [fieldsGiven env (typeIn fn) t es]
        , (f, ft, Just e) <- given, interesting (Just ft) ]
    -- The @void *@ parameters that code outside the program gives.
    fromClient fn =
        [ (k, p) | not (fnStatic fn), maybe False (Set.member (fnName fn)) outside, fnName fn `notElem` ownSetters
        , (k, p) <- zip [0 ..] (fnParams fn), maybe False isVoid (Map.lookup p (fnTypes fn)) ]
    -- Get every node with the branches of @if@ statements around it.
    inBranches :: Node -> [([(Int, Bool)], Node)]
    inBranches = snd . go [] 0
      where
        go at n x@(Fix node) = case node of
            IfStmt c a mb ->
                let (n1, xs) = go at (n + 1) c
                    (n2, ys) = go ((n, True) : at) n1 a
                    (n3, zs) = maybe (n2, []) (go ((n, False) : at) n2) mb
                in (n3, (at, x) : xs ++ ys ++ zs)
            _ -> List.foldl' (\(m, xs) y -> (xs ++) <$> go at m y) (n, [(at, x)]) node
    apart xs ys = or [ i == j && a /= b | (i, a) <- xs, (j, b) <- ys ]
    interesting = maybe False (\t -> isVoid t || isCallback t)
    baseOf e = case unFix (stripped e) of
        PointerAccess b _ -> Just (showNodePlain (stripped b))
        MemberAccess b _  -> Just (showNodePlain (stripped b))
        _                 -> Nothing
    typeIn fn = typeOfExpr env (fnTypes fn)
    isVoid t = ctName (resolveType env t) == "void" && ctPointers (resolveType env t) == 1 && null (ctDims (resolveType env t))
    isCallback t = Map.member (ctName (resolveType env t)) (envFunctions env)

    -- Everything that may be stored in a field, or given to a parameter,
    -- whichever function it's stored or called in.
    everFlows :: Map (Either Field (Text, Int)) (Set Source)
    everFlows = go Map.empty
      where
        go found
            | next == found = next
            | otherwise = go next
          where
            next = Map.fromListWith (<>) $
                [ (Right (fnName fn, k), Set.singleton Client)
                | fn <- fns, (k, _) <- fromClient fn ]
                ++ [ (Left field, plain found fn e) | (field, ss) <- Map.toList stores, (fn, e) <- ss ]
                ++ [ (Right (g, k), plain found fn a)
                   | fn <- fns
                   , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes (fnBody fn)
                   , Just callee <- [Map.lookup g byName]
                   , (k, a, p) <- zip3 [0 ..] args (fnParams callee), interesting (Map.lookup p (fnTypes callee)) ]
        plain found fn e = Set.unions [ resolved found (fnName fn) s | s <- Set.toList (sources fn e) ]
    resolved found f = \case
        FromParam k -> Map.findWithDefault Set.empty (Right (f, k)) found
        Through _ _ -> Set.empty
        Held _ fld  -> Map.findWithDefault Set.empty (Left fld) found
        s           -> Set.singleton s

    sources = sourcesIn Set.empty
    -- Possible origins of a pointer expr (visits each var/fn at most once per chain).
    sourcesIn :: Set (Text, Text) -> Fn -> Node -> Set Source
    sourcesIn seen0 fn = go seen0
      where
        types = fnTypes fn
        body = subnodes (fnBody fn)
        go seen e@(Fix node)
            | isNullptr e || isFreshAlloc env e = Set.empty
            | otherwise = case node of
                ParenExpr x -> go seen x
                CastExpr ty x
                    | isVoid (typeOfDecl ty) || isCallback (typeOfDecl ty) -> go seen x
                    | otherwise -> known (Just (typeOfDecl ty))
                TernaryExpr _ a b -> go seen a <> go seen b
                UnaryExpr C.UopAddress x -> case unFix (stripped x) of
                    VarExpr (L _ _ g)
                        | Map.notMember g types, isFunction g    -> Set.singleton (Named g)
                        | Map.member g tables, Map.member g (envGlobals env) -> Set.singleton (Table g)
                    _ -> maybe Set.empty (Set.singleton . Known . pointee) (address <$> typeIn fn x)
                VarExpr (L _ _ v)
                    | Map.notMember v types, isFunction v -> Set.singleton (Named v)
                    | not (interesting (typeIn fn e)) -> known (typeIn fn e)
                    | Set.member (fnName fn, v) seen -> Set.empty
                    | seen' <- Set.insert (fnName fn, v) seen ->
                        Set.fromList [ FromParam k | (k, p) <- zip [0 ..] (fnParams fn), p == v ]
                        <> Set.unions ([ go seen' x | Fix (AssignExpr (Fix (VarExpr (L _ _ w))) C.AopEq x) <- body, w == v ]
                                       ++ [ go seen' x | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) (Just x)) <- body, w == v ])
                -- An element of a local array. We don't follow a variable index,
                -- because the elements may be for objects of different types.
                ArrayAccess a i | interesting (typeIn fn e), VarExpr (L _ _ v) <- unFix (stripped a), Set.notMember (fnName fn, v) seen, Just k <- index i ->
                    let seen' = Set.insert (fnName fn, v) seen
                    in Set.unions ([ go seen' x | Fix (AssignExpr (Fix (ArrayAccess b j)) C.AopEq x) <- body, VarExpr (L _ _ w) <- [unFix (stripped b)], w == v, index j == Just k ]
                                   ++ [ go seen' x | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ w) _)) (Just (Fix (InitialiserList xs)))) <- body, w == v, (j, x) <- zip [0 ..] xs, j == k ])
                PointerAccess b (L _ _ f) | interesting (typeIn fn e) -> field f b
                MemberAccess b (L _ _ f) | interesting (typeIn fn e) -> field f b
                FunctionCall (Fix (VarExpr (L _ _ g))) args
                    | interesting (typeIn fn e), Just callee <- Map.lookup g byName, Set.notMember (g, "") seen -> Set.unions
                        [ case s of
                            FromParam k -> maybe Set.empty (go seen) (listToMaybe (drop k args))
                            Through k f -> maybe Set.empty (Set.singleton . Held (maybe "" showNodePlain (listToMaybe (drop k args))) . (,) (paramStruct callee k)) (Just f)
                            Held _ fld  -> Set.singleton (Held "" fld)
                            _           -> Set.singleton s
                        | Fix (Return (Just r)) <- subnodes (fnBody callee), s <- Set.toList (sourcesIn (Set.insert (g, "") seen) callee r) ]
                _ | interesting (typeIn fn e) -> Set.empty
                  | otherwise -> known (typeIn fn e)
        index i = case unFix (stripped i) of
            LiteralExpr C.Int (L _ _ n) -> parseInteger n
            _                           -> Nothing
        field f b = case unFix (stripped b) of
            VarExpr (L _ _ v)
                | Just k <- lookup v (zip (fnParams fn) [0 ..]), Set.notMember v (fnChanged fn) -> Set.singleton (Through k f)
            _ -> maybe Set.empty (Set.singleton . Held (showNodePlain (stripped b))) (fieldNamed fn b f)
    fieldNamed fn b f = (\t -> (ctName t, f)) . resolveType env <$> typeIn fn b
    paramStruct callee k = maybe "" (ctName . resolveType env) (listToMaybe (drop k (fnParams callee)) >>= (`Map.lookup` fnTypes callee))
    known = maybe Set.empty (Set.singleton . Known . pointee)
    address t = t { ctPointers = ctPointers t + 1, ctDims = [] }
    pointee t = case resolveType env t of
        t' | null (ctDims t') -> (ctName t', ctPointers t' - 1)
           | otherwise        -> (ctName t', ctPointers t')

    -- Get the requirements of a function and the mismatches inside it.
    checkFn :: Map Text (Set Req) -> Fn -> ([Req], [Mismatch])
    checkFn needs fn = mconcat $
        [ ([], [ m | IsA (k, Just f) t by <- Set.toList (Map.findWithDefault Set.empty (fnName fn) needs), by == fnName fn, not (settledElsewhere (fnName fn) k), m <- stored (paramStruct fn k, f) t by ]) ]
        ++ [ ([], [ (mismatch (fnBody fn) "client's object" by t) { mmWhat = p } | (k, p) <- fromClient fn, IsA (k', Nothing) t by <- Set.toList (Map.findWithDefault Set.empty (fnName fn) needs), k' == k, not (byte t) ]) ]
        ++ [ cast e ty | Fix (CastExpr ty e) <- body, taken (typeOfDecl ty), maybe False isVoid (typeIn fn e) ]
        ++ [ cast e ty | Fix (VarDeclStmt (Fix (VarDecl ty _ [])) (Just e)) <- body, taken (typeOfDecl ty), notCast e, maybe False isVoid (typeIn fn e) ]
        ++ concat [ called call g args | call@(Fix (FunctionCall g args)) <- body ]
        ++ concat [ registered at field base cb | (at, base, field, cb) <- storesIn fn ]
      where
        body = subnodes (fnBody fn)
        taken t = let t' = resolveType env t in not (isVoid t) && not (isCallback t) && ctPointers t' > 0
        notCast e = case unFix e of { CastExpr{} -> False; ParenExpr x -> notCast x; _ -> True }
        cast e ty = mconcat [ isA e s (pointee (typeOfDecl ty)) (fnName fn) | s <- Set.toList (sources fn e) ]

        -- The object from a source is used as this type.
        isA e s t by = case s of
            Known t' | clash t' t -> ([], [mismatch e (shown t') by t])
            FromParam k           -> ([IsA (k, Nothing) t by], [])
            Through k f           -> ([IsA (k, Just f) t by], [])
            Held _ fld            -> fieldIs fld
            _                     -> ([], [])
          where
            fieldIs fld = ([], stored' e fld t by)
        stored fld t by = [ m { mmWhat = snd fld } | m <- stored' (fnBody fn) fld t by ]
        stored' e fld t by = [ mismatch e given by t | s <- Set.toList (Map.findWithDefault Set.empty (Left fld) everFlows), Just given <- [case s of
            Known t' | clash t' t   -> Just (shown t')
            Client   | not (byte t) -> Just "client's object"
            _                       -> Nothing] ]
        mismatch e given = \by t -> Mismatch (getLexeme e) (showNodePlain e) given by (shown t)

        called _ g args = case unFix (stripped g) of
            VarExpr (L _ _ f) | Map.notMember f (fnTypes fn), Map.member f byName ->
                [ needed args r | r <- Set.toList (Map.findWithDefault Set.empty f needs) ]
            _ -> [ meets c (k, Nothing) a s
                 | c <- Set.toList (sources fn g)
                 , (k, a) <- zip [0 ..] args, maybe False isPointer (typeIn fn a), takesVoid g k
                 , s <- Set.toList (sources fn a) ]
        isPointer t = let t' = resolveType env t in ctPointers t' > 0 || not (null (ctDims t'))
        takesVoid g k = maybe False isVoid $ do
            t <- typeIn fn g
            sig <- Map.lookup (ctName t) (envFunctions env)
            p <- listToMaybe (drop k (sigParams sig))
            paramType <$> p
        -- Check the arguments against a requirement of the callee.
        needed args = \case
            IsA (k, f) t by -> mconcat [ isA a s t by | a <- arg k, s <- inside' f a ]
            GivenTo k (i, f) p -> mconcat [ meets c p a s | a <- arg k, s <- Set.toList (sources fn a), b <- arg i, c <- inside f b ]
            Takes (i, f) p t -> mconcat [ meets c p b (Known t) | b <- arg i, c <- inside f b ]
          where
            arg k = take 1 (drop k args)
            inside' Nothing a  = Set.toList (sources fn a)
            inside' (Just f) a = Set.toList (sources fn (Fix (PointerAccess a (L (C.AlexPn 0 0 0) C.IdVar f))))
            inside Nothing b = Set.toList (sources fn b)
            inside (Just f) b =
                [ c | s <- Set.toList (sources fn b), c <- case s of
                    Table v -> [ Named g | Just g <- [Map.lookup v tables >>= Map.lookup f] ]
                    _       -> [] ]
                ++ (case unFix (stripped b) of
                    VarExpr (L _ _ v) | Just k <- lookup v (zip (fnParams fn) [0 ..]) -> [Through k f]
                    _ -> [])

        -- A function from the first source gets the object from the second one
        -- as argument @k@.
        meets c k e s = case c of
            Named g -> mconcat [ isA e s t by | IsA k' t by <- Set.toList (Map.findWithDefault Set.empty g needs), k' == k ]
            FromParam i -> given (i, Nothing)
            Through i f
                | isTable i -> given (i, Just f)
                | otherwise -> together (paramStruct fn i, f)
            Held _ fld  -> together fld
            _           -> ([], [])
          where
            given place = case s of
                FromParam j -> ([GivenTo j place k], [])
                Known t     -> ([Takes place k t], [])
                _           -> ([], [])
            -- Objects stored alongside the callback are checked in registered.
            together fld = case s of
                Through j f' | Through i _ <- c, i == j -> ([], [])
                             | otherwise -> all' (Held "" (paramStruct fn j, f'))
                Held b' _ | Held b _ <- c, b == b' -> ([], [])
                _ -> all' s
              where all' s' = mconcat [ isA e s' t by | Named g <- Set.toList (Map.findWithDefault Set.empty (Left fld) everFlows), IsA k' t by <- Set.toList (Map.findWithDefault Set.empty g needs), k' == k ]
        isTable i = Set.member (paramStruct fn i) tableStructs

        -- A local pointer to a struct is another name for it.
        sameBase a b = named a == named b
        named b = Map.findWithDefault b b pointers
        pointers = Map.fromList
            [ (v, showNodePlain (stripped x))
            | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)) <- body
            , Fix (UnaryExpr C.UopAddress x) <- [stripped e]
            , Set.notMember v (fnChanged fn) ]
        -- A callback stored in a struct is given the object stored next to it.
        registered at field base cb = [ pair c k e s
            | (objectField, k) <- Set.toList (Map.findWithDefault Set.empty field partners)
            , c <- Set.toList (sources fn cb)
            , (e, s) <- objects objectField ]
          where
            objects f = case [ e | (at', base', field', e) <- storesIn fn ++ setsIn fn, field' == f, sameBase base' base, not (apart at at') ] of
                [] -> [ (cb, s) | s <- Set.toList (Map.findWithDefault Set.empty (Left f) everFlows) ]
                es -> [ (e, s) | e <- es, s <- Set.toList (sources fn e) ]
            pair c k e s = case c of
                Named _     -> meets c k e s
                FromParam i -> case s of
                    FromParam j -> ([GivenTo j (i, Nothing) k], [])
                    Known t     -> ([Takes (i, Nothing) k t], [])
                    _           -> ([], [])
                _ -> ([], [])

    -- The stores of callees into the structs that we give them.
    setsIn fn =
        [ (at, base, field, a)
        | (at, Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- inBranches (fnBody fn)
        , Map.notMember g (fnTypes fn), Just callee <- [Map.lookup g byName]
        , (_, p, field, e) <- storesIn callee
        , Just i <- [lookup p (zip (fnParams callee) [0 ..])]
        , Fix (UnaryExpr C.UopAddress x) <- map stripped (take 1 (drop i args))
        , let base = showNodePlain (stripped x)
        , FromParam j <- Set.toList (sources callee e)
        , a <- take 1 (drop j args) ]

    -- Whether everything that a function gets as this parameter is checked where
    -- it's given: by a caller, or where the function is stored next to it.
    settledElsewhere g k = g `Set.member` calledByName || or
        [ k == j | (callback, ps) <- Map.toList partners, (_, (j, Just _)) <- Set.toList ps, Named g `Set.member` Map.findWithDefault Set.empty (Left callback) everFlows ]
    calledByName = Set.fromList [ g | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- subnodes (fnBody fn), Map.notMember g (fnTypes fn) ]

    tableStructs = Set.fromList [ ctName (resolveType env t) | v <- Map.keys tables, Just t <- [Map.lookup v (envGlobals env)] ]

    -- For each callback field, find the object fields that calls pass to the
    -- callback and the places of those arguments. A callback may also get the
    -- whole struct and read the object from there.
    partners :: Map Field (Set (Field, Place))
    both = Map.unionWith (<>)
    partners = Map.fromListWith (<>)
        [ (callback, Set.singleton (object, (k, Nothing)))
        | fn <- fns
        , Fix (FunctionCall g args) <- subnodes (fnBody fn)
        , c <- Set.toList (case unFix (stripped g) of { VarExpr (L _ _ f) | isFunction f, Map.notMember f (fnTypes fn) -> Set.empty; _ -> sources fn g })
        , (k, a) <- zip [0 ..] args
        , maybe False isVoid (typeIn fn a)
        , s <- Set.toList (sources fn a)
        , Just (callback, object) <- [case (c, s) of
            (Through i f, Through j f') | i == j -> Just ((paramStruct fn i, f), (paramStruct fn j, f'))
            (Held b fld, Held b' fld') | b == b' -> Just (fld, fld')
            _                                    -> Nothing] ]
        `both` Map.fromListWith (<>)
        [ ((st, f), Set.fromList [ ((st, o), (k, Just o)) | (o, t) <- maybe [] Map.toList (Map.lookup st (envStructs env)), isVoid t ])
        | fn <- fns
        , Fix (FunctionCall g args) <- subnodes (fnBody fn)
        , Just base <- [baseOf g]
        , Just (st, f) <- [fieldOf env (fnTypes fn) g]
        , (k, a) <- zip [0 ..] args, showNodePlain (stripped a) == base ]

    -- Whether an object of one type can't be used as another.
    clash a b = not (byte a || byte b || a == b || fromMaybe False ((==) <$> rank a <*> rank b))
    byte t = t == ("void", 0) || rank t == Just 1
    rank (name, n) = itRank <$> integerType env (CType name n [])
    shown (name, n) = name <> mconcat (replicate n "*")

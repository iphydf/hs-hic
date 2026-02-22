{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Collect what the lifetimes check needs to know about the whole program.
module Language.Hic.Refined.Lifetimes.Program
    ( freeingValues
    , onceFields
    , plainLinks
    , selfFields
    , movedIn
    , insideFields
    , functionsIn
    , heldTypes
    , lookups
    , constParamsOf
    ) where

import           Control.Monad                            (foldM)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (elemIndex)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isJust, isNothing)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme,
                                                           unwrapParam)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           addressedRoot,
                                                           declSubnodes,
                                                           declType,
                                                           escapedVars,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           isReallocOf,
                                                           localsOf,
                                                           resolveType,
                                                           stripped,
                                                           structsWithin,
                                                           subnodes, typeOfDecl,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Effects             (Loc (..), Summaries,
                                                           footprint,
                                                           releasedAt)
import           Language.Hic.Refined.Lifetimes.Changes
import           Language.Hic.Refined.Lifetimes.Summaries
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.Linked              (Linked (..),
                                                           detachesIn,
                                                           unlinksIn)
import           Language.Hic.Refined.SameObjects         (Fn (..),
                                                           SameFacts (..),
                                                           Stores (..),
                                                           canonicalFor,
                                                           declCount, fieldOf,
                                                           functions, pathStep,
                                                           structName, zeroIn)

-- | Find where the program uses library functions that free as values. We don't
-- know what a call through such a pointer frees.
freeingValues :: Set Text -> C.Node (Lexeme Text) -> [Lexeme Text]
freeingValues defined = go
  where
    go (Fix node) = case node of
        FunctionCall (Fix (VarExpr _)) args -> concatMap go args
        VarExpr l@(L _ _ v) | Map.member v builtinFrees, Set.notMember v defined -> [l]
        _ -> concatMap go (toList node)

-- | Pointer fields that own disjoint memory (no two instances alias the same
-- allocation). Valid when nothing copies the enclosing struct whole, nothing
-- addresses the field, and every store passes 'freshOnce'. The elements of an array
-- may move up ('stShifted').
onceFields :: Env -> [Fn] -> Stores -> Set (Text, Text)
onceFields env fns stores = Set.fromList
    [ fld
    | (st, fields) <- Map.toList (envStructs env)
    , Set.notMember st copied
    , (f, ty) <- Map.toList fields
    , let ty' = resolveType env ty
    , ctPointers ty' >= 1, null (ctDims ty')
    , let fld = (st, f)
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let ss = Map.findWithDefault [] fld (stByField stores)
    , all (freshOnce env made stores ss) ss
    ]
  where
    copied = structsWithin env (stCopied stores `Set.difference` stShifted stores)
    made = newFrom env fns stores

-- | Check that a store writes either zero/null, a fresh-allocation variable
-- stored into this field at most once in the function (not cyclic and not
-- reused across iterations of an enclosing loop), an in-place reallocation of
-- the same path, or the field's own saved value restored from an immutable local
-- if the path follows no pointer in memory, which may point elsewhere by then.
freshOnce :: Env -> (Fn -> Text -> Bool) -> Stores -> [(Fn, C.Node (Lexeme Text), C.Node (Lexeme Text))] -> (Fn, C.Node (Lexeme Text), C.Node (Lexeme Text)) -> Bool
freshOnce env made stores ss (fn, lhs, rhs) =
    zeroIn (stZeros stores) rhs
    || directRealloc
    || case readPathOf (stripped rhs) of
        Just (Path v [])
            | Set.member v (Map.findWithDefault Set.empty (fnName fn) (stFresh stores)) || made fn v ->
                notSelf v && not (linksBack v) && declCount (fnBody fn) v == 1 && singleStore v && not (loopReused v)
            -- Restoring the field's prior value or storing an in-place
            -- reallocation from an unchanged local initialised from the same
            -- path (with unchanged path variables).
            | Just p <- readPathOf lhs, Set.notMember v (fnChanged fn), all (`Set.notMember` fnChanged fn) (pathVars p) ->
                case [ stripped e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ] of
                    [e] -> (readPathOf e == Just p && all isField (drop 1 (pathSteps p))) || (isReallocOf env p e && singleStore v)
                    _   -> False
        _ -> False
  where
    notSelf v = null [ () | Fix (VarExpr (L _ _ w)) <- subnodes lhs, w == v ]
    -- Two new nodes linked in one function may point to each other.
    linksBack v = selfTyped && or [ True | (fn', _, rhs') <- ss, fnName fn' == fnName fn, not (zeroIn (stZeros stores) rhs'), readPathOf (stripped rhs') /= Just (Path v []) ]
    selfTyped = isJust pointed && pointed == (fst <$> fieldOf env (fnTypes fn) lhs)
    pointed = typeOfExpr env (fnTypes fn) lhs >>= \t -> pathStep env t Deref >>= structName env
    isField = \case
        Field _ -> True
        _       -> False
    singleStore v = length [ () | (fn', _, rhs') <- ss, fnName fn' == fnName fn, readPathOf (stripped rhs') == Just (Path v []) ] == 1
    loopReused v = or
        [ lhs `elem` bodyNodes && null [ () | Fix (VarDecl _ (L _ _ v') _) <- bodyNodes, v' == v ]
        | Fix n <- subnodes (fnBody fn)
        , body <- case n of
            WhileStmt _ b   -> [b]
            DoWhileStmt b _ -> [b]
            ForStmt _ _ _ b -> [b]
            _               -> []
        , let bodyNodes = subnodes body
        ]
    directRealloc = case readPathOf lhs of
        Just p -> all (`Set.notMember` fnChanged fn) (pathVars p) && isReallocOf env p rhs
        Nothing -> False

-- | Check whether a local variable only gets memory from functions that return new
-- memory, with nothing else pointing to it. Such a function only sets fields of the
-- memory before it returns it.
newFrom :: Env -> [Fn] -> Stores -> Fn -> Text -> Bool
newFrom env fns stores fn v =
    v `notElem` fnParams fn && Set.notMember v (addressed fn) && not (null values) && all isNew values
  where
    values = [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e)) <- subnodes (fnBody fn), v' == v ]
        ++ [ e | Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) _ e) <- subnodes (fnBody fn), v' == v ]
    isNew e = isNullptr (stripped e) || isFreshAlloc env e || case stripped e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) -> maybe False makes (Map.lookup g byName)
        _                                              -> False
    byName = Map.fromList [ (fnName g, g) | g <- fns ]
    makes g = case [ stripped e | Fix (Return (Just e)) <- subnodes (fnBody g) ] of
        [] -> False
        es -> any (not . isNullptr) es && all (\e -> isNullptr e || isFreshAlloc env e || onlyReturned g e) es
    onlyReturned g = \case
        Fix (VarExpr (L _ _ w)) -> Set.member w (Map.findWithDefault Set.empty (fnName g) (stFresh stores))
            && length [ () | Fix (VarExpr (L _ _ w')) <- subnodes (fnBody g), w' == w ] == sum (map (uses w) (subnodes (fnBody g)))
        _ -> False
    -- Uses of the pointer that don't store it anywhere.
    uses w (Fix node) = length $ filter (isVar w) $ case node of
        PointerAccess x _ -> [x]
        BinaryExpr x _ y  -> [ a | (a, b) <- [(x, y), (y, x)], isNullptr b ]
        Return (Just x)   -> [x]
        _                 -> []
    isVar w = \case
        Fix (VarExpr (L _ _ w')) -> w' == w
        _                        -> False
    addressed g = Set.fromList [ w | Fix (UnaryExpr C.UopAddress x) <- subnodes (fnBody g), Fix (VarExpr (L _ _ w)) <- [stripped x] ]

-- | Structurally disjoint singly-linked list fields: single-indirection
-- self-typed pointer fields. Nothing may copy the struct whole (or any
-- enclosing struct) or address the field. Every store must satisfy 'freshOnce'
-- (null, a single new allocation, or a saved value).
plainLinks :: Env -> Stores -> Set (Text, Text)
plainLinks env stores = Set.fromList
    [ fld
    | (st, fields) <- Map.toList (envStructs env)
    , (f, ty) <- Map.toList fields
    , let ty' = resolveType env ty
    , ctPointers ty' == 1, null (ctDims ty'), ctName ty' == st
    , let fld = (st, f)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let ss = Map.findWithDefault [] fld (stByField stores)
    , all (freshOnce env (const (const False)) stores ss) ss
    ]
  where
    copied = structsWithin env (stCopied stores)

-- | Struct fields that only ever hold null or a pointer to their own
-- enclosing object. Every store must be zero/null, @x->f = x@ (for an
-- unmodified @x@), or a store of one unmodified parameter through another
-- in a function called only by name with identical arguments for both. Neither
-- the struct nor any enclosing struct may be copied whole, and the field's
-- address is never taken.
selfFields :: Env -> (Text -> Bool) -> [Fn] -> Stores -> Set (Text, Text)
selfFields env byNameOnly fns stores = Set.fromList
    [ fld
    | (fld@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , any (\(_, _, rhs) -> not (zero rhs)) ss
    , all self ss
    ]
  where
    copied = structsWithin env (stCopied stores)

    zero = zeroIn (stZeros stores)
    pathOf' = readPathOf . stripped
    self (fn, lhs, rhs) = zero rhs || case (pathOf' lhs, pathOf' rhs) of
        (Just (Path x [Deref, Field _]), Just (Path y []))
            | x == y -> Set.notMember x (fnChanged fn)
            | Just i <- elemIndex x (fnParams fn), Just j <- elemIndex y (fnParams fn) ->
                Set.notMember x (fnChanged fn) && Set.notMember y (fnChanged fn) && byNameOnly (fnName fn) && all (sameArgs i j) (callsOf (fnName fn))
        _ -> False
    sameArgs i j args = case (lookup i (zip [0 ..] args) >>= pathOf', lookup j (zip [0 ..] args) >>= pathOf') of
        (Just a, Just b) -> a == b
        _                -> False
    callsByName = Map.fromListWith (++)
        [ (f, [args]) | fn <- fns, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- subnodes (fnBody fn) ]
    callsOf name = Map.findWithDefault [] name callsByName

-- | Find the reallocations in a function with the pointer they are given and
-- the structs in that memory ('Nothing' if we don't know them). If the function
-- got the pointer from a caller, we look at it in the caller.
movedIn :: Env -> Fn -> [(C.Node (Lexeme Text), Maybe (Set Text))]
movedIn env fn =
    [ (arg, held)
    | Fix (FunctionCall f args) <- subnodes (fnBody fn)
    , Just k <- [name f >>= (`Map.lookup` envReallocs env)]
    , Just arg <- [stripped <$> lookup k (zip [0 ..] args)]
    , not (isNullptr arg)
    , held <- case resolveType env <$> typeOfExpr env (fnTypes fn) arg of
        Just t | ctName t /= "void" -> [ Just (structsWithin env (Set.singleton (ctName t))) | ctPointers t == 1 ]
        _ | Just (Path v []) <- readPathOf arg, v `elem` fnParams fn, Set.notMember v (fnChanged fn) -> []
          | otherwise -> [Nothing]
    ]
  where
    name = \case
        Fix (VarExpr (L _ _ g)) | Map.notMember g (fnTypes fn) -> Just g
        f -> ctName . resolveType env <$> typeOfExpr env (fnTypes fn) f

-- | Pointer fields that store only null or a pointer into memory owned by a
-- sibling field of an enclosing struct. Maps @(enclosingStruct, fieldPath)@ to
-- that sibling field name. Every non-zero store must place both paths in the
-- same object, for example:
--
-- > x->part.inner = &x->owned->key;
--
-- Valid RHS forms also include the sibling pointer, an array in that pointee,
-- or a trivial accessor returning a pointer into the argument. The sibling
-- field must appear in 'onceFields'. Neither struct may be copied whole or
-- have the field addressed.
insideFields :: Env -> [Fn] -> Stores -> Set (Text, Text) -> Map (Text, [Text]) Text
insideFields env fns stores onces = Map.fromList
    [ (key, g)
    | (fld@(st, _), ss) <- Map.toList (stByField stores)
    , Set.notMember st copied
    , Set.notMember fld (stAddressed stores)
    , Map.notMember fld (stInitialised stores)
    , let shapes = [ shape s | s@(_, _, rhs) <- ss, not (zeroIn (stZeros stores) rhs) ]
    , Just ((key@(holder, _), g) : rest) <- [sequence shapes]
    , all (== (key, g)) rest
    , Set.notMember holder copied
    , Set.member (holder, g) onces
    ]
  where
    copied = structsWithin env (stCopied stores)
    shape (fn, lhs, rhs) = do
        Path x ls <- readPathOf lhs
        Path y rs <- into fn rhs
        let pre = map fst (takeWhile (uncurry (==)) (zip ls rs))
        fields <- traverse fieldName (drop (length pre) ls)
        Field g : _ <- Just (drop (length pre) rs)
        holder <- Map.lookup x (fnTypes fn) >>= \t -> foldM (pathStep env) t pre >>= structName env
        if x == y && not (null fields) then Just ((holder, fields), g) else Nothing
    fieldName = \case
        Field f -> Just f
        _       -> Nothing
    -- Extract the owning pointer field path for the pointee of @e@.
    into fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x >>= ownerPath
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) -> Map.lookup f accessors >>= \i -> lookup i (zip [0 ..] args) >>= into fn
        e' -> readPathOf e' >>= \p -> if isArray fn e' then ownerPath p else pointer p
    -- Peel off steps inside the pointed-to object, stopping at the last
    -- dereferenced field (requiring no further dereference afterwards).
    ownerPath (Path x steps) = case break (== Deref) (reverse steps) of
        (_, Deref : Field g : outer) -> Just (Path x (reverse (Field g : outer)))
        _                            -> Nothing
    pointer p@(Path _ steps) = case reverse steps of
        Field _ : _ -> Just p
        _           -> Nothing
    isArray fn e = maybe False (not . null . ctDims) (typeOfExpr env (fnTypes fn) e)
    -- Single-statement accessor functions returning a pointer into one
    -- unmodified parameter, mapped to that parameter's 0-based index.
    accessors = Map.fromList
        [ (fnName fn, i)
        | fn <- fns
        , Fix (CompoundStmt [Fix (Return (Just e))]) <- [fnBody fn]
        , Just (Path v steps) <- [inside fn e]
        , Deref `notElem` drop 1 steps
        , Set.notMember v (fnChanged fn)
        , Just i <- [elemIndex v (fnParams fn)]
        ]
    inside fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x
        e' -> readPathOf e' >>= \p -> if isArray fn e' || null (pathSteps p) then Just p else Nothing

functionsIn :: Env -> SameFacts -> Stores -> [Linked] -> Map Text (Set Text) -> Summaries -> Map Text Summary -> C.Node (Lexeme Text) -> [(Ctx Text, C.Node (Lexeme Text))]
functionsIn env same stores lists held effects done n@(Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ loc@(L _ _ name) params)) body ->
        let decayParam ty = case ctDims (resolveType env ty) of
                [_] -> let t' = resolveType env ty in t' { ctPointers = ctPointers t' + 1, ctDims = [] }
                _   -> ty
            own = [ (p, decayParam ty) | Just (p, ty) <- map (declType env) params ]
            ownTypes = Map.fromList own
            localTypes = Map.fromList (localsOf env (ownTypes <> envGlobals env) body)
            bodyNodes = subnodes body
            types = Map.unions [localTypes, ownTypes, envGlobals env]
            escaped = escapedVars env types body
            reached v = Set.member v escaped || Map.member v (envGlobals env)
            paths = Set.fromList [ p | e <- bodyNodes, Just p <- [placePathOf env types e], not (null (pathSteps p)) ]
                <> Set.fromList [ Path v [] | v <- Set.toList escaped <> [ g | Fix (VarExpr (L _ _ g)) <- bodyNodes, Map.member g (envGlobals env) ] ]
            places = [ (p, footprint env types reached (withoutOffsets p)) | p <- Set.toList paths ]
            -- Places without a path that may hold a pointer.
            unnamed =
                [ (e, foot)
                | e <- bodyNodes, isNothing (placePathOf env types e)
                , Just foot <- [unnamedFoot env types e]
                , holdsPointer (typeOfExpr env types e) ]
            steps = concatMap pathSteps (Set.toList paths) ++ [ indexStep env i | (e, _) <- unnamed, Fix (ArrayAccess _ i) <- subnodes e ]
            indices = Set.fromList [ i | Index i True <- steps ]
                <> Set.fromList [ v | IndexAt q <- steps, v <- pathVars q ]
                -- Arguments may be used as array indices inside callees.
                <> Set.fromList [ v | Fix (FunctionCall _ as) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- as, Map.member v types ]
            assigned = Set.fromList $
                [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- bodyNodes ]
                ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr] ]
            fixed = Set.fromList (map fst own) `Set.difference` assigned
            steppedBy o = Set.fromList [ v | Fix (UnaryExpr o' (Fix (VarExpr (L _ _ v)))) <- bodyNodes, o' == o ]
            onward = Set.filter (`Set.notMember` escaped) indices
                `Set.difference` Set.intersection (steppedBy C.UopIncr) (steppedBy C.UopDecr)
                `Set.difference` Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) op _) <- bodyNodes, op /= C.AopEq ]
            made = Map.fromList $
                [ (position e, ty) | e@(Fix FunctionCall{}) <- bodyNodes, Just t <- [typeOfExpr env types e], Just ty <- [pointee env t], ty /= "" ]
                ++ [ (position e, ty) | Fix (CastExpr cty e@(Fix FunctionCall{})) <- bodyNodes, Just ty <- [pointee env (typeOfDecl cty)], ty /= "" ]
            casts = Map.mapMaybe (\case { [c] -> Just c; _ -> Nothing }) $ Map.fromListWith (\a b -> nubOrd (a ++ b))
                [ (v, [c])
                | Fix (CastExpr cty (Fix (VarExpr (L _ _ v)))) <- bodyNodes
                , Just "" <- [Map.lookup v types >>= pointee env]
                , Just c <- [pointee env (typeOfDecl cty)], c /= ""
                ]
            withConstants =
                [ x
                | Fix (BinaryExpr a op b) <- bodyNodes, isJust (comparisonOf op)
                , (x, other) <- [(a, b), (b, a)]
                , isJust (constantOf env other) || isNullptr other
                ]
            nonPtr e = maybe True (\t -> let t' = resolveType env t in ctPointers t' == 0 && null (ctDims t')) (typeOfExpr env types e)
            withPaths =
                [ x
                | Fix (BinaryExpr a op b) <- bodyNodes, isJust (comparisonOf op)
                , nonPtr a, nonPtr b
                , x <- [a, b]
                ]
            pairedBuf q = case reverse (pathSteps q) of
                Field f : pre -> case Map.lookup (pathRoot q) types >>= \t -> foldM (pathStep env) t (reverse pre) >>= structName env of
                    Just st -> any ((== f) . fpBuffer) (Map.findWithDefault [] st (envPairs env))
                    Nothing -> False
                _ -> False
            -- Values compared against constants, other paths, or tested as
            -- conditions: non-pointer param/global paths, bare pointer params,
            -- paired buffer pointer fields (null-tested as 0), and
            -- single-assignment call-result locals.
            compared = nubOrd
                [ (canonical q, numberFoot env types reached (sfKept same) (canonical q))
                | x <- withConstants ++ withPaths ++ concatMap tested (conditions body)
                , Just q <- [readPathOf (stripped x)]
                , Map.member (pathRoot q) ownTypes || Map.member (pathRoot q) (envGlobals env) || result q
                , maybe True (\t -> ctPointers (resolveType env t) == 0 || (null (pathSteps q) && Map.member (pathRoot q) ownTypes) || pairedBuf q || result q) (typeOfExpr env types x)
                ]
            declInits = Map.toList (Map.fromListWith (++) [ (v, [mInit]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) mInit) <- bodyNodes ])
            result q = null (pathSteps q) && Set.member (pathRoot q) results
            -- Single-assignment local holding one call's result (outside loops
            -- so iterations can't overwrite it), keeping exit paths distinct by
            -- return value.
            results = Set.fromList
                [ v
                | (v, [Just ini]) <- declInits
                , Fix FunctionCall{} <- [stripped ini]
                , Set.notMember v changed
                , Set.notMember v looped
                ]
            -- Locals declared once with an initialiser and never reassigned or
            -- address-taken; 'once' additionally excludes loop-local decls.
            onceAll =
                [ (v, ini)
                | (v, [Just ini]) <- declInits
                , Set.notMember v changed
                ]
            once = [ x | x@(v, _) <- onceAll, Set.notMember v looped ]
            looped = Set.fromList
                [ v
                | Fix nd <- bodyNodes
                , inner <- case nd of
                    WhileStmt _ b   -> [b]
                    DoWhileStmt b _ -> [b]
                    ForStmt _ _ _ b -> [b]
                    _               -> []
                , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- subnodes inner
                ]
            changed = Set.fromList $
                [ v | Fix (AssignExpr lhs _ _) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- [stripped lhs] ]
                ++ [ v | Fix (UnaryExpr o x) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
                ++ [ v | Fix (UnaryExpr C.UopAddress x) <- bodyNodes, Just v <- [addressedRoot isPtrVar x] ]
            isPtrVar v = maybe True (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v types)
            callsIn e = case stripped e of
                call@(Fix FunctionCall{}) -> [position call]
                Fix (TernaryExpr _ a b)   -> callsIn a ++ callsIn b
                _                         -> []
            feet = Map.fromList [ (p, numberFoot env types reached (sfKept same) p) | e <- bodyNodes, Just p <- [readPathOf e, placePathOf env types e] ]
            canonical = canonicalFor env same name types body
            ctx = Ctx
                { cxEnv = env
                , cxTypes = Map.map (resolveType env) types
                , cxLocals = Map.keysSet localTypes
                , cxParams = map fst own
                , cxOnward = onward
                , cxFixed = fixed
                , cxResult = Set.fromList
                    [ v
                    | Fix (Return (Just e)) <- bodyNodes
                    , isNothing (returnedValue env e)
                    , Fix (VarExpr (L _ _ v)) <- [stripped e]
                    , v `elem` map fst once
                    ]
                , cxCalled = Nothing
                , cxResults = [ (pos, v) | (v, ini) <- onceAll, Set.member v indices || Set.notMember v looped, pos <- callsIn ini ]
                , cxIndices = indices
                , cxName = name
                , cxLoc = loc
                , cxEffects = effects
                , cxDone = done
                , cxPlaces = places
                , cxUnnamed = unnamed
                , cxCopiers = Map.empty
                , cxMoving = or [ True | IndexAt{} <- steps ]
                , cxEscaped = escaped
                , cxHolds = held
                , cxMade = made
                , cxCalls = Map.fromList
                    [ (position e, (showNodePlain f, line, args))
                    | e@(Fix (FunctionCall f args)) <- bodyNodes, Just (L (C.AlexPn _ line _) _ _) <- [getLexeme e] ]
                , cxCallees = [ (f, args) | Fix (FunctionCall f args) <- bodyNodes ]
                , cxGiven = Map.empty
                , cxSteps = Map.empty
                , cxCasts = casts
                , cxCompared = compared
                , cxLeast = Map.empty
                , cxKnownAt = Map.empty
                , cxKnown = Nothing
                , cxNotNull = const Set.empty
                , cxReturned = const False
                , cxSteady = Set.empty
                , cxFeet = feet
                , cxKept = sfKept same
                , cxZeros = sfZeros same
                , cxKeeps = sfKeeps same
                , cxSameEnds = sfSameEnds same
                , cxHolders = Map.empty
                , cxOthers = []
                , cxClient = ClientFrees Set.empty Set.empty
                , cxCanonical = canonical
                , cxUnlinks =
                    [ (j, k, lk)
                    | (lk, h, x) <- unlinksIn env (releasedAt effects) lists types body
                    , Just j <- [elemIndex h (map fst own)], Just k <- [elemIndex x (map fst own)]
                    ]
                , cxDetaches =
                    [ (j, k, lk)
                    | (lk, h, x) <- detachesIn env stores lists types body
                    , Just j <- [elemIndex h (map fst own)], Just k <- [elemIndex x (map fst own)]
                    ]
                , cxEnds = Set.empty
                , cxCounted = []
                , cxLinked = []
                , cxLinks = Set.empty
                , cxOnce = Set.empty
                , cxInside = Map.empty
                , cxReports = True
                , cxSelf = Map.empty
                , cxFlagged = []
                , cxBreaks = []
                , cxUncounted = []
                , cxLetGo = []
                , cxChains = []
                , cxUniqueFields = Map.empty
                , cxTrims = []
                , cxAsks = Map.empty
                , cxSettled = (Set.fromList (map fst own) <> Map.keysSet localTypes) `Set.difference` changed `Set.difference` looped
                , cxSwept = []
                , cxHolding = Map.empty
                , cxNodes = []
                , cxOffList = Set.empty
                , cxExternal = Set.empty
                , cxConstPs = Map.empty
                , cxPopPairs = Map.empty
                , cxPopCounts = Set.empty
                , cxBound = Map.empty
                , cxSpecs = Set.empty
                , cxCbParams = Map.empty
                , cxKnownFns = Set.empty
                }
        in [(ctx, n)]
    FunctionDefn{} -> []
    _ -> concatMap (functionsIn env same stores lists held effects done) (toList node)

-- | Map each struct name to all non-pointer field types it transitively
-- contains by value.
heldTypes :: Env -> Map Text (Set Text)
heldTypes env = Map.fromList [ (st, go Set.empty [st]) | st <- Map.keys (envStructs env) ]
  where
    go seen [] = seen
    go seen (s : rest) =
        let inner = [ ctName t | ft <- maybe [] Map.elems (Map.lookup s (envStructs env)), let t = resolveType env ft, ctPointers t == 0 ]
            new = filter (`Set.notMember` seen) inner
        in go (seen <> Set.fromList new) (new ++ rest)

-- | Collect all branch, loop, and ternary condition expressions in @body@.
conditions :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
conditions body = concat
    [ case n of
        IfStmt c _ _      -> [c]
        WhileStmt c _     -> [c]
        DoWhileStmt _ c   -> [c]
        ForStmt _ c _ _   -> [c]
        TernaryExpr c _ _ -> [c]
        _                 -> []
    | Fix n <- subnodes body ]

-- | Collect atomic subexpressions tested directly (not via a relational
-- operator) within a condition.
tested :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
tested c@(Fix n) = case n of
    ParenExpr x                                  -> tested x
    UnaryExpr C.UopNot x                         -> tested x
    BinaryExpr a C.BopAnd b                      -> tested a ++ tested b
    BinaryExpr a C.BopOr b                       -> tested a ++ tested b
    BinaryExpr _ op _ | isJust (comparisonOf op) -> []
    _                                            -> [c]

-- | Compute the memory footprint of an lvalue that has no path from the type of
-- what it's in, or 'Nothing' for other expressions.
unnamedFoot :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe [Loc]
unnamedFoot env types (Fix node) = case node of
    PointerAccess x (L _ _ f) -> Just (from x [Deref, Field f])
    MemberAccess x (L _ _ f)  -> Just (from x [Field f])
    UnaryExpr C.UopDeref x    -> Just (from x [Deref])
    ArrayAccess x _           -> Just (from x [wildIndex])
    _                         -> Nothing
  where
    from x = footprint env (maybe id (Map.insert "@") (typeOfExpr env types x) types) (const False) . Path "@"

-- | Identify pure lookup functions and the transitive set of memory
-- locations they read. A lookup performs no assignments or
-- increments/decrements and calls only other lookups, so repeated calls
-- with the same arguments return the same value unless a read location is
-- modified in between.
lookups :: Env -> [C.Node (Lexeme Text)] -> Map Text [Loc]
lookups env nodes = Map.map nubOrd (reading (Map.map own pure'))
  where
    fns = functions env nodes
    -- Exclude duplicate function names (e.g. per-platform definitions).
    byName = Map.mapMaybe id (Map.fromListWith (\_ _ -> Nothing) [ (fnName fn, Just fn) | fn <- fns ])
    pure' = settle (Map.filter (\fn -> not (any stores (subnodes (fnBody fn)))) byName)
    stores (Fix n) = case n of
        AssignExpr{}                                    -> True
        UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> True
        _                                               -> False
    calls fn = [ case f of { Fix (VarExpr (L _ _ g)) | Map.notMember g (fnTypes fn) -> Just g; _ -> Nothing } | Fix (FunctionCall f _) <- subnodes (fnBody fn) ]
    settle set =
        let set' = Map.filter (all (maybe False (`Map.member` set)) . calls) set
        in if Map.size set' == Map.size set then set else settle set'
    own fn = concat
        [ foot
        | e <- subnodes (fnBody fn)
        , foot <- case placePathOf env (fnTypes fn) e of
            Just p | not (null (pathSteps p)) || isGlobalOf fn (pathRoot p) -> [footprint env (fnTypes fn <> envGlobals env) (const True) (withoutOffsets p)]
                   | otherwise -> []
            Nothing -> toList (unnamedFoot env (fnTypes fn) e)
        ]
    isGlobalOf fn v = Map.member v (envGlobals env) && v `notElem` fnParams fn && declCount (fnBody fn) v == 0
    -- Propagate read footprints transitively across calls to other lookups.
    reading footprints =
        let footprints' = Map.mapWithKey (\g r -> nubOrd (r ++ concat [ Map.findWithDefault [] h footprints | Just fn <- [Map.lookup g pure'], Just h <- calls fn ])) footprints
        in if footprints' == footprints then footprints else reading footprints'

-- | Collect 0-based parameter indices with @const@-qualified pointee types
-- for every function prototype (including callback typedefs).
constParamsOf :: [C.Node (Lexeme Text)] -> Map Text (Set Int)
constParamsOf nodes = Map.fromListWith Set.intersection
    [ (name, Set.fromList [ k | (k, p) <- zip [0 ..] ps, isConstParam p ])
    | node <- nodes
    , Fix (FunctionPrototype _ (L _ _ name) ps) <- declSubnodes node
    ]
  where
    isConstParam p = case unFix (unwrapParam p) of
        VarDecl ty _ dims -> if null dims then isConstPtr ty else isConstInner ty
        _                 -> False
    isConstPtr (Fix t) = case t of
        TyConst u    -> isConstPtr u
        TyNonnull u  -> isConstPtr u
        TyNullable u -> isConstPtr u
        TyOwner u    -> isConstPtr u
        TyPointer u  -> isConstInner u
        _            -> False
    isConstInner (Fix t) = case t of
        TyConst _    -> True
        TyNonnull u  -> isConstInner u
        TyNullable u -> isConstInner u
        TyOwner u    -> isConstInner u
        _            -> False

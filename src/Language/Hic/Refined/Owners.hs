{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Ownership tracking for reference-counted objects ('Counted'): each object
-- is created for a specific holder and must be released from that same holder.
-- The buffer-size check assumes the count is at least 1 at every release site,
-- which holds if the object was created for that holder and not already
-- released (a duplicate release either sees the object's flag already set or
-- uses freed memory, which the lifetimes check catches). This module verifies
-- that creation and release agree on the holder.
module Language.Hic.Refined.Owners
    ( ownerBreaks
    ) where

import           Control.Monad                         (foldM, guard)
import           Data.Fix                              (Fix (..))
import           Data.List                             (elemIndex, inits, tails)
import           Data.Map.Strict                       (Map)
import qualified Data.Map.Strict                       as Map
import           Data.Maybe                            (isJust, listToMaybe)
import           Data.Set                              (Set)
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Cimple                       (Lexeme (..), NodeF (..))
import qualified Language.Cimple                       as C
import           Language.Cimple.Pretty                (showNodePlain)
import           Language.Hic.Core.Errors              (CountBreak (..))
import           Language.Hic.Refined.BufferSize       (Counted (..))
import           Language.Hic.Refined.BufferSize.Env   (CType (..), Env (..),
                                                        isNullptr, stripped,
                                                        structsAround, subnodes,
                                                        typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths (Path (..), Step (..),
                                                        readPathOf)
import           Language.Hic.Refined.SameObjects      (Fn (..), Stores (..),
                                                        byteCopiers, copiedArgs,
                                                        pathStep, structName,
                                                        zeroIn)

type Node = C.Node (Lexeme Text)

-- | Owner field relative to the object location: a sibling field on the same
-- struct ('Own') or a field on an enclosing parent struct ('Parent'). Both
-- constructors store @(structName, fieldName)@.
data Owner
    = Own Text Text
    | Parent Text Text
    deriving (Show, Eq, Ord)

-- | Find nodes (calls, stores, @&@, or initialisers) that may release a
-- counted object from a different holder than created it, grouped by function.
-- Each entry is @(node, shownExpr, spec, reason)@. Releasers must pass an
-- object field and a lifetime-fixed holder field (in @kept@) on the same or
-- enclosing struct. Non-zero stores to the object field must call the maker
-- directly with that holder, except heap arrays in @onces@. Structs with a
-- parent owner can only be whole-assigned from zeros or another slot under the
-- same parent holder, and can't be byte-copied.
ownerBreaks :: Env -> Set (Text, Text) -> Set (Text, Text) -> (Text -> Bool) -> [Fn] -> Stores -> [Counted] -> Map (Maybe Text) [(Node, Text, Counted, CountBreak)]
ownerBreaks env kept onces seen fns stores counted = Map.fromListWith (++)
    [ (name, [(n, shown, cn, how)]) | cn <- counted, (name, n, shown, how) <- breaksOf cn ]
  where
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    copiers = byteCopiers fns
    calls = Map.fromListWith (++)
        [ (g, [(fn, call, args)])
        | fn <- fns, call@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- subnodes (fnBody fn) ]
    callsOf g = Map.findWithDefault [] g calls

    typeAt fn (Path v steps) = Map.lookup v (fnTypes fn) >>= \t -> foldM (pathStep env) t steps
    structAt fn p = typeAt fn p >>= structName env

    -- Initialiser of a non-param local with one init decl, not in fnChanged.
    onlyValue fn x
        | x `elem` fnParams fn || Set.member x (fnChanged fn) = Nothing
        | otherwise = case [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ x') [])) (Just e)) <- subnodes (fnBody fn), x' == x ] of
            [e] -> Just e
            _   -> Nothing

    -- Steps deref v once and stay inside v's struct or inline/onces arrays.
    inside fn v = \case
        steps@(Deref : rest) -> Deref `notElem` rest && and
            [ maybe False (\t -> not (null (ctDims t)) || maybe False (\st -> Set.member (st, a) onces) (structAt fn (Path v pre))) (typeAt fn (Path v (pre ++ [Field a])))
            | (pre, Field a : next : _) <- zip (inits steps) (tails steps), isIndex next ]
        _ -> False

    -- Find the unchanged variable @v@ containing the subobject addressed by @e@
    -- through single-assignment locals.
    pointsUnder fn = go Set.empty
      where
        go visited e = case stripped e of
            Fix (UnaryExpr C.UopAddress x) -> do
                Path v steps <- readPathOf x
                guard (inside fn v steps && Set.notMember v (fnChanged fn))
                Just v
            Fix (VarExpr (L _ _ x)) | Set.notMember x visited -> onlyValue fn x >>= go (Set.insert x visited)
            _ -> Nothing

    -- Unchanged parameter that @e@ aliases through single-assignment locals.
    paramOf fn = go Set.empty
      where
        go visited e = case stripped e of
            Fix (VarExpr (L _ _ x))
                | x `elem` fnParams fn, Set.notMember x (fnChanged fn) -> Just x
                | Set.notMember x visited -> onlyValue fn x >>= go (Set.insert x visited)
            _ -> Nothing

    -- True if pointer @e@ points within the object of variable @t@ (directly
    -- or via @rel@).
    under rel fn e t = pointsUnder fn e == Just t
        || maybe False (\c -> Set.member (fnName fn, c, t) rel) (paramOf fn e)

    -- Greatest fixed point of @(fn, childParam, parentParam)@ triples for
    -- functions with all call sites visible (@seen@) where every call passes a
    -- pointer under @parentParam@'s object as @childParam@.
    underRel = settle (Set.fromList
        [ (fnName g, c, t)
        | g <- fns, seen (fnName g)
        , c <- fnParams g, t <- fnParams g, c /= t
        , Set.notMember c (fnChanged g), Set.notMember t (fnChanged g)
        , isJust (typeAt g (Path c [Deref]) >>= structName env)
        , isJust (typeAt g (Path t [Deref]) >>= structName env)
        ])
    settle rel =
        let rel' = Set.filter (holds rel) rel
        in if rel' == rel then rel else settle rel'
    holds rel (g, c, t) = case Map.lookup g byName of
        Just fn | Just i <- elemIndex c (fnParams fn), Just j <- elemIndex t (fnParams fn) ->
            not (null (callsOf g)) && and
                [ maybe False (\(ac, at) -> maybe False (under rel caller ac) (variable caller at)) ((,) <$> lookup i (zip [0 ..] args) <*> lookup j (zip [0 ..] args))
                | (caller, _, args) <- callsOf g ]
        _ -> False
    variable fn e = case stripped e of
        Fix (VarExpr (L _ _ v)) | Set.notMember v (fnChanged fn) -> Just v
        _                                                        -> Nothing

    -- Path read by @e@, looking through single-assignment locals.
    placeRead fn = go Set.empty
      where
        go visited e = case stripped e of
            Fix (VarExpr (L _ _ x)) | Set.notMember x visited, Just e' <- onlyValue fn x -> go (Set.insert x visited) e'
            e'                                                                           -> readPathOf e'

    -- Get the value of a local variable that is only compared with null apart
    -- from this one use.
    keptFirst fn e = case stripped e of
        Fix (VarExpr (L _ _ x))
            | Just e' <- onlyValue fn x
            , length [ () | Fix (VarExpr (L _ _ x')) <- subnodes (fnBody fn), x' == x ] == 1 + length (nullTests fn x) -> Just e'
        _ -> Nothing
    nullTests fn x =
        [ ()
        | Fix (BinaryExpr a op b) <- subnodes (fnBody fn), op `elem` [C.BopEq, C.BopNe]
        , (v, n) <- [(a, b), (b, a)], isNullptr n, Fix (VarExpr (L _ _ x')) <- [stripped v], x' == x ]

    -- Splits a path ending in a field (possibly followed by array indices)
    -- into @(root, prefixSteps, fieldName)@.
    keptIn (Path r steps) = case break isField (reverse steps) of
        (indices, Field f : pre) | all isIndex indices -> Just (r, reverse pre, f)
        _                                              -> Nothing
    isField = \case
        Field _ -> True
        _       -> False
    isIndex = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

    -- Infer @((struct, objField), owner)@ from the object storage path and
    -- holder path at creation or release.
    ownerOf fn place holder extra = do
        (r, pre, f) <- keptIn place
        st <- structAt fn (Path r pre)
        let own g = do
                guard (Set.member (st, g) kept && Set.notMember r (fnChanged fn))
                Just ((st, f), Own st g)
        case holder of
            Just (Path r' steps)
                | r' == r, Just (Field g : pre') <- Just (reverse steps), reverse pre' == pre -> own g
                -- Holder passed as a plain variable that @fn@ also stores into
                -- a sibling field of the same struct.
                | null steps, g : _ <- [ g | (Path x st', v) <- extra, x == r, v == r', Just (Field g : pre') <- [Just (reverse st')], reverse pre' == pre ] -> own g
                | [Deref, Field g] <- steps, pre == [Deref], r' /= r -> do
                    parent <- structAt fn (Path r' [Deref])
                    guard (Set.member (parent, g) kept)
                    guard (under underRel fn (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar r))) r')
                    Just ((st, f), Parent parent g)
            _ -> Nothing

    -- Assignments to path in fn (any assign op) that all store the same
    -- unchanged var.
    variableStores fn =
        [ (p, v)
        | (p, Just v) <- assigned
        , all ((== Just v) . snd) [ a | a@(p', _) <- assigned, p' == p ]
        ]
      where
        assigned =
            [ (p, variable fn rhs)
            | Fix (AssignExpr lhs _ rhs) <- subnodes (fnBody fn)
            , Just p <- [readPathOf lhs]
            ]

    paramAt name decides = do
        fn <- Map.lookup name byName
        listToMaybe
            [ i
            | Fix (ExprStmt (Fix (UnaryExpr o x))) <- subnodes (fnBody fn), o == decides
            , Just (Path h _) <- [readPathOf x]
            , Just i <- [elemIndex h (fnParams fn)]
            ]

    breaksOf cn = case (paramAt (cnMaker cn) C.UopIncr, paramAt (cnReleaser cn) C.UopDecr) of
        (Just madeFor, Just droppedFrom) -> sites cn madeFor droppedFrom
        _                                -> []

    sites cn madeFor droppedFrom =
        [ (Just (fnName fn), call, shown x, NotCounted)
        | (fn, call, x, Nothing) <- releases ]
        ++ [ (Just (fnName fn), call, shown x, OtherHolder)
           | (fn, call, x, Just (key, owner)) <- releases
           , Map.lookup key owners /= Just owner ]
        ++ [ (Just (fnName fn), call, shown call, NotCounted)
           | (fn, call, _) <- callsOf (cnMaker cn)
           , call `notElem` [ c | (_, _, c, _, _) <- adds ] ]
        ++ [ (mFn, n, shown lhs, how)
           | (key, owner) <- Map.toList owners
           , (mFn, n, lhs, how) <- storeBreaks key owner ]
        ++ [ (Just (fnName fn), n, shown lhs, MayMove)
           | st <- Set.toList (structsAround env (Set.fromList [ st | ((st, _), Parent{}) <- Map.toList owners ]))
           , (fn, n, lhs) <- moves st ]
      where
        usedAsValue = not (seen (cnMaker cn) && seen (cnReleaser cn))
        releases =
            [ (fn, call, x, if usedAsValue then Nothing else owned)
            | (fn, call, args) <- callsOf (cnReleaser cn)
            , Just x <- [lookup (cnObjectAt cn) (zip [0 ..] args)]
            , let owned = do
                    place <- placeRead fn x
                    holder <- lookup droppedFrom (zip [0 ..] args)
                    ownerOf fn place (readPathOf (stripped holder)) []
            ]
        adds =
            [ (fn, n, call, lhs, owned)
            | fn <- fns
            , n@(Fix (AssignExpr lhs C.AopEq rhs)) <- subnodes (fnBody fn)
            , call@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- [maybe (stripped rhs) stripped (keptFirst fn rhs)]
            , g == cnMaker cn
            , let owned = do
                    place <- readPathOf lhs
                    holder <- lookup madeFor (zip [0 ..] args)
                    ownerOf fn place (readPathOf (stripped holder)) (variableStores fn)
            ]
        -- Map object fields to an 'Owner' inferred from release sites. If
        -- releases disagree, use the creation owner and report conflicting
        -- releases.
        owners = Map.mapMaybeWithKey pick (Map.fromListWith Set.union [ (key, Set.singleton o) | (_, _, _, Just (key, o)) <- releases ])
          where
            pick key os = case Set.toList os of
                [o] -> Just o
                _   -> case Set.toList (Set.fromList [ o | (_, _, _, _, Just (key', o)) <- adds, key' == key ]) of
                    [o] | Set.member o os -> Just o
                    _                     -> Nothing
        -- Reports non-zero stores to an owned field that are not matching
        -- maker calls (or 'onceFields' array allocations), address-taking
        -- (@&@), and non-zero initialisers not already covered by an
        -- assignment store.
        storeBreaks key owner =
            [ (Just (fnName fn), n, lhs, how)
            | fn <- fns
            , n@(Fix (AssignExpr lhs _ rhs)) <- subnodes (fnBody fn)
            , Just place <- [readPathOf lhs]
            , Just (r, pre, f) <- [keptIn place]
            , fmap (\st -> (st, f)) (structAt fn (Path r pre)) == Just key
            , not (zeroIn (stZeros stores) rhs)
            , Just how <- [case [ owned | (_, n', _, _, owned) <- adds, n' == n ] of
                    [Just (_, owner')] | owner' == owner -> Nothing
                    [_]                                  -> Just OtherHolder
                    -- In onces, skip unless it's a single-pointer store (ptr depth 1).
                    _ | fmap ctPointers (typeAt fn place) /= Just 1, Set.member key onces -> Nothing
                    _                                    -> Just NotCounted]
            ]
            ++ [ (Just (fnName fn), n, x, NotCounted)
               | fn <- fns
               , n@(Fix (UnaryExpr C.UopAddress x)) <- subnodes (fnBody fn)
               , Just (r, pre, f) <- [readPathOf x >>= keptIn]
               , fmap (\st -> (st, f)) (structAt fn (Path r pre)) == Just key
               ]
            ++ [ (mFn, val, val, NotCounted)
               | (mFn, val) <- Map.findWithDefault [] key (stInitialised stores)
               , val `notElem` [ rhs | (fn', _, rhs) <- Map.findWithDefault [] key (stByField stores), Just (fnName fn') == mFn ]
               ]
        -- Whole-struct assignments to @st@ not proved to share the same parent
        -- holder, plus byte-copy calls targeting @st@.
        moves st =
            [ (fn, n, lhs)
            | (fn, lhs, rhs) <- Map.findWithDefault [] st (stWhole stores)
            , not (zeroIn (stZeros stores) rhs)
            , n <- [ n | n@(Fix (AssignExpr lhs' _ _)) <- subnodes (fnBody fn), lhs' == lhs ]
            , not (sameHolder fn lhs rhs)
            ]
            -- Byte-copy calls (e.g. @memcpy@/@memmove@) into @st@ may also
            -- cross holders.
            ++ [ (fn, call, to)
               | fn <- fns
               , call@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- subnodes (fnBody fn)
               , (i, _) <- copiedArgs copiers g
               , Just to <- [lookup i (zip [0 ..] args)]
               , (typeOfExpr env (fnTypes fn) (stripped to) >>= \t -> pathStep env t Deref >>= structName env) == Just st
               ]
        -- Check that @lhs@ and @rhs@ share a parent object: either the same
        -- variable or two parameters that always receive pointers under a
        -- common object.
        sameHolder fn lhs rhs = case (holderOf fn lhs, holderOf fn rhs) of
            (Just (Left a), Just (Left b)) -> a == b
            (Just (Right p), Just (Right q)) ->
                seen (fnName fn) && not (null (callsOf (fnName fn))) && and
                    [ maybe False (\(a, b) -> isJust (pointsUnder caller a) && pointsUnder caller a == pointsUnder caller b
                                             || or [ under underRel caller a t && under underRel caller b t | t <- fnParams caller ])
                        ((,) <$> (elemIndex p (fnParams fn) >>= \i -> lookup i (zip [0 ..] args)) <*> (elemIndex q (fnParams fn) >>= \j -> lookup j (zip [0 ..] args)))
                    | (caller, _, args) <- callsOf (fnName fn) ]
            _ -> False
        holderOf fn e = readPathOf (stripped e) >>= \case
            Path v [Deref]
                | Just t <- pointsUnder fn (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))) -> Just (Left t)
                | Just p <- paramOf fn (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))) -> Just (Right p)
            Path v steps | inside fn v steps, length steps > 1, Set.notMember v (fnChanged fn) -> Just (Left v)
            _ -> Nothing
        shown = showNodePlain

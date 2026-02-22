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

import           Control.Monad                           (foldM, guard)
import           Data.Fix                                (Fix (..))
import           Data.List                               (elemIndex, inits,
                                                          tails)
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (isJust, listToMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Cimple.Pretty                  (showNodePlain)
import           Language.Hic.Core.Errors                (CountBreak (..))
import           Language.Hic.Refined.BufferSize         (Counted (..))
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          stripped, subnodes,
                                                          typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          readPathOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import           Language.Hic.Refined.SameObjects        (Fn (..), Stores (..),
                                                          pathStep, structName,
                                                          zeroIn)

type Node = C.Node (Lexeme Text)

-- | Identifies the field holding an object's owner relative to where the
-- object is stored: either a sibling field on the same struct ('Own') or a
-- field on an enclosing parent struct that contains the object's struct
-- ('Parent'). Both constructors carry @(structName, fieldName)@.
data Owner
    = Own Text Text
    | Parent Text Text
    deriving (Show, Eq, Ord)

-- | Finds statements that may release a counted object from a different holder
-- than the one it was created for, grouped by function name. Each entry gives
-- the offending AST node, a plain-text rendering of the object or target
-- expression, the 'Counted' specification, and the 'CountBreak' reason.
--
-- Every call to the releaser must pass an object read from a struct field
-- alongside a holder read from a field fixed for its struct's lifetime
-- ('sfKept'), either on the same struct or on an enclosing parent struct.
-- Every non-zero store to the object field must be a direct call to the maker
-- with the same holder (except allocating a heap array of objects stored in a
-- field from 'onceFields'). Any struct with a 'Parent' owner may only be
-- assigned whole from zeros or from another slot under the same parent
-- holder, and must not be byte-copied.
ownerBreaks :: Env -> Set (Text, Text) -> Set (Text, Text) -> (Text -> Bool) -> [Fn] -> Stores -> [Counted] -> Map Text [(Node, Text, Counted, CountBreak)]
ownerBreaks env kept onces seen fns stores counted = Map.fromListWith (++)
    [ (name, [(n, shown, cn, how)]) | cn <- counted, (name, n, shown, how) <- breaksOf cn ]
  where
    byName = Map.fromList [ (fnName fn, fn) | fn <- fns ]
    calls = Map.fromListWith (++)
        [ (g, [(fn, call, args)])
        | fn <- fns, call@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- subnodes (fnBody fn) ]
    callsOf g = Map.findWithDefault [] g calls

    typeAt fn (Path v steps) = Map.lookup v (fnTypes fn) >>= \t -> foldM (pathStep env) t steps
    structAt fn p = typeAt fn p >>= structName env

    -- Initializer of a non-parameter local declared once and never modified or
    -- address-taken.
    onlyValue fn x
        | x `elem` fnParams fn || Set.member x (fnChanged fn) = Nothing
        | otherwise = case [ e | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ x') [])) (Just e)) <- subnodes (fnBody fn), x' == x ] of
            [e] -> Just e
            _   -> Nothing

    -- Checks that @steps@ dereference @v@ once and stay within @v@'s struct
    -- and any inline or exclusively owned ('onceFields') arrays under it.
    inside fn v = \case
        steps@(Deref : rest) -> Deref `notElem` rest && and
            [ maybe False (\t -> not (null (ctDims t)) || maybe False (\st -> Set.member (st, a) onces) (structAt fn (Path v pre))) (typeAt fn (Path v (pre ++ [Field a])))
            | (pre, Field a : next : _) <- zip (inits steps) (tails steps), isIndex next ]
        _ -> False

    -- Finds the unchanged variable @v@ whose object contains the subobject
    -- addressed by @e@, following single-assignment locals.
    pointsUnder fn e = case stripped e of
        Fix (UnaryExpr C.UopAddress x) -> do
            Path v steps <- readPathOf x
            guard (inside fn v steps && Set.notMember v (fnChanged fn))
            Just v
        Fix (VarExpr (L _ _ x)) -> onlyValue fn x >>= pointsUnder fn
        _ -> Nothing

    -- Unchanged parameter that @e@ aliases through single-assignment locals.
    paramOf fn e = case stripped e of
        Fix (VarExpr (L _ _ x))
            | x `elem` fnParams fn, Set.notMember x (fnChanged fn) -> Just x
            | otherwise -> onlyValue fn x >>= paramOf fn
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
    placeRead fn e = case stripped e of
        Fix (VarExpr (L _ _ x)) | Just e' <- onlyValue fn x -> placeRead fn e'
        e'                                                  -> readPathOf e'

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

    -- Infers @((struct, objField), owner)@ from the object's storage path and
    -- the holder path at a creation or release site.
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

    -- Plain assignments @path = var@ in @fn@ where @var@ is never modified.
    variableStores fn =
        [ (p, v)
        | Fix (AssignExpr lhs C.AopEq rhs) <- subnodes (fnBody fn)
        , Just p <- [readPathOf lhs]
        , Just v <- [variable fn rhs]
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
        [ (fnName fn, call, shown x, NotCounted)
        | (fn, call, x, Nothing) <- releases ]
        ++ [ (fnName fn, call, shown call, NotCounted)
           | (fn, call, _) <- callsOf (cnMaker cn)
           , call `notElem` [ c | (_, _, c, _, _) <- adds ] ]
        ++ [ (fnName fn, n, shown lhs, how)
           | (key, owner) <- Map.toList owners
           , (fn, n, lhs, how) <- storeBreaks key owner ]
        ++ [ (fnName fn, n, shown lhs, MayMove)
           | (_, Parent{}) <- Map.toList owners
           , st <- Set.toList (Set.fromList [ st | ((st, _), Parent{}) <- Map.toList owners ])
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
            , call@(Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args)) <- [stripped rhs]
            , g == cnMaker cn
            , let owned = do
                    place <- readPathOf lhs
                    holder <- lookup madeFor (zip [0 ..] args)
                    ownerOf fn place (readPathOf (stripped holder)) (variableStores fn)
            ]
        -- Maps each object-holding field to its 'Owner', inferred from release
        -- sites.
        owners = Map.fromList [ o | (_, _, _, Just o) <- releases ]
        -- Reports non-zero stores to an owned field that are not matching
        -- maker calls (or 'onceFields' array allocations), plus address-taking
        -- (@&@).
        storeBreaks key owner =
            [ (fn, n, lhs, how)
            | fn <- fns
            , n@(Fix (AssignExpr lhs _ rhs)) <- subnodes (fnBody fn)
            , Just place <- [readPathOf lhs]
            , Just (r, pre, f) <- [keptIn place]
            , fmap (\st -> (st, f)) (structAt fn (Path r pre)) == Just key
            , not (zeroIn (stZeros stores) rhs)
            , Just how <- [case [ owned | (_, n', _, _, owned) <- adds, n' == n ] of
                    [Just (_, owner')] | owner' == owner -> Nothing
                    [_]                                  -> Just OtherHolder
                    -- Storing the array pointer itself (not an individual
                    -- object pointer) into a 'onceFields' field.
                    _ | fmap ctPointers (typeAt fn place) /= Just 1, Set.member key onces -> Nothing
                    _                                    -> Just NotCounted]
            ]
            ++ [ (fn, n, x, NotCounted)
               | fn <- fns
               , n@(Fix (UnaryExpr C.UopAddress x)) <- subnodes (fnBody fn)
               , Just (r, pre, f) <- [readPathOf x >>= keptIn]
               , fmap (\st -> (st, f)) (structAt fn (Path r pre)) == Just key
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
               , Just (i, _) <- [Platform.copiesBytes g]
               , Just to <- [lookup i (zip [0 ..] args)]
               , (typeOfExpr env (fnTypes fn) (stripped to) >>= \t -> pathStep env t Deref >>= structName env) == Just st
               ]
        -- Checks that @lhs@ and @rhs@ lie under the same parent object (either
        -- the same variable, or two parameters whose call sites all pass
        -- pointers under a common object).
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

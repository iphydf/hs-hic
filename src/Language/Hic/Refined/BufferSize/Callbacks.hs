{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Callback registration and growing-field analysis. Tracks structs that store
-- a callback alongside companion values, and the functions that register them.
-- A struct is included only when every store to its callback fields is visible
-- (a parameter, a named function, or @nullptr@).
module Language.Hic.Refined.BufferSize.Callbacks
    ( registeredIn
    , growingFields
    , writtenStructs
    , callbackFields
    , fieldAt
    ) where

import           Data.Fix                                 (Fix (..))
import           Data.List                                (nub)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isJust, mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Integers (parseIntLiteral)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import           Language.Hic.Refined.SameObjects         (hasControl)

-- | Callback fields of each struct: non-array pointers (depth 1) to a function
-- type.
callbackFields :: Env -> Map Text (Set.Set Text)
callbackFields env = Map.filter (not . Set.null) $ Map.map callbacks (envStructs env)
  where
    callbacks fields = Map.keysSet (Map.filter isCallback fields)
    isCallback ft =
        let t = resolveType env ft
        in ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (envFunctions env)

-- | Extract @(base, structName, fieldName)@ from a struct field access
-- (@x->f@ or @x.f@), stripping enclosing parentheses.
fieldAt :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text, Text)
fieldAt env types (Fix node) = case node of
    ParenExpr x               -> fieldAt env types x
    PointerAccess b (L _ _ f) -> (\t -> (b, ctName t, f)) . resolveType env <$> typeOfExpr env types b
    MemberAccess b (L _ _ f)  -> (\t -> (b, ctName t, f)) . resolveType env <$> typeOfExpr env types b
    _                         -> Nothing

-- | Collect structs with fully tracked callback fields, functions that store a
-- callback with parameter values, and closed functions that store companion
-- values alone. Structs in @withBytes@ (written as raw bytes) are excluded.
--
-- External code that hic cannot see may still call a registration function,
-- but it can only pass functions it can name. Any function type with such
-- targets is open and ignored by 'envThrough', so for every callback hic
-- tracks, all registration stores are visible. Standalone value setters are
-- recorded only for functions in 'envClosed' (where all callers are visible);
-- otherwise the stored value is unknown.
registeredIn :: Env -> Set.Set Text -> [C.Node (Lexeme Text)] -> Registered
registeredIn env withBytes nodes = Registered
    { rdStructs = Map.withoutKeys structs unsafe
    , rdRegisters = Map.filter (not . null) (Map.fromListWith (++) [ (name, registers d) | d@(name, _, _, _, _, _, _, _) <- defns ])
    , rdAlone = Map.filter (not . null) (Map.fromListWith (++) [ (name, alone d) | d@(name, _, _, _, _, _, _, _) <- defns, closed name ])
    , rdNamed = Set.fromList
        [ g
        | d <- defns
        , (_, st, f, _, rhs) <- stores d
        , isCallbackOf st f
        , named d rhs
        , Fix (VarExpr (L _ _ g)) <- [unwrap rhs] ]
    , rdKept = Map.fromListWith (<>)
        [ (st, Set.singleton f)
        | (st, f) <- nub [ (st, f) | d <- defns, (_, st, f, _, _) <- stores d, not (isCallbackOf st f) ]
        , all (\d -> keptIn d st f) defns ]
    }
  where
    structs = Map.withoutKeys (callbackFields env) withBytes
    closed name = Set.member name (envClosed env)
    -- Precompute field stores and modified variables once per function body.
    defns =
        [ (name, ps, types, body, storesIn types body, assignedIn body, touchedIn body, declCountsIn body)
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns node
        , let ps = map fst (mapMaybe (declType env) params)
              types = typesIn env params body
        ]
    isCallbackOf st f = maybe False (Set.member f) (Map.lookup st structs)
    -- Assignments to fields of tracked structs within a function body.
    stores (_, _, _, _, sts, _, _, _) = sts
    storesIn types = concatMap (storeIn types) . subnodes
    storeIn types n =
        [ (b, st, f, op, rhs)
        | Fix (AssignExpr l op rhs) <- [n]
        , Just (b, st, f) <- [fieldAt env types l]
        , Map.member st structs ]
    -- The stores that are always made together: no call, jump or label comes
    -- between them.
    together types body =
        [ run
        | Fix (CompoundStmt ss) <- subnodes body
        , run <- runsOf ss
        , not (null run) ]
      where
        runsOf ss = case break hasControl ss of
            (before, _ : after) -> made before : runsOf after
            (before, [])        -> [made before]
        made ss = concat [ storeIn types e | Fix (ExprStmt e) <- ss ]
    -- 0-based index of an unmodified parameter (never assigned, incremented,
    -- decremented, shadowed, or address-taken in the body).
    paramOf (_, ps, _, _, _, assigned, touched, decls) e = case unwrap e of
        Fix (VarExpr (L _ _ v)) | v `notElem` assigned, Set.notMember v touched, Map.notMember v decls ->
            lookup v (zip ps [0 :: Int ..])
        _ -> Nothing
    -- Count every write, init, @++@, @--@ and @&@ on each variable (no nub, so
    -- we still see multiple writes to a local object pointer).
    assignedIn body =
        [ v
        | Fix n <- subnodes body
        , v <- case n of
            AssignExpr lhs _ _ -> [ v' | Fix (VarExpr (L _ _ v')) <- [stripped lhs] ]
            VarDeclStmt (Fix (VarDecl _ (L _ _ v') _)) (Just _) -> [v']
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [ v' | Fix (VarExpr (L _ _ v')) <- [stripped x] ]
            _ -> []
        ]
    touchedIn body = Set.fromList
        [ v
        | Fix n <- subnodes body
        , v <- case n of
            AssignExpr lhs op _ | op /= C.AopEq -> [ v' | Fix (VarExpr (L _ _ v')) <- [stripped lhs] ]
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [ v' | Fix (VarExpr (L _ _ v')) <- [stripped x] ]
            _ -> []
        ]
    declCountsIn body = Map.fromListWith (+)
        [ (v, 1 :: Int)
        | Fix (VarDecl _ (L _ _ v) _) <- subnodes body ]
    named (_, _, types, _, _, _, _, _) e = case unwrap e of
        Fix (VarExpr (L _ _ g)) -> Map.notMember g types && Map.member g (envFunctions env)
        _                       -> False
    -- Structs we can't track: compound or unknown callback stores,
    -- address-taken fields, non-zero whole-struct assigns or compound literals,
    -- and value declarations with non-zero initialisers.
    unsafe = structsWithin env $ Set.fromList $ concat
        [ [ st | (_, st, f, op, rhs) <- stores d, isCallbackOf st f
               , op /= C.AopEq || not (isNullptr rhs || named d rhs || isJust (paramOf d rhs)) ]
          ++ [ st' | Fix (UnaryExpr C.UopAddress x) <- subnodes body, Just (_, st, _) <- [fieldAt env types x]
                   , st' <- [st | Map.member st (envStructs env)]
                         ++ [ctName t | Just t <- [typeOfExpr env types x], ctPointers t == 0, Map.member (ctName t) (envStructs env)] ]
          ++ [ ctName t | Fix (AssignExpr l op rhs) <- subnodes body
                        , not (op == C.AopEq && isZeroValue env (Set.fromList ps <> Map.keysSet decls) rhs)
                        , Just t <- [typeOfExpr env types l], ctPointers t == 0, Map.member (ctName t) (envStructs env) ]
          ++ [ ctName t | Fix (CompoundLiteral ty ini) <- subnodes body, let t = resolveType env (typeOfDecl ty), ctPointers t == 0, Map.member (ctName t) (envStructs env), not (zeroInitialiser ini) ]
        | d@(_, ps, types, body, _, _, _, decls) <- defns ]
        ++ [ ctName t
           | node <- nodes
           , (ty, ini) <- [ (ty, ini) | Fix (VarDeclStmt (Fix (VarDecl ty _ _)) (Just ini)) <- subnodes node ]
                       ++ [ (ty, ini) | Fix (ConstDefn _ ty _ ini) <- subnodes node ]
           , let t = resolveType env (typeOfDecl ty)
           , ctPointers t == 0, Map.member (ctName t) (envStructs env)
           , not (zeroInitialiser ini) ]
    -- Registrations storing a callback parameter into either an object held in
    -- a variable or a slot @p->table[k]@ (where @p@ and @k@ are unmodified
    -- parameters), paired with companion parameter values always stored together
    -- with it into the same object.
    registers d@(name, ps, types, body, _, assigned, touched, decls) =
        [ (st, i, Map.fromList
            [ (v, j)
            | (b', st', v, C.AopEq, rhs') <- run, st' == st, same b b', not (isCallbackOf st v), Just j <- [paramOf d rhs']
            , closed name || ((st, v), j) `notElem` strays d ], slot)
        | run <- runs ++ map pure (stores d `without` concat runs)
        , (b, st, f, C.AopEq, rhs) <- run
        , isCallbackOf st f
        , Just i <- [paramOf d rhs]
        , Just slot <- [case unwrap b of
            Fix (VarExpr (L _ _ obj))
                | (if obj `elem` ps then 1 else 0) + length (filter (== obj) assigned) <= 1
                , Set.notMember obj touched
                , Map.findWithDefault 0 obj decls <= 1 -> Just Nothing
            Fix (ArrayAccess t ix) | Just _ <- tableOf d t, Just k <- paramOf d ix -> Just (Just k)
            _ -> Nothing]
        ]
      where
        runs = together types body
    -- @xs@ without one of each of @ys@. A store can be in the function twice.
    without = foldr List.delete
    -- Match a table field accessed through an unmodified pointer parameter.
    tableOf d t = case unwrap t of
        Fix (PointerAccess p _) -> paramOf d p
        _                       -> Nothing
    -- True if the function either never writes @st.f@ or writes it once via
    -- @=@ from an unmodified parameter alongside a callback registration on
    -- the same object.
    keptIn d st f = case [ (op, rhs) | (_, st', f', op, rhs) <- stores d, st' == st, f' == f ] of
        []          -> True
        [(op, rhs)] -> op == C.AopEq && isJust (paramOf d rhs) && or [ Map.member f vals | (st', _, vals, _) <- registers d, st' == st ]
        _           -> False
    -- Non-callback field stores from unmodified parameters that the function
    -- doesn't make together with a store of the callback in the same object.
    alone d = nub (strays d)
    strays d@(_, _, types, body, _, _, _, _) =
        [ ((st, v), j)
        | s@(_, st, v, C.AopEq, rhs) <- stores d `without` concatMap withCallback (together types body)
        , not (isCallback s)
        , Just j <- [paramOf d rhs]
        ]
    withCallback run = [ s | s@(b, st, _, _, _) <- run, or [ st == st' && same b b' | s'@(b', st', _, C.AopEq, _) <- run, isCallback s' ] ]
    isCallback (_, st, f, _, _) = isCallbackOf st f
    same x y = showNodePlain (unwrap x) == showNodePlain (unwrap y)

-- | Struct integer fields that never decrease ('envGrowing'): every update
-- increments the field or adds a non-negative integer literal, its address is
-- never taken, and no enclosing struct is assigned as a whole or written as
-- raw bytes (@withBytes@ and 'writtenStructs'). Potential wrap-around is checked separately via
-- field ranges.
growingFields :: Env -> Set.Set Text -> [C.Node (Lexeme Text)] -> Set.Set (Text, Text)
growingFields env withBytes nodes = Set.fromList
    [ (st, f)
    | (st, fields) <- Map.toList (envStructs env)
    , Set.notMember st replaced
    , (f, ft) <- Map.toList fields
    , isJust (integerType env ft)
    , Set.notMember (st, f) shrunk
    ]
  where
    bodies =
        [ (typesIn env params body, body)
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- functionDefns node
        ]
    shrunk = Set.fromList
        [ (st, f)
        | (types, body) <- bodies
        , Fix n <- subnodes body
        , (l, grows) <- case n of
            UnaryExpr C.UopIncr l -> [(l, True)]
            UnaryExpr o l | o `elem` [C.UopDecr, C.UopAddress] -> [(l, False)]
            AssignExpr l C.AopPlus k -> [(l, nonNegative k)]
            AssignExpr l C.AopEq (Fix (BinaryExpr x C.BopPlus k))
                | changesNothing l, changesNothing x, showNodePlain (unwrap l) == showNodePlain (unwrap x) -> [(l, nonNegative k)]
            AssignExpr l _ _ -> [(l, False)]
            _ -> []
        , not grows
        , Just (_, st, f) <- [fieldAt env types l]
        ]
    -- Find structs written as raw bytes or whole-assigned, plus any structs
    -- embedded by value inside.
    replaced = structsWithin env (withBytes <> writtenStructs env nodes <> Set.fromList
        [ ctName t
        | (types, body) <- bodies
        , Fix (AssignExpr l _ _) <- subnodes body
        , Just t <- [typeOfExpr env types l]
        , ctPointers t == 0, Map.member (ctName t) (envStructs env) ])
    nonNegative k = case unwrap k of
        Fix (LiteralExpr C.Int (L _ _ v)) -> maybe False (>= 0) (parseIntLiteral v)
        _                                 -> False

-- | Find structs that a library function writes to as bytes. The pointer may be
-- a local @void@ or byte pointer to the struct. We also count writes of zeros
-- because they make a number smaller.
writtenStructs :: Env -> [C.Node (Lexeme Text)] -> Set.Set Text
writtenStructs env nodes = Set.fromList
    [ ctName t
    | (types, _, _, calls) <- defns
    , (g, args) <- calls
    , (k, a) <- zip [0 ..] args, Set.member (g, k) writes
    , Just t <- [resolveType env <$> typeOfExpr env types (unwrap a)]
    , length (ctDims t) + ctPointers t == 1, Map.member (ctName t) (envStructs env)
    ]
  where
    defns =
        [ (types, name, params', [ (g, args) | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes body, Map.notMember g types ])
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- functionDefns node
        , let types = typesIn env params body
              params' = map fst (mapMaybe (declType env) params)
        ]
    called = Set.fromList [ g | (_, _, _, calls) <- defns, (g, _) <- calls ]
    writes = go (Set.fromList [ (g, k) | g <- Set.toList called, Just ks <- [Platform.bytesWrittenThrough g], k <- ks ])
    go known
        | known' == known = known
        | otherwise       = go known'
      where
        known' = known <> Set.fromList
            [ (name, j)
            | (types, name, params, calls) <- defns
            , (g, args) <- calls
            , (k, a) <- zip [0 ..] args, Set.member (g, k) known
            , Fix (VarExpr (L _ _ v)) <- [unwrap a]
            , Just j <- [lookup v (zip params [0 ..])]
            , Just t <- [resolveType env <$> Map.lookup v types]
            , ctPointers t == 1, null (ctDims t), isByteType env t { ctPointers = 0 }
            ]

unwrap :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unwrap (Fix (ParenExpr x))  = unwrap x
unwrap (Fix (CastExpr _ x)) = unwrap x
unwrap x                    = x

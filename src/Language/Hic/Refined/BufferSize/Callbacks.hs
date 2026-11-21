{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Callbacks that an object holds together with values for them, and the
-- functions that store both ('doc/project/callbacks.md'). hic only counts a
-- struct when it sees every store to the callback fields: a parameter, a
-- function by name, or nullptr.
module Language.Hic.Refined.BufferSize.Callbacks
    ( registeredIn
    , growingFields
    , callbackFields
    , fieldAt
    ) where

import           Data.Fix                            (Fix (..))
import           Data.List                           (nub)
import           Data.Map.Strict                     (Map)
import qualified Data.Map.Strict                     as Map
import           Data.Maybe                          (isJust, mapMaybe)
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Cimple.Pretty              (showNodePlain)
import           Language.Hic.Core.AstUtils          (parseInteger)
import           Language.Hic.Refined.BufferSize.Env

-- | The callback fields of each struct: pointers to a function type.
callbackFields :: Env -> Map Text (Set.Set Text)
callbackFields env = Map.filter (not . Set.null) $ Map.map callbacks (envStructs env)
  where
    callbacks fields = Map.keysSet (Map.filter isCallback fields)
    isCallback ft =
        let t = resolveType env ft
        in ctPointers t == 1 && null (ctDims t) && Map.member (ctName t) (envFunctions env)

-- | The struct and field an expression is a field of: @x->f@ or @x.f@.
fieldAt :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text, Text)
fieldAt env types (Fix node) = case node of
    ParenExpr x               -> fieldAt env types x
    PointerAccess b (L _ _ f) -> (\t -> (b, ctName t, f)) . resolveType env <$> typeOfExpr env types b
    MemberAccess b (L _ _ f)  -> (\t -> (b, ctName t, f)) . resolveType env <$> typeOfExpr env types b
    _                         -> Nothing

-- | Find the structs where hic sees every store to the callback fields, the
-- functions that store a callback with values from their parameters, and the
-- functions that store values alone. Code hic doesn't see may call a function
-- that stores a callback, but that code can only store functions it can name.
-- A function type with such a function is open, and hic takes nothing from
-- calls through it ('envThrough'). So for the callbacks hic does use, every
-- store is seen. A value stored alone comes from the callers only where hic
-- sees every call ('envClosed'). Otherwise the value is unknown, like a field
-- given bytes.
registeredIn :: Env -> Set.Set Text -> [C.Node (Lexeme Text)] -> Registered
registeredIn env withBytes nodes = Registered
    { rdStructs = Map.withoutKeys structs (Set.fromList unsafe)
    , rdRegisters = Map.filter (not . null) (Map.fromList [ (name, registers d) | d@(name, _, _, _) <- defns ])
    , rdAlone = Map.filter (not . null) (Map.fromList [ (name, alone d) | d@(name, _, _, _) <- defns, closed name ])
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
    defns =
        [ (name, ps, typesIn env params body, body)
        | node <- nodes
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- subnodes node
        , let ps = map fst (mapMaybe (declType env) params)
        ]
    isCallbackOf st f = maybe False (Set.member f) (Map.lookup st structs)
    -- The stores to fields of the structs, in each function.
    stores (_, _, types, body) =
        [ (b, st, f, op, rhs)
        | Fix (AssignExpr l op rhs) <- subnodes body
        , Just (b, st, f) <- [fieldAt env types l]
        , Map.member st structs ]
    -- The position of a parameter that keeps its value.
    paramOf (_, ps, _, body) e = case unwrap e of
        Fix (VarExpr (L _ _ v)) | v `notElem` assigned body -> lookup v (zip ps [0 :: Int ..])
        _ -> Nothing
    assigned body = nub
        [ v
        | Fix n <- subnodes body
        , v <- case n of
            AssignExpr (Fix (VarExpr (L _ _ v))) _ _ -> [v]
            UnaryExpr o (Fix (VarExpr (L _ _ v))) | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> [v]
            _ -> []
        ]
    named (_, _, types, _) e = case unwrap e of
        Fix (VarExpr (L _ _ g)) -> Map.notMember g types && Map.member g (envFunctions env)
        _                       -> False
    -- Structs that are unsafe: a callback field given anything else, a field
    -- with its address taken, or an object with an initialiser of values.
    unsafe = concat
        [ [ st | (_, st, f, op, rhs) <- stores d, isCallbackOf st f
               , op /= C.AopEq || not (isNullptr rhs || named d rhs || isJust (paramOf d rhs)) ]
          ++ [ st | Fix (UnaryExpr C.UopAddress x) <- subnodes body, Just (_, st, _) <- [fieldAt env types x], Map.member st structs ]
        | d@(_, _, types, body) <- defns ]
        ++ [ ctName t
           | node <- nodes
           , (ty, ini) <- [ (ty, ini) | Fix (VarDeclStmt (Fix (VarDecl ty _ _)) (Just ini)) <- subnodes node ]
                       ++ [ (ty, ini) | Fix (ConstDefn _ ty _ ini) <- subnodes node ]
           , let t = resolveType env (typeOfDecl ty)
           , ctPointers t == 0, Map.member (ctName t) structs
           , not (zeroInitialiser ini) ]
    -- A callback stored from a parameter in an object a variable holds,
    -- given once, or in an element of a table a parameter leads to at an
    -- index a parameter gives, with the values stored from parameters in
    -- the same object.
    registers d@(_, _, _, body) =
        [ (st, i, Map.fromList [ (v, j) | (b', st', v, C.AopEq, rhs') <- stores d, st' == st, same b b', not (isCallbackOf st v), Just j <- [paramOf d rhs'] ], slot)
        | (b, st, f, C.AopEq, rhs) <- stores d
        , isCallbackOf st f
        , Just i <- [paramOf d rhs]
        , Just slot <- [case unwrap b of
            Fix (VarExpr (L _ _ obj)) | length (filter (== obj) (assigned body)) <= 1 -> Just Nothing
            Fix (ArrayAccess t ix) | Just _ <- tableOf d t, Just k <- paramOf d ix -> Just (Just k)
            _ -> Nothing]
        ]
    -- A table is an array field in the object a parameter points to.
    tableOf d t = case unwrap t of
        Fix (PointerAccess p _) -> paramOf d p
        _                       -> Nothing
    -- A field a function stores at most once, from a parameter, next to a
    -- callback in the same object.
    keptIn d st f = case [ (op, rhs) | (_, st', f', op, rhs) <- stores d, st' == st, f' == f ] of
        []          -> True
        [(op, rhs)] -> op == C.AopEq && isJust (paramOf d rhs) && or [ Map.member f vals | (st', _, vals, _) <- registers d, st' == st ]
        _           -> False
    -- Values stored from parameters by a function that stores no callback.
    alone d =
        [ ((st, v), j)
        | null [ () | (_, st', f, _, _) <- stores d, isCallbackOf st' f ]
        , (_, st, v, C.AopEq, rhs) <- stores d
        , not (isCallbackOf st v)
        , Just j <- [paramOf d rhs]
        ]
    same x y = showNodePlain (unwrap x) == showNodePlain (unwrap y)

-- | The integer fields of structs that only grow ('envGrowing'): every
-- store adds a constant of at least 0 to the field, nothing takes the
-- address of the field, and no object holding the field is assigned as a
-- whole or given bytes. Whether an addition may wrap round is for the field
-- ranges to say.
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
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- subnodes node
        ]
    shrunk = Set.fromList
        [ (st, f)
        | (types, body) <- bodies
        , Fix n <- subnodes body
        , (l, grows) <- case n of
            UnaryExpr C.UopIncr l -> [(l, True)]
            UnaryExpr o l | o `elem` [C.UopDecr, C.UopAddress] -> [(l, False)]
            AssignExpr l C.AopPlus k -> [(l, nonNegative k)]
            AssignExpr l C.AopEq (Fix (BinaryExpr x C.BopPlus k)) | showNodePlain (unwrap l) == showNodePlain (unwrap x) -> [(l, nonNegative k)]
            AssignExpr l _ _ -> [(l, False)]
            _ -> []
        , not grows
        , Just (_, st, f) <- [fieldAt env types l]
        ]
    -- Structs that get bytes or are assigned as a whole. The structs inside
    -- them count too.
    replaced = within (withBytes <> Set.fromList
        [ ctName t
        | (types, body) <- bodies
        , Fix (AssignExpr l _ _) <- subnodes body
        , Just t <- [typeOfExpr env types l]
        , ctPointers t == 0, Map.member (ctName t) (envStructs env) ])
    within sts =
        let sts' = sts <> Set.fromList
                [ ctName t
                | st <- Set.toList sts
                , ft <- maybe [] Map.elems (Map.lookup st (envStructs env))
                , let t = resolveType env ft
                , ctPointers t == 0, Map.member (ctName t) (envStructs env) ]
        in if sts' == sts then sts else within sts'
    nonNegative k = case unwrap k of
        Fix (LiteralExpr C.Int (L _ _ v)) -> maybe False (>= 0) (parseInteger v)
        _                                 -> False

unwrap :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unwrap (Fix (ParenExpr x))  = unwrap x
unwrap (Fix (CastExpr _ x)) = unwrap x
unwrap x                    = x

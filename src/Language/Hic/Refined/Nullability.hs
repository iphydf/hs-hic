{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE MagicHash             #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE StrictData            #-}

-- | Flow-sensitive nullability analysis for C functions. Tracks pointers that
-- may be null and reports any dereference, indirect call, or flow into a
-- @_Nonnull@ position (parameter, field, variable, or return value), as well
-- as passing a nullable buffer with a potentially non-zero length.
--
-- Initial nullability comes from declarations: @_Nonnull@ pointers start
-- non-null, while @_Nullable@ and unqualified pointers may be null. Branch
-- conditions (@p == nullptr@, @!p@, @p && ...@, @assert@) refine nullability
-- on each path. Once a pointer is required to be non-null, any violation is
-- reported at that site and the pointer is assumed non-null thereafter to
-- avoid duplicate reports.
--
-- Integrates with "Language.Hic.Refined.BufferSize" for length-paired buffers
-- (buffer/length parameter pairs and struct field pairs): a null buffer has
-- zero elements, so proving the length is at least 1 proves the buffer is
-- non-null.
module Language.Hic.Refined.Nullability
    ( Nulls
    , analyseNullability
    , checkNullability
    , nullErrors
    , nullFiles
    , nullEnv
    , notNullAt
    , notNullReturned
    , unscopeNullUse
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard)
import           Control.Monad.Identity                   (Identity (..))
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..))
import           Data.Foldable                            (toList)
import qualified Data.IntMap.Strict                       as IntMap
import           Data.List                                (foldl', inits,
                                                           mapAccumL, nub,
                                                           tails)
import qualified Data.Map.Merge.Strict                    as Merge
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (catMaybes, fromMaybe,
                                                           isJust, isNothing)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           GHC.Exts                                 (isTrue#,
                                                           reallyUnsafePtrEquality#)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme,
                                                           getParamName)
import           Language.Hic.Core.DataFlow               (CFG, CFGNode (..),
                                                           DataFlow (..),
                                                           buildCFG, fixpoint)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           ErrorInfo (..),
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Known (..), Sizes,
                                                           leastBefore,
                                                           sizeClosed,
                                                           sizeDesugared,
                                                           sizeExternal,
                                                           sizeSummaries,
                                                           sizeUnreached,
                                                           sizeWithBytes)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           Param (..),
                                                           Signature (..),
                                                           changesNothing,
                                                           collectEnv,
                                                           declSubnodes,
                                                           declType,
                                                           envConstRange,
                                                           integerType,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           isPointerType,
                                                           isZeroValue,
                                                           localsOf,
                                                           resolveType,
                                                           structsWithin,
                                                           subnodes,
                                                           topSubnodes,
                                                           typeOfExpr)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           parseIntLiteral)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.Effects             (Loc (..), Summaries,
                                                           callEffects,
                                                           expandIn, footprint,
                                                           mayChange,
                                                           releasedAt,
                                                           scopeMacros, storeAt)
import           Language.Hic.Refined.Inference.Libraries (libraryDecls)
import qualified Language.Hic.Refined.Inference.Platform  as Platform

------------------------------------------------------------------------------
-- Declarations
------------------------------------------------------------------------------

-- | Declared nullability qualifier for a single pointer level.
data Declared = DeclNonnull | DeclNullable | DeclUnspecified
    deriving (Show, Eq)

-- | Nullability qualifiers for each indirection level, outermost first. An
-- array dimension is inherently non-null, except for a parameter's outermost
-- array dimension, which decays to a pointer.
type Shape = [Declared]

data Contract = Contract
    { coParams   :: [Maybe Shape]
      -- ^ Parameter shapes in order; 'Nothing' for @...@.
    , coReturn   :: Shape
    , coWritable :: [Bool]
      -- ^ Whether each parameter allows writing its pointer elements (not
      -- @T *_Nonnull const arr[]@).
    }

-- | Program-wide pointer nullability declarations and derived summaries.
data Decls = Decls
    { dFunctions :: Map Text Contract
      -- ^ Function contracts and function-pointer typedef contracts.
    , dFields    :: Map (Text, Text) Shape
      -- ^ Map @(structOrUnion, field)@ to field shape.
    , dGlobals   :: Map Text Shape
    , dArrays    :: Map Text Int
      -- ^ Map array typedef names to dimension counts via 'arrayTypedefs'.
    , dBeside    :: Map (Text, Text) [Text]
      -- ^ Co-stored struct fields (e.g. a callback and its userdata pointer)
      -- guaranteed non-null whenever the key field is non-null ('besideIn').
    , dOutSets   :: Map Text OutSets
      -- ^ Return-path summaries recording which out-parameters are written
      -- non-null and which parameters are proven non-null per return interval
      -- ('outSetsIn').
    }

-- | Return-path summary of a function: for each return site, the returned
-- integer interval together with the out-parameters written non-null and the
-- pointer parameters proven non-null along that path.
newtype OutSets = OutSets { osReturns :: [Returned] }
    deriving (Eq)

-- | Summary of a single return path in a function.
data Returned = Returned
    { rtNumber  :: Interval
    , rtStored  :: Set.Set Int
      -- ^ 0-based indices of pointer-to-pointer out-parameters written
      -- non-null before this return.
    , rtChecked :: Set.Set Int
      -- ^ 0-based indices of fixed single-pointer parameters proven non-null
      -- before this return.
    }
    deriving (Eq)

-- | Inclusive integer range @(low, high)@, with 'Nothing' for an open bound.
type Interval = (Maybe Integer, Maybe Integer)

overlaps :: Interval -> Interval -> Bool
overlaps (lo1, hi1) (lo2, hi2) = case (maxBound' lo1 lo2, minBound' hi1 hi2) of
    (Just lo, Just hi) -> lo <= hi
    _                  -> True
  where
    maxBound' a b = maybe b (\x -> Just (maybe x (max x) b)) a
    minBound' a b = maybe b (\x -> Just (maybe x (min x) b)) a

-- | Integer intervals satisfying @x op k@ (when @truth@ is 'True') or its
-- negation (when @truth@ is 'False').
comparedWith :: C.BinaryOp -> Integer -> Bool -> [Interval]
comparedWith op k truth = case (op, truth) of
    (C.BopEq, True)  -> [(Just k, Just k)]
    (C.BopEq, False) -> [(Nothing, Just (k - 1)), (Just (k + 1), Nothing)]
    (C.BopNe, t)     -> comparedWith C.BopEq k (not t)
    (C.BopLt, True)  -> [(Nothing, Just (k - 1))]
    (C.BopLt, False) -> [(Just k, Nothing)]
    (C.BopLe, True)  -> [(Nothing, Just k)]
    (C.BopLe, False) -> [(Just (k + 1), Nothing)]
    (C.BopGt, True)  -> [(Just (k + 1), Nothing)]
    (C.BopGt, False) -> [(Nothing, Just k)]
    (C.BopGe, True)  -> [(Just k, Nothing)]
    (C.BopGe, False) -> [(Nothing, Just (k - 1))]
    _                -> [(Nothing, Nothing)]

-- | Return out-parameter indices written non-null on all paths where the return
-- interval overlaps any given interval.
storedWhere :: OutSets -> [Interval] -> Set.Set Int
storedWhere = holdingWhere rtStored

-- | Return parameter indices proven non-null on all paths where the return
-- interval overlaps any given interval.
checkedWhere :: OutSets -> [Interval] -> Set.Set Int
checkedWhere = holdingWhere rtChecked

holdingWhere :: (Returned -> Set.Set Int) -> OutSets -> [Interval] -> Set.Set Int
holdingWhere which os ivs = case [ which r | r <- osReturns os, any (overlaps (rtNumber r)) ivs ] of
    []       -> Set.empty
    st : sts -> foldl' Set.intersection st sts

typeShape :: C.Node (Lexeme Text) -> Shape
typeShape = go DeclUnspecified
  where
    go q (Fix t) = case t of
        TyNonnull x                            -> go DeclNonnull x
        TyNullable x                           -> go DeclNullable x
        TyConst x                              -> go q x
        TyOwner x                              -> go q x
        TyForce x                              -> go q x
        TyBitwise x                            -> go q x
        TyPointer x                            -> q : go DeclUnspecified x
        -- Only pointers or array parameters can have a nullability qualifier. A
        -- qualified typedef must therefore alias a pointer type.
        TyUserDefined{} | q /= DeclUnspecified -> [q]
        _                                      -> []

-- | Build the 'Shape' for a declaration: array dimensions then pointer levels.
-- For a parameter, the outermost array dimension decays to a pointer with the
-- declared nullability.
declShape :: Bool -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Shape
declShape = declShapeWith Map.empty

-- | Like 'declShape', also accounting for array typedefs ('arrayTypedefs').
-- Non-parameter declarations of an array typedef gain non-null dimensions;
-- parameters do not, because array parameters decay to pointers.
declShapeWith :: Map Text Int -> Bool -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Shape
declShapeWith arrays isParam ty dims = zipWith dim [0 :: Int ..] dims ++ named ++ typeShape ty
  where
    named = if isParam then [] else replicate (typedefDims arrays ty) DeclNonnull
    dim i (Fix (DeclSpecArray n _)) | isParam && i == 0 = case n of
        C.Nonnull                -> DeclNonnull
        C.Nullable               -> DeclNullable
        C.NullabilityUnspecified -> DeclUnspecified
    dim _ _ = DeclNonnull

-- | Number of array dimensions introduced by an array typedef name.
typedefDims :: Map Text Int -> C.Node (Lexeme Text) -> Int
typedefDims arrays (Fix t) = case t of
    TyConst x               -> typedefDims arrays x
    TyUserDefined (L _ _ n) -> Map.findWithDefault 0 n arrays
    _                       -> 0

-- | Collect typedefs that name array types (including chained typedefs up to
-- 4 levels deep), mapped to their total dimension count (e.g.
-- @typedef uint8_t Key[32];@).
arrayTypedefs :: [C.Node (Lexeme Text)] -> Map Text Int
arrayTypedefs nodes = go (4 :: Int) Map.empty
  where
    defs = [ (name, ty, length dims) | Fix (Typedef ty (L _ _ name) dims) <- concatMap topSubnodes nodes ]
    go n known
        | n <= 0 || next == known = known
        | otherwise = go (n - 1) next
      where
        next = Map.filter (> 0) (Map.fromList [ (name, k + typedefDims known ty) | (name, ty, k) <- defs ])

paramShape :: C.Node (Lexeme Text) -> Maybe Shape
paramShape (Fix p) = case p of
    VarDecl ty _ dims -> Just (declShape True ty dims)
    NonNullParam d    -> withTop DeclNonnull <$> paramShape d
    NullableParam d   -> withTop DeclNullable <$> paramShape d
    Commented _ d     -> paramShape d
    _                 -> Nothing
  where
    withTop q = \case
        _ : rest -> q : rest
        []       -> []

-- | Combine two shapes for the same declaration, preferring explicit
-- qualifiers from the first shape and falling back to the second where the
-- first is 'DeclUnspecified'.
mergeShape :: Shape -> Shape -> Shape
mergeShape a b = zipWith pick a b ++ drop (length b) a ++ drop (length a) b
  where
    pick DeclUnspecified y = y
    pick x _               = x

-- | Extract nullability declarations from the program, using 'libraryDecls'
-- to fill in qualifiers left unspecified by the program.
declsOf :: [C.Node (Lexeme Text)] -> Decls
declsOf nodes = Decls
    { dFunctions = Map.unionWith merge (Map.unionWith merge contracts (Map.fromListWith merge declaredAs))
        (Map.fromListWith merge (concatMap prototypes libraryDecls))
    , dFields = Map.unionWith mergeShape (Map.fromList (concatMap fields nodes)) (Map.fromList (concatMap fields libraryDecls))
    , dGlobals = Map.fromList (concatMap globals nodes)
    , dArrays = arrays
    , dBeside = Map.empty
    , dOutSets = Map.empty
    }
  where
    arrays = arrayTypedefs (nodes ++ libraryDecls)
    merge (Contract p1 r1 w1) (Contract p2 r2 w2) =
        Contract (zipWith (\a b -> mergeShape <$> a <*> b) p1 p2) (mergeShape r1 r2) (zipWith (&&) w1 w2)
    contracts = Map.fromListWith merge (concatMap prototypes nodes)
    -- A function declared via a callback typedef (static obj_cb handler;)
    -- inherits that typedef's contract.
    declaredAs =
        [ (name, c)
        | Fix (CallbackDecl (L _ _ t) (L _ _ name)) <- concatMap topSubnodes nodes
        , Just c <- [Map.lookup t contracts]
        ]
    prototypes n =
        [ (name, Contract (map paramShape ps) (typeShape ret) (map paramWritableElem ps))
        | Fix (FunctionPrototype ret (L _ _ name) params) <- declSubnodes n
        , let ps = filter isParam params
        ]
    isParam (Fix p) = case p of
        TyStd{} -> False
        _       -> True
    -- True if the parameter is a pointer-to-pointer or array-of-pointers with
    -- a non-@const@ element pointer slot.
    paramWritableElem (Fix p) = case p of
        VarDecl ty _ (_ : _) -> not (isConstPtr ty)
        VarDecl ty _ []      -> case peelToPtr ty of
            Just inner -> not (isConstPtr inner)
            Nothing    -> False
        NonNullParam d       -> paramWritableElem d
        NullableParam d      -> paramWritableElem d
        Commented _ d        -> paramWritableElem d
        _                    -> False
    isConstPtr (Fix t) = case t of
        TyConst _    -> True
        TyNonnull x  -> isConstPtr x
        TyNullable x -> isConstPtr x
        TyOwner x    -> isConstPtr x
        TyForce x    -> isConstPtr x
        TyBitwise x  -> isConstPtr x
        _            -> False
    peelToPtr (Fix t) = case t of
        TyPointer x  -> Just x
        TyConst x    -> peelToPtr x
        TyNonnull x  -> peelToPtr x
        TyNullable x -> peelToPtr x
        TyOwner x    -> peelToPtr x
        TyForce x    -> peelToPtr x
        TyBitwise x  -> peelToPtr x
        _            -> Nothing
    fields (Fix node) = case node of
        Struct (L _ _ s) members -> [ ((s, f), shape) | (f, shape) <- concatMap member members ] ++ concatMap fields members
        Union (L _ _ s) members  -> [ ((s, f), shape) | (f, shape) <- concatMap member members ] ++ concatMap fields members
        FunctionDefn{}           -> []
        _                        -> concatMap fields (toList node)
    -- Descend into preprocessor branches and comments to collect all members.
    member (Fix m) = case m of
        MemberDecl (Fix (VarDecl ty (L _ _ f) dims)) _ -> [(f, declShapeWith arrays False ty dims)]
        Commented _ d                                  -> member d
        _                                              -> concatMap member (toList m)
    globals (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl ty (L _ _ name) dims)) _ -> [(name, declShapeWith arrays False ty dims)]
        ConstDefn _ ty (L _ _ name) _                     -> [(name, typeShape ty)]
        FunctionDefn{}                                    -> []
        Struct{}                                          -> []
        Union{}                                           -> []
        _                                                 -> concatMap globals (toList node)

------------------------------------------------------------------------------
-- Facts
------------------------------------------------------------------------------

data Null = NotNull | MaybeNull | IsNull
    deriving (Show, Eq)

joinNull :: Null -> Null -> Null
joinNull a b = if a == b then a else MaybeNull

declaredNull :: Shape -> Null
declaredNull = \case
    DeclNonnull : _ -> NotNull
    _               -> MaybeNull

-- | An integer path guaranteed to be @<= 0@ whenever an associated pointer is
-- null; proving this path is @>= 1@ therefore proves the pointer is non-null.
data ZeroGuard = ZeroGuard
    { zgPath :: Path
    , zgFoot :: [Loc]
    }
    deriving (Show, Eq, Ord)

-- | Flow-sensitive state tracked for a pointer path, stored only when it
-- differs from its declared nullability or carries copy/zero-guard metadata.
data Entry = Entry
    { enNow          :: Null
    , enDeclared     :: Null
    , enPath         :: Path
    , enFoot         :: [Loc]
      -- ^ Locations that affect this path when written (see 'footprint').
    , enCopy         :: Maybe Copy
      -- ^ Source path copied into this local pointer variable, valid while both
      -- remain unmodified.
    , enZeroWhenNull :: Set.Set ZeroGuard
      -- ^ Integer paths guaranteed to be @<= 0@ whenever this pointer is null.
    }
    deriving (Show, Eq)

-- | Source path copied into a local pointer variable, with its AST node and
-- memory footprint.
data Copy = Copy
    { cpPath  :: Path
    , cpPlace :: C.Node (Lexeme Text)
    , cpFoot  :: [Loc]
    }
    deriving (Show, Eq)

data Facts
    = Unreached
    | Facts (Map Text Entry)
      -- ^ Map printed path names to 'Entry'. We omit entries that match the
      -- declared state and have no copy or zero-guard metadata.
    deriving (Show)

instance Eq Facts where
    Unreached == Unreached = True
    Facts a == Facts b     = isTrue# (reallyUnsafePtrEquality# a b) || a == b
    _ == _                 = False

joinFacts :: Facts -> Facts -> Facts
joinFacts = joinFactsWith [] []

-- | Join facts from two branches, given the integer paths known to be @<= 0@
-- on each branch. When a pointer is 'NotNull' on one branch and absent
-- (defaulting to nullable) on the other, the joined entry inherits the other
-- branch's zero guards.
joinFactsWith :: [ZeroGuard] -> [ZeroGuard] -> Facts -> Facts -> Facts
joinFactsWith _ _ Unreached b = b
joinFactsWith _ _ a Unreached = a
joinFactsWith zsA zsB (Facts a) (Facts b) = Facts $ Merge.merge
    (Merge.mapMaybeMissing (const (widened zsB)))
    (Merge.mapMaybeMissing (const (widened zsA)))
    (Merge.zipWithMaybeMatched (\_ x y -> kept x
        { enNow = joinNull (enNow x) (enNow y)
        , enCopy = if enCopy x == enCopy y then enCopy x else Nothing
        , enZeroWhenNull = joinZero x y
        }))
    a b
  where
    joinZero x y = case (enNow x, enNow y) of
        (NotNull, NotNull) -> Set.empty
        (NotNull, _)       -> enZeroWhenNull y
        (_, NotNull)       -> enZeroWhenNull x
        _                  -> Set.intersection (enZeroWhenNull x) (enZeroWhenNull y)
    widened otherZero x = kept x
        { enNow = joinNull (enNow x) (enDeclared x)
        , enCopy = Nothing
        , enZeroWhenNull =
            if enDeclared x == NotNull then enZeroWhenNull x
            else if enNow x == NotNull then Set.fromList otherZero
            else Set.empty
        }

kept :: Entry -> Maybe Entry
kept en = if enNow en == enDeclared en && isNothing (enCopy en) && Set.null (enZeroWhenNull en) then Nothing else Just en

setEntry :: Entry -> Facts -> Facts
setEntry _ Unreached       = Unreached
setEntry en (Facts facts) = Facts (Map.alter (const (kept en)) (pathName (enPath en)) facts)

------------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------------

-- | Per-function analysis context.
data Ctx l = Ctx
    { cxEnv       :: Env
    , cxDecls     :: Decls
    , cxTypes     :: Map Text CType
      -- ^ Map in-scope parameters, locals and globals to types.
    , cxShapes    :: Map Text Shape
      -- ^ Declared pointer shapes for parameters, locals, and globals.
    , cxEscaped   :: Set.Set Text
      -- ^ Variables modifiable by calls or pointer stores (unshadowed globals
      -- and address-taken locals).
    , cxName      :: Text
    , cxReturn    :: Shape
    , cxLengths        :: Map Text Text
      -- ^ Buffer-to-length parameter map when neither parameter is reassigned
      -- or escaped.
    , cxParamLengths   :: [(Text, Text)]
      -- ^ All buffer/length parameter pairs on entry (even if reassigned).
    , cxStored         :: Set.Set Text
      -- ^ Struct fields that may have been modified before or during the
      -- current statement.
    , cxLeast     :: Maybe C.AlexPosn -> Text -> Maybe Integer
      -- ^ Known lower bound for an integer variable or path at the given
      -- position in the current statement.
    , cxMost      :: Maybe C.AlexPosn -> Text -> Maybe Integer
      -- ^ Known upper bound for an integer variable or path at the given
      -- position in the current statement.
    , cxElements  :: C.Node (Lexeme Text) -> Maybe Integer
      -- ^ Known minimum element count for a pointer expression in the current
      -- statement.
    , cxBelow          :: Maybe C.AlexPosn -> Text -> Text -> Bool
      -- ^ True if the first integer variable is known to be strictly less than
      -- the second at the given position in the current statement.
    , cxMayNeedNonNull :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))] -> Maybe IntType -> C.Node (Lexeme Text) -> [Text] -> Bool
      -- ^ True if the call length argument may be @>= 1@ under the branch
      -- conditions while no paired buffer length or guard is.
    , cxAppended       :: Map Text Text
    , cxAddressReads   :: Map C.AlexPosn Shape
      -- ^ Map from each append-only local pointer array to its element-count
      -- variable ('appendedLists').
    , cxKnown     :: Int -> C.Node (Lexeme Text) -> Maybe Known
      -- ^ Lookup for buffer-size facts at a CFG block and statement, used by
      -- 'knowing' to populate 'cxLeast', 'cxMost', 'cxElements', 'cxBelow',
      -- and 'cxMayNeedNonNull'.
    , cxSummaries :: Summaries
      -- ^ Interprocedural write-effect summaries.
    , cxBound     :: Map Text (C.Node (Lexeme Text))
      -- ^ Local variables initialised from a function call and never
      -- reassigned, mapped to that call.
    , cxOutVars   :: Set.Set Text
      -- ^ Set of variables never directly assigned and passed by address in
      -- exactly one call.
    , cxOutCalls  :: Map Text (Text, Int, Text)
      -- ^ Subset of 'cxOutVars' populated by a call bound in 'cxBound', mapped
      -- to @(callee, argIndex, resultVar)@.
    , cxOutParams :: Set.Set Text
      -- ^ Pointer-to-pointer parameters forwarded bare to exactly one call and
      -- never assigned, address-taken, or stored through (except immediately
      -- before a return).
    , cxFixed     :: Set.Set Text
      -- ^ Non-escaping parameters and locals never reassigned or address-taken.
    }

instance DataFlow Identity Ctx Text Facts () where
    emptyFacts _ = return Unreached
    join _ a b = return (joinFacts a b)
    transfer ctx _ k facts stmt = return (fst (stepStmt (knowing (cxKnown ctx k stmt) ctx) facts stmt), Set.empty)
    pureTransfer _ = True

functionsIn :: Env -> Decls -> Summaries -> C.Node (Lexeme Text) -> [(Ctx Text, C.AlexPosn, C.Node (Lexeme Text))]
functionsIn env decls summaries n@(Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype ret (L loc _ name) params)) body ->
        let own = [ (pname, ty, fromMaybe [] (paramShape p))
                  | p <- filter isDecl params
                  , Just (pname, ty) <- [declType env p]
                  ] `withDeclared` Map.lookup name (dFunctions decls)
            ownTypes = Map.fromList [ (p, ty) | (p, ty, _) <- own ]
            localTypes = Map.fromList (localsOf env (ownTypes <> envGlobals env) body)
            bodyNodes = subnodes body
            localShapes = Map.fromList (concat
                [ case local of
                    VarDecl ty (L _ _ v) dims -> [(v, declShapeWith (dArrays decls) False ty dims)]
                    VLA _ (L _ _ v) _         -> [(v, [DeclNonnull])]
                    _                         -> []
                | Fix local <- bodyNodes ])
            types = Map.unions [localTypes, ownTypes, envGlobals env]
            shapes = Map.unions [localShapes, Map.fromList [ (p, s) | (p, _, s) <- own ], dGlobals decls]
            ownNames = Map.keysSet localTypes <> Map.keysSet ownTypes
            escaped = (Map.keysSet (envGlobals env) `Set.difference` ownNames) <> addressTaken body
            ret' = maybe (typeShape ret) (mergeShape (typeShape ret) . coReturn) (Map.lookup name (dFunctions decls))
            (assigned, stored) = changedIn body
            names = [ p | (p, _, _) <- own ]
            paramLengths =
                [ (p, len)
                | Just sig <- [Map.lookup name (envFunctions env)]
                , (p, Just param) <- zip names (sigParams sig)
                , Just k <- [paramLength param]
                , Just len <- [lookup k (zip [0 ..] names)]
                ]
            lengths = Map.fromList
                [ (p, len)
                | (p, len) <- paramLengths
                , not (any (`Set.member` (assigned <> escaped)) [p, len])
                ]
            assignedTo = Set.fromList $
                [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- bodyNodes ]
                ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr] ]
            bound = Map.fromList
                [ (v, call)
                | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just call@(Fix FunctionCall{}))) <- bodyNodes
                , Set.notMember v assignedTo ]
            addressed = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- bodyNodes ]
            givenToCalls = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (FunctionCall _ args) <- bodyNodes, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- args ]
            outVars = Set.fromList [ v | (v, 1) <- Map.toList addressed, Map.lookup v givenToCalls == Just 1, Set.notMember v assignedTo ]
            outCalls = Map.fromList
                [ (x, (f, k, v))
                | (v, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) <- Map.toList bound
                , (k, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ x))))) <- zip [0 ..] args
                , Set.member x outVars ]
            givenBare = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (FunctionCall _ args) <- bodyNodes, Fix (VarExpr (L _ _ v)) <- args ]
            storedThrough = Set.fromList [ v | assign@(Fix (AssignExpr (Fix lhs) _ _)) <- bodyNodes, Just v <- [through lhs], assign `notElem` onTheWayOut ]
            -- Exclude stores through an out-parameter immediately before a
            -- return (with no intervening references to the parameter or any
            -- bound call result), since no call-result check follows them.
            onTheWayOut =
                [ assign
                | Fix (CompoundStmt ss) <- bodyNodes
                , (Fix (ExprStmt assign@(Fix (AssignExpr (Fix lhs) _ _))), rest) <- zip ss (drop 1 (tails ss))
                , Just v <- [through lhs]
                , let (before, after) = break isReturn rest
                , not (null after)
                , all (\x -> x /= v && Map.notMember x bound) [ x | st <- before, Fix (VarExpr (L _ _ x)) <- subnodes st ]
                ]
            isReturn = \case
                Fix Return{} -> True
                _            -> False
            outParams = Set.fromList
                [ p
                | (p, ty, _) <- own
                , ctPointers (resolveType env ty) >= 2
                , Map.lookup p givenBare == Just 1
                , Set.notMember p assignedTo, Set.notMember p storedThrough, not (Map.member p addressed) ]
            fixed = Set.filter (\v -> Set.notMember v assignedTo && not (Map.member v addressed)) ownNames `Set.difference` escaped
            ctx = Ctx
                { cxEnv = env
                , cxDecls = decls
                , cxTypes = types
                , cxShapes = shapes
                , cxEscaped = escaped
                , cxName = name
                , cxReturn = ret'
                , cxLengths = lengths
                , cxParamLengths = paramLengths
                , cxStored = stored
                , cxLeast = \_ _ -> Nothing
                , cxMost = \_ _ -> Nothing
                , cxElements = const Nothing
                , cxBelow = \_ _ _ -> False
                , cxMayNeedNonNull = defaultMayNeedNonNull
                , cxAppended = Map.empty
                , cxAddressReads = addressArrayReads env body
                , cxKnown = \_ _ -> Nothing
                , cxSummaries = summaries
                , cxBound = bound
                , cxOutVars = outVars
                , cxOutCalls = outCalls
                , cxOutParams = outParams
                , cxFixed = fixed
                }
            appended = appendedLists ctx body
            -- Mark elements of append-only pointer arrays as non-null
            -- (enforced at writes and gated by index < count at reads).
            holding = Map.mapWithKey (\v sh -> if Map.member v appended then take 1 sh ++ [DeclNonnull] ++ drop 2 sh else sh)
        in [(ctx { cxShapes = holding (filledArrays ctx n (Map.keysSet ownTypes) body `Map.union` shapes), cxAppended = appended }, loc, n)]
    FunctionDefn{} -> []
    _ -> concatMap (functionsIn env decls summaries) (toList node)
  where
    isDecl (Fix p) = case p of
        TyStd{} -> False
        _       -> True
    -- Variable being written through via *v or v[i].
    through = \case
        UnaryExpr C.UopDeref (Fix (VarExpr (L _ _ v)))  -> Just v
        ArrayAccess (Fix (VarExpr (L _ _ v))) _         -> Just v
        ParenExpr (Fix x)                               -> through x
        _                                               -> Nothing
    -- Merge parameter shapes from the prototype, which may carry qualifiers
    -- omitted on the definition.
    withDeclared ps = \case
        Just c  -> [ (p, ty, maybe s (mergeShape s) d) | ((p, ty, s), d) <- zip ps (coParams c ++ repeat Nothing) ]
        Nothing -> ps

-- | Lexically scoped @v[i]@ accesses where @v@ is a local @const@ pointer array
-- initialised exclusively with address-of expressions (@&...@), every slot of
-- an explicitly sized array is initialised, and @v@ has not been shadowed in an
-- enclosing or current block.
addressArrayReads :: Env -> C.Node (Lexeme Text) -> Map C.AlexPosn Shape
addressArrayReads env = fst . go Map.empty
  where
    go active (Fix node) = case node of
        CompoundStmt ss -> (fst (foldl' step (Map.empty, active) ss), active)
        ForStmt ini cond inc b ->
            let (m1, a1) = go active ini
                (m2, _) = go a1 cond
                (m3, _) = go a1 inc
                (m4, _) = go a1 b
            in (Map.unions [m1, m2, m3, m4], active)
        VarDeclStmt (Fix (VarDecl ty (L _ _ v) dims)) mini ->
            let m = maybe Map.empty (fst . go active) mini
                active' = case (ty, dims, mini) of
                    (Fix (TyConst (Fix TyPointer{})), [dim], Just (Fix (InitialiserList es)))
                        | not (null es), matchesDim dim (fromIntegral (length es)), all isAddress es ->
                            Map.insert v (DeclNonnull : drop 1 (typeShape ty)) active
                    _ -> Map.delete v active
            in (m, active')
        VLA _ (L _ _ v) sz -> (fst (go active sz), Map.delete v active)
        ArrayAccess x i ->
            let here = case unFix x of
                    VarExpr (L pos _ v) | Just sh <- Map.lookup v active -> Map.singleton pos sh
                    _ -> Map.empty
                (m1, _) = go active x
                (m2, _) = go active i
            in (Map.unions [here, m1, m2], active)
        _ -> (foldMap (fst . go active) node, active)
    step (acc, active) s = let (m, active') = go active s in (acc <> m, active')
    matchesDim (Fix (DeclSpecArray _ Nothing)) _ = True
    matchesDim (Fix (DeclSpecArray _ (Just d))) k =
        case envConstRange env d of
            Range (Just lo) (Just hi) -> lo == k && hi == k
            _                         -> False
    matchesDim _ _ = False
    isAddress (Fix e) = case e of
        UnaryExpr C.UopAddress _ -> True
        ParenExpr x              -> isAddress x
        _                        -> False

-- | Find uninitialised local pointer arrays only read by indexing or passed to
-- writable parameters declaring non-null elements, with no element writes or
-- address-taking, and where a fill call dominates every read in the CFG.
filledArrays :: Ctx Text -> C.Node (Lexeme Text) -> Set.Set Text -> C.Node (Lexeme Text) -> Map Text Shape
filledArrays ctx defn ownParams body = Map.fromList
    [ (v, [DeclNonnull, DeclNonnull] ++ drop 1 (typeShape ty))
    | Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ v) [_])) Nothing) <- nodes
    , not (null (typeShape ty))
    , Set.notMember v ownParams
    , Map.lookup v declCounts == Just 1
    , let uses = length [ () | Fix (VarExpr (L _ _ v')) <- nodes, v' == v ]
          readsOf = length [ () | Fix (ArrayAccess (Fix (VarExpr (L _ _ v'))) _) <- nodes, v' == v ]
          fills = length [ () | n <- nodes, isFillCall v n ]
    , fills > 0, uses == readsOf + fills
    , null [ () | Just (Fix (ArrayAccess (Fix (VarExpr (L _ _ v'))) _)) <- map changed nodes, v' == v ]
    , dominated v
    ]
  where
    nodes = subnodes body
    declCounts = Map.fromListWith (+) $
        [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- nodes ]
        ++ [ (v, 1 :: Int) | Fix (VLA _ (L _ _ v) _) <- nodes ]
    isFillCall v (Fix (FunctionCall f args)) = or
        [ True
        | (k, Fix (VarExpr (L _ _ v'))) <- zip [0 ..] args, v' == v
        , Just c <- [contractOf ctx f]
        , Just (_ : DeclNonnull : _) <- take 1 (drop k (coParams c))
        , True <- take 1 (drop k (coWritable c))
        ]
    isFillCall _ _ = False
    hasRead v stmt = any (\case { Fix (ArrayAccess (Fix (VarExpr (L _ _ v'))) _) -> v' == v; _ -> False }) (subnodes stmt)
    hasFill v stmt = any (isFillCall v) (subnodes stmt)
    cfg = runIdentity (buildCFG ctx defn (Facts Map.empty))
    -- True if no CFG path from entry (node 0) reaches a read of @v@ without
    -- first passing through a fill call statement (which does not itself read
    -- @v@).
    dominated v = Map.member 0 cfg && go Set.empty [0]
      where
        go _ [] = True
        go seen (bid : rest)
            | Set.member bid seen = go seen rest
            | otherwise = case Map.lookup bid cfg of
                Nothing -> go (Set.insert bid seen) rest
                Just blk -> case checkBlock (cfgStmts blk) of
                    Left ()     -> False
                    Right True  -> go (Set.insert bid seen) rest
                    Right False -> go (Set.insert bid seen) (cfgSuccs blk ++ rest)
        checkBlock [] = Right False
        checkBlock (s : ss)
            | hasRead v s = Left ()
            | hasFill v s = Right True
            | otherwise   = checkBlock ss
    changed (Fix e) = case e of
        AssignExpr lhs _ _                                                    -> Just lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> Just x
        _                                                                     -> Nothing

-- | Local pointer arrays (or freshly allocated pointer buffers) that a
-- function only appends to, mapped to their element-count variable. The count
-- starts at 0 and is only incremented immediately after storing into @a[n]@,
-- so every element at an index below @n@ has been explicitly stored. The
-- buffer must not escape: it is only indexed, compared with @nullptr@, or
-- passed to a release-only call ('releasedAt').
appendedLists :: Ctx Text -> C.Node (Lexeme Text) -> Map Text Text
appendedLists ctx body = Map.fromList
    [ (a, n)
    | n <- counts
    , a <- arrays
    , all (a `elem`) (appends n)
    ]
  where
    nodes = subnodes body
    declared v = length [ () | Fix (VarDecl _ (L _ _ v') _) <- nodes, v' == v ] == 1
    uses v = length [ () | Fix (VarExpr (L _ _ v')) <- nodes, v' == v ]
    isVar v x = case unparen x of
        Fix (VarExpr (L _ _ v')) -> v' == v
        _                        -> False
    unparen (Fix (ParenExpr x)) = unparen x
    unparen x                   = x
    -- For each ++n statement, collect arrays written at index n before it.
    appends n =
        [ [ a | Fix (ExprStmt (Fix (AssignExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ a))) _)) _ _))) <- takeWhile (storeAt' n) (reverse before) ]
        | Fix (CompoundStmt ss) <- nodes
        , (before, Fix (ExprStmt (Fix (UnaryExpr C.UopIncr x)))) <- zip (inits ss) ss
        , isVar n x
        ]
    storeAt' n = \case
        Fix (ExprStmt (Fix (AssignExpr (Fix (ArrayAccess (Fix VarExpr{}) i)) C.AopEq _))) -> isVar n i
        _ -> False
    counts =
        [ n
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ n) [])) (Just zero)) <- nodes
        , isZero zero, declared n
        , isJust (Map.lookup n (cxTypes ctx) >>= integerType (cxEnv ctx))
        , not (null (appends n))
        -- Ensure n is modified nowhere else.
        , length [ () | Just x <- map changed nodes, isVar n x ] == length (appends n)
        ]
    isZero x = case unparen x of
        Fix (LiteralExpr C.Int (L _ _ z)) -> z == "0"
        _                                 -> False
    arrays =
        [ a
        | Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ a) dims)) initial) <- nodes
        , declared a
        , length (typeShape ty) + length dims >= 2
        , case (dims, initial) of
            ([_], Nothing) -> True
            ([], Just e)   -> fresh e
            _              -> False
        , let slots = length [ () | Fix (ArrayAccess x _) <- nodes, isVar a x ]
              tests = length [ () | Fix (BinaryExpr x op y) <- nodes, op `elem` [C.BopEq, C.BopNe], (isVar a x && isNullptr y) || (isVar a y && isNullptr x) ]
              released = length
                  [ ()
                  | Fix (FunctionCall f args) <- nodes
                  , (k, arg) <- zip [0 ..] args, isVar a arg
                  , releasedAt (cxSummaries ctx) (cxTypes ctx) f k
                  ]
        , uses a == slots + tests + released
        -- Elements may only be read or assigned with '=' (no ++/--/& or
        -- compound assignment).
        , null [ () | Just x <- map changed nodes, isVar a x ]
        , null [ () | Fix (UnaryExpr o x) <- nodes, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress], slot a x ]
        , null [ () | Fix (AssignExpr x op _) <- nodes, op /= C.AopEq, slot a x ]
        ]
    slot a x = case unparen x of
        Fix (ArrayAccess y _) -> isVar a y
        _                     -> False
    -- Fresh heap allocation without double/void pointer arguments that could
    -- alias slots.
    fresh e = case unparen e of
        Fix (CastExpr _ x) -> fresh x
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) ->
            not (isVariable ctx f) && isFreshAlloc (cxEnv ctx) e && all plain args
        _ -> False
    plain arg = case unparen arg of
        Fix SizeofType{} -> True
        Fix SizeofExpr{} -> True
        Fix LiteralExpr{} -> True
        Fix (BinaryExpr x _ y) -> plain x && plain y
        x -> case exprType ctx x of
            Just t | isPointerType t -> ctPointers t == 1 && null (ctDims t) && ctName t /= "void"
            Just _ -> True
            Nothing -> False
    changed (Fix e) = case e of
        AssignExpr lhs _ _                                            -> Just lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> Just x
        _                                                             -> Nothing

-- | Collect (1) variables directly mutated or address-taken and (2) struct
-- field names directly mutated or address-taken in an AST subtree.
changedIn :: C.Node (Lexeme Text) -> (Set.Set Text, Set.Set Text)
changedIn body = (Set.fromList [ pathRoot p | p <- targets, null (pathSteps p) ], Set.fromList [ f | p <- targets, Field f : _ <- [reverse (pathSteps p)] ])
  where
    targets = concat
        [ case node of
            AssignExpr lhs _ _ -> maybe [] pure (readPathOf lhs)
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> maybe [] pure (readPathOf x)
            _ -> []
        | Fix node <- subnodes body ]

-- | Collect variables with address-of on the variable or a direct member (@&v@
-- or @&v.f@, but not @&v->f@).
addressTaken :: C.Node (Lexeme Text) -> Set.Set Text
addressTaken body = Set.fromList
    [ pathRoot p
    | Fix (UnaryExpr C.UopAddress x) <- subnodes body
    , Just p <- [readPathOf x]
    , all isField (pathSteps p)
    ]
  where
    isField = \case
        Field _ -> True
        _       -> False

------------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------------

exprType :: Ctx Text -> C.Node (Lexeme Text) -> Maybe CType
exprType ctx = typeOfExpr (cxEnv ctx) (cxTypes ctx)

isVariable :: Ctx Text -> Text -> Bool
isVariable ctx v = Map.member v (cxTypes ctx) || Map.member v (cxShapes ctx)

-- | Look up the nullability 'Contract' of a direct or indirect callee.
contractOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Contract
contractOf ctx f = case f of
    Fix (VarExpr (L _ _ name)) | not (isVariable ctx name) -> Map.lookup name (dFunctions (cxDecls ctx))
    _ -> exprType ctx f >>= \t -> Map.lookup (ctName t) (dFunctions (cxDecls ctx))

-- | Look up the buffer-size 'Signature' of a callee for paired buffer/length
-- checks.
signatureOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Signature
signatureOf ctx f = case f of
    Fix (VarExpr (L _ _ name)) | not (isVariable ctx name) -> Map.lookup name (envFunctions env)
    _ -> exprType ctx f >>= \t ->
        Map.lookup (ctName t) (envFunctions env)
        <|> Map.lookup (ctName (resolveType env t)) (envFunctions env)
  where
    env = cxEnv ctx

-- | Derive the declared pointer 'Shape' of an expression.
shapeOf :: Ctx Text -> C.Node (Lexeme Text) -> Shape
shapeOf ctx e@(Fix node) = case node of
    VarExpr (L _ _ v)
        | Just s <- Map.lookup v (cxShapes ctx) -> s
        | Map.member v (envConstStrings (cxEnv ctx)) -> [DeclNonnull]
        -- Unbound identifiers name program or library functions and have
        -- non-null addresses.
        | not (isVariable ctx v) -> [DeclNonnull]
        | otherwise -> []
    LiteralExpr C.ConstId (L _ _ v)
        | Map.member v (envConstStrings (cxEnv ctx)) -> [DeclNonnull]
    ParenExpr x -> shapeOf ctx x
    CastExpr _ x -> shapeOf ctx x
    PointerAccess b (L _ _ f) -> field b f
    MemberAccess b (L _ _ f) -> field b f
    UnaryExpr C.UopDeref x -> drop 1 (shapeOf ctx x)
    -- An element of an append-only array (appendedLists) is only guaranteed
    -- non-null when the index is proven to be below the count.
    ArrayAccess x i
        | Fix (VarExpr (L _ _ a)) <- checkedPlace x, Just n <- Map.lookup a (cxAppended ctx)
        , not (belowCount n (checkedPlace i)) -> DeclUnspecified : drop 2 (shapeOf ctx x)
    ArrayAccess (Fix (VarExpr (L pos _ _))) _
        | Just sh <- Map.lookup pos (cxAddressReads ctx) -> sh
    ArrayAccess x _ -> drop 1 (shapeOf ctx x)
    UnaryExpr C.UopAddress x -> DeclNonnull : shapeOf ctx x
    FunctionCall f _ -> maybe [] coReturn (contractOf ctx f)
    LiteralExpr C.String _ -> [DeclNonnull]
    BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
        if isPointer ctx a then shapeOf ctx a else shapeOf ctx b
    _ | isPointer ctx e -> [DeclUnspecified]
    _ -> []
  where
    belowCount n = \case
        Fix (VarExpr (L _ _ i)) -> cxBelow ctx (C.lexemePosn <$> getLexeme e) i n
        _                       -> False
    field b f = fromMaybe [] $ do
        st <- structOf ctx b
        Map.lookup (st, f) (dFields (cxDecls ctx))

-- | Resolve the struct or union type name of a base expression (value or
-- pointer).
structOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
structOf ctx b = ctName . resolveType (cxEnv ctx) <$> exprType ctx b

isPointer :: Ctx Text -> C.Node (Lexeme Text) -> Bool
isPointer ctx = maybe False isPointerType . exprType ctx

-- | Evaluate the flow-sensitive nullability of an expression without
-- buffer-length reasoning.
valueOf :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Null
valueOf ctx facts e@(Fix node)
    | isNullptr e = IsNull
    | isNamedByC e = NotNull
    | Just p <- readPathOf e, Just en <- Map.lookup (pathName p) facts = enNow en
    | otherwise = case node of
        ParenExpr x -> valueOf ctx facts x
        CastExpr _ x -> valueOf ctx facts x
        BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
            valueOf ctx facts (if isPointer ctx a then a else b)
        TernaryExpr c a b -> case (narrow ctx True c (Facts facts), narrow ctx False c (Facts facts)) of
            (Unreached, Facts f) -> valueOf ctx f b
            (Facts f, Unreached) -> valueOf ctx f a
            (Facts f, Facts g)   -> joinNull (valueOf ctx f a) (valueOf ctx g b)
            _                    -> NotNull
        _ -> declaredNull (shapeOf ctx e)

-- | True for predefined C string/char-array identifiers (@__FILE__@,
-- @__func__@), which are never null.
isNamedByC :: C.Node (Lexeme Text) -> Bool
isNamedByC (Fix node) = case node of
    VarExpr (L _ _ v)       -> v `elem` ["__FILE__", "__func__"]
    LiteralExpr _ (L _ _ v) -> v `elem` ["__FILE__", "__func__"]
    _                       -> False

-- | Strip parentheses and casts to recover the underlying expression tested by
-- a null check.
checkedPlace :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
checkedPlace e@(Fix node) = case node of
    ParenExpr x  -> checkedPlace x
    CastExpr _ x -> checkedPlace x
    _            -> e

-- | Refine facts after learning an expression's nullability, propagating to
-- copies and co-stored fields. Returns 'Unreached' on contradiction.
setNull :: Ctx Text -> C.Node (Lexeme Text) -> Null -> Facts -> Facts
setNull ctx e0 s facts = foldl' (flip found) (found e facts) copies
  where
    e = checkedPlace e0
    -- Propagate refinements between a copy and the source path.
    copies = case (facts, readPathOf e) of
        (Facts m, Just p) ->
            [ cpPlace c | Just en <- [Map.lookup (pathName p) m], Just c <- [enCopy en] ]
            ++ [ Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar (pathRoot (enPath en)))) | en <- Map.elems m, fmap cpPath (enCopy en) == Just p ]
        _ -> []
    found x acc = foldl' (\a o -> setOne ctx o NotNull a) (setOne ctx x s acc) (beside x)
    -- When a field is proven non-null, co-stored fields (dBeside) on the same
    -- object are also non-null.
    beside x
        | s /= NotNull = []
        | otherwise = case unFix x of
            PointerAccess b (L p c f) -> [ Fix (PointerAccess b (L p c o)) | o <- besideOf b f ]
            MemberAccess b (L p c f)  -> [ Fix (MemberAccess b (L p c o)) | o <- besideOf b f ]
            _                         -> []
    besideOf b f = maybe [] (\st -> Map.findWithDefault [] (st, f) (dBeside (cxDecls ctx))) (structOf ctx b)

-- | Refine nullability for a path. Return 'Unreached' if this contradicts
-- existing facts.
setOne :: Ctx Text -> C.Node (Lexeme Text) -> Null -> Facts -> Facts
setOne _ _ _ Unreached = Unreached
setOne ctx e s fs@(Facts facts)
    | contradicts (valueOf ctx facts e) = Unreached
    | Just p <- readPathOf e = setEntry (copied p (Entry s (declaredNull (shapeOf ctx e)) p (footOf ctx e) Nothing Set.empty)) fs
    | otherwise = fs
  where
    contradicts now = (now == NotNull && s == IsNull) || (now == IsNull && s == NotNull)
    -- Preserve copy link (and zero guards unless now proven NotNull).
    copied p en = case Map.lookup (pathName p) facts of
        Just old -> en { enCopy = enCopy old, enZeroWhenNull = if s == NotNull then Set.empty else enZeroWhenNull old }
        _        -> en

-- | Attach zero guards to every tracked entry not yet proven 'NotNull',
-- recording that those integer paths are @<= 0@ whenever the pointer is null.
addZeroGuards :: [ZeroGuard] -> Facts -> Facts
addZeroGuards [] facts = facts
addZeroGuards _ Unreached = Unreached
addZeroGuards gs (Facts m) =
    let gset = Set.fromList gs
    in Facts (Map.map (\en -> if enNow en == NotNull then en else en { enZeroWhenNull = enZeroWhenNull en <> gset }) m)

-- | Extract integer paths guaranteed to be @<= 0@ when a condition evaluates
-- to @truth@.
zeroedBy :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> [ZeroGuard]
zeroedBy ctx truth (Fix node) = case node of
    ParenExpr x                       -> zeroedBy ctx truth x
    UnaryExpr C.UopNot x              -> zeroedBy ctx (not truth) x
    BinaryExpr a C.BopAnd b | truth   -> zeroedBy ctx True a ++ zeroedBy ctx True b
    BinaryExpr a C.BopOr b | not truth -> zeroedBy ctx False a ++ zeroedBy ctx False b
    BinaryExpr a op b
        | Just k <- constOf b -> guardIf (nonPos op k truth) a
        | Just k <- constOf a, Just op' <- lookup op flipped -> guardIf (nonPos op' k truth) b
    _ | not truth -> guardIf True (Fix node)
    _ -> []
  where
    flipped = [(C.BopEq, C.BopEq), (C.BopNe, C.BopNe), (C.BopLt, C.BopGt), (C.BopLe, C.BopGe), (C.BopGt, C.BopLt), (C.BopGe, C.BopLe)]
    nonPos op k t = case (op, t) of
        (C.BopEq, True)  -> k <= 0
        (C.BopLe, True)  -> k <= 0
        (C.BopLt, True)  -> k <= 1
        (C.BopGt, False) -> k <= 0
        (C.BopGe, False) -> k <= 1
        (C.BopNe, False) -> k <= 0
        _                -> False
    guardIf ok e
        | ok
        , let x = checkedPlace e
        , Just p <- readPathOf x
        , isJust (exprType ctx x >>= integerType (cxEnv ctx))
        = [ZeroGuard p (footOf ctx x)]
        | otherwise = []

-- | Refine 'Facts' along the branch where a condition evaluates to @truth@.
narrow :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrow _ _ _ Unreached = Unreached
narrow ctx truth c@(Fix node) facts = case node of
    ParenExpr x -> narrow ctx truth x facts
    UnaryExpr C.UopNot x -> narrow ctx (not truth) x facts
    BinaryExpr a C.BopEq b
        | isNullptr b -> isNull truth a
        | isNullptr a -> isNull truth b
    BinaryExpr a C.BopNe b
        | isNullptr b -> isNull (not truth) a
        | isNullptr a -> isNull (not truth) b
    BinaryExpr a C.BopAnd b
        | truth ->
            let fa = narrow ctx True a facts
                fb = narrow ctx True b fa
            in addZeroGuards (filter (unchangedIn b) (zeroedBy ctx True a)) fb
        | otherwise ->
            let fa = narrow ctx False a facts
                fb = narrow ctx False b (narrow ctx True a facts)
            in joinFactsWith (zeroedBy ctx False a) (zeroedBy ctx False b) fa fb
    BinaryExpr a C.BopOr b
        | truth ->
            let fa = narrow ctx True a facts
                fb = narrow ctx True b (narrow ctx False a facts)
            in joinFactsWith (zeroedBy ctx True a) (zeroedBy ctx True b) fa fb
        | otherwise ->
            let fa = narrow ctx False a facts
                fb = narrow ctx False b fa
            in addZeroGuards (filter (unchangedIn b) (zeroedBy ctx False a)) fb
    BinaryExpr a op b
        | Just k <- constOf b, Just call <- resultOf a, op `elem` comparisons -> addZero (outsWhere call (comparedWith op k truth))
        | Just k <- constOf a, Just call <- resultOf b, Just op' <- lookup op flipped -> addZero (outsWhere call (comparedWith op' k truth))
        | Just call <- resultOf a, Just iv <- boundOf b, op `elem` comparisons -> addZero (outsWhere call (relatedTo op iv))
        | Just call <- resultOf b, Just iv <- boundOf a, Just op' <- lookup op flipped -> addZero (outsWhere call (relatedTo op' iv))
    _ | isPointer ctx c -> isNull (not truth) c
    _ | Just call <- resultOf c -> addZero (outsWhere call (comparedWith C.BopNe 0 truth))
    _ -> addZero facts
  where
    addZero = addZeroGuards (zeroedBy ctx truth c)
    unchangedIn expr g =
        let (assigned, storedFields) = changedIn expr
            hasCall = any (\case { Fix FunctionCall{} -> True; _ -> False }) (subnodes expr)
        in not hasCall
           && not (any (`Set.member` assigned) (pathVars (zgPath g)))
           && not (any (\case { Field f -> Set.member f storedFields; _ -> False }) (pathSteps (zgPath g)))
    isNull yes x = setNull ctx x (if yes then IsNull else NotNull) facts
    comparisons = [C.BopEq, C.BopNe, C.BopLt, C.BopLe, C.BopGt, C.BopGe]
    -- Flip relational operator when swapping operands (e.g. k < r -> r > k).
    flipped = [(C.BopEq, C.BopEq), (C.BopNe, C.BopNe), (C.BopLt, C.BopGt), (C.BopLe, C.BopGe), (C.BopGt, C.BopLt), (C.BopGe, C.BopLe)]
    -- Recover a direct function call being tested (directly or via an
    -- immutable binding in cxBound).
    resultOf (Fix e) = case e of
        ParenExpr x                          -> resultOf x
        FunctionCall (Fix (VarExpr (L _ _ f))) args -> Just (f, args)
        VarExpr (L _ _ v) | Just x <- Map.lookup v (cxBound ctx) -> resultOf x
        _                                    -> Nothing
    -- Look up the known integer range at this position. Fall back to the C
    -- integer type range.
    boundOf (Fix e) = case e of
        ParenExpr x -> boundOf x
        VarExpr (L pos _ v)
            | let held = Map.lookup v (cxTypes ctx) >>= integerType (cxEnv ctx)
                  lo = cxLeast ctx (Just pos) v <|> (held >>= rLow . itCanHold)
                  hi = cxMost ctx (Just pos) v <|> (held >>= rHigh . itCanHold)
            , isJust lo || isJust hi -> Just (lo, hi)
        _ -> Nothing
    -- Return-value intervals implied by comparing a call result against a
    -- value in [lo, hi].
    relatedTo op (lo, hi) = case if truth then op else negated op of
        o | o `elem` [C.BopGt, C.BopGe] -> maybe [(Nothing, Nothing)] (\k -> comparedWith o k True) lo
          | o `elem` [C.BopLt, C.BopLe] -> maybe [(Nothing, Nothing)] (\k -> comparedWith o k True) hi
        C.BopEq -> [(lo, hi)]
        _ -> [(Nothing, Nothing)]
    negated = \case
        C.BopLt -> C.BopGe
        C.BopGe -> C.BopLt
        C.BopLe -> C.BopGt
        C.BopGt -> C.BopLe
        C.BopEq -> C.BopNe
        C.BopNe -> C.BopEq
        o       -> o
    -- Refine out-parameters written non-null and parameters verified non-null
    -- by the callee for the matching return intervals.
    outsWhere (f, args) ivs = fromMaybe facts $ do
        os <- Map.lookup f (dOutSets (cxDecls ctx))
        return $ foldl' (\acc x -> setNull ctx x NotNull acc) facts $ concat
            [ case arg of
                UnaryExpr C.UopAddress var@(Fix (VarExpr (L _ _ x))) | Set.member x (cxOutVars ctx) -> [var]
                VarExpr (L _ _ x) | Set.member x (cxOutParams ctx) -> [Fix (UnaryExpr C.UopDeref (Fix arg))]
                _ -> []
            | k <- Set.toList (storedWhere os ivs)
            , Fix arg : _ <- [drop k args]
            ] ++
            -- Also mark fixed arguments that the callee verified non-null.
            [ var
            | k <- Set.toList (checkedWhere os ivs)
            , var@(Fix (VarExpr (L _ _ x))) : _ <- [drop k args]
            , Set.member x (cxFixed ctx)
            ]

-- | Evaluate a constant integer or boolean literal (with optional unary
-- negation and parentheses).
constOf :: C.Node (Lexeme Text) -> Maybe Integer
constOf (Fix e) = case e of
    ParenExpr x                        -> constOf x
    LiteralExpr C.Int (L _ _ t)        -> parseIntLiteral t
    LiteralExpr C.Bool (L _ _ "true")  -> Just 1
    LiteralExpr C.Bool (L _ _ "false") -> Just 0
    UnaryExpr C.UopMinus x             -> negate <$> constOf x
    _                                  -> Nothing

------------------------------------------------------------------------------
-- Changes
------------------------------------------------------------------------------

-- | True if a path involves pointer dereference or array indexing (not just
-- direct struct field accesses).
throughMemory :: Path -> Bool
throughMemory = any memory . pathSteps
  where
    memory = \case
        Field _ -> False
        _       -> True

-- | True if a path may be modified indirectly via calls or pointer stores
-- (memory indirection or escaped root variable).
changedElsewhere :: Ctx Text -> Path -> Bool
changedElsewhere ctx p = throughMemory p || Set.member (pathRoot p) (cxEscaped ctx)

forgetting :: (Entry -> Bool) -> Facts -> Facts
forgetting _ Unreached        = Unreached
forgetting gone (Facts facts) = Facts (Map.filter (not . gone) facts)

-- | Clear copy links matching the invalidation predicate on source paths.
uncopying :: (Copy -> Bool) -> Facts -> Facts
uncopying _ Unreached = Unreached
uncopying gone (Facts facts) = Facts (Map.mapMaybe (\en -> if maybe False gone (enCopy en) then kept en { enCopy = Nothing } else Just en) facts)

-- | Drop zero guards matching the invalidation predicate.
unguarding :: (ZeroGuard -> Bool) -> Facts -> Facts
unguarding _ Unreached = Unreached
unguarding gone (Facts facts) = Facts (Map.mapMaybe dropGuards facts)
  where
    dropGuards en
        | Set.null (enZeroWhenNull en) = Just en
        | otherwise =
            let gs = Set.filter (not . gone) (enZeroWhenNull en)
            in if Set.size gs == Set.size (enZeroWhenNull en) then Just en else kept en { enZeroWhenNull = gs }

-- | Before a statement clears zero guards, promote any 'MaybeNull' entry with a
-- zero guard proven @>= 1@ to 'NotNull'.
promoteNonEmpty :: Ctx Text -> Facts -> Facts
promoteNonEmpty _ Unreached = Unreached
promoteNonEmpty ctx (Facts facts) = Facts (Map.map promote facts)
  where
    promote en
        | enNow en == MaybeNull
        , any (\g -> maybe False (>= 1) (cxLeast ctx Nothing (pathName (zgPath g)))) (enZeroWhenNull en)
        = en { enNow = NotNull, enZeroWhenNull = Set.empty }
        | otherwise = en

footOf :: Ctx Text -> C.Node (Lexeme Text) -> [Loc]
footOf ctx = maybe [LSomewhere] (footprint (cxEnv ctx) (cxTypes ctx) (reached ctx)) . readPathOf

-- | True if code outside the function can access a variable (escaped globals,
-- address-taken locals, or arrays).
reached :: Ctx Text -> Text -> Bool
reached ctx v = Set.member v (cxEscaped ctx) || maybe False (not . null . ctDims . resolveType (cxEnv ctx)) (Map.lookup v (cxTypes ctx))

-- | Invalidate entries, copy links, and zero guards that a function call may
-- modify.
called :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> Facts
called ctx f args = unguarding (changes . zgFoot) . uncopying (changes . cpFoot) . forgetting (changes . enFoot) . promoteNonEmpty ctx
  where
    changes = mayChange (cxSummaries ctx) (callEffects (cxSummaries ctx) (cxTypes ctx) (reached ctx) (const Nothing) f args)

-- | Drop zero guards that may change when an lvalue is mutated in place
-- (e.g. @++n@ or @--n@).
killGuards :: Ctx Text -> C.Node (Lexeme Text) -> Facts -> Facts
killGuards _ _ Unreached = Unreached
killGuards ctx target facts0 =
    let facts = promoteNonEmpty ctx facts0
    in case readPathOf target of
        Just q  -> unguarding (\g -> dependsOnPath q (zgPath g) || storedAt ctx target (zgFoot g) (zgPath g)) facts
        Nothing -> unguarding (\g -> storedAt ctx target (zgFoot g) (zgPath g)) facts

dependsOnPath :: Path -> Path -> Bool
dependsOnPath q p
    | null (pathSteps q) = pathRoot q `elem` pathVars p
    | otherwise          = p `isPartOf` q

storedAt :: Ctx Text -> C.Node (Lexeme Text) -> [Loc] -> Path -> Bool
storedAt ctx lhs foot path = case storeAt (cxSummaries ctx) (cxTypes ctx) (reached ctx) lhs of
    Just e  -> mayChange (cxSummaries ctx) e foot
    Nothing -> not (isJust (readPathOf lhs)) && changedElsewhere ctx path

-- | Update facts for a store to @lhs@, invalidating any entries, copy links,
-- and zero guards that depend on or may alias @lhs@.
store :: Ctx Text -> C.Node (Lexeme Text) -> Null -> Set.Set ZeroGuard -> Facts -> Facts
store _ _ _ _ Unreached = Unreached
store ctx lhs s zs facts0 =
    let facts = promoteNonEmpty ctx facts0
    in case readPathOf lhs of
        Just q ->
            let killed p foot = dependsOnPath q p || storedAt ctx lhs foot p
                forgotten = unguarding (\g -> killed (zgPath g) (zgFoot g))
                    (uncopying (\c -> killed (cpPath c) (cpFoot c))
                        (forgetting (\en -> enPath en /= q && killed (enPath en) (enFoot en)) facts))
                shape = shapeOf ctx lhs
                zs' = if s == NotNull then Set.empty else Set.filter (\g -> not (killed (zgPath g) (zgFoot g))) zs
            in if null shape then forgotten else setEntry (Entry s (declaredNull shape) q (footOf ctx lhs) Nothing zs') forgotten
        Nothing -> unguarding (\g -> storedAt ctx lhs (zgFoot g) (zgPath g))
            (uncopying (\c -> storedAt ctx lhs (cpFoot c) (cpPath c))
                (forgetting (\en -> storedAt ctx lhs (enFoot en) (enPath en)) facts))

-- | Return the set of integer paths guaranteed to be @<= 0@ whenever an
-- expression evaluates to null.
zeroWhenNullOf :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Set.Set ZeroGuard
zeroWhenNullOf _ Unreached _ = Set.empty
zeroWhenNullOf ctx fs@(Facts m) e@(Fix node)
    | knownNull ctx m e == NotNull = Set.empty
    | Just p <- readPathOf e, Just en <- Map.lookup (pathName p) m = enZeroWhenNull en
    | otherwise = case node of
        ParenExpr x -> zeroWhenNullOf ctx fs x
        CastExpr _ x -> zeroWhenNullOf ctx fs x
        BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
            zeroWhenNullOf ctx fs (if isPointer ctx a then a else b)
        TernaryExpr c a b ->
            let ft = narrow ctx True c fs
                ff = narrow ctx False c fs
                branch Unreached _ _ = Nothing
                branch fs'@(Facts m') side gs = Just (knownNull ctx m' side, zeroWhenNullOf ctx fs' side <> Set.fromList gs)
            in case (branch ft a (zeroedBy ctx True c), branch ff b (zeroedBy ctx False c)) of
                (Nothing, Just (_, zb))           -> zb
                (Just (_, za), Nothing)           -> za
                (Just (NotNull, _), Just (_, zb)) -> zb
                (Just (_, za), Just (NotNull, _)) -> za
                (Just (_, za), Just (_, zb))      -> Set.intersection za zb
                _                                 -> Set.empty
        _ -> Set.empty

------------------------------------------------------------------------------
-- Checks
------------------------------------------------------------------------------

data Failure = Failure
    { flLoc    :: Maybe (Lexeme Text)
    , flWhat   :: Text
    , flUse    :: NullUse
    , flSurely :: Bool
    }
    deriving (Eq, Ord)

-- | Record statement check events: nullability violations, function calls with
-- non-null arguments and pointer returns.
data Event
    = Failed Failure
    | Calls Int (Set.Set Int)
      -- ^ Function call byte offset and 0-based indices of arguments proven
      -- non-null.
    | Returns Int Bool
      -- ^ Returned pointer expression byte offset and whether it is proven
      -- non-null.

type Walked = (Facts, [Event])

-- | Enforce that a pointer expression is non-null: emit a 'Failure' if it may
-- be null, and refine it to 'NotNull' afterwards.
required :: Ctx Text -> NullUse -> C.Node (Lexeme Text) -> Walked -> Walked
required _ _ _ done@(Unreached, _) = done
required ctx use e (fs@(Facts facts), errs) =
    let now = knownNull ctx facts e
    in ( setNull ctx e NotNull fs
       , errs ++ [ Failed (Failure (getLexeme e) (showNodePlain e) use (now == IsNull)) | now /= NotNull ] )

-- | Determine an expression's nullability, upgrading 'MaybeNull' to 'NotNull'
-- when buffer length, element count, zero guards, or a prior out-parameter
-- call proves it non-null.
knownNull :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Null
knownNull ctx facts e = case valueOf ctx facts e of
    MaybeNull | nonEmpty ctx facts e || countedHas ctx e || storedByCall ctx e -> NotNull
    v -> v

-- | True if any paired length or zero guard for an expression is known to be
-- @>= 1@.
nonEmpty :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Bool
nonEmpty ctx facts e = any (maybe False (>= 1) . cxLeast ctx (C.lexemePosn <$> getLexeme e)) (lengthsOf ctx facts e)

-- | True if an out-parameter call populated the variable and the bound return
-- value stays within intervals where the callee always stores non-null.
storedByCall :: Ctx Text -> C.Node (Lexeme Text) -> Bool
storedByCall ctx e = fromMaybe False $ do
    Fix (VarExpr (L _ _ x)) <- Just (checkedPlace e)
    (f, k, v) <- Map.lookup x (cxOutCalls ctx)
    os <- Map.lookup f (dOutSets (cxDecls ctx))
    let pos = C.lexemePosn <$> getLexeme e
    return (Set.member k (storedWhere os [(cxLeast ctx pos v, cxMost ctx pos v)]))

-- | True if a length-paired buffer has at least 1 known element (implying
-- non-nullness, since @nullptr@ has 0 elements and nullable values are
-- rejected when storing into counted fields).
countedHas :: Ctx Text -> C.Node (Lexeme Text) -> Bool
countedHas ctx e = counted e && maybe False (>= 1) (cxElements ctx e)
  where
    counted (Fix node) = case node of
        ParenExpr x       -> counted x
        VarExpr (L _ _ v) -> Map.member v (cxLengths ctx)
        _                 -> isJust (countedField ctx e)

-- | Return the buffer field name if an expression accesses a struct field
-- paired with a length in 'envPairs'. Storing @nullptr@ is permitted (buffer-
-- size analysis enforces length 0), whereas storing an unverified nullable
-- pointer is rejected.
countedField :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
countedField ctx (Fix node) = case node of
    ParenExpr x               -> countedField ctx x
    PointerAccess b (L _ _ f) -> field b f
    MemberAccess b (L _ _ f)  -> field b f
    _                         -> Nothing
  where
    field b f = do
        st <- structOf ctx b
        f <$ guard (any ((== f) . fpBuffer) (Map.findWithDefault [] st (envPairs (cxEnv ctx))))

-- | Collect path names of lengths, element counts, and zero guards that imply
-- a buffer expression is non-null when @>= 1@.
lengthsOf :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> [Text]
lengthsOf ctx facts e@(Fix node) = nub (entryGuards ++ case node of
    ParenExpr x               -> lengthsOf ctx facts x
    CastExpr _ x              -> lengthsOf ctx facts x
    VarExpr (L _ _ v)         -> toList (Map.lookup v (cxLengths ctx))
    -- Pointer arithmetic on null is undefined, so an offset pointer is null
    -- only if its base buffer is null.
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> lengthsOf ctx facts (if isPointer ctx a then a else b)
    PointerAccess b (L _ _ f) -> field (PointerAccess b) b f
    MemberAccess b (L _ _ f)  -> field (MemberAccess b) b f
    _                         -> [])
  where
    entryGuards = case readPathOf e >>= (`Map.lookup` facts) . pathName of
        Just en -> map (pathName . zgPath) (Set.toList (enZeroWhenNull en))
        Nothing -> []
    field access b f =
        [ pathName p
        | Just t <- [exprType ctx b]
        , fp <- Map.findWithDefault [] (ctName (resolveType (cxEnv ctx) t)) (envPairs (cxEnv ctx))
        , fpBuffer fp == f
        , len <- fpLength fp : toList (fpCount fp)
        , not (any (`Set.member` cxStored ctx) [f, fpLength fp, len])
        , Just p <- [readPathOf (Fix (access (L (C.AlexPn 0 0 0) C.IdVar len)))]
        ]

-- | Walk a sequence of expressions left-to-right, threading facts and
-- collecting events.
walkAll :: Ctx Text -> Facts -> [C.Node (Lexeme Text)] -> Walked
walkAll ctx facts = foldl (\(fs, errs) x -> (++) errs <$> walk ctx fs x) (facts, [])

walk :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
walk _ Unreached _ = (Unreached, [])
walk ctx facts call@(Fix node) = case node of
    SizeofExpr _ -> (facts, [])
    UnaryExpr C.UopDeref x -> required ctx Dereferenced x (walk ctx facts x)
    PointerAccess x _ -> required ctx Dereferenced x (walk ctx facts x)
    ArrayAccess x i -> required ctx Dereferenced x (walkAll ctx facts [x, i])
    UnaryExpr C.UopAddress x -> place facts x
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] ->
        let (fs, errs) = place facts x
            (fs', errs') = if isPointer ctx x then required ctx Offset x (fs, errs) else (fs, errs)
        in (killGuards ctx x fs', errs')
    AssignExpr lhs op rhs ->
        let (fs, errs) = place facts lhs `andThen` \fs0 -> walk ctx fs0 rhs
            (fs', errs') = if op `elem` [C.AopPlus, C.AopMinus] && isPointer ctx lhs
                           then required ctx Offset lhs (fs, errs)
                           else (fs, errs)
        in (++) errs' <$> assign fs' lhs op rhs
    BinaryExpr a C.BopPlus b
        | isPointer ctx a -> required ctx Offset a (walkAll ctx facts [a, b])
        | isPointer ctx b -> required ctx Offset b (walkAll ctx facts [a, b])
    BinaryExpr a C.BopMinus b
        | isPointer ctx a && not (isPointer ctx b) -> required ctx Offset a (walkAll ctx facts [a, b])
    BinaryExpr a C.BopAnd b ->
        let (fa, ea) = walk ctx facts a
            (fb, eb) = walk ctx (narrow ctx True a fa) b
        in (joinFacts (narrow ctx False a fa) fb, ea ++ eb)
    BinaryExpr a C.BopOr b ->
        let (fa, ea) = walk ctx facts a
            (fb, eb) = walk ctx (narrow ctx False a fa) b
        in (joinFacts (narrow ctx True a fa) fb, ea ++ eb)
    TernaryExpr c a b ->
        let (fc, ec) = walk ctx facts c
            (fa, ea) = walk ctx (narrow ctx True c fc) a
            (fb, eb) = walk ctx (narrow ctx False c fc) b
        in (joinFacts fa fb, ec ++ ea ++ eb)
    FunctionCall (Fix (VarExpr (L _ _ f))) args | isStatement f -> walkAll ctx facts args
    -- Expand known macros inline and attribute any failures to the call site.
    FunctionCall (Fix (LiteralExpr C.ConstId l@(L _ _ m))) args | Just body <- expandIn (cxSummaries ctx) m args ->
        (\evs -> [ Failed fl { flLoc = Just l } | Failed fl <- evs ]) <$> walk ctx facts body
    FunctionCall f args ->
        let callee = case f of
                Fix (VarExpr (L _ _ v)) | not (isVariable ctx v) -> (facts, [])
                -- Unexpanded macro invocation; not a function pointer.
                Fix (LiteralExpr C.ConstId _) -> (facts, [])
                _ -> required ctx Called f (walk ctx facts f)
            (fs, errs) = callee `andThen` \fs0 -> walkAll ctx fs0 args
            contract = contractOf ctx f
            name = case f of
                Fix (VarExpr (L _ _ n)) -> n
                _                       -> showNodePlain f
            given = [ (k, arg) | Just c <- [contract], (k, arg, Just (DeclNonnull : _)) <- zip3 [1 ..] args (coParams c ++ repeat Nothing) ]
            givenSet = Set.fromList (map fst given)
            paired =
                [ (k, arg, lenInt, lenArg)
                | Just sig <- [signatureOf ctx f]
                , (k, arg, Just param) <- zip3 [1 ..] args (sigParams sig ++ repeat Nothing)
                , Set.notMember k givenSet
                , Just j <- [paramLength param]
                , Just lenArg <- [lookup j (zip [0 ..] args)]
                , let lenInt = case drop j (sigParams sig) of
                          Just lenParam : _ -> integerType (cxEnv ctx) (paramType lenParam)
                          _                 -> Nothing
                ]
            (fs', errs') = foldl (\acc (k, arg) -> required ctx (ArgumentOf name k) arg acc) (fs, errs) given
            pairedErrs = case fs' of
                Unreached -> []
                Facts m ->
                    [ Failed (Failure (getLexeme arg) (showNodePlain arg) (ArgumentOf name k) (now == IsNull))
                    | (k, arg, lenInt, lenArg) <- paired
                    , let now = knownNull ctx m arg
                    , now /= NotNull
                    , mayPassNull ctx call lenInt 4 [] fs' arg lenArg
                    ]
            notNull = case fs of
                Facts m -> Set.fromList [ k | (k, arg) <- zip [0 ..] args, isPointer ctx arg, knownNull ctx m arg == NotNull ]
                Unreached -> Set.empty
        in (called ctx f args fs', errs' ++ pairedErrs ++ [ Calls (position call) notNull ])
    -- Statement nodes may appear inside expanded macros; step them normally.
    CompoundStmt stmts -> foldl (\(fs, errs) stmt -> (++) errs <$> stepStmt ctx fs stmt) (facts, []) stmts
    IfStmt c t e ->
        let (fc, ec) = walk ctx facts c
            (ft, et) = walk ctx (narrow ctx True c fc) t
            (fe, ee) = maybe (narrow ctx False c fc, []) (walk ctx (narrow ctx False c fc)) e
        in (joinFacts ft fe, ec ++ et ++ ee)
    _ -> walkAll ctx facts (toList node)
  where
    andThen (fs, errs) k = (++) errs <$> k fs
    -- Evaluate subexpressions of an lvalue (assignment target or address-of
    -- operand) without reading the lvalue itself.
    place fs x@(Fix n) = case n of
        ParenExpr y      -> place fs y
        MemberAccess y _ -> place fs y
        VarExpr _        -> (fs, [])
        _                -> walk ctx fs x
    -- A counted buffer is null only when its length is 0, which buffer-size
    -- analysis verifies across assignments.
    counted (Fix x) = case x of
        ParenExpr y       -> counted y
        CastExpr _ y      -> counted y
        VarExpr (L _ _ v) -> Map.member v (cxLengths ctx)
        _                 -> isJust (countedField ctx (Fix x))
    assign Unreached _ _ _ = (Unreached, [])
    assign fs@(Facts m) lhs op rhs =
        let now = if op == C.AopEq then knownNull ctx m rhs else valueOf ctx m lhs
            zs = if op == C.AopEq
                 then zeroWhenNullOf ctx fs rhs
                 else maybe Set.empty enZeroWhenNull (readPathOf lhs >>= (`Map.lookup` m) . pathName)
            -- Assigning to an undeclared identifier (e.g. errno): not a
            -- local/global variable, so no declared shape.
            declared = case lhs of
                Fix (VarExpr (L _ _ v)) | not (isVariable ctx v) -> []
                -- Assignments to an append-only pointer array (appendedLists)
                -- must store non-null pointers at every index.
                Fix (ArrayAccess x _) | Fix (VarExpr (L _ _ a)) <- checkedPlace x, Map.member a (cxAppended ctx) -> drop 1 (shapeOf ctx x)
                _                                               -> shapeOf ctx lhs
            nonnull = op == C.AopEq && (declaredNull declared == NotNull || (isJust (countedField ctx lhs) && now == MaybeNull && not (counted rhs)))
            (fs', errs) = if nonnull then required ctx (StoredIn (showNodePlain lhs)) rhs (fs, []) else (fs, [])
        in (store ctx lhs (if nonnull then NotNull else now) (if nonnull then Set.empty else zs) fs', errs)

-- | True for synthetic CFG branch assumptions (@__tokstyle_*@) and @assert@,
-- which constrain state without side effects.
isStatement :: Text -> Bool
isStatement f = "__tokstyle_" `T.isPrefixOf` f || f == "assert"

stepStmt :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
stepStmt _ Unreached _ = (Unreached, [])
stepStmt ctx facts stmt@(Fix node) = case node of
    -- Branch conditions are evaluated in the preceding block; only apply
    -- narrowing here.
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) [c]))
        | f == "__tokstyle_assume_true" -> (narrow ctx True c facts, [])
        | f == "__tokstyle_assume_false" -> (narrow ctx False c facts, [])
        | f == "assert" -> narrow ctx True c <$$> walk ctx facts c
    -- Calls to noreturn functions make subsequent statements unreachable.
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))
        | Platform.neverReturns f -> (Unreached, concatMap (snd . walk ctx facts) args)
    -- Array declarations are never null; only walk their initialisers.
    VarDeclStmt (Fix (VarDecl _ _ (_ : _))) mInit -> maybe (facts, []) (walk ctx facts) mInit
    VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) _)) mInit ->
        let var = Fix (VarExpr l)
        in case mInit of
            Nothing -> (unguarding ((v `elem`) . pathVars . zgPath) (uncopying ((v `elem`) . pathVars . cpPath) (forgetting (\en -> v `elem` pathVars (enPath en)) facts)), [])
            Just ini ->
                let (fs, errs) = walk ctx facts ini
                in case fs of
                    Unreached -> (Unreached, errs)
                    Facts m ->
                        let now = knownNull ctx m ini
                            nonnull = declaredNull (shapeOf ctx var) == NotNull
                            zs = if nonnull then Set.empty else zeroWhenNullOf ctx fs ini
                            (fs', errs') = if nonnull then required ctx (StoredIn v) ini (fs, errs) else (fs, errs)
                        in (copyOf (store ctx var (if nonnull then NotNull else now) zs fs'), errs')
    Return (Just e) ->
        let (fs, errs0) = walk ctx facts e
            errs = errs0 ++ [ Returns (position e) (knownNull ctx m e == NotNull) | Facts m <- [fs], isPointer ctx e ]
        in if declaredNull (cxReturn ctx) == NotNull then required ctx (ReturnedFrom (cxName ctx)) e (fs, errs) else (fs, errs)
    _ -> walk ctx facts stmt
  where
    f <$$> (fs, errs) = (f fs, errs)
    -- Record a non-escaping local pointer initialised from a non-trivial path
    -- as a copy of that path until either changes.
    copyOf fs = case (fs, unFix stmt) of
        (Facts m, VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) [])) (Just ini))
            | not (reached ctx v), not (null (shapeOf ctx (Fix (VarExpr l))))
            , let place = checkedPlace ini, Just q <- readPathOf place, not (null (pathSteps q)) ->
                let var = Fix (VarExpr l)
                    old = Map.findWithDefault (Entry (knownNull ctx m var) (declaredNull (shapeOf ctx var)) (Path v []) [] Nothing Set.empty) v m
                in Facts (Map.insert v old { enCopy = Just (Copy q place (footOf ctx place)) } m)
        _ -> fs

-- | Initial facts on function entry: each nullable buffer parameter paired
-- with a length parameter gets a 'ZeroGuard' on that length.
startFacts :: Ctx Text -> Facts
startFacts ctx = Facts $ Map.fromList
    [ (p, Entry decl decl (Path p []) (footOf ctx pNode) Nothing (Set.singleton (ZeroGuard (Path len []) (footOf ctx lenNode))))
    | (p, len) <- cxParamLengths ctx
    , let pNode = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))
          lenNode = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar len))
          decl = declaredNull (shapeOf ctx pNode)
    , decl /= NotNull
    ]

-- | Run the nullability fixpoint over a function's CFG and collect all events
-- (failures, call-site non-null arguments, and returned-pointer facts).
eventsOf :: Ctx Text -> Map (Int, Int) Known -> C.Node (Lexeme Text) -> [Event]
eventsOf ctx least defn =
    let cfg0 = runIdentity (buildCFG ctx defn (startFacts ctx))
        -- Map (blockId, stmt) to its index; duplicate statements in the same
        -- block drop to Nothing.
        places = Map.fromListWith (\_ _ -> Nothing)
            [ ((cfgNodeId n, stmt), Just i) | n <- Map.elems cfg0, (i, stmt) <- zip [0 ..] (cfgStmts n) ]
        knownAt k stmt = Map.lookup (k, stmt) places >>= id >>= \i -> Map.lookup (k, i) least
        cfg = fst (runIdentity (fixpoint ctx { cxKnown = knownAt } (cxName ctx) cfg0))
        before = storedBefore cfg
        block n = concat (snd (mapAccumL (step (cfgNodeId n)) (cfgInFacts n, Map.findWithDefault Set.empty (cfgNodeId n) before) (zip [0 ..] (cfgStmts n))))
        step k (fs, stored) (i, stmt) =
            let stored' = stored <> snd (changedIn stmt)
                known = Map.lookup (k, i) least
                (fs', errs) = stepStmt (knowing known ctx) { cxStored = stored' } fs stmt
            in ((fs', stored'), errs)
    in concatMap block (Map.elems cfg)

-- | Check whether a paired buffer argument may be null while its length
-- argument may be @>= 1@, case-splitting on ternary expressions in either
-- argument (up to the given depth).
mayPassNull :: Ctx Text -> C.Node (Lexeme Text) -> Maybe IntType -> Int -> [(Bool, C.Node (Lexeme Text))] -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool
mayPassNull _ _ _ _ _ Unreached _ _ = False
mayPassNull ctx call lenInt depth conds fs@(Facts m) arg0 lenArg0
    | depth > 0, Fix (TernaryExpr c a b) <- unparenArg arg0 =
        mayPassNull ctx call lenInt (depth - 1) ((True, c) : conds) (narrow ctx True c fs) a lenArg0
        || mayPassNull ctx call lenInt (depth - 1) ((False, c) : conds) (narrow ctx False c fs) b lenArg0
    | depth > 0, Just (c, a, b) <- splitLenTernary lenArg0 =
        mayPassNull ctx call lenInt (depth - 1) ((True, c) : conds) (narrow ctx True c fs) arg0 a
        || mayPassNull ctx call lenInt (depth - 1) ((False, c) : conds) (narrow ctx False c fs) arg0 b
    | otherwise =
        knownNull ctx m arg0 /= NotNull
        && cxMayNeedNonNull ctx call (reverse conds) lenInt lenArg0 (lengthsOf ctx m arg0)
  where
    unparenArg (Fix (ParenExpr x))  = unparenArg x
    unparenArg (Fix (CastExpr _ x)) = unparenArg x
    unparenArg x                    = x
    splitLenTernary (Fix (ParenExpr x)) = splitLenTernary x
    splitLenTernary (Fix (CastExpr ty x)) =
        (\(c, a, b) -> (c, Fix (CastExpr ty a), Fix (CastExpr ty b))) <$> splitLenTernary x
    splitLenTernary (Fix (TernaryExpr c a b)) = Just (c, a, b)
    splitLenTernary _ = Nothing

defaultMayNeedNonNull :: C.Node (Lexeme Text) -> [(Bool, C.Node (Lexeme Text))] -> Maybe IntType -> C.Node (Lexeme Text) -> [Text] -> Bool
defaultMayNeedNonNull _ _ _ lenArg argLens =
    maybe True (> 0) (constOf lenArg)
    && not (maybe False ((`elem` argLens) . pathName) (readPathOf lenArg))

-- | Specialise a function context with buffer-size facts ('Known') for the
-- current statement.
knowing :: Maybe Known -> Ctx Text -> Ctx Text
knowing known ctx = ctx
    { cxLeast = maybe (\_ _ -> Nothing) knownLeast known
    , cxMost = maybe (\_ _ -> Nothing) knownMost known
    , cxElements = maybe (const Nothing) knownElements known
    , cxBelow = maybe (\_ _ _ -> False) knownBelow known
    , cxMayNeedNonNull = maybe defaultMayNeedNonNull knownMayNeedNonNull known
    }

-- | Compute for each CFG block the set of struct fields that may have been
-- modified along any path from entry before reaching that block.
storedBefore :: CFG Text a -> Map Int (Set.Set Text)
storedBefore cfg = go (Set.empty <$ cfg)
  where
    own = foldMap (snd . changedIn) . cfgStmts <$> cfg
    go ins =
        let ins' = (\n -> foldMap (\p -> Map.findWithDefault Set.empty p ins <> Map.findWithDefault Set.empty p own) (cfgPreds n)) <$> cfg
        in if ins' == ins then ins else go ins'

-- | Summarise each function's return paths: for functions with out-parameters
-- (pointer-to-pointer) or null-checked fixed pointer parameters, record per
-- return interval which out-parameters are written non-null and which
-- parameters are proven non-null on that path.
outSetsIn :: [(Ctx Text, Map (Int, Int) Known, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map Text OutSets
outSetsIn fns = Map.fromList
    [ (cxName ctx, OutSets returns)
    | (ctx, least, defn@(Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) _)), dNodes) <- fns
    , let indexed = [ (k, p) | (k, param) <- zip [0 ..] params, Just p <- [getParamName param] ]
          outs = [ (k, p) | (k, p) <- indexed, maybe False ((>= 2) . ctPointers) (Map.lookup p (cxTypes ctx)) ]
          -- Fixed single-pointer parameters compared against nullptr.
          compared = Set.fromList [ v | Fix (BinaryExpr a o b) <- dNodes, o `elem` [C.BopEq, C.BopNe], (Fix (VarExpr (L _ _ v)), n) <- [(a, b), (b, a)], isNullptr n ]
          checkable = [ (k, p) | (k, p) <- indexed, Set.member p compared, Set.member p (cxFixed ctx)
                               , maybe False ((\t -> ctPointers t + length (ctDims t) == 1) . resolveType (cxEnv ctx)) (Map.lookup p (cxTypes ctx)) ]
    , not (null outs && null checkable)
    -- Treat out-parameter pointees as DeclUnspecified on entry, since callers
    -- may pass pointers to null regardless of annotations.
    , let open = foldl' (\m (_, p) -> Map.adjust (\case o : _ : rest -> o : DeclUnspecified : rest; sh -> sh) p m) (cxShapes ctx) outs
          stored fs p = case fs of
              Unreached -> True
              Facts m   -> maybe False ((== NotNull) . enNow) (readPathOf (Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))))) >>= (`Map.lookup` m) . pathName)
          checked fs p = case fs of
              Unreached -> True
              Facts m   -> maybe False ((== NotNull) . enNow) (Map.lookup p m)
          returns = [ Returned (returned known e) (Set.fromList [ k | (k, p) <- outs, stored fs p ]) (Set.fromList [ k | (k, p) <- checkable, checked fs p ])
                    | (fs, e, known) <- returnsIn ctx { cxShapes = open } least defn ]
    , any (\r -> not (Set.null (rtStored r) && Set.null (rtChecked r))) returns
    ]
  where
    returned known e = case constOf e of
        Just c -> (Just c, Just c)
        Nothing -> case unFix (checkedPlace e) of
            VarExpr (L pos _ v) | Just kn <- known -> (knownLeast kn (Just pos) v, knownMost kn (Just pos) v)
            _ -> (Nothing, Nothing)

-- | Collect the nullability facts, returned expression, and buffer-size facts
-- at every @return@ statement in a function (splitting ternary return
-- expressions into separate branches).
returnsIn :: Ctx Text -> Map (Int, Int) Known -> C.Node (Lexeme Text) -> [(Facts, C.Node (Lexeme Text), Maybe Known)]
returnsIn ctx least defn =
    let cfg0 = runIdentity (buildCFG ctx defn (Facts Map.empty))
        cfg = fst (runIdentity (fixpoint ctx (cxName ctx) cfg0))
        block n = snd (mapAccumL (step (cfgNodeId n)) (cfgInFacts n) (zip [0 ..] (cfgStmts n)))
        step k fs (i, stmt) = (fst (stepStmt ctx fs stmt), case unFix stmt of
            Return (Just e) -> Just [ (fs', e', Map.lookup (k, i) least) | (fs', e') <- cases fs e ]
            _               -> Nothing)
        -- Split ternary returns to preserve narrowed facts per branch.
        cases fs e = case unFix e of
            ParenExpr x       -> cases fs x
            TernaryExpr c a b -> cases (narrow ctx True c fs) a ++ cases (narrow ctx False c fs) b
            _                 -> [(fs, e)]
    in concat (catMaybes (concatMap block (Map.elems cfg)))

-- | Collect pre-call nullability facts, callee name, and arguments for every
-- standalone direct call statement in a function.
callsIn :: Ctx Text -> C.Node (Lexeme Text) -> [(Facts, Text, [C.Node (Lexeme Text)])]
callsIn ctx defn =
    let cfg0 = runIdentity (buildCFG ctx defn (Facts Map.empty))
        cfg = fst (runIdentity (fixpoint ctx (cxName ctx) cfg0))
        block n = snd (mapAccumL step (cfgInFacts n) (cfgStmts n))
        step fs stmt = (fst (stepStmt ctx fs stmt), case unFix stmt of
            ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) -> Just (fs, f, args)
            _                                                             -> Nothing)
    in catMaybes (concatMap block (Map.elems cfg))

-- | Find closed-world setters called only directly that store two fixed
-- parameters into fields of an object in adjacent statements. Return @(fn, kc,
-- ko)@ triples where every reachable call passes @nullptr@ for @kc@ or a
-- non-null value for @ko@.
verifiedSetters :: Set.Set Text -> [(Ctx Text, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Set.Set (Text, Int, Int)
verifiedSetters closed fns = Set.fromList
    [ (name, kc, ko)
    | (name, kc, ko) <- candidates
    , Set.member name closed
    , let named = Map.findWithDefault 0 name mentions
          calls = [ (ctx, fs, args) | (ctx, fs, f, args) <- allCalls, f == name ]
    , named == length calls
    , and [ case fs of
              Unreached -> True
              Facts m   -> case (drop kc args, drop ko args) of
                  (c : _, o : _) -> knownNull ctx m c == IsNull || knownNull ctx m o == NotNull
                  _              -> False
          | (ctx, fs, args) <- calls ]
    ]
  where
    setters = Set.fromList [ n | (n, _, _) <- candidates ]
    -- Total identifier references to each candidate setter across the program.
    mentions = Map.fromListWith (+) [ (f, 1 :: Int) | (_, _, dNodes) <- fns, Fix (VarExpr (L _ _ f)) <- dNodes, Set.member f setters ]
    candidates = nub
        [ (cxName ctx, kc, ko)
        | (ctx, Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ ps)) _), dNodes) <- fns
        , let paramIdx = Map.fromList [ (p, k) | (k, param) <- zip [0 ..] ps, Just p <- [getParamName param] ]
        , Fix (CompoundStmt ss) <- dNodes
        , (s1, rest) <- zip ss (drop 1 (tails ss))
        , s2 <- take 1 rest
        , (b1, v1) <- stored s1, (b2, v2) <- stored s2, b1 == b2
        , (c, o) <- [(v1, v2), (v2, v1)]
        , Just kc <- [Map.lookup c paramIdx], Just ko <- [Map.lookup o paramIdx]
        , Set.member c (cxFixed ctx), Set.member o (cxFixed ctx)
        ]
    stored (Fix st) = case st of
        ExprStmt (Fix (AssignExpr (Fix (PointerAccess b _)) C.AopEq (Fix (VarExpr (L _ _ v))))) -> [(showNodePlain b, v)]
        ExprStmt (Fix (AssignExpr (Fix (MemberAccess b _)) C.AopEq (Fix (VarExpr (L _ _ v))))) -> [(showNodePlain b, v)]
        _ -> []
    allCalls =
        [ (ctx, fs, f, args)
        | (ctx, defn, dNodes) <- fns
        , any (\case Fix (VarExpr (L _ _ f)) -> Set.member f setters; _ -> False) dNodes
        , (fs, f, args) <- callsIn ctx defn ]

-- | Infer co-stored struct fields @(struct, c) -> [o]@: fields that are only
-- ever written together on the same object in adjacent call-free assignments,
-- where every write to @c@ either sets @c@ to @nullptr@ or sets @o@ to a
-- non-null value. Since zero-initialised objects start with both null,
-- proving @c@ non-null implies @o@ is non-null.
besideIn :: Env -> Set.Set Text -> Set.Set (Text, Int, Int) -> [(Ctx Text, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map (Text, Text) [Text]
besideIn env withBytes verified fns = Map.filter (not . null) $ Map.mapWithKey (\k os -> filter (holds k) (Set.toList os)) candidates
  where
    wholeWritten = Set.fromList
        [ ctName t'
        | (ctx, defn, dNodes) <- fns
        , let shadowed = Map.keysSet (paramsOf defn) <> Set.fromList [ v | Fix (VarDecl _ (L _ _ v) _) <- dNodes ]
        , Fix (AssignExpr lhs op rhs) <- dNodes
        , not (op == C.AopEq && isZeroValue env shadowed rhs)
        , Just t <- [typeOfExpr env (cxTypes ctx) lhs]
        , let t' = resolveType env t
        , ctPointers t' == 0, Map.member (ctName t') (envStructs env)
        ]
    excluded = structsWithin env (withBytes <> wholeWritten)
    stores = concatMap storesIn fns
    candidates = Map.fromListWith (<>)
        [ ((st, f), Map.keysSet (Map.delete f run))
        | (Just st, f, Just run) <- stores
        , Set.notMember st excluded
        ]
    -- A write with an unresolved base struct type conservatively matches any
    -- struct containing that field.
    to st f (st', f', _) = f' == f && maybe True (== st) st'
    holds (st, c) o = Set.notMember st excluded
        && and [ maybe False (\run -> paired (Map.lookup c run) (Map.lookup o run)) r | x@(_, _, r) <- stores, to st c x ]
        && and [ maybe False (Map.member c) r | x@(_, _, r) <- stores, to st o x ]
    paired (Just (vc, kc, fn)) (Just (vo, ko, _)) =
        vc == IsNull || vo == NotNull || fromMaybe False ((\i j -> Set.member (fn, i, j) verified) <$> kc <*> ko)
    paired _ _ = False
    -- Every field write in a function, paired with its surrounding call-free
    -- same-object store run (if plain).
    storesIn (ctx, defn, dNodes) =
        let runs = Map.unions (map (runIn ctx (paramsOf defn)) [ ss | Fix (CompoundStmt ss) <- dNodes ])
        in [ (structOf ctx b, f, Map.lookup p runs) | (b, f, p) <- concatMap fieldsWritten dNodes ]
    fieldsWritten (Fix node) = case node of
        AssignExpr lhs _ _                              -> field lhs
        UnaryExpr C.UopAddress x                        -> field x
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> field x
        _                                               -> []
    field (Fix x) = case x of
        PointerAccess b (L p _ f) -> [(b, f, p)]
        MemberAccess b (L p _ f)  -> [(b, f, p)]
        ParenExpr y               -> field y
        _                         -> []
    -- Map each field write position in a side-effect-free run of plain
    -- assignments to the values and parameter indices stored to all fields of
    -- the same base object in that run. Keep parameter indices per field so
    -- verifiedSetters only connects the matching (c, o) pair.
    runIn ctx params ss = Map.unions
        [ Map.fromList
            [ (p, Map.fromList [ (f, (v, k, cxName ctx)) | (b', _, _, f, v, k) <- run, b' == b ])
            | (b, bfields, p, _, _, _) <- run
            , Set.disjoint bfields writtenFields
            ]
        | run <- runsOf (map (plainStore ctx params) ss)
        , let writtenFields = Set.fromList [ f | (_, _, _, f, _, _) <- run ] ]
    paramsOf defn = case defn of
        Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ ps)) _) ->
            Map.fromList [ (p, k) | (k, param) <- zip [0 :: Int ..] ps, Just p <- [getParamName param] ]
        _ -> Map.empty
    runsOf xs = case break isJust xs of
        (_, [])  -> []
        (_, ys) -> let (run, rest) = span isJust ys in catMaybes run : runsOf rest
    baseFields b = Set.fromList
        [ f
        | Fix n <- subnodes b
        , f <- case n of
            PointerAccess _ (L _ _ fld) -> [fld]
            MemberAccess _ (L _ _ fld)  -> [fld]
            _                           -> []
        ]
    plainStore ctx params (Fix st) = case st of
        ExprStmt (Fix (AssignExpr (Fix lhs) C.AopEq rhs)) | changesNothing rhs ->
            let k = case rhs of
                    Fix (VarExpr (L _ _ v)) | Set.member v (cxFixed ctx) -> Map.lookup v params
                    _                                                    -> Nothing
            in case lhs of
                PointerAccess b (L p _ f) | changesNothing b -> Just (showNodePlain b, baseFields b, p, f, valueOf ctx Map.empty rhs, k)
                MemberAccess b (L p _ f) | changesNothing b  -> Just (showNodePlain b, baseFields b, p, f, valueOf ctx Map.empty rhs, k)
                _ -> Nothing
        _ -> Nothing

-- | Results of the nullability analysis: nullability violations, non-null
-- argument indices at each call site, and non-null status of each returned
-- pointer expression.
data Nulls = Nulls
    { nuFailures :: [(FilePath, Failure)]
    , nuNotNull  :: Map FilePath (IntMap.IntMap (Set.Set Int))
    , nuReturns  :: Map FilePath (IntMap.IntMap Bool)
    , nuFiles    :: [(FilePath, [C.Node (Lexeme Text)])]
    , nuEnv      :: Env
    }

nullFiles :: Nulls -> [(FilePath, [C.Node (Lexeme Text)])]
nullFiles = nuFiles

nullEnv :: Nulls -> Env
nullEnv = nuEnv

-- | Run the nullability analysis across all parsed files, using integer and
-- buffer-size facts from 'Sizes'.
analyseNullability :: Sizes -> [(FilePath, [C.Node (Lexeme Text)])] -> Nulls
analyseNullability sizes _parsed =
    let files = scopeMacros (sizeDesugared sizes)
        nodes = concatMap snd files
        env = collectEnv nodes
        decls0 = declsOf nodes
        perFileBase =
            [ (file, [ (ctx, Map.findWithDefault Map.empty loc fileLeast, defn)
                     | (ctx, loc, defn) <- concatMap (functionsIn env decls0 summaries) ns ])
            | (file, ns) <- files
            , let fileLeast = Map.findWithDefault Map.empty file least
            ]
        fns0 = [ (ctx, mLeast, defn, subnodes defn) | (_, fs) <- perFileBase, (ctx, mLeast, defn) <- fs ]
        withDecls ds = [ (ctx { cxDecls = ds }, mLeast, defn, dNodes) | (ctx, mLeast, defn, dNodes) <- fns0 ]
        -- Iterate out-parameter summaries (up to 4 rounds) so transitive
        -- out-parameter forwarding converges.
        outSets = settle (4 :: Int) (outSetsIn fns0)
        settle n os
            | n <= 0 = os
            | otherwise = let os' = outSetsIn (withDecls decls0 { dOutSets = os }) in if os' == os then os else settle (n - 1) os'
        defns0 = [ (ctx, defn, dNodes) | (ctx, _, defn, dNodes) <- fns0 ]
        decls = decls0 { dBeside = besideIn env (sizeWithBytes sizes <> sizeExternal sizes) (verifiedSetters (sizeClosed sizes) defns0) defns0, dOutSets = outSets }
        least = leastBefore sizes
        summaries = sizeSummaries sizes
        perFile =
            [ (file, evs)
            | (file, fs) <- perFileBase
            , let evs =
                      [ ev
                      | (ctx, mLeast, defn) <- fs
                      , Set.notMember (cxName ctx) (sizeUnreached sizes)
                      , ev <- eventsOf ctx { cxDecls = decls } mLeast defn
                      ]
            ]
    in Nulls
        { nuFailures = nubOrd [ (file, fl) | (file, evs) <- perFile, Failed fl <- evs ]
        -- A call or return may run on multiple paths such as a loop. Intersect
        -- facts to retain only facts valid on every visit.
        , nuNotNull = Map.fromListWith (IntMap.unionWith Set.intersection)
            [ (file, IntMap.fromListWith Set.intersection [ (pos, ks) | Calls pos ks <- evs ]) | (file, evs) <- perFile ]
        , nuReturns = Map.fromListWith (IntMap.unionWith (&&))
            [ (file, IntMap.fromListWith (&&) [ (pos, ok) | Returns pos ok <- evs ]) | (file, evs) <- perFile ]
        , nuFiles = files
        , nuEnv = env
        }

-- | Convert nullability failures into 'ErrorInfo' diagnostics.
nullErrors :: Nulls -> [ErrorInfo p]
nullErrors nulls =
    [ ErrorInfo (flLoc fl) [InFile file] (MayBeNull (unscopeStatic (flWhat fl)) (unscopeNullUse (flUse fl)) (flSurely fl)) []
    | (file, fl) <- nuFailures nulls
    ]

-- | Strip 'scopeStatics' disambiguation suffixes from a 'NullUse' description.
unscopeNullUse :: NullUse -> NullUse
unscopeNullUse = \case
    ArgumentOf f i -> ArgumentOf (unscopeStatic f) i
    StoredIn p     -> StoredIn (unscopeStatic p)
    ReturnedFrom f -> ReturnedFrom (unscopeStatic f)
    UsedBy f       -> UsedBy (unscopeStatic f)
    u              -> u

-- | Run 'analyseNullability' and return all 'nullErrors'.
checkNullability :: Sizes -> [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkNullability sizes = nullErrors . analyseNullability sizes

-- | Return the 0-based indices of pointer arguments proven non-null at a call
-- site. Partially apply to @file@ to resolve the file's table once.
notNullAt :: Nulls -> FilePath -> C.Node (Lexeme Text) -> Set.Set Int
notNullAt nulls file =
    let byPos = Map.findWithDefault IntMap.empty file (nuNotNull nulls)
    in \call -> IntMap.findWithDefault Set.empty (position call) byPos

-- | Check whether a returned pointer expression (the operand of @return@) is
-- proven non-null. Partially apply to @file@ to resolve the file's table once.
notNullReturned :: Nulls -> FilePath -> C.Node (Lexeme Text) -> Bool
notNullReturned nulls file =
    let byPos = Map.findWithDefault IntMap.empty file (nuReturns nulls)
    in \e -> IntMap.findWithDefault False (position e) byPos

-- | Byte offset of an expression's leading lexeme (0 if absent).
position :: C.Node (Lexeme Text) -> Int
position e = maybe 0 (\(L (C.AlexPn o _ _) _ _) -> o) (getLexeme e)

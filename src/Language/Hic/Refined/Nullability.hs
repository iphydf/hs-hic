{-# LANGUAGE BangPatterns          #-}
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
import           Control.Parallel.Strategies              (parMap, rpar, rseq,
                                                           runEval)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..))
import           Data.Foldable                            (toList)
import qualified Data.IntMap.Strict                       as IntMap
import           Data.List                                (inits, mapAccumL,
                                                           nub, tails, zip4)
import qualified Data.List                                as List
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
                                                           buildCFG,
                                                           endsInReturn,
                                                           exitNodes, fixpoint)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           ErrorInfo (..),
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (Known (..), Sizes,
                                                           leastBefore,
                                                           sizeClosed,
                                                           sizeDesugared,
                                                           sizeExternal,
                                                           sizeOutside,
                                                           sizeSummaries,
                                                           sizeUnreached,
                                                           sizeWithBytes)
import           Language.Hic.Refined.BufferSize.Checks   (integerTypeOf,
                                                           passedTo, putIn,
                                                           testsNull)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           FieldPair (..),
                                                           Param (..),
                                                           Precondition (..),
                                                           Signature (..),
                                                           changesNothing,
                                                           collectEnv,
                                                           declSubnodes,
                                                           declType,
                                                           envConstRange,
                                                           fieldsGiven,
                                                           functionDefns,
                                                           hasOwnBraces,
                                                           integerType,
                                                           isFloatType,
                                                           isFreshAlloc,
                                                           isNullptr,
                                                           isPointerType,
                                                           isZeroValue,
                                                           localsOf,
                                                           resolveType,
                                                           structsWithin,
                                                           subnodes,
                                                           topSubnodes,
                                                           typeBytes,
                                                           typeOfDecl,
                                                           typeOfExpr,
                                                           withOverwritten,
                                                           zeroInitialiser)
import           Language.Hic.Refined.BufferSize.Escape   (keptParams)
import           Language.Hic.Refined.BufferSize.Integers (IntType (..),
                                                           Range (..),
                                                           commonType,
                                                           keepsValue,
                                                           parseIntLiteral)
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.Effects             (Loc (..), Summaries,
                                                           callEffects,
                                                           expandIn, footprint,
                                                           forgedStructs,
                                                           functionTargets,
                                                           mayChange,
                                                           releasedAt,
                                                           scopeMacros, storeAt,
                                                           typesFromOutside)
import           Language.Hic.Refined.Inference.Libraries (libraryDecls)
import qualified Language.Hic.Refined.Inference.Platform  as Platform
import           Language.Hic.Refined.NullReturns         (NullOnlyIf (..),
                                                           nullConditions,
                                                           nullOnlyIfs)
import           Language.Hic.Refined.SameObjects         (hasControl)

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
    { dFunctions  :: Map Text Contract
      -- ^ Function contracts and function-pointer typedef contracts.
    , dFields     :: Map (Text, Text) Shape
      -- ^ Field shapes keyed by @(structOrUnion, field)@.
    , dGlobals    :: Map Text Shape
    , dArrays     :: Map Text Int
      -- ^ Array typedef names mapped to dimension counts ('arrayTypedefs').
    , dBeside     :: Map (Text, Text) [Text]
      -- ^ Co-stored struct fields (e.g. a callback and its userdata pointer)
      -- guaranteed non-null whenever the key field is non-null ('besideIn').
    , dOutSets    :: Map Text OutSets
      -- ^ Per-return-interval summaries of out-parameters written non-null,
      -- parameters proven non-null, and 'dWanted' parameters written behind
      -- ('outSetsIn').
    , dNullOnlyIf :: Map Text NullOnlyIf
      -- ^ When each function that only tests its arguments may return null.
    , dTargets    :: Map Text [Text]
      -- ^ The functions that a call through a function pointer typedef may reach
      -- ('functionTargets').
    , dNeeded     :: Map Text (Set.Set Int)
      -- ^ The 0-based parameters of each function pointer typedef that must not
      -- be null for some function a call may reach, though the typedef doesn't
      -- say so.
    , dPasses     :: Map Text [Passed]
      -- ^ Parameters that each function passes to other functions ('passesIn').
    , dWanted     :: Map Text (Set.Set Int)
      -- ^ The 0-based parameters that are given the address of a local without a
      -- value ('wantedIn').
    , dDefined    :: Set.Set Text
    , dKeeps      :: Map Text (Set.Set Int)
      -- ^ The 0-based parameters that each function may keep ('keptParams').
    , dSole       :: Map Text (Set.Set Int)
      -- ^ The 0-based parameters that only ever get the address of a local that
      -- nothing else has ('soleAddresses').
    , dStoredWith :: Map (Text, Text) [(Int, Text)]
      -- ^ For each callback field, the other fields of the object that a call
      -- through the callback passes. We store them with the 0-based argument
      -- positions ('passedWith').
    , dUnions     :: Set.Set Text
    , dUnseen     :: Set.Set Text
      -- ^ The functions that are declared, but not defined.
    }

-- | A callback parameter and another parameter that is passed to the callback
-- somewhere. All parameters and argument positions are 0-based.
data Passed = Passed
    { psCallback :: Int
    , psPosition :: Int
    , psValue    :: Int
    }
    deriving (Eq, Ord)

-- | Return-path summary: per return interval, out-parameters written non-null,
-- parameters proven non-null, and 'dWanted' parameters written behind.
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
    , rtSet     :: Set.Set Int
      -- ^ 0-based indices of the parameters in 'dWanted' behind which the
      -- function stored something before this return.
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

-- | Return the parameter indices behind which something is stored on all paths
-- where the return interval overlaps any given interval.
setWhere :: OutSets -> [Interval] -> Set.Set Int
setWhere = holdingWhere rtSet

holdingWhere :: (Returned -> Set.Set Int) -> OutSets -> [Interval] -> Set.Set Int
holdingWhere which os ivs = case [ which r | r <- osReturns os, any (overlaps (rtNumber r)) ivs ] of
    []       -> Set.empty
    st : sts -> List.foldl' Set.intersection st sts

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

-- | Get a shape that covers two definitions of a field, e.g. one per build.
eitherShape :: Shape -> Shape -> Shape
eitherShape a b
    | a == b    = a
    | otherwise = map (const DeclNullable) (if length a >= length b then a else b)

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
    , dFields = Map.unionWith mergeShape (Map.fromListWith eitherShape (concatMap fields nodes)) (Map.fromList (concatMap fields libraryDecls))
    , dGlobals = Map.fromList (concatMap globals nodes)
    , dArrays = arrays
    , dBeside = Map.empty
    , dOutSets = Map.empty
    , dNullOnlyIf = Map.empty
    , dTargets = Map.empty
    , dNeeded = Map.empty
    , dPasses = Map.empty
    , dWanted = Map.empty
    , dDefined = defined
    , dKeeps = Map.empty
    , dSole = Map.empty
    , dStoredWith = Map.empty
    , dUnions = Set.fromList [ name | Fix (Union (L _ _ name) _) <- concatMap topSubnodes (nodes ++ libraryDecls) ]
    , dUnseen = Set.fromList [ name | Fix (FunctionDecl _ (Fix (FunctionPrototype _ (L _ _ name) _))) <- concatMap topSubnodes nodes ]
        `Set.difference` defined
    }
  where
    defined = Set.fromList [ name | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _) <- concatMap functionDefns nodes ]
    arrays = arrayTypedefs (nodes ++ libraryDecls)
    merge (Contract p1 r1 w1) (Contract p2 r2 w2) =
        Contract (zipWith (\a b -> mergeShape <$> a <*> b) p1 p2) (mergeShape r1 r2) (zipWith (&&) w1 w2)
    -- If two declarations disagree, a caller must keep to the strict one, and
    -- can't rely on a result that one of them says may be null.
    mergeStrict c1 c2 =
        let c = merge c1 c2
        in c { coParams = zipWith3 (\a b s -> either' DeclNonnull <$> a <*> b <*> s) (coParams c1) (coParams c2) (coParams c)
             , coReturn = either' DeclNullable (coReturn c1) (coReturn c2) (coReturn c) }
    either' q a b s
        | q `elem` take 1 a ++ take 1 b = q : drop 1 s
        | otherwise                     = s
    contracts = Map.fromListWith mergeStrict (concatMap prototypes nodes)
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
        ConstDecl ty (L _ _ name)                         -> [(name, typeShape ty)]
        FunctionDefn{}                                    -> []
        Struct{}                                          -> []
        Union{}                                           -> []
        _                                                 -> concatMap globals (toList node)

-- | Make the contract of each function pointer typedef hold for all functions
-- that a call through it may reach. Such a function can return or store null
-- where the typedef says otherwise. See 'dNeeded' for the parameters that must
-- not be null.
withTargets :: Decls -> Decls
withTargets decls = decls
    { dFunctions = Map.map (uncurry (List.foldl' reaching)) reached'
    , dNeeded = Map.filter (not . Set.null) (Map.map (\(c, gs) -> foldMap (needs c) gs) reached')
    }
  where
    reached' = Map.mapWithKey (\t c -> (c, [ g | f <- Map.findWithDefault [] t (dTargets decls), Just g <- [Map.lookup f (dFunctions decls)] ])) (dFunctions decls)
    reaching c g = c
        { coReturn = gives (coReturn c) (coReturn g)
        , coParams = zipWith (\p q -> maybe p Just (stores <$> p <*> q)) (coParams c) (coParams g ++ repeat Nothing)
        }
    gives (DeclNonnull : inner) sh | declaredNull sh /= NotNull = DeclNullable : inner
    gives r _                                                   = r
    stores (d : inner) (_ : inner') = d : gives inner inner'
    stores p _                      = p
    needs c g = Set.fromList [ k | (k, Just p, Just (DeclNonnull : _)) <- zip3 [0 ..] (coParams c) (coParams g), declaredNull p /= NotNull ]

------------------------------------------------------------------------------
-- Facts
------------------------------------------------------------------------------

data Null = NotNull | MaybeNull | IsNull
    | Unset
      -- ^ May have no value yet. This is an entry of its own ('entryKey'), also
      -- for integers.
    deriving (Show, Eq)

joinNull :: Null -> Null -> Null
joinNull a b
    | a == b               = a
    | Unset `elem` [a, b]  = Unset
    | otherwise            = MaybeNull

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
      -- ^ Printed path names mapped to 'Entry', omitting entries that match the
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
setEntry en (Facts facts) = Facts (Map.alter (const (kept en)) (entryKey en) facts)

entryKey :: Entry -> Text
entryKey en = (if enNow en == Unset then "?" else "") <> pathName (enPath en)

------------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------------

-- | Per-function analysis context.
data Ctx l = Ctx
    { cxEnv       :: Env
    , cxDecls     :: Decls
    , cxTypes     :: Map Text CType
      -- ^ In-scope types for parameters, locals, and globals.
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
      -- ^ Append-only local pointer arrays mapped to their element count
      -- ('appendedLists').
    , cxAddressReads   :: Map C.AlexPosn Shape
      -- ^ Element shapes for reads from local @const@ address-of pointer arrays
      -- ('addressArrayReads').
    , cxKnown     :: Int -> C.Node (Lexeme Text) -> Maybe Known
      -- ^ Lookup for buffer-size facts at a CFG block and statement, used by
      -- 'knowing' to populate 'cxLeast', 'cxMost', 'cxElements', 'cxBelow',
      -- 'cxMayNeedNonNull', and 'cxHoldsAt'.
    , cxHoldsAt   :: C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool
      -- ^ Whether a comparison of integers holds where an expression of the
      -- current statement is evaluated ('knownHolds').
    , cxHolds     :: C.Node (Lexeme Text) -> Bool
      -- ^ 'cxHoldsAt' for the call whose result 'proved' is asked about.
    , cxSummaries :: Summaries
      -- ^ Interprocedural write-effect summaries.
    , cxTests     :: Map Text (C.Node (Lexeme Text))
      -- ^ The condition of each variable that keeps the result of one. The variable
      -- never changes.
    , cxSettled   :: Set.Set Text
      -- ^ The parameters and variables that never change. A pointer in a condition
      -- has to be one of these.
    , cxBound     :: Map Text (C.Node (Lexeme Text))
      -- ^ Local variables initialised from a function call and never
      -- reassigned, mapped to that call. The value is always the result of the
      -- call.
    , cxOutVars   :: Set.Set Text
      -- ^ Set of variables never directly assigned and passed by address in
      -- exactly one call.
    , cxOutCalls  :: Map Text (Text, Int, Text)
      -- ^ Subset of 'cxOutVars' populated by a call bound in 'cxBound', mapped
      -- to @(callee, argIndex, resultVar)@.
    , cxOutKept   :: Map (Text, Text) (Set.Set Int)
      -- ^ For each result variable in 'cxBound' and each variable of
      -- 'cxOutVars' and 'cxOutParams' in the arguments of that call, the byte
      -- offsets of the uses where the stored value can't have changed yet
      -- ('unchanged').
    , cxOutParams :: Set.Set Text
      -- ^ Pointer-to-pointer parameters forwarded bare to exactly one call and
      -- never assigned, address-taken, or stored through (except immediately
      -- before a return).
    , cxFixed     :: Set.Set Text
      -- ^ Non-escaping parameters and locals never reassigned or address-taken.
    , cxUnset     :: Set.Set Text
      -- ^ Locals that may never have been set, or hold or point to pointers that
      -- weren't ('unsetRoots').
    , cxSetCalls  :: Map Path [(Text, Int, Text)]
      -- ^ The calls that get the address of each variable, or a parameter that
      -- points to a place, with its 0-based position and the variable in
      -- 'cxBound' that has the result.
    , cxParams    :: Map Text Int
    , cxStoredWith :: Map Int [(Int, C.Node (Lexeme Text))]
      -- ^ For each store to a callback field, by byte offset, the values stored
      -- in the fields that a call passes to the callback. We keep the 0-based
      -- argument positions with them ('storedWith').
    , cxAfter     :: Map Text (Set.Set C.AlexPosn)
      -- ^ See 'afterDecls'.
    , cxAssumed   :: [C.Node (Lexeme Text)]
      -- ^ Conditions of the leading asserts that callers answer for.
    }

instance DataFlow Identity Ctx Text Facts () where
    emptyFacts _ = return Unreached
    join _ a b = return (joinFacts a b)
    transfer ctx _ k facts stmt = return (fst (stepStmt (knowing (cxKnown ctx k stmt) ctx) facts stmt), Set.empty)
    pureTransfer _ = True

-- | Find the parameters of @closed@ functions that get the address of a local in
-- every call, where the caller takes that address only once.
soleAddresses :: Set.Set Text -> [C.Node (Lexeme Text)] -> Map Text (Set.Set Int)
soleAddresses closed nodes = Map.mapMaybeWithKey everyCall (Map.fromListWith (++) [ (g, [ks]) | (g, ks) <- calls ])
  where
    everyCall g kss
        | Map.lookup g named == Just (length kss) = Just (foldr1 Set.intersection kss)
        | otherwise                               = Nothing
    named = Map.fromListWith (+) [ (g, 1 :: Int) | n <- nodes, Fix (VarExpr (L _ _ g)) <- subnodes n, Set.member g closed ]
    calls =
        [ (g, Set.fromList [ k | (k, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v))))) <- zip [0 ..] args, Map.lookup v declared == Just 1, Map.lookup v taken == Just 1 ])
        | Fix (FunctionDefn _ _ body) <- concatMap functionDefns nodes
        , let bodyNodes = subnodes body
              declared = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- bodyNodes ]
              taken = Map.fromListWith (+) [ (pathRoot p, 1 :: Int) | Fix (UnaryExpr C.UopAddress x) <- bodyNodes, Just p <- [readPathOf x], not (throughMemory p) ]
        , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- bodyNodes, Set.member g closed ]

-- | Get the byte offsets where variables are used in a list of statements before
-- anything that satisfies @changes@ can have run. An offset that is there twice,
-- as in the copies of an unrolled loop, only counts if that holds for both.
unchanged :: [Text] -> (C.Node (Lexeme Text) -> Bool) -> [C.Node (Lexeme Text)] -> Set.Set Int
unchanged vars changes = uncurry Set.difference . snd . List.foldl' go (False, (Set.empty, Set.empty))
  where
    go acc@(changed, found@(before, later)) n@(Fix node) = case node of
        VarExpr (L (C.AlexPn o _ _) _ v) | v `elem` vars -> (changed, if changed then (before, Set.insert o later) else (Set.insert o before, later))
        -- The arguments come before the call.
        FunctionCall f args -> after (List.foldl' go acc (f : args))
        AssignExpr{} -> after (List.foldl' go acc (toList node))
        IfStmt c t e ->
            let (tested, inTest) = go acc c
                (first, inFirst) = go (tested, inTest) t
                (second, inSecond) = maybe (tested, inFirst) (go (tested, inFirst)) e
            in ((first && not (leaves t)) || (second && not (maybe False leaves e)), inSecond)
        -- A loop comes back to what is before the change.
        _ | isLoop node -> List.foldl' go (changed || any changes (subnodes n), found) (toList node)
          | otherwise   -> List.foldl' go acc (toList node)
      where
        after (changed', found') = (changed' || changes n, found')
    isLoop = \case
        ForStmt{}     -> True
        WhileStmt{}   -> True
        DoWhileStmt{} -> True
        _             -> False
    leaves (Fix node) = case node of
        Return{}                -> True
        CompoundStmt ss@(_ : _) -> leaves (last ss)
        _                       -> False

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
            -- Locals in separate blocks can have the same name.
            repeated = Map.keysSet (Map.filter (> 1) (Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- bodyNodes ]))
            bound = Map.fromList
                [ (v, call)
                | Fix (VarDeclStmt (Fix (VarDecl ty (L _ _ v) [])) (Just call@(Fix FunctionCall{}))) <- bodyNodes
                , Set.notMember v repeated, Set.notMember v assignedTo
                , keepsResult (integerType env (typeOfDecl ty)) (integerTypeOf env types call) ]
            keepsResult to from = to == from || maybe False (keepsValue from to . itCanHold) from
            addressed = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- bodyNodes ]
            settled = Set.filter (\v -> Set.notMember v repeated && Set.notMember v assignedTo && Map.notMember v addressed && Set.notMember v escaped) $
                ownNames <> Set.fromList [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just _)) <- bodyNodes ]
            tests = Map.fromList
                [ (v, cond)
                | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just cond)) <- bodyNodes
                , Set.member v settled, isCondition cond ]
            isCondition (Fix e) = case e of
                ParenExpr x          -> isCondition x
                UnaryExpr C.UopNot _ -> True
                BinaryExpr _ op _    -> op `elem` [C.BopAnd, C.BopOr, C.BopEq, C.BopNe]
                _                    -> False
            givenToCalls = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (FunctionCall _ args) <- bodyNodes, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) <- args ]
            outVars = Set.fromList [ v | (v, 1) <- Map.toList addressed, Map.lookup v givenToCalls == Just 1, Set.notMember v repeated, Set.notMember v assignedTo ]
            outCalls = Map.fromList
                [ (x, (f, k, v))
                | (v, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) <- Map.toList bound
                , (k, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ x))))) <- zip [0 ..] args
                , Set.member x outVars ]
            -- A function can keep the address, so a later call may change the
            -- value stored by the first one.
            outKept = Map.fromList
                [ ((v, x), unchanged [v, x] (\st -> not unkept && mayWrite x (footOf ctx0 place) st) rest)
                | Fix (CompoundStmt ss) <- bodyNodes
                , (Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just (Fix (FunctionCall f args)))), rest) <- zip ss (drop 1 (tails ss))
                , Map.member v bound
                , (k, arg) <- zip [0 ..] args
                , (x, place) <- outPlace arg
                -- Nothing else has the address of a local that the call doesn't
                -- keep.
                , let unkept = releases f k && case arg of
                          Fix (UnaryExpr C.UopAddress _) -> Set.member x outVars && Map.member x localTypes
                          _ -> or [ Set.member j (Map.findWithDefault Set.empty name (dSole decls)) && releases (Fix (VarExpr (L loc C.IdVar name))) j | (p, j) <- zip names [0 ..], p == x ] ]
            releases f k = case f of
                Fix (VarExpr (L _ _ g)) -> maybe False (Set.notMember k) (Map.lookup g (dKeeps decls))
                _                       -> False
            outPlace arg = case arg of
                Fix (UnaryExpr C.UopAddress place@(Fix (VarExpr (L _ _ x)))) -> [(x, place)]
                Fix (VarExpr (L _ _ x)) | Set.member x outParams              -> [(x, Fix (UnaryExpr C.UopDeref arg))]
                _                                                             -> []

            -- Stores through @x@ itself count in 'storedThrough'.
            mayWrite x foot (Fix node') = case node' of
                FunctionCall f args -> mayChange summaries (callEffects summaries types (reached ctx0) (const Nothing) f args) foot
                AssignExpr lhs _ _ | through (unFix lhs) /= Just x -> maybe False (\e -> mayChange summaries e foot) (storeAt summaries types (reached ctx0) lhs)
                _ -> False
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
            ctx0 = Ctx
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
                , cxHoldsAt = \_ _ -> False
                , cxHolds = const False
                , cxAppended = Map.empty
                , cxAddressReads = addressArrayReads env body
                , cxKnown = \_ _ -> Nothing
                , cxSummaries = summaries
                , cxBound = bound
                , cxTests = tests
                , cxSettled = settled
                , cxOutVars = outVars
                , cxOutCalls = Map.empty
                , cxOutKept = Map.empty
                , cxOutParams = outParams
                , cxFixed = fixed
                , cxParams = Map.fromList (zip names [0 ..])
                , cxStoredWith = Map.empty
                , cxUnset = unsetRoots env decls types (Map.keysSet localTypes) bodyNodes
                , cxSetCalls = Map.fromListWith (++)
                    [ (place, [(f, k, v)])
                    | (v, Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) <- Map.toList bound
                    , (k, arg) <- zip [0 ..] args, Just place@(Path x steps) <- [behind arg]
                    , null steps || steps == [Deref] && Set.member x fixed ]
                , cxAssumed = []
                , cxAfter = afterDecls body
                }
            ctx = ctx0 { cxOutCalls = outCalls, cxOutKept = outKept }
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
        CompoundStmt ss -> (fst (List.foldl' step (Map.empty, active) ss), active)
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
    , startsWith n a
    ]
  where
    nodes = subnodes body
    declared v = length [ () | Fix (VarDecl _ (L _ _ v') _) <- nodes, v' == v ] == 1
    -- The count must start at 0 again wherever the array does.
    startsWith n a = or
        [ True
        | Fix (CompoundStmt ss) <- nodes
        , any (declares a) ss
        , any (declares n) (concatMap subnodes ss) ]
    declares v = \case
        Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') _)) _) -> v' == v
        _                                                  -> False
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
        -- The condition was true or false before the branch changed something.
        TernaryExpr _ a b | not (changesNothing a && changesNothing b) -> joinNull (valueOf ctx facts a) (valueOf ctx facts b)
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
setNull ctx e0 s facts = List.foldl' (flip found) (found e facts) copies
  where
    e = checkedPlace e0
    -- Propagate refinements between a copy and the source path.
    copies = case (facts, readPathOf e) of
        (Facts m, Just p) ->
            [ cpPlace c | Just en <- [Map.lookup (pathName p) m], Just c <- [enCopy en] ]
            ++ [ Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar (pathRoot (enPath en)))) | en <- Map.elems m, fmap cpPath (enCopy en) == Just p ]
        _ -> []
    found x acc = List.foldl' (\a o -> setOne ctx o NotNull a) (setOne ctx x s acc) (beside x)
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
    -- There is nothing to set behind a null pointer.
    | s == IsNull, Just p <- readPathOf e = set p (forgetting (\en -> enNow en == Unset && enPath en `isThrough` p) fs)
    | Just p <- readPathOf e = set p fs
    | otherwise = fs
  where
    set p = setEntry (copied p (Entry s (declaredNull (shapeOf ctx e)) p (footOf ctx e) Nothing Set.empty))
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
    in Facts (Map.map (\en -> if enNow en `elem` [NotNull, Unset] then en else en { enZeroWhenNull = enZeroWhenNull en <> gset }) m)

-- | Extract integer paths guaranteed to be @<= 0@ when a condition evaluates
-- to @truth@.
zeroedBy :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> [ZeroGuard]
zeroedBy ctx truth (Fix node) = case node of
    ParenExpr x                       -> zeroedBy ctx truth x
    UnaryExpr C.UopNot x              -> zeroedBy ctx (not truth) x
    BinaryExpr a C.BopAnd b | truth   -> unlessChanged b (zeroedBy ctx True a) ++ zeroedBy ctx True b
    BinaryExpr a C.BopOr b | not truth -> unlessChanged b (zeroedBy ctx False a) ++ zeroedBy ctx False b
    BinaryExpr a op b
        | Just k <- constOf b -> guardIf (nonPos op k truth && comparesValues ctx a b) a
        | Just k <- constOf a, Just op' <- lookup op flipped -> guardIf (nonPos op' k truth && comparesValues ctx a b) b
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
        , Just x <- uncast ctx e
        , Just p <- readPathOf x
        , isJust (exprType ctx x >>= integerType (cxEnv ctx))
        = [ZeroGuard p (footOf ctx x)]
        | otherwise = []

-- | Whether two integers keep their values when C converts them to a common
-- type for a comparison. @-1@ changes if the other integer is a @uint32_t@.
comparesValues :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool
comparesValues ctx a b = fromMaybe False $ do
    ta <- integerTypeOf (cxEnv ctx) (cxTypes ctx) a
    tb <- integerTypeOf (cxEnv ctx) (cxTypes ctx) b
    let same t e = keepsValue (Just t) (Just (commonType ta tb)) (maybe (itCanHold t) (\k -> Range (Just k) (Just k)) (constOf e))
    return (same ta a && same tb b)

-- | Strip parentheses and the casts that keep the value of an integer.
uncast :: Ctx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text))
uncast ctx e = case unFix e of
    ParenExpr x  -> uncast ctx x
    CastExpr _ x -> do
        from <- typeOf x
        to <- typeOf e
        guard (keepsValue (Just from) (Just to) (itCanHold from))
        uncast ctx x
    _            -> Just e
  where
    typeOf = integerTypeOf (cxEnv ctx) (cxTypes ctx)

-- | Get the guards from the left side of @&&@ or @||@ that still hold after the
-- right side.
unlessChanged :: C.Node (Lexeme Text) -> [ZeroGuard] -> [ZeroGuard]
unlessChanged b gs = if changesNothing b then gs else []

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
                fb = narrow ctx True b (evaluated b fa)
            in addZeroGuards (unlessChanged b (zeroedBy ctx True a)) fb
        | otherwise ->
            let fa = narrow ctx False a facts
                fb = narrow ctx False b (evaluated b (narrow ctx True a facts))
            in joinFactsWith (zeroedBy ctx False a) (zeroedBy ctx False b) fa fb
    BinaryExpr a C.BopOr b
        | truth ->
            let fa = narrow ctx True a facts
                fb = narrow ctx True b (evaluated b (narrow ctx False a facts))
            in joinFactsWith (zeroedBy ctx True a) (zeroedBy ctx True b) fa fb
        | otherwise ->
            let fa = narrow ctx False a facts
                fb = narrow ctx False b (evaluated b fa)
            in addZeroGuards (unlessChanged b (zeroedBy ctx False a)) fb
    BinaryExpr a op b
        | op `elem` [C.BopEq, C.BopNe], not (comparesValues ctx a b), Just k <- sizeGiven b, Just t <- integerTypeOf (cxEnv ctx) (cxTypes ctx) a
        , keepsValue Nothing (Just t) (Range (Just k) (Just k)), Just call <- resultOf a -> addZero (outsWhere call (comparedWith op k truth))
        | not (comparesValues ctx a b) -> addZero facts
        | Just k <- constOf b, Just call <- resultOf a, op `elem` comparisons -> addZero (outsWhere call (comparedWith op k truth))
        | Just k <- constOf a, Just call <- resultOf b, Just op' <- lookup op flipped -> addZero (outsWhere call (comparedWith op' k truth))
        | Just call <- resultOf a, Just iv <- boundOf b, op `elem` comparisons -> addZero (outsWhere call (relatedTo op iv))
        | Just call <- resultOf b, Just iv <- boundOf a, Just op' <- lookup op flipped -> addZero (outsWhere call (relatedTo op' iv))
    _ | isPointer ctx c -> isNull (not truth) c
    _ | Just call <- resultOf c -> addZero (outsWhere call (comparedWith C.BopNe 0 truth))
    VarExpr (L _ _ v) | Just cond <- Map.lookup v (cxTests ctx) -> addZero (List.foldl' (\fs (yes, x) -> setNull ctx x (if yes then NotNull else IsNull) fs) facts (keptTests truth cond))
    _ -> addZero facts
  where
    -- Get the pointers that we know something about if a condition had this result.
    keptTests yes = go Set.empty yes
      where
        go seen y e = case unFix e of
            ParenExpr x                         -> go seen y x
            UnaryExpr C.UopNot x                -> go seen (not y) x
            BinaryExpr a C.BopAnd b | y         -> go seen y a ++ go seen y b
            BinaryExpr a C.BopOr b | not y      -> go seen y a ++ go seen y b
            BinaryExpr a op b
                | op `elem` [C.BopEq, C.BopNe], isNullptr b -> [ (y == (op == C.BopNe), x) | x <- settledPointer a ]
                | op `elem` [C.BopEq, C.BopNe], isNullptr a -> [ (y == (op == C.BopNe), x) | x <- settledPointer b ]
            VarExpr (L _ _ w)
                | Set.notMember w seen, Just cond <- Map.lookup w (cxTests ctx) -> go (Set.insert w seen) y cond
            _                                   -> [ (y, x) | x <- settledPointer e ]
    settledPointer x = case unFix x of
        VarExpr (L _ _ w) | Set.member w (cxSettled ctx), isPointer ctx x -> [x]
        ParenExpr y -> settledPointer y
        _           -> []
    addZero = addZeroGuards (zeroedBy ctx truth c)
    -- The right side of @&&@ and @||@ is evaluated after the left side was
    -- tested, so it can change what we learned from that.
    -- The integer facts are the ones from after the whole condition, so we can't
    -- use them here.
    evaluated e fs
        | changesNothing e = fs
        | otherwise = fst (walk (knowing Nothing ctx) fs e)
    isNull yes x = case (setNull ctx x (if yes then IsNull else NotNull) facts, resultOf (checkedPlace x)) of
        (Facts m, Just call) -> settingWhere call (comparedWith C.BopEq 0 yes) (Facts m)
        (fs, _)              -> fs
    -- A size that isn't negative stays the same in any type that can hold it.
    sizeGiven e = case unFix (checkedPlace e) of
        SizeofExpr x                -> exprType ctx x >>= exactBytes
        SizeofType ty               -> exactBytes (typeOfDecl ty)
        LiteralExpr C.Int (L _ _ t) -> parseIntLiteral t
        _                           -> Nothing
    exactBytes t = case typeBytes (cxEnv ctx) t of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing
    -- Add the places that the callee sets for these results.
    settingWhere (_, f, args) ivs fs = case Map.lookup f (dOutSets (cxDecls ctx)) of
        Just os -> nowSet [ arg | k <- Set.toList (setWhere os ivs), arg <- take 1 (drop k args) ] fs
        Nothing -> fs
    comparisons = [C.BopEq, C.BopNe, C.BopLt, C.BopLe, C.BopGt, C.BopGe]
    -- Flip relational operator when swapping operands (e.g. k < r -> r > k).
    flipped = [(C.BopEq, C.BopEq), (C.BopNe, C.BopNe), (C.BopLt, C.BopGt), (C.BopLe, C.BopGe), (C.BopGt, C.BopLt), (C.BopGe, C.BopLe)]
    -- Recover a direct function call being tested (directly or via an
    -- immutable binding in cxBound). Also return the variable, or 'Nothing' if
    -- it's tested directly.
    resultOf (Fix e) = case e of
        ParenExpr x                          -> resultOf x
        FunctionCall (Fix (VarExpr (L _ _ f))) args -> Just (Nothing, f, args)
        VarExpr (L (C.AlexPn o _ _) _ v) | Just x <- Map.lookup v (cxBound ctx) -> (\(_, f, args) -> (Just (v, o), f, args)) <$> resultOf x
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
    outsWhere (result, f, args) ivs = fromMaybe facts $ do
        os <- Map.lookup f (dOutSets (cxDecls ctx))
        let kept' x = maybe True (\(v, o) -> Set.member o (Map.findWithDefault Set.empty (v, x) (cxOutKept ctx))) result
        return $ settingWhere (result, f, args) ivs $ List.foldl' (\acc x -> setNull ctx x NotNull acc) facts $ concat
            [ case arg of
                UnaryExpr C.UopAddress var@(Fix (VarExpr (L _ _ x))) | Set.member x (cxOutVars ctx), kept' x -> [var]
                VarExpr (L _ _ x) | Set.member x (cxOutParams ctx), kept' x -> [Fix (UnaryExpr C.UopDeref (Fix arg))]
                -- We only do this if the call is the condition. The field can
                -- change after the call. The call itself can change which object
                -- @a->b->c@ is in, but not @a->c@.
                UnaryExpr C.UopAddress field@(Fix PointerAccess{})
                    | isNothing result, Just (Path v [Deref, Field _]) <- readPathOf field, Set.member v (cxFixed ctx) -> [field]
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

-- | Get the locations that an expression's path depends on. These are its
-- 'footprint' and the variables used as an index in the path.
footOf :: Ctx Text -> C.Node (Lexeme Text) -> [Loc]
footOf ctx = maybe [LSomewhere] (\p -> concatMap foot (p : [ Path i [] | i <- drop 1 (pathVars p) ])) . readPathOf
  where
    foot = footprint (cxEnv ctx) (cxTypes ctx) (reached ctx)

-- | True if code outside the function can access a variable (escaped globals,
-- address-taken locals, or arrays).
reached :: Ctx Text -> Text -> Bool
reached ctx v = Set.member v (cxEscaped ctx) || maybe False (not . null . ctDims . resolveType (cxEnv ctx)) (Map.lookup v (cxTypes ctx))

-- | Invalidate entries, copy links, and zero guards that a function call may
-- modify.
called :: Ctx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Facts -> Facts
called ctx f args = unguarding (changes . zgFoot) . uncopying (changes . cpFoot) . forgetting changesEntry . promoteNonEmpty ctx
  where
    -- Only a call that is given such a place can set it. If that's a single
    -- pointer or number, we know whether the call always does.
    changesEntry en
        | enNow en /= Unset = changes (enFoot en)
        | ks@(_ : _) <- [ k | (k, arg) <- zip [0 ..] args, behind arg == Just (enPath en) ] = any (setsAlways ctx f) ks
        | otherwise = Set.member (pathRoot (enPath en)) given && changes (enFoot en)
    given = Set.fromList [ v | arg <- args, Fix (VarExpr (L _ _ v)) <- subnodes arg ]
    changes = mayChange (cxSummaries ctx) (callEffects (cxSummaries ctx) (cxTypes ctx) (reached ctx) (const Nothing) f args)

-- | The place that a pointer points to.
behind :: C.Node (Lexeme Text) -> Maybe Path
behind arg = case checkedPlace arg of
    Fix (UnaryExpr C.UopAddress x) -> readPathOf x
    x                              -> (\(Path v steps) -> Path v (steps ++ [Deref])) <$> readPathOf x

-- | Whether a call stores something behind the argument at a 0-based position,
-- whatever it returns. We take that to be so for functions we don't see.
setsAlways :: Ctx Text -> C.Node (Lexeme Text) -> Int -> Bool
setsAlways ctx f k = all sets (calledBy ctx f)
  where
    sets g = Set.notMember g (dDefined (cxDecls ctx))
        || maybe False (\os -> Set.member k (setWhere os [(Nothing, Nothing)])) (Map.lookup g (dOutSets (cxDecls ctx)))

-- | Whether a call stores something there for some results.
setsSometimes :: Ctx Text -> C.Node (Lexeme Text) -> Int -> Bool
setsSometimes ctx f k = any (maybe False (any (Set.member k . rtSet) . osReturns) . (`Map.lookup` dOutSets (cxDecls ctx))) (calledBy ctx f)

-- | Forget that the places behind arguments were never set.
nowSet :: [C.Node (Lexeme Text)] -> Facts -> Facts
nowSet args = forgetting (\en -> enNow en == Unset && Just (enPath en) `elem` map behind args)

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
                killedEntry en
                    -- A member of a union sets all of it.
                    | enNow en == Unset = dependsOnPath q (enPath en) || first q `isPartOf` enPath en
                    | otherwise         = enPath en /= q && killed (enPath en) (enFoot en)
                forgotten = unguarding (\g -> killed (zgPath g) (zgFoot g))
                    (uncopying (\c -> killed (cpPath c) (cpFoot c))
                        (forgetting killedEntry facts))
                shape = shapeOf ctx lhs
                zs' = if s == NotNull then Set.empty else Set.filter (\g -> not (killed (zgPath g) (zgFoot g))) zs
            in if null shape then forgotten else setEntry (Entry s (declaredNull shape) q (footOf ctx lhs) Nothing zs') forgotten
        Nothing -> unguarding (\g -> storedAt ctx lhs (zgFoot g) (zgPath g))
            (uncopying (\c -> storedAt ctx lhs (cpFoot c) (cpPath c))
                (forgetting (\en -> enNow en /= Unset && storedAt ctx lhs (enFoot en) (enPath en)) facts))
  where
    -- @p[0]@ is @*p@.
    first (Path v steps) = Path v [ if step == Index "0" False then Deref else step | step <- steps ]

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
    { flLoc   :: Maybe (Lexeme Text)
    , flWrong :: Wrong
    }
    deriving (Eq, Ord)

-- | A failed proof. See 'TypeError' for the fields.
data Wrong
    = NullAt Text NullUse Bool
    | NeverSet Text
    | AssertUnproved Text
    | PreconditionUnproved Text Text
    deriving (Eq, Ord)

-- | Events from checking a statement: failures, non-null call args, return
-- facts, forwarded callback args, and unset args passed to callees.
data Event
    = Failed Failure
    | Calls Int (Set.Set Int)
      -- ^ Function call byte offset and 0-based indices of arguments proven
      -- non-null.
    | Returns Int Bool
      -- ^ Returned pointer expression byte offset and whether it is proven
      -- non-null.
    | Passes Passed
      -- ^ Two parameters that we have to check in the callers.
    | GivesUnset Text Int
      -- ^ A function that is called with a pointer to a place that was never set,
      -- and the 0-based position.

type Walked = (Facts, [Event])

-- | Enforce that a pointer expression is non-null: emit a 'Failure' if it may
-- be null, and refine it to 'NotNull' afterwards.
required :: Ctx Text -> NullUse -> C.Node (Lexeme Text) -> Walked -> Walked
required _ _ _ done@(Unreached, _) = done
required ctx use e (fs@(Facts facts), errs) =
    let now = knownNull ctx facts e
    in ( setNull ctx e NotNull fs
       , errs ++ [ Failed (Failure (getLexeme e) (NullAt (showNodePlain e) use (now == IsNull))) | now /= NotNull ] )

-- | The conjuncts of an asserted condition that test pointers for null and that
-- we can't prove. All others are left to the buffer size checks.
-- @more@ names the integer paths that are at least 1 here.
unheldNulls :: Ctx Text -> [Text] -> Facts -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
unheldNulls ctx more fs cond = [ c | c <- conjuncts cond, testsNull (cxEnv ctx) (cxTypes ctx) c, not (proved ctx more True fs c) ]
  where
    conjuncts (Fix n) = case n of
        ParenExpr x             -> conjuncts x
        BinaryExpr a C.BopAnd b -> conjuncts a ++ conjuncts b
        _                       -> [Fix n]

-- | Whether a condition is known to evaluate to @truth@.
proved :: Ctx Text -> [Text] -> Bool -> Facts -> C.Node (Lexeme Text) -> Bool
proved _ _ _ Unreached _ = True
proved ctx more truth fs@(Facts m) (Fix node) = case node of
    ParenExpr x             -> proved ctx more truth fs x
    UnaryExpr C.UopNot x    -> proved ctx more (not truth) fs x
    BinaryExpr a C.BopAnd b -> if truth then both a b else either' a b
    BinaryExpr a C.BopOr b  -> if truth then either' a b else both a b
    BinaryExpr a C.BopEq b
        | isNullptr b -> null' truth a
        | isNullptr a -> null' truth b
    BinaryExpr a C.BopNe b
        | isNullptr b -> null' (not truth) a
        | isNullptr a -> null' (not truth) b
    _ | isNullptr (Fix node) || isPointer ctx (Fix node) -> null' (not truth) (Fix node)
    _ -> case comparedPath ctx truth (Fix node) of
        Just (e, ivs) | any (contains (rangeAt e)) ivs -> True
        _                                              -> maybe False (cxHolds ctx) (if truth then Just (Fix node) else opposite)
  where
    opposite = case node of
        BinaryExpr a op b -> (\op' -> Fix (BinaryExpr a op' b)) <$> lookup op opposites
        _                 -> Nothing
    opposites = [(C.BopEq, C.BopNe), (C.BopNe, C.BopEq), (C.BopLt, C.BopGe), (C.BopGe, C.BopLt), (C.BopLe, C.BopGt), (C.BopGt, C.BopLe)]
    both a b = proved ctx more truth fs a && proved ctx more truth fs b
    -- One of two holds if either follows from the other being wrong.
    either' a b = proved ctx more truth fs a || otherwise' a b || otherwise' b a
    otherwise' a b = proved ctx (more ++ atLeastOne ctx (not truth) a) truth (narrow ctx (not truth) a fs) b
    null' yes e
        | yes       = valueOf ctx m e == IsNull
        | otherwise = knownNull ctx m e == NotNull || any (`elem` more) (lengthsOf ctx m e)
    contains (lo, hi) (l, h) = maybe True (\x -> maybe False (>= x) lo) l && maybe True (\x -> maybe False (<= x) hi) h
    rangeAt e = case constOf e of
        Just k -> (Just k, Just k)
        Nothing | Fix (ParenExpr x) <- e -> rangeAt x
        -- Only through casts that don't change the value.
        Nothing | Fix (CastExpr _ x) <- e
                , Just from <- integerTypeOf (cxEnv ctx) (cxTypes ctx) x
                , to@(Just _) <- integerTypeOf (cxEnv ctx) (cxTypes ctx) e
                , r@(lo, hi) <- rangeAt x
                , keepsValue (Just from) to (Range lo hi) -> r
        Nothing ->
            let name = pathName <$> readPathOf e
                pos = C.lexemePosn <$> getLexeme e
                (lo, hi) = typeRange ctx e
            in ((name >>= cxLeast ctx pos) <|> lo, (name >>= cxMost ctx pos) <|> hi)

-- | Get the integer expression in a comparison with a constant. Also returns
-- the possible values if the comparison evaluates to @truth@.
comparedPath :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), [Interval])
comparedPath ctx truth (Fix node) = case node of
    BinaryExpr a op b
        | not (comparesValues ctx a b) -> Nothing
        | Just k <- constOf b, op `elem` map fst flipped -> Just (a, comparedWith op k truth)
        | Just k <- constOf a, Just op' <- lookup op flipped -> Just (b, comparedWith op' k truth)
        | otherwise -> Nothing
    _ -> Just (Fix node, comparedWith C.BopNe 0 truth)
  where
    flipped = [(C.BopEq, C.BopEq), (C.BopNe, C.BopNe), (C.BopLt, C.BopGt), (C.BopLe, C.BopGe), (C.BopGt, C.BopLt), (C.BopGe, C.BopLe)]

-- | The integer paths that are at least 1 if a condition evaluates to @truth@.
atLeastOne :: Ctx Text -> Bool -> C.Node (Lexeme Text) -> [Text]
atLeastOne ctx truth (Fix node) = case node of
    ParenExpr x                        -> atLeastOne ctx truth x
    UnaryExpr C.UopNot x               -> atLeastOne ctx (not truth) x
    BinaryExpr a C.BopAnd b | truth     -> atLeastOne ctx True a ++ atLeastOne ctx True b
    BinaryExpr a C.BopOr b | not truth  -> atLeastOne ctx False a ++ atLeastOne ctx False b
    _ ->
        [ pathName p
        | Just (e, ivs) <- [comparedPath ctx truth (Fix node)]
        , isJust (exprType ctx e >>= integerType (cxEnv ctx))
        , let x = checkedPlace e
        , Just p <- [readPathOf x]
        -- A cast can't make 0 a positive number.
        , isJust (readPathOf e) || maybe False (>= 0) (fst (typeRange ctx x))
        , all (maybe False (>= 1) . fst) (filter (overlaps (typeRange ctx e)) ivs)
        ]

-- | Get the range of the type of an integer expression.
typeRange :: Ctx Text -> C.Node (Lexeme Text) -> Interval
typeRange ctx e = case itCanHold <$> integerTypeOf (cxEnv ctx) (cxTypes ctx) e of
    Just r  -> (rLow r, rHigh r)
    Nothing -> (Nothing, Nothing)

-- | Unproved null checks in leading @assert@s of reachable callees
-- (see 'envPreconditions').
unmetNulls :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Event]
unmetNulls _ Unreached _ _ = []
unmetNulls ctx fs f args =
    [ Failed (Failure (getLexeme f) (PreconditionUnproved g (showNodePlain c)))
    | g <- calledBy ctx f
    , pc <- Map.findWithDefault [] g (envPreconditions (cxEnv ctx))
    , let given = putIn (passedTo (cxEnv ctx) (cxTypes ctx) g (pcParams pc) args)
          guards = map given (pcGuards pc)
    , not (any (proved ctx [] False fs) guards)
    , c <- unheldNulls ctx (concatMap (atLeastOne ctx True) guards) (List.foldl' (flip (narrow ctx True)) fs guards) (given (pcCond pc))
    ]

-- | The functions that a call may reach.
calledBy :: Ctx Text -> C.Node (Lexeme Text) -> [Text]
calledBy ctx f = case f of
    Fix (VarExpr (L _ _ g)) | not (isVariable ctx g) -> [g]
    _ -> maybe [] (\t -> Map.findWithDefault [] t (dTargets (cxDecls ctx))) (typedefOf ctx f)

typedefOf :: Ctx Text -> C.Node (Lexeme Text) -> Maybe Text
typedefOf ctx f = ctName . resolveType (cxEnv ctx) <$> exprType ctx f

-- | Check what a function @g@ gets at a 0-based position, where it's called, or
-- where the two are passed on or stored together. If both are parameters, the
-- callers have to answer for it. We don't know enough to report what may be null
-- if @g@ can be any function of its type.
demanded :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Int -> C.Node (Lexeme Text) -> [Event]
demanded ctx facts g0 k v
    | not needed = []
    | otherwise = case knownNull ctx facts v of
        NotNull -> []
        IsNull  -> failed True
        _ | Just i <- paramOf g, Just j <- paramOf v -> [Passes (Passed i k j)]
          | isJust own -> failed False
          | otherwise  -> []
  where
    g = case checkedPlace g0 of
        Fix (UnaryExpr C.UopAddress x) -> checkedPlace x
        x                              -> x
    own = case g of
        Fix (VarExpr (L _ _ name)) | not (isVariable ctx name) -> Map.lookup name (dFunctions (cxDecls ctx))
        _                                                      -> Nothing
    needed = case own of
        Just c | Just (DeclNonnull : _) : _ <- drop k (coParams c) -> True
               | otherwise                                         -> False
        Nothing -> maybe False (Set.member k) (typedefOf ctx g >>= \t -> Map.lookup t (dNeeded (cxDecls ctx)))
    paramOf e = case checkedPlace e of
        Fix (VarExpr (L _ _ p)) | Set.member p (cxFixed ctx) -> Map.lookup p (cxParams ctx)
        _                                                    -> Nothing
    failed surely = [ Failed (Failure (getLexeme v) (NullAt (showNodePlain v) (ArgumentOf (showNodePlain g) (k + 1)) surely)) ]

-- | Parameters each function forwards to a callback parameter.
passesIn :: [(Ctx Text, Map (Int, Int) Known, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map Text [Passed]
passesIn fns = Map.filter (not . null) $ Map.fromListWith (\a b -> nubOrd (a ++ b))
    [ (cxName ctx, nubOrd [ p | Passes p <- eventsOf ctx least defn ])
    | (ctx, least, defn, _) <- fns
    , or [ Set.member p (cxFixed ctx) && Map.member t (dNeeded (cxDecls ctx))
         | p <- Map.keys (cxParams ctx), Just t <- [ctName . resolveType (cxEnv ctx) <$> Map.lookup p (cxTypes ctx)] ]
    ]

-- | Find the callback fields that are called with other fields of their object.
passedWith :: [(Ctx Text, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map (Text, Text) [(Int, Text)]
passedWith fns = Map.fromListWith (\a b -> nubOrd (a ++ b))
    [ ((st, cb), [(k, o)])
    | (ctx, _, dNodes) <- fns
    , Fix (FunctionCall f args) <- dNodes
    , Just (b, _, cb) <- [fieldIn f]
    , Just needed <- [typedefOf ctx f >>= \t -> Map.lookup t (dNeeded (cxDecls ctx))]
    , Just st <- [structOf ctx b]
    , (k, arg) <- zip [0 ..] args, Set.member k needed
    , Just (b', _, o) <- [fieldIn (checkedPlace arg)]
    , showNodePlain b' == showNodePlain b
    ]

-- | Get the object, byte offset and name of a field.
fieldIn :: C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Int, Text)
fieldIn (Fix node) = case node of
    PointerAccess b (L (C.AlexPn o _ _) _ f) -> Just (b, o, f)
    MemberAccess b (L (C.AlexPn o _ _) _ f)  -> Just (b, o, f)
    ParenExpr x                              -> fieldIn x
    _                                        -> Nothing

-- | Find what a function stores together with callbacks in the same object, for
-- 'cxStoredWith'.
storedWith :: Ctx Text -> [C.Node (Lexeme Text)] -> Map Int [(Int, C.Node (Lexeme Text))]
storedWith ctx dNodes
    | Map.null pairs = Map.empty
    | otherwise = Map.fromList
        [ (at, [ (k, v) | (k, o) <- os, (b', _, _, o', v) <- run, b' == b, o' == o ])
        | Fix (CompoundStmt ss) <- dNodes
        , run <- map (concatMap stored) (runsOf ss)
        , (b, Just st, at, cb, _) <- run
        , Just os <- [Map.lookup (st, cb) pairs]
        ]
  where
    pairs = dStoredWith (cxDecls ctx)
    runsOf ss = case break hasControl ss of
        (before, _ : after) -> before : runsOf after
        (before, [])        -> [before]
    stored = \case
        Fix (ExprStmt (Fix (AssignExpr lhs C.AopEq rhs))) | Just (b, at, f) <- fieldIn lhs -> [(showNodePlain b, structOf ctx b, at, f, rhs)]
        _ -> []

-- | Nullability of @e@, upgrading 'MaybeNull' to 'NotNull' via length/count,
-- zero guards, out-param calls, or 'dNullOnlyIf'.
knownNull :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Null
knownNull ctx facts e = case valueOf ctx facts e of
    MaybeNull | nonEmpty ctx facts e || countedHas ctx e || storedByCall ctx e || returnsNonNull ctx facts e -> NotNull
    v -> v

-- | Whether an expression is a call of a function that returns null only in
-- cases that we can rule out for its arguments ('nullOnlyIfs').
returnsNonNull :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Bool
returnsNonNull ctx facts e = case checkedPlace e of
    call@(Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args))
        | not (isVariable ctx f)
        , Just only <- Map.lookup f (dNullOnlyIf (cxDecls ctx))
        , length args == length (noParams only)
        , all changesNothing args ->
            all (proved ctx { cxHolds = cxHoldsAt ctx call } [] False (Facts facts)) (nullConditions (cxEnv ctx) only args)
    _ -> False

-- | True if any paired length or zero guard for an expression is known to be
-- @>= 1@.
nonEmpty :: Ctx Text -> Map Text Entry -> C.Node (Lexeme Text) -> Bool
nonEmpty ctx facts e = any (maybe False (>= 1) . cxLeast ctx (C.lexemePosn <$> getLexeme e)) (lengthsOf ctx facts e)

-- | True if an out-parameter call populated the variable and the bound return
-- value stays within intervals where the callee always stores non-null.
storedByCall :: Ctx Text -> C.Node (Lexeme Text) -> Bool
storedByCall ctx e = fromMaybe False $ do
    Fix (VarExpr (L (C.AlexPn o _ _) _ x)) <- Just (checkedPlace e)
    (f, k, v) <- Map.lookup x (cxOutCalls ctx)
    guard (Set.member o (Map.findWithDefault Set.empty (v, x) (cxOutKept ctx)))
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
-- paired with a length in 'envPairs'. Storing @nullptr@ is permitted
-- (buffer-size analysis enforces length 0), whereas storing an unverified
-- nullable pointer is rejected.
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
walk ctx facts e = reading ctx e (walkParts ctx facts e)

-- | Like 'walk' but for a place that is not read. We still walk the expressions
-- inside it.
walkParts :: Ctx Text -> Facts -> C.Node (Lexeme Text) -> Walked
walkParts _ Unreached _ = (Unreached, [])
walkParts ctx facts call@(Fix node) = case node of
    SizeofExpr _ -> (facts, [])
    MemberAccess x _ -> place facts x
    UnaryExpr C.UopDeref x -> required ctx Dereferenced x (walk ctx facts x)
    PointerAccess x _ -> required ctx Dereferenced x (walk ctx facts x)
    ArrayAccess x i -> required ctx Dereferenced x (walkAll ctx facts [x, i])
    UnaryExpr C.UopAddress x -> place facts x
    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] ->
        let (fs, errs) = reading ctx x (place facts x)
            (fs', errs') = if isPointer ctx x then required ctx Offset x (fs, errs) else (fs, errs)
        -- A step is an @x += 1@: everything read through @x@ is another place.
        in (++) errs' <$> assign fs' x C.AopPlus x
    AssignExpr lhs op rhs ->
        let (fs, errs) = (if op == C.AopEq then id else reading ctx lhs) (place facts lhs) `andThen` \fs0 -> walk ctx fs0 rhs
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
            -- Check the arguments that a function behind the call needs even if
            -- the typedef doesn't say so.
            passed = case fs' of
                Unreached -> []
                Facts m   -> concat $
                    [ demanded ctx m f k arg | not named, (k, arg) <- zip [0 ..] args ]
                    ++ [ demanded ctx m g (psPosition p) v
                       | g' <- calledBy ctx f
                       , p <- Map.findWithDefault [] g' (dPasses (cxDecls ctx))
                       , g : _ <- [drop (psCallback p) args], v : _ <- [drop (psValue p) args] ]
            named = case f of
                Fix (VarExpr (L _ _ v)) -> not (isVariable ctx v)
                _                       -> False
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
                    [ Failed (Failure (getLexeme arg) (NullAt (showNodePlain arg) (ArgumentOf name k) (now == IsNull)))
                    | (k, arg, lenInt, lenArg) <- paired
                    , let now = knownNull ctx m arg
                    , now /= NotNull
                    , mayPassNull ctx call lenInt 4 [] fs' arg lenArg
                    ]
            -- The callee may store null through a pointer to a non-null pointer
            -- if the parameter type allows it.
            loosened =
                [ Failed (Failure (getLexeme arg) (NullAt ("what " <> name <> " stores") (StoredIn (showNodePlain target)) False))
                | fs' /= Unreached
                , Just c <- [contract]
                , (k, arg, Just (_ : inner : _), True) <- zip4 [0 ..] args (coParams c) (coWritable c)
                , inner /= DeclNonnull
                , let (target, whole) = case checkedPlace arg of
                          Fix (UnaryExpr C.UopAddress x) -> (x, True)
                          x                              -> (Fix (UnaryExpr C.UopDeref x), False)
                , declaredNull (shapeOf ctx target) == NotNull
                , not (whole && Set.member k (maybe Set.empty (`storedWhere` [(Nothing, Nothing)]) (Map.lookup name (dOutSets (cxDecls ctx)))))
                , mayChange (cxSummaries ctx) (callEffects (cxSummaries ctx) (cxTypes ctx) (reached ctx) (const Nothing) f args) (footOf ctx target)
                ]
            notNull = case fs of
                Facts m -> Set.fromList [ k | (k, arg) <- zip [0 ..] args, isPointer ctx arg, knownNull ctx m arg == NotNull ]
                Unreached -> Set.empty
            -- The callee may read the place before setting it.
            givesUnset = case fs' of
                Facts m | not (Set.null (cxUnset ctx)) ->
                    [ GivesUnset g k
                    | (k, arg) <- zip [0 ..] args, Just p <- [behind arg], Set.member (pathRoot p) (cxUnset ctx), Map.member ("?" <> pathName p) m
                    , g <- calledBy ctx f ]
                _ -> []
            -- If the call only stores a value for some results, we handle that
            -- where the code tests the result.
            kept' = [ arg | (k, arg) <- zip [0 ..] args, not (Set.null (cxUnset ctx)), not (releasedAt (cxSummaries ctx) (cxTypes ctx) f k), not (setsSometimes ctx f k) ]
            (after, unset) = foldl (flip (handing ctx)) (called ctx f args fs', []) kept'
        in (after, errs' ++ pairedErrs ++ loosened ++ passed ++ unmetNulls ctx fs' f args ++ unset ++ givesUnset ++ [ Calls (position call) notNull ])
    -- Statement nodes may appear inside expanded macros; step them normally.
    CompoundStmt stmts -> foldl (\(fs, errs) stmt -> (++) errs <$> stepStmt ctx fs stmt) (facts, []) stmts
    CompoundLiteral ty ini ->
        let t = resolveType (cxEnv ctx) (typeOfDecl ty)
            given = case ini of
                Fix InitialiserList{} -> ini
                _                     -> Fix (InitialiserList [ini])
            noNulls x = zeroInitialiser x && not (any isNullptr (subnodes x))
        in started ctx noNulls ("(" <> ctName t <> ")") t (declShapeWith (dArrays (cxDecls ctx)) False ty []) given (walk ctx facts ini)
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
        _                -> walkParts ctx fs x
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
            (fs'', unset) = storing ctx lhs rhs (store ctx lhs (if nonnull then NotNull else now) (if nonnull then Set.empty else zs) fs')
            together = concat
                [ demanded ctx m rhs k v
                | Just (_, at, _) <- [fieldIn lhs], (k, v) <- Map.findWithDefault [] at (cxStoredWith ctx) ]
        in (fs'', errs ++ loosens ctx (showNodePlain lhs) declared rhs ++ unset ++ together)

-- | Report the never set places that an expression reads.
reading :: Ctx Text -> C.Node (Lexeme Text) -> Walked -> Walked
reading ctx e walked
    | Set.null (cxUnset ctx) = walked
    | Just p <- readPathOf e = neverSet ctx (\q -> p `isPartOf` q || (q `isPartOf` p && all isField (drop (length (pathSteps p)) (pathSteps q)))) p e walked
    | otherwise              = walked
  where
    isField = \case
        Field _ -> True
        _       -> False

-- | Report the never set places that other code can reach once it's given the
-- value of an expression.
handing :: Ctx Text -> C.Node (Lexeme Text) -> Walked -> Walked
handing ctx e walked = case place of
    Just p | not (Set.null (cxUnset ctx)) -> neverSet ctx (`isPartOf` p) p e walked
    _                                     -> walked
  where
    place = case checkedPlace e of
        Fix (UnaryExpr C.UopAddress x) -> readPathOf x
        x                              -> readPathOf x

neverSet :: Ctx Text -> (Path -> Bool) -> Path -> C.Node (Lexeme Text) -> Walked -> Walked
neverSet ctx among p e = \case
    (Facts m, errs) | Set.member (pathRoot p) (cxUnset ctx), hits@(_ : _) <- [ en | en <- Map.elems m, enNow en == Unset, among (enPath en) ] ->
        let missing = filter (not . setByCall m . enPath) hits
        in ( List.foldl' (\acc en -> setEntry en { enNow = NotNull } acc) (Facts (List.foldl' (flip (Map.delete . entryKey)) m hits)) missing
           , errs ++ [ Failed (Failure (getLexeme e) (NeverSet (pathName (enPath en)))) | en <- missing ] )
    walked -> walked
  where
    pos = C.lexemePosn <$> getLexeme e
    -- Check whether a call stored a value in this place. We use the result of
    -- the call for this.
    setByCall m place = or
        [ Set.member k (setWhere os [resultIn m v])
        | (f, k, v) <- Map.findWithDefault [] place (cxSetCalls ctx), Just os <- [Map.lookup f (dOutSets (cxDecls ctx))]
        , maybe False (`Set.member` Map.findWithDefault Set.empty v (cxAfter ctx)) pos ]
    resultIn m v
        | isPointer ctx var = case valueOf ctx m var of
            NotNull -> (Just 1, Nothing)
            IsNull  -> (Just 0, Just 0)
            _       -> (Nothing, Nothing)
        | otherwise = (cxLeast ctx pos v, cxMost ctx pos v)
      where
        var = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))

-- | Find the never set places that a store creates: those in new memory, or
-- those behind a pointer that is copied to a local. Storing such a pointer
-- anywhere else is reported.
storing :: Ctx Text -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Facts -> Walked
storing ctx lhs rhs facts
    | Set.null (cxUnset ctx) = (facts, [])
    | Fix (VarExpr (L _ _ v)) <- lhs, Set.member v (cxUnset ctx) = case (facts, checkedPlace rhs) of
        _ | returnsUnset (cxEnv ctx) (cxDecls ctx) rhs -> (List.foldl' (flip (unsetAt ctx)) facts (maybe [] (pointersBehind (cxEnv ctx) (cxDecls ctx) lhs) (Map.lookup v (cxTypes ctx))), [])
        (Facts m, Fix (VarExpr (L _ _ w))) ->
            ( List.foldl' (flip setEntry) facts
                [ en { enPath = p, enFoot = footprint (cxEnv ctx) (cxTypes ctx) (reached ctx) p }
                | en <- Map.elems m, enNow en == Unset, Path w' steps <- [enPath en], w' == w, w /= v, let p = Path v steps ]
            , [] )
        _ -> handing ctx rhs (facts, [])
    | otherwise = handing ctx rhs (facts, [])

unsetAt :: Ctx Text -> C.Node (Lexeme Text) -> Facts -> Facts
unsetAt ctx e = case readPathOf e of
    Just p  -> setEntry (Entry Unset (declaredNull (shapeOf ctx e)) p (footOf ctx e) Nothing Set.empty)
    Nothing -> id

-- | Get the place behind a pointer parameter.
paramPlace :: Text -> C.Node (Lexeme Text)
paramPlace p = Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))))

-- | Whether an expression calls an allocator that doesn't clear the memory. We
-- don't know that of an allocator without a body.
returnsUnset :: Env -> Decls -> C.Node (Lexeme Text) -> Bool
returnsUnset env decls e = isFreshAlloc env e && case checkedPlace e of
    Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _) -> Set.notMember f (envZeroed env) && Set.notMember f (dUnseen decls)
    _                                              -> False

-- | The pointers in a place of a type, without those in arrays. A union counts
-- as one pointer.
pointersAt :: Env -> Decls -> C.Node (Lexeme Text) -> CType -> [C.Node (Lexeme Text)]
pointersAt env decls e t0
    | not (null (ctDims t)) = []
    | ctPointers t > 0 = [e]
    | Set.member (ctName t) (dUnions decls) = [ e | not (null fields) ]
    | otherwise = fields
  where
    t = resolveType env t0
    fields = concat
        [ pointersAt env decls (Fix (access (L (C.AlexPn 0 0 0) C.IdVar f))) ft
        | (f, ft) <- maybe [] Map.toList (Map.lookup (ctName t) (envStructs env)) ]
    access = case e of
        Fix (UnaryExpr C.UopDeref x) -> PointerAccess x
        _                            -> MemberAccess e

-- | The pointers in the object that a pointer points to.
pointersBehind :: Env -> Decls -> C.Node (Lexeme Text) -> CType -> [C.Node (Lexeme Text)]
pointersBehind env decls e t0
    | null (ctDims t), ctPointers t == 1 = pointersAt env decls (Fix (UnaryExpr C.UopDeref e)) t { ctPointers = 0 }
    | otherwise = []
  where
    t = resolveType env t0

-- | Locals for 'cxUnset': uninitialised numbers, pointers, and structs with
-- pointers, plus pointers to unzeroed allocations and copies of them.
unsetRoots :: Env -> Decls -> Map Text CType -> Set.Set Text -> [C.Node (Lexeme Text)] -> Set.Set Text
unsetRoots env decls types locals nodes = grow (Set.fromList (declared ++ skipped ++ [ v | (v, e) <- stores, returnsUnset env decls e ]))
  where
    skipped = [ v | v <- concatMap skippedDecls (take 1 nodes), Just t <- [Map.lookup v types], not (null (placesIn env decls (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))) t)) ]
    declared =
        [ v
        | Fix (VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) [])) Nothing) <- nodes
        , Just t <- [Map.lookup v types]
        , isNumber env t || not (null (pointersAt env decls (Fix (VarExpr l)) t)) ]
    stores = [ (v, e) | n <- nodes, (v, e) <- storeIn n, Set.member v locals ]
    storeIn (Fix n) = case n of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e) -> [(v, e)]
        AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq e      -> [(v, e)]
        _                                                   -> []
    grow known
        | Set.null known || known' == known = known
        | otherwise                         = grow known'
      where
        known' = known <> Set.fromList [ v | (v, e) <- stores, Fix (VarExpr (L _ _ w)) <- [checkedPlace e], Set.member w known ]

-- | The number or the pointers in a variable that can be unset.
placesIn :: Env -> Decls -> C.Node (Lexeme Text) -> CType -> [C.Node (Lexeme Text)]
placesIn env decls var t
    | isNumber env t = [var]
    | otherwise = pointersAt env decls var t

-- | The variables whose declaration with a value a @goto@ may jump over.
skippedDecls :: C.Node (Lexeme Text) -> [Text]
skippedDecls (Fix node) = case node of
    FunctionDefn _ _ body -> skippedDecls body
    CompoundStmt stmts ->
        [ v
        | (before, Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just _)) : after) <- zip (inits stmts) (tails stmts)
        , let gotos = Set.fromList [ l | Fix (Goto (L _ _ l)) <- concatMap subnodes before ]
        , any (`Set.member` gotos) [ l | Fix (Label (L _ _ l) _) <- concatMap subnodes after ] ]
        ++ concatMap skippedDecls stmts
    _ -> concatMap skippedDecls (toList node)

-- | For each variable, the positions in its block after its declaration. If we
-- are at one of them, we came past the declaration.
afterDecls :: C.Node (Lexeme Text) -> Map Text (Set.Set C.AlexPosn)
afterDecls body = Map.fromListWith (<>)
    [ (v, Set.fromList [ C.lexemePosn l | n <- concatMap subnodes after, Just l <- [getLexeme n] ])
    | Fix (CompoundStmt stmts) <- subnodes body
    , Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) : after <- tails stmts ]

isNumber :: Env -> CType -> Bool
isNumber env t = isJust (integerType env (resolveType env t)) || isFloatType env (resolveType env t)

-- | Find the parameters that may be given the address of a local without a
-- value, also through other functions.
wantedIn :: [(Ctx Text, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map Text (Set.Set Int)
wantedIn fns = Map.fromListWith (<>) [ (g, Set.singleton k) | (g, k) <- Set.toList (grow seeds seeds) ]
  where
    given = [ (ctx, g, k, checkedPlace arg) | (ctx, _, dNodes) <- fns, Fix (FunctionCall f args) <- dNodes, (k, arg) <- zip [0 ..] args, g <- calledBy ctx f ]
    seeds = Set.fromList [ (g, k) | (ctx, g, k, Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ x))))) <- given, Set.member x (cxUnset ctx) ]
    passedOn = Map.fromListWith (<>)
        [ ((cxName ctx, j), Set.singleton (g, k)) | (ctx, g, k, Fix (VarExpr (L _ _ p))) <- given, Set.member p (cxFixed ctx), Just j <- [Map.lookup p (cxParams ctx)] ]
    grow new known
        | Set.null new = known
        | otherwise    = let next = foldMap (\x -> Map.findWithDefault Set.empty x passedOn) new `Set.difference` known in grow next (known <> next)

-- | Report new memory with uninitialised pointers if we can't follow the
-- pointers. This happens for arrays of pointers and for memory that is not
-- stored in a local variable.
unsetArrays :: Ctx Text -> [C.Node (Lexeme Text)] -> [Failure]
unsetArrays ctx nodes =
    [ Failure (getLexeme x) (NeverSet (showNodePlain x))
    | Fix (CastExpr ty x) <- nodes
    , returnsUnset env decls x
    , let t = resolveType env (typeOfDecl ty)
    , ctPointers t > 1 || not (null (pointersBehind env decls x t)) && position x `notElem` followed ]
  where
    env = cxEnv ctx
    decls = cxDecls ctx
    followed =
        [ position call
        | n <- nodes
        , (v, call) <- case n of
            Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v') [])) (Just e))     -> [(v', checkedPlace e)]
            Fix (AssignExpr (Fix (VarExpr (L _ _ v'))) C.AopEq e)          -> [(v', checkedPlace e)]
            _                                                             -> []
        , Set.member v (cxUnset ctx)
        , oneObject call || not (indexed v) ]
    indexed v = or
        [ v' == v
        | Fix n <- nodes
        , x <- case n of
            ArrayAccess a _                                       -> [a]
            BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] -> [a, b]
            UnaryExpr o a | o `elem` [C.UopIncr, C.UopDecr]       -> [a]
            AssignExpr a op _ | op /= C.AopEq                     -> [a]
            _                                                     -> []
        , Fix (VarExpr (L _ _ v')) <- [checkedPlace x] ]
    oneObject = \case
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) -> and
            [ case checkedPlace arg of
                Fix SizeofType{} -> True
                Fix SizeofExpr{} -> True
                _                -> False
            | k <- Map.findWithDefault [] f (envAllocSizes env), arg <- take 1 (drop (k - 1) args) ]
        _ -> False

-- | Check that a pointer that must not be null isn't changed through a pointer
-- to one that may be.
loosens :: Ctx Text -> Text -> Shape -> C.Node (Lexeme Text) -> [Event]
loosens ctx name shape rhs = case (shape, checkedPlace rhs) of
    (_ : inner : _, Fix (UnaryExpr C.UopAddress x)) | inner /= DeclNonnull, declaredNull (shapeOf ctx x) == NotNull ->
        [ Failed (Failure (getLexeme rhs) (NullAt ("*" <> name) (StoredIn (showNodePlain x)) False)) ]
    (_ : inner : _, x) | inner /= DeclNonnull, _ : DeclNonnull : _ <- shapeOf ctx x ->
        [ Failed (Failure (getLexeme rhs) (NullAt ("*" <> name) (StoredIn ("*" <> showNodePlain x)) False)) ]
    _ -> []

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
        -- Release builds don't stop here, so we have to prove every condition
        -- on pointers in an assert.
        | f == "assert" ->
            let (fs, errs) = walk ctx facts c
                unproved = if c `elem` cxAssumed ctx then [] else unheldNulls ctx [] fs c
            in (narrow ctx True c fs, errs ++ [ Failed (Failure (getLexeme x) (AssertUnproved (showNodePlain x))) | x <- unproved ])
    -- Calls to noreturn functions make subsequent statements unreachable.
    ExprStmt call@(Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _))
        | Platform.neverReturns f || (Set.member f (envNeverReturns (cxEnv ctx)) && Map.notMember f (cxTypes ctx)) ->
            (Unreached, snd (walk ctx facts call))
    -- Array declarations are never null; only walk their initialisers.
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) (_ : _))) mInit -> maybe (facts, []) (\ini -> startedVar v ini (walk ctx facts ini)) mInit
    VarDeclStmt (Fix (VarDecl _ l@(L _ _ v) _)) mInit ->
        let var = Fix (VarExpr l)
        in case mInit of
            Nothing ->
                let fs = unguarding ((v `elem`) . pathVars . zgPath) (uncopying ((v `elem`) . pathVars . cpPath) (forgetting (\en -> v `elem` pathVars (enPath en)) facts))
                    places t = if isNumber (cxEnv ctx) t then [var] else pointersAt (cxEnv ctx) (cxDecls ctx) var t
                in (if Set.member v (cxUnset ctx) then List.foldl' (flip (unsetAt ctx)) fs (maybe [] places (Map.lookup v (cxTypes ctx))) else fs, [])
            Just ini ->
                let (fs, errs) = startedVar v ini (walk ctx facts ini)
                in case fs of
                    Unreached -> (Unreached, errs)
                    Facts m ->
                        let now = knownNull ctx m ini
                            nonnull = declaredNull (shapeOf ctx var) == NotNull
                            zs = if nonnull then Set.empty else zeroWhenNullOf ctx fs ini
                            (fs', errs') = if nonnull then required ctx (StoredIn v) ini (fs, errs) else (fs, errs)
                            (fs'', unset) = storing ctx var ini (store ctx var (if nonnull then NotNull else now) zs fs')
                        in (copyOf fs'', errs' ++ loosens ctx v (shapeOf ctx var) ini ++ unset)
    Return (Just e) ->
        let (fs, errs0) = handing ctx e (walk ctx facts e)
            errs = errs0 ++ [ Returns (position e) (knownNull ctx m e == NotNull) | Facts m <- [fs], isPointer ctx e ]
            errs' = errs ++ loosens ctx (cxName ctx <> "()") (cxReturn ctx) e
        in if declaredNull (cxReturn ctx) == NotNull then required ctx (ReturnedFrom (cxName ctx)) e (fs, errs') else (fs, errs')
    _ -> walk ctx facts stmt
  where
    startedVar v ini walked = case Map.lookup v (cxTypes ctx) of
        Just t | Fix InitialiserList{} <- ini -> started ctx zeroInitialiser v t (Map.findWithDefault [] v (cxShapes ctx)) ini walked
        _                                     -> walked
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

-- | Check that an initialiser list or compound literal gives no null to a place
-- that must not be null.
started :: Ctx Text -> (C.Node (Lexeme Text) -> Bool) -> Text -> CType -> Shape -> C.Node (Lexeme Text) -> Walked -> Walked
started ctx cleared name t shape ini walked =
    List.foldl' (\acc (place, e) -> required ctx (StoredIn place) e acc) walked (nonNullGiven (cxEnv ctx) (cxDecls ctx) (exprType ctx) cleared name t shape ini)

-- | Non-null slots paired with the expression assigned in an initialiser. If
-- @cleared@ holds, treat the struct as zero-initialised (like @calloc@) and
-- skip it. If the failing field can't be pinpointed, report the whole struct.
nonNullGiven :: Env -> Decls -> (C.Node (Lexeme Text) -> Maybe CType) -> (C.Node (Lexeme Text) -> Bool) -> Text -> CType -> Shape -> C.Node (Lexeme Text) -> [(Text, C.Node (Lexeme Text))]
nonNullGiven env decls typeOf cleared = go
  where
    go name t0 shape ini = case unFix ini of
        ParenExpr x -> go name t shape x
        CompoundLiteral _ x | not isPtr -> go name t shape x
        InitialiserList es
            | _ : ds <- ctDims t ->
                if all (hasOwnBraces env typeOf t { ctDims = ds }) es
                then (if zeroInitialiser ini then [] else [ x | d : _ <- [ctDims t], Range (Just n) (Just n') <- [d], n == n', n > toInteger (length es)
                                                      , x <- omitted (name <> "[" <> T.pack (show (length es)) <> "]") t { ctDims = ds } (drop 1 shape) ])
                    ++ concat [ go (name <> "[" <> T.pack (show k) <> "]") t { ctDims = ds } (drop 1 shape) e | (k, e) <- zip [0 :: Int ..] es ]
                else [ (name, e) | needsSome || hasNonNull (drop (length (ctDims t)) shape), e <- nullsIn ini ]
            | isPtr, [e] <- es -> go name t shape e
            | cleared ini -> []
            | Just given <- fieldsGiven env typeOf t es ->
                concat
                    [ maybe (if zeroInitialiser ini then [] else omitted (name <> "." <> f) ft sh) (go (name <> "." <> f) ft sh) mE
                    | (f, ft, mE) <- given, let sh = Map.findWithDefault [] (ctName t, f) (dFields decls) ]
            | otherwise -> [ (name, e) | needsSome, e <- nullsIn ini ]
        _ -> [ (name, ini) | null (ctDims t), isPtr, hasNonNull shape ]
      where
        -- C makes the parts null that the list leaves out.
        omitted what ty0 sh
            | _ : ds <- ctDims ty = omitted (what <> "[0]") ty { ctDims = ds } (drop 1 sh)
            | ctPointers ty > 0 = [ (what, nullAt) | hasNonNull sh ]
            | Set.member (ctName ty) (dUnions decls) = []
            | otherwise = concat
                [ omitted (what <> "." <> f) ft (Map.findWithDefault [] (ctName ty, f) (dFields decls))
                | (f, ft) <- maybe [] Map.toList (Map.lookup (ctName ty) (envStructs env)) ]
          where
            ty = resolveType env ty0
        nullAt = Fix (LiteralExpr C.ConstId (L (maybe (C.AlexPn 0 0 0) C.lexemePosn (getLexeme ini)) C.IdConst "nullptr"))
        t = resolveType env t0
        isPtr = null (ctDims t) && ctPointers t > 0
        hasNonNull = (== NotNull) . declaredNull
        needsSome = ctPointers t == 0 && or
            [ hasNonNull (drop (length (ctDims ft)) sh)
            | st <- Set.toList (structsWithin env (Set.singleton (ctName t)))
            , (f, ft) <- maybe [] Map.toList (Map.lookup st (envStructs env))
            , Just sh <- [Map.lookup (st, f) (dFields decls)] ]
    nullsIn ini = [ e | e <- subnodes ini, isNullptr e ]

-- | Check file-scope constant initialisers (only null or an address is checked).
constantFailures :: Env -> Decls -> [C.Node (Lexeme Text)] -> [Failure]
constantFailures env decls nodes =
    [ Failure (getLexeme e) (NullAt (showNodePlain e) (StoredIn place) True)
    | n <- nodes
    , (name, ty, t, dims, ini) <- constants n
    , (place, e) <- nonNullGiven env decls (typeOfExpr env (envGlobals env)) zeroInitialiser name t (declShapeWith (dArrays decls) False ty dims) ini
    , isNull e
    ]
  where
    constants (Fix node) = case node of
        ConstDefn _ ty (L _ _ name) ini -> [(name, ty, Map.findWithDefault (typeOfDecl ty) name (envGlobals env), [], ini)]
        VarDeclStmt (Fix (VarDecl ty (L _ _ name) dims)) (Just ini) -> [(name, ty, Map.findWithDefault (typeOfDecl ty) name (envGlobals env), dims, ini)]
        FunctionDefn{} -> []
        PreprocDefineMacro{} -> []
        _ -> concatMap constants (toList node)
    isNull e = isNullptr (checkedPlace e) || constOf (checkedPlace e) == Just 0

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

-- | Run the nullability fixpoint over a function's CFG and collect all events.
eventsOf :: Ctx Text -> Map (Int, Int) Known -> C.Node (Lexeme Text) -> [Event]
eventsOf ctx least defn =
    let entered = List.foldl' (flip (unsetAt ctx)) (startFacts ctx) ([ paramPlace p | p <- Map.keys (cxParams ctx), Set.member p (cxUnset ctx) ]
            ++ [ x | v <- skippedDecls defn, Just t <- [Map.lookup v (cxTypes ctx)], x <- placesIn (cxEnv ctx) (cxDecls ctx) (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))) t ])
        cfg0 = runIdentity (buildCFG ctx defn entered)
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
    , cxHoldsAt = maybe (\_ _ -> False) knownHolds known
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

-- | Return-path summaries for functions with out-params, null-checked single
-- pointers, or 'dWanted' params.
outSetsIn :: [(Ctx Text, Map (Int, Int) Known, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Map Text OutSets
outSetsIn fns = Map.mapMaybeWithKey everyDefinition $ Map.fromListWith (++) (concat (parMap rseq evalFn candidates))
  where
    candidates =
        [ (ctx, least, defn, ret, outs, checkable, filled)
        | (ctx, least, defn@(Fix (FunctionDefn _ (Fix (FunctionPrototype ret _ params)) _)), dNodes) <- fns
        , let indexed = [ (k, p) | (k, param) <- zip [0 ..] params, Just p <- [getParamName param] ]
              outs = [ (k, p) | (k, p) <- indexed, Set.member p (cxFixed ctx), maybe False ((>= 2) . ctPointers) (Map.lookup p (cxTypes ctx)) ]
              compared = Set.fromList [ v | Fix (BinaryExpr a o b) <- dNodes, o `elem` [C.BopEq, C.BopNe], (Fix (VarExpr (L _ _ v)), n) <- [(a, b), (b, a)], isNullptr n ]
              checkable = [ (k, p) | (k, p) <- indexed, Set.member p compared, Set.member p (cxFixed ctx)
                                   , maybe False ((\t -> ctPointers t + length (ctDims t) == 1) . resolveType (cxEnv ctx)) (Map.lookup p (cxTypes ctx)) ]
              filled = [ (k, p) | (k, p) <- indexed, Set.member p (cxFixed ctx), Set.member k (Map.findWithDefault Set.empty (cxName ctx) (dWanted (cxDecls ctx))) ]
        , not (null outs && null checkable && null filled)
        ]
    evalFn (ctx, least, defn, ret, outs, checkable, filled) =
        let open = List.foldl' (\m (_, p) -> Map.adjust (\case o : _ : rest -> o : DeclUnspecified : rest; sh -> sh) p m) (cxShapes ctx) outs
            stored fs p = case fs of
                Unreached -> True
                Facts m   -> maybe False ((== NotNull) . enNow) (readPathOf (Fix (UnaryExpr C.UopDeref (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))))) >>= (`Map.lookup` m) . pathName)
            checked fs p = case fs of
                Unreached -> True
                Facts m   -> maybe False ((== NotNull) . enNow) (Map.lookup p m)
            retType = integerType (cxEnv ctx) (typeOfDecl ret)
            set fs p = case fs of
                Unreached -> True
                Facts m   -> Map.notMember ("?*" <> p) m
            open' = ctx { cxShapes = open }
            entered = List.foldl' (\fs (_, p) -> unsetAt open' (paramPlace p) fs) (Facts Map.empty) filled
            returns = [ Returned (maybe (returned ctx retType known fs e) id only)
                            (Set.fromList [ k | (k, p) <- outs, stored fs p ]) (Set.fromList [ k | (k, p) <- checkable, checked fs p ]) (Set.fromList [ k | (k, p) <- filled, set fs p ])
                      | (fs, e, only, known) <- returnsIn open' entered (typeOfDecl ret) least defn ]
        in if any (\r -> not (Set.null (rtStored r) && Set.null (rtChecked r) && Set.null (rtSet r))) returns
           then length returns `seq` [(cxName ctx, [returns])]
           else []
    -- A function that #ifdefs define more than once may be any of them.
    everyDefinition name defns
        | Map.lookup name defined == Just (length defns) = Just (OutSets (concat defns))
        | otherwise                                      = Nothing
    defined = Map.fromListWith (+) [ (cxName ctx, 1 :: Int) | (ctx, _, _, _) <- fns ]
    -- Get the numbers that the function can return. We only know them if the
    -- conversion to the return type doesn't change them.
    returned ctx to known fs e = case fs of
        Facts m | isPointer ctx e || isNullptr (checkedPlace e) -> case knownNull ctx m e of
            NotNull -> (Just 1, Nothing)
            IsNull  -> (Just 0, Just 0)
            _       -> (Nothing, Nothing)
        _ -> number ctx to known e
    number ctx to known e = fromMaybe (Nothing, Nothing) $ do
        (from, (lo, hi)) <- valueOfNumber ctx known e
        (lo, hi) <$ guard (keepsValue from to (Range lo hi))
    valueOfNumber ctx known e
        | Just c <- constOf e = Just (Nothing, (Just c, Just c))
        | otherwise = do
            x@(Fix (VarExpr (L pos _ v))) <- Just (checkedPlace e)
            kn <- known
            let typeAt = integerTypeOf (cxEnv ctx) (cxTypes ctx)
                (typeLo, typeHi) = typeRange ctx x
                (lo, hi) = (knownLeast kn (Just pos) v <|> typeLo, knownMost kn (Just pos) v <|> typeHi)
            guard (all (\c -> keepsValue (typeAt x) (typeAt c) (Range lo hi)) (castsIn e))
            Just (typeAt x, (lo, hi))
    castsIn e@(Fix node) = case node of
        ParenExpr x  -> castsIn x
        CastExpr _ x -> e : castsIn x
        _            -> []

-- | Collect the nullability facts, returned expression, and buffer-size facts
-- at every @return@ statement in a function (splitting ternary return
-- expressions into separate branches, and @bool@ results into 'True' and
-- 'False' as numbers). The end of a @void@ function is also a return.
returnsIn :: Ctx Text -> Facts -> CType -> Map (Int, Int) Known -> C.Node (Lexeme Text) -> [(Facts, C.Node (Lexeme Text), Maybe Interval, Maybe Known)]
returnsIn ctx entered ret least defn =
    let cfg0 = runIdentity (buildCFG ctx defn entered)
        cfg = fst (runIdentity (fixpoint ctx (cxName ctx) cfg0))
        block n = snd (mapAccumL (step (cfgNodeId n)) (cfgInFacts n) (zip [0 ..] (cfgStmts n)))
        step k fs (i, stmt) = (fst (stepStmt ctx fs stmt), case unFix stmt of
            Return (Just e) -> Just [ (fs', e', only, Map.lookup (k, i) least) | (fs', e', only) <- cases fs e ]
            Return Nothing  -> Just [ (fs, stmt, Nothing, Nothing) ]
            _               -> Nothing)
        -- Split ternary returns to preserve narrowed facts per branch.
        cases fs e = case unFix e of
            ParenExpr x       -> cases fs x
            TernaryExpr c a b -> cases (narrow ctx True c after) a ++ cases (narrow ctx False c after) b
              where after = fst (walk ctx fs c)
            FunctionCall (Fix (VarExpr (L _ _ f))) args
                | Just os <- Map.lookup f (dOutSets (cxDecls ctx)), not (isPointer ctx e) ->
                    [ (List.foldl' (storedBy args) (nowSet (chosen args (rtSet r)) after) (Set.toList (rtStored r)), e, Just (converted e (rtNumber r)))
                    | let after = fst (walk ctx fs e), r <- osReturns os ]
            _ | isBool, isNothing (constOf e) -> [ (fs', e, Just (Just n, Just n)) | (truth, n) <- [(True, 1), (False, 0)], fs'@Facts{} <- [narrow ctx truth e (fst (walk ctx fs e))] ]
              | otherwise -> [(fst (walk ctx fs e), e, Nothing)]
        chosen args ks = [ arg | (k, arg) <- zip [0 ..] args, Set.member k ks ]
        -- Get the value that a callee stored through one of our parameters.
        storedBy args fs k = case drop k args of
            arg@(Fix VarExpr{}) : _ -> setNull ctx (Fix (UnaryExpr C.UopDeref arg)) NotNull fs
            _                       -> fs
        converted e (lo, hi)
            | keepsValue (integerTypeOf (cxEnv ctx) (cxTypes ctx) e) (integerType (cxEnv ctx) ret) (Range lo hi) = (lo, hi)
            | otherwise = (Nothing, Nothing)
        ends =
            [ (cfgOutFacts n, defn, Nothing, Nothing)
            | ret == CType "void" 0 [], n <- exitNodes cfg, not (endsInReturn n) ]
        isBool = ret == CType "bool" 0 []
    in concat (catMaybes (concatMap block (Map.elems cfg))) ++ ends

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
verifiedSetters :: Set.Set Text -> [C.Node (Lexeme Text)] -> [(Ctx Text, C.Node (Lexeme Text), [C.Node (Lexeme Text)])] -> Set.Set (Text, Int, Int)
verifiedSetters closed nodes fns = Set.fromList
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
    -- Total identifier references to each candidate setter across the program,
    -- also in constants.
    mentions = Map.fromListWith (+) [ (f, 1 :: Int) | dNodes <- concatMap topSubnodes nodes : [ ns | (_, _, ns) <- fns ], Fix (VarExpr (L _ _ f)) <- dNodes, Set.member f setters ]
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

-- | Co-stored fields @(struct, c) -> [o]@ only ever written in the same
-- call-free run of plain assignments, where every write to @c@ sets @c@ null
-- or @o@ non-null. Zero-initialised objects start null, so @c /= null@ implies
-- @o /= null@.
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
    -- If the base struct type isn't known, match any struct with that field.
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
        env = withOverwritten (forgedStructs (sizeSummaries sizes)) (collectEnv nodes)
        -- 'sizeSummaries' has targets too, but without the functions that
        -- 'copiesPerTable' calls directly.
        (declsBase, nullOnly, targets, keeps, sole) = runEval $ do
            db <- rpar (let !d = declsOf nodes in d)
            no <- rpar (let !m = nullOnlyIfs env nodes in m)
            sl <- rpar (let !s = soleAddresses (sizeClosed sizes) nodes in s)
            ts <- rseq (let !t = functionTargets env nodes in t)
            kp <- rseq (let !k = keptParams env (ts `Map.withoutKeys` typesFromOutside env (sizeOutside sizes) files) nodes in k)
            return (db, no, ts, kp, sl)
        decls0 = withTargets declsBase { dNullOnlyIf = nullOnly, dTargets = targets, dKeeps = keeps, dSole = sole }
        perFileBase =
            [ (file, [ (ctx { cxStoredWith = storedWith ctx { cxDecls = declsStored } (subnodes defn) }, mLeast, defn) | (ctx, mLeast, defn) <- fs ])
            | (file, fs) <- perFileFound ]
        perFileFound = parMap rseq (\(file, ns) ->
            let fileLeast = Map.findWithDefault Map.empty file least
                res = [ (ctx, Map.findWithDefault Map.empty loc fileLeast, defn)
                      | (ctx, loc, defn) <- concatMap (functionsIn env decls0 summaries) ns ]
            in length res `seq` (file, res)) files
        declsStored = decls0 { dStoredWith = passedWith [ (ctx, defn, subnodes defn) | (_, fs) <- perFileFound, (ctx, _, defn) <- fs ] }
        fns0 = [ (ctx, mLeast, defn, subnodes defn) | (_, fs) <- perFileBase, (ctx, mLeast, defn) <- fs ]
        withDecls ds = [ (ctx { cxDecls = ds }, mLeast, defn, dNodes) | (ctx, mLeast, defn, dNodes) <- fns0 ]
        -- Compute independent summary analyses in parallel.
        (outSets, passes, beside) = runEval $ do
            os <- rpar (let !m = settle (8 :: Int) Map.empty in m)
            ps <- rpar (let !m = settlePasses Map.empty in m)
            bs <- rseq (let !m = besideIn env (sizeWithBytes sizes <> sizeExternal sizes) (verifiedSetters (sizeClosed sizes) nodes defns0) defns0 in m)
            return (os, ps, bs)
        settle n os
            | n <= 0 = os
            | otherwise = let os' = outSetsIn (withDecls declsWanted { dOutSets = os }) in if os' == os then os else settle (n - 1) os'
        declsWanted = decls0 { dWanted = wantedIn defns0 }
        -- Each round can only add parameters.
        settlePasses ps = let ps' = passesIn (withDecls decls0 { dPasses = ps }) in if ps' == ps then ps else settlePasses ps'
        defns0 = [ (ctx, defn, dNodes) | (ctx, _, defn, dNodes) <- fns0 ]
        decls = decls0 { dBeside = beside, dOutSets = outSets, dPasses = passes }
        least = leastBefore sizes
        summaries = sizeSummaries sizes
        -- We check the leading asserts of a function at its calls. Code outside
        -- the program has to get the arguments right, but it can't know about
        -- the memory behind them.
        assumed name =
            [ pcCond pc
            | pc <- Map.findWithDefault [] name (envPreconditions env)
            , Set.member name (sizeClosed sizes) || calledOutside name && not (readsMemory (pcCond pc))
            ]
        calledOutside name = maybe (Set.notMember name (sizeClosed sizes)) (Set.member name) (sizeOutside sizes)
        readsMemory c = or
            [ case n of
                PointerAccess{}        -> True
                MemberAccess{}         -> True
                ArrayAccess{}          -> True
                UnaryExpr C.UopDeref _ -> True
                _                      -> False
            | Fix n <- subnodes c ]
        checked = parMap rseq (\(file, fs) ->
            let res =
                    [ let !evs = eventsOf ctx mLeast defn
                      in length evs `seq` (ctx, evs, \own -> eventsOf ctx { cxUnset = cxUnset ctx <> own } mLeast defn)
                    | (ctx0, mLeast, defn) <- fs
                    , Set.notMember (cxName ctx0) (sizeUnreached sizes)
                    , let ctx = ctx0 { cxDecls = decls, cxAssumed = assumed (cxName ctx0) }
                    ]
            in length res `seq` (file, res)) perFileBase
        -- Look again at the functions that get pointers to places that were never
        -- set, with that in mind. They can pass those on.
        eventsWith given = parMap rseq (\(file, fs) ->
            let res = [ let !evs' = maybe evs again (nonEmptySet (ownUnset given ctx))
                        in length evs' `seq` evs'
                      | (ctx, evs, again) <- fs ]
            in length res `seq` (file, res)) checked
        nonEmptySet s = if Set.null s then Nothing else Just s
        ownUnset given ctx = Set.fromList
            [ p | ks <- toList (Map.lookup (cxName ctx) given), (p, k) <- Map.toList (cxParams ctx), Set.member k ks, Set.member p (cxFixed ctx) ]
        settleGiven given
            | given' == given = events
            | otherwise       = settleGiven given'
          where
            events = eventsWith given
            given' = Map.unionWith (<>) given (Map.fromListWith (<>) [ (g, Set.singleton k) | (_, fs) <- events, evs <- fs, GivesUnset g k <- evs ])
        perFile =
            [ (file, concat evs ++ map Failed (concat [ unsetArrays ctx (subnodes defn) | (ctx, _, defn) <- fs, Set.notMember (cxName ctx) (sizeUnreached sizes) ] ++ constantFailures env decls ns))
            | ((file, evs), (_, fs), (_, ns)) <- zip3 (settleGiven Map.empty) perFileBase files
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
    [ ErrorInfo (flLoc fl) [InFile file] (wrong (flWrong fl)) []
    | (file, fl) <- nuFailures nulls
    ]
  where
    wrong = \case
        NullAt what use surely   -> MayBeNull (unscopeStatic what) (unscopeNullUse use) surely
        NeverSet what            -> MayBeUnset (unscopeStatic what)
        AssertUnproved c         -> AssertMayFail (unscopeStatic c)
        PreconditionUnproved f c -> PreconditionMayFail (unscopeStatic f) (unscopeStatic c)

-- | Strip 'scopeStatics' suffixes from a 'NullUse' description.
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

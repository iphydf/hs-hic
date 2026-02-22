{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Program-wide environment visible to every function: constants, types,
-- struct layouts, signatures, globals, and interprocedural analysis summaries.
module Language.Hic.Refined.BufferSize.Env
    ( CType (..)
    , builtinFunctions
    , unknownType
    , Param (..)
    , Signature (..)
    , Env (..)
    , FieldPair (..)
    , HeldReturn (..)
    , HeldIndex (..)
    , Precondition (..)
    , Registered (..)
    , noneRegistered
    , ParamPlace (..)
    , ConstDef (..)
    , ConstKind (..)
    , changesNothing
    , collectEnv
    , withOverwritten
    , constDefs
    , allocSizesOf
    , aggregatesOf
    , aliasesOf
    , typeSize
    , dimOf
    , constRange
    , builtinSize
    , pointerSize
    , integerType
    , isIntegerType
    , isFloatType
    , typeOfDecl
    , declType
    , declTypeWith
    , typeBytes
    , isBufferType
    , isByteType
    , envConstRange
    , envNamedSize
    , typedefsOf
    , structsOf
    , pairsOf
    , globalsOf
    , mutableGlobalsOf
    , isConstType
    , signaturesOf
    , paramsOf
    , resolveType
    , isPointerType
    , typeOfExpr
    , localsOf
    , typesIn
    , stringBytes
    , subnodes
    , topSubnodes
    , functionDefns
    , declSubnodes
    , unaryFields
    , structsWithin
    , structsAround
    , closeOver
    , zeroInitialiser
    , fieldsGiven
    , hasOwnBraces
    , writtenName
    , isZeroValue
    , isNullptr
    , stripped
    , isFreshAlloc
    , isReallocOf
    , addressedRoot
    , partOfVar
    , escapedVars
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard)
import           Control.Parallel.Strategies              (rpar, rseq, runEval)
import           Data.Char                                (isHexDigit,
                                                           isOctDigit)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (mapAccumL, nub)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
                                                           listToMaybe,
                                                           mapMaybe,
                                                           maybeToList)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (getParamName,
                                                           unwrapParam)
import           Language.Hic.Refined.BufferSize.Declared (Poly, declaredSizes)
import           Language.Hic.Refined.BufferSize.Facts    (Lin)
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step,
                                                           pathVars, readPathOf)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries
import qualified Language.Hic.Refined.Inference.Platform  as Platform

-- | Location rooted at a function parameter (0-based position) followed by
-- field, dereference, or array-index steps (where parameter indices are named
-- @#k@).
data ParamPlace = ParamPlace Int [Step]
    deriving (Show, Eq, Ord)

-- | Size-relevant C type representation: base type name, pointer indirection
-- depth, and array dimensions (outermost first).
data CType = CType
    { ctName     :: Text
    , ctPointers :: Int
    , ctDims     :: [Range]
    }
    deriving (Show, Eq)

unknownType :: CType
unknownType = CType "" 0 []

data Param = Param
    { paramType      :: CType
    , paramLength    :: Maybe Int
      -- ^ 0-based index of the paired integer length, count, or capacity
      -- parameter.
    , paramOutLength :: Maybe Int
      -- ^ For a buffer out-parameter (@T **@), 0-based index of the following
      -- length out-parameter (@size_t *@).
    , paramNonnull   :: Bool
      -- ^ Declared @_Nonnull@; guaranteed non-null at call sites by the
      -- nullability check.
    }

data Signature = Signature
    { sigReturn :: CType
    , sigParams :: [Maybe Param]
      -- ^ One entry per parameter; 'Nothing' represents variadic @...@.
    }

-- | Program-wide declarations and interprocedural analysis summaries.
data Env = Env
    { envConstants    :: Map Text Range
    , envConstForms   :: Map Text (C.Node (Lexeme Text))
      -- ^ Defining AST expression for a @#define@ with platform-dependent
      -- values (@lo /= hi@).
    , envEnums        :: Map Text IntType
      -- ^ Enum types (keyed by tag and typedef name) mapped to their
      -- underlying 'IntType'.
    , envConstTypes   :: Map Text IntType
    , envTypeSizes    :: Map Text Range
      -- ^ Byte size ranges of structs, unions, typedefs, and enums.
    , envStructs      :: Map Text (Map Text CType)
    , envUnions       :: Map (Text, Text) [(Text, Text, CType)]
      -- ^ For each field @(struct, field)@ in a union, or in a struct that a union
      -- holds, the fields that may overlap it there, as @(struct, field, type)@.
    , envFieldOrder   :: Map Text [Text]
      -- ^ Struct field names in declaration order. Only set when every member
      -- is a field declaration (bit-fields and attached comments are ok;
      -- preprocessor branches and standalone comments aren't).
    , envTypedefs     :: Map Text CType
    , envFunctions    :: Map Text Signature
      -- ^ Signatures of declared/defined functions, builtins, and function
      -- typedefs (for indirect calls).
    , envLibrary      :: Map Text Signature
      -- ^ Signatures of library functions that the program doesn't declare
      -- ('Libraries.libraryDecls').
    , envReturnsExpr  :: Map Text ([(Text, C.Node (Lexeme Text))], C.Node (Lexeme Text))
      -- ^ Pure functions returning a single integer expression over their
      -- parameters (after optional @assert@ statements), stored as
      -- @(params, expr)@ with an explicit cast to the return type when needed;
      -- calls can be inlined directly.
    , envGlobals      :: Map Text CType
    , envMutable      :: Set.Set Text
      -- ^ Non-@const@ global variables.
    , envReturns      :: Map Text Integer
      -- ^ Minimum number of elements guaranteed in a function's returned
      -- pointer.
    , envReturnsSized :: Map Text Lin
      -- ^ Minimum element count of a non-null return value as a linear
      -- expression over integer parameters (@#k@).
    , envReturnsInto  :: Map Text (Int, Lin)
      -- ^ Functions returning a pointer offset into parameter @k@ (0-based) by
      -- a linear expression over integer parameters (@#k@), whenever non-null.
    , envIntReturns   :: Map Text Range
      -- ^ Value range of an integer-returning function's result.
    , envAtMost       :: Map Text (Map Int Integer)
      -- ^ For integer-returning functions: map from 0-based integer parameter
      -- index @k@ to constant @d@ such that any non-negative result is
      -- @<= param_k + d@.
    , envAtLeast      :: Map Text (Map Int Integer)
      -- ^ For integer-returning functions: map from 0-based integer parameter
      -- index @k@ to constant @d@ such that any non-negative result is
      -- @>= param_k + d@.
    , envBelow        :: Map Text Int
      -- ^ Unsigned-returning function returning less than parameter @k@
      -- (0-based) when @param_k >= 1@ or 0 otherwise.
    , envAtMostUnless :: Map Text (Integer, Map Int Integer)
      -- ^ Like 'envAtMost' for unsigned-returning functions, except when the
      -- return value equals the stored sentinel for "none" (typically the
      -- type's maximum value).
    , envTrue         :: Map Text (Map Int Range)
      -- ^ Integer parameter ranges (0-based position) guaranteed when a
      -- @bool@-returning function returns @true@.
    , envNonNull      :: Map Text (Map Int Range)
      -- ^ Integer parameter ranges (0-based position) guaranteed when a
      -- pointer-returning function returns non-null.
    , envMadeChanges  :: Map Text [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
      -- ^ Bounds on parameter-rooted integer location updates when a function
      -- reports success: @(place, deltaLin, minDiff, maxDiff)@ bounding
      -- @(new - old) - deltaLin@ over integer parameters (@#k@).
    , envKeptSums     :: Map Text [(ParamPlace, Map ParamPlace Integer, Integer)]
      -- ^ Sums that a successful call keeps: they hold after the call if they
      -- did before. The first component is the only location in the sum. The
      -- others are parameters.
    , envMadeSums     :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Linear inequalities @sum >= bound@ over parameters and reachable
      -- places guaranteed when a function reports success (returns @true@ or
      -- 0).
    , envReturnsPlace :: Map Text ParamPlace
      -- ^ Parameter-rooted location returned by address on non-null return.
    , envCallPlaces   :: Map Text [ParamPlace]
      -- ^ Paired length/count places accessed through a function's parameters,
      -- instantiated at call sites so call summaries can refer to them.
    , envAtMostPlaces :: Map Text (Map ParamPlace Integer)
      -- ^ Parameter-rooted integer places such that an integer-returning
      -- function always returns at most @place + d@.
    , envMadeSizes    :: Map Text (Map ParamPlace Lin)
      -- ^ Buffer places reached through pointer parameters and their
      -- guaranteed element counts (as linear expressions over integer
      -- parameters @#k@) on success (returning @true@ or 0).
    , envCounted      :: Map Text [ParamPlace]
      -- ^ Buffer places reached through pointer parameters guaranteed to have
      -- at least as many elements as a positive return value.
    , envKeptOnFail   :: Map Text [ParamPlace]
      -- ^ Pointer out-parameters (@T **@) left unchanged when a function
      -- reports failure (returns @false@ or non-zero).
    , envRelations    :: Map Text [Lin]
      -- ^ Linear expressions over integer parameters (@#k@, 0-based) that
      -- callers must ensure are non-negative.
    , envFailures     :: Map Text [Range]
      -- ^ Negative return ranges for functions that otherwise return
      -- non-negative values converted to their return type.
    , envAllocSizes   :: Map Text [Int]
      -- ^ Allocator functions (@GNU_ALLOC_SIZE@ or builtins) with 1-based
      -- parameter indices that multiply to the byte size.
    , envFreshAllocs  :: Map Text [Int]
      -- ^ Subset of 'envAllocSizes' known to allocate fresh memory rather than
      -- reallocating an existing pointer.
    , envReallocs     :: Map Text Int
      -- ^ Reallocator functions and callback typedefs mapped to the 0-based
      -- parameter index of the reallocated pointer argument.
    , envZeroed       :: Set.Set Text
      -- ^ Functions that always return zero-initialised memory when non-null.
    , envNeverReturns :: Set.Set Text
      -- ^ Functions that don't return because they end in e.g. @abort@.
    , envZeroConsts   :: Set.Set Text
      -- ^ Constant definitions with all-zero initialisers (used to zero-assign
      -- structs).
    , envComparators  :: Map Text Integer
      -- ^ Comparator functions passed exclusively to @qsort@: minimum element
      -- byte size across all call sites.
    , envHeld         :: Set.Set (Text, Text)
      -- ^ @(struct, field)@ pairs where every field of that name holding the
      -- struct owns an unshared array (inline or via 'envOwnedFields'), so
      -- elements of distinct arrays cannot alias.
    , envParamStores  :: Map Text [(Text, Int, Int)]
      -- ^ Direct parameter-to-field stores in a function:
      -- @(fieldName, objParamIdx, valParamIdx)@ where neither parameter is
      -- modified.
    , envOwnedFields  :: Set.Set (Text, Text)
      -- ^ Pointer fields @(struct, field)@ that only ever hold freshly
      -- allocated memory or @nullptr@, so their pointees are unaliased except
      -- where copied out.
    , envOutFields    :: Map (Text, Int) (Set.Set (Text, Text))
      -- ^ Map from out-parameters (function name, 0-based position) to the
      -- pointer fields @(struct, field)@ they can point to. The function only
      -- uses the parameter to read or write the field ('outFieldsOf').
    , envRequires     :: Map Text (Map Int Range)
      -- ^ Required ranges on integer parameters (0-based position), checked at
      -- every call site.
    , envPointsAtMost :: Map Text (Map Int Integer)
      -- ^ Maximum value allowed in integer pointees of pointer parameters
      -- (0-based position) on entry, checked at every call site.
    , envFieldRanges  :: Map (Text, Text) Range
      -- ^ Range of values ever stored into each integer field
      -- @(struct, field)@.
    , envFollowed     :: Set.Set Text
      -- ^ Structs tracked from creation to release. Fields do not implicitly
      -- start at zero and only receive values recorded in 'envFieldRanges'.
    , envFields       :: Map (Text, Text) Integer
      -- ^ Minimum element count pointed to by each pointer field
      -- @(struct, field)@ across all stores.
    , envOverwritten  :: Set.Set Text
      -- ^ The unions, the structs in them, and structs written as raw bytes
      -- ('withOverwritten'). Something else than a store to a field changes it, so
      -- we can't learn about the field from the stores to it.
    , envPairs        :: Map Text [FieldPair]
      -- ^ Paired buffer/length fields of each struct.
    , envObjects      :: Map Text [(Text, Text)]
      -- ^ The fields of each struct with an object of a library, and the fields with
      -- the number that it was made for ('Objects.numbersOf').
    , envBuilds       :: Map (Text, Text) [(Text, Bool)]
      -- ^ Conditional compilation guards for @(struct, field)@: enclosing
      -- @#ifdef@/@#ifndef@ macro names and whether each must be defined.
    , envReturnsEnd   :: Map Text ()
      -- ^ Functions that may return a pointer to the end of a buffer with a
      -- known size (@returnsEnd@).
    , envUsesFirst    :: Map Text (Map Int (Set.Set Int))
      -- ^ Pointer parameters without a length that need at least one element.
      -- We also store the integer parameters that are always at least 1 when
      -- the function uses the element (@usesFirst@).
    , envDeclared     :: Map Text (Map Int Poly)
      -- ^ Sizes that a comment gives for the buffers of a function or function type.
    , envNeeds        :: Map Text (Map Int [Lin])
      -- ^ Buffer element-count requirements per parameter (0-based position),
      -- expressed as linear sums over parameters (@#k@).
    , envKeeps        :: Map Text (Set.Set Int)
      -- ^ Defined functions mapped to 0-based indices of pointer parameters
      -- they may retain past a call.
    , envClosed       :: Set.Set Text
      -- ^ Static functions with all call sites visible in the program plus
      -- closed function types from 'envThrough'.
    , envApart        :: Map Text (Set.Set (Int, Int))
      -- ^ Parameter pairs that never point into the same object in any call of
      -- the function. We only store functions without indirect calls.
    , envThrough      :: Map Text [Text]
      -- ^ Closed function types mapped to the candidate functions used with
      -- that type (invoked only by name or through the type); indirect calls
      -- propagate requirements and arguments across all targets.
    , envUnreached    :: Set.Set Text
      -- ^ Closed functions and callback copies that are never reached by any
      -- live call.
    , envUnnamed      :: Set.Set Text
      -- ^ Functions never called by name and never referenced as a value.
    , envHolds        :: Map Text (Set.Set Int)
      -- ^ 0-based indices of pointer parameters that a function only reads and
      -- never writes through.
    , envGiven        :: Map Text (Map Int Range)
      -- ^ Hull of integer argument ranges passed across all callers of a
      -- closed function (0-based parameter position).
    , envGivenSums    :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Linear lower bounds @sum >= bound@ guaranteed across all callers of
      -- a closed function.
    , envRegistered   :: Registered
      -- ^ Structs pairing callbacks with companion values and the functions
      -- that register them.
    , envStored       :: Map (Text, Text) (Map (Maybe Text) (Map Text Range))
      -- ^ Companion value ranges per @(struct, field)@, by registered callback
      -- name ('Nothing' for any) and registration site (@storeSite@).
    , envStoredSums   :: Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
      -- ^ Linear lower bounds known at callback registration sites, keyed by
      -- struct and site, over companion fields and paths rooted at them.
    , envLive         :: Set.Set (Text, Text)
      -- ^ Object-count integer fields @(struct, field)@ incremented on
      -- creation and decremented on release (@countedFields@); always @>= 1@
      -- when decremented.
    , envGrowing      :: Set.Set (Text, Text)
      -- ^ Integer fields @(struct, field)@ that never decrease (ignoring
      -- wrap-around): every update adds a non-negative constant.
    , envWrittenFields :: Set.Set (Text, Text)
      -- ^ Integer fields @(struct, field)@ written anywhere in the program.
    , envCopies       :: Map Text [(Text, Text)]
      -- ^ Callbacks analysed as copies per registration site (@planCopies@):
      -- callback name to @(copyKey, site)@ pairs.
    , envSlots        :: Map (Text, Maybe Text) Range
      -- ^ Table slot index ranges for each @(struct, maybeCallback)@
      -- ('Nothing' aggregates across all callbacks).
    , envLeaves       :: Map Text (Map ParamPlace Range)
      -- ^ Value ranges a function leaves in parameter-rooted integer places on
      -- every exit.
    , envConstStrings :: Map Text Integer
      -- ^ Minimum byte length (including NUL terminator) of each string
      -- @#define@.
    , envHeldPuts     :: Map Text (Map (Int, Text) [Int])
      -- ^ Parameter indices inserted into lookup-table @(paramIdx, arrayField)@
      -- per function. Absent functions may write arbitrary values.
    , envHeldReturns  :: Map Text HeldReturn
      -- ^ Functions returning a lookup-table array element or negative
      -- sentinels.
    , envHeldIndexes  :: [HeldIndex]
      -- ^ Lookup-table fields observed to index paired struct buffers.
    , envPreconditions :: Map Text [Precondition]
      -- ^ Entry @assert@ preconditions extracted from each function
      -- ('preconditionsOf').
    , envLeavesSums   :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Linear lower bounds over parameter-rooted places (and unmodified
      -- integer parameters) guaranteed on every exit of a function.
    , envMadeStores   :: Map Text (Map Int Range)
      -- ^ Value ranges written through write-only integer pointer parameters
      -- (0-based position) when a function reports success.
    , envStores       :: Map Text (Map Int (Range, Map Int Integer))
      -- ^ Bounds @(range, maxAboveParam)@ on values written through an integer
      -- pointer parameter (0-based) that a function only reads, writes, or
      -- compares with @nullptr@. After a call, the pointee contains a bounded
      -- value or retains the prior value.
    }

-- | A struct buffer field paired with its element-capacity/length field. When
-- 'fpCount' is present, 'fpLength' is the capacity and 'fpCount' is the
-- current used count (at most 'fpLength').
data FieldPair = FieldPair
    { fpBuffer :: Text
    , fpLength :: Text
    , fpCount  :: Maybe Text
    , fpOffset :: Maybe Text
      -- ^ Optional head-offset field for sliding-window buffers, maintaining
      -- @offset + count <= length@.
    , fpStride :: Maybe Text
      -- ^ Field holding the runtime element size in bytes for byte buffers
      -- storing dynamically sized elements.
    }

-- | Callback-holding structs with fully visible callback stores, together with
-- registration and companion-value setter metadata.
data Registered = Registered
    { rdStructs   :: Map Text (Set.Set Text)
      -- ^ Tracked structs mapped to their callback field names.
    , rdRegisters :: Map Text [(Text, Int, Map Text Int, Maybe Int)]
      -- ^ Registration functions storing a callback from a parameter:
      -- @(structName, callbackParamIdx, fieldToParamIdx, maybeSlotParamIdx)@.
    , rdAlone     :: Map Text [((Text, Text), Int)]
      -- ^ Closed functions storing companion values without a callback:
      -- @((structName, fieldName), paramIdx)@.
    , rdNamed     :: Set.Set Text
      -- ^ Functions assigned by name to a callback field; their companion
      -- objects may hold arbitrary values.
    , rdKept      :: Map Text (Set.Set Text)
      -- ^ Companion fields written only from parameters during callback
      -- registration. Values stored at registration persist for that callback.
    }

noneRegistered :: Registered
noneRegistered = Registered Map.empty Map.empty Map.empty Set.empty Map.empty

-- | Summary of a function that returns either an element of an integer array
-- field reached from parameter 'hrParam' or one of the negative sentinel
-- values in 'hrNone'.
data HeldReturn = HeldReturn
    { hrParam  :: Int
    , hrFields :: [Text]
      -- ^ Intermediate struct field chain from @*param@ to the table struct.
    , hrArray  :: Text
    , hrNone   :: [Integer]
    }
    deriving (Show, Eq)

-- | Lookup-table field @hiField@ in @hiStruct@. The integer array @hiArray@
-- supplies indices into paired buffer @hiBuffer@ (length @hiLength@) in the
-- same struct.
data HeldIndex = HeldIndex
    { hiStruct :: Text
    , hiField  :: Text
    , hiArray  :: Text
    , hiBuffer :: Text
    , hiLength :: Text
    }
    deriving (Show, Eq)

-- | Entry @assert@ precondition on a function's parameters extracted before
-- any statement that could modify them ('preconditionsOf').
data Precondition = Precondition
    { pcParams :: [Text]
    , pcGuards :: [C.Node (Lexeme Text)]
      -- ^ Enclosing @if@ conditions guarding the @assert@.
    , pcCond   :: C.Node (Lexeme Text)
    }
    deriving (Show, Eq)

data ConstDef
    = ConstExpr ConstKind (C.Node (Lexeme Text))
    | ConstAfter (Maybe Text)
      -- ^ Enumerator without an explicit value: 1 greater than the previous
      -- enumerator, or 0 if first.
    | ConstElsewhere
      -- ^ A build can give its own value: @#ifndef N@ around @#define N 8@.
    deriving (Eq)

-- | Origin of a constant C type.
data ConstKind
    = Defined
      -- ^ @#define@ macro: type inferred from its value expression.
    | Declared (C.Node (Lexeme Text))
      -- ^ @const@ variable with an explicit declared type.
    | Enumerated
    deriving (Eq)

-- | Build the global 'Env' from program ASTs plus non-conflicting type
-- declarations from external libraries ('Libraries.libraryDecls'); program
-- declarations take precedence.
collectEnv :: [C.Node (Lexeme Text)] -> Env
collectEnv program = collectEnvOf (program ++ filter fromLibrary Libraries.libraryDecls)
  where
    declared = Set.fromList (concatMap names (concatMap topSubnodes program))
    fromLibrary n = case unFix n of
        AggregateDecl{} -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        Struct{}        -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        Union{}         -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        Typedef{}       -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        EnumDecl{}      -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        _               -> False
    names (Fix n) = case n of
        Struct (L _ _ s) _     -> [s]
        Union (L _ _ u) _      -> [u]
        Typedef _ (L _ _ t) _  -> [t]
        Enumerator (L _ _ c) _ -> [c]
        _                      -> []

collectEnvOf :: [C.Node (Lexeme Text)] -> Env
collectEnvOf nodes =
    -- A name can have several definitions, e.g. one per build or one per file.
    -- We take every one of them into account wherever it's used.
    let defs = everyOf bareConst constDefs
        aggregates = everyOf (fmap (fmap (map bareDecl))) aggregatesOf
        aliases = everyOf bareDecl aliasesOf
        enumDecls =
            [ (tag, tdef, map fst (concatMap enumeratorOf ms))
            | Fix (EnumDecl (L _ _ tag) ms (L _ _ tdef)) <- concatMap topSubnodes nodes ]
        enums = Map.fromListWith (++)
            [ (name, members) | (tag, tdef, members) <- enumDecls, name <- nub [tag, tdef] ]
        -- Constants and type sizes are mutually recursive (array field sizes
        -- use constants; #define macros use sizeof), so evaluate jointly up to
        -- a fixed depth.
        constR :: Int -> Text -> Range
        constR d name
            | d <= 0 = unknownRange
            | otherwise = maybe unknownRange (foldr1 hull . map value) (Map.lookup name defs)
          where
            value = \case
                ConstExpr kind e       -> evaluated (d - 1) (case kind of { Declared ty -> Fix (CastExpr ty e); _ -> e })
                ConstAfter Nothing     -> exactly 0
                ConstAfter (Just prev) -> rangeArith C.BopPlus (constR (d - 1) prev) (exactly 1)
                ConstElsewhere         -> unknownRange
        evaluated d = constRange (constR d) (constT plainInteger d) (plainInteger d) (sizeR d) (const unknownRange)
        -- We need the types of constants to calculate their values, and those
        -- of 'env1' need the values. So we only look through the typedefs here,
        -- and don't know the type of an enum.
        plainInteger :: Int -> CType -> Maybe IntType
        plainInteger d t
            | d <= 0 || ctPointers t > 0 = Nothing
            | Just it <- Map.lookup (ctName t) intTypes = Just it
            | Just [(ty, [])] <- Map.lookup (ctName t) aliases = plainInteger (d - 1) (typeOfDecl ty)
            | otherwise = Nothing
        sizeR :: Int -> Text -> Range
        sizeR d = fst . layoutR d
        -- Cross-platform C struct/union size and alignment bounds, computed
        -- using minimum and maximum member sizes and alignments.
        layoutR :: Int -> Text -> (Range, Range)
        layoutR d name
            | d <= 0 = (unknownRange, unknownRange)
            | Just r <- builtinSize name = (r, builtinAlign name)
            | layouts@(_ : _) <- map (maybe unknown (aggregate d)) (definitionsIn aggregates) ++ [ fieldLayout (d - 1) ty dims | (ty, dims) <- definitionsIn aliases ] =
                foldr1 (\(size, align) (size', align') -> (hull size size', hull align align')) layouts
            -- Enums are 4 bytes if every enumerator fits in 32-bit int/uint.
            | Just members <- Map.lookup name enums, all (fitsInt . constR (d - 1)) members = (exactly 4, exactly 4)
            | otherwise = unknown
          where
            definitionsIn = Map.findWithDefault [] name
            unknown = (unknownRange, unknownRange)
        aggregate d (isUnion, members) =
            let fields = [ if endless dims then (exactly 0, snd (fieldLayout (d - 1) ty [])) else fieldLayout (d - 1) ty dims | (ty, dims) <- members ]
                bound end = do
                    fs <- traverse (\(size, align) -> (,) <$> end size <*> end align) fields
                    let align = maximum (1 : map snd fs)
                        size = if isUnion then maximum (0 : map fst fs)
                               else List.foldl' (\off (sz, al) -> roundUp off al + sz) 0 fs
                    return (roundUp size align, align)
                low = fromMaybe (0, 1) (bound (\r -> Just (fromMaybe 0 (rLow r))))
                high = bound rHigh
            in (Range (Just (fst low)) (fst <$> high), Range (Just (snd low)) (snd <$> high))
        -- The size of a struct doesn't count the @data[]@ at its end.
        endless = \case
            [Fix (DeclSpecArray _ Nothing)] -> True
            _                               -> False
        fitsInt = \case
            Range (Just lo) (Just hi) -> lo >= -(2 ^ (31 :: Int)) && hi < 2 ^ (32 :: Int)
            _                         -> False
        fieldLayout d ty dims =
            let ct = typeOfDecl ty
                (size, align) = if ctPointers ct > 0 then (pointerSize, pointerSize) else layoutR d (ctName ct)
                counts = map (dimOf (evaluated d)) dims
            in (List.foldl' (rangeArith C.BopMul) size counts, align)
        roundUp x a = if a <= 1 then x else ((x + a - 1) `div` a) * a
        depth = 20
        -- Program-defined constants take precedence over @<stdint.h>@ limits.
        consts = Map.filter (/= unknownRange) (Map.mapWithKey (\name _ -> constR depth name) defs)
            `Map.union` Map.map snd limits
        sizes = Map.filter (/= unknownRange) (Map.fromList [ (name, sizeR depth name) | name <- Map.keys aggregates ++ Map.keys aliases ++ Map.keys enums ])
        env0 = Env
            { envConstants = consts
            , envEnums = Map.map (enumType . mapMaybe (\e -> rLow (Map.findWithDefault unknownRange e consts))) enums
            , envConstForms = Map.fromList
                [ (name, e)
                | (name, [ConstExpr Defined e]) <- Map.toList defs
                , Just (Range (Just lo) (Just hi)) <- [Map.lookup name consts]
                , lo /= hi
                ]
            , envConstTypes = Map.empty
            , envTypeSizes = sizes
            , envStructs = Map.empty
            , envUnions = Map.empty
            , envFieldOrder = Map.empty
            , envTypedefs = Map.empty
            , envFunctions = Map.empty
            , envLibrary = Map.empty
            , envReturnsExpr = Map.empty
            , envGlobals = Map.empty
            , envMutable = Set.empty
            , envReturns = Map.empty
            , envIntReturns = Map.empty
            , envAtMost = Map.empty
            , envAtMostUnless = Map.empty
            , envAtLeast = Map.empty
            , envBelow = Map.empty
            , envFailures = Map.empty
            , envRelations = Map.empty
            , envTrue = Map.empty
            , envNonNull = Map.empty
            , envMadeSums = Map.empty
            , envKeptSums = Map.empty
            , envMadeChanges = Map.empty
            , envAtMostPlaces = Map.empty
            , envMadeSizes = Map.empty
            , envCounted = Map.empty
            , envKeptOnFail = Map.empty
            , envReturnsInto = Map.empty
            , envReturnsSized = Map.empty
            , envReturnsPlace = Map.empty
            , envCallPlaces = Map.empty
            , envAllocSizes = Map.empty
            , envFreshAllocs = Map.empty
            , envReallocs = Map.empty
            , envRequires = Map.empty
            , envZeroed = Set.empty
            , envNeverReturns = Set.empty
            , envZeroConsts = Set.empty
            , envHeld = Set.empty
            , envParamStores = Map.empty
            , envOwnedFields = Set.empty
            , envOutFields = Map.empty
            , envComparators = Map.empty
            , envPointsAtMost = Map.empty
            , envFieldRanges = Map.empty
            , envFollowed = Set.empty
            , envFields = Map.empty
            , envOverwritten = Set.empty
            , envPairs = Map.empty
            , envObjects = Map.empty
            , envBuilds = Map.empty
            , envKeeps = Map.empty
            , envReturnsEnd = Map.empty
            , envUsesFirst = Map.empty
            , envDeclared = Map.empty
            , envNeeds = Map.empty
            , envClosed = Set.empty
            , envApart = Map.empty
            , envThrough = Map.empty
            , envUnreached = Set.empty
            , envUnnamed = Set.empty
            , envHolds = Map.empty
            , envGiven = Map.empty
            , envGivenSums = Map.empty
            , envRegistered = noneRegistered
            , envStored = Map.empty
            , envStoredSums = Map.empty
            , envGrowing = Set.empty
            , envWrittenFields = Set.empty
            , envLive = Set.empty
            , envCopies = Map.empty
            , envSlots = Map.empty
            , envStores = Map.empty
            , envLeavesSums = Map.empty
            , envMadeStores = Map.empty
            , envLeaves = Map.empty
            , envConstStrings = Map.empty
            , envHeldPuts = Map.empty
            , envHeldReturns = Map.empty
            , envHeldIndexes = []
            , envPreconditions = Map.empty
            }
        rawTypedefs = Map.fromListWith eitherType (concatMap (typedefsOf env0) nodes)
        typedefs = flattenTypedefs rawTypedefs
        env1 = env0 { envTypedefs = typedefs }
        -- Infer the 'IntType' of constants up to @depth@ references.
        constT :: (Int -> CType -> Maybe IntType) -> Int -> Text -> Maybe IntType
        constT integer d name
            | d <= 0 = Nothing
            | otherwise = case nub (maybe [] (map typeOf) (Map.lookup name defs)) of
                [t] -> t
                _   -> Nothing
          where
            typeOf = \case
                ConstExpr Defined e       -> arithType (constLeaf integer (d - 1)) e
                ConstExpr (Declared ty) _ -> integer d (typeOfDecl ty)
                ConstExpr Enumerated _    -> Just intType
                ConstAfter{}              -> Just intType
                ConstElsewhere            -> Nothing
        constLeaf integer d (Fix n) = case n of
            LiteralExpr C.ConstId (L _ _ c) -> constT integer d c
            VarExpr (L _ _ c)               -> constT integer d c
            CastExpr ty _                   -> integer d (typeOfDecl ty)
            _                               -> Nothing
        (constTypes, structs, protos, defns, globals, zeroConsts, unionNames, fieldOrder, rawNamed) = runEval $ do
            ct <- rpar (let !m = Map.mapMaybe id (Map.mapWithKey (\name _ -> constT (const (integerType env1)) depth name) defs) `Map.union` Map.map fst limits in m)
            st <- rpar (let !m = withoutSelves env1 (Map.map (Map.map (resolveType env1)) (Map.fromListWith (Map.unionWith eitherType) (concatMap (structsOf env1) nodes))) in m)
            pr <- rpar (let !m = Map.fromListWith (\_ old -> old) (concatMap (signaturesOf env1 False) nodes) in m)
            df <- rpar (let !m = Map.fromListWith (\_ old -> old) (concatMap (signaturesOf env1 True) nodes) in m)
            gl <- rpar (let !m = Map.map (resolveType env1) (Map.fromListWith eitherType (concatMap (globalsOf env1) nodes)) in m)
            zc <- rpar (let !s = Map.keysSet (Map.filter id (Map.fromListWith (&&) (concatMap zeroConstsOf nodes))) in s)
            un <- rpar (let !s = Set.fromList [ name | node <- nodes, Fix (Union (L _ _ name) _) <- topSubnodes node ] in s)
            fo <- rpar (let !m = Map.mapMaybe id (Map.fromListWith (\a b -> if a == b then a else Nothing) (concatMap fieldOrderOf nodes)) in m)
            rn <- rseq (let !m = Map.fromListWith (\_ old -> old) (concatMap (pairsOf env1) nodes) in m)
            return (ct, st, pr, df, gl, zc, un, fo, rn)
        reallocs = reallocsOf env1 { envStructs = structs, envGlobals = globals } nodes
        freshAllocs = Map.withoutKeys allocSizes (Map.keysSet reallocs)
        env2 = env1 { envStructs = structs, envGlobals = globals, envAllocSizes = allocSizes, envFreshAllocs = freshAllocs, envReallocs = reallocs }
        unions = structsWithin env2 unionNames
        (heads, made, together) = runEval $ do
            hd <- rpar (let !s = Set.fromList (concatMap (listHeadsOf env2) nodes) in s)
            md <- rpar (let !m = Map.fromListWith (++) (concatMap (madePairsOf env2) nodes) in m)
            tg <- rseq (let !m = Map.fromListWith (++) [ (st, [xs]) | (st, xs) <- concatMap (allocatedTogetherOf env2) nodes ] in m)
            return (hd, md, tg)
        named = Map.mapWithKey (\st -> filter (\pr -> Set.notMember (st, fpBuffer pr) heads)) rawNamed
        fieldStores = if Map.null made then [] else fieldStoresOf env2 =<< nodes
        -- Get the fields within a struct or union with the first byte of each
        -- and the one after its end. @array@ has these for an array that holds
        -- the struct, as any of its elements may be meant.
        placesIn :: Int -> Maybe (Range, Range) -> (Range, Text) -> [((Text, Text), CType, (Range, Range))]
        placesIn d array (start, st)
            | d <= 0 = []
            | otherwise = concat
                [ ((st, f), ft, at) : [ p | ctPointers t == 0, p <- placesIn (d - 1) (if null (ctDims t) then array else Just at) (from, ctName t) ]
                | (f, ft, off) <- offsetsIn st
                , let t = resolveType env2 ft
                      from = rangeArith C.BopPlus start off
                      at = fromMaybe (from, rangeArith C.BopPlus from (typeBytes env2 t)) array ]
        offsetsIn st
            | Set.member st unionNames = [ (f, ft, exactly 0) | (f, ft) <- fields ]
            | Just order <- Map.lookup st fieldOrder = snd (mapAccumL next (exactly 0) [ (f, ft) | f <- order, Just ft <- [lookup f fields] ])
            | otherwise = [ (f, ft, Range (Just 0) Nothing) | (f, ft) <- fields ]
          where
            fields = maybe [] Map.toList (Map.lookup st structs)
            next end (f, ft) =
                let t = resolveType env2 ft
                    align = if ctPointers t > 0 then pointerSize else snd (layoutR depth (ctName t))
                    off = Range (roundUp <$> rLow end <*> (rLow align <|> Just 1)) (roundUp <$> rHigh end <*> rHigh align)
                in (rangeArith C.BopPlus off (typeBytes env2 t), (f, ft, off))
        overlaps (from, end) (from', end') = before from end' && before from' end
        before a b = maybe True (fromMaybe 0 (rLow a) <) (rHigh b)
        paired = Map.unionWith (++) (Map.mapWithKey (\st -> map (allocatedAs (Map.findWithDefault [] st made))) named)
            (Map.mapWithKey (\st -> madeToo fieldStores st (Map.findWithDefault [] st named)) made)
        -- When a name-paired buffer (without an explicit count) is allocated
        -- using a different field @l@, treat @l@ as its capacity and demote
        -- the name-paired field to 'fpCount'.
        allocatedAs mades pr = case nub [ fpLength m | m <- mades, fpBuffer m == fpBuffer pr, isNothing (fpStride m) ] of
            [l] | l /= fpLength pr, isNothing (fpCount pr), isNothing (fpStride pr) -> pr { fpLength = l, fpCount = Just (fpLength pr) }
            _ -> pr
        -- Unpaired arrays allocated with the same count as a paired buffer
        -- inherit its length field (unless nulled separately).
        withSiblings st prs = prs ++
            [ FieldPair x l Nothing Nothing Nothing
            | (x, [l]) <- Map.toList (Map.fromListWith (\a b -> nub (a ++ b))
                [ (x, [fpLength pr])
                | xs <- Map.findWithDefault [] st together
                , pr <- prs, fpBuffer pr `elem` xs, isNothing (fpStride pr)
                , x <- xs, x `notElem` map fpBuffer prs ])
            , not (nulledApart x l)
            ]
    in env1
        { envConstTypes = constTypes
        , envStructs = structs
        , envUnions = Map.map (\others -> [ (st, f, t) | ((st, f), t) <- Map.toList others ]) $ Map.fromListWith Map.union
            [ (key, Map.fromList [ (key', t) | (key', t, at') <- places, key' /= key, overlaps at at' ])
            | places <- map (placesIn depth Nothing . (,) (exactly 0)) (Set.toList unionNames), (key, _, at) <- places ]
        , envFieldOrder = fieldOrder
        , envOverwritten = unions
        -- We never write to the unions of a library.
        , envPairs = (`Map.withoutKeys` (unions `Set.difference` Map.keysSet Libraries.fieldLengths)) (Map.mapWithKey (\st -> map (offsetOf env1 structs st . countOf env1 structs st)) (Map.mapWithKey withSiblings paired))
        , envBuilds = Map.fromList (concatMap fieldBuildsOf nodes)
        , envDeclared = declaredSizes (\e -> case envConstRange env1 e of { Range (Just lo) (Just hi) | lo == hi -> Just lo; _ -> Nothing }) (concatMap subnodes nodes)
        , envFunctions = callbacksSized nodes (Map.mapWithKey unpairSizes (Map.unions [protos, defns, builtinFunctions]))
        , envLibrary = Map.fromListWith (\_ old -> old) (concatMap (signaturesOf env1 False) Libraries.libraryDecls) `Map.withoutKeys` (Map.keysSet protos <> Map.keysSet defns)
        , envReturnsExpr = Map.mapMaybe id $ Map.fromListWith (\a b -> if (bareExpr <$> a) == (bareExpr <$> b) then a else Nothing)
            [ (name, lookup name (returnsExprOf env1 { envConstTypes = constTypes } defn))
            | defn@(Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) _)) <- concatMap functionDefns nodes ]
        , envGlobals = globals
        , envMutable = Set.fromList (concatMap mutableGlobalsOf nodes)
        , envAllocSizes = allocSizes
        , envFreshAllocs = freshAllocs
        , envReallocs = reallocs
        , envZeroed = zeroedFunctions freshAllocs nodes
        , envNeverReturns = endlessFunctions nodes
        , envZeroConsts = zeroConsts
        , envComparators = comparatorsOf env2 nodes
        , envPreconditions = preconditionsOf nodes
        , envOwnedFields = ownedFieldsOf env2 { envZeroConsts = zeroConsts, envFieldOrder = fieldOrder } nodes
        , envOutFields = outFieldsOf env2 nodes
        , envConstStrings = Map.mapMaybe (fmap minimum . traverse (\case
            ConstExpr Defined e -> constString env1 e
            _ -> Nothing)) defs
        }
  where
    -- Get every different definition of each name.
    everyOf :: Eq a => (a -> a) -> (C.Node (Lexeme Text) -> [(Text, a)]) -> Map Text [a]
    everyOf bare definitions = Map.map nub (Map.fromListWith (flip (++)) [ (name, [bare def]) | (name, def) <- concatMap definitions nodes ])
    bareConst = \case
        ConstExpr (Declared ty) e -> ConstExpr (Declared (C.removeSloc ty)) (C.removeSloc e)
        ConstExpr kind e          -> ConstExpr kind (C.removeSloc e)
        def                       -> def
    bareDecl (ty, dims) = (C.removeSloc ty, map C.removeSloc dims)
    bareExpr (ps, e) = (map (fmap C.removeSloc) ps, C.removeSloc e)
    -- Byte length of a string literal, allowing casts to byte-pointer types.
    constString env (Fix e) = case e of
        ParenExpr x -> constString env x
        CastExpr ty x
            | let t = resolveType env (typeOfDecl ty), ctPointers t == 1, null (ctDims t), isByteType env t { ctPointers = 0 } -> constString env x
        LiteralExpr C.String (L _ _ t) -> Just (stringBytes t)
        _ -> Nothing
    allocSizes = Map.fromList (concatMap allocSizesOf nodes) `Map.union` builtinAllocSizes
    -- Add allocation-inferred pairs for buffers not already paired by name,
    -- provided every allocation uses the same length/stride, every function
    -- updating the length also updates the buffer, and it is never nulled
    -- separately.
    madeToo stores st named made =
        [ FieldPair x l Nothing Nothing stride
        | x <- nub (map fpBuffer made)
        , x `notElem` map fpBuffer named
        , [(l, stride)] <- [nub [ (fpLength pr, fpStride pr) | pr <- made, fpBuffer pr == x ]]
        , and [ Set.member (st, x) fs | fs <- stores, Set.member (st, l) fs ]
        , not (nulledApart x l) ]
    -- Per-function sets of fields assigned @nullptr@ and fields assigned a
    -- non-zero value, precomputed once for 'nulledApart'.
    nulledFns =
        [ (Set.fromList nulled, Set.fromList nonZero)
        | Fix (FunctionDefn _ _ body) <- concatMap functionDefns nodes
        , let assigns = [ (f, rhs) | Fix (AssignExpr (Fix lhs) C.AopEq rhs) <- subnodes body, Just f <- [fieldName lhs] ]
              nulled = [ f | (f, rhs) <- assigns, isNullptr rhs ]
              nonZero = [ f | (f, rhs) <- assigns, not (isZero rhs) ]
        , not (null nulled), not (null nonZero)
        ]
    -- Return 'True' if any function sets field @x@ to @nullptr@ while setting
    -- field @l@ to a non-zero value (matched by field name), indicating @x@ is
    -- an independent optional/owned copy rather than governed by @l@.
    nulledApart x l = any (\(ns, nz) -> Set.member x ns && Set.member l nz) nulledFns
    fieldName lhs = case lhs of
        PointerAccess _ (L _ _ f) -> Just f
        MemberAccess _ (L _ _ f)  -> Just f
        _                         -> Nothing
    isZero e = case unFix e of
        LiteralExpr C.Int (L _ _ "0") -> True
        ParenExpr x                   -> isZero x
        _                             -> False
    -- Attach an 'fpCount' to a pair lacking one: prefer a matching @*sent@
    -- field ('sentOf'), else a unique @n@ or @count@ integer field of the same
    -- type as 'fpLength'.
    countOf env1 structs st pr = case fpCount (sentOf env1 structs st pr) of
        Just c -> pr { fpCount = Just c }
        Nothing
            | Nothing <- fpCount pr
            , let fields = Map.findWithDefault Map.empty st structs
                  typeOf f = resolveType env1 <$> Map.lookup f fields
            , [c] <- [ c | c <- ["n", "count"], Map.member c fields ]
            , Just t <- typeOf c, typeOf (fpLength pr) == Just t, isIntegerType env1 t
            , c `notElem` [fpLength pr, fpBuffer pr] -> pr { fpCount = Just c }
        _ -> pr
    -- Pair a buffer's length field (@size@/@length@/@len@ or @<prefix>_*@)
    -- with a same-typed @sent@ or @<prefix>_sent@ count field.
    sentOf env1 structs st pr = case fpCount pr of
        Nothing | Just prefix <- listToMaybe (mapMaybe (`T.stripSuffix` fpLength pr) ["length", "len", "size"])
                , T.null prefix || "_" `T.isSuffixOf` prefix
                , let sent = prefix <> "sent"
                      typeOf f = resolveType env1 <$> (Map.lookup st structs >>= Map.lookup f)
                , Just t <- typeOf sent, typeOf (fpLength pr) == Just t, isIntegerType env1 t -> pr { fpCount = Just sent }
        _ -> pr
    -- Pair a buffer having both capacity ('fpLength') and used count
    -- ('fpCount') with a same-typed unsigned @<prefix>_offset@ (or @offset@)
    -- head-offset field.
    offsetOf env1 structs st pr = case (fpCount pr, fpOffset pr) of
        (Just c, Nothing)
            | Just prefix <- listToMaybe (mapMaybe (`T.stripSuffix` c) ["length", "len", "size", "count"])
            , T.null prefix || "_" `T.isSuffixOf` prefix
            , let off = prefix <> "offset"
                  typeOf f = resolveType env1 <$> (Map.lookup st structs >>= Map.lookup f)
            , Just t <- typeOf off, typeOf (fpLength pr) == Just t, typeOf c == Just t
            , maybe False (\it -> not (itSigned it) && not (itMayBeSigned it)) (integerType env1 t)
            , off `notElem` [fpBuffer pr, fpLength pr, c] -> pr { fpOffset = Just off }
        _ -> pr
    -- Do not pair an allocator's resized pointer parameter with the new-size
    -- argument (the input buffer is not required to have the new size).
    unpairSizes name sig = case Map.lookup name allocSizes of
        Just positions -> sig { sigParams = map (fmap (unpair positions)) (sigParams sig) }
        Nothing        -> sig
    unpair positions param
        | maybe False ((`elem` positions) . (+ 1)) (paramLength param) = param { paramLength = Nothing }
        | otherwise = param

-- | Add structs that are written as raw bytes. We don't trust their buffers and
-- lengths to belong together.
withOverwritten :: Set.Set Text -> Env -> Env
withOverwritten structs env = env
    { envOverwritten = envOverwritten env <> structs
    , envPairs = envPairs env `Map.withoutKeys` structs
    }

constDefs :: C.Node (Lexeme Text) -> [(Text, ConstDef)]
constDefs (Fix node) = case node of
    PreprocDefineConst (L _ _ name) e -> [(name, ConstExpr Defined e)]
    PreprocIfndef (L _ _ name) thens _ -> elsewhere [name] thens
    PreprocIf c thens _               -> elsewhere [ name | Fix (UnaryExpr C.UopNot x) <- subnodes c, Fix (PreprocDefined (L _ _ name)) <- [stripped x] ] thens
    ConstDefn _ ty (L _ _ name) e
        | isConstType ty              -> [(name, ConstExpr (Declared ty) e)]
    EnumDecl _ ms _                   -> enumerators ms
    EnumConsts _ ms                   -> enumerators ms
    _                                 -> inside
  where
    inside = concatMap constDefs (toList node)
    elsewhere names thens = [ (name, ConstElsewhere) | (name, ConstExpr Defined _) <- concatMap constDefs thens, name `elem` names ] ++ inside
    enumerators = go Nothing . concatMap enumeratorOf
    go _ [] = []
    go prev ((name, mValue):rest) =
        (name, maybe (ConstAfter prev) (ConstExpr Enumerated) mValue) : go (Just name) rest

-- | Extract enumerator name and optional value expression.
enumeratorOf :: C.Node (Lexeme Text) -> [(Text, Maybe (C.Node (Lexeme Text)))]
enumeratorOf (Fix n) = case n of
    Enumerator (L _ _ name) mValue -> [(name, mValue)]
    Commented _ e                  -> enumeratorOf e
    _                              -> []

-- | Constant definitions, and whether each has an all-zero initialiser.
zeroConstsOf :: C.Node (Lexeme Text) -> [(Text, Bool)]
zeroConstsOf (Fix node) = case node of
    ConstDefn _ _ (L _ _ name) e -> [(name, zeroInitialiser e)]
    FunctionDefn{}               -> []
    _                            -> concatMap zeroConstsOf (toList node)

-- | Return 'True' if an initialiser consists solely of zeros, @false@, or
-- @nullptr@.
zeroInitialiser :: C.Node (Lexeme Text) -> Bool
zeroInitialiser (Fix n) = case n of
    InitialiserList xs                 -> all zeroInitialiser xs
    CompoundLiteral _ e                -> zeroInitialiser e
    ParenExpr e                        -> zeroInitialiser e
    LiteralExpr C.Int (L _ _ t)        -> parseIntLiteral t == Just 0
    LiteralExpr C.Bool (L _ _ "false") -> True
    _                                  -> isNullptr (Fix n)

-- | Match the fields of a struct with the elements of an initialiser list. A
-- field that the list leaves out has no element. Returns 'Nothing' if we can't
-- tell which element belongs to which field. @typeOf@ gives the type of an
-- expression.
fieldsGiven :: Env -> (C.Node (Lexeme Text) -> Maybe CType) -> CType -> [C.Node (Lexeme Text)] -> Maybe [(Text, CType, Maybe (C.Node (Lexeme Text)))]
fieldsGiven env typeOf t es = do
    guard (ctPointers t == 0 && null (ctDims t))
    order <- Map.lookup (ctName t) (envFieldOrder env)
    fields <- Map.lookup (ctName t) (envStructs env)
    types <- traverse (fmap (resolveType env) . (`Map.lookup` fields)) order
    guard (and (zipWith (hasOwnBraces env typeOf) types es))
    return (zip3 order types (map Just es ++ repeat Nothing))

-- | Check whether an element of an initialiser list sets a whole part of type
-- @t@. C lets us leave out the braces of a nested struct or array. Then the
-- list has an element for each of its fields: @{1, 2, 3}@ for @{{1, 2}, 3}@.
hasOwnBraces :: Env -> (C.Node (Lexeme Text) -> Maybe CType) -> CType -> C.Node (Lexeme Text) -> Bool
hasOwnBraces env typeOf t e@(Fix node) = case node of
    _ | isScalar             -> True
    ParenExpr x              -> hasOwnBraces env typeOf t x
    InitialiserList{}        -> True
    CompoundLiteral{}        -> True
    LiteralExpr C.String _   -> not (null (ctDims t))
    _                        -> null (ctDims t) && (resolveType env <$> typeOf e) == Just t
  where
    isScalar = null (ctDims t) && (ctPointers t > 0 || isIntegerType env t || isFloatType env t)

-- | Return 'True' if @e@ is an all-zero initialiser, compound literal, or an
-- unshadowed reference to a global all-zero constant ('envZeroConsts').
isZeroValue :: Env -> Set.Set Text -> C.Node (Lexeme Text) -> Bool
isZeroValue env shadowed e = zeroInitialiser e || case unFix (stripped e) of
    VarExpr (L _ _ v) -> Set.member v (envZeroConsts env) && Set.notMember v shadowed
    _                 -> False

-- | Find the functions that don't return: they contain no @return@ or @goto@,
-- and their last statement calls such a function ('Platform.neverReturns').
endlessFunctions :: [C.Node (Lexeme Text)] -> Set.Set Text
endlessFunctions nodes = grow Set.empty
  where
    defns = [ (name, stmts) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) (Fix (CompoundStmt stmts))) <- concatMap functionDefns nodes ]
    grow known =
        let known' = Map.keysSet (Map.filter id (Map.fromListWith (&&) [ (name, endless known stmts) | (name, stmts) <- defns ]))
        in if known' == known then known else grow known'
    endless known stmts = not (any leaves (concatMap subnodes stmts)) && case reverse stmts of
        Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) _))) : _ -> Platform.neverReturns f || Set.member f known
        _ -> False
    leaves (Fix n) = case n of
        Return _ -> True
        Goto _   -> True
        _        -> False

-- | Functions returning zero-initialised memory or @nullptr@: zeroing
-- allocators ('Platform.returnsZeros'), forwarding wrappers, and functions that
-- @memset@ the full buffer to 0 before returning without mutating or leaking
-- the pointer.
zeroedFunctions :: Map Text [Int] -> [C.Node (Lexeme Text)] -> Set.Set Text
zeroedFunctions allocSizes nodes = grow (Set.filter Platform.returnsZeros (Map.keysSet allocSizes))
  where
    defns = [ (name, stmts) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) (Fix (CompoundStmt stmts))) <- concatMap functionDefns nodes ]
    grow known =
        let known' = known <> Map.keysSet (Map.filter id (Map.fromListWith (&&) [ (name, zeroes known stmts) | (name, stmts) <- defns ]))
        in if known' == known then known else grow known'
    zeroes known stmts =
        let indexed = zip [0 :: Int ..] stmts
            allNodes = concatMap subnodes stmts
            returns = [ (i, e) | (i, s) <- indexed, Fix (Return (Just e)) <- subnodes s ]
            -- Locals initialised directly from a function call.
            given = Map.fromList [ (v, call) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- stmts, Just call <- [callOf rhs] ]
            declCounts = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDecl _ (L _ _ v) _) <- allNodes ]
            changed = Set.fromList $
                [ v | Fix (AssignExpr lhs _ _) <- allNodes, Fix (VarExpr (L _ _ v)) <- [strip lhs] ]
                ++ [ v | Fix (UnaryExpr o x) <- allNodes, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress], Just v <- [addressedRoot (const False) (strip x)] ]
            mentionsVar v e = any (\case { Fix (VarExpr (L _ _ w)) -> w == v; _ -> False }) (subnodes e)
            -- Return 'True' if @v@ may be written, aliased into another
            -- variable, or passed to any call besides a full @memset@.
            filledIn v = or
                [ case e of
                    AssignExpr lhs _ rhs -> rootedAt v lhs || mentionsVar v rhs
                    VarDeclStmt (Fix (VarDecl _ (L _ _ _w) _)) (Just rhs) -> mentionsVar v rhs
                    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] -> isVar v x || rootedAt v (strip x)
                    FunctionCall _ args -> not (isWipe v n) && any (\a -> isVar v a || rootedAt v (strip a)) args
                    _ -> False
                | n@(Fix e) <- allNodes ]
            -- Statement indices where @v@ is zeroed via @memset@ (directly or
            -- inside @if (v != nullptr)@).
            zeroedAt v = [ i | (i, s) <- indexed, wipes v s ]
            wipes v (Fix s) = case s of
                ExprStmt e -> isWipe v e
                IfStmt c (Fix (CompoundStmt body)) Nothing | notNull v c -> or [ isWipe v e | Fix (ExprStmt e) <- body ]
                _ -> False
            isWipe v (Fix e) = case e of
                FunctionCall (Fix (VarExpr (L _ _ "memset"))) [p, z, size] ->
                    isVar v p && isZero z
                    && changesNothing size
                    && all (`Set.notMember` changed) [ w | Fix (VarExpr (L _ _ w)) <- subnodes size ]
                    && Just (C.removeSloc size) == (C.removeSloc <$> allocSize v)
                _ -> False
            allocSize v = do
                (f, args) <- Map.lookup v given
                [k] <- Map.lookup f allocSizes
                sz <- listToMaybe (drop (k - 1) args)
                guard (changesNothing sz)
                return sz
            ok (i, e) = case unFix (strip e) of
                LiteralExpr C.ConstId (L _ _ "nullptr") -> True
                FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Set.member f known
                VarExpr (L _ _ v) | Map.lookup v declCounts == Just 1, Set.notMember v changed, not (filledIn v) ->
                    maybe False ((`Set.member` known) . fst) (Map.lookup v given) || any (< i) (zeroedAt v)
                _ -> False
        in not (null returns) && all ok returns
    callOf e = case unFix (strip e) of
        FunctionCall (Fix (VarExpr (L _ _ f))) args -> Just (f, args)
        _                                           -> Nothing
    strip e@(Fix n) = case n of
        ParenExpr x  -> strip x
        CastExpr _ x -> strip x
        _            -> e
    isVar v p = case unFix (strip p) of
        VarExpr (L _ _ w) -> w == v
        _                 -> False
    -- Return 'True' if an expression accesses memory reachable through @v@.
    rootedAt v (Fix e) = case e of
        PointerAccess b _        -> isVar v b || rootedAt v b
        MemberAccess b _         -> rootedAt v b
        ArrayAccess b _          -> isVar v b || rootedAt v b
        UnaryExpr C.UopDeref b   -> isVar v b || rootedAt v b
        UnaryExpr C.UopAddress b -> rootedAt v b
        ParenExpr b              -> isVar v b || rootedAt v b
        CastExpr _ b             -> isVar v b || rootedAt v b
        BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
            isVar v a || rootedAt v a || isVar v b || rootedAt v b
        TernaryExpr _ a b        -> isVar v a || rootedAt v a || isVar v b || rootedAt v b
        _                        -> False
    isZero (Fix z) = case z of
        LiteralExpr C.Int (L _ _ "0") -> True
        _                             -> False
    notNull v (Fix c) = case c of
        BinaryExpr a C.BopNe (Fix (LiteralExpr C.ConstId (L _ _ "nullptr"))) -> isVar v a
        _                                                                   -> False

-- | Functions with @GNU_ALLOC_SIZE@ ('AttrAllocSize') mapped to 1-based
-- argument positions that multiply to the allocated byte size.
allocSizesOf :: C.Node (Lexeme Text) -> [(Text, [Int])]
allocSizesOf (Fix node) = case node of
    AttrAllocSize ls decl ->
        [ (name, positions) | Just name <- [declName decl], Just positions <- [traverse position ls] ]
    FunctionDefn{} -> []
    _ -> concatMap allocSizesOf (toList node)
  where
    position (L _ _ t) = fromInteger <$> parseIntLiteral t
    declName (Fix n) = case n of
        FunctionDecl _ proto            -> declName proto
        FunctionDefn _ proto _          -> declName proto
        TypedefFunction proto           -> declName proto
        FunctionPrototype _ (L _ _ f) _ -> Just f
        _                               -> Nothing

-- | Functions and callback typedefs that reallocate an existing pointer,
-- mapped to the 0-based parameter index of that pointer argument. Starts from
-- 'builtinReallocs' (standard reallocators plus @memory_realloc_cb@, which has
-- no body) and grows over wrappers that forward a parameter directly to a
-- known reallocator (or a function pointer of a known reallocator typedef).
reallocsOf :: Env -> [C.Node (Lexeme Text)] -> Map Text Int
reallocsOf env nodes = grow builtinReallocs
  where
    fnList =
        [ (name, pNames, typesIn env params body, subnodes body)
        | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- concatMap functionDefns nodes
        , let pNames = map fst (mapMaybe (declType env) params)
        ]
    grow cur =
        let next = Map.union cur $ Map.fromList
                [ (name, k)
                | (name, pNames, types, bodyNodes) <- fnList
                , Map.notMember name cur
                , Just k <- [forwarded cur pNames types bodyNodes]
                ]
        in if next == cur then cur else grow next
    forwarded cur pNames types bodyNodes = listToMaybe
        [ k
        | Fix (FunctionCall callee args) <- bodyNodes
        , Just g <- [calleeKey types callee]
        , Just j <- [Map.lookup g cur]
        , Just arg <- [lookup j (zip [0 ..] args)]
        , Fix (VarExpr (L _ _ v)) <- [stripped arg]
        , Just k <- [lookup v (zip pNames [0 ..])]
        ]
    calleeKey types callee = case unFix callee of
        VarExpr (L _ _ g) | Map.notMember g types -> Just g
        _                                         -> ctName . resolveType env <$> typeOfExpr env types callee

-- | Return 'True' if @e@ calls a fresh allocator ('envFreshAllocs') or calls a
-- reallocator ('envReallocs') with @nullptr@ as its pointer argument.
isFreshAlloc :: Env -> C.Node (Lexeme Text) -> Bool
isFreshAlloc env e = case unFix (stripped e) of
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | Map.member f (envFreshAllocs env) -> True
        | Just j <- Map.lookup f (envReallocs env)
        , Just arg <- lookup j (zip [0 ..] args) -> isNullptr (stripped arg)
    _ -> False

-- | Return 'True' if @e@ calls a reallocator ('envReallocs') with a pointer
-- argument reading the exact path @p@.
isReallocOf :: Env -> Path -> C.Node (Lexeme Text) -> Bool
isReallocOf env p e = case unFix (stripped e) of
    FunctionCall (Fix (VarExpr (L _ _ f))) args
        | Just j <- Map.lookup f (envReallocs env)
        , Just arg <- lookup j (zip [0 ..] args) -> readPathOf (stripped arg) == Just p
    _ -> False

-- | Extract struct and union definitions as
-- @(name, (isUnion, fieldTypesAndDims))@, with 'Nothing' for definitions with
-- bitfields or preprocessor branches that prevent a static layout.
aggregatesOf :: C.Node (Lexeme Text) -> [(Text, Maybe (Bool, [(C.Node (Lexeme Text), [C.Node (Lexeme Text)])]))]
aggregatesOf (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, (,) False . concat <$> traverse member members)]
    Union (L _ _ name) members  -> [(name, (,) True . concat <$> traverse member members)]
    FunctionDefn{}              -> []
    _                           -> concatMap aggregatesOf (toList node)
  where
    member (Fix m) = case m of
        MemberDecl (Fix (VarDecl ty _ dims)) Nothing -> Just [(ty, dims)]
        MemberDecl _ (Just _)                        -> Nothing
        Commented _ d                                -> member d
        Comment{}                                    -> Just []
        CommentSection _ ds _                        -> concat <$> traverse member ds
        Group ds                                     -> concat <$> traverse member ds
        PreprocIfdef{}                               -> Nothing
        PreprocIfndef{}                              -> Nothing
        PreprocIf{}                                  -> Nothing
        PreprocElif{}                                -> Nothing
        PreprocElse{}                                -> Nothing
        _                                            -> concat <$> traverse member (toList m)

-- | Extract typedefs other than same-named struct/union typedefs
-- (e.g. @typedef struct Foo Foo@).
aliasesOf :: C.Node (Lexeme Text) -> [(Text, (C.Node (Lexeme Text), [C.Node (Lexeme Text)]))]
aliasesOf (Fix node) = case node of
    Typedef (Fix (Struct (L _ _ s) _)) (L _ _ name) _ | s == name -> []
    Typedef (Fix (Union (L _ _ s) _)) (L _ _ name) _ | s == name  -> []
    Typedef (Fix (Struct (L p c s) _)) name dims -> [(lexemeText name, (Fix (TyStruct (L p c s)), dims))]
    Typedef (Fix (Union (L p c s) _)) name dims -> [(lexemeText name, (Fix (TyUnion (L p c s)), dims))]
    Typedef ty (L _ _ name) [] | typeOfDecl ty == CType name 0 [] -> []
    Typedef ty (L _ _ name) dims -> [(name, (ty, dims))]
    FunctionDefn{} -> []
    _ -> concatMap aliasesOf (toList node)
  where
    lexemeText (L _ _ t) = t

-- | Byte size range of a type with array dimensions, given lookups for
-- dimension expressions and named type sizes.
typeSize :: (C.Node (Lexeme Text) -> Range) -> (Text -> Range) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Range
typeSize dimRange namedSize ty dims =
    let ct = typeOfDecl ty
        element = if ctPointers ct > 0 then pointerSize else namedSize (ctName ct)
    in List.foldl' (rangeArith C.BopMul) element (map (dimOf dimRange) dims)

dimOf :: (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
dimOf dimRange (Fix (DeclSpecArray _ (Just e))) = dimRange e
dimOf _ _                                       = unknownRange

-- | Evaluate the range of a constant expression using lookups for named
-- constants and their types, integer types, named type sizes, and
-- @sizeof(expr)@.
constRange :: (Text -> Range) -> (Text -> Maybe IntType) -> (CType -> Maybe IntType) -> (Text -> Range) -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
constRange lookupConst constType integer namedSize sizeofExpr = go
  where
    go e0@(Fix node) = case node of
        LiteralExpr C.Int (L _ _ t)     -> maybe unknownRange exactly (parseIntLiteral t)
        LiteralExpr C.ConstId (L _ _ t) -> lookupConst t
        VarExpr (L _ _ t)               -> lookupConst t
        ParenExpr e                     -> go e
        CastExpr ty e                   -> castTo (typeOfDecl ty) (go e)
        SizeofType ty                   -> typeSize go namedSize ty []
        SizeofExpr e                    -> sizeofExpr e
        UnaryExpr C.UopMinus e          -> let t = typeOf e0 in wrapped t (rangeArith C.BopMinus (exactly 0) (wrapped t (go e)))
        BinaryExpr a op b
            -- The count of a shift keeps its own type.
            | op `elem` [C.BopLsh, C.BopRsh] -> let t = typeOf e0 in wrapped t (rangeArith op (wrapped t (go a)) (go b))
            | otherwise                 -> let t = typeOf e0 in wrapped t (rangeArith op (wrapped t (go a)) (wrapped t (go b)))
        _                               -> unknownRange
    typeOf = arithType $ \case
        Fix (LiteralExpr C.ConstId (L _ _ t)) -> constType t
        Fix (VarExpr (L _ _ t))               -> constType t
        Fix (CastExpr ty _)                   -> integer (typeOfDecl ty)
        _                                     -> Nothing
    -- Unsigned arithmetic wraps around. We don't know the size of every type
    -- on every platform, so a size without a known limit stays as it is.
    wrapped t r
        | isNothing (rLow r) || isNothing (rHigh r) = r
        | Just it <- t = convertedTo it r
        | r `within` arithmeticHolds = r
        | otherwise = unknownRange
    -- A cast can cut off the high bits, and a floating-point value isn't an
    -- integer: @(double)7 / 2@ is 3.5.
    castTo ct r
        | ctPointers ct > 0 = r
        | otherwise = maybe unknownRange (`convertedTo` r) (integer ct)
    convertedTo it r
        | r `within` itHolds it = r
        | itHolds it == Range (Just 0) (Just 1) = Range (Just (if maybe False (> 0) (rLow r) || maybe False (< 0) (rHigh r) then 1 else 0)) (Just 1)
        | Range (Just x) (Just y) <- r, x == y
        , not (itMayBeSigned it), itHolds it == itCanHold it, Just most <- rHigh (itHolds it) = exactly (x `mod` (most + 1))
        | otherwise = itCanHold it

-- | Byte size ranges of builtin C types (ranges where platform-dependent).
builtinSize :: Text -> Maybe Range
builtinSize = \case
    "float"  -> Just (exactly 4)
    "double" -> Just (exactly 8)
    name     -> itBytes <$> Map.lookup name intTypes

pointerSize :: Range
pointerSize = Range (Just 4) (Just 8)

-- | Struct alignment range of a builtin type: equal to its size, except 8-byte
-- types have alignment 4 on 32-bit x86 (yielding @[4, 8]@).
builtinAlign :: Text -> Range
builtinAlign name = case builtinSize name of
    Just (Range (Just 8) (Just 8)) -> Range (Just 4) (Just 8)
    Just r                         -> r
    Nothing                        -> unknownRange

-- | Resolve a 'CType' through typedefs to its 'IntType' (including enums), if
-- it is a non-pointer, non-array integer type.
integerType :: Env -> CType -> Maybe IntType
integerType env ct
    | ctPointers ct /= 0 || not (null (ctDims ct)) = Nothing
    | otherwise =
        let t = resolveType env ct
            named name = Map.lookup name intTypes <|> Map.lookup name (envEnums env)
        in if ctPointers t == 0 && null (ctDims t)
           then case Map.lookup (ctName t) intTypes of
               Just it -> Just it
               Nothing -> case T.breakOn ":" (ctName t) of
                   (name, "")    -> Map.lookup name (envEnums env)
                   (name, width) -> bitField <$> parseIntLiteral (T.drop 1 width) <*> named name
           else Nothing

-- | Model an enum as a portable 'IntType' from its enumerator values: @int@ if
-- any enumerator is negative, otherwise unsigned on GCC/Clang and signed @int@
-- on MSVC (guaranteed @[0, INT_MAX]@, possibly @[INT_MIN, UINT_MAX]@).
enumType :: [Integer] -> IntType
enumType values
    | all (>= 0) values = intType { itSigned = False, itMayBeSigned = False, itHolds = Range (Just 0) (rHigh (itHolds intType)), itCanHold = eitherHolds }
    | otherwise = intType { itCanHold = eitherHolds }
  where
    eitherHolds = Range (rLow (itHolds intType)) (rHigh (itHolds (intTypes Map.! "unsigned int")))

isIntegerType :: Env -> CType -> Bool
isIntegerType env = isJust . integerType env

floatTypes :: [Text]
floatTypes = ["float", "double", "long double"]

isFloatType :: Env -> CType -> Bool
isFloatType env ct =
    let t = resolveType env ct
    in ctPointers t == 0 && null (ctDims t) && ctName t `elem` floatTypes

-- | Parse base type and pointer depth without qualifiers or array dimensions.
typeOfDecl :: C.Node (Lexeme Text) -> CType
typeOfDecl (Fix node) = case node of
    TyStd (L _ _ n)         -> CType n 0 []
    TyUserDefined (L _ _ n) -> CType n 0 []
    TyStruct (L _ _ n)      -> CType n 0 []
    TyUnion (L _ _ n)       -> CType n 0 []
    TyFunc (L _ _ n)        -> CType n 0 []
    TyPointer t             -> let ct = typeOfDecl t in ct { ctPointers = ctPointers ct + 1 }
    TyConst t               -> typeOfDecl t
    TyNonnull t             -> typeOfDecl t
    TyNullable t            -> typeOfDecl t
    TyOwner t               -> typeOfDecl t
    TyBitwise t             -> typeOfDecl t
    TyForce t               -> typeOfDecl t
    _                       -> unknownType

-- | Extract @(name, type)@ from a variable or parameter declaration, including
-- array dimensions.
declType :: Env -> C.Node (Lexeme Text) -> Maybe (Text, CType)
declType env = declTypeWith env (const unknownRange)

-- | Like 'declType', using @sizeofExpr@ to resolve @sizeof(expr)@ inside array
-- dimensions.
declTypeWith :: Env -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Maybe (Text, CType)
declTypeWith env sizeofExpr p = case unFix (unwrapParam p) of
    VarDecl ty (L _ _ name) dims -> Just (name, (typeOfDecl ty) { ctDims = map (dimOf (envConstRangeWith env sizeofExpr)) dims })
    _                            -> Nothing

-- | Evaluate the range of a constant expression in 'Env'.
envConstRange :: Env -> C.Node (Lexeme Text) -> Range
envConstRange env = envConstRangeWith env (const unknownRange)

envConstRangeWith :: Env -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
envConstRangeWith env = constRange (\n -> Map.findWithDefault unknownRange n (envConstants env)) (`Map.lookup` envConstTypes env) (integerType env) (envNamedSize env)

-- | Total byte size range of a 'CType' (element size multiplied by all array
-- dimensions).
typeBytes :: Env -> CType -> Range
typeBytes env t =
    let t' = resolveType env t
        element = if ctPointers t' > 0 then pointerSize else envNamedSize env (ctName t')
    in List.foldl' (rangeArith C.BopMul) element (ctDims t')

envNamedSize :: Env -> Text -> Range
envNamedSize env n =
    let base = fromMaybe (Map.findWithDefault unknownRange n (envTypeSizes env)) (builtinSize n)
    in case Map.lookup n Libraries.typeSizeAtMost of
        Just hi -> Range (Just (maybe 1 (max 1) (rLow base))) (Just (maybe hi (min hi) (rHigh base)))
        Nothing -> base

typedefsOf :: Env -> C.Node (Lexeme Text) -> [(Text, CType)]
typedefsOf env (Fix node) = case node of
    Typedef (Fix (Struct (L _ _ s) _)) (L _ _ name) _ -> [(name, CType s 0 []) | name /= s]
    Typedef (Fix (Union (L _ _ s) _)) (L _ _ name) _  -> [(name, CType s 0 []) | name /= s]
    Typedef ty (L _ _ name) dims ->
        let ct = typeOfDecl ty
            dims' = map (dimOf (envConstRange env)) dims
        in [(name, ct { ctDims = dims' }) | ctName ct /= name || ctPointers ct > 0 || not (null dims')]
    FunctionDefn{} -> []
    _ -> concatMap (typedefsOf env) (toList node)

-- | Transitively flatten typedef chains once so 'resolveType' needs at most
-- a single map lookup.
flattenTypedefs :: Map Text CType -> Map Text CType
flattenTypedefs raw = Map.mapMaybeWithKey resolveOne raw
  where
    resolveOne name t0 =
        let r = step (10 :: Int) t0
        in if ctName r == name && ctPointers r == 0 && null (ctDims r)
           then Nothing
           else Just r
    step 0 t = t
    step n t = case Map.lookup (ctName t) raw of
        Just u | ctName u /= ctName t || not (null (ctDims u)) ->
            if ctPointers t > 0 && not (null (ctDims u))
            then unknownType
            else step (n - 1) u { ctPointers = ctPointers u + ctPointers t, ctDims = ctDims t ++ ctDims u }
        _ -> t

-- | Get a type that covers two definitions of one name. Arrays can differ in
-- size.
eitherType :: CType -> CType -> CType
eitherType a b
    | ctName a == ctName b, ctPointers a == ctPointers b, length (ctDims a) == length (ctDims b) = a { ctDims = zipWith hull (ctDims a) (ctDims b) }
    | otherwise = unknownType

structsOf :: Env -> C.Node (Lexeme Text) -> [(Text, Map Text CType)]
structsOf env (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, Map.fromListWith eitherType (concatMap member members))]
    Union (L _ _ name) members  -> [(name, Map.fromListWith eitherType (concatMap member members))]
    FunctionDefn{}              -> []
    _                           -> concatMap (structsOf env) (toList node)
  where
    member (Fix m) = case m of
        MemberDecl d width -> maybe [] (pure . fmap (narrowedTo width)) (declType env d)
        Commented _ d      -> member d
        _                  -> concatMap member (toList m)
    -- A bit-field gets a type of its own, like @uint32_t:3@ ('integerType').
    narrowedTo (Just (L _ _ bits)) t | t' <- resolveType env t, ctPointers t' == 0, null (ctDims t') = t' { ctName = ctName t' <> ":" <> bits }
    narrowedTo _ t = t

-- | Struct fields declared inside @#ifdef@/@#ifndef@ blocks, paired with the
-- enclosing macro conditions @(macro, isDefined)@.
fieldBuildsOf :: C.Node (Lexeme Text) -> [((Text, Text), [(Text, Bool)])]
fieldBuildsOf (Fix node) = case node of
    Struct (L _ _ name) members -> [ ((name, f), build) | (f, build@(_ : _)) <- concatMap (member []) members ]
    FunctionDefn{}              -> []
    _                           -> concatMap fieldBuildsOf (toList node)
  where
    member build (Fix m) = case m of
        MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _ -> [(f, build)]
        PreprocIfdef (L _ _ x) thens e  -> concatMap (member ((x, True) : build)) thens ++ member ((x, False) : build) e
        PreprocIfndef (L _ _ x) thens e -> concatMap (member ((x, False) : build)) thens ++ member ((x, True) : build) e
        _                               -> concatMap (member build) (toList m)

-- | Field names in declaration order for structs whose members are all field
-- declarations (bit-fields and attached comments are ok; preprocessor branches
-- and standalone comments give 'Nothing').
fieldOrderOf :: C.Node (Lexeme Text) -> [(Text, Maybe [Text])]
fieldOrderOf (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, concat <$> traverse member members)]
    FunctionDefn{}              -> []
    _                           -> concatMap fieldOrderOf (toList node)
  where
    member (Fix m) = case m of
        MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _ -> Just [f]
        Commented _ d                              -> member d
        _                                          -> Nothing

-- | Infer buffer/length 'FieldPair's from struct initialisation: functions
-- assigning an allocated element buffer to @p->buf@ and the same count
-- variable to integer field @p->len@. Byte buffers allocated as
-- @count * p->stride@ record @stride@ as 'fpStride'. Like name-based pairs,
-- these are assumed on function entry and verified on exit.
madePairsOf :: Env -> C.Node (Lexeme Text) -> [(Text, [FieldPair])]
madePairsOf env node =
    [ (st, [FieldPair x l Nothing Nothing stride])
    | (stores, allocs) <- fieldAllocsOf env node
    , (st, p, x, count, stride) <- allocs
    , (p', l, Fix (VarExpr (L _ _ c))) <- stores
    , p' == p, c == count
    , maybe False (isIntegerType env) (Map.lookup st (envStructs env) >>= Map.lookup l)
    ]

-- | Groups of non-strided buffer fields on the same struct allocated using the
-- same count variable through the same pointer within a function.
allocatedTogetherOf :: Env -> C.Node (Lexeme Text) -> [(Text, [Text])]
allocatedTogetherOf env node =
    [ (st, nub xs)
    | (_, allocs) <- fieldAllocsOf env node
    , ((st, _, _), xs) <- Map.toList (Map.fromListWith (flip (++)) [ ((st, p, count), [x]) | (st, p, x, count, Nothing) <- allocs ])
    , length (nub xs) > 1
    ]

-- | Per function, collect direct pointer-field assignments @(ptr, field, rhs)@
-- and those assigning an element-counted allocation, yielding
-- @(struct, ptr, field, countVar, maybeStrideField)@.
fieldAllocsOf :: Env -> C.Node (Lexeme Text) -> [([(Text, Text, C.Node (Lexeme Text))], [(Text, Text, Text, Text, Maybe Text)])]
fieldAllocsOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body ->
        let types = typesIn env params body
            stmts = subnodes body
            -- Find locals assigned a counted allocation: @(countVar,
            -- elemTypePred, maybeStride)@.
            allocs = Map.fromList
                ([ (v, c) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just e)) <- stmts, Just c <- [allocated e] ]
                 ++ [ (v, c) | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq e) <- stmts, Just c <- [allocated e] ])
            stores = [ (p, f, rhs) | Fix (AssignExpr (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f))) C.AopEq rhs) <- stmts ]
        in [ ( stores
             , [ (st, p, x, count, stride)
               | (p, x, rhs) <- stores
               , Just (count, elemOk, each) <- [case unwrap rhs of
                                                  Fix (VarExpr (L _ _ v)) -> Map.lookup v allocs
                                                  e                       -> allocated e]
               , Just pt <- [resolveType env <$> Map.lookup p types]
               , ctPointers pt == 1
               , let st = ctName pt
               , Just fields <- [Map.lookup st (envStructs env)]
               , Just xt <- [resolveType env <$> Map.lookup x fields]
               , null (ctDims xt), ctPointers xt >= 1
               , elemOk (resolveType env xt { ctPointers = ctPointers xt - 1 })
               , stride <- case each of
                   Nothing -> [Nothing]
                   Just (q, f) -> [ Just f | q == p, Just it <- [Map.lookup f fields >>= integerType env], not (itSigned it) ]
               ] ) ]
    _ -> concatMap (fieldAllocsOf env) (toList node)
  where
    unwrap (Fix e) = case e of
        ParenExpr x  -> unwrap x
        CastExpr _ x -> unwrap x
        _            -> Fix e
    -- Match a counted allocation by variable: returns
    -- @(countVar, elemTypePred, maybeStride)@. A bare size variable is treated
    -- as a byte count; a product with @sizeof(T)@ or @q->stride@ checks the
    -- element type accordingly.
    allocated e = case unwrap e of
        Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) | Just positions <- Map.lookup f (envAllocSizes env) ->
            case [ a | k <- positions, Just a <- [lookup k (zip [1 ..] args)] ] of
                [a, b] -> counted a b <|> counted b a
                [a] | Fix (BinaryExpr x C.BopMul y) <- unwrap a -> counted x y <|> counted y x
                [a] | Fix (VarExpr (L _ _ c)) <- unwrap a -> Just (c, isByteType env, Nothing)
                _ -> Nothing
        _ -> Nothing
    counted n sz = case (unwrap n, unwrap sz) of
        (Fix (VarExpr (L _ _ c)), Fix (SizeofType t)) -> Just (c, (== resolveType env (typeOfDecl t)), Nothing)
        (Fix (VarExpr (L _ _ c)), Fix (PointerAccess (Fix (VarExpr (L _ _ q))) (L _ _ f))) -> Just (c, isByteType env, Just (q, f))
        _ -> Nothing

-- | Functions referenced solely as comparator arguments to @qsort@, mapped to
-- the minimum element byte size passed across all @qsort@ calls.
comparatorsOf :: Env -> [C.Node (Lexeme Text)] -> Map Text Integer
comparatorsOf env nodes
    | null calls = Map.empty
    | otherwise = Map.filterWithKey (\f _ -> Map.findWithDefault 0 f namedCounts == Map.findWithDefault 0 f uses) sizes
  where
    calls = [ (f, size) | Fix (FunctionCall (Fix (VarExpr (L _ _ "qsort"))) [_, _, size, cmp]) <- everything, Just f <- [nameOf cmp] ]
    uses = Map.fromListWith (+) [ (f, 1 :: Int) | (f, _) <- calls ]
    sizes = Map.mapMaybe id (Map.fromListWith (\a b -> min <$> a <*> b) [ (f, rLow (envConstRange env size)) | (f, size) <- calls ])
    cmpNames = Map.keysSet sizes
    namedCounts = Map.fromListWith (+) [ (g, 1 :: Int) | Fix (VarExpr (L _ _ g)) <- everything, Set.member g cmpNames ]
    everything = concatMap subnodes nodes
    nameOf (Fix e) = case e of
        VarExpr (L _ _ f)                                -> Just f
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ f))) -> Just f
        ParenExpr x                                      -> nameOf x
        _                                                -> Nothing

-- | Find calls like @f(&x->field)@ where @f@ only uses the parameter as @*p@.
-- Each store to @*p@ is then a store to one of the fields passed to @f@, and
-- nothing keeps the address.
outFieldsOf :: Env -> [C.Node (Lexeme Text)] -> Map (Text, Int) (Set.Set (Text, Text))
outFieldsOf env nodes = Map.fromListWith (<>)
    [ ((g, k), Set.singleton (ctName t', f))
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- defns
    , let types = typesIn env params body
    , Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- subnodes body
    , Map.notMember g types
    , (k, a) <- zip [0 ..] args
    , Set.member (g, k) onlyRead
    , Fix (UnaryExpr C.UopAddress x) <- [stripped a]
    , Just (b, f) <- [fieldAccess x]
    , Just t' <- [resolveType env <$> typeOfExpr env types b]
    ]
  where
    defns = concatMap functionDefns nodes
    fieldAccess (Fix x) = case x of
        PointerAccess b (L _ _ f) -> Just (b, f)
        MemberAccess b (L _ _ f)  -> Just (b, f)
        _                         -> Nothing
    -- A function can have several definitions (e.g. one per platform).
    onlyRead = Map.keysSet (Map.filter id (Map.fromListWith (&&)
        [ ((g, k), plain p body)
        | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ g) params)) body) <- defns
        , (k, param) <- zip [0 ..] params
        , Just (p, t) <- [declType env param]
        , let t' = resolveType env t
        , ctPointers t' == 2, null (ctDims t')
        ]))
    plain p body = p `notElem` [ v | Fix (VarDecl _ (L _ _ v) _) <- subnodes body ] && uses body
      where
        isP e = case stripped e of
            Fix (VarExpr (L _ _ v)) -> v == p
            _                       -> False
        isField e = case stripped e of
            Fix (UnaryExpr C.UopDeref x) -> isP x
            _                            -> False
        uses e@(Fix node) = case node of
            VarExpr{}                                  -> not (isP e)
            UnaryExpr C.UopDeref x | isP x             -> True
            UnaryExpr C.UopAddress x | isField x       -> False
            UnaryExpr C.UopIncr x | isField x          -> False
            UnaryExpr C.UopDecr x | isField x          -> False
            AssignExpr l o _ | isField l, o /= C.AopEq -> False
            _                                          -> all uses (toList node)

-- | Pointer fields @(struct, field)@ ('envOwnedFields') that are only ever
-- assigned freshly allocated memory, @nullptr@, @0@, or locals holding only
-- those, are similarly zero/null-initialised in struct initialisers, and never
-- have their address taken or get incremented/decremented. Raw byte copies
-- over an enclosing struct are assumed not to violate ownership.
ownedFieldsOf :: Env -> [C.Node (Lexeme Text)] -> Set.Set (Text, Text)
ownedFieldsOf env nodes =
    Set.fromList [ (st, f) | (st, fields) <- Map.toList (envStructs env), (f, t) <- Map.toList fields, isPointer t ]
        `Set.difference` Set.fromList (concatMap spoilt nodes ++ concatMap initialised (concatMap subnodes nodes))
  where
    isPointer t = let t' = resolveType env t in null (ctDims t') && ctPointers t' >= 1
    -- A function that stores to @*p@ stores to the fields it's given.
    outs = outFieldsOf env nodes
    spoilt (Fix node) = case node of
        FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body ->
            let types = typesIn env params body
                stmts = subnodes body
                -- Find single-declaration locals initialised or assigned only
                -- with fresh allocations, @nullptr@, or @0@, and stored into at
                -- most one place (never reused across fields or uninitialised).
                locals = Set.fromList [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just _)) <- stmts ]
                rhsCounts = Map.fromListWith (+)
                    [ (v, 1 :: Int)
                    | Fix (AssignExpr lhs _ rhs) <- stmts
                    , not (null (places lhs))
                    , Fix (VarExpr (L _ _ v)) <- [stripped rhs]
                    ]
                givenOnlyFresh = locals `Set.difference` Set.fromList (
                    [ v | Fix (AssignExpr lhs op rhs) <- stmts, Fix (VarExpr (L _ _ v)) <- [stripped lhs], op /= C.AopEq || not (fresh Set.empty rhs) ]
                    ++ [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- stmts, not (fresh Set.empty rhs) ]
                    ++ [ v | Fix (UnaryExpr o x) <- stmts, o `elem` [C.UopAddress, C.UopIncr, C.UopDecr], Fix (VarExpr (L _ _ v)) <- [stripped x] ]
                    ++ [ v | (v, c) <- Map.toList declCounts, c > 1 ]
                    ++ [ v | (v, c) <- Map.toList rhsCounts, c > 1 ])
                fieldOf b f arrow = do
                    t <- typeOfExpr env types b
                    let t' = resolveType env t
                    return (ctName (if arrow then t' { ctPointers = ctPointers t' - 1 } else t'), f)
                place (Fix x) = case x of
                    PointerAccess b (L _ _ f) -> fieldOf b f True
                    MemberAccess b (L _ _ f)  -> fieldOf b f False
                    ParenExpr y               -> place y
                    _                         -> Nothing
                places lhs = maybeToList (place lhs) ++ case stripped lhs of
                    Fix (UnaryExpr C.UopDeref x) | Fix (VarExpr (L _ _ p)) <- stripped x ->
                        [ field
                        | (k, param) <- zip [0 ..] params, getParamName param == Just p
                        , field <- Set.toList (Map.findWithDefault Set.empty (name, k) outs) ]
                    _ -> []
                -- The fields we give the address of to such a function.
                lent = [ x
                       | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) args) <- stmts
                       , (k, a) <- zip [0 ..] args, Map.member (g, k) outs
                       , Fix (UnaryExpr C.UopAddress x) <- [stripped a] ]
                changedVars = Set.fromList $
                    [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- stmts ]
                    ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- stmts, o `elem` [C.UopAddress, C.UopIncr, C.UopDecr] ]
                declCounts = Map.fromListWith (+) [ (v, 1 :: Int) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _) <- stmts ]
                initsOf = Map.fromListWith (++) [ (v, [rhs]) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- stmts ]
                inPlaceRealloc lhs rhs = case readPathOf (stripped lhs) of
                    Just p | all (`Set.notMember` changedVars) (pathVars p) ->
                        isReallocOf env p rhs || case unFix (stripped rhs) of
                            VarExpr (L _ _ v)
                                | Set.notMember v changedVars
                                , Map.lookup v declCounts == Just 1
                                , Just [ini] <- Map.lookup v initsOf
                                , isReallocOf env p ini ->
                                    length [ () | Fix (AssignExpr _ _ r) <- stmts, isVarNode v r ] == 1
                            _ -> False
                    _ -> False
                isVarNode v e = case unFix (stripped e) of
                    VarExpr (L _ _ w) -> w == v
                    _                 -> False
                shadowed = Map.keysSet declCounts <> Set.fromList (mapMaybe getParamName params)
                -- Destructive whole-struct moves: @lhs = rhs;@ (directly or as
                -- the sole body of a branchless @if@) immediately followed in
                -- the same block by zeroing @rhs@ (via zero assignment,
                -- @memset(..., 0, sizeof(T))@, @crypto_memzero@, or
                -- @sodium_memzero@).
                sameNode a b = C.removeSloc (stripped a) == C.removeSloc (stripped b)
                isAddrOf rhs arg = case unFix (stripped arg) of
                    UnaryExpr C.UopAddress x -> sameNode x rhs
                    _ -> case unFix (stripped rhs) of
                        UnaryExpr C.UopDeref p -> sameNode p arg
                        _                      -> False
                isSizeOf t' sz = case unFix (stripped sz) of
                    SizeofType ty -> resolveType env (typeOfDecl ty) == t'
                    SizeofExpr x  -> (resolveType env <$> typeOfExpr env types x) == Just t'
                    _             -> False
                zeroesStruct rhs t' (Fix (ExprStmt (Fix s))) = case s of
                    AssignExpr l C.AopEq r -> sameNode l rhs && isZeroValue env shadowed r
                    FunctionCall (Fix (VarExpr (L _ _ f))) [d, z, sz]
                        | Platform.writesOnlyZeros f [d, z, sz] -> isAddrOf rhs d && isSizeOf t' sz
                    FunctionCall (Fix (VarExpr (L _ _ f))) [d, sz]
                        | f == "crypto_memzero" || Platform.writesOnlyZeros f [d, sz] -> isAddrOf rhs d && isSizeOf t' sz
                    _ -> False
                zeroesStruct _ _ _ = False
                movedAssigns = Set.fromList
                    [ assign
                    | Fix (CompoundStmt ss) <- stmts
                    , (s1, s2) <- zip ss (drop 1 ss)
                    , assign@(Fix (AssignExpr lhs C.AopEq rhs)) <- case unFix s1 of
                        ExprStmt e@Fix{} -> [e]
                        IfStmt _ (Fix (CompoundStmt [Fix (ExprStmt e@Fix{})])) Nothing -> [e]
                        _ -> []
                    , changesNothing rhs
                    , Just lt <- [resolveType env <$> typeOfExpr env types lhs]
                    , Just rt <- [resolveType env <$> typeOfExpr env types rhs]
                    , lt == rt, ctPointers lt == 0, Map.member (ctName lt) (envStructs env)
                    , zeroesStruct rhs lt s2
                    ]
            in [ k | Fix (AssignExpr lhs op rhs) <- stmts, k <- places lhs, op /= C.AopEq || (not (fresh givenOnlyFresh rhs) && not (inPlaceRealloc lhs rhs)) ]
               ++ [ k | Fix (UnaryExpr o x) <- stmts, o `elem` [C.UopAddress, C.UopIncr, C.UopDecr], x `notElem` lent, Just k <- [place x] ]
               ++ [ (st, f)
                  | assign@(Fix (AssignExpr lhs op rhs)) <- stmts
                  , not (op == C.AopEq && isZeroValue env shadowed rhs)
                  , Set.notMember assign movedAssigns
                  , Just t <- [typeOfExpr env types lhs]
                  , let t' = resolveType env t
                  , ctPointers t' == 0, Map.member (ctName t') (envStructs env)
                  , st <- Set.toList (structsWithin env (Set.singleton (ctName t')))
                  , f <- maybe [] Map.keys (Map.lookup st (envStructs env))
                  ]
        FunctionDefn{} -> []
        _ -> concatMap spoilt (toList node)
    -- Return 'True' if @e@ is a fresh allocation, @nullptr@, @0@, or a
    -- variable in @vars@.
    fresh vars e@(Fix node)
        | isNullptr e = True
        | otherwise = case node of
            ParenExpr x                   -> fresh vars x
            CastExpr _ x                  -> fresh vars x
            FunctionCall{}                -> isFreshAlloc env e
            VarExpr (L _ _ v)             -> Set.member v vars
            LiteralExpr C.Int (L _ _ "0") -> True
            _                             -> False
    -- Find pointer fields initialised positionally with anything besides a new
    -- allocation, @nullptr@, or @0@ (including @const@ globals, struct arrays,
    -- compound literals, and structs with preprocessor-guarded layouts).
    initialised (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl ty _ dims)) (Just ini) ->
            initOf (resolveType env (typeOfDecl ty)) (not (null dims)) ini
        ConstDefn _ ty _ ini ->
            initOf (resolveType env (typeOfDecl ty)) False ini
        CompoundLiteral ty ini ->
            let t = resolveType env (typeOfDecl ty)
            in case unFix ini of
                InitialiserList{} -> initOf t False ini
                _                 -> initOf t False (Fix (InitialiserList [ini]))
        _ -> []
    initOf t isArr ini
        | zeroInitialiser ini = []
        | isArr || not (null (ctDims t)) = case unFix ini of
            InitialiserList es -> concatMap (initOf t { ctDims = drop 1 (ctDims t) } False) es
            _                  -> allFields (ctName t)
        | ctPointers t == 0, Map.member (ctName t) (envStructs env) = case unFix ini of
            InitialiserList es -> listed (ctName t) es
            _                  -> allFields (ctName t)
        | otherwise = []
    allFields root =
        [ (st, f)
        | st <- Set.toList (structsWithin env (Set.singleton root))
        , f <- maybe [] Map.keys (Map.lookup st (envStructs env))
        ]
    listed st es = case Map.lookup st (envFieldOrder env) of
        Nothing -> allFields st
        Just order -> concat
            [ case Map.lookup st (envStructs env) >>= Map.lookup f of
                Just ft -> let ft' = resolveType env ft in
                    if not (null (ctDims ft')) || (ctPointers ft' == 0 && Map.member (ctName ft') (envStructs env))
                    then initOf ft' False e
                    else if fresh Set.empty e then [] else [(st, f)]
                Nothing -> [(st, f)]
            | (f, e) <- zip order es ]

-- | Lower bound on a string literal's byte length (including the NUL
-- terminator): counts unescaped characters and treats escape sequences
-- (including hex, octal, and unicode escapes) as 0 bytes.
stringBytes :: Text -> Integer
stringBytes t = 1 + go (T.unpack (T.dropEnd 1 (T.drop 1 t)))
  where
    go ('\\' : 'x' : rest) = go (dropWhile isHexDigit rest)
    go ('\\' : 'u' : rest) = go (drop 4 rest)
    go ('\\' : 'U' : rest) = go (drop 8 rest)
    go ('\\' : c : rest) | isOctDigit c =
        let (ds, after) = span isOctDigit rest
        in go (drop 2 ds ++ after)
    go ('\\' : _ : rest) = go rest
    go (_ : rest)        = 1 + go rest
    go []                = 0

-- | Type map for all identifiers in scope in a function (locals shadow
-- parameters, which shadow globals).
typesIn :: Env -> [C.Node (Lexeme Text)] -> C.Node (Lexeme Text) -> Map Text CType
typesIn env params body =
    let own = Map.fromList (mapMaybe (declType env) params) <> envGlobals env
    in Map.fromList (localsOf env own body) <> own

-- | Per function, the set of @(struct, field)@ pairs modified through a
-- single-indirection pointer variable.
fieldStoresOf :: Env -> C.Node (Lexeme Text) -> [Set.Set (Text, Text)]
fieldStoresOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body ->
        let types = typesIn env params body
            changed (Fix e) = case e of
                AssignExpr lhs _ _                              -> Just lhs
                UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> Just x
                _                                               -> Nothing
        in [ Set.fromList
               [ (ctName pt, f)
               | Just (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f))) <- map changed (subnodes body)
               , Just pt <- [resolveType env <$> Map.lookup p types]
               , ctPointers pt == 1 ] ]
    _ -> concatMap (fieldStoresOf env) (toList node)

-- | Find the @(struct, field)@ pairs that hold the first object of a linked
-- list. The program stores such a field in the pointer to the next object, as
-- in @item->next = list->items@. A count next to it isn't the length of an
-- array.
listHeadsOf :: Env -> C.Node (Lexeme Text) -> [(Text, Text)]
listHeadsOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body ->
        [ (st, x)
        | let types = typesIn env params body
              fieldAt p f = do
                  pt <- resolveType env <$> Map.lookup p types
                  ft <- Map.lookup (ctName pt) (envStructs env) >>= Map.lookup f
                  if ctPointers pt == 1 && null (ctDims pt) then Just (ctName pt, resolveType env ft) else Nothing
        , Fix (AssignExpr (Fix (PointerAccess (Fix (VarExpr (L _ _ i))) (L _ _ next))) C.AopEq
                          (Fix (PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ x)))) <- subnodes body
        , Just (item, nextType) <- [fieldAt i next]
        , Just (st, headType) <- [fieldAt p x]
        , all (\t -> ctName t == item && ctPointers t == 1 && null (ctDims t)) [nextType, headType]
        ]
    _ -> concatMap (listHeadsOf env) (toList node)

-- | Name- and adjacency-based buffer/length 'FieldPair's for each struct:
-- pairs byte/integer buffers with @<name>_length@/@_len@/@_size@ (or an
-- adjacent bare @length@/@len@/@size@), and typed arrays with @num_<name>@ or
-- @<name>_count@ (plus library overrides in 'Libraries.fieldLengths'). If
-- @<name>_capacity@ exists, it becomes 'fpLength' and the length/count becomes
-- 'fpCount'.
pairsOf :: Env -> C.Node (Lexeme Text) -> [(Text, [FieldPair])]
pairsOf env (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, pairs name (concatMap member members))]
    FunctionDefn{}              -> []
    _                           -> concatMap (pairsOf env) (toList node)
  where
    member (Fix m) = case m of
        MemberDecl d _ -> maybe [] pure (declType env d)
        Commented _ d  -> member d
        _              -> concatMap member (toList m)
    pairs name fields =
        [ pr
        | (i, (x, ty)) <- indexed
        , isBufferType env ty || isCountedType env ty
        , let named = [ n | (n, t) <- fields, isIntegerType env t
                          , isBufferType env ty && n `elem` concatMap (\b -> map (b <>) ["_length", "_len", "_size"]) (x : bases x)
                            || isCountedType env ty && isCountOf x n
                            || (x, n) `elem` Map.findWithDefault [] name Libraries.fieldLengths ]
              -- Do not pair a bare length field sitting between two buffer
              -- fields.
              beside = [ n | isBufferType env ty, j <- [i - 1, i + 1], Just (n, t) <- [lookup j indexed]
                           , n `elem` ["length", "len", "size"], isIntegerType env t
                           , not (maybe False (isBufferType env . snd) (lookup (2 * j - i) indexed)) ]
              count = listToMaybe (named ++ beside)
        , pr <- case [ n | (n, t) <- fields, isIntegerType env t, n `elem` [x <> "_capacity", x <> "_cap"] ] of
            capacity : _ -> [FieldPair x capacity count Nothing Nothing]
            []           -> maybe [] (\l -> [FieldPair x l Nothing Nothing Nothing]) count
        ]
      where
        indexed = zip [0 :: Int ..] fields
        -- Also strip a @_data@ suffix so @x_data@ pairs with @x_length@.
        bases x = maybe [] pure (T.stripSuffix "_data" x)

globalsOf :: Env -> C.Node (Lexeme Text) -> [(Text, CType)]
globalsOf env (Fix node) = case node of
    VarDeclStmt d _               -> maybe [] pure (declType env d)
    ConstDefn _ ty (L _ _ name) _ -> [(name, typeOfDecl ty)]
    ConstDecl ty (L _ _ name)     -> [(name, typeOfDecl ty)]
    FunctionDefn{}                -> []
    Struct{}                      -> []
    Union{}                       -> []
    _                             -> concatMap (globalsOf env) (toList node)

-- | Non-@const@ global variables (Cimple represents every initialised global
-- as a 'ConstDefn', regardless of @const@ qualification).
mutableGlobalsOf :: C.Node (Lexeme Text) -> [Text]
mutableGlobalsOf (Fix node) = case node of
    ConstDefn _ ty (L _ _ name) _ | not (isConstType ty) -> [name]
    ConstDecl ty (L _ _ name) | not (isConstType ty) -> [name]
    VarDeclStmt (Fix (VarDecl ty (L _ _ name) _)) _ | not (isConstType ty) -> [name]
    FunctionDefn{} -> []
    _ -> concatMap mutableGlobalsOf (toList node)

-- | Return 'True' if the top-level declared type itself is @const@ (not just
-- its pointee).
isConstType :: C.Node (Lexeme Text) -> Bool
isConstType (Fix TyConst{}) = True
isConstType _               = False

-- | Extract signatures from function prototypes and function typedefs (when
-- @definitions@ is 'False') or from function definitions (when 'True').
signaturesOf :: Env -> Bool -> C.Node (Lexeme Text) -> [(Text, Signature)]
signaturesOf env definitions (Fix node) = case node of
    FunctionDecl _ proto | not definitions -> signature proto
    FunctionDefn _ proto _ | definitions   -> signature proto
    TypedefFunction proto | not definitions -> signature proto
    FunctionDecl{} -> []
    FunctionDefn{} -> []
    TypedefFunction{} -> []
    _ -> concatMap (signaturesOf env definitions) (toList node)
  where
    signature proto = case unFix proto of
        FunctionPrototype ret (L _ _ name) params -> [(name, Signature (typeOfDecl ret) (paramsOf env params))]
        Commented _ p -> signature p
        _ -> []

-- | Extract pure functions that return a single integer expression over their
-- parameters after optional side-effect-free @assert@ statements
-- ('envReturnsExpr'). Wraps the expression in a cast to the return type when
-- any parameter has a different resolved type.
returnsExprOf :: Env -> C.Node (Lexeme Text) -> [(Text, ([(Text, C.Node (Lexeme Text))], C.Node (Lexeme Text)))]
returnsExprOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype ret (L _ _ name) params)) (Fix (CompoundStmt stmts))
        | Fix (Return (Just e)) : asserts <- reverse stmts
        , all isAssert asserts
        , Just ps <- traverse param params
        , not (null ps)
        , Just retIt <- integerType env (typeOfDecl ret)
        , changesNothing e
        , and [ v `elem` map fst ps | Fix (VarExpr (L _ _ v)) <- subnodes e ] ->
            if itRank retIt >= itRank intType
               && all ((== resolveType env (typeOfDecl ret)) . resolveType env . typeOfDecl . snd) ps
               && noWidening retIt e
            then [(name, (ps, e))]
            else [(name, (ps, Fix (CastExpr ret (Fix (ParenExpr e)))))]
    FunctionDefn{} -> []
    _ -> concatMap (returnsExprOf env) (toList node)
  where
    param p = case unFix (unwrapParam p) of
        VarDecl ty (L _ _ name) [] -> Just (name, ty)
        _                          -> Nothing
    isAssert (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [c])))) = changesNothing c
    isAssert _ = False
    noWidening retIt expr = all (sameWidth retIt) (subnodes expr)
    sameWidth retIt (Fix x) = case x of
        CastExpr{}             -> False
        SizeofType{}           -> False
        SizeofExpr{}           -> False
        LiteralExpr C.Int (L _ _ t)     -> noWider (literalType t)
        LiteralExpr C.ConstId (L _ _ c) -> noWider (Map.lookup c (envConstTypes env))
        _                      -> True
      where noWider = maybe False (\lt -> itRank lt <= itRank retIt && itSigned lt == itSigned retIt)

-- | Apply library callback buffer-length annotations
-- ('Libraries.callbackLengths') to function typedefs and propagate them to any
-- function passed exclusively as a single callback type (without overwriting
-- existing 'paramLength' annotations).
callbacksSized :: [C.Node (Lexeme Text)] -> Map Text Signature -> Map Text Signature
callbacksSized nodes fns = Map.mapWithKey given typed
  where
    typed = Map.mapWithKey (\name sig -> maybe sig (withLengths sig) (Map.lookup name Libraries.callbackLengths)) fns
    withLengths sig ls = sig
        { sigParams = [ fmap (\p -> maybe p (\j -> p { paramLength = Just j }) (lookup i ls)) mp | (i, mp) <- zip [0 ..] (sigParams sig) ] }
    givenAs = Map.fromListWith (++)
        [ (g, [ctName (paramType p)])
        | Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- concatMap subnodes nodes
        , Just sig <- [Map.lookup f typed]
        , (Just p, arg) <- zip (sigParams sig) args
        , ctPointers (paramType p) == 1
        , Map.member (ctName (paramType p)) typed
        , Just g <- [nameOf arg]
        ]
    given name sig = case nub (Map.findWithDefault [] name givenAs) of
        [t] | Just tsig <- Map.lookup t typed, length (sigParams tsig) == length (sigParams sig) ->
            withLengths sig [ (i, j) | (i, Just tp, Just p) <- zip3 [0 :: Int ..] (sigParams tsig) (sigParams sig)
                                     , Just j <- [paramLength tp], isNothing (paramLength p) ]
        _ -> sig
    nameOf (Fix e) = case e of
        VarExpr (L _ _ f)                                -> Just f
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ f))) -> Just f
        ParenExpr x                                      -> nameOf x
        _                                                -> Nothing

-- | Extract leading @assert@ preconditions ('Precondition') from each function
-- that depend only on its parameters and constants, before any statement that
-- may return or mutate the referenced values. An @assert@ inside a leading
-- @if@ on parameters records that condition in 'pcGuards'. Checked at internal
-- call sites and assumed for external callers.
preconditionsOf :: [C.Node (Lexeme Text)] -> Map Text [Precondition]
preconditionsOf nodes = Map.fromListWith (++)
    [ (name, pcs)
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) (Fix (CompoundStmt body))) <- concatMap functionDefns nodes
    , let ps = mapMaybe getParamName params
          bodyNodes = concatMap subnodes body
          changed = Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- bodyNodes, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]
              <> Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- bodyNodes ]
          pcs = leading ps changed [] Set.empty True body
    , not (null pcs)
    ]
  where
    -- Walk leading statements; @clean@ is 'True' while no prior statement has
    -- had side effects (allowing pointer/field reads in @assert@s).
    leading _ _ _ _ _ [] = []
    leading ps changed guards locals clean (s@(Fix node) : rest) = case node of
        ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [c])) ->
            [ Precondition ps guards c | stable c ] ++ next clean
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) e ->
            leading ps changed guards (Set.insert v locals) (clean && all changesNothing e) rest
        IfStmt c (Fix (CompoundStmt t)) Nothing | stable c ->
            leading ps changed (guards ++ [c]) locals clean t ++ (if exits s then [] else next False)
        _ | exits s   -> []
          | otherwise -> next False
      where
        next clean' = leading ps changed guards locals clean' rest
        stable c = changesNothing c
            && and [ v `elem` ps && not (Set.member v locals) | Fix (VarExpr (L _ _ v)) <- subnodes c ]
            && (clean || not (readsThrough c) && not (any (`Set.member` changed) [ v | Fix (VarExpr (L _ _ v)) <- subnodes c ]))
    readsThrough c = not (null [ () | Fix n <- subnodes c, case n of
                                          PointerAccess{}        -> True
                                          MemberAccess{}         -> True
                                          ArrayAccess{}          -> True
                                          UnaryExpr C.UopDeref _ -> True
                                          _                      -> False ])
    exits s = not (null [ () | Fix n <- subnodes s, case n of
                                   Return{} -> True
                                   Break    -> True
                                   Continue -> True
                                   Goto{}   -> True
                                   _        -> False ])

-- | Return 'True' if an expression has no side effects (no calls, assignments,
-- increments, or decrements).
changesNothing :: C.Node (Lexeme Text) -> Bool
changesNothing = go
  where
    go (Fix n) = case n of
        FunctionCall{}                                  -> False
        AssignExpr{}                                    -> False
        UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> False
        _                                               -> all go n

-- | The digits that we number the names of variables with where another one has
-- the same name ('Language.Hic.Refined.Desugar.distinctLocals'). They can't be
-- in a name in C, but count as letters where we split a path into names.
subscripts :: [Char]
subscripts = ['₀' .. '₉']

-- | Get the name of a variable as it's written in the program.
writtenName :: Text -> Text
writtenName = T.filter (`notElem` subscripts)

paramsOf :: Env -> [C.Node (Lexeme Text)] -> [Maybe Param]
paramsOf env params =
    let declared = [ ((writtenName x, ty), nonnull p) | p <- params, Just (x, ty) <- [declType env p] ]
        named = map fst declared
        lengths = map Just (drop 1 named) ++ [Nothing]
    in [ Just (Param ty ((i + 1 <$ lengthParam name ty next) <|> countParam named name ty <|> mostParam named name ty) (i + 1 <$ outLengthParam ty next) nn)
       | (i, ((name, ty), nn), next) <- zip3 [0 ..] declared lengths ]
       ++ [ Nothing | any isEllipsis params ]
  where
    nonnull (Fix p) = case p of
        NonNullParam _                                    -> True
        NullableParam _                                   -> False
        Commented _ d                                     -> nonnull d
        VarDecl _ _ (Fix (DeclSpecArray C.Nonnull _) : _) -> True
        VarDecl _ _ (_ : _)                               -> False
        VarDecl ty _ []                                   -> nonnullType ty
        _                                                 -> False
    nonnullType (Fix t) = case t of
        TyNonnull _ -> True
        TyConst x   -> nonnullType x
        TyOwner x   -> nonnullType x
        TyForce x   -> nonnullType x
        TyBitwise x -> nonnullType x
        _           -> False
    isEllipsis (Fix Ellipsis) = True
    isEllipsis _              = False
    -- Fixed-size arrays already carry their length; pointers named @*_ptr@ are
    -- single-value out-parameters rather than buffers.
    lengthParam _ ty _ | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
    lengthParam name ty next = case next of
        Just (n, nty)
            | isBufferType env ty && not ("_ptr" `T.isSuffixOf` name) && not (isContextParam name ty)
            , isIntegerType env nty && isLengthName n -> Just ()
            | isCountedType env ty, isIntegerType env nty, isCountOf name n -> Just ()
        _ -> Nothing
    -- Treat opaque @void *@ context parameters (@self@, @user_data@, etc.) as
    -- non-buffers even if followed by a size parameter.
    isContextParam name ty =
        null (ctDims ty) && ctPointers ty == 1
        && resolveType env (deref ty) == CType "void" 0 []
        && name `elem` ["self", "obj", "object", "user_data", "userdata"]
    -- Buffer out-parameter (@T **@) followed by a length out-parameter
    -- (@size_t *@).
    outLengthParam ty next = case next of
        Just (n, nty)
            | ctPointers ty > 1 && null (ctDims ty) && isBufferType env (deref ty)
            , ctPointers nty > 0 && null (ctDims nty) && isIntegerType env (deref nty)
            , isLengthName (fromMaybe n (T.stripSuffix "_ptr" n)) -> Just ()
        _ -> Nothing
    deref t = t { ctPointers = ctPointers t - 1 }
    isLengthName n = n `elem` ["length", "len", "size"] || any (`T.isSuffixOf` n) ["_length", "_len", "_size"]
    -- Element count parameter (@num_<name>@ or @<name>_count@) anywhere in the
    -- parameter list.
    countParam named name ty
        | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
        | isCountedType env ty = listToMaybe
            [ j | (j, (n, nty)) <- zip [0 ..] named, isCountOf name n, isIntegerType env nty ]
        | otherwise = Nothing
    -- Maximum capacity parameter (@max_<name>@ or @max_num_<name>@) anywhere
    -- in the parameter list.
    mostParam named name ty
        | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
        | isCountedType env ty = listToMaybe
            [ j | (j, (n, nty)) <- zip [0 ..] named, n `elem` ["max_" <> name, "max_num_" <> name], isIntegerType env nty ]
        | otherwise = Nothing

-- | Return 'True' for arrays and non-@void@ pointers, because counts measure
-- elements rather than raw bytes.
isCountedType :: Env -> CType -> Bool
isCountedType env ty = case ctDims ty of
    _ : _ -> True
    []    -> ctPointers ty > 0 && resolveType env ty { ctPointers = ctPointers ty - 1 } /= CType "void" 0 []

-- | Return 'True' if @n@ is an element-count name for @x@ (@num_x@ or
-- @x_count@).
isCountOf :: Text -> Text -> Bool
isCountOf x n = n == "num_" <> x || n == x <> "_count"

-- | Return 'True' for integer arrays, integer pointers, or @void *@ buffers.
-- Struct pointers do not pair with bare byte sizes.
isBufferType :: Env -> CType -> Bool
isBufferType env ty = case ctDims ty of
    _ : ds -> isIntegerType env ty { ctDims = ds }
    []     -> ctPointers ty > 0 && (isIntegerType env pointee || pointee == CType "void" 0 [])
  where
    pointee = resolveType env ty { ctPointers = ctPointers ty - 1 }

-- | Return 'True' for @void@ and 1-byte integer types (measured in bytes).
isByteType :: Env -> CType -> Bool
isByteType env t =
    let t' = resolveType env t
    in ctPointers t' == 0 && null (ctDims t') && (ctName t' == "void" || maybe False ((== exactly 1) . itBytes) (integerType env t'))

-- | Builtin signatures for standard memory functions (pairing buffers with
-- their byte-length parameter), libsodium functions with fixed sizes, libopus
-- functions with a packet, and standard/Win32 allocators.
builtinFunctions :: Map Text Signature
builtinFunctions = Map.fromList
    [ ("memcpy", Signature voidPtr [buffer 2, buffer 2, size])
    , ("memmove", Signature voidPtr [buffer 2, buffer 2, size])
    , ("memcmp", Signature (CType "int" 0 []) [buffer 2, buffer 2, size])
    , ("memset", Signature voidPtr [buffer 2, Just (Param (CType "int" 0 []) Nothing Nothing False), size])
    , ("memchr", Signature voidPtr [buffer 2, Just (Param (CType "int" 0 []) Nothing Nothing False), size])
    , ("snprintf", Signature (CType "int" 0 []) [charBuf 1, size, constCharPtr, Nothing])
    , ("vsnprintf", Signature (CType "int" 0 []) [charBuf 1, size, constCharPtr, Just (Param (CType "va_list" 0 []) Nothing Nothing False)])
    , ("sodium_memzero", Signature (CType "void" 0 []) [buffer 1, size])
    , ("crypto_hash_sha256", Signature (CType "int" 0 []) [bytes 32, buffer 2, length64])
    , ("crypto_hash_sha512", Signature (CType "int" 0 []) [bytes 64, buffer 2, length64])
    , ("crypto_auth", Signature (CType "int" 0 []) [bytes 32, buffer 2, length64, bytes 32])
    , ("crypto_auth_verify", Signature (CType "int" 0 []) [bytes 32, buffer 2, length64, bytes 32])
    , ("crypto_box_beforenm", Signature (CType "int" 0 []) [bytes 32, bytes 32, bytes 32])
    , ("crypto_scalarmult_curve25519_base", Signature (CType "int" 0 []) [bytes 32, bytes 32])
    , ("crypto_sign_detached", Signature (CType "int" 0 []) [bytes 64, Nothing, buffer 3, length64, bytes 64])
    , ("crypto_sign_verify_detached", Signature (CType "int" 0 []) [bytes 64, buffer 2, length64, bytes 32])
    , ("crypto_sign_seed_keypair", Signature (CType "int" 0 []) [bytes 32, bytes 64, bytes 32])
    , ("crypto_sign_ed25519_pk_to_curve25519", Signature (CType "int" 0 []) [bytes 32, bytes 32])
    , ("crypto_sign_ed25519_sk_to_curve25519", Signature (CType "int" 0 []) [bytes 32, bytes 64])
    , ("crypto_sign_ed25519_sk_to_seed", Signature (CType "int" 0 []) [bytes 32, bytes 64])
    , ("crypto_verify_64", Signature (CType "int" 0 []) [bytes 64, bytes 64])
    , ("randombytes", Signature (CType "void" 0 []) [buffer 1, length64])
    , ("vpx_codec_decode", Signature (CType "int" 0 []) [Nothing, buffer 2, uint32, Nothing, Nothing])
    , ("opus_packet_get_nb_channels", Signature (CType "int" 0 []) [bytes 1])
    , ("opus_decode", Signature (CType "int" 0 []) [Nothing, buffer 2, int32, samples, int, int])
    , ("opus_encode", Signature (CType "int" 0 []) [Nothing, samples, int, buffer 4, int32])
    , ("opus_decoder_create", Signature (CType "OpusDecoder" 1 []) [int32, int])
    , ("opus_encoder_create", Signature (CType "OpusEncoder" 1 []) [int32, int, int])
    , ("malloc", Signature voidPtr [size])
    , ("calloc", Signature voidPtr [size, size])
    , ("realloc", Signature voidPtr [Just (Param voidPtr Nothing Nothing False), size])
    , ("HeapAlloc", Signature voidPtr [Just (Param voidPtr Nothing Nothing False), Just (Param (CType "uint32_t" 0 []) Nothing Nothing False), size])
    ]
  where
    voidPtr = CType "void" 1 []
    charPtr = CType "char" 1 []
    buffer len = Just (Param voidPtr (Just len) Nothing False)
    charBuf len = Just (Param charPtr (Just len) Nothing False)
    constCharPtr = Just (Param charPtr Nothing Nothing False)
    size = Just (Param (CType "size_t" 0 []) Nothing Nothing False)
    int32 = Just (Param (CType "int32_t" 0 []) Nothing Nothing False)
    uint32 = Just (Param (CType "unsigned int" 0 []) Nothing Nothing False)
    int = Just (Param (CType "int" 0 []) Nothing Nothing False)
    samples = Just (Param (CType "int16_t" 1 []) Nothing Nothing False)
    length64 = Just (Param (CType "uint64_t" 0 []) Nothing Nothing False)
    bytes n = Just (Param (CType "uint8_t" 0 [exactly n]) Nothing Nothing False)

builtinFreshAllocs :: Map Text [Int]
builtinFreshAllocs = Map.fromList [("malloc", [1]), ("calloc", [1, 2]), ("HeapAlloc", [3])]

builtinReallocs :: Map Text Int
builtinReallocs = Map.fromList [("realloc", 0), ("reallocarray", 0), ("memory_realloc_cb", 1)]

-- | Map standard and Win32 allocators to 1-based parameter positions that
-- multiply to the allocated byte size.
builtinAllocSizes :: Map Text [Int]
builtinAllocSizes = Map.insert "realloc" [2] builtinFreshAllocs

-- | Expand typedefs (pre-flattened in 'envTypedefs'), accumulating pointer
-- depth and array dimensions.
resolveType :: Env -> CType -> CType
resolveType env t
    | Map.null (envTypedefs env) = t
    | otherwise = case Map.lookup (ctName t) (envTypedefs env) of
        Just u
            | u == unknownType -> unknownType
            -- Fail closed on pointer-to-array typedefs (@typedef T Arr[N]; Arr *p@).
            | ctPointers t > 0 && not (null (ctDims u)) -> unknownType
            | otherwise -> u { ctPointers = ctPointers u + ctPointers t, ctDims = ctDims t ++ ctDims u }
        Nothing -> t

isPointerType :: CType -> Bool
isPointerType t = ctPointers t > 0 || not (null (ctDims t))

-- | Infer the resolved 'CType' of an expression given in-scope variable types.
typeOfExpr :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe CType
typeOfExpr env types = fmap (resolveType env) . go
  where
    go (Fix node) = case node of
        VarExpr (L _ _ v) -> Map.lookup v types
        ParenExpr e -> go e
        CastExpr ty _ -> Just (typeOfDecl ty)
        PointerAccess e (L _ _ f) -> go e >>= field f . deref . resolveType env
        MemberAccess e (L _ _ f) -> go e >>= field f . resolveType env
        ArrayAccess e _ -> index . resolveType env <$> go e
        UnaryExpr C.UopDeref e -> deref . resolveType env <$> go e
        UnaryExpr C.UopAddress e -> do
            t <- resolveType env <$> go e
            -- Fail closed on address-of-array (@&arr@ has type @T (*)[N]@).
            if not (null (ctDims t)) then Nothing else Just t { ctPointers = ctPointers t + 1 }
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> sigReturn <$> Map.lookup f (envFunctions env)
        -- Pointer subtraction yields @ptrdiff_t@.
        BinaryExpr a C.BopMinus b
            | Just t <- go a, isPointerType t, Just u <- go b, isPointerType u -> Just (CType "ptrdiff_t" 0 [])
        BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
            case (go a, go b) of
                (Just t, _) | isPointerType t -> Just (decay t)
                (_, Just t) | isPointerType t -> Just (decay t)
                (t, _)                        -> t
        TernaryExpr _ a b -> go a <|> go b
        LiteralExpr C.String _ -> Just (CType "char" 1 [])
        _ -> Nothing
    decay t = case ctDims t of
        (_:ds) -> t { ctPointers = ctPointers t + 1, ctDims = ds }
        []     -> t
    field f t = Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
    deref t = case ctDims t of
        (_:ds) -> t { ctDims = ds }
        []     -> t { ctPointers = max 0 (ctPointers t - 1) }
    index = deref

-- | Local variable declarations in a function body, allowing array dimensions
-- to reference @sizeof@ of earlier locals (e.g.
-- @uint8_t packet[1 + sizeof(plain)]@).
localsOf :: Env -> Map Text CType -> C.Node (Lexeme Text) -> [(Text, CType)]
localsOf env outer body = reverse (List.foldl' add [] bodyNodes)
  where
    bodyNodes = subnodes body
    -- Infer the outer dimension of unsized arrays from their initialiser list
    -- length.
    given = Map.fromList
        [ (name, length es)
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ name) (Fix (DeclSpecArray _ Nothing) : _))) (Just (Fix (InitialiserList es)))) <- bodyNodes
        ]
    add acc n@(Fix node) = case node of
        VarDecl{} | Just (name, t) <- declTypeWith env (sizeofIn acc) n ->
            let t' = case (Map.lookup name given, ctDims t) of
                    (Just k, _ : ds) -> t { ctDims = exactly (fromIntegral k) : ds }
                    _                -> t
            in (name, t') : acc
        VLA ty (L _ _ name) _ -> (name, (typeOfDecl ty) { ctDims = [unknownRange] }) : acc
        _ -> acc
    sizeofIn acc (Fix e) = case e of
        ParenExpr x -> sizeofIn acc x
        VarExpr (L _ _ v) | Just t <- lookup v acc <|> Map.lookup v outer -> typeBytes env t
        _ -> unknownRange

-- | Pre-order list of a node and all of its descendants.
subnodes :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
subnodes n = go n []
  where
    go x rest = x : foldr go rest (unFix x)

-- | All AST nodes outside 'FunctionDefn' bodies (top-level declarations and
-- initialisers).
topSubnodes :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
topSubnodes n = go n []
  where
    go x rest = case unFix x of
        FunctionDefn{} -> rest
        node           -> x : foldr go rest node

-- | All 'FunctionDefn' nodes in an AST without descending into function bodies.
functionDefns :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
functionDefns n = go n []
  where
    go x rest = case unFix x of
        FunctionDefn{} -> x : rest
        node           -> foldr go rest node

-- | All AST nodes outside 'FunctionDefn' bodies, including each 'FunctionDefn'
-- node and prototype (excluding body statements).
declSubnodes :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
declSubnodes n = go n []
  where
    go x rest = case unFix x of
        FunctionDefn _ proto _ -> x : go proto rest
        node                   -> x : foldr go rest node

-- | Struct fields referenced under one of the given unary operators across
-- function bodies (using each function's local type map) and top-level
-- declarations outside functions (using 'envGlobals').
unaryFields
    :: Env
    -> [C.UnaryOp]
    -> (Map Text CType -> C.Node (Lexeme Text) -> [(Text, Text)])
    -> [(Map Text CType, C.Node (Lexeme Text))]
    -> [C.Node (Lexeme Text)]
    -> Set.Set (Text, Text)
unaryFields env ops fieldIn fnBodies nodes = Set.fromList
    (concatMap (\(types, body) -> scan types (subnodes body)) fnBodies
     ++ scan (envGlobals env) (concatMap topSubnodes nodes))
  where
    scan types ns =
        [ field
        | Fix (UnaryExpr o x) <- ns
        , o `elem` ops
        , field <- fieldIn types x
        ]

-- | The given structs and everything embedded in them at any depth (directly
-- or in an array field). Overwriting one whole overwrites all of these.
structsWithin :: Env -> Set.Set Text -> Set.Set Text
structsWithin env = closeOver (\st -> Map.findWithDefault [] st byOuter)
  where
    byOuter = Map.fromListWith (++) [ (outer, [inner]) | (outer, inner) <- embedded env ]

-- | The given structs and every struct that embeds them at any depth (directly
-- or in an array field).
structsAround :: Env -> Set.Set Text -> Set.Set Text
structsAround env = closeOver (\st -> Map.findWithDefault [] st byInner)
  where
    byInner = Map.fromListWith (++) [ (inner, [outer]) | (outer, inner) <- embedded env ]

-- | List @(outer, inner)@ pairs where @outer@ embeds @inner@ in a field or
-- array field.
embedded :: Env -> [(Text, Text)]
embedded env =
    [ (outer, ctName u)
    | (outer, fields) <- Map.toList (envStructs env)
    , ft <- Map.elems fields
    , let u = resolveType env ft
    , ctPointers u == 0
    , Map.member (ctName u) (envStructs env)
    ]

-- | Repeatedly apply @next@ to all members until the set stops growing.
closeOver :: (Text -> [Text]) -> Set.Set Text -> Set.Set Text
closeOver next = go
  where
    go set =
        let set' = set <> Set.fromList (concatMap next (Set.toList set))
        in if set' == set then set else go set'

isNullptr :: C.Node (Lexeme Text) -> Bool
isNullptr (Fix node) = case node of
    LiteralExpr C.ConstId (L _ _ "nullptr") -> True
    ParenExpr e                             -> isNullptr e
    _                                       -> False

-- | Strip enclosing parentheses and type casts from an expression.
stripped :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
stripped e@(Fix node) = case node of
    ParenExpr x  -> stripped x
    CastExpr _ x -> stripped x
    _            -> e

-- | Root variable with storage referenced by the operand of @&@ (unwrapping
-- parentheses, direct member accesses, and indexing into non-pointer arrays).
-- Returns 'Nothing' when traversing a pointer dereference (@->@ or @*@) or
-- indexing through a pointer variable.
addressedRoot :: (Text -> Bool) -> C.Node (Lexeme Text) -> Maybe Text
addressedRoot isPtr (Fix node) = case node of
    VarExpr (L _ _ v) -> Just v
    ParenExpr x       -> addressedRoot isPtr x
    MemberAccess x _  -> addressedRoot isPtr x
    ArrayAccess x _   -> addressedRoot isPtr x >>= \v -> if isPtr v then Nothing else Just v
    _                 -> Nothing

-- | The variable that an lvalue is, or is a part of. This is 'Nothing' if the
-- lvalue is in memory that a pointer points to. Note that an array parameter is
-- a pointer.
partOfVar :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe Text
partOfVar env types (Fix node) = case node of
    VarExpr (L _ _ v)           -> Just v
    ParenExpr x                 -> partOfVar env types x
    MemberAccess x _            -> partOfVar env types x
    ArrayAccess x _ | isArray x -> partOfVar env types x
    _                           -> Nothing
  where
    isArray x = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types x)

-- | Drop the fields that would make a struct contain itself. This isn't valid C,
-- and following such a field would never end.
withoutSelves :: Env -> Map Text (Map Text CType) -> Map Text (Map Text CType)
withoutSelves env structs = Map.mapWithKey (\st -> Map.filter (not . Set.member st . reachable . inside)) structs
  where
    inside ty = let t = resolveType env ty in [ ctName t | ctPointers t == 0, Map.member (ctName t) structs ]
    reachable = go Set.empty
    go seen [] = seen
    go seen (s : rest)
        | Set.member s seen = go seen rest
        | otherwise = go (Set.insert s seen) (concatMap inside (maybe [] Map.elems (Map.lookup s structs)) ++ rest)

-- | Variables whose address escapes via @&v@, @&(v)@, @&s.f@, @&arr[i]@ (for
-- non-pointer @arr@), or array decay. Direct array indexing and @sizeof@ don't
-- count.
escapedVars :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Set.Set Text
escapedVars env types = go
  where
    isArr v = maybe False (not . null . ctDims . resolveType env) (Map.lookup v types)
    isPtr v = maybe False (\t -> let t' = resolveType env t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v types)
    isArrExpr e = maybe False (not . null . ctDims . resolveType env) (typeOfExpr env types e)
    go e@(Fix node) = case node of
        UnaryExpr C.UopAddress x -> maybe Set.empty Set.singleton (addressedRoot isPtr x) <> go x
        VarExpr (L _ _ v) | isArr v -> Set.singleton v
        ArrayAccess (Fix (VarExpr (L _ _ v))) i | isArr v -> go i
        ArrayAccess b i | isArrExpr b -> maybe (go b) (const Set.empty) (addressedRoot isPtr b) <> go i
        MemberAccess x _
            | isArrExpr e -> maybe (go x) Set.singleton (addressedRoot isPtr x)
            | otherwise   -> maybe (go x) (const Set.empty) (addressedRoot isPtr x)
        SizeofExpr{} -> Set.empty
        _ -> foldMap go node

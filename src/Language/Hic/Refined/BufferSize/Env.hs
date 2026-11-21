{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | What every function can see: constants, types, signatures and
-- globals.
module Language.Hic.Refined.BufferSize.Env
    ( CType (..)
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
    , zeroInitialiser
    , isNullptr
    , stripped
    ) where

import           Control.Applicative                      ((<|>))
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (nub)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Refined.BufferSize.Facts    (Lin)
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths    (Step)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries
import qualified Language.Hic.Refined.Inference.Platform  as Platform

-- | A place a function is given: a parameter, by position, or a place
-- fields and pointers lead to from one, and elements at parameters (an
-- index named @#k@).
data ParamPlace = ParamPlace Int [Step]
    deriving (Show, Eq, Ord)

-- | A C type as far as sizes go: the name it's built from, how many pointers
-- deep it is, and its array dimensions (outermost first).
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
      -- ^ The position of the integer parameter after it that says how long
      -- it is.
    , paramOutLength :: Maybe Int
      -- ^ For an out-parameter for a buffer, the position of the one after
      -- it for its length.
    , paramNonnull   :: Bool
      -- ^ Declared @_Nonnull@: the nullability check makes sure it isn't
      -- nullptr where the function is called.
    }

data Signature = Signature
    { sigReturn :: CType
    , sigParams :: [Maybe Param]
      -- ^ One per argument; 'Nothing' for @...@.
    }

-- | What every function can see: constants, types and signatures.
data Env = Env
    { envConstants    :: Map Text Range
    , envConstForms   :: Map Text (C.Node (Lexeme Text))
      -- ^ What each @#define@ whose value differs between platforms is
      -- defined as: a sum of the sizes in it.
    , envEnums        :: Map Text IntType
      -- ^ Enum types, by tag and typedef name, as the integer types they are.
    , envConstTypes   :: Map Text IntType
    , envTypeSizes    :: Map Text Range
      -- ^ Sizes of structs, unions and typedefs.
    , envStructs      :: Map Text (Map Text CType)
    , envFieldOrder   :: Map Text [Text]
      -- ^ The fields of each struct, in the order they're declared, where
      -- that's all its members are.
    , envTypedefs     :: Map Text CType
    , envFunctions    :: Map Text Signature
      -- ^ Functions, and function typedefs for calls through pointers.
    , envReturnsExpr  :: Map Text ([(Text, C.Node (Lexeme Text))], C.Node (Lexeme Text))
      -- ^ Functions that only return what an expression of their integer
      -- parameters (names and declared types) works out, all of the type
      -- they return, changing nothing: a call is that, given what it's
      -- given.
    , envGlobals      :: Map Text CType
    , envMutable      :: Set.Set Text
      -- ^ Global variables that aren't const.
    , envReturns      :: Map Text Integer
      -- ^ How many elements a function's result has at least.
    , envReturnsSized :: Map Text Lin
      -- ^ How many elements what a function returns that isn't nullptr has
      -- at least: a sum of its integer parameters (@#k@).
    , envReturnsInto  :: Map Text (Int, Lin)
      -- ^ A function returning what a pointer parameter (by position)
      -- points to, so many elements on (a sum of its integer parameters,
      -- @#k@), wherever it doesn't return nullptr.
    , envIntReturns   :: Map Text Range
      -- ^ Bounds of what a function returning an integer returns.
    , envAtMost       :: Map Text (Map Int Integer)
      -- ^ Integer parameters (by position) a function returning an integer
      -- returns at most so much more than, unless it returns less than 0.
    , envBelow        :: Map Text Int
      -- ^ A function returning an unsigned integer that returns less than a
      -- parameter (by position) where it's at least 1, else 0.
    , envAtMostUnless :: Map Text (Integer, Map Int Integer)
      -- ^ The same of a function returning an unsigned integer, unless it
      -- returns the most its type holds: what it returns for none.
    , envTrue         :: Map Text (Map Int Range)
      -- ^ What a function returning @bool@ has made sure of its integer
      -- parameters (by position) where it returns true.
    , envNonNull      :: Map Text (Map Int Range)
      -- ^ The same of a function returning a pointer, where it returns what
      -- isn't nullptr.
    , envMadeChanges  :: Map Text [(ParamPlace, Lin, Maybe Integer, Maybe Integer)]
      -- ^ How a function changes integer places fields and pointers lead to
      -- from its pointer parameters where it says it did what it was
      -- asked: what the new value less the old one, less a sum of its
      -- integer parameters (@#k@), is at least and at most.
    , envMadeSums     :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Sums of what a function is given, and of what fields and pointers
      -- lead to from it, known to be at least a bound where it says it did
      -- what it was asked: returns true, or 0.
    , envReturnsPlace :: Map Text ParamPlace
      -- ^ What a function returning a pointer returns the address of where
      -- it doesn't return nullptr.
    , envCallPlaces   :: Map Text [ParamPlace]
      -- ^ The lengths and counts of pairs a function names in what its
      -- parameters lead to: a call names them too, in what it's given, so
      -- what's known of the call may be about them.
    , envAtMostPlaces :: Map Text (Map ParamPlace Integer)
      -- ^ Integer places fields and pointers lead to from the pointer
      -- parameters of a function returning an integer, which it returns at
      -- most so much more than, whatever it returns.
    , envMadeSizes    :: Map Text (Map ParamPlace Lin)
      -- ^ Buffers fields and pointers lead to from the pointer parameters
      -- of a function, and how many elements it has made each have (a sum
      -- of its integer parameters, @#k@) where it says it did: returns
      -- true, or 0.
    , envCounted      :: Map Text [ParamPlace]
      -- ^ Buffers fields and pointers lead to from the pointer parameters
      -- of a function returning an integer that have at least as many
      -- elements as it returns, wherever it returns more than 0.
    , envKeptOnFail   :: Map Text [ParamPlace]
      -- ^ The pointers a function is given the addresses of (@T **@
      -- parameters) that it leaves as they were where it says it failed:
      -- returns false, or what isn't 0.
    , envRelations    :: Map Text [Lin]
      -- ^ Sums of a function's integer parameters (@#k@ for the one at k
      -- from 0) its callers must make at least 0.
    , envFailures     :: Map Text [Range]
      -- ^ What a function returns below 0, for one that otherwise returns a
      -- number of at least 0 converted to its type.
    , envAllocSizes   :: Map Text [Int]
      -- ^ Functions returning allocated memory (@GNU_ALLOC_SIZE@): the
      -- arguments (from 1) whose product is its size in bytes.
    , envZeroed       :: Set.Set Text
      -- ^ Functions that give back memory all zeros, where it isn't nullptr.
    , envZeroConsts   :: Set.Set Text
      -- ^ Constants that are all zeros, which structs are set to.
    , envComparators  :: Map Text Integer
      -- ^ Functions the program only gives @qsort@ to compare with: the
      -- least bytes each element they're given has.
    , envHeld         :: Set.Set (Text, Text)
      -- ^ A struct and a field name, where every field of that name
      -- holding the struct holds an array of its own: one in the holder,
      -- or memory only ever allocated for the field ('envOwnedFields').
      -- An element of one such array is in no other.
    , envParamStores  :: Map Text [(Text, Int, Int)]
      -- ^ The parameter stores of a function. Each has the field, the
      -- position of the pointer parameter and the position of the value.
      -- The function changes neither parameter.
    , envOwnedFields  :: Set.Set (Text, Text)
      -- ^ Pointer fields, by struct and name, that only ever have what's
      -- allocated for them, or nullptr: what they point to nothing else
      -- has, but where it's copied from them.
    , envRequires     :: Map Text (Map Int Range)
      -- ^ What a function needs of its integer parameters (by position),
      -- checked at every call.
    , envPointsAtMost :: Map Text (Map Int Integer)
      -- ^ The most what a function's pointers to integers (by position)
      -- may point to where it starts, checked at every call.
    , envFieldRanges  :: Map (Text, Text) Range
      -- ^ What an integer field (by struct and name) is ever given.
    , envFollowed     :: Set.Set Text
      -- ^ Structs made only where what's in them is followed until they're
      -- let go: their fields don't start as zeros, and are never anything
      -- but what 'envFieldRanges' says.
    , envFields       :: Map (Text, Text) Integer
      -- ^ How many elements a pointer field (struct, field) points to at
      -- least, from everything put in it.
    , envPairs        :: Map Text [FieldPair]
      -- ^ The buffer fields of each struct that have a length field.
    , envNeeds        :: Map Text (Map Int [Lin])
      -- ^ What a function needs of the buffers it's given (by position),
      -- from what it does with them: sums of its parameters (@#2@ for the
      -- third) each buffer has at least as many elements as.
    , envKeeps        :: Map Text (Set.Set Int)
      -- ^ For each function defined in the program, the pointer parameters
      -- (by position) it may keep past a call.
    , envClosed       :: Set.Set Text
      -- ^ Static functions every call to which is one the program makes in
      -- a function it defines, and function types every call through which
      -- is ('envThrough').
    , envThrough      :: Map Text [Text]
      -- ^ Function types every call through which the program makes, and
      -- the functions given as each, which are called only so or by their
      -- names: a call through one needs what each function needs, and
      -- gives each what it gives.
    , envUnreached    :: Set.Set Text
      -- ^ Those of them called, but where no call is reached.
    , envGiven        :: Map Text (Map Int Range)
      -- ^ What every call to one of those gives its integer parameters (by
      -- position).
    , envGivenSums    :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Sums of what every call to one of those gives it, known to be at
      -- least a bound.
    , envRegistered   :: Registered
      -- ^ Structs that hold a callback with values for it, and the functions
      -- that store them ('doc/project/callbacks.md').
    , envStored       :: Map (Text, Text) (Map (Maybe Text) (Map Text Range))
      -- ^ The values stored in each value field (by struct and name), per
      -- function stored as the callback, and ('Nothing') for any callback,
      -- by the place that stores them ('storeSite').
    , envStoredSums   :: Map Text (Map Text [(Map (Text, [Step]) Integer, Integer)])
      -- ^ Sums known where a callback is stored, per struct and place: of
      -- the value fields stored and of places in the object stored (a
      -- field and the steps from it), at least a bound.
    , envGrowing      :: Set.Set (Text, Text)
      -- ^ Integer fields that only grow, unless they wrap round: every
      -- store adds a constant of at least 0.
    , envCopies       :: Map Text [(Text, Text)]
      -- ^ Callbacks analysed as copies, one per place storing values with
      -- them: the key of each copy and the place ('planCopies').
    , envSlots        :: Map (Text, Maybe Text) Range
      -- ^ The slots of tables of each struct each function is stored at as
      -- a callback, and ('Nothing') any is.
    , envLeaves       :: Map Text (Map ParamPlace Range)
    , envConstStrings :: Map Text Integer
      -- ^ How many bytes each @#define@ of a string has at least.
    , envHeldPuts     :: Map Text (Map (Int, Text) [Int])
      -- ^ Of a function, for each parameter pointing to a struct and that
      -- struct's integer array field, the parameters whose numbers it may
      -- put in the array. A function given such a struct that isn't here
      -- may put anything there.
    , envHeldReturns  :: Map Text HeldReturn
    , envHeldIndexes  :: [HeldIndex]
    , envPreconditions :: Map Text [Precondition]
      -- ^ What a function leaves places fields and pointers lead to from
      -- its pointer parameters at, wherever it ends.
    , envLeavesSums   :: Map Text [(Map ParamPlace Integer, Integer)]
      -- ^ Sums of those places, and of the integer parameters it doesn't
      -- change, it leaves at least so much, wherever it ends.
    , envMadeStores   :: Map Text (Map Int Range)
      -- ^ What the integers a function's pointers it only stores to (by
      -- position) point to are where it says it did what it was asked.
    , envStores       :: Map Text (Map Int (Range, Map Int Integer))
      -- ^ What a function may store through a pointer to an integer (by
      -- position) it does nothing else with but read through and compare
      -- with nullptr: the bounds of the values, and how much more than
      -- each integer parameter (by position) they are at most. After a
      -- call, what's there is one of those, or what was there before.
    }

-- | A buffer field and the field saying how many elements it has room
-- for. That's its capacity if it has one, and then its count is at most
-- that.
data FieldPair = FieldPair
    { fpBuffer :: Text
    , fpLength :: Text
    , fpCount  :: Maybe Text
    , fpStride :: Maybe Text
      -- ^ The field saying how many bytes each element has, for bytes
      -- that are elements of a size only known when it runs.
    }

-- | Structs with a callback field where hic sees every store, with values
-- for the callback in other fields of the same object, and the functions
-- that store those from their parameters. Every call to these functions
-- shows the stored values ('doc/project/callbacks.md').
data Registered = Registered
    { rdStructs   :: Map Text (Set.Set Text)
      -- ^ The structs, with their callback fields.
    , rdRegisters :: Map Text [(Text, Int, Map Text Int, Maybe Int)]
      -- ^ Functions that store a callback in an object, by name. For each:
      -- the struct, the position of the parameter with the callback, the
      -- position of the parameter for each value field, and the position of
      -- the slot parameter for an element of a table.
    , rdAlone     :: Map Text [((Text, Text), Int)]
      -- ^ Value fields stored without a callback: for each function, the
      -- struct, the field and the position of the parameter.
    , rdNamed     :: Set.Set Text
      -- ^ Functions stored as a callback by name. Their objects may hold any
      -- values.
    , rdKept      :: Map Text (Set.Set Text)
      -- ^ Fields of each struct stored only next to a callback, from a
      -- parameter of the function storing both. A value stored with the
      -- callback stays about the object in such a field.
    }

noneRegistered :: Registered
noneRegistered = Registered Map.empty Map.empty Map.empty Set.empty Map.empty

-- | A function that returns a number an integer array field holds, of a
-- struct a parameter leads to, or one of some numbers below 0.
data HeldReturn = HeldReturn
    { hrParam  :: Int
    , hrFields :: [Text]
      -- ^ The fields from what the parameter points to to the struct.
    , hrArray  :: Text
    , hrNone   :: [Integer]
    }
    deriving (Show, Eq)

-- | A struct's field that holds numbers in an integer array field of its
-- own (a lookup table), which are indices into a buffer field of the same
-- struct ('FieldPair'). Found from how what it gives back is used.
data HeldIndex = HeldIndex
    { hiStruct :: Text
    , hiField  :: Text
    , hiArray  :: Text
    , hiBuffer :: Text
    , hiLength :: Text
    }
    deriving (Show, Eq)

-- | An assert at the start of a function, on its parameters, before
-- anything that could change them ('preconditionsOf').
data Precondition = Precondition
    { pcParams :: [Text]
    , pcGuards :: [C.Node (Lexeme Text)]
      -- ^ The conditions of the ifs the assert is in.
    , pcCond   :: C.Node (Lexeme Text)
    }
    deriving (Show, Eq)

data ConstDef
    = ConstExpr ConstKind (C.Node (Lexeme Text))
    | ConstAfter (Maybe Text)
      -- ^ An enumerator without a value: 1 more than the one before, or 0.

-- | Where a constant's type comes from.
data ConstKind
    = Defined
      -- ^ A @#define@: its value's type.
    | Declared (C.Node (Lexeme Text))
      -- ^ A @const@ with a type.
    | Enumerated

-- | What every function can see of the program's declarations, and of
-- the types the libraries it uses declare ('Libraries.libraryDecls'): the
-- program's own win.
collectEnv :: [C.Node (Lexeme Text)] -> Env
collectEnv program = collectEnvOf (program ++ filter fromLibrary Libraries.libraryDecls)
  where
    declared = Set.fromList (concatMap names (concatMap subnodes program))
    fromLibrary n = case unFix n of
        AggregateDecl{} -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        Struct{}        -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        Typedef{}       -> all (`Set.notMember` declared) (concatMap names (subnodes n))
        _               -> False
    names (Fix n) = case n of
        Struct (L _ _ s) _    -> [s]
        Typedef _ (L _ _ t) _ -> [t]
        _                     -> []

collectEnvOf :: [C.Node (Lexeme Text)] -> Env
collectEnvOf nodes =
    let defs = Map.fromListWith (\_ old -> old) (concatMap constDefs nodes)
        aggregates = Map.fromListWith (\_ old -> old) (concatMap aggregatesOf nodes)
        aliases = Map.fromListWith (\_ old -> old) (concatMap aliasesOf nodes)
        -- Constants and type sizes need each other (an array field's size, a
        -- sizeof in a #define), so they're worked out together, to a depth.
        constR :: Int -> Text -> Range
        constR d name
            | d <= 0 = unknownRange
            | otherwise = case Map.lookup name defs of
                Just (ConstExpr _ e)          -> constRange (constR (d - 1)) (sizeR (d - 1)) (const unknownRange) e
                Just (ConstAfter Nothing)     -> exactly 0
                Just (ConstAfter (Just prev)) -> rangeArith C.BopPlus (constR (d - 1) prev) (exactly 1)
                Nothing                       -> unknownRange
        sizeR :: Int -> Text -> Range
        sizeR d = fst . layoutR d
        -- A type's size and alignment, laid out as C does on every
        -- platform: with the least sizes and alignments, and with the most.
        layoutR :: Int -> Text -> (Range, Range)
        layoutR d name
            | d <= 0 = (unknownRange, unknownRange)
            | Just r <- builtinSize name = (r, builtinAlign name)
            | Just (isUnion, members) <- Map.lookup name aggregates =
                let fields = [ fieldLayout (d - 1) ty dims | (ty, dims) <- members ]
                    bound end = do
                        fs <- traverse (\(size, align) -> (,) <$> end size <*> end align) fields
                        let align = maximum (1 : map snd fs)
                            size = if isUnion then maximum (0 : map fst fs)
                                   else foldl' (\off (sz, al) -> roundUp off al + sz) 0 fs
                        return (roundUp size align, align)
                    low = fromMaybe (0, 1) (bound (\r -> Just (fromMaybe 0 (rLow r))))
                    high = bound rHigh
                in (Range (Just (fst low)) (fst <$> high), Range (Just (snd low)) (snd <$> high))
            | Just (ty, dims) <- Map.lookup name aliases = fieldLayout (d - 1) ty dims
            | otherwise = (unknownRange, unknownRange)
        fieldLayout d ty dims =
            let ct = typeOfDecl ty
                (size, align) = if ctPointers ct > 0 then (pointerSize, pointerSize) else layoutR d (ctName ct)
                counts = map (dimOf (constRange (constR d) (sizeR d) (const unknownRange))) dims
            in (foldl' (rangeArith C.BopMul) size counts, align)
        roundUp x a = if a <= 1 then x else ((x + a - 1) `div` a) * a
        depth = 20
        -- What the program defines, else the limits of <stdint.h>.
        consts = Map.filter (/= unknownRange) (Map.mapWithKey (\name _ -> constR depth name) defs)
            `Map.union` Map.map snd limits
        sizes = Map.filter (/= unknownRange) (Map.fromList [ (name, sizeR depth name) | name <- Map.keys aggregates ++ Map.keys aliases ])
        env0 = Env
            { envConstants = consts
            , envEnums = Map.fromList
                [ (name, enumType (mapMaybe (\(e, _) -> rLow (Map.findWithDefault unknownRange e consts)) members))
                | Fix (EnumDecl (L _ _ tag) ms (L _ _ tdef)) <- concatMap subnodes nodes
                , let members = concatMap enumeratorOf ms
                , name <- [tag, tdef] ]
            , envConstForms = Map.fromList
                [ (name, e)
                | (name, ConstExpr Defined e) <- Map.toList defs
                , Just (Range (Just lo) (Just hi)) <- [Map.lookup name consts]
                , lo /= hi
                ]
            , envConstTypes = Map.empty
            , envTypeSizes = sizes
            , envStructs = Map.empty
            , envFieldOrder = Map.empty
            , envTypedefs = Map.empty
            , envFunctions = Map.empty
            , envReturnsExpr = Map.empty
            , envGlobals = Map.empty
            , envMutable = Set.empty
            , envReturns = Map.empty
            , envIntReturns = Map.empty
            , envAtMost = Map.empty
            , envAtMostUnless = Map.empty
            , envBelow = Map.empty
            , envFailures = Map.empty
            , envRelations = Map.empty
            , envTrue = Map.empty
            , envNonNull = Map.empty
            , envMadeSums = Map.empty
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
            , envRequires = Map.empty
            , envZeroed = Set.empty
            , envZeroConsts = Set.empty
            , envHeld = Set.empty
            , envParamStores = Map.empty
            , envOwnedFields = Set.empty
            , envComparators = Map.empty
            , envPointsAtMost = Map.empty
            , envFieldRanges = Map.empty
            , envFollowed = Set.empty
            , envFields = Map.empty
            , envPairs = Map.empty
            , envKeeps = Map.empty
            , envNeeds = Map.empty
            , envClosed = Set.empty
            , envThrough = Map.empty
            , envUnreached = Set.empty
            , envGiven = Map.empty
            , envGivenSums = Map.empty
            , envRegistered = noneRegistered
            , envStored = Map.empty
            , envStoredSums = Map.empty
            , envGrowing = Set.empty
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
        typedefs = Map.fromList (concatMap (typedefsOf env0) nodes)
        env1 = env0 { envTypedefs = typedefs }
        -- A #define's type is its value's, which may use other constants.
        constT :: Int -> Text -> Maybe IntType
        constT d name
            | d <= 0 = Nothing
            | otherwise = case Map.lookup name defs of
                Just (ConstExpr Defined e)       -> arithType (constLeaf (d - 1)) e
                Just (ConstExpr (Declared ty) _) -> integerType env1 (typeOfDecl ty)
                Just (ConstExpr Enumerated _)    -> Just intType
                Just ConstAfter{}                -> Just intType
                Nothing                          -> Nothing
        constLeaf d (Fix n) = case n of
            LiteralExpr C.ConstId (L _ _ c) -> constT d c
            VarExpr (L _ _ c)               -> constT d c
            CastExpr ty _                   -> integerType env1 (typeOfDecl ty)
            _                               -> Nothing
        structs = Map.fromListWith (\_ old -> old) (concatMap (structsOf env1) nodes)
        protos = Map.fromListWith (\_ old -> old) (concatMap (signaturesOf env1 False) nodes)
        defns = Map.fromListWith (\_ old -> old) (concatMap (signaturesOf env1 True) nodes)
        globals = Map.fromList (concatMap (globalsOf env1) nodes)
        env2 = env1 { envStructs = structs, envGlobals = globals, envAllocSizes = allocSizes }
        named = Map.fromListWith (\_ old -> old) (concatMap (pairsOf env1) nodes)
        made = Map.fromListWith (++) (concatMap (madePairsOf env2) nodes)
        paired = Map.unionWith (++) (Map.mapWithKey (\st -> map (allocatedAs (Map.findWithDefault [] st made))) named)
            (Map.mapWithKey (\st -> madeToo (fieldStoresOf env2 =<< nodes) st (Map.findWithDefault [] st named)) made)
        -- A buffer allocated with as many elements as one field says, but
        -- named with another, holds as many as the other says.
        allocatedAs mades pr = case nub [ fpLength m | m <- mades, fpBuffer m == fpBuffer pr, isNothing (fpStride m) ] of
            [l] | l /= fpLength pr, isNothing (fpCount pr), isNothing (fpStride pr) -> pr { fpLength = l, fpCount = Just (fpLength pr) }
            _ -> pr
        together = Map.fromListWith (++) [ (st, [xs]) | (st, xs) <- concatMap (allocatedTogetherOf env2) nodes ]
        -- An array allocated with as many elements as one that's paired
        -- has as many as its length too.
        withSiblings st prs = prs ++
            [ FieldPair x l Nothing Nothing
            | (x, [l]) <- Map.toList (Map.fromListWith (\a b -> nub (a ++ b))
                [ (x, [fpLength pr])
                | xs <- Map.findWithDefault [] st together
                , pr <- prs, fpBuffer pr `elem` xs, isNothing (fpStride pr)
                , x <- xs, x `notElem` map fpBuffer prs ])
            , not (nulledApart x l)
            ]
    in env1
        { envConstTypes = Map.mapMaybe id (Map.mapWithKey (\name _ -> constT depth name) defs)
            `Map.union` Map.map fst limits
        , envStructs = structs
        , envFieldOrder = Map.fromListWith (\_ old -> old) (concatMap fieldOrderOf nodes)
        , envPairs = Map.mapWithKey (map . countOf env1 structs) (Map.mapWithKey withSiblings paired)
        , envFunctions = callbacksSized nodes (Map.mapWithKey unpairSizes (Map.unions [protos, defns, builtinFunctions]))
        , envReturnsExpr = Map.fromList (concatMap (returnsExprOf env1) nodes)
        , envGlobals = globals
        , envMutable = Set.fromList (concatMap mutableGlobalsOf nodes)
        , envAllocSizes = allocSizes
        , envZeroed = zeroedFunctions allocSizes nodes
        , envZeroConsts = Set.fromList (concatMap zeroConstsOf nodes)
        , envComparators = comparatorsOf env2 nodes
        , envPreconditions = preconditionsOf nodes
        , envOwnedFields = ownedFieldsOf env2 { envFieldOrder = Map.fromListWith (\_ old -> old) (concatMap fieldOrderOf nodes) } nodes
        , envConstStrings = Map.mapMaybe (\case
            ConstExpr Defined e -> constString env1 e
            _ -> Nothing) defs
        }
  where
    -- A string, also as a pointer to bytes.
    constString env (Fix e) = case e of
        ParenExpr x -> constString env x
        CastExpr ty x
            | let t = resolveType env (typeOfDecl ty), ctPointers t == 1, null (ctDims t), isByteType env t { ctPointers = 0 } -> constString env x
        LiteralExpr C.String (L _ _ t) -> Just (stringBytes t)
        _ -> Nothing
    allocSizes = Map.fromList (concatMap allocSizesOf nodes) `Map.union` builtinAllocSizes
    -- A buffer field paired by its names keeps that pair; one paired only
    -- by how it's made, with the same count everywhere it's made, and put
    -- in everywhere the count is.
    madeToo stores st named made =
        [ FieldPair x l Nothing stride
        | x <- nub (map fpBuffer made)
        , x `notElem` map fpBuffer named
        , [(l, stride)] <- [nub [ (fpLength pr, fpStride pr) | pr <- made, fpBuffer pr == x ]]
        , and [ Set.member (st, x) fs | fs <- stores, Set.member (st, l) fs ]
        , not (nulledApart x l) ]
    -- Whether some function sets a buffer field to nullptr and the length
    -- field to something other than 0. Such a field is an owned copy of
    -- another buffer, so the length doesn't apply to it. Fields are matched
    -- by name.
    nulledApart x l = or
        [ x `elem` given isNullptr && l `elem` given (not . isZero)
        | Fix (FunctionDefn _ _ body) <- concatMap subnodes nodes
        , let given ok = [ f | Fix (AssignExpr (Fix lhs) C.AopEq rhs) <- subnodes body, ok rhs, Just f <- [fieldName lhs] ]
        ]
    fieldName lhs = case lhs of
        PointerAccess _ (L _ _ f) -> Just f
        MemberAccess _ (L _ _ f)  -> Just f
        _                         -> Nothing
    isZero e = case unFix e of
        LiteralExpr C.Int (L _ _ "0") -> True
        ParenExpr x                   -> isZero x
        _                             -> False
    -- A pair without a count has one named like what's sent of it, else
    -- the struct's one field of the length's type called a count (@n@,
    -- @count@).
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
    -- How much of a buffer is sent is named like its length, and of its
    -- type: @sent@ beside @size@, @data_sent@ beside @data_length@. It's
    -- at most the length.
    sentOf env1 structs st pr = case fpCount pr of
        Nothing | Just prefix <- listToMaybe (mapMaybe (`T.stripSuffix` fpLength pr) ["length", "len", "size"])
                , T.null prefix || "_" `T.isSuffixOf` prefix
                , let sent = prefix <> "sent"
                      typeOf f = resolveType env1 <$> (Map.lookup st structs >>= Map.lookup f)
                , Just t <- typeOf sent, typeOf (fpLength pr) == Just t, isIntegerType env1 t -> pr { fpCount = Just sent }
        _ -> pr
    -- What an allocator is given to resize isn't as long as the new size.
    unpairSizes name sig = case Map.lookup name allocSizes of
        Just positions -> sig { sigParams = map (fmap (unpair positions)) (sigParams sig) }
        Nothing        -> sig
    unpair positions param
        | maybe False ((`elem` positions) . (+ 1)) (paramLength param) = param { paramLength = Nothing }
        | otherwise = param

constDefs :: C.Node (Lexeme Text) -> [(Text, ConstDef)]
constDefs (Fix node) = case node of
    PreprocDefineConst (L _ _ name) e -> [(name, ConstExpr Defined e)]
    ConstDefn _ ty (L _ _ name) e
        | isConstType ty              -> [(name, ConstExpr (Declared ty) e)]
    EnumDecl _ ms _                   -> enumerators ms
    EnumConsts _ ms                   -> enumerators ms
    FunctionDefn{}                    -> []
    _                                 -> concatMap constDefs (toList node)
  where
    enumerators = go Nothing . concatMap enumeratorOf
    go _ [] = []
    go prev ((name, mValue):rest) =
        (name, maybe (ConstAfter prev) (ConstExpr Enumerated) mValue) : go (Just name) rest

-- | An enum's member: its name and the value it's given, if any.
enumeratorOf :: C.Node (Lexeme Text) -> [(Text, Maybe (C.Node (Lexeme Text)))]
enumeratorOf (Fix n) = case n of
    Enumerator (L _ _ name) mValue -> [(name, mValue)]
    Commented _ e                  -> enumeratorOf e
    _                              -> []

-- | Functions declared to return allocated memory, and which arguments
-- give its size.
-- | Constants whose initialisers are all zeros.
zeroConstsOf :: C.Node (Lexeme Text) -> [Text]
zeroConstsOf (Fix node) = case node of
    ConstDefn _ _ (L _ _ name) e | zeroInitialiser e -> [name]
    FunctionDefn{}                                    -> []
    _                                                 -> concatMap zeroConstsOf (toList node)

-- | An initialiser of zeros.
zeroInitialiser :: C.Node (Lexeme Text) -> Bool
zeroInitialiser (Fix n) = case n of
    InitialiserList xs                 -> all zeroInitialiser xs
    LiteralExpr C.Int (L _ _ t)        -> parseIntLiteral t == Just 0
    LiteralExpr C.Bool (L _ _ "false") -> True
    _                                  -> isNullptr (Fix n)

-- | Functions that give back memory all zeros, or nullptr: the C
-- library's that do, and those returning what one of them gives, or what
-- an allocator gives once all it asked for is set to zeros, where it isn't
-- nullptr.
zeroedFunctions :: Map Text [Int] -> [C.Node (Lexeme Text)] -> Set.Set Text
zeroedFunctions allocSizes nodes = grow (Set.filter Platform.returnsZeros (Map.keysSet allocSizes))
  where
    defns = [ (name, stmts) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) _)) (Fix (CompoundStmt stmts))) <- concatMap subnodes nodes ]
    grow known =
        let known' = known <> Set.fromList [ name | (name, stmts) <- defns, zeroes known stmts ]
        in if known' == known then known else grow known'
    zeroes known stmts =
        let indexed = zip [0 :: Int ..] stmts
            returns = [ (i, e) | (i, s) <- indexed, Fix (Return (Just e)) <- subnodes s ]
            -- Locals given what a call gives, never given anything else.
            given = Map.fromList [ (v, call) | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- stmts, Just call <- [callOf rhs] ]
            assigned = [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- concatMap subnodes stmts ]
            -- What's stored through a local, or what it's given to but
            -- the call setting it to zeros, isn't zeros any more.
            filledIn v = or
                [ case e of
                    AssignExpr lhs _ _ -> rootedAt v lhs
                    UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> rootedAt v x
                    FunctionCall _ args -> not (isWipe v n) && any (\a -> isVar v a || rootedAt v (strip a)) args
                    _ -> False
                | n@(Fix e) <- concatMap subnodes stmts ]
            -- Where a local is set to zeros: at the top, or where it's
            -- checked not to be nullptr.
            zeroedAt v = [ i | (i, s) <- indexed, wipes v s ]
            wipes v (Fix s) = case s of
                ExprStmt e -> isWipe v e
                IfStmt c (Fix (CompoundStmt body)) Nothing | notNull v c -> or [ isWipe v e | Fix (ExprStmt e) <- body ]
                _ -> False
            isWipe v (Fix e) = case e of
                FunctionCall (Fix (VarExpr (L _ _ "memset"))) [p, z, size] ->
                    isVar v p && isZero z && Just (C.removeSloc size) == (C.removeSloc <$> allocSize v)
                _ -> False
            allocSize v = do
                (f, args) <- Map.lookup v given
                [k] <- Map.lookup f allocSizes
                listToMaybe (drop (k - 1) args)
            ok (i, e) = case unFix (strip e) of
                LiteralExpr C.ConstId (L _ _ "nullptr") -> True
                FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Set.member f known
                VarExpr (L _ _ v) | v `notElem` assigned, not (filledIn v) ->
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
    -- A place in what a variable points to.
    rootedAt v (Fix e) = case e of
        PointerAccess b _        -> isVar v b || rootedAt v b
        MemberAccess b _         -> rootedAt v b
        ArrayAccess b _          -> isVar v b || rootedAt v b
        UnaryExpr C.UopDeref b   -> isVar v b || rootedAt v b
        UnaryExpr C.UopAddress b -> rootedAt v b
        ParenExpr b              -> rootedAt v b
        _                        -> False
    isZero (Fix z) = case z of
        LiteralExpr C.Int (L _ _ "0") -> True
        _                             -> False
    notNull v (Fix c) = case c of
        BinaryExpr a C.BopNe (Fix (LiteralExpr C.ConstId (L _ _ "nullptr"))) -> isVar v a
        _                                                                   -> False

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
        TypedefFunction proto           -> declName proto
        FunctionPrototype _ (L _ _ f) _ -> Just f
        _                               -> Nothing

-- | Structs and unions, with each field's type and dimensions.
aggregatesOf :: C.Node (Lexeme Text) -> [(Text, (Bool, [(C.Node (Lexeme Text), [C.Node (Lexeme Text)])]))]
aggregatesOf (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, (False, concatMap member members))]
    Union (L _ _ name) members  -> [(name, (True, concatMap member members))]
    FunctionDefn{}              -> []
    _                           -> concatMap aggregatesOf (toList node)
  where
    member (Fix m) = case m of
        MemberDecl (Fix (VarDecl ty _ dims)) _ -> [(ty, dims)]
        Commented _ d                          -> member d
        _                                      -> concatMap member (toList m)

-- | Typedefs that aren't the struct or union of the same name.
aliasesOf :: C.Node (Lexeme Text) -> [(Text, (C.Node (Lexeme Text), [C.Node (Lexeme Text)]))]
aliasesOf (Fix node) = case node of
    Typedef (Fix (Struct (L _ _ s) _)) (L _ _ name) _ | s == name -> []
    Typedef (Fix (Union (L _ _ s) _)) (L _ _ name) _ | s == name  -> []
    Typedef (Fix (Struct (L p c s) _)) name dims -> [(lexemeText name, (Fix (TyStruct (L p c s)), dims))]
    Typedef (Fix (Union (L p c s) _)) name dims -> [(lexemeText name, (Fix (TyUnion (L p c s)), dims))]
    Typedef ty (L _ _ name) dims -> [(name, (ty, dims))]
    FunctionDefn{} -> []
    _ -> concatMap aliasesOf (toList node)
  where
    lexemeText (L _ _ t) = t

-- | The size of a type with its dimensions, from the sizes of named types.
typeSize :: (C.Node (Lexeme Text) -> Range) -> (Text -> Range) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> Range
typeSize dimRange namedSize ty dims =
    let ct = typeOfDecl ty
        element = if ctPointers ct > 0 then pointerSize else namedSize (ctName ct)
    in foldl' (rangeArith C.BopMul) element (map (dimOf dimRange) dims)

dimOf :: (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
dimOf dimRange (Fix (DeclSpecArray _ (Just e))) = dimRange e
dimOf _ _                                       = unknownRange

-- | Bounds of a constant expression, from the bounds of other constants and
-- the sizes of named types.
constRange :: (Text -> Range) -> (Text -> Range) -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
constRange lookupConst namedSize sizeofExpr = go
  where
    go (Fix node) = case node of
        LiteralExpr C.Int (L _ _ t)     -> maybe unknownRange exactly (parseIntLiteral t)
        LiteralExpr C.ConstId (L _ _ t) -> lookupConst t
        VarExpr (L _ _ t)               -> lookupConst t
        ParenExpr e                     -> go e
        CastExpr _ e                    -> go e
        SizeofType ty                   -> typeSize go namedSize ty []
        SizeofExpr e                    -> sizeofExpr e
        UnaryExpr C.UopMinus e          -> rangeArith C.BopMinus (exactly 0) (go e)
        BinaryExpr a op b               -> rangeArith op (go a) (go b)
        _                               -> unknownRange

-- | Sizes of builtin types. Those that differ between platforms are ranges.
builtinSize :: Text -> Maybe Range
builtinSize = \case
    "float"  -> Just (exactly 4)
    "double" -> Just (exactly 8)
    name     -> itBytes <$> Map.lookup name intTypes

pointerSize :: Range
pointerSize = Range (Just 4) (Just 8)

-- | What a builtin type is aligned to in a struct: its size, but 8 byte
-- numbers are aligned to 4 on 32 bit x86.
builtinAlign :: Text -> Range
builtinAlign name = case builtinSize name of
    Just (Range (Just 8) (Just 8)) -> Range (Just 4) (Just 8)
    Just r                         -> r
    Nothing                        -> unknownRange

-- | The integer type a type is, through typedefs.
integerType :: Env -> CType -> Maybe IntType
integerType env ct =
    let t = resolveType env ct
    in if ctPointers t == 0 && null (ctDims t) then Map.lookup (ctName t) intTypes <|> Map.lookup (ctName t) (envEnums env) else Nothing

-- | An enum as an integer type, from its enumerators. Its type is an int,
-- or an unsigned int where none is below 0 (as GCC and Clang choose; MSVC
-- always takes an int): what both hold, of what either can.
enumType :: [Integer] -> IntType
enumType values
    | all (>= 0) values = intType { itSigned = False, itHolds = Range (Just 0) (rHigh (itHolds intType)), itCanHold = eitherHolds }
    | otherwise = intType { itCanHold = eitherHolds }
  where
    eitherHolds = Range (rLow (itHolds intType)) (rHigh (itHolds (intTypes Map.! "unsigned int")))

isIntegerType :: Env -> CType -> Bool
isIntegerType env = isJust . integerType env

-- | The type written in a declaration, without its dimensions.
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

-- | The type of a variable declaration, with its dimensions.
declType :: Env -> C.Node (Lexeme Text) -> Maybe (Text, CType)
declType env = declTypeWith env (const unknownRange)

-- | The type of a declaration whose dimensions may take the sizes of
-- expressions (@sizeof(buf)@).
declTypeWith :: Env -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Maybe (Text, CType)
declTypeWith env sizeofExpr (Fix node) = case node of
    VarDecl ty (L _ _ name) dims -> Just (name, (typeOfDecl ty) { ctDims = map (dimOf (envConstRangeWith env sizeofExpr)) dims })
    NonNullParam d               -> declTypeWith env sizeofExpr d
    NullableParam d              -> declTypeWith env sizeofExpr d
    _                            -> Nothing

-- | Bounds of a constant expression, from what every function can see.
envConstRange :: Env -> C.Node (Lexeme Text) -> Range
envConstRange env = envConstRangeWith env (const unknownRange)

envConstRangeWith :: Env -> (C.Node (Lexeme Text) -> Range) -> C.Node (Lexeme Text) -> Range
envConstRangeWith env = constRange (\n -> Map.findWithDefault unknownRange n (envConstants env)) (envNamedSize env)

-- | How many bytes a value of a type has: its elements' size times its
-- dimensions.
typeBytes :: Env -> CType -> Range
typeBytes env t =
    let t' = resolveType env t
        element = if ctPointers t' > 0 then pointerSize else envNamedSize env (ctName t')
    in foldl' (rangeArith C.BopMul) element (ctDims t')

envNamedSize :: Env -> Text -> Range
envNamedSize env n = fromMaybe (Map.findWithDefault unknownRange n (envTypeSizes env)) (builtinSize n)

typedefsOf :: Env -> C.Node (Lexeme Text) -> [(Text, CType)]
typedefsOf env (Fix node) = case node of
    Typedef (Fix (Struct (L _ _ s) _)) (L _ _ name) _ -> [(name, CType s 0 [])]
    Typedef (Fix (Union (L _ _ s) _)) (L _ _ name) _  -> [(name, CType s 0 [])]
    Typedef ty (L _ _ name) dims ->
        let ct = typeOfDecl ty
            dims' = map (dimOf (envConstRange env)) dims
        in [(name, ct { ctDims = dims' }) | ctName ct /= name || ctPointers ct > 0 || not (null dims')]
    FunctionDefn{} -> []
    _ -> concatMap (typedefsOf env) (toList node)

structsOf :: Env -> C.Node (Lexeme Text) -> [(Text, Map Text CType)]
structsOf env (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, Map.fromList (concatMap member members))]
    Union (L _ _ name) members  -> [(name, Map.fromList (concatMap member members))]
    FunctionDefn{}              -> []
    _                           -> concatMap (structsOf env) (toList node)
  where
    member (Fix m) = case m of
        MemberDecl d _ -> maybe [] pure (declType env d)
        Commented _ d  -> member d
        _              -> concatMap member (toList m)

-- | The fields of each struct, in order, where its members are all fields
-- declared one by one.
fieldOrderOf :: C.Node (Lexeme Text) -> [(Text, [Text])]
fieldOrderOf (Fix node) = case node of
    Struct (L _ _ name) members -> [ (name, order) | Just order <- [concat <$> traverse member members] ]
    FunctionDefn{}              -> []
    _                           -> concatMap fieldOrderOf (toList node)
  where
    member (Fix m) = case m of
        MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _ -> Just [f]
        Commented _ d                              -> member d
        _                                          -> Nothing

-- | Buffer fields paired with a count field by how a struct is made: a
-- function puts a buffer it allocates so many elements of in the one and
-- the number in the other, through the same pointer. Bytes allocated as
-- so many times a field of the same struct are that many bytes each. Like
-- every pair, it's assumed where a function starts and checked where it
-- ends.
madePairsOf :: Env -> C.Node (Lexeme Text) -> [(Text, [FieldPair])]
madePairsOf env node =
    [ (st, [FieldPair x l Nothing stride])
    | (stores, allocs) <- fieldAllocsOf env node
    , (st, p, x, count, stride) <- allocs
    , (p', l, Fix (VarExpr (L _ _ c))) <- stores
    , p' == p, c == count
    , maybe False (isIntegerType env) (Map.lookup st (envStructs env) >>= Map.lookup l)
    ]

-- | Of each function, buffer fields stored what's allocated with a count of
-- their elements, as one set per struct and count: arrays allocated
-- together, as many elements each.
allocatedTogetherOf :: Env -> C.Node (Lexeme Text) -> [(Text, [Text])]
allocatedTogetherOf env node =
    [ (st, nub xs)
    | (_, allocs) <- fieldAllocsOf env node
    , ((st, _, _), xs) <- Map.toList (Map.fromListWith (flip (++)) [ ((st, p, count), [x]) | (st, p, x, count, Nothing) <- allocs ])
    , length (nub xs) > 1
    ]

-- | Of each function: its stores to fields through a pointer, and the
-- buffer fields among them stored what's allocated with a count of their
-- elements, with the struct, the pointer, the count and the stride.
fieldAllocsOf :: Env -> C.Node (Lexeme Text) -> [([(Text, Text, C.Node (Lexeme Text))], [(Text, Text, Text, Text, Maybe Text)])]
fieldAllocsOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body ->
        let types = typesIn env params body
            stmts = subnodes body
            -- Locals given what's allocated: how many of what.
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
    -- An allocation of a count of elements, by a variable: the count,
    -- which element types it's a count of, and the field through a pointer
    -- that says how many bytes each is, if a field does. A bare count is
    -- of bytes.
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

-- | Functions only ever named to give @qsort@ as what compares: @qsort@
-- gives them pointers to elements of the size it's given, at least the
-- least of those.
comparatorsOf :: Env -> [C.Node (Lexeme Text)] -> Map Text Integer
comparatorsOf env nodes = Map.filterWithKey (\f _ -> named f == Map.findWithDefault 0 f uses) sizes
  where
    calls = [ (f, size) | Fix (FunctionCall (Fix (VarExpr (L _ _ "qsort"))) [_, _, size, cmp]) <- everything, Just f <- [nameOf cmp] ]
    uses = Map.fromListWith (+) [ (f, 1 :: Int) | (f, _) <- calls ]
    sizes = Map.mapMaybe id (Map.fromListWith (\a b -> min <$> a <*> b) [ (f, rLow (envConstRange env size)) | (f, size) <- calls ])
    named f = length [ () | Fix (VarExpr (L _ _ g)) <- everything, g == f ]
    everything = concatMap subnodes nodes
    nameOf (Fix e) = case e of
        VarExpr (L _ _ f)                                -> Just f
        UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ f))) -> Just f
        ParenExpr x                                      -> nameOf x
        _                                                -> Nothing

-- | Pointer fields that only ever have what's allocated for them, or
-- nullptr ('envOwnedFields'): stored only that, or a variable only ever
-- given that, in initialisers too, and never given away by their address.
-- Bytes written over a whole struct are taken not to make them anything
-- else.
ownedFieldsOf :: Env -> [C.Node (Lexeme Text)] -> Set.Set (Text, Text)
ownedFieldsOf env nodes =
    Set.fromList [ (st, f) | (st, fields) <- Map.toList (envStructs env), (f, t) <- Map.toList fields, isPointer t ]
        `Set.difference` Set.fromList (concatMap spoilt nodes ++ concatMap initialised (concatMap subnodes nodes))
  where
    isPointer t = let t' = resolveType env t in null (ctDims t') && ctPointers t' >= 1
    spoilt (Fix node) = case node of
        FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body ->
            let types = typesIn env params body
                stmts = subnodes body
                -- Locals only ever given what's allocated, or nullptr.
                locals = Set.fromList [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _) <- stmts ]
                givenOnlyFresh = locals `Set.difference` Set.fromList (
                    [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) op rhs) <- stmts, op /= C.AopEq || not (fresh Set.empty rhs) ]
                    ++ [ v | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs)) <- stmts, not (fresh Set.empty rhs) ]
                    ++ [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- stmts, o `elem` [C.UopAddress, C.UopIncr, C.UopDecr] ])
                fieldOf b f arrow = do
                    t <- typeOfExpr env types b
                    let t' = resolveType env t
                    return (ctName (if arrow then t' { ctPointers = ctPointers t' - 1 } else t'), f)
                place (Fix x) = case x of
                    PointerAccess b (L _ _ f) -> fieldOf b f True
                    MemberAccess b (L _ _ f)  -> fieldOf b f False
                    ParenExpr y               -> place y
                    _                         -> Nothing
            in [ k | Fix (AssignExpr lhs op rhs) <- stmts, Just k <- [place lhs], op /= C.AopEq || not (fresh givenOnlyFresh rhs) ]
               ++ [ k | Fix (UnaryExpr o x) <- stmts, o `elem` [C.UopAddress, C.UopIncr, C.UopDecr], Just k <- [place x] ]
        FunctionDefn{} -> []
        _ -> concatMap spoilt (toList node)
    -- What's allocated, nullptr, or a variable only given that.
    fresh vars e@(Fix node)
        | isNullptr e = True
        | otherwise = case node of
            ParenExpr x -> fresh vars x
            CastExpr _ x -> fresh vars x
            FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Map.member f (envAllocSizes env)
            VarExpr (L _ _ v) -> Set.member v vars
            LiteralExpr C.Int (L _ _ "0") -> True
            _ -> False
    -- Fields initialised, by place, with something else than nullptr.
    initialised (Fix node) = case node of
        VarDeclStmt (Fix (VarDecl ty _ [])) (Just (Fix (InitialiserList es))) -> listed (ctName (resolveType env (typeOfDecl ty))) es
        _ -> []
    listed st es = concat
        [ case unFix e of
            InitialiserList inner -> maybe [] (\t -> listed (ctName (resolveType env t)) inner) (Map.lookup st (envStructs env) >>= Map.lookup f)
            _ | fresh Set.empty e -> []
              | otherwise -> [(st, f)]
        | (f, e) <- zip (Map.findWithDefault [] st (envFieldOrder env)) es ]

-- | How many bytes a string literal has at least, as written: its
-- characters and the terminator, an escape counted as none.
stringBytes :: Text -> Integer
stringBytes t = 1 + go (T.unpack (T.dropEnd 1 (T.drop 1 t)))
  where
    go ('\\' : _ : rest) = go rest
    go (_ : rest)        = 1 + go rest
    go []                = 0

-- | What a function's parameters, locals and the globals are.
typesIn :: Env -> [C.Node (Lexeme Text)] -> C.Node (Lexeme Text) -> Map Text CType
typesIn env params body =
    let own = Map.fromList (mapMaybe (declType env) params) <> envGlobals env
    in Map.fromList (localsOf env own body) <> own

-- | Of each function, the fields (by struct and name) it changes through a
-- pointer it has.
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

-- | The buffer fields of each struct that have a length field: one named
-- after it (@data@ and @data_length@), or one just called a length next to
-- it (@data@ and @length@). An array of things that aren't bytes has a count
-- named after it (@peers@ and @num_peers@ or @peers_count@). Either may also
-- have a capacity (@peers_capacity@).
pairsOf :: Env -> C.Node (Lexeme Text) -> [(Text, [FieldPair])]
pairsOf env (Fix node) = case node of
    Struct (L _ _ name) members -> [(name, pairs (concatMap member members))]
    FunctionDefn{}              -> []
    _                           -> concatMap (pairsOf env) (toList node)
  where
    member (Fix m) = case m of
        MemberDecl d _ -> maybe [] pure (declType env d)
        Commented _ d  -> member d
        _              -> concatMap member (toList m)
    pairs fields =
        [ pr
        | (i, (x, ty)) <- indexed
        , isBufferType env ty || isCountedType env ty
        , let named = [ n | (n, t) <- fields, isIntegerType env t
                          , isBufferType env ty && n `elem` concatMap (\b -> map (b <>) ["_length", "_len", "_size"]) (x : bases x)
                            || isCountedType env ty && isCountOf x n ]
              -- A bare length between 2 buffers is neither's.
              beside = [ n | isBufferType env ty, j <- [i - 1, i + 1], Just (n, t) <- [lookup j indexed]
                           , n `elem` ["length", "len", "size"], isIntegerType env t
                           , not (maybe False (isBufferType env . snd) (lookup (2 * j - i) indexed)) ]
              count = listToMaybe (named ++ beside)
        , pr <- case [ n | (n, t) <- fields, isIntegerType env t, n == x <> "_capacity" ] of
            capacity : _ -> [FieldPair x capacity count Nothing]
            []           -> maybe [] (\l -> [FieldPair x l Nothing Nothing]) count
        ]
      where
        indexed = zip [0 :: Int ..] fields
        -- A field called @x_data@ also pairs with @x_length@.
        bases x = maybe [] pure (T.stripSuffix "_data" x)

globalsOf :: Env -> C.Node (Lexeme Text) -> [(Text, CType)]
globalsOf env (Fix node) = case node of
    VarDeclStmt d _               -> maybe [] pure (declType env d)
    ConstDefn _ ty (L _ _ name) _ -> [(name, typeOfDecl ty)]
    FunctionDefn{}                -> []
    Struct{}                      -> []
    Union{}                       -> []
    _                             -> concatMap (globalsOf env) (toList node)

-- | Global variables that aren't const. Cimple calls every global with a
-- value a 'ConstDefn'.
mutableGlobalsOf :: C.Node (Lexeme Text) -> [Text]
mutableGlobalsOf (Fix node) = case node of
    ConstDefn _ ty (L _ _ name) _ | not (isConstType ty) -> [name]
    VarDeclStmt (Fix (VarDecl ty (L _ _ name) _)) _ | not (isConstType ty) -> [name]
    FunctionDefn{} -> []
    _ -> concatMap mutableGlobalsOf (toList node)

-- | Whether a declared type is const itself (not just what it points to).
isConstType :: C.Node (Lexeme Text) -> Bool
isConstType (Fix TyConst{}) = True
isConstType _               = False

-- | Signatures of prototypes (or definitions), and of function typedefs.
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

-- | A function that only returns an integer expression of its parameters
-- (and what they point to) that changes nothing ('envReturnsExpr'): of the
-- type it returns, where a parameter isn't of that type. Asserts before the
-- return change nothing either.
returnsExprOf :: Env -> C.Node (Lexeme Text) -> [(Text, ([(Text, C.Node (Lexeme Text))], C.Node (Lexeme Text)))]
returnsExprOf env (Fix node) = case node of
    FunctionDefn _ (Fix (FunctionPrototype ret (L _ _ name) params)) (Fix (CompoundStmt stmts))
        | Fix (Return (Just e)) : asserts <- reverse stmts
        , all isAssert asserts
        , Just ps <- traverse param params
        , not (null ps)
        , isJust (integerType env (typeOfDecl ret))
        , changesNothing e
        , and [ v `elem` map fst ps | Fix (VarExpr (L _ _ v)) <- subnodes e ] ->
            if all ((== resolveType env (typeOfDecl ret)) . resolveType env . typeOfDecl . snd) ps
            then [(name, (ps, e))]
            else [(name, (ps, Fix (CastExpr ret (Fix (ParenExpr e)))))]
    FunctionDefn{} -> []
    _ -> concatMap (returnsExprOf env) (toList node)
  where
    param (Fix (NonNullParam d))          = param d
    param (Fix (NullableParam d))         = param d
    param (Fix (VarDecl ty (L _ _ p) [])) = Just (p, ty)
    param _                               = Nothing
    isAssert (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [c])))) = changesNothing c
    isAssert _ = False

-- | Adds the buffer lengths a library gives for its callback types
-- ('Libraries.callbackLengths'). A function passed only as one function
-- type gets the lengths of that type for parameters that don't have one.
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

-- | The asserts at the start of each function that only use its parameters
-- and constants ('Precondition'). Nothing before them may return or change
-- the values they use. An assert in a leading if on the parameters holds
-- where the condition of that if holds. These are checked at every call in
-- the program, and assumed for calls from outside.
preconditionsOf :: [C.Node (Lexeme Text)] -> Map Text [Precondition]
preconditionsOf nodes = Map.fromListWith (++)
    [ (name, pcs)
    | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) (Fix (CompoundStmt body))) <- concatMap subnodes nodes
    , let ps = mapMaybe param params
          changed = Set.fromList [ v | Fix (UnaryExpr o (Fix (VarExpr (L _ _ v)))) <- concatMap subnodes body, o `elem` [C.UopIncr, C.UopDecr, C.UopAddress] ]
              <> Set.fromList [ v | Fix (AssignExpr (Fix (VarExpr (L _ _ v))) _ _) <- concatMap subnodes body ]
          pcs = leading ps changed [] Set.empty True body
    , not (null pcs)
    ]
  where
    param (Fix (NonNullParam d))        = param d
    param (Fix (NullableParam d))       = param d
    param (Fix (VarDecl _ (L _ _ p) _)) = Just p
    param _                             = Nothing
    -- Whether what's read so far is all it was where the function started.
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

-- | An expression working it out changes nothing in: no calls, no
-- assignments.
changesNothing :: C.Node (Lexeme Text) -> Bool
changesNothing x = null [ () | Fix n <- subnodes x, case n of
                                                     FunctionCall{} -> True
                                                     AssignExpr{}   -> True
                                                     UnaryExpr o _  -> o `elem` [C.UopIncr, C.UopDecr]
                                                     _              -> False ]

paramsOf :: Env -> [C.Node (Lexeme Text)] -> [Maybe Param]
paramsOf env params =
    let declared = [ (x, nonnull p) | p <- params, isDecl p, Just x <- [declType env p] ]
        named = map fst declared
        lengths = map Just (drop 1 named) ++ [Nothing]
    in [ Just (Param ty ((i + 1 <$ lengthParam name ty next) <|> countParam named name ty <|> mostParam named name ty) (i + 1 <$ outLengthParam ty next) nn)
       | (i, ((name, ty), nn), next) <- zip3 [0 ..] declared lengths ]
       ++ [ Nothing | any isEllipsis params ]
  where
    unwrap (Fix (NonNullParam d))  = unwrap d
    unwrap (Fix (NullableParam d)) = unwrap d
    unwrap d                       = d
    nonnull (Fix p) = case p of
        NonNullParam _  -> True
        NullableParam _ -> False
        VarDecl ty _ _  -> nonnullType ty
        _               -> False
    nonnullType (Fix t) = case t of
        TyNonnull _ -> True
        TyConst x   -> nonnullType x
        _           -> False
    isDecl p = case unFix (unwrap p) of
        VarDecl{} -> True
        _         -> False
    isEllipsis (Fix Ellipsis) = True
    isEllipsis _              = False
    -- A pointer named @*_ptr@ is to the one value a function gives back.
    -- An array of a fixed size has that many, whatever comes after it.
    lengthParam _ ty _ | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
    lengthParam name ty next = case next of
        Just (n, nty)
            | isBufferType env ty && not ("_ptr" `T.isSuffixOf` name)
            , isIntegerType env nty && isLengthName n -> Just ()
            | isCountedType env ty, isIntegerType env nty, isCountOf name n -> Just ()
        _ -> Nothing
    -- A pointer to a buffer pointer, followed by a pointer to its length.
    outLengthParam ty next = case next of
        Just (n, nty)
            | ctPointers ty > 1 && null (ctDims ty) && isBufferType env (deref ty)
            , ctPointers nty > 0 && null (ctDims nty) && isIntegerType env (deref nty)
            , isLengthName (fromMaybe n (T.stripSuffix "_ptr" n)) -> Just ()
        _ -> Nothing
    deref t = t { ctPointers = ctPointers t - 1 }
    isLengthName n = n `elem` ["length", "len", "size"] || any (`T.isSuffixOf` n) ["_length", "_len", "_size"]
    -- How many an array has: @num_x@ or @x_count@, wherever it is.
    countParam named name ty
        | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
        | isCountedType env ty = listToMaybe
            [ j | (j, (n, nty)) <- zip [0 ..] named, isCountOf name n, isIntegerType env nty ]
        | otherwise = Nothing
    -- The most an array may hold: @max_x@ or @max_num_x@, wherever it is.
    mostParam named name ty
        | Range (Just _) (Just _) : _ <- ctDims ty = Nothing
        | isCountedType env ty = listToMaybe
            [ j | (j, (n, nty)) <- zip [0 ..] named, n `elem` ["max_" <> name, "max_num_" <> name], isIntegerType env nty ]
        | otherwise = Nothing

-- | An array of something that isn't counted in bytes (not @void@), so a
-- count of it is of its elements.
isCountedType :: Env -> CType -> Bool
isCountedType env ty = case ctDims ty of
    _ : _ -> True
    []    -> ctPointers ty > 0 && resolveType env ty { ctPointers = ctPointers ty - 1 } /= CType "void" 0 []

-- | Whether a name is that of a count of an array: @num_x@ or @x_count@.
isCountOf :: Text -> Text -> Bool
isCountOf x n = n == "num_" <> x || n == x <> "_count"

-- | A buffer of integers (bytes, chars, numbers): a pointer to an object
-- followed by a size is something else.
isBufferType :: Env -> CType -> Bool
isBufferType env ty = case ctDims ty of
    _ : ds -> isIntegerType env ty { ctDims = ds }
    []     -> ctPointers ty > 0 && (isIntegerType env pointee || pointee == CType "void" 0 [])
  where
    pointee = resolveType env ty { ctPointers = ctPointers ty - 1 }

-- | Whether a type is counted in bytes: @void@ and the 1 byte integers.
isByteType :: Env -> CType -> Bool
isByteType env t =
    let t' = resolveType env t
    in ctPointers t' == 0 && null (ctDims t') && (ctName t' == "void" || maybe False ((== exactly 1) . itBytes) (integerType env t'))

-- | The libc functions on buffers: each buffer has the bytes the length
-- after them says.
builtinFunctions :: Map Text Signature
builtinFunctions = Map.fromList
    [ ("memcpy", Signature voidPtr [buffer 2, buffer 2, size])
    , ("memmove", Signature voidPtr [buffer 2, buffer 2, size])
    , ("memcmp", Signature (CType "int" 0 []) [buffer 2, buffer 2, size])
    , ("memset", Signature voidPtr [buffer 2, Just (Param (CType "int" 0 []) Nothing Nothing False), size])
    , ("malloc", Signature voidPtr [size])
    , ("calloc", Signature voidPtr [size, size])
    , ("realloc", Signature voidPtr [Just (Param voidPtr Nothing Nothing False), size])
    ]
  where
    voidPtr = CType "void" 1 []
    buffer len = Just (Param voidPtr (Just len) Nothing False)
    size = Just (Param (CType "size_t" 0 []) Nothing Nothing False)

-- | The C library's allocators, and which arguments give the size of what
-- they return.
builtinAllocSizes :: Map Text [Int]
builtinAllocSizes = Map.fromList [("malloc", [1]), ("calloc", [1, 2]), ("realloc", [2])]

-- | Follows typedefs to what they stand for.
resolveType :: Env -> CType -> CType
resolveType env = go (10 :: Int)
  where
    go 0 t = t
    go n t = case Map.lookup (ctName t) (envTypedefs env) of
        Just u | ctName u /= ctName t || not (null (ctDims u)) ->
            go (n - 1) u { ctPointers = ctPointers u + ctPointers t, ctDims = ctDims t ++ ctDims u }
        _ -> t

isPointerType :: CType -> Bool
isPointerType t = ctPointers t > 0 || not (null (ctDims t))

-- | The type of an expression, given the types of the variables it can
-- see.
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
        UnaryExpr C.UopAddress e -> (\t -> t { ctPointers = ctPointers t + 1 }) <$> go e
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> sigReturn <$> Map.lookup f (envFunctions env)
        -- The distance between 2 pointers is a number.
        BinaryExpr a C.BopMinus b
            | Just t <- go a, isPointerType t, Just u <- go b, isPointerType u -> Just (CType "ptrdiff_t" 0 [])
        BinaryExpr a op b | op `elem` [C.BopPlus, C.BopMinus] ->
            case (go a, go b) of
                (Just t, _) | isPointerType t -> Just t
                (_, Just t) | isPointerType t -> Just t
                (t, _)                        -> t
        TernaryExpr _ a b -> go a <|> go b
        LiteralExpr C.String _ -> Just (CType "char" 1 [])
        _ -> Nothing
    field f t = Map.lookup (ctName t) (envStructs env) >>= Map.lookup f
    deref t = case ctDims t of
        (_:ds) -> t { ctDims = ds }
        []     -> t { ctPointers = max 0 (ctPointers t - 1) }
    index = deref

-- | A function's local variables. An array's size may be that of variables
-- declared before it (@uint8_t packet[1 + sizeof(plain)]@).
localsOf :: Env -> Map Text CType -> C.Node (Lexeme Text) -> [(Text, CType)]
localsOf env outer body = reverse (foldl' add [] (subnodes body))
  where
    -- An array declared without a size has as many elements as it's given.
    given = Map.fromList
        [ (name, length es)
        | Fix (VarDeclStmt (Fix (VarDecl _ (L _ _ name) (Fix (DeclSpecArray _ Nothing) : _))) (Just (Fix (InitialiserList es)))) <- subnodes body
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

-- | A node and every node in it.
subnodes :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
subnodes n = go n []
  where
    go x rest = x : foldr go rest (unFix x)

isNullptr :: C.Node (Lexeme Text) -> Bool
isNullptr (Fix node) = case node of
    LiteralExpr C.ConstId (L _ _ "nullptr") -> True
    ParenExpr e                             -> isNullptr e
    _                                       -> False

-- | An expression without the parentheses and casts around it.
stripped :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
stripped e@(Fix node) = case node of
    ParenExpr x  -> stripped x
    CastExpr _ x -> stripped x
    _            -> e

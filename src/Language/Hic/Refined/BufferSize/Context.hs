{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}
{-# LANGUAGE TupleSections     #-}

-- | Types and helpers for the buffer size check of one function: its context, and
-- the places that we track.
module Language.Hic.Refined.BufferSize.Context
    ( FunctionCtx (..)
    , PathIndex (..)
    , PathInfo (..)
    , Pair (..)
    , mentionsVar
    , parseParamIndex
    , inOwnMemory
    , targetOf
    , separate
    , changedByCalls
    , exprType
    , arrayElements
    , sameElements
    , elementOf
    , bytesLin
    , sizeofName
    , seenAnew
    , sizeRange
    , timesOf
    , fieldKey
    , heldKey
    , IntValue (..)
    , bounded
    , exactForm
    , upperForms
    , lowerForms
    , convertValue
    , relatedRange
    , convertRelated
    , pathRange
    , trackedPath
    , placeOf
    , placeName
    , canonical
    , throughAlias
    , argSteps
    , typeOfPlace
    , pathsWith
    , pairsTouching
    , addressesIn
    , partsOf
    , storeHits
    , isPairMember
    , forgetPlaces
    , placeRange
    , withRange
    , forgetPaths
    , forgetTyped
    , trust
    , everGiven
    , pairForm
    , sizeHints
    , Call
    , callsIn
    , callsReach
    , unchangeable
    , reachedVar
    , changedBy
    , changesPlace
    , changesArg
    , steadyForm
    , steadyIn
    , callReach
    , writtenThrough
    , isAssume
    , Reads (..)
    , readsChanged
    , roomVar
    , isOne
    , roomFor
    , startsZero
    , storedTo
    , addressTaken
    , givenOut
    , outTarget
    , elementVar
    , divisionSums
    , newOrigin
    , inlinedCall
    , fromSides
    , choice
    , countedBuffers
    , countedBy
    , countedPlaces
    , everyCalleeOf
    , calleesWith
    , placesReturnedAtMost
    , undefinedIn
    , unwrapped
    , argPlace
    , sparedMark
    , keptPlaces
    , settled
    , assignToBinOp
    , stepEval
    , anyEvaluated
    , unParen
    , typedFacts
    , signatureOf
    , returnedThrough
    , callBelow
    , statementExprs
    , sizeName
    , eachName
    , eachSize
    , paramInt
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard, mfilter)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), foldFix,
                                                           unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (intersect, nub,
                                                           partition)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (fromMaybe, isJust,
                                                           isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import qualified Data.Text.Read                           as TR
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (getAlexPosn,
                                                           parseInteger)
import           Language.Hic.Refined.BufferSize.Declared (Poly)
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Effects             (Effects (..),
                                                           Loc (..), Summaries,
                                                           callEffects,
                                                           everyTargetOf,
                                                           footprint, mayChange,
                                                           storeAt, typeKey)
import qualified Language.Hic.Refined.Inference.Platform  as Platform


-- | Analysis context for a single function.
data FunctionCtx l = FunctionCtx
    { fcEnv         :: Env
    , fcTypes       :: Map Text CType
      -- ^ Maps parameters, locals, and globals to types.
    , fcParams      :: Set.Set Text
      -- ^ Function parameters; an array parameter is assumed to have at least
      -- its declared element count.
    , fcName        :: Text
    , fcArgs        :: [Text]
      -- ^ Parameter names in declaration order.
    , fcEscaped     :: Set.Set Text
      -- ^ Variables a call or pointer store can modify: address-taken
      -- variables, globals, and local arrays with escaping element addresses.
    , fcPaths       :: Map Text PathInfo
      -- ^ Memory locations referenced in the function, tracked like local
      -- variables.
    , fcPairs       :: [Pair]
    , fcLoc         :: Maybe (Lexeme Text)
      -- ^ Function name lexeme, used as the diagnostic location for return
      -- checks.
    , fcIndex       :: PathIndex
    , fcIntBounds   :: Map Text Range
      -- ^ Cached 'itCanHold' type bounds per integer variable and path, used
      -- by 'typedFacts'.
    , fcSummaries   :: Summaries
      -- ^ Side-effect summaries recording what memory each function may
      -- modify.
    , fcAliases     :: Map Text Path
      -- ^ Pointer variables that always alias a single memory path, either
      -- initialised with @&path@ or returned by a call in 'envReturnsPlace'.
    , fcHeldIn      :: Map Text Text
      -- ^ Pointer variables only ever assigned the address of an element of
      -- an array held in a single struct field, mapped to that field name
      -- ('heldKey').
    , fcCompared    :: Set.Set Text
      -- ^ Variables compared against a constant with @==@ or @!=@, which may
      -- be distinguished from a sentinel value for none ('givenNone').
    , fcCallTests   :: Map C.AlexPosn (Text, Text, [C.Node (Lexeme Text)], [CType])
      -- ^ Conditions right after a local initialised by a call, mapped by
      -- position to @(local, callee, args, argTypes)@ ('testedCall').
    , fcRooms       :: Map Text (Text, Text, C.Node (Lexeme Text), Integer)
      -- ^ Immutable locals holding a byte count for a struct allocated with
      -- extra elements in its trailing array ('roomFor').
    , fcTrailed     :: Map Text (Text, Text)
      -- ^ Locals pointing to a struct allocated using an 'fcRooms' byte
      -- count, mapped to @(trailingField, byteCountVar)@.
    , fcBuild       :: [(Text, Bool)]
      -- ^ Preprocessor guard conditions enclosing this function: pairs of
      -- @(macroName, isDefined)@ from surrounding @#ifdef@ directives.
    , fcCallVars    :: Map Text (Text, [C.Node (Lexeme Text)], [CType])
      -- ^ Locals that never change and are initialised by a call, mapped to
      -- @(callee, args, argTypes)@.
    , fcHolds       :: Set.Set Text
      -- ^ Parameters that are arrays of pointers and are only read one
      -- element at a time ('holdingParams').
    , fcEachSizes   :: Map Text Integer
      -- ^ Minimum element count among arrays stored into each local pointer
      -- array ('eachSizesIn').
    , fcElements    :: Set.Set Text
      -- ^ Set of local numeric arrays summarised as a single abstract element
      -- ('elementsIn').
    , fcCyclic      :: Set.Set Text
      -- ^ Arrays in 'fcElements' that get values calculated from their own
      -- elements ('cyclicElements').
    , fcDivisions   :: [C.Node (Lexeme Text)]
      -- ^ Division expressions tracked in this function ('divided').
    , fcPictures    :: [Lin]
      -- ^ Sums of the sizes of pictures in this function that are never negative.
    , fcFresh       :: Map Text Text
      -- ^ Variables holding freshly allocated structs being initialised in
      -- this function, mapped to their struct name ('freshObjects'). Their
      -- fields are not yet assumed to satisfy global field ranges.
    , fcExact       :: Set.Set Text
      -- ^ Pointer origins with an exactly known size ('exactOrigins').
    , fcNonnull     :: Set.Set Text
      -- ^ Parameters declared @_Nonnull@ and never reassigned, guaranteed
      -- non-null by the nullability checker.
    , fcSlots       :: Map Text (C.Node (Lexeme Text))
      -- ^ Maps local pointers initialised to @&t->handlers[i]@ to the index
      -- expression. 'slotVar' records the index value at initialisation
      -- ('callbackSlots').
    , fcParamCopies :: Map Text Text
      -- ^ Pointer parameters copied at function entry into an immutable
      -- local pointer (possibly with a cast), mapped to that local. Linear
      -- bounds on paths through the parameter also hold through the local.
    , fcDeclared    :: Map Text Poly
      -- ^ Sizes that a comment gives for the pointer parameters ('envDeclared').
      -- We skip a size if the function changes the pointer or a parameter in
      -- the size.
    , fcSteady      :: Set.Set Text
      -- ^ Parameters that never change.
    , fcSettled     :: Map Text (C.Node (Lexeme Text))
      -- ^ The only values of local variables that never change.
    , fcSentinels   :: Map Text Integer
      -- ^ Immutable @const@-element local pointer arrays initialised with a
      -- literal @nullptr@ sentinel, mapped from their per-declaration
      -- 'newOrigin' to the index of the first @nullptr@ element.
    }

-- | Precomputed index over tracked paths and buffer/length pairs.
data PathIndex = PathIndex
    { ixWith    :: Map Text [Text]
      -- ^ Maps each variable to the tracked paths that depend on it.
    , ixByRoot  :: Map Text [(Text, Path)]
    , ixPairsOf :: Map Text [Pair]
      -- ^ Maps any member of a 'Pair' (buffer, length, count, or stride) to
      -- its enclosing pairs.
    , ixEscaped :: [Text]
      -- ^ Tracked paths rooted at escaped variables.
    }

data PathInfo = PathInfo
    { piPath     :: Path
    , piFoot     :: [Loc]
      -- ^ Footprint locations through which a store may modify this path
      -- ('footprint').
    , piType     :: Maybe CType
    , piOutlives :: Bool
      -- ^ Whether this path resides in memory that outlives the function (a
      -- global or through a pointer).
    }

-- | A buffer paired with its length (such as a struct buffer/length field pair
-- or matching out-parameters).
data Pair = Pair
    { prBuffer     :: Text
    , prLength     :: Text
    , prElements   :: Maybe Integer
      -- ^ Fixed element count if the buffer is an array; valid regardless
      -- of the length field.
    , prLengthType :: Maybe IntType
    , prOutlives   :: Bool
    , prCount      :: Maybe Text
      -- ^ Number of used elements (when 'prLength' is a capacity) or sent
      -- elements.
    , prSpare      :: Maybe Integer
      -- ^ If the buffer is an object that was made for a number, the greatest
      -- number possible. Its size is the difference to that one, so "at least
      -- this size" means "made for at most this number".
    , prOffset     :: Maybe Text
      -- ^ Head offset for sliding-window buffers (@offset + count <= length@).
    , prCountType  :: Maybe IntType
    , prOffsetType :: Maybe IntType
    , prLengthKey  :: Maybe (Text, Text)
      -- ^ Enclosing @(struct, field)@ for looking up global field ranges
      -- ('envFieldRanges').
    , prCountKey   :: Maybe (Text, Text)
    , prOffsetKey  :: Maybe (Text, Text)
    , prStride     :: Maybe Text
      -- ^ Variable holding the byte size per element, for byte buffers with
      -- a dynamic element stride ('Strided').
    }
    deriving (Eq)

-- | Return 'True' if variable @v@ appears anywhere in an AST node.
mentionsVar :: Text -> C.Node (Lexeme Text) -> Bool
mentionsVar v = go
  where
    go (Fix n) = case n of
        VarExpr (L _ _ w) -> w == v
        _                 -> any go n

-- | Parse a parameter placeholder variable name @"#<k>"@ into its 0-based index.
parseParamIndex :: Text -> Maybe Int
parseParamIndex v = case T.stripPrefix "#" v of
    Just s | Right (k, rest) <- TR.decimal s, T.null rest -> Just k
    _                                                     -> Nothing

-- | Return 'True' if a path stays within the root variable storage (only struct
-- fields and array indexing, without pointer dereferences).
inOwnMemory :: FunctionCtx Text -> Path -> Bool
inOwnMemory ctx (Path root steps) = maybe False (go steps . resolveType env) (Map.lookup root (fcTypes ctx))
  where
    env = fcEnv ctx
    go [] _ = True
    go (step : rest) t = case step of
        Field f | ctPointers t == 0, null (ctDims t) ->
            null rest || maybe False (go rest . resolveType env) (Map.lookup (ctName t) (envStructs env) >>= Map.lookup f)
        Index{} | _ : dims <- ctDims t -> go rest t { ctDims = dims }
        _ -> False

exprType :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe CType
exprType ctx = typeOfExpr (fcEnv ctx) (fcTypes ctx)

-- | Return the lower-bound element count of the outermost array dimension.
arrayElements :: CType -> Maybe Size
arrayElements t = case ctDims t of
    (Range (Just n) _ : _) -> Just (elements n)
    _                      -> Nothing

sameElements :: FunctionCtx Text -> CType -> Maybe CType -> Bool
sameElements ctx t (Just u) =
    let t' = elementOf (resolveType env t)
        u' = elementOf (resolveType env u)
    in t' == u' || (isByteType env t' && isByteType env u')
  where
    env = fcEnv ctx
sameElements _ _ Nothing = False

-- | Element type of a pointer or array type.
elementOf :: CType -> CType
elementOf ty = case ctDims ty of
    _ : ds -> ty { ctDims = ds }
    []     -> ty { ctPointers = max 0 (ctPointers ty - 1) }

-- | Byte size of a type as a linear expression: either a constant or a
-- symbolic @sizeof(...)@ term (when size varies by platform or padding),
-- scaled by any array dimensions.
bytesLin :: Env -> CType -> Maybe Lin
bytesLin env t0 = do
    let t = resolveType env t0
        element = t { ctDims = [] }
    counts <- traverse exact (ctDims t)
    base <- case exact (typeBytes env element) of
        Just n  -> Just (linConstant n)
        Nothing -> linVar (sizeofName element) <$ rLow (typeBytes env element)
    return (linScale (product counts) base)
  where
    exact (Range (Just lo) (Just hi)) | lo == hi = Just lo
    exact _                                      = Nothing

-- | Symbolic variable name representing @sizeof@ of a type.
sizeofName :: CType -> Text
sizeofName t = "sizeof(" <> ctName t <> T.replicate (ctPointers t) "*" <> ")"

-- | Whether a non-null byte pointer (such as an uncast @void *@) is passed to
-- a non-byte pointer type, where its byte count does not equal the target
-- element count.
seenAnew :: FunctionCtx Text -> CType -> C.Node (Lexeme Text) -> Bool
seenAnew ctx t e = case exprType ctx e of
    Just u -> not (isNullptr (unParen e))
        && not (isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) t)))
        && isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) u))
    Nothing -> False

-- | Fill in missing bounds of a byte-size range: @0@ on the low end, and
-- @rHigh (itHolds sizeType)@ on the high end.
sizeRange :: Range -> Range
sizeRange r = Range (rLow r <|> Just 0) (rHigh r <|> rHigh (itHolds sizeType))

-- | How many times @one@ fits into @n@. If @one@ is a number, the result can have
-- variables. Otherwise, @n@ must be a multiple of @one@.
timesOf :: Lin -> Lin -> Maybe Lin
timesOf one n = case Map.lookupMin (linVars one) of
    Nothing -> do
        let c = linConst one
        guard (c > 0 && all ((== 0) . (`mod` c)) (linVars n))
        return (Lin (Map.map (`div` c) (linVars n)) (linConst n `div` c))
    Just (v, c) -> do
        k <- Map.lookup v (linVars n)
        let q = k `div` c
        guard (k `mod` c == 0 && q >= 0 && linScale q one == n)
        return (linConstant q)

-- | Enclosing @(struct, field)@ for a member or pointer field access.
fieldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
fieldKey ctx (Fix node) = case node of
    PointerAccess b (L _ _ f) -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    MemberAccess b (L _ _ f)  -> (\t -> (ctName t, f)) . resolveType (fcEnv ctx) <$> exprType ctx b
    _                         -> Nothing

-- | Key for looking up a field in 'envFieldRanges'. For an element of an
-- array held by a struct field in 'envHeld', qualifies the struct name with
-- that holding field so distinct arrays keep separate ranges.
heldKey :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Text)
heldKey ctx e = do
    k@(st, f) <- fieldKey ctx e
    return $ fromMaybe k $ do
        g <- through <|> written
        guard (Set.member (st, g) (envHeld (fcEnv ctx)))
        return (heldName st g, f)
  where
    -- Access through a local pointer always targeting a specific field array.
    through = case unFix e of
        PointerAccess (Fix (VarExpr (L _ _ v))) _ -> Map.lookup v (fcHeldIn ctx)
        _                                         -> Nothing
    -- Direct syntactic access: find the holding field preceding the indices.
    written = do
        Path _ steps <- canonical ctx <$> pathOf e
        Field _ : before <- Just (reverse steps)
        let (indices, rest) = span element before
        guard (not (null indices))
        Field g : _ <- Just (dropWhile (== Deref) rest)
        return g
    element = \case
        Index{}   -> True
        IndexAt{} -> True
        _         -> False

-- | Synthetic struct key qualifying @st@ with its holding array field @g@.
heldName :: Text -> Text -> Text
heldName st g = st <> "@" <> g

-- | Abstract value of an integer expression: its type, numeric range, optional
-- linear form (exact when the bit count is 'Nothing', or congruent modulo
-- @2^bits@ after wrapping arithmetic), and symbolic upper/lower bounds.
data IntValue = IntValue
    { ivType    :: Maybe IntType
    , ivRange   :: ~Range
    , ivForm    :: ~(Maybe (Lin, Maybe Integer))
      -- ^ Linear expression and optional modulus bit-width (@Nothing@ if
      -- exact; @Just n@ if exact modulo @2^n@).
    , ivAtMost  :: ~[Lin]
      -- ^ Linear expressions that upper-bound the value.
    , ivAtLeast :: ~[Lin]
      -- ^ Linear lower bounds for this value.
    }

-- | Construct an 'IntValue' from a range, recording an exact constant form
-- when the range is a singleton.
bounded :: Maybe IntType -> Range -> IntValue
bounded t r = IntValue t r form [] []
  where
    form = case r of
        Range (Just lo) (Just hi) | lo == hi -> Just (linConstant lo, Nothing)
        _                                    -> Nothing

exactForm :: IntValue -> Maybe Lin
exactForm iv = case ivForm iv of
    Just (l, Nothing) -> Just l
    _                 -> Nothing

-- | Linear upper bounds for an 'IntValue': its exact form plus 'ivAtMost'.
-- Also include a form known modulo @2^n@ when it is non-negative and the
-- value lies in @[0, 2^n - 1]@, since modular reduction can only decrease it.
upperForms :: Facts -> IntValue -> [Lin]
upperForms facts iv = own ++ ivAtMost iv
  where
    own = case ivForm iv of
        Just (l, Nothing) -> [l]
        Just (l, Just bits)
            | lowerLinAtLeast facts 0 l
            , ivRange iv `within` Range (Just 0) (Just (2 ^ bits - 1)) -> [l]
        _ -> []

-- | Return linear lower bounds for an 'IntValue': the exact form plus
-- 'ivAtLeast'.
lowerForms :: IntValue -> [Lin]
lowerForms iv = maybe id (:) (exactForm iv) (ivAtLeast iv)

-- | Convert an 'IntValue' to integer type @to@. If @to@ preserves the value, we
-- retain ranges and exact forms intact. A form exact modulo at least as many
-- bits as @to@ (excluding @bool@) becomes exact again if the linear range fits
-- in @to@; otherwise the modulus narrows to the width of @to@. Non-negative
-- values retain the original upper bounds.
convertValue :: FunctionCtx Text -> Facts -> Maybe IntType -> IntValue -> IntValue
convertValue _ facts to (IntValue from r form atMost atLeast) = value
    { ivAtMost = (if kept || nonNegative then atMost else []) ++ narrowedForms
    , ivAtLeast = if kept then atLeast else []
    }
  where
    nonNegative = maybe False (>= 0) (rLow r)
    -- Narrowing a non-negative value to an unsigned type reduces modulo a power
    -- of 2. The original linear form remains an upper bound.
    narrowedForms = [ l | not kept, nonNegative, Just t <- [to], not (itSigned t), Just (l, Nothing) <- [form] ]
    value = case form of
        Just (_, Nothing) | kept -> IntValue to r form [] []
        Just (l, m) | Just t <- to, itRank t > 0 ->
            let rl = rangeOfLin facts l
                fewerBits bits = maybe False ((<= bits) . (* 8)) (rHigh (itBytes t))
            in case m of
                Just bits | fewerBits bits, rl `within` itHolds t -> IntValue to rl (Just (l, Nothing)) [] []
                _ -> IntValue to converted (Just (l, Just (maybe id min m (fewestBits to)))) [] []
        _ -> bounded to converted
    kept = keepsValue from to r
    converted = if kept then r else maybe unknownRange itCanHold to

-- | Get the range of a value. This also uses the relations between variables.
relatedRange :: FunctionCtx Text -> Facts -> IntValue -> Range
relatedRange ctx facts iv = maybe (ivRange iv) (\l -> intersectRange (ivRange iv) (rangeOfLin (typedFacts ctx facts l) l)) (exactForm iv)

-- | Like 'convertValue', but also look at the relations between variables to see
-- whether the type can hold the value.
convertRelated :: FunctionCtx Text -> Facts -> Maybe IntType -> IntValue -> IntValue
convertRelated ctx facts to iv
    | keepsValue (ivType iv) to (ivRange iv) = convertValue ctx facts to iv
    | otherwise = convertValue ctx facts to iv { ivRange = relatedRange ctx facts iv }

-- | Return the known range of an integer path within the C type bounds.
pathRange :: IntType -> Text -> Facts -> Range
pathRange _ _ Unreached = unknownRange
pathRange t n facts = intersectRange (itCanHold t) (Map.findWithDefault unknownRange n (fInts facts))

-- | Look up a non-trivial expression's canonical path in 'fcPaths'.
trackedPath :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, PathInfo)
trackedPath ctx e = do
    p <- canonical ctx <$> pathOf e
    guard (not (null (pathSteps p)))
    let n = pathName p
    (,) n <$> Map.lookup n (fcPaths ctx)

-- | Variable or tracked path name represented by an expression.
placeOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
placeOf ctx e = pathOf e >>= placeName ctx

placeName :: FunctionCtx Text -> Path -> Maybe Text
placeName ctx p0
    | null (pathSteps p) = Just (pathRoot p)
    | otherwise = let n = pathName p in n <$ guard (Map.member n (fcPaths ctx))
  where
    p = canonical ctx p0

-- | Rewrite a dereference through an 'fcAliases' pointer to its target path.
canonical :: FunctionCtx Text -> Path -> Path
canonical = throughAlias . fcAliases

throughAlias :: Map Text Path -> Path -> Path
throughAlias aliases p = case (Map.lookup (pathRoot p) aliases, pathSteps p) of
    (Just place, Deref : rest) -> place { pathSteps = pathSteps place ++ rest }
    _                          -> p

-- | Substitute parameter-position indices (@#k@) in path steps using @arg@.
argSteps :: (Int -> Maybe Text) -> [Step] -> Maybe [Step]
argSteps arg = traverse $ \case
    Index i True | Just k <- parseParamIndex i -> (`Index` True) <$> arg k
    Index _ True -> Nothing
    st -> Just st

typeOfPlace :: FunctionCtx Text -> Text -> Maybe CType
typeOfPlace ctx v = resolveType (fcEnv ctx) <$> case Map.lookup v (fcPaths ctx) of
    Just info -> piType info
    Nothing   -> Map.lookup v (fcTypes ctx)

-- | Return all paths starting at @v@ or indexed via @v@.
pathsWith :: FunctionCtx Text -> Text -> [Text]
pathsWith ctx v = Map.findWithDefault [] v (ixWith (fcIndex ctx))

pairsTouching :: FunctionCtx Text -> [Text] -> [Pair]
pairsTouching ctx ns = nub (concatMap (\n -> Map.findWithDefault [] n (ixPairsOf (fcIndex ctx))) ns)

-- | Get the expressions of a statement where taking an address makes the place
-- escape. Initialising an alias pointer ('fcAliases') doesn't do that.
addressesIn :: FunctionCtx Text -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
addressesIn ctx stmt = case unFix stmt of
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) _ | Map.member v (fcAliases ctx) -> []
    _ -> statementExprs stmt

-- | Get the names of the tracked places that are @p@ or a part of it.
partsOf :: FunctionCtx Text -> Path -> [Text]
partsOf ctx p = [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p ]

-- | Check whether a store to @lhs@ may change a tracked place. The path is that
-- of @lhs@. Distinct own-memory roots and distinct constant indices on the same
-- root don't overlap. Neither do pointer parameters that never point into the same
-- object ('envApart').
storeHits :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Path -> PathInfo -> Bool
storeHits ctx lhs at = \i -> not (maybe False (\p -> apart p (piPath i) || distinctIndex p (piPath i) || apartParams p (piPath i)) at)
    && maybe True (\e -> mayChange (fcSummaries ctx) e (piFoot i)) eff
  where
    eff = storeAt (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) lhs
    apart p q = pathRoot q /= pathRoot p && inOwnMemory ctx p && inOwnMemory ctx q
    apartParams p q = inTarget ctx p && pathRoot p `elem` apartFrom ctx q
    distinctIndex p q =
        pathRoot p == pathRoot q
        && length (pathSteps p) == length (pathSteps q)
        && and (zipWith sameOrConst (pathSteps p) (pathSteps q))
        && any (uncurry diffConst) (zip (pathSteps p) (pathSteps q))
    sameOrConst a b = a == b || diffConst a b
    diffConst (Index a False) (Index b False) = fromMaybe False ((/=) <$> indexValue a <*> indexValue b)
    diffConst _ _                             = False
    -- Two ways to write an index can mean the same number: @0@ and @FIRST@.
    indexValue t = parseIntLiteral t <|> case Map.lookup t (envConstants (fcEnv ctx)) of
        Just (Range (Just lo) (Just hi)) | lo == hi -> Just lo
        _                                           -> Nothing

isPairMember :: FunctionCtx Text -> Text -> Bool
isPairMember ctx n = Map.member n (ixPairsOf (fcIndex ctx))

-- | Remove all facts about the given variables/paths.
forgetPlaces :: [Text] -> Facts -> Facts
forgetPlaces [] facts = facts
forgetPlaces ns facts = List.foldl' (flip forgetVar) facts ns

-- | Known numeric range of a place, clamped to its integer type for tracked
-- paths.
placeRange :: FunctionCtx Text -> Text -> Facts -> Range
placeRange ctx v facts = case Map.lookup v (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx) of
    Just t  -> pathRange t v facts
    Nothing -> case facts of
        Unreached -> unknownRange
        _         -> Map.findWithDefault unknownRange v (fInts facts)

-- | Store 'placeRange' for a place into 'Facts' for downstream queries.
withRange :: FunctionCtx Text -> Text -> Facts -> Facts
withRange ctx v facts = setRange v (placeRange ctx v facts) facts

-- | Forget paths potentially modified externally while re-establishing
-- buffer/length 'Pair' invariants (which are verified wherever they change).
forgetPaths :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetPaths _ [] facts = facts
forgetPaths ctx ns facts = trust ctx (`elem` ns) (pairsTouching ctx ns) (forgetTyped ctx ns facts)

-- | Forget facts about the given places while restoring each integer
-- variable's full type range.
forgetTyped :: FunctionCtx Text -> [Text] -> Facts -> Facts
forgetTyped _ [] facts = facts
forgetTyped ctx ns facts = List.foldl' (flip (typeRanged ctx)) (forgetPlaces ns facts) ns

-- | Restore buffer/length/count invariants for the given pairs: the buffer has
-- at least length elements and any count is at most length. We preserve
-- existing facts on unchanged lengths or counts.
trust :: FunctionCtx Text -> (Text -> Bool) -> [Pair] -> Facts -> Facts
trust ctx changed prs facts = List.foldl' one (List.foldl' forgotten facts prs) prs
  where
    -- Forget all affected pair members first, since pairs may share a length.
    forgotten fs pr =
        let forget v = if changed v then forgetVar v else id
        in forgetVar (prBuffer pr) (forget (prLength pr) (foldr forget (foldr forget fs (prOffset pr)) (prCount pr)))
    one fs' pr =
        let len = prLength pr
            known = case fs' of
                Unreached -> unknownRange
                Facts{}   -> Map.findWithDefault unknownRange len (fInts fs')
            holds = intersectRange known (intersectRange (maybe unknownRange itCanHold (prLengthType pr)) (everGiven ctx len (prLengthKey pr)))
            counted gs = case (prCount pr, prOffset pr) of
                (Just c, Just o) ->
                    addIneq (linVar len `linMinus` linPlus (linVar o) (linVar c))
                        (addIneq (linVar len `linMinus` linVar o)
                            (addIneq (linVar len `linMinus` linVar c)
                                (withinType o (prOffsetType pr) (prOffsetKey pr) (withinType c (prCountType pr) (prCountKey pr) gs))))
                (Just c, Nothing) ->
                    addIneq (linVar len `linMinus` linVar c) (withinType c (prCountType pr) (prCountKey pr) gs)
                _ -> gs
            withinType v ty key gs = case gs of
                Unreached -> Unreached
                Facts{}   -> setRange v (intersectRange (Map.findWithDefault unknownRange v (fInts gs)) (intersectRange (maybe unknownRange itCanHold ty) (everGiven ctx v key))) gs
        in counted $ case prElements pr of
            Just n  -> setRange len (intersectRange holds (Range Nothing (Just n))) fs'
            Nothing -> setNewPointer (prBuffer pr) (prBuffer pr <> "#") (maybe Size Strided (prStride pr) (pairForm pr)) (setRange len holds fs')

-- | Get the size that the buffer of a pair has at least.
pairForm :: Pair -> Lin
pairForm pr = case prSpare pr of
    Nothing   -> linVar (prLength pr)
    Just most -> linConstant most `linMinus` linVar (prLength pr)

-- | Return the global field range ('envFieldRanges') for a length or count
-- field when the struct is in 'envFollowed'. Skip freshly allocated structs
-- still under initialisation ('fcFresh').
everGiven :: FunctionCtx Text -> Text -> Maybe (Text, Text) -> Range
everGiven ctx n key = case key of
    Just k@(st, _) | Set.member st (envFollowed env), not filling -> Map.findWithDefault unknownRange k (envFieldRanges env)
    _ -> unknownRange
  where
    env = fcEnv ctx
    filling = maybe True ((`Map.member` fcFresh ctx) . pathRoot . piPath) (Map.lookup n (fcPaths ctx))

-- | Candidate symbolic sizes (paired length fields) for preserving a pointer's
-- size across control-flow joins.
sizeHints :: FunctionCtx Text -> Text -> [Lin]
sizeHints ctx p = [ pairForm pr | pr <- fcPairs ctx, prBuffer pr == p, isNothing (prElements pr) ]

-- | Paths reachable from an argument expression, tagged with @True@ when taken
-- by address (or through an 'fcAliases' pointer) and @False@ otherwise.
pointsInto :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Path, Bool)]
pointsInto ctx (Fix node) = case node of
    ParenExpr e                -> pointsInto ctx e
    CastExpr _ e               -> pointsInto ctx e
    BinaryExpr a op b
        | op `elem` [C.BopPlus, C.BopMinus] -> pointsInto ctx a ++ pointsInto ctx b
    TernaryExpr _ a b          -> pointsInto ctx a ++ pointsInto ctx b
    UnaryExpr C.UopAddress x   -> [ (canonical ctx p, True) | Just p <- [pathOf x] ]
    -- An alias pointer represents the address of the target path.
    VarExpr (L _ _ v) | Just place <- Map.lookup v (fcAliases ctx) -> [(place, True)]
    _                          -> [ (canonical ctx p, False) | Just p <- [pathOf (Fix node)] ]

type Call = (C.Node (Lexeme Text), [C.Node (Lexeme Text)])

-- | Return function calls in statement subexpressions. Ignore CFG assumes and
-- @assert@.
callsIn :: [C.Node (Lexeme Text)] -> [Call]
callsIn exprs = [ (f, args) | Fix (FunctionCall f args) <- exprs, not (isAssume f) ]

-- | Tracked paths reachable by any call in the list (through pointer/address
-- arguments or escaped root variables).
callsReach :: FunctionCtx Text -> [Call] -> [Text]
callsReach ctx = nub . concatMap (callReach ctx)

-- | Whether @v@ is a local/parameter of this function that no callee can
-- modify.
unchangeable :: FunctionCtx Text -> Text -> Bool
unchangeable ctx v = Map.member v (fcTypes ctx) && not (reachedVar ctx v)

-- | Whether external code can reach @v@: either @v@ is in 'fcEscaped' or it is
-- an array parameter (which decays to a caller-supplied pointer).
reachedVar :: FunctionCtx Text -> Text -> Bool
reachedVar ctx v = Set.member v (fcEscaped ctx)
    || Set.member v (fcParams ctx) && maybe False (not . null . ctDims . resolveType (fcEnv ctx)) (Map.lookup v (fcTypes ctx))

-- | Check that a path stays in the object that a parameter pointed to at the start.
inTarget :: FunctionCtx Text -> Path -> Bool
inTarget ctx (Path v steps) = Set.member v (fcSteady ctx) && case steps of
    Field _ : _ -> False
    first : rest -> Deref `notElem` (first : rest) || first == Deref && Deref `notElem` rest
    []          -> False

-- | Get the parameters that never point into the same object as the one that a path
-- starts with ('envApart').
apartFrom :: FunctionCtx Text -> Path -> [Text]
apartFrom ctx p
    | Set.member (fcName ctx) (envClosed (fcEnv ctx))
    , Just pairs <- Map.lookup (fcName ctx) (envApart (fcEnv ctx)), not (Set.null pairs)
    , inTarget ctx p =
        [ a | (j, b) <- params, b == pathRoot p, (i, a) <- params, Set.member (i, j) pairs, Set.member a (fcSteady ctx) ]
    | otherwise = []
  where
    params = zip [0 ..] (fcArgs ctx)

-- | Get the path of the object that an argument points to. The object must be in a
-- variable of this function or behind a parameter.
targetOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Path
targetOf ctx arg = case unFix (stripped arg) of
    UnaryExpr C.UopAddress x -> pathOf x
    BinaryExpr a op _ | op `elem` [C.BopPlus, C.BopMinus], isPointer a -> targetOf ctx a
    VarExpr (L _ _ v) | Set.member v (fcParams ctx), Set.member v (fcSteady ctx), isPointer (stripped arg) -> Just (Path v [Deref])
    _ | isArray (stripped arg) -> pathOf arg
      | otherwise -> Nothing
  where
    typeIs f = maybe False (f . resolveType (fcEnv ctx)) . exprType ctx
    isPointer = typeIs (\t -> ctPointers t > 0 && null (ctDims t))
    isArray = typeIs (not . null . ctDims)

-- | Check that two objects ('targetOf') are different ones. A pointer parameter
-- can't point to a variable of this function.
separate :: FunctionCtx Text -> Path -> Path -> Bool
separate ctx p q = own p && own q && pathRoot p /= pathRoot q || own p && given q || own q && given p
  where
    own x = inOwnMemory ctx x && Map.notMember (pathRoot x) (envGlobals (fcEnv ctx)) && notArrayParam x
    -- An array parameter is a pointer.
    notArrayParam x = not (Set.member (pathRoot x) (fcParams ctx) && maybe False (not . null . ctDims . resolveType (fcEnv ctx)) (Map.lookup (pathRoot x) (fcTypes ctx)))
    given x = Set.member (pathRoot x) (fcParams ctx) && inTarget ctx x

-- | Return paths that the given calls may modify. Unlike 'changedBy', this knows
-- pointers to different objects ('envApart').
changedByCalls :: FunctionCtx Text -> [Call] -> Effects -> [Text]
changedByCalls _ [] _ = []
changedByCalls ctx calls effects = filter reaches (changedBy ctx effects)
  where
    reaches n = case Map.lookup n (fcPaths ctx) of
        Just info | others@(_ : _) <- apartFrom ctx (piPath info) ->
            any (\(f, args) -> mayChange (fcSummaries ctx) (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f (map (without others) args)) (piFoot info)) calls
        _ -> True
    -- Effects ignores strings, because a call can't write to them.
    without others arg = case targetOf ctx arg of
        Just (Path v (_ : _)) | v `elem` others -> Fix (LiteralExpr C.String (L (C.AlexPn 0 0 0) C.LitString "\"\""))
        _                                       -> arg

-- | Return paths that the given 'Effects' may modify.
changedBy :: FunctionCtx Text -> Effects -> [Text]
changedBy ctx effects = [ n | (n, info) <- Map.toList (fcPaths ctx), mayChange (fcSummaries ctx) effects (piFoot info) ]

-- | Check whether a call, or one in its arguments, may change a place. Unlike
-- 'changedBy', this knows local variables, too, which a call can only change if
-- it's given their address.
changesPlace :: FunctionCtx Text -> Call -> Text -> Bool
changesPlace ctx (fe, args) = \n -> any (\eff -> mayChange (fcSummaries ctx) eff (foot n)) effects
  where
    effects = [ callEffects (fcSummaries ctx) (fcTypes ctx) reached (const Nothing) f as | (f, as) <- (fe, args) : callsIn (concatMap subnodes args) ]
    foot n = footprint (fcEnv ctx) (fcTypes ctx) reached (maybe (Path n []) piPath (Map.lookup n (fcPaths ctx)))
    given = Set.fromList [ pathRoot p | Fix (UnaryExpr C.UopAddress x) <- concatMap subnodes args, Just p <- [canonical ctx <$> pathOf x], Deref `notElem` pathSteps p ]
    reached v = Set.member v given || reachedVar ctx v

-- | Check whether a call may change the variable or field that we read an
-- argument from. We only know facts about the value before the call. After the
-- call, the same expression may have another value.
changesArg :: FunctionCtx Text -> Call -> C.Node (Lexeme Text) -> Bool
changesArg ctx call arg = any (changesPlace ctx call) (nubOrd [ n | x <- statementExprs arg, Just n <- [placeOf ctx x] ])

-- | Check whether a call leaves everything in a linear form as it is. An
-- argument can have a bound that stays the same even if the call changes the
-- argument itself.
steadyForm :: FunctionCtx Text -> Call -> Lin -> Bool
steadyForm ctx call = not . any (changesPlace ctx call) . Map.keys . linVars

-- | Like 'unchangeable', for a variable that is an argument of the given call
-- and may have its address in another one.
steadyIn :: FunctionCtx Text -> Call -> Text -> Bool
steadyIn ctx call v = unchangeable ctx v && not (changesPlace ctx call v)

-- | Return paths that a single call can modify.
callReach :: FunctionCtx Text -> Call -> [Text]
callReach ctx (_, args) = nub $ ixEscaped (fcIndex ctx) ++
    [ n
    | (p, address) <- concatMap (pointsInto ctx) args
    , (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx))
    , if address then q `isPartOf` p else q `isThrough` p
    ]

-- | Pair members directly pointed to by a call argument (via @&member@ or a
-- pointer dereferencing to the member), which the call may overwrite.
writtenThrough :: FunctionCtx Text -> [Call] -> [Text]
writtenThrough ctx calls =
    [ n
    | (_, args) <- calls
    , (p, address) <- concatMap (pointsInto ctx) args
    , Just n <- [placeName ctx (if address then p else p { pathSteps = pathSteps p ++ [Deref] })]
    , isPairMember ctx n
    ]

-- | Whether a callee is a synthetic CFG branch assumption or @assert@.
isAssume :: C.Node (Lexeme Text) -> Bool
isAssume (Fix (VarExpr (L _ _ f))) = "__tokstyle_" `T.isPrefixOf` f || f == "assert"
isAssume _                         = False

-- | Parts of an expression that another part can change before we read them.
data Reads
    = Unordered
    -- ^ Operands without an order in C. The arguments of a call aren't among
    -- them, because we never use what they were after the call.
    | Later
    -- ^ These and the arguments and both sides of @?:@ after the condition.
    deriving (Eq)

-- | Check whether a part of a statement reads a place that another part may
-- change. Only @&&@, @||@ and @?:@ give their operands an order.
readsChanged :: FunctionCtx Text -> Reads -> C.Node (Lexeme Text) -> Bool
readsChanged ctx which = go
  where
    go = stepEval False go (\_ a b -> go a || go b)
        (\c a b -> which == Later && any (c `changes`) [readsIn a, readsIn b] || any go [c, a, b])
        (\(Fix node) -> any go node || case node of
            FunctionCall{} | which == Unordered -> False
            -- A plain assignment only reads the variables needed to find the
            -- place.
            AssignExpr lhs C.AopEq rhs -> lhs `changes` readsIn rhs || rhs `changes` concatMap readsIn (toList (unFix lhs))
            _ -> let parts = zip [0 :: Int ..] (toList node)
                 in or [ x `changes` readsIn y | (i, x) <- parts, (j, y) <- parts, i /= j ])
    readsIn e = nubOrd (mapMaybe (placeOf ctx) (statementExprs e))
    changes e | changesNothing e = const False
              | otherwise = let by = [ changesPlace ctx call | call <- callsIn (statementExprs e) ] ++ map (==) (mapMaybe (placeOf ctx) (concatMap storedIn (statementExprs e)))
                            in any (\n -> any ($ n) by)
    storedIn (Fix n) = case n of
        AssignExpr lhs _ _    -> [lhs]
        UnaryExpr C.UopIncr x -> [x]
        UnaryExpr C.UopDecr x -> [x]
        _                     -> []

-- | Ghost variable for a struct allocation byte count ('roomFor'), storing the
-- trailing array element count evaluated at the variable's declaration.
roomVar :: Text -> Text
roomVar v = v <> "#room"

-- | Check for the count in @calloc(1, size)@.
isOne :: C.Node (Lexeme Text) -> Bool
isOne e = case unFix (unParen e) of
    LiteralExpr C.Int (L _ _ "1") -> True
    _                             -> False

-- | Match a byte-size expression for a struct ending in a 1-element array
-- @E field[1]@: returns @(structName, fieldName, countExpr, extra)@ where
-- @sizeof(T) + (n - 1) * sizeof(E)@ yields @(T, field, n, 0)@ and
-- @sizeof(T) + n * sizeof(E)@ yields @(T, field, n, 1)@. With @E field[]@, the
-- latter yields @(T, field, n, 0)@. If @E@ is a byte, it can also be
-- @sizeof(T) + n@.
roomFor :: Env -> C.Node (Lexeme Text) -> Maybe (Text, Text, C.Node (Lexeme Text), Integer)
roomFor env e = case unFix (unParen e) of
    BinaryExpr a C.BopPlus b -> go a b <|> go b a
    _                        -> Nothing
  where
    go whole more = do
        Fix (SizeofType t) <- Just (unParen whole)
        let st = resolveType env (typeOfDecl t)
        guard (ctPointers st == 0 && null (ctDims st))
        f <- Map.lookup (ctName st) (envFieldOrder env) >>= listToMaybe . reverse
        ft <- resolveType env <$> (Map.lookup (ctName st) (envStructs env) >>= Map.lookup f)
        inside <- case ctDims ft of
            [Range (Just 1) (Just 1)] -> Just 1
            [Range Nothing Nothing]   -> Just 0
            _                         -> Nothing
        let isElement x = case unFix (unParen x) of
                SizeofType t' -> resolveType env (typeOfDecl t') == ft { ctDims = [] }
                _             -> False
        n <- case unFix (unParen more) of
            BinaryExpr x C.BopMul y | isElement y -> Just x
                                    | isElement x -> Just y
            _ | isByteType env ft { ctDims = [] } -> Just more
            _ -> Nothing
        return $ case unFix (unParen n) of
            BinaryExpr m C.BopMinus (Fix (LiteralExpr C.Int (L _ _ "1"))) | inside == 1 -> (ctName st, f, m, 0)
            _                                                                            -> (ctName st, f, n, inside)

-- | Check whether an initialiser of type @t@ sets the part at these steps to
-- zero. It also does that when it leaves the part out.
startsZero :: FunctionCtx Text -> CType -> C.Node (Lexeme Text) -> [Step] -> Bool
startsZero ctx t ini steps
    | Deref `elem` steps = False
    | zeroInitialiser ini = True
    | Field f : rest <- steps
    , Fix (InitialiserList es) <- ini
    , Just given <- fieldsGiven (fcEnv ctx) (exprType ctx) t es =
        or [ maybe True (\e -> startsZero ctx ft e rest) mElem | (g, ft, mElem) <- given, g == f ]
    | otherwise = False

-- | Whether any indirect write or increment/decrement in @exprs@ may alias and
-- modify the address-taken variable @v@ (ignoring self-assignments @*p = v@).
storedTo :: FunctionCtx Text -> [C.Node (Lexeme Text)] -> Text -> Bool
storedTo ctx exprs v = any writes exprs
  where
    env = fcEnv ctx
    varType = resolveType env <$> Map.lookup v (fcTypes ctx)
    writes (Fix node) = case node of
        AssignExpr (Fix VarExpr{}) _ _ -> False
        AssignExpr lhs op rhs          -> mayAlias lhs && not (op == C.AopEq && isItself rhs)
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case x of
            Fix VarExpr{} -> False
            _             -> mayAlias x
        _ -> False
    isItself (Fix e) = case e of
        ParenExpr x       -> isItself x
        VarExpr (L _ _ w) -> w == v
        _                 -> False
    mayAlias lhs
        | maybe False (not . null . ctDims) varType = False
        | otherwise = case storeAt (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) lhs of
            Just eff | mayChange (fcSummaries ctx) eff foot -> True
            Nothing  -> True
            _ -> case (resolveType env <$> exprType ctx lhs, varType) of
                (Just t, Just u)
                    | isDeref lhs, Just a <- integerType env t, Just b <- integerType env u
                    , itRank a == itRank b && itFamily a == itFamily b -> True
                _ -> False
      where
        foot = maybe [LSomewhere] (\u -> [LVar v (typeKey env u)]) varType
        isDeref (Fix n) = case n of
            UnaryExpr C.UopDeref _ -> True
            ArrayAccess b _        -> maybe True (null . ctDims . resolveType env) (exprType ctx b)
            ParenExpr x            -> isDeref x
            _                      -> False

-- | Invalidate paths addressed in a statement. Use callee effect summaries when
-- a struct address only passes to calls with known footprints.
addressTaken :: FunctionCtx Text -> [Text] -> [(Call, Effects)] -> [C.Node (Lexeme Text)] -> Facts -> Facts
addressTaken ctx spared calls exprs facts = List.foldl' forget facts
    [ p | Fix (UnaryExpr C.UopAddress x) <- exprs, Just p <- [canonical ctx <$> pathOf x], maybe True (`notElem` spared) (placeName ctx p) ]
  where
    forget fs p = case placeName ctx p of
        _ | Just effects <- passedEffects p ->
            forgetPaths ctx [ n | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx)), q `isPartOf` p
                                , any (\e -> mayChange (fcSummaries ctx) e (through p q)) effects ] fs
        Just v | null (pathSteps p) -> forgetPaths ctx (pathsWith ctx v) (forgetTyped ctx [v] fs)
        Just v -> forgetPlaces [v] (forgetPaths ctx [ n | n <- partsOf ctx p, n /= v ] fs)
        Nothing -> forgetPaths ctx (partsOf ctx p) fs
    -- Return call effects when a struct address only passes to calls with
    -- precise ('Only') summaries. We then invalidate only fields those calls
    -- may write.
    passedEffects p = do
        guard (null (pathSteps p))
        t <- resolveType (fcEnv ctx) <$> Map.lookup (pathRoot p) (fcTypes ctx)
        guard (ctPointers t == 0 && null (ctDims t) && Map.member (ctName t) (envStructs (fcEnv ctx)))
        -- These calls can write to the struct even if it doesn't escape
        -- anywhere else.
        let given' v = v == pathRoot p || reachedVar ctx v
            effects = [ callEffects (fcSummaries ctx) (fcTypes ctx) given' (const Nothing) f args
                      | ((f, args), _) <- calls, Fix (UnaryExpr C.UopAddress x) <- args, (canonical ctx <$> pathOf x) == Just p ]
            every = [ () | Fix (UnaryExpr C.UopAddress x) <- exprs, (canonical ctx <$> pathOf x) == Just p ]
        guard (length effects == length every && all (\case Only _ -> True; _ -> False) effects)
        return effects
    -- Footprint of a sub-path as seen through a pointer parameter to @p@.
    through p q = footprint (fcEnv ctx) (Map.insert given (pointerTo p) (fcTypes ctx)) (reachedVar ctx) (Path given (Deref : pathSteps q))
    pointerTo p = maybe (CType "void" 1 []) (\t -> t { ctPointers = ctPointers t + 1 }) (Map.lookup (pathRoot p) (fcTypes ctx))
    given = "#given"

-- | Link paired buffer/length out-parameters populated by calls.
givenOut :: FunctionCtx Text -> [Text] -> [Call] -> Facts -> Facts
givenOut ctx spared calls facts = List.foldl' give facts
    [ (buf, len)
    | (f, args) <- calls
    , Just (_, sig) <- [signatureOf ctx f]
    , (i, Just param) <- zip [0 :: Int ..] (sigParams sig)
    , Just j <- [paramOutLength param]
    , Just buf <- [lookup i (zip [0 ..] args) >>= outTarget ctx]
    , Just len <- [lookup j (zip [0 ..] args) >>= outTarget ctx]
    , buf `notElem` spared, len `notElem` spared
    ]
  where
    give fs (buf, len) = setNewPointer buf (buf <> "#out") (Size (linVar len)) (forgetPlaces [buf, len] fs)

-- | Tracked place written through an out-parameter argument (@&x@ or @*p@).
outTarget :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Text
outTarget ctx arg = case unFix arg of
    ParenExpr x              -> outTarget ctx x
    UnaryExpr C.UopAddress x -> placeOf ctx x
    _                        -> pathOf arg >>= \p -> placeName ctx p { pathSteps = pathSteps p ++ [Deref] }

-- | Reset an integer variable to the full C type range.
typeRanged :: FunctionCtx Text -> Text -> Facts -> Facts
typeRanged ctx v facts = case Map.lookup v (fcTypes ctx) >>= integerType (fcEnv ctx) of
    Just t  -> setRange v (itCanHold t) facts
    Nothing -> facts

-- | Ghost variable summarising the value range across all elements of local
-- array @a@.
elementVar :: Text -> Text
elementVar a = a <> "[*]"

-- | Inequalities @a - k*q >= 0@ and @k*q + k - 1 - a >= 0@ defining
-- @q = a / k@.
divisionSums :: Text -> Lin -> Integer -> [Lin]
divisionSums q la k = [la `linMinus` linScale k (linVar q), linScale k (linVar q) `linPlus` linConstant (k - 1) `linMinus` la]

-- | Fresh buffer origin name tagged with the source offset of expression @e@.
newOrigin :: Text -> C.Node (Lexeme Text) -> Text
newOrigin p e = p <> "#" <> maybe "" (\(C.AlexPn o _ _) -> T.pack (show o)) (getAlexPosn e)

-- | Inline a call to a single-expression function ('envReturnsExpr') by
-- substituting pure arguments for its parameters, inserting explicit casts
-- when an integer argument differs in type from the parameter.
inlinedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text))
inlinedCall ctx (Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args)) = do
    guard (Map.notMember f (fcTypes ctx))
    (params, e) <- Map.lookup f (envReturnsExpr env)
    guard (length params == length args && all pureArg args)
    given <- Map.fromList <$> traverse (\((p, ty), a) -> (,) p <$> givenAs ty a) (zip params args)
    return (foldFix (\n -> case n of
                        VarExpr (L _ _ p) | Just a <- Map.lookup p given -> a
                        _                                                -> Fix n) e)
  where
    env = fcEnv ctx
    givenAs ty a
        | fits t a = Just (bracketed a)
        | isJust (integerType env t), isJust (exprType ctx a >>= integerType env) = Just (Fix (CastExpr ty (bracketed a)))
        | otherwise = Nothing
      where
        t = resolveType env (typeOfDecl ty)
    -- Side-effect-free expressions, allowing nested calls to other
    -- 'envReturnsExpr' functions.
    pureArg a = changesNothing a || case unParen a of
        Fix (FunctionCall (Fix (VarExpr (L _ _ g))) as) -> Map.notMember g (fcTypes ctx) && Map.member g (envReturnsExpr env) && all pureArg as
        _ -> False
    -- Whether argument a matches parameter type t (same type, or a literal or
    -- named constant that fits in t).
    fits t a = case (integerType env t, argInt a) of
        (Just i, _) | Just r <- number a -> r `within` itHolds i
        (Just i, Just j) -> i == j
        _                -> (resolveType env <$> exprType ctx a) == Just t
    -- Exact numeric value of an integer literal or named constant.
    number a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> exactly <$> parseIntLiteral n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> mfilter (\r -> isJust (rLow r) && rLow r == rHigh r) (Map.lookup v (envConstants env))
        _                                     -> Nothing
    argInt a = case unParen a of
        Fix (LiteralExpr C.Int (L _ _ n))     -> literalType n
        Fix (LiteralExpr C.ConstId (L _ _ v)) -> Map.lookup v (envConstTypes env)
        _                                     -> exprType ctx a >>= integerType env
    -- Keep bare variables unwrapped so they still parse as paths.
    bracketed a@(Fix VarExpr{}) = a
    bracketed a                 = Fix (ParenExpr a)
inlinedCall _ _ = Nothing

-- | Refine @base@ facts for variable @v@ using two branch states @a@ and @b@:
-- intersect @v@'s range with the hull of reachable branches and add difference
-- bounds @v - w@ and @w - v@ that hold on both branches.
fromSides :: Text -> [Text] -> Facts -> Facts -> Facts -> Facts
fromSides v ws a b base = case ([ s | s@Facts{} <- [a, b] ], base) of
    ([], _) -> Unreached
    (sides, Facts{}) ->
        let r = foldr1 hull [ Map.findWithDefault unknownRange v (fInts s) | s <- sides ]
            against fs = [ w | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, Map.member v g, w <- Map.keys g ]
                ++ [ w | (u, (w, _)) <- Map.toList (fLinear fs), u == v ] ++ [ u | (u, (w, _)) <- Map.toList (fLinear fs), w == v ]
            lows = map lowerLin sides
            apart =
                [ Lin g (negate (minimum bs))
                | w <- nubOrd (ws ++ concatMap against sides)
                , w /= v
                , g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]]
                , Just bs <- [traverse ($ Lin g 0) lows]
                ]
        in List.foldl' (flip addIneq) (setRange v (intersectRange r (Map.findWithDefault unknownRange v (fInts base))) base) apart
    (_, Unreached) -> Unreached

-- | Join two branch states after assigning @v@, keeping difference bounds
-- @v - w@ and @w - v@ that hold on both sides.
choice :: FunctionCtx Text -> Text -> Facts -> Facts -> Facts
choice ctx v a b = case joinFacts (sizeHints ctx) a b of
    joined@Facts{} | Facts{} <- a, Facts{} <- b ->
        let against fs = [ w | cg <- Map.keys (fIneqs fs), let g = coeffsMap cg, Map.member v g, w <- Map.keys g, w /= v ]
                ++ [ w | (u, (w, _)) <- Map.toList (fLinear fs), u == v ] ++ [ u | (u, (w, _)) <- Map.toList (fLinear fs), w == v ]
            apart = Map.fromList
                [ (cg, min x y)
                | w <- nubOrd (against a ++ against b)
                , g <- [Map.fromList [(v, 1), (w, -1)], Map.fromList [(v, -1), (w, 1)]]
                , let cg = mkCoeffs g
                , Map.notMember cg (fIneqs joined)
                , Just x <- [lowerLin a (Lin g 0)]
                , Just y <- [lowerLinUpTo b x (Lin g 0)]
                ]
        in addSums apart joined
    joined -> joined

-- | When variable @v@ receives the return value of a call in 'envCounted'
-- (matching the callee's return type), record that each non-pair output buffer
-- from the call has at least @v@ elements (which holds trivially when
-- @v <= 0@). Pair buffers keep their paired length field instead.
countedBuffers :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
countedBuffers ctx v ty e facts = case unParen e of
    Fix (FunctionCall fe args) ->
        List.foldl' give facts (countedBy ctx (\t -> isJust t && t == integerType (fcEnv ctx) ty) fe args)
    _ -> facts
  where
    give fs name
        | isPairMember ctx name = fs
        | otherwise             = setNewPointer name (newOrigin name e) (Size (linVar v)) fs

-- | Return caller-side places receiving at least the return value in buffer
-- elements ('envCounted'), when every possible callee return type satisfies
-- @right@.
countedBy :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [C.Node (Lexeme Text)] -> [Text]
countedBy ctx right fe args = mapMaybe (argPlace ctx (fe, args)) (countedPlaces ctx right fe)

-- | Parameter places in 'envCounted' common to all callees with return types
-- satisfying @right@. Callees that never return a positive number don't count,
-- because 'envCounted' says nothing about other results.
countedPlaces :: FunctionCtx Text -> (Maybe IntType -> Bool) -> C.Node (Lexeme Text) -> [ParamPlace]
countedPlaces ctx right fe = case everyCalleeOf ctx fe of
    gs@(_ : _)
        | Just sigs <- traverse (`Map.lookup` envFunctions env) gs
        , all (right . integerType env . sigReturn) sigs ->
            case [ Map.findWithDefault [] g (envCounted env) | g <- gs, not (neverPositive g) ] of
                []       -> []
                p : rest -> List.foldl' intersect p rest
    _ -> []
  where
    env = fcEnv ctx
    neverPositive g = maybe False (<= 0) (Map.lookup g (envIntReturns env) >>= rHigh)

-- | Like 'calleesOf', but empty if the call may also reach a client's function.
everyCalleeOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
everyCalleeOf = calleesWith everyTargetOf

calleesWith :: (Summaries -> Text -> [Text]) -> FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
calleesWith through ctx fe = case fe of
    Fix (VarExpr (L _ _ name)) | not (Map.member name (fcTypes ctx)) -> [name]
    _ -> maybe [] (through (fcSummaries ctx) . ctName . resolveType (fcEnv ctx)) (exprType ctx fe)

-- | Linear upper bounds from 'envAtMostPlaces' for a call or ternary of
-- calls, paired with the callee's integer return type if it has one.
placesReturnedAtMost :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(Lin, Maybe IntType)]
placesReturnedAtMost ctx (Fix e) = case e of
    ParenExpr x -> placesReturnedAtMost ctx x
    TernaryExpr _ a b -> let as = placesReturnedAtMost ctx a in filter (`elem` as) (placesReturnedAtMost ctx b)
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args | Just sig <- Map.lookup f (envFunctions env) ->
        [ (linVar name `linPlus` linConstant d, integerType env (sigReturn sig))
        | (ParamPlace k steps, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMostPlaces env))
        , Fix (VarExpr (L _ _ v)) <- take 1 (drop k args)
        , steadyIn ctx (fe, args) v
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | steadyIn ctx (fe, args) i -> Just i
                                           _ -> Nothing) steps]
        , Just name <- [placeName ctx (Path v steps')]
        ]
    _ -> []
  where
    env = fcEnv ctx

-- | Whether arithmetic between a variable of type @t@ and an operand of type
-- @other@ executes in @t@ as a signed type (making overflow UB).
undefinedIn :: IntType -> Maybe IntType -> Bool
undefinedIn t other = itSigned t && promote t == t && maybe False (\o -> commonType t (promote o) == t) other

-- | Tighten each 'wrapVar' indicator from current linear inequalities (e.g.
-- resolving whether a potentially wrapping sum wrapped after a guard).
unwrapped :: Facts -> Facts
unwrapped Unreached = Unreached
unwrapped facts = List.foldl' settleWrap facts [ w | w <- Map.keys (fInts facts), wrapVar "" `T.isSuffixOf` w ]
  where
    settleWrap fs w = case fs of
        Unreached -> Unreached
        Facts{}   -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts fs)) (rangeOfLin fs (linVar w))) fs

-- | Map a callee 'ParamPlace' to a tracked caller place ('envMadeSizes',
-- 'envKeptOnFail'), accepting unmodified root variables or @&path@.
argPlace :: FunctionCtx Text -> Call -> ParamPlace -> Maybe Text
argPlace ctx call@(_, args) (ParamPlace k steps) = do
    steps' <- argSteps fixed steps
    path <- case drop k args of
        Fix (VarExpr (L _ _ v)) : _ | steadyIn ctx call v -> Just (Path v steps')
        Fix (UnaryExpr C.UopAddress x) : _
            | Just p <- canonical ctx <$> pathOf x, (if Deref `elem` pathSteps p then steadyIn ctx call else unchangeable ctx) (pathRoot p), Deref : rest <- steps' ->
                Just p { pathSteps = pathSteps p ++ rest }
        _ -> Nothing
    placeName ctx path
  where
    fixed j = case drop j args of
        Fix (VarExpr (L _ _ i)) : _ | steadyIn ctx call i -> Just i
        _                                                 -> Nothing

-- | Ghost marker indicating that a tracked place was spared from invalidation
-- during a branch condition call, pending determination of call failure.
sparedMark :: Text -> Text
sparedMark n = n <> "#spared"

-- | Match a branch condition that directly tests a boolean/integer call or
-- compares an integer call's result against a constant. Returns the call and
-- a predicate mapping branch polarity to whether the call failed.
checkedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text), Text, [C.Node (Lexeme Text)], Bool -> Bool)
checkedCall ctx (Fix e) = case e of
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> do
        sig <- Map.lookup f (envFunctions env)
        if resolveType env (sigReturn sig) == CType "bool" 0 [] then Just (fe, f, args, not)
        else (fe, f, args, id) <$ integerType env (sigReturn sig)
    BinaryExpr a op b -> do
        cmp <- comparison op
        (Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args), c, cmp') <- case (number a, number b) of
            (Nothing, Just c) -> Just (a, c, cmp)
            (Just c, Nothing) -> Just (b, c, flipCmp cmp)
            _                 -> Nothing
        sig <- Map.lookup f (envFunctions env)
        _ <- integerType env (sigReturn sig)
        -- For integer-returning calls, failure means 0 is excluded by the
        -- comparison.
        return (fe, f, args, \truth -> not (holds (if truth then cmp' else negateCmp cmp') c))
    _ -> Nothing
  where
    env = fcEnv ctx
    number :: C.Node (Lexeme Text) -> Maybe Integer
    number (Fix x) = case x of
        LiteralExpr C.Int (L _ _ t) -> parseInteger t
        UnaryExpr C.UopMinus y      -> negate <$> number y
        _                           -> Nothing
    holds cmp c = case cmp of
        CLt -> 0 < c
        CLe -> 0 <= c
        CGt -> 0 > c
        CGe -> 0 >= c
        CEq -> 0 == c
        CNe -> 0 /= c

-- | Caller places passed to a branch condition call that the callee leaves
-- unmodified on failure ('envKeptOnFail'), excluding parameters the callee
-- retains a pointer to ('envKeeps').
keptPlaces :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Text]
keptPlaces ctx stmt = fromMaybe [] $ do
    pls <- calledIn stmt >>= (`Map.lookup` envKeptOnFail (fcEnv ctx))
    (fe, f, args, _) <- checkedCall ctx stmt
    let kept = Map.findWithDefault Set.empty f (envKeeps (fcEnv ctx))
    return (mapMaybe (argPlace ctx (fe, args)) [ pl | pl@(ParamPlace k _) <- pls, Set.notMember k kept ])
  where
    -- Fast pre-check extracting the callee name before full analysis.
    calledIn (Fix e) = case e of
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Just f
        BinaryExpr a _ b                         -> calledIn a <|> calledIn b
        _                                        -> Nothing

-- | Finalise places spared by 'keptPlaces' once the branch determines call
-- outcome: preserve them on the failure branch, or invalidate them according
-- to call effects on the success branch.
settled :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
settled _ _ _ Unreached = Unreached
settled ctx truth cond facts = case checkedCall ctx cond of
    _ | null spared -> facts
    Just (fe, _, args, failed) ->
        let unmarked = List.foldl' (\fs n -> forgetInt (sparedMark n) fs) facts spared
            written = writtenThrough ctx [(fe, args)]
            (paths, vars) = partition (`Map.member` fcPaths ctx) (filter (`notElem` written) spared)
        in if failed truth then unmarked
           else forgetPlaces (filter (`elem` written) spared)
              . forgetPaths ctx (filter (changesPlace ctx (fe, args)) paths ++ concatMap (pathsWith ctx) vars)
              $ forgetTyped ctx vars unmarked
    _ -> facts
  where
    spared = [ n | n <- keptPlaces ctx cond, Map.member (sparedMark n) (fInts facts) ]

-- | Map a compound assignment operator to its underlying binary operator.
assignToBinOp :: C.AssignOp -> Maybe C.BinaryOp
assignToBinOp = \case
    C.AopEq     -> Nothing
    C.AopMul    -> Just C.BopMul
    C.AopDiv    -> Just C.BopDiv
    C.AopMod    -> Just C.BopMod
    C.AopPlus   -> Just C.BopPlus
    C.AopMinus  -> Just C.BopMinus
    C.AopBitAnd -> Just C.BopBitAnd
    C.AopBitOr  -> Just C.BopBitOr
    C.AopBitXor -> Just C.BopBitXor
    C.AopLsh    -> Just C.BopLsh
    C.AopRsh    -> Just C.BopRsh

-- | Dispatch a statement or expression according to C's evaluation rules:
-- unevaluated contexts ('SizeofExpr', nested 'CompoundStmt'), statement
-- header expressions, short-circuiting @&&@ ('True') / @||@ ('False') and
-- @?:@, or plain unconditional evaluation of the node.
stepEval
    :: a
    -> (C.Node (Lexeme Text) -> a)
    -> (Bool -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> a)
    -> (C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> a)
    -> (C.Node (Lexeme Text) -> a)
    -> C.Node (Lexeme Text)
    -> a
{-# INLINE stepEval #-}
stepEval onSkip onOnly onShort onBranch onPlain e@(Fix node) = case node of
    SizeofExpr _            -> onSkip
    CompoundStmt _          -> onSkip
    IfStmt c _ _            -> onOnly c
    WhileStmt c _           -> onOnly c
    DoWhileStmt _ c         -> onOnly c
    ForStmt i _ _ _         -> onOnly i
    SwitchStmt c _          -> onOnly c
    BinaryExpr a C.BopAnd b -> onShort True a b
    BinaryExpr a C.BopOr b  -> onShort False a b
    TernaryExpr c a b       -> onBranch c a b
    _                       -> onPlain e

-- | Test whether any evaluated subexpression satisfies @p@ (skipping
-- unevaluated @sizeof@ operands and nested statements).
anyEvaluated :: (C.Node (Lexeme Text) -> Bool) -> C.Node (Lexeme Text) -> Bool
{-# INLINE anyEvaluated #-}
anyEvaluated p = go
  where
    go = stepEval False go (\_ a b -> go a || go b) (\c a b -> go c || go a || go b)
        (\e@(Fix n) -> p e || any go n)

-- | Strip outer parentheses from an expression.
unParen :: C.Node (Lexeme Text) -> C.Node (Lexeme Text)
unParen (Fix (ParenExpr x)) = unParen x
unParen x                   = x

-- | Populate C-type range bounds in 'Facts' for all variables appearing in
-- @l@, 'fIneqs', and 'fLinear' so relational queries have full type bounds.
typedFacts :: FunctionCtx Text -> Facts -> Lin -> Facts
typedFacts _ Unreached _ = Unreached
typedFacts ctx facts l = addRangeBounds updates facts
  where
    bounds = fcIntBounds ctx
    add v acc = case Map.lookup v bounds of
        Just canHold -> (v, canHold) : acc
        Nothing      -> acc
    u1 = Map.foldrWithKey (\v _ -> add v) [] (fLinear facts)
    u2 = Set.foldr add u1 (ineqVars facts)
    updates = Map.foldrWithKey (\v _ -> add v) u2 (linVars l)

signatureOf :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe (Text, Signature)
signatureOf ctx f = case unFix f of
    VarExpr (L _ _ name) | Just sig <- Map.lookup name (envFunctions env) -> Just (name, sig)
    _ -> do
        t <- exprType ctx f
        let t' = resolveType env t
        sig <- Map.lookup (ctName t') (envFunctions env)
        return (ctName t', sig)
  where
    env = fcEnv ctx

-- | Minimum returned buffer size across all target functions matching function
-- pointer @f@, if non-empty and known for every target.
returnedThrough :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Integer
returnedThrough ctx f = do
    t <- exprType ctx f
    case everyTargetOf (fcSummaries ctx) (ctName (resolveType env t)) of
        [] -> Nothing
        gs -> minimum <$> traverse (`Map.lookup` envReturns env) gs
  where
    env = fcEnv ctx

-- | Argument position @k@ such that the call returns @< arg_k@ (when
-- @arg_k >= 1@) or @0@, resolved via 'envBelow', 'Platform.returnsBelow', or
-- unanimous agreement across indirect call targets.
callBelow :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Int
callBelow ctx f = case f of
    Fix (VarExpr (L _ _ name)) | not (Map.member name (fcTypes ctx)) -> case Map.lookup name (envBelow env) of
        Just k -> Just k
        Nothing | Map.notMember name (envFunctions env) -> Platform.returnsBelow name
        Nothing -> Nothing
    _ -> do
        t <- exprType ctx f
        case nub [ Map.lookup g (envBelow env) | g <- everyTargetOf (fcSummaries ctx) (ctName (resolveType env t)) ] of
            [Just k] -> Just k
            _        -> Nothing
  where
    env = fcEnv ctx

-- | All subexpressions evaluated directly by a statement, skipping
-- unevaluated @sizeof@ operands and nested statements (which have their own
-- CFG nodes).
statementExprs :: C.Node (Lexeme Text) -> [C.Node (Lexeme Text)]
statementExprs e0 = go e0 []
  where
    go = stepEval id go (\_ a b -> go a . go b) (\c a b -> go c . go a . go b)
        (\e@(Fix n) rest -> e : foldr go rest n)

-- | Symbolic variable representing a buffer parameter's element count.
sizeName :: Text -> Text
sizeName p = "size(" <> p <> ")"

-- | Symbolic variable for the per-element buffer size of a pointer-array
-- parameter.
eachName :: Text -> Text
eachName p = "each(" <> p <> ")"

-- | Per-element buffer 'Size' for a pointer array: symbolic 'eachName' for a
-- holding parameter ('fcHolds'), or the minimum stored array size for a
-- tracked local array ('fcEachSizes').
eachSize :: FunctionCtx Text -> C.Node (Lexeme Text) -> Maybe Size
eachSize ctx e = case unFix (unParen e) of
    VarExpr (L _ _ a)
        | Set.member a (fcHolds ctx) -> Just (Size (linVar (eachName a)))
        | Just n <- Map.lookup a (fcEachSizes ctx) -> Just (elements n)
    _ -> Nothing

-- | Get the integer type of a parameter by the 0-based index.
paramInt :: Env -> Signature -> Int -> Maybe IntType
paramInt env sig k = case drop k (sigParams sig) of
    Just param : _ -> integerType env (paramType param)
    _              -> Nothing

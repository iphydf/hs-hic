{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}
{-# LANGUAGE TupleSections     #-}

-- | Find the statements that don't stay within their buffers.
module Language.Hic.Refined.BufferSize.Checks
    ( mayBeAtEnd
    , convertedRange
    , Failure (..)
    , FailureKind (..)
    , failureError
    , checkStmt
    , checkStmtSummary
    , tableCount
    , evaluatedWithFacts
    , putIn
    , passedTo
    , integerTypeOf
    , obligedOf
    , testsNull
    , unheld
    , overflowFailures
    , Function (..)
    , endFailures
    , pruneNeeds
    , eachAt
    , pointerArray
    , endNodes
    , overflowsOnce
    ) where

import           Control.Applicative                       ((<|>))
import           Control.Monad                             (guard, mfilter)
import           Data.Fix                                  (Fix (..), unFix)
import           Data.Foldable                             (toList)
import           Data.List                                 (find, nub)
import qualified Data.List                                 as List
import           Data.Map.Strict                           (Map)
import qualified Data.Map.Strict                           as Map
import           Data.Maybe                                (catMaybes,
                                                            fromMaybe, isJust,
                                                            isNothing,
                                                            listToMaybe,
                                                            maybeToList)
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import qualified Data.Text                                 as T
import qualified Data.Text.Read                            as TR
import           Language.Cimple                           (Lexeme (..),
                                                            NodeF (..))
import qualified Language.Cimple                           as C
import           Language.Cimple.Pretty                    (showNodePlain)
import           Language.Hic.Core.AstUtils                (getLexeme)
import           Language.Hic.Core.DataFlow                (CFG, CFGNode (..),
                                                            endsInReturn,
                                                            exitNodes)
import           Language.Hic.Core.Errors                  (Context (..),
                                                            ErrorInfo (..),
                                                            TypeError (..))
import           Language.Hic.Refined.BufferSize.Callbacks (fieldAt)
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Declared
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Flow
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.BufferSize.Transfer
import           Language.Hic.Refined.Desugar              (unscopeStatic)
import           Language.Hic.Refined.Effects              (targetsOf)
import qualified Language.Hic.Refined.Inference.Libraries  as Libraries
import qualified Language.Hic.Refined.Inference.Platform   as Platform

-- | Compute argument size in parameter units: bytes for a byte buffer
-- parameter, otherwise the argument element count.
argumentSize :: FunctionCtx Text -> Facts -> Param -> C.Node (Lexeme Text) -> Maybe Size
argumentSize ctx facts param arg
    | isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) (paramType param))) = bytesOf ctx facts arg
    | seenAnew ctx (paramType param) arg = Nothing
    | otherwise = sizeOf ctx facts arg

-- | Get how many elements a pointer has left, if we know all of them and not
-- just that there are at least so many. That's so for an array of a fixed size
-- and for memory that the function allocated itself ('exactOrigins').
exactSize :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Lin
exactSize _ Unreached _ = Nothing
exactSize ctx facts e = mfilter (\l -> isJust (lowerLin (typedFacts ctx facts l) l)) (go e)
  where
    go x@(Fix node) = case node of
        ParenExpr y -> go y
        CastExpr ty y | sameElements ctx (typeOfDecl ty) (exprType ctx y) -> go y
        BinaryExpr a C.BopPlus b
            | pointerSide ctx facts a -> past a b
            | pointerSide ctx facts b -> past b a
        UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) -> past a i
        _ | Just v <- placeOf ctx x, Just (Pointer o (Size base)) <- Map.lookup v (fPointers facts), Set.member o (fcExact ctx) ->
              Just (base `linMinus` linVar (offsetVar v))
          | Just t <- resolveType (fcEnv ctx) <$> exprType ctx x, Range (Just n) (Just n') : _ <- ctDims t, n == n' -> Just (linConstant n)
        _ -> Nothing
    past a i = linMinus <$> go a <*> formOf ctx facts i

-- | Whether a pointer may have no element left, although we know how many it has.
mayBeAtEnd :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Bool
mayBeAtEnd ctx facts = maybe False (\l -> not (lowerLinAtLeast (typedFacts ctx facts l) 1 l)) . exactSize ctx facts

-- | Linear upper bounds of an integer expression after conversion to @to@.
convertedUpper :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> [Lin]
convertedUpper ctx facts to = upperForms facts . convertValue ctx facts to . intValue ctx facts

-- | Numeric range of an integer expression after conversion to @to@.
convertedRange :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Range
convertedRange ctx facts to = ivRange . convertValue ctx facts to . intValue ctx facts

-- | Return a tight upper bound for an expression converted to @to@. Only return
-- a bound strictly below both source and target type maxima to avoid huge
-- buffer requirements from type widths.
boundedMost :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Integer
boundedMost ctx facts to e = do
    most <- rHigh (convertedRange ctx facts to e)
    guard (and [ most < limit | Just t <- [ivType (intValue ctx facts e), to], Just limit <- [rHigh (itHolds t)] ])
    return most

-- | Reverse of 'placeNamed': rewrite canonical @target.rest@ back to
-- @p->rest@.
sourceNamed :: FunctionCtx Text -> Text -> Text
sourceNamed ctx v = fromMaybe v $ listToMaybe
    [ p <> "->" <> rest
    | (p, place) <- Map.toList (fcAliases ctx)
    , Just rest <- [T.stripPrefix (pathName place <> ".") v]
    ]

-- | Find the pairs that are copied with the struct value @e@. This leaves out
-- pairs behind a pointer in the struct.
pairsWithin :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Pair]
pairsWithin ctx e = case canonical ctx <$> pathOf e of
    Nothing -> []
    Just p  -> pairsTouching ctx
        [ n
        | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx))
        , q `isPartOf` p
        , Field _ : rest <- [drop (length (pathSteps p)) (pathSteps q)]
        , Deref `notElem` rest
        ]

-- | Find the pairs that a store to @lhs@ makes us forget. The store may change
-- the pointer to the struct, or @lhs@ may be another name for a field. We
-- trust the pair again after the store, so it must hold before. If @lhs@ is a
-- field of the pair itself, we check the pair later.
pairsLeftBy :: FunctionCtx Text -> C.Node (Lexeme Text) -> [Pair]
pairsLeftBy ctx lhs =
    [ pr
    | pr <- fcPairs ctx
    , let members = [ i | n <- prBuffer pr : prLength pr : toList (prCount pr) ++ toList (prOffset pr) ++ toList (prStride pr), Just i <- [Map.lookup n (fcPaths ctx)] ]
    , not (any (itself . piPath) members)
    , any hits members
    ]
  where
    at = canonical ctx <$> pathOf lhs
    hits = storeHits ctx lhs at
    -- Check whether @lhs@ is the field @q@ or a struct around it.
    itself q = case at of
        Just p | q `isPartOf` p -> all isField (drop (length (pathSteps p)) (pathSteps q))
        _                       -> False
    isField = \case
        Field _ -> True
        _       -> False

-- | Find the pairs in a struct if a statement takes the address of the struct.
-- We trust the pairs again after that ('addressTaken'), so they must hold
-- before.
pairsAddressed :: FunctionCtx Text -> C.Node (Lexeme Text) -> [(C.Node (Lexeme Text), [Pair])]
pairsAddressed ctx stmt =
    [ (x, pairsTouching ctx [ n | n <- partsOf ctx p, null (pathSteps p) || Just n /= placeName ctx p ])
    | Fix (UnaryExpr C.UopAddress x) <- addressesIn ctx stmt
    , Just p <- [canonical ctx <$> pathOf x]
    ]

-- | A check failure discovered during buffer size analysis.
data Failure = Failure
    { flLoc         :: Maybe (Lexeme Text)
    , flKind        :: FailureKind
    , flKnown       :: Maybe Integer
    , flRequirement :: Maybe (Text, Integer)
      -- ^ Variable constraining the check and the minimum value required for
      -- it.
    , flDeficit     :: Maybe (Lin, Lin)
      -- ^ @(availableSize, requiredSize)@ as linear expressions, used to infer
      -- buffer requirements on caller-supplied parameters ('sizeName').
    }

-- | Classification of a buffer-size or safety check failure.
data FailureKind
    = TooShort Text Int Integer
      -- ^ Argument @i@ (1-based) to @f@ lacks the required element count
      -- ('ArgumentTooShort').
    | TooSmall Text Int Integer
      -- ^ Integer argument @i@ (1-based) to @f@ is below the required minimum
      -- ('ArgumentTooSmall').
    | TooBig Text Int Integer
      -- ^ Integer argument @i@ (1-based) to @f@ exceeds the allowed maximum
      -- ('ArgumentTooBig').
    | PointsTooHigh Text Int Integer
      -- ^ Argument @i@ (1-based) to @f@ points to an integer exceeding the
      -- allowed maximum ('PointeeTooBig').
    | Unbalanced Text [(Integer, Int)] Integer
      -- ^ Linear combination of 1-based integer arguments to @f@ plus constant
      -- @c@ may be negative ('ArgumentsUnbalanced').
    | ShorterThanLength Text Int Int (Maybe Integer)
      -- ^ Buffer argument @i@ to @f@ may be shorter than length argument @j@
      -- (with optional upper bound on @j@) ('ArgumentShorterThanLength').
    | ShorterThanNeeded Text Int (Maybe Integer)
      -- ^ Buffer argument @i@ to @f@ may be shorter than required (with
      -- optional upper bound on required size) ('ArgumentShorterThanNeeded').
    | EachShorterThanNeeded Text Int (Maybe Integer)
      -- ^ Pointer array arg @i@ to @f@ may hold buffers shorter than needed,
      -- with an optional upper bound ('PointersShorterThanNeeded').
    | PairShorterThanLength Pair (Maybe Integer)
      -- ^ Paired buffer may be shorter than its length field (with optional
      -- upper bound on length) ('BufferShorterThanLength').
    | CountOverCapacity Text Text
      -- ^ Count field may exceed the paired capacity field
      -- ('CountAboveCapacity').
    | AssertFails Text
      -- ^ Assertion condition cannot be proved ('AssertMayFail').
    | PreconditionFails Text Text
      -- ^ Entry assertion precondition of @f@, instantiated with call
      -- arguments, cannot be proved ('PreconditionMayFail').
    | ToUnsigned Text Text Range
      -- ^ Possibly signed @what@ converted to unsigned @ty@ may be negative
      -- ('NegativeToUnsigned').
    | ToSigned Text Text Range
      -- ^ Unsigned expression @what@ converted to signed type @ty@ may exceed
      -- @ty@'s maximum ('TooBigForSigned').
    | OutOfBounds Text Text Range
      -- ^ Index @ix@ into @arr@ (range @r@) may exceed bounds
      -- ('IndexOutOfBounds').
    | MovedPast Text Text Range
      -- ^ Pointer @ptr@ advanced by @by@ (range @r@) may pass the buffer end
      -- ('PointerPastEnd').
    | Overflows (Maybe Integer) (Maybe Integer) Integer Integer
      -- ^ Signed arithmetic result @[lo, hi]@ may overflow type bounds
      -- @[least, most]@ ('SignedOverflow').
    | MadeForMore Text Text
      -- ^ The object may have more channels than the field says.
    | TooSmallFor Text Text
      -- ^ The memory from the call @what@ is too small for one @ty@.
    | DivByZero Text
      -- ^ Divisor may be zero ('DivisionByZero').
    | DivOverflow Text
      -- ^ Signed division or remainder may overflow ('DivisionOverflow').
    | BadShift Text Range Integer
      -- ^ Shift count or operand is out of range for @width@ bits, or signed
      -- left shift may overflow ('InvalidShift').
    | HeldOutOfBounds Text Text Text Range
      -- ^ Value @v@ (range @r@) inserted into lookup table @t@ may be out of
      -- bounds for buffer @b@ ('HeldIndexOutOfBounds').
    | HeldUnfollowed Text Text Text
      -- ^ Table @t@ (for buffer @b@) goes somewhere untracked, named @f@ when
      -- it's a call and empty otherwise ('HeldNotFollowed').
    | HeldShrinks Text Text Text
      -- ^ Buffer @b@ length @l@ may shrink while lookup table @t@ still stores
      -- indices into @b@ ('HeldBufferShrinks').

failureError :: FilePath -> Failure -> ErrorInfo p
failureError file fl =
    ErrorInfo (flLoc fl) [InFile file] err []
  where
    u = unscopeStatic
    err = case flKind fl of
        TooShort f i needed            -> ArgumentTooShort (u f) i needed (flKnown fl)
        TooSmall f i needed            -> ArgumentTooSmall (u f) i needed (flKnown fl)
        TooBig f i most                -> ArgumentTooBig (u f) i most (flKnown fl)
        PointsTooHigh f i most         -> PointeeTooBig (u f) i most (flKnown fl)
        Unbalanced f terms c           -> ArgumentsUnbalanced (u f) terms c (flKnown fl)
        ShorterThanLength f i j most   -> ArgumentShorterThanLength (u f) i j (flKnown fl) most
        ShorterThanNeeded f i most     -> ArgumentShorterThanNeeded (u f) i (flKnown fl) most
        EachShorterThanNeeded f i most -> PointersShorterThanNeeded (u f) i (flKnown fl) most
        PairShorterThanLength pr most  -> BufferShorterThanLength (u (prBuffer pr)) (u (prLength pr)) (flKnown fl) most
        CountOverCapacity c capacity   -> CountAboveCapacity (u c) (u capacity)
        HeldOutOfBounds v t b r        -> HeldIndexOutOfBounds (u v) (u t) (u b) (rLow r) (rHigh r)
        HeldUnfollowed f t b           -> HeldNotFollowed (u f) (u t) (u b)
        HeldShrinks l t b              -> HeldBufferShrinks (u l) (u t) (u b)
        Overflows lo hi least most     -> SignedOverflow lo hi least most
        DivByZero what                 -> DivisionByZero (u what)
        DivOverflow what               -> DivisionOverflow (u what)
        BadShift what r width          -> InvalidShift (u what) (rLow r) (rHigh r) width
        AssertFails cond               -> AssertMayFail (u cond)
        PreconditionFails f cond       -> PreconditionMayFail (u f) (u cond)
        OutOfBounds arr ix r           -> IndexOutOfBounds (u arr) (u ix) (flKnown fl) (rLow r) (rHigh r)
        MovedPast ptr by r             -> PointerPastEnd (u ptr) (u by) (flKnown fl) (rLow r) (rHigh r)
        MadeForMore what n             -> CustomError (u what <> " may have been made for more than " <> u n)
        TooSmallFor what ty            -> CustomError (u what <> " is too small for a " <> ty)
        ToUnsigned what ty r           -> NegativeToUnsigned (u what) ty (rLow r)
        ToSigned what ty r             -> TooBigForSigned (u what) ty (rHigh r)

-- | Which checks 'checkStmtWith' should run. Summary rounds rely on the
-- invariant that 'CheckAll'-only checks never populate 'flRequirement' or
-- 'flDeficit', and 'CheckDeficits'-only checks never populate 'flRequirement'.
data CheckMode
    = CheckAll
    | CheckDeficits
    | CheckRequirements

-- | Collect all buffer-size, bounds, conversion, assertion, and pair-invariant
-- failures in a statement.
checkStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
checkStmt _ Unreached _ = []
checkStmt ctx facts stmt
    | isAssumed stmt = []
    | otherwise = checkStmtWith CheckAll ctx facts (evaluatedWithFacts ctx facts stmt) stmt

-- | Collect only the failures that can produce interprocedural summary
-- requirements ('flRequirement', and 'flDeficit' when @direct@ is 'True'),
-- reusing precomputed 'evaluatedWithFacts'.
checkStmtSummary :: Bool -> FunctionCtx Text -> Facts -> [(Facts, Bool, C.Node (Lexeme Text))] -> C.Node (Lexeme Text) -> [Failure]
checkStmtSummary _ _ Unreached _ _ = []
checkStmtSummary direct ctx facts evaluated stmt
    | isAssumed stmt = []
    | otherwise = checkStmtWith (if direct then CheckDeficits else CheckRequirements) ctx facts evaluated stmt

checkStmtWith :: CheckMode -> FunctionCtx Text -> Facts -> [(Facts, Bool, C.Node (Lexeme Text))] -> C.Node (Lexeme Text) -> [Failure]
checkStmtWith mode ctx facts evaluated stmt =
    (if includeDeficits then assertFailures ctx facts stmt else [])
    ++ (if includeErrors then heldFailures ctx evaluated stmt else [])
    ++ concat [ callFailuresWith mode ctx fs (f, args) | (fs, _, Fix (FunctionCall f args)) <- evaluated ]
    ++ (if includeDeficits then
        concat [ indexFailures ctx fs a i addr | (fs, addr, Fix (ArrayAccess a i)) <- evaluated ]
        -- Dereferences (@*p@ and @p->f@) of a buffer with a known size must be
        -- in bounds (at least 1 element remaining, or 0 for @&(*p)@).
        ++ concat [ derefFailures fs (unParen p) addr | (fs, addr, Fix (UnaryExpr C.UopDeref p)) <- evaluated ]
        ++ concat [ derefFailures fs (unParen p) False | (fs, _, Fix (PointerAccess p _)) <- evaluated ]
        -- We don't know the sizes of pointers in an array, and assume that they
        -- point to something. So one that was moved to the end can't go there.
        ++ concat [ indexFailures ctx fs p zeroNode False
                  | (fs, _, e) <- evaluated, p <- putInArray e, Just (_, off, _) <- [cursorOf ctx fs p], not (atStart fs off), mayBeAtEnd ctx fs p ]
        -- Pointer addition/increment (@p + i@, @p += i@, @++p@) must stay
        -- within @[0, size]@.
        ++ concat [ map moved (indexFailures ctx fs p i True)
                  | (fs, _, Fix (BinaryExpr a C.BopPlus b)) <- evaluated
                  , (p, i) <- [ (a, b) | pointerSide ctx fs a ] ++ [ (b, a) | not (pointerSide ctx fs a), pointerSide ctx fs b ] ]
        ++ concat [ map moved (indexFailures ctx fs lhs rhs True)
                  | (fs, _, Fix (AssignExpr lhs C.AopPlus rhs)) <- evaluated
                  , pointerSide ctx fs lhs ]
        ++ concat [ map moved (indexFailures ctx fs x oneNode True)
                  | (fs, _, Fix (UnaryExpr C.UopIncr x)) <- evaluated
                  , pointerSide ctx fs x ]
        else [])
    ++ (if includeErrors then
        -- Pointer subtraction/decrement (@p - i@, @p -= i@, @--p@) must stay
        -- within @[0, size]@.
        concat [ minusFailures fs a b
               | (fs, _, Fix (BinaryExpr a C.BopMinus b)) <- evaluated
               , pointerSide ctx fs a, not (pointerSide ctx fs b) ]
        ++ concat [ minusFailures fs lhs rhs
                  | (fs, _, Fix (AssignExpr lhs C.AopMinus rhs)) <- evaluated
                  , pointerSide ctx fs lhs ]
        ++ concat [ minusFailures fs x oneNode
                  | (fs, _, Fix (UnaryExpr C.UopDecr x)) <- evaluated
                  , pointerSide ctx fs x ]
        ++ concat [ conversionFailures ctx fs (typeOfDecl ty) (showNodePlain ty) e | (fs, _, Fix (CastExpr ty e)) <- evaluated, not (modularDifference ctx (typeOfDecl ty) e) ]
        ++ [ Failure (getLexeme e) (TooSmallFor (showNodePlain e) (ctName element)) Nothing Nothing Nothing
           | (fs, _, Fix (CastExpr ty e)) <- evaluated
           , Fix (FunctionCall (Fix (VarExpr (L _ _ f))) args) <- [stripped e], Map.notMember f (fcTypes ctx)
           , Just positions <- [Map.lookup f (envAllocSizes (fcEnv ctx))]
           , let target = resolveType (fcEnv ctx) (typeOfDecl ty)
                 element = elementOf target
           , ctPointers target == 1, null (ctDims target), not (isByteType (fcEnv ctx) element)
           , Just least <- [rLow (typeBytes (fcEnv ctx) element)]
           , Just most <- [product <$> traverse (\i -> listToMaybe (drop (i - 1) args) >>= rHigh . rangeOf ctx fs) positions]
           , most < least ]
        -- Implicit conversions in assignments (plain and compound), call
        -- arguments, returns, variable initialisers, and compound literals.
        ++ concat [ conversionFailures ctx fs t (ctName t) rhs | (fs, _, Fix (AssignExpr lhs C.AopEq rhs)) <- evaluated, Just t <- [exprType ctx lhs] ]
        ++ concat [ conversionFailures ctx fs t (ctName t) (Fix (BinaryExpr lhs bop rhs))
                  | (fs, _, Fix (AssignExpr lhs op rhs)) <- evaluated
                  , Just bop <- [assignToBinOp op]
                  , not (pointerSide ctx fs lhs)
                  , Just t <- [exprType ctx lhs]
                  , isJust (integerType (fcEnv ctx) t) ]
        ++ concat [ initConversions fs (typeOfDecl ty) [] e | (fs, _, Fix (CompoundLiteral ty e)) <- evaluated ]
        ++ concat [ conversionFailures ctx fs (paramType param) (ctName (paramType param)) arg
                  | (fs, _, Fix (FunctionCall f args)) <- evaluated
                  , Just (_, sig) <- [signatureOf ctx f]
                  , (Just param, arg) <- zip (sigParams sig) args ]
        ++ case unFix stmt of
            Return (Just e) | Just (L _ _ name) <- fcLoc ctx, Just sig <- Map.lookup name (envFunctions (fcEnv ctx)) ->
                conversionFailures ctx facts (sigReturn sig) (ctName (sigReturn sig)) e
            VarDeclStmt (Fix (VarDecl ty _ ds)) (Just e) -> initConversions facts (typeOfDecl ty) ds e
            VLA _ _ size -> conversionFailures ctx facts (CType "size_t" 0 []) "size_t" size
            _ -> []
        else [])
    -- Check buffer/length pairs at visibility boundaries: pairs reachable by
    -- calls, outliving pairs rooted at variables about to be overwritten or
    -- declared again (in a loop, or in another block with the same name), those
    -- a store reaches by another way ('pairsLeftBy'), pairs in a struct if a
    -- statement takes the address ('pairsAddressed'), pairs in a struct that is
    -- copied (the copy is trusted like any other struct), and all outliving
    -- pairs on function return.
    ++ (if checkPairsBoundary then
        concat [ checkPairsWith includeErrors ctx facts (getLexeme f) prs | (f, prs) <- called ]
        ++ concat [ checkPairsWith includeErrors ctx facts (Just l) (unseen (filter prOutlives (pairsTouching ctx (pathsWith ctx v))))
                  | l@(L _ _ v) <- declared ++ concatMap assigned exprs ]
        ++ concat [ checkPairsWith includeErrors ctx facts (getLexeme lhs) (unseen (pairsLeftBy ctx lhs)) | lhs <- concatMap changedPlace exprs ]
        ++ concat [ checkPairsWith includeErrors ctx facts (getLexeme x) (unseen prs) | (x, prs) <- pairsAddressed ctx stmt ]
        ++ concat [ checkPairsWith includeErrors ctx facts (getLexeme e) (unseen (filter (not . atReturn) (pairsWithin ctx e))) | e <- concatMap copiedFrom copied ]
        ++ case unFix stmt of
            Return mExpr -> checkPairsWith includeErrors ctx facts ((mExpr >>= getLexeme) <|> fcLoc ctx) (unseen (filter prOutlives (fcPairs ctx)))
            _            -> []
        else [])
    ++ (if includeErrors then
        -- Members of pairs we have no path for can't wait for such a boundary.
        concat [ untrackedFailures ctx fs lhs value | (fs, _, n) <- evaluated, (lhs, value) <- memberStores n ]
        -- We only track the array elements that the function names, so we check
        -- the pairs in the others where they start.
        ++ concat [ startFailures ctx facts part | part <- structsStarted ctx stmt, spInArray part ]
        else [])
  where
    includeErrors = case mode of { CheckAll -> True; _ -> False }
    includeDeficits = case mode of { CheckRequirements -> False; _ -> True }
    checkPairsBoundary = (includeErrors && not (null (fcPairs ctx))) || (includeDeficits && any (isJust . prCount) (fcPairs ctx))
    exprs = statementExprs stmt
    zeroNode = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))
    oneNode = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "1"))
    initConversions fs ty ds e = go (length ds) ty e
      where
        env = fcEnv ctx
        go extra ty' x =
            let t = resolveType env ty'
                dims = extra + length (ctDims t)
            in case unFix x of
                InitialiserList es
                    | dims > 0 ->
                        let t' = if extra > 0 then ty' else t { ctDims = drop 1 (ctDims t) }
                        in concatMap (go (max 0 (extra - 1)) t') es
                    | ctPointers t == 0
                    , Just order <- Map.lookup (ctName t) (envFieldOrder env)
                    , Just fields <- Map.lookup (ctName t) (envStructs env) ->
                        concat [ go 0 ft e' | (f, e') <- zip order es, Just ft <- [Map.lookup f fields] ]
                    | otherwise -> []
                _ | dims == 0 -> conversionFailures ctx fs ty' (ctName ty') x
                  | otherwise -> []
    derefFailures fs p addr = case sizeOf ctx fs p of
        Just NullPointer -> []
        Just _           -> indexFailures ctx fs p zeroNode addr
        Nothing          -> []
    minusFailures fs p i = case cursorOf ctx fs p of
        Just (_, _, NullPointer) -> []
        Just (_, off, Size base) ->
            let staysAfterStart = holdsLength fs (Just (Size off)) (formOf ctx fs i) r
                staysBeforeEnd = maybe False (>= 0) (rLow r)
                    || holdsLength fs (Just (Size (base `linMinus` off))) (linScale (-1) <$> formOf ctx fs i) negR
                known = max 0 <$> lowerLin fs (base `linMinus` off)
            in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
               | not (staysAfterStart && staysBeforeEnd) ]
        Just (_, off, Strided _ base) ->
            let staysAfterStart = holdsLength fs (Just (Size off)) (formOf ctx fs i) r
                staysBeforeEnd = maybe False (>= 0) (rLow r)
                known = max 0 <$> lowerLin fs base
            in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
               | not (staysAfterStart && staysBeforeEnd) ]
        Nothing -> case sizeOf ctx fs p of
            Just NullPointer -> []
            Just sz ->
                let staysAfterStart = maybe False (<= 0) (rHigh r)
                    staysBeforeEnd = maybe False (>= 0) (rLow r)
                        || holdsLength fs (Just sz) (linScale (-1) <$> formOf ctx fs i) negR
                    known = max 0 <$> lowerBound fs sz
                in [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) known Nothing Nothing
                   | not (staysAfterStart && staysBeforeEnd) ]
            Nothing ->
                [ Failure (getLexeme p) (MovedPast (showNodePlain (unParen p)) byName negR) Nothing Nothing Nothing
                | r /= exactly 0 ]
      where
        r = rangeOf ctx fs i
        negR = rangeArith C.BopMinus (exactly 0) r
        byName = "-" <> showNodePlain (unParen i)
    moved fl = case flKind fl of
        OutOfBounds p i r -> fl { flKind = MovedPast p i r }
        _                 -> fl
    called = [ (f, pairsTouching ctx (callReach ctx call)) | call@(f, _) <- callsIn exprs ]
    unseen = filter (`notElem` concatMap snd called)
    declared = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ l _)) _ -> [l]
        _                                   -> []
    assigned (Fix n) = case n of
        AssignExpr (Fix (VarExpr l)) _ _      -> [l]
        UnaryExpr C.UopIncr (Fix (VarExpr l)) -> [l]
        UnaryExpr C.UopDecr (Fix (VarExpr l)) -> [l]
        _                                     -> []
    -- Find the pointers that go into an array of pointers.
    putInArray e = case unFix e of
        AssignExpr (Fix (ArrayAccess a _)) C.AopEq rhs | maybe False (pointerArray (fcEnv ctx)) (exprType ctx a) -> [unParen rhs]
        InitialiserList es
            | VarDeclStmt (Fix (VarDecl _ (L _ _ v) [_])) (Just ini) <- unFix stmt, ini == e
            , maybe False (pointerArray (fcEnv ctx)) (Map.lookup v (fcTypes ctx)) -> map unParen es
        _ -> []
    -- Find the places that @n@ stores to and the new value if we know it.
    memberStores n = case unFix n of
        AssignExpr lhs C.AopEq rhs -> [(lhs, Just rhs)]
        AssignExpr lhs op rhs      -> [(lhs, (\bop -> Fix (BinaryExpr lhs bop rhs)) <$> assignToBinOp op)]
        UnaryExpr C.UopIncr x      -> [(x, Just (Fix (BinaryExpr x C.BopPlus oneNode)))]
        UnaryExpr C.UopDecr x      -> [(x, Just (Fix (BinaryExpr x C.BopMinus oneNode)))]
        UnaryExpr C.UopAddress x   -> [(x, Nothing)]
        _                          -> []
    -- Places other than plain variables (see 'assigned') that are stored to.
    changedPlace (Fix n) = filter (not . isVar) $ case n of
        AssignExpr lhs _ _    -> [lhs]
        UnaryExpr C.UopIncr x -> [x]
        UnaryExpr C.UopDecr x -> [x]
        _                     -> []
    isVar e = case unFix (unParen e) of
        VarExpr{} -> True
        _         -> False
    -- Find the values that are stored or returned or passed to a function.
    copied = [ rhs | Fix (AssignExpr _ C.AopEq rhs) <- exprs ]
        ++ concatMap snd (callsIn exprs)
        ++ case unFix stmt of
            VarDeclStmt _ (Just e) -> [e]
            Return (Just e)        -> [e]
            _                      -> []
    copiedFrom e = case unFix e of
        ParenExpr x         -> copiedFrom x
        TernaryExpr _ a b   -> copiedFrom a ++ copiedFrom b
        InitialiserList es  -> concatMap copiedFrom es
        CompoundLiteral _ x -> copiedFrom x
        _                   -> [e]
    -- A return checks the outliving pairs already.
    atReturn pr = case unFix stmt of
        Return{} -> prOutlives pr
        _        -> False

-- | Build an AST expression for a lookup table's element-count field (paired
-- with 'hiArray'), starting from any field access on the enclosing struct.
tableCount :: FunctionCtx Text -> C.Node (Lexeme Text) -> HeldIndex -> Maybe (C.Node (Lexeme Text))
tableCount ctx x hi = do
    let table = sibling x (hiField hi)
    t <- resolveType (fcEnv ctx) <$> exprType ctx table
    c <- listToMaybe [ c | pr <- Map.findWithDefault [] (ctName t) (envPairs (fcEnv ctx)), fpBuffer pr == hiArray hi, Just c <- [fpCount pr] ]
    let name = L (C.AlexPn 0 0 0) C.IdVar c
    Just (Fix (if ctPointers t == 0 then MemberAccess table name else PointerAccess table name))

-- | Check lookup-table invariants in a statement: inserted indices must be in
-- bounds, the table must not escape or be overwritten untracked, and indexed
-- buffers must not shrink while the table is non-empty.
heldFailures :: FunctionCtx Text -> [(Facts, Bool, C.Node (Lexeme Text))] -> C.Node (Lexeme Text) -> [Failure]
heldFailures ctx evaluated stmt
    | null (envHeldIndexes (fcEnv ctx)) = []
    | otherwise =
    concat [ puts fs fe args | (fs, _, Fix (FunctionCall fe args)) <- evaluated ]
    ++ [ failure (getLexeme e) (HeldUnfollowed "" (showNodePlain x) (buffer x hi))
       | (_, _, e@(Fix (UnaryExpr C.UopAddress x))) <- evaluated
       , e `notElem` given
       , Just (f, tables) <- [tableField ctx x]
       , hi <- tables, hiField hi == f ]
    ++ [ failure (getLexeme lhs) (HeldUnfollowed "" (showNodePlain x) (buffer x hi))
       | (_, _, Fix (AssignExpr lhs _ _)) <- evaluated
       , x <- subnodes lhs
       , Just (f, tables) <- [tableField ctx x]
       , hi <- tables, hiField hi == f ]
    ++ [ failure (getLexeme a) (HeldUnfollowed "" (showNodePlain x) (buffer x hi))
       | (_, _, n) <- evaluated
       , (a, x, hi) <- lentIndices n ]
    -- An initialiser list may set a table to anything, for example a copy of a
    -- table that belongs to another buffer.
    ++ [ failure (spLoc part) (HeldUnfollowed "" (spName part <> "." <> hiField hi) (spName part <> "." <> hiBuffer hi))
       | part <- structsStarted ctx stmt
       , hi <- envHeldIndexes (fcEnv ctx), hiStruct hi == spStruct part
       , maybe True (\fields -> not (null [ () | (f, _, Just e) <- fields, f == hiField hi, not (zeroInitialiser e) ])) (spGiven part) ]
    ++ [ failure (getLexeme x) (HeldShrinks (showNodePlain x) (showNodePlain (sibling x (hiField hi))) (buffer x hi))
       | (fs, _, n) <- evaluated
       , Just (x, grows) <- [changedLength fs n]
       , Just (l, tables) <- [tableField ctx x]
       , hi <- tables, hiLength hi == l
       , not grows
       , not (emptied fs x hi) ]
  where
    -- An empty lookup table (count == 0) holds no indices; shrinking is safe.
    emptied fs x hi = maybe False (\count -> rangeOf ctx fs count == exactly 0) (tableCount ctx x hi)
    given = [ a | (_, _, Fix (FunctionCall _ args)) <- evaluated, a <- args ]
    failure loc kind = Failure loc kind Nothing Nothing Nothing
    buffer x hi = showNodePlain (sibling x (hiBuffer hi))
    -- Find where something else may write to the index array of a table. We
    -- allow reading an element, a null test and copying from the array.
    lentIndices (Fix n) = case n of
        ParenExpr _                                                        -> []
        CastExpr _ _                                                       -> []
        ArrayAccess _ i                                                    -> indexArray i
        AssignExpr _ _ rhs                                                 -> indexArray rhs
        BinaryExpr _ op _ | op `elem` [C.BopEq, C.BopNe, C.BopAnd, C.BopOr] -> []
        UnaryExpr C.UopNot _                                               -> []
        UnaryExpr C.UopAddress x                                           -> indexElement x ++ indexArray x
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr]                    -> indexElement x ++ indexArray x
        FunctionCall (Fix (VarExpr (L _ _ g))) args
            | g `elem` ["memcpy", "memmove"] -> concatMap indexArray (take 1 args)
            | g == "memcmp"                -> []
        _                                                                  -> concatMap indexArray (toList n)
    indexElement x = case unFix (stripped x) of
        ArrayAccess a _ -> indexArray a
        _               -> []
    indexArray a = case unFix (stripped a) of
        MemberAccess x (L _ _ f)  -> tablesAt a x f
        PointerAccess x (L _ _ f) -> tablesAt a x f
        _                         -> []
    tablesAt a x e = [ (a, x, hi) | Just (f, tables) <- [tableField ctx x], hi <- tables, hiField hi == f, hiArray hi == e ]
    -- Modified lvalue paired with whether the update is non-decreasing.
    changedLength fs (Fix n) = case n of
        AssignExpr lhs C.AopEq rhs -> Just (lhs, noSmaller fs lhs rhs)
        AssignExpr lhs C.AopPlus rhs -> Just (lhs, noSmaller fs lhs (Fix (BinaryExpr lhs C.BopPlus rhs)))
        AssignExpr lhs _ _ -> Just (lhs, False)
        UnaryExpr C.UopIncr x -> Just (x, noSmaller fs x (Fix (BinaryExpr x C.BopPlus one)))
        UnaryExpr C.UopDecr x -> Just (x, False)
        UnaryExpr C.UopAddress x -> Just (x, False)
        _ -> Nothing
    -- Check whether a new value is at least the old one after the conversion to
    -- the type of the place.
    noSmaller fs lhs e = fromMaybe False $ do
        old <- placeOf ctx lhs
        t <- exprType ctx lhs >>= integerType (fcEnv ctx)
        let fs' = withRange ctx old fs
        return (any (\l -> provedNonNegative fs' (l `linMinus` linVar old)) (lowerForms (convertRelated ctx fs' (Just t) (intValue ctx fs' e))))
    one = Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "1"))
    -- Check calls receiving @&table@: verify inserted index arguments against
    -- each indexed buffer's length, or reject calls not summarised in
    -- 'envHeldPuts'.
    puts fs fe args =
        [ fl
        | (i, Fix (UnaryExpr C.UopAddress x)) <- zip [0 ..] (map unParen args)
        , Just (f, tables) <- [tableField ctx x]
        , hi <- tables, hiField hi == f
        , fl <- case fe of
            Fix (VarExpr (L _ _ g)) | Just ps <- Map.lookup g (envHeldPuts (fcEnv ctx)) >>= Map.lookup (i, hiArray hi) ->
                [ failure (getLexeme v) (HeldOutOfBounds (showNodePlain v) (showNodePlain x) (buffer x hi) r)
                | j <- ps
                , Just v <- [lookup j (zip [0 ..] args)]
                , let given' = convertRelated ctx fs (signatureOf ctx fe >>= \(_, sig) -> paramInt (fcEnv ctx) sig j) (intValue ctx fs v)
                      r = ivRange given'
                      inBounds = maybe False (>= 0) (rLow r) && case heldLength ctx x hi of
                          Just len -> holdsLength fs (Just (Size (linVar len))) ((`linPlus` linConstant 1) <$> exactForm given') (rangeArith C.BopPlus r (exactly 1))
                          Nothing  -> False
                , not inBounds ]
            _ -> [ failure (getLexeme fe) (HeldUnfollowed (showNodePlain fe) (showNodePlain x) (buffer x hi)) ]
        ]

-- | Walk evaluated subexpressions of a statement with path-sensitive 'Facts'
-- narrowed across @&&@, @||@, and @?:@, tracking address-of context (@&@)
-- and prepending @f addr facts expr@ at each node.
walkEvalFacts :: FunctionCtx Text -> (Bool -> Facts -> C.Node (Lexeme Text) -> [a] -> [a]) -> Facts -> C.Node (Lexeme Text) -> [a]
{-# INLINE walkEvalFacts #-}
walkEvalFacts ctx f facts0 e0 = go False facts0 e0 []
  where
    go _ Unreached _ rest = rest
    go addr facts e rest = stepEval rest (\c -> go False facts c rest)
        (\truth a b -> f addr facts e (go False facts a (go False (tested ctx truth a facts) b rest)))
        (\c a b -> f addr facts e (go False facts c (go addr (tested ctx True c facts) a (go addr (tested ctx False c facts) b rest))))
        (\(Fix node) -> case node of
            UnaryExpr C.UopAddress x -> f addr facts e (go True facts x rest)
            ParenExpr x              -> f addr facts e (go addr facts x rest)
            FunctionCall _ args      -> f addr (received args) e (foldr (go False facts) rest node)
            _                        -> f addr facts e (foldr (go False facts) rest node))
        e
      where
        -- A function starts after its arguments were evaluated. The value of an
        -- argument may still be from before another argument changed it.
        received args = case filter (not . changesNothing) args of
            []      -> facts
            changes ->
                let after = List.foldl' (\fs -> transferStmt ctx fs . Fix . ExprStmt) facts changes
                in if after == facts then facts else joinFacts (sizeHints ctx) facts after

-- | Get the facts after a test with the given result in the evaluation order of
-- C. This includes any changes made in the test.
tested :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
tested _ _ _ Unreached = Unreached
tested ctx truth e facts
    | changesNothing e = narrow ctx truth e facts
    | otherwise = case unFix e of
        ParenExpr x             -> tested ctx truth x facts
        UnaryExpr C.UopNot x    -> tested ctx (not truth) x facts
        BinaryExpr a C.BopAnd b -> short True a b
        BinaryExpr a C.BopOr b  -> short False a b
        _                       -> narrowAfter ctx truth e (transferStmt ctx facts e)
  where
    -- The second operand only runs if the first one has the result @go@.
    short go a b
        | truth == go = second
        | otherwise   = joinFacts (sizeHints ctx) (tested ctx truth a facts) second
      where second = tested ctx truth b (tested ctx go a facts)

-- | Evaluated subexpressions of a statement (skipping unevaluated @sizeof@
-- operands), paired with path-sensitive 'Facts' and a flag indicating
-- address-of context (under @&@, where one-past-the-end indexing is valid).
evaluatedWithFacts :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(Facts, Bool, C.Node (Lexeme Text))]
evaluatedWithFacts ctx = walkEvalFacts ctx (\addr fs e rest -> (fs, addr, e) : rest)

-- | Check that index @i@ into buffer @a@ is non-negative and strictly less
-- than the buffer's element count (or @<=@ when @addr@ is 'True').
indexFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> C.Node (Lexeme Text) -> Bool -> [Failure]
indexFailures ctx facts a i addr =
    [ Failure (getLexeme a) (OutOfBounds (showNodePlain a) (showNodePlain i) r) (max 0 <$> (size >>= lowerBound facts)) Nothing deficit
    | not (nonNegative && fits) ]
  where
    r = rangeOf ctx facts i
    size = sizeOf ctx facts a
    nonNegative = maybe False (>= 0) (rLow r)
    past = if addr then 0 else 1 :: Integer
    needed = linPlus (linConstant past) <$> formOf ctx facts i
    fits = holdsLength facts size needed (rangeArith C.BopPlus r (exactly past))
        || maybe False (\s -> holdsLength (typedFacts ctx facts s) size needed (rangeArith C.BopPlus r (exactly past))) (sizeLin size)
        || stridesFit
    sizeLin (Just (Size s)) = Just s
    sizeLin _               = Nothing
    -- Address-of at @n@ strides into a strided buffer is valid when @n <= len@.
    stridesFit = case size of
        Just (Strided s l) | addr, Just (n, _) <- stridesOf ctx facts s i -> provedNonNegative facts (l `linMinus` n)
        _ -> False
    -- Infer a parameter buffer deficit: if an unsized pointer parameter @p@ is
    -- indexed below the following integer parameter @n@, require @n@ elements;
    -- otherwise require the index (or an upper bound on it) expressed in terms
    -- of function parameters.
    deficit = listToMaybe (
        [ (l', normalise facts (linVar n `linPlus` rest))
        | nonNegative
        , Just (Size l) <- [size]
        , Just need <- [needed]
        , let l' = normalise facts l
        , (p, n) <- zip (fcArgs ctx) (drop 1 (fcArgs ctx))
        , let sz = sizeName p
        , Map.lookup sz (linVars l') == Just 1
        , let rest = l' `linMinus` linVar sz
        , maybe False (isJust . integerType (fcEnv ctx)) (Map.lookup n (fcTypes ctx))
        , lowerLinAtLeast facts 0 (linVar n `linPlus` rest `linMinus` need)
        ] ++
        [ (l', need')
        | nonNegative
        , Just (Size l) <- [size]
        , let l' = normalise facts l
        , any (\p -> Map.lookup (sizeName p) (linVars l') == Just 1) (fcArgs ctx)
        , need <- maybeToList needed ++ [ linPlus (linConstant past) u | u <- upperForms facts (intValue ctx facts i) ]
        , need' <- let n' = normalise facts need in n' : inArgs ctx facts n'
        , not (Map.null (linVars need'))
        , all (`elem` fcArgs ctx) (Map.keys (linVars need'))
        ])

-- | Find the tightest non-constant linear upper bound on @l@ expressed purely
-- in terms of the function's parameters ('boundsIn'). Constants are excluded
-- so requirements stay symbolic unless explicitly bounded.
inArgs :: FunctionCtx Text -> Facts -> Lin -> [Lin]
inArgs ctx facts l
    | all own (Map.keys (linVars l)) = []
    | otherwise = take 1 (filter (not . Map.null . linVars) (boundsIn own facts (throughParams ctx facts l)))
  where
    own = (`elem` fcArgs ctx)

-- | Linear definition of @v@ from 'fDefs', if expressed purely in terms of
-- function parameters.
paramsSum :: FunctionCtx Text -> Facts -> Text -> Maybe Lin
paramsSum _ Unreached _ = Nothing
paramsSum ctx facts v = mfilter (all (`elem` fcArgs ctx) . Map.keys . linVars) (Map.lookup v (fDefs facts))

-- | Normalise a linear expression and substitute any variable with a
-- parameter-only definition ('paramsSum').
throughParams :: FunctionCtx Text -> Facts -> Lin -> Lin
throughParams ctx facts = substitute (\v -> fromMaybe (linVar v) (paramsSum ctx facts v)) . normalise facts

-- | Substitute call arguments for function parameters in an expression,
-- simplifying @(&x)->f@ to @x.f@ and @*&x@ to @x@.
putIn :: [(Text, C.Node (Lexeme Text))] -> C.Node (Lexeme Text) -> C.Node (Lexeme Text)
putIn given = go
  where
    go (Fix node) = case node of
        VarExpr (L _ _ v) | Just a <- lookup v given -> wrapped a
        PointerAccess x l | Just y <- addressOf (go x) -> Fix (MemberAccess y l)
        UnaryExpr C.UopDeref x | Just y <- addressOf (go x) -> y
        _ -> Fix (fmap go node)
    addressOf x = case unFix (unParen x) of
        UnaryExpr C.UopAddress y -> Just y
        _                        -> Nothing
    wrapped a = case unFix a of
        VarExpr{}       -> a
        LiteralExpr{}   -> a
        ParenExpr{}     -> a
        PointerAccess{} -> a
        MemberAccess{}  -> a
        ArrayAccess{}   -> a
        FunctionCall{}  -> a
        _               -> Fix (ParenExpr a)

-- | Get the parameter values of a function for the arguments of a call. An
-- integer gets a cast if the conversion to the parameter type can change it.
passedTo :: Env -> Map Text CType -> Text -> [Text] -> [C.Node (Lexeme Text)] -> [(Text, C.Node (Lexeme Text))]
passedTo env types f params args = zip params (zipWith given (maybe [] sigParams (Map.lookup f (envFunctions env)) ++ repeat Nothing) args)
  where
    given param a
        | Just ty <- paramType <$> param, to@(Just _) <- integerType env ty, not (kept to a) =
            Fix (CastExpr (Fix (TyUserDefined (L (C.AlexPn 0 0 0) C.IdSueType (ctName ty)))) (bracketed a))
        | otherwise = a
    bracketed a = case unFix a of
        VarExpr{} -> a
        _         -> Fix (ParenExpr a)
    kept to a = keepsValue from to (maybe id (intersectRange . itCanHold) from (envConstRange env a))
      where
        from = integerTypeOf env types a

-- | Get the type of an integer expression, before promotion. Returns 'Nothing'
-- for arithmetic, because we'd have to know the types of all its parts.
integerTypeOf :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Maybe IntType
integerTypeOf env types e = case unFix (unParen e) of
    LiteralExpr C.Int (L _ _ t)     -> literalType t
    LiteralExpr C.Bool _            -> bool
    LiteralExpr C.ConstId (L _ _ v) -> Map.lookup v (envConstTypes env)
    UnaryExpr C.UopMinus x          -> mfilter itSigned (promote <$> integerTypeOf env types x)
    UnaryExpr C.UopNot _            -> bool
    BinaryExpr _ op _
        | isJust (comparison op) || op `elem` [C.BopAnd, C.BopOr] -> bool
        | otherwise -> Nothing
    TernaryExpr{}                   -> Nothing
    _                               -> typeOfExpr env types e >>= integerType env
  where
    bool = Map.lookup "bool" intTypes

-- | Match intentional wraparound subtraction @(uintN_t)(a - b)@ where both
-- operands have that unsigned type (or are constants fitting in it), such as
-- sequence-number comparisons.
modularDifference :: FunctionCtx Text -> CType -> C.Node (Lexeme Text) -> Bool
modularDifference ctx ty e = case (unFix (unParen e), integerType env ty) of
    (BinaryExpr a C.BopMinus b, Just t) | not (itSigned t) -> all (\x -> ofType x || holdsConstant t x) [a, b]
    _                                                    -> False
  where
    env = fcEnv ctx
    ofType x = (resolveType env <$> exprType ctx (unParen x)) == Just (resolveType env ty)
    holdsConstant t x = case envConstRange env x of
        Range (Just k) (Just k') -> k == k' && isWithin k (itHolds t)
        _                        -> False
    isWithin k (Range lo hi) = maybe True (<= k) lo && maybe True (>= k) hi

-- | Check integer sign-changing conversions for value loss: signed to unsigned
-- when the value may be negative, and unsigned to signed when the value may
-- exceed the signed type's maximum.
conversionFailures :: FunctionCtx Text -> Facts -> CType -> Text -> C.Node (Lexeme Text) -> [Failure]
conversionFailures ctx facts ty written e =
    [ Failure (getLexeme e) (ToUnsigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , not (itSigned to)
    , Just from <- [ivType iv]
    , from /= to
    , itMayBeSigned from
    , not (maybe False (>= 0) (rLow (ivRange iv)))
    , not (maybe False (\l -> lowerLinAtLeast (typedFacts ctx facts l) 0 l) (exactForm iv))
    ] ++
    -- Unsigned-to-signed conversion must fit in the signed range guaranteed on
    -- every platform ('itHolds'), unless 'convertValue' recovers an exact form
    -- (e.g. round-tripping signed arithmetic performed in an unsigned type).
    [ Failure (getLexeme e) (ToSigned (showNodePlain e) written r) Nothing Nothing Nothing
    | Just to <- [integerType env ty]
    , itMayBeSigned to
    , Just from <- [ivType iv]
    , from /= to
    , not (itSigned from)
    , Just most <- [rHigh (itHolds to)]
    , not (maybe False (<= most) (rHigh (ivRange iv)))
    , not (maybe False (\l -> upperLinAtMost (typedFacts ctx facts l) most l) (exactForm iv))
    , isNothing (exactForm (convertValue ctx facts (Just to) iv))
    ]
  where
    env = fcEnv ctx
    iv = intValue ctx facts e
    -- Tighten range with relational inequalities (evaluated lazily on failure).
    r = relatedRange ctx facts iv

-- | Get the values that a variable can have.
varRange :: FunctionCtx Text -> Facts -> Text -> Range
varRange ctx facts v
    | Map.member v (fcPaths ctx) = placeRange ctx v facts
    | otherwise = rangeOf ctx facts (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v)))

-- | Get the number of bytes in the plane of a picture. We name the height after
-- one of the given variables if they are equal.
planeSize :: FunctionCtx Text -> Facts -> [Text] -> C.Node (Lexeme Text) -> Maybe Poly
planeSize ctx facts vars e = do
    (planes, a, part) <- planeOf ctx Libraries.plBuffers e
    ArrayAccess _ i <- Just (unFix (unParen e))
    stride <- placeOf ctx (Fix (ArrayAccess (sibling a (Libraries.plStrides planes)) i))
    height <- placeOf ctx (sibling a (Libraries.plHeight planes))
    let equal v = lowerLinAtLeast facts 0 (linVar v `linMinus` linVar height) && lowerLinAtLeast facts 0 (linVar height `linMinus` linVar v)
        rows = polyVar (fromMaybe height (find equal vars))
    Just (polyVar stride `polyTimes` polyQuot (rows `polyPlus` polyConst (part - 1)) part)

-- | Check whether a sum of products can't be negative here.
notNegative :: FunctionCtx Text -> Facts -> Poly -> Bool
notNegative ctx facts p = atLeast0 p
    || maybe False (lowerLinAtLeast facts 0) (polyLin p)
    -- We leave out a factor of all products that isn't negative.
    || or [ notNegative ctx facts rest | (v, rest) <- polyFactors p, atLeast0 (polyVar v) ]
  where
    atLeast0 = maybe False (>= 0) . rLow . polyRange (varRange ctx facts)

-- | Write the variables of a sum as what we know they're equal to.
valued :: Facts -> Poly -> Poly
valued facts p = fromMaybe p (polySubst (Just . linPoly . normalise facts . linVar) p)

linPoly :: Lin -> Poly
linPoly (Lin vars c) = foldr (\(v, k) -> polyPlus (polyConst k `polyTimes` polyVar v)) (polyConst c) (Map.toList vars)

-- | Get the number of elements in a buffer.
sizePoly :: Size -> Poly
sizePoly = \case
    Size l      -> linPoly l
    Strided s l -> polyVar s `polyTimes` linPoly l
    NullPointer -> polyConst 0

-- | Get a sum of products as a linear form if it's one.
polyLin :: Poly -> Maybe Lin
polyLin (Poly ts) = foldr (\(atoms, k) l -> linPlus <$> term atoms k <*> l) (Just (linConstant 0)) (Map.toList ts)
  where
    term atoms k = case atoms of
        []      -> Just (linConstant k)
        [Var v] -> Just (linScale k (linVar v))
        _       -> Nothing

-- | Convert an integer expression to a sum of products. The variables in it never
-- change, but a field only has this value now. Return 'Nothing' if an operation or
-- cast may change the value.
polyOfArg :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Poly
polyOfArg ctx facts = go True
  where
    env = fcEnv ctx
    go now e@(Fix node) = kept e =<< case node of
        ParenExpr x         -> go now x
        CastExpr _ x        -> go now x
        VarExpr (L _ _ v)
            | Just p <- go False =<< Map.lookup v (fcSettled ctx) -> Just p
            | Set.member v (fcParams ctx), Set.member v (fcSteady ctx) -> Just (polyVar v)
            | now, Set.notMember v (fcParams ctx), unchangeable ctx v -> Just (polyVar v)
        BinaryExpr a C.BopPlus b  -> polyPlus <$> go now a <*> go now b
        BinaryExpr a C.BopMinus b -> polyMinus <$> go now a <*> go now b
        BinaryExpr a C.BopMul b   -> polyTimes <$> go now a <*> go now b
        BinaryExpr a C.BopDiv b
            | Range (Just k) (Just k') <- envConstRange env b, k == k', k > 0 -> do
                x <- go now a
                guard (maybe False (>= 0) (rLow (polyRange (varRange ctx facts) x)))
                Just (polyQuot x k)
        _ | Range (Just k) (Just k') <- envConstRange env e, k == k' -> Just (polyConst k)
        _ | now, Just (n, _) <- trackedPath ctx e -> Just (polyVar n)
        _ -> Nothing
    kept e p = p <$ guard (keepsValue Nothing (ivType (intValue ctx facts e)) (polyRange (varRange ctx facts) p))

-- | Check callee parameter requirements, buffer sizes, and preconditions at a
-- call site. In 'CheckDeficits' mode, skips checks that never produce
-- 'flRequirement' or 'flDeficit'; in 'CheckRequirements' mode, runs only checks
-- that can produce 'flRequirement'.
callFailuresWith :: CheckMode -> FunctionCtx Text -> Facts -> Call -> [Failure]
callFailuresWith mode ctx facts = check
  where
    includeErrors = case mode of { CheckAll -> True; _ -> False }
    includeDeficits = case mode of { CheckRequirements -> False; _ -> True }
    env = fcEnv ctx
    check (f, args) = (if includeDeficits then byProduct f args else []) ++ case signatureOf ctx f of
        Nothing -> []
        Just (name, sig) ->
            let requires = obliged envRequires (Map.unionWith intersectRange) Map.empty name
            in [ Failure (getLexeme f) (TooShort name i needed) known (requirement size needed) (deficit size (linConstant needed))
               | (i, Just param, arg) <- zip3 [1 ..] (sigParams sig ++ repeat Nothing) args
               -- Use the dimension's upper bound so platform-dependent array
               -- sizes require enough elements on every platform.
               , Just needed <- [case ctDims (resolveType env (paramType param)) of
                                     (Range _ (Just n) : _) -> Just n
                                     _                      -> Nothing]
               -- Skip @nullptr@ arguments (checked separately for nullability).
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , not (case size of { Just (Size s) -> lowerLinAtLeast facts needed s; _ -> False })
               , let known = max 0 <$> (size >>= lowerBound facts)
               , maybe True (< needed) known
               ]
            -- Callee integer parameter lower/upper bounds ('envRequires').
            ++ [ Failure (getLexeme f) (TooSmall name (k + 1) needed) known (form >>= single needed) ((\l -> (normalise facts l, linConstant needed)) <$> form)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just needed <- [Map.lookup k requires >>= rLow]
               , let paramTy = param >>= integerType env . paramType
               , let known = rLow (convertedRange ctx facts paramTy arg)
               , let form = convertedForm ctx facts paramTy arg
               , maybe True (< needed) known
               , not (maybe False (\l -> lowerLinAtLeast facts needed l) form)
               ]
            ++ (if includeDeficits then
               [ Failure (getLexeme f) (TooBig name (k + 1) most) known Nothing ((\l -> (linConstant most, normalise facts l)) <$> listToMaybe uppers)
               | (k, arg, param) <- zip3 [0 ..] args (sigParams sig ++ repeat Nothing)
               , Just most <- [Map.lookup k requires >>= rHigh]
               , let paramTy = param >>= integerType env . paramType
               , let known = rHigh (convertedRange ctx facts paramTy arg)
               , let uppers = convertedUpper ctx facts paramTy arg
               , maybe True (> most) known
               , not (any (upperLinAtMost facts most) uppers)
               ] else [])
            -- Callee upper bounds on pointed-to integers ('envPointsAtMost').
            ++ (if includeErrors then
               [ Failure (getLexeme f) (PointsTooHigh name (k + 1) most) known Nothing Nothing
               | (k, most) <- Map.toList (obliged envPointsAtMost (Map.unionWith min) Map.empty name)
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let iv = intValue ctx facts (pointee arg)
                     known = rHigh (ivRange iv)
               , maybe True (> most) known
               , not (any (upperLinAtMost facts most) (upperForms facts iv))
               ]
            -- Callee linear relations on integer arguments ('envRelations').
            ++ [ Failure (getLexeme f) (Unbalanced name terms c) (made >>= lowerLin facts) Nothing Nothing
               | Lin vars c <- obliged envRelations (\a b -> nub (a ++ b)) [] name
               , let made = leastOf sig args (Lin vars c)
               , not (maybe False (lowerLinAtLeast facts 0) made)
               , let terms = [ (n, k + 1) | (v, n) <- Map.toList vars, Just k <- [parseParamIndex v] ]
               ] else [])
            ++ (if includeDeficits then
               [ Failure (getLexeme f) (ShorterThanLength name (i + 1) (j + 1) most) known Nothing short
               | (i, Just param, arg) <- zip3 [0 ..] (sigParams sig ++ repeat Nothing) args
               , Just j <- [paramLength param]
               , Just lenArg <- [lookup j (zip [0 ..] args)]
               , let lenInt = case drop j (sigParams sig) of
                         Just lenParam : _ -> integerType env (paramType lenParam)
                         _                 -> Nothing
               , Just (known, most, short) <- [shorterThan facts param lenInt arg lenArg]
               ] else [])
            -- Sizes in the comments of the callee.
            ++ (if includeErrors then
               [ Failure (getLexeme f) (ShorterThanNeeded name (k + 1) (rHigh most)) (max 0 <$> (size >>= lowerBound facts)) Nothing Nothing
               -- A function may need more than its function type says.
               | (k, need, other) <- needsSound name ++ nub [ (i, size, Nothing) | g <- name : Map.findWithDefault [] name (envThrough env), (i, size) <- maybe [] Map.toList (Map.lookup g (envDeclared env)) ]
               , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , let needed = polySettle (notNegative ctx facts) <$> polySubst (argPoly sig args) need
                     fits have n = notNegative ctx facts (polyMinus (valued facts have) (valued facts n))
                     most = maybe id (intersectRange . polyRange (varRange ctx facts)) needed (polyRange (argRange sig args) need)
               , not (holdsLength facts size (needed >>= polyLin) most)
               , not (or [ fits have n
                         | Just n <- [needed, polySubst (argPoly sig args) =<< other]
                         , Just have <- [ case stripped arg of { Fix (VarExpr (L _ _ p)) -> polySettle (notNegative ctx facts) <$> Map.lookup p (fcDeclared ctx); x -> planeSize ctx facts (polyVars n) x } ] ++ [ Just (sizePoly sz) | sz <- toList size ] ])
               ] else [])
            -- Callee inferred buffer size requirements ('envNeeds'),
            -- instantiated with call arguments. Deficits are propagated upwards
            -- only when bounded more tightly than bare type maxima.
            ++ (if includeDeficits then
               [ Failure (getLexeme f) (ShorterThanNeeded name (k + 1) most) (max 0 <$> (size >>= lowerBound facts)) Nothing
                     (deficit size =<< inParams [instantiate (boundedMost ctx facts) sig args need, instantiateUpper sig args need])
               | (k, needs) <- Map.toList (obliged envNeeds (Map.unionWith (\a b -> pruneNeeds (a ++ b))) Map.empty name)
               , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = argumentSize ctx facts param arg
               , size /= Just NullPointer
               , let holds = maybe False (\n -> holdsLength facts size (Just n) (Range Nothing (upperLin facts n)))
               , let unmet = [ (need, needed) | need <- needs, let needed = instantiate (\t -> rHigh . convertedRange ctx facts t) sig args need
                                              , not (holds needed || holds (instantiateUpper sig args need)) ]
               , (need, _) : _ <- [unmet]
               , let most = maximum (map ((>>= \l -> upperLin (typedFacts ctx facts l) l) . snd) unmet)
               ]
            -- Pointers that the callee reads or writes the first element of. We
            -- only report a pointer if we know the exact size. Otherwise we
            -- assume that there is at least one element. We assume the same in
            -- the callee.
            ++ [ Failure (getLexeme f) (ShorterThanNeeded name (k + 1) (Just 1)) (max 0 <$> lowerLin facts l) Nothing short
               | (k, guards) <- Map.toList (obligedOf env envUsesFirst (Map.unionWith Set.intersection) Map.empty name)
               , Just arg <- [lookup k (zip [0 ..] args)]
               , Just (l, short) <- [((, Nothing) <$> exactSize ctx facts arg) <|> pastParam arg <|> atLength arg <|> elementAt arg]
               , not (lowerLinAtLeast (typedFacts ctx facts l) 1 l)
               -- It doesn't use the element where one of these is 0.
               , not (or [ holdsLength facts (Just (Size l)) (exactForm n) (ivRange n)
                         | j <- Set.toList guards, a <- take 1 (drop j args), let n = convertRelated ctx facts (paramInt env sig j) (intValue ctx facts a) ])
               ]
            -- Same 'envNeeds' check for elements of pointer-array arguments.
            ++ [ Failure (getLexeme f) (EachShorterThanNeeded name (k + 1) most) (max 0 <$> (size >>= lowerBound facts)) Nothing
                     (deficit size =<< inParams [instantiate (boundedMost ctx facts) sig args need, instantiateUpper sig args need])
               | (key, needs) <- Map.toList (obliged envNeeds (Map.unionWith (\a b -> pruneNeeds (a ++ b))) Map.empty name)
               , Just k <- [eachAt key]
               , Just arg <- [lookup k (zip [0 ..] args)]
               , let size = eachSize ctx arg
               , let holds = maybe False (\n -> holdsLength facts size (Just n) (Range Nothing (upperLin facts n)))
               , let unmet = [ (need, needed) | need <- needs, let needed = instantiate (\t -> rHigh . convertedRange ctx facts t) sig args need
                                              , not (holds needed || holds (instantiateUpper sig args need)) ]
               , (need, _) : _ <- [unmet]
               , let most = maximum (map ((>>= \l -> upperLin (typedFacts ctx facts l) l) . snd) unmet)
               ]
            -- Entry-assert preconditions ('envPreconditions'), substituting
            -- call arguments for parameters under instantiated enclosing guards
            -- (failing immediately if a used argument has side effects).
            ++ [ Failure (getLexeme f) (PreconditionFails name (showNodePlain c)) Nothing Nothing short
               | (callee, target, pc) <- case Map.lookup name (envThrough env) of
                     Just gs -> [ (g, Just g, pc) | g <- gs, pc <- Map.findWithDefault [] g (envPreconditions env) ]
                     Nothing -> [ (name, Nothing, pc) | pc <- Map.findWithDefault [] name (envPreconditions env) ]
                         -- Also check preconditions of every target function
                         -- matching a function-pointer type.
                         ++ [ (g, Nothing, pc) | g <- targetsOf (fcSummaries ctx) name, pc <- Map.findWithDefault [] g (envPreconditions env) ]
               , let given = passedTo env (fcTypes ctx) callee (pcParams pc) args
                     used = [ a | (p, a) <- given, any (mentionsVar p) (pcCond pc : pcGuards pc) ]
                     fs = List.foldl' (flip guarded) (atSlot f target) (map (putIn given) (pcGuards pc))
               , (c, short) <- if all changesNothing' used
                                   then unheld ctx fs (putIn given (pcCond pc))
                                   else [ (putIn given (pcCond pc), Nothing) ]
               ] else [])
    -- Get the integer argument at a position. The callee must get the same number.
    -- A buffer with sound has the samples of all channels that the decoder or
    -- encoder was made for. It's also big enough if it has room for the most
    -- channels possible.
    needsSound name =
        [ (buffer, samples `polyTimes` (most `polyMinus` polyVar (spareOf <> T.pack (show object))), Just (samples `polyTimes` most))
        | Just (object, buffer, count) <- [Map.lookup name Libraries.soundBuffers]
        , let samples = polyVar (T.pack (show count))
              most = polyConst Libraries.objectMost ]
    spareOf = "spare:"
    argPoly _ args j | Just object <- T.stripPrefix spareOf j = Just $ fromMaybe (polyConst 0) $ do
        (k, _) <- either (const Nothing) Just (TR.decimal object)
        arg <- lookup k (zip [0 :: Int ..] args)
        sizeOf ctx facts arg >>= \case
            s@Size{} -> Just (sizePoly s)
            _        -> Nothing
    argPoly sig args j = do
        Right (k, _) <- Just (TR.decimal j)
        arg <- lookup k (zip [0 ..] args)
        size <- polyOfArg ctx facts arg
        guard (keepsValue Nothing (paramInt env sig k) (intersectRange (rangeOf ctx facts arg) (polyRange (varRange ctx facts) size)))
        Just size
    argRange sig args j = case TR.decimal j of
        Right (k, _) | Just arg <- lookup k (zip [0 ..] args) -> convertedRange ctx facts (paramInt env sig k) arg
        _ | spareOf `T.isPrefixOf` j -> Range (Just 0) (Just Libraries.objectMost)
          | otherwise -> unknownRange
    -- A pointer parameter without a length that was moved by a fixed number needs
    -- as many elements more from the callers.
    pastParam arg = do
        (_, off, Size base) <- cursorOf ctx facts arg
        guard (base `elem` map (linVar . sizeName) (fcArgs ctx))
        Range (Just n) (Just n') <- Just (rangeOfLin facts off)
        guard (n == n' && n > 0)
        let l = base `linMinus` linConstant n
        return (l, deficit (Just (Size l)) (linConstant 1))
    -- A pointer that was moved by all of the buffer's length is at the end, too.
    atLength arg = do
        (_, off, Size base) <- cursorOf ctx facts arg
        let l = base `linMinus` off
        guard (not (atStart facts off) && upperLinAtMost (typedFacts ctx facts l) 0 l)
        return (l, Nothing)
    -- The address of an element that may be the one past the end. We don't
    -- report an index that we know nothing about, or a buffer without a length.
    elementAt arg = do
        Fix (UnaryExpr C.UopAddress (Fix (ArrayAccess _ _))) <- Just (stripped arg)
        (_, off, Size base) <- cursorOf ctx facts arg
        let l = base `linMinus` off
        guard (base `notElem` map (linVar . sizeName) (fcArgs ctx) && lowerLin (typedFacts ctx facts l) l == Just 0)
        return (l, deficit (Just (Size l)) (linConstant 1))
    -- Check a buffer with as many bytes as the product of two arguments says
    -- ('Platform.sizedByProduct').
    byProduct f args = maybeToList $ do
        VarExpr (L _ _ name) <- Just (unFix f)
        guard (Map.notMember name (fcTypes ctx) && Map.notMember name (envFunctions env))
        (i, j, k) <- Platform.sizedByProduct name
        [arg, count, each] <- Just [ a | n <- [i, j, k], a <- take 1 (drop n args) ]
        let asSize = Fix . CastExpr (Fix (TyStd (L (C.AlexPn 0 0 0) C.IdStdType "size_t")))
            product' = Fix (BinaryExpr (asSize count) C.BopMul each)
            bytes = Param (CType "void" 1 []) Nothing Nothing False
        guard (sizeOf ctx facts arg /= Just NullPointer)
        (known, most, short) <- shorterThan facts bytes (Just sizeType) arg product'
        return (Failure (getLexeme f) (ShorterThanLength name (i + 1) (j + 1) most) known Nothing short)
    -- For an indexed callback table call, constrain the index to the slot
    -- range where target callback @g@ was registered ('callbackSlots').
    atSlot f target = fromMaybe facts $ do
        g <- target
        let reg = envRegistered env
        -- We don't know the slot of a function that is stored by its name.
        guard (Set.notMember g (rdNamed reg))
        (b, st, cb) <- fieldAt env (fcTypes ctx) f
        guard (maybe False (Set.member cb) (Map.lookup st (rdStructs reg)))
        at <- case unFix (unParen b) of
            VarExpr (L _ _ v) | Map.member v (fcSlots ctx) -> Just (linVar (slotVar v))
            ArrayAccess _ ix                                -> exactForm (intValue ctx facts ix)
            _                                               -> Nothing
        r <- Map.lookup (st, Just g) (envSlots env)
        Range (Just lo) (Just hi) <- Just (maybe r (hull r) (Map.lookup (st, Nothing) (envSlots env)))
        return (addIneq (at `linMinus` linConstant lo) (addIneq (linConstant hi `linMinus` at) facts))
    pointee arg = case unFix arg of
        ParenExpr x              -> pointee x
        UnaryExpr C.UopAddress x -> x
        _                        -> Fix (UnaryExpr C.UopDeref arg)
    -- Short-circuit precondition guards on provably non-null arguments (e.g.
    -- @&x@, string literals, local arrays, or @_Nonnull@ parameters).
    guarded g fs = case unFix (unParen g) of
        BinaryExpr a C.BopEq b | isNullptr b && notNull a || isNullptr a && notNull b -> Unreached
        BinaryExpr a C.BopNe b | isNullptr b && notNull a || isNullptr a && notNull b -> fs
        UnaryExpr C.UopNot a | notNull a -> Unreached
        _ -> narrow ctx True g fs
    notNull e = case unFix (unParen e) of
        UnaryExpr C.UopAddress _      -> True
        LiteralExpr C.String _        -> True
        VarExpr (L _ _ v)             -> not (Set.member v (fcParams ctx)) && maybe False (not . null . ctDims) (Map.lookup v (fcTypes ctx))
                                         || Set.member v (fcNonnull ctx)
        _                             -> False
    -- Allows calls too; only rejects assignments and @++@/@--@.
    changesNothing' = go
      where
        go (Fix n) = case n of
            AssignExpr{}                                    -> False
            UnaryExpr o _ | o `elem` [C.UopIncr, C.UopDecr] -> False
            _                                               -> all go n
    obliged :: (Env -> Map Text v) -> (v -> v -> v) -> v -> Text -> v
    obliged = obligedOf env
    -- Instantiate a linear relation with call arguments, using worst-case
    -- (minimising) range endpoints for arguments without an exact linear form.
    leastOf sig args (Lin vars c) = List.foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
                r = convertedRange ctx facts t arg
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then rLow r else rHigh r)
            return (sumSoFar `linPlus` term)
    -- Instantiate a buffer size requirement with call arguments, using
    -- worst-case (maximising) range endpoints when an argument lacks an exact
    -- linear form.
    instantiate mostOf sig args (Lin vars c) = List.foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case convertedForm ctx facts t arg of
                Just l  -> Just (linScale n l)
                Nothing -> linConstant . (* n) <$> (if n > 0 then mostOf t arg else rLow (convertedRange ctx facts t arg))
            return (sumSoFar `linPlus` term)
    -- Like 'instantiate', substituting a symbolic linear upper bound for
    -- positive-coefficient arguments that lack an exact form.
    instantiateUpper sig args (Lin vars c) = List.foldl' plus (Just (linConstant c)) (Map.toList vars)
      where
        plus acc (v, n) = do
            sumSoFar <- acc
            k <- parseParamIndex v
            arg <- lookup k (zip [0 :: Int ..] args)
            let t = case drop k (sigParams sig) of
                    Just param : _ -> integerType env (paramType param)
                    _              -> Nothing
            term <- case (convertedForm ctx facts t arg, convertedUpper ctx facts t arg) of
                (Just l, _)        -> Just (linScale n l)
                (_, u : _) | n > 0 -> Just (linScale n u)
                _                  -> Nothing
            return (sumSoFar `linPlus` term)
    -- Prefer the first linear form expressed solely in function parameters.
    inParams ls0 =
        let given = map (throughParams ctx facts) (catMaybes ls0)
            ls = given ++ concatMap (inArgs ctx facts) given
        in listToMaybe ([ l | l <- ls, all (`elem` fcArgs ctx) (Map.keys (linVars l)) ] ++ ls)
    deficit size needed = case size of
        Just (Size l) -> Just (throughParams ctx facts l, throughParams ctx facts needed)
        _             -> Nothing
    -- Check whether buffer @arg@ is at least @lenArg@ elements long, returning
    -- @(knownSize, maxLen, deficit)@ on failure. Splits ternary lengths under
    -- their conditions, matches strided buffers, and reduces @n * sizeof(T)@
    -- byte lengths to element count @n@.
    shorterThan fs param lenInt arg lenArg = case unFix lenArg of
        _ | Unreached <- fs -> Nothing
        ParenExpr x -> shorterThan fs param lenInt arg x
        TernaryExpr c a b -> case catMaybes [ shorterThan (narrow ctx True c fs) param lenInt arg a
                                            , shorterThan (narrow ctx False c fs) param lenInt arg b ] of
            []    -> Nothing
            sides -> Just (minimum [ k | (k, _, _) <- sides ], maximum [ m | (_, m, _) <- sides ], Nothing)
        -- Check a strided buffer against a multiple of the stride.
        _ | Just (Strided s l) <- argumentSize ctx fs param arg, Just (n, r) <- stridesOf ctx fs s lenArg ->
            measured fs (Just (Size l)) [n] r Nothing
        _ | Just count <- elementCount param arg lenArg, let iv = countValue ctx fs count ->
            measured fs (sizeOf ctx fs arg <|> Just (elements 1)) (upperForms fs iv) (ivRange iv) (boundedMost ctx fs (ivType iv) count)
          | isOneElement param arg lenArg ->
            measured fs (sizeOf ctx fs arg <|> Just (elements 1)) [linConstant 1] (exactly 1) (Just 1)
          | otherwise ->
            measured fs (argumentSize ctx fs param arg) (convertedUpper ctx fs lenInt lenArg) (convertedRange ctx fs lenInt lenArg) (boundedMost ctx fs lenInt lenArg)
    measured fs size lenForms lenRange lenMost
        | size == Just NullPointer || any (\l -> holdsLength fs size l lenRange) (Nothing : map Just lenForms) = Nothing
        | otherwise = Just (max 0 <$> (size >>= lowerBound fs), rHigh lenRange, short)
      where
        short = case size of
            Just (Size l) -> (,) (takenOff (normalise fs l)) . normalise fs <$> (listToMaybe (given ++ lenForms) <|> linConstant <$> lenMost)
            _             -> Nothing
        -- Express a parameter buffer's remaining size purely in parameters by
        -- replacing any non-parameter offset (such as a loop counter) with an
        -- upper bound in parameters, so callers can be required to meet it.
        takenOff l = case [ sz | p <- fcArgs ctx, let sz = sizeName p, Map.lookup sz (linVars l) == Just 1 ] of
            [sz] | let off = linVar sz `linMinus` l
                 , not (all (`elem` fcArgs ctx) (Map.keys (linVars off)))
                 , u : _ <- [ u | u <- boundsIn (`elem` fcArgs ctx) fs off, all (`elem` fcArgs ctx) (Map.keys (linVars u)) ]
                 -> linVar sz `linMinus` u
            _ -> l
        -- Parameter-only upper bounds on the required length to propagate to
        -- callers.
        given = [ u | l <- lenForms, u <- l : boundsIn (`elem` fcArgs ctx) fs l, not (Map.null (linVars u)), all (`elem` fcArgs ctx) (Map.keys (linVars u)) ]
    -- Extract element count @n@ when a byte-buffer parameter receives a typed
    -- pointer @T *@ with length @n * sizeof(T)@.
    elementCount param arg lenArg = do
        t <- resolveType env <$> exprType ctx arg
        let element = elementOf t
        guard (isPointerType t && isByteType env (elementOf (resolveType env (paramType param))) && not (isByteType env element))
        case unFix lenArg of
            BinaryExpr a C.BopMul b
                | sizeOfType a == Just element -> Just b
                | sizeOfType b == Just element -> Just a
            _ -> Nothing
    -- Match a single-element byte length @sizeof(T)@ or @sizeof(x)@ when a
    -- byte-buffer parameter receives a typed pointer @T *@ to a type whose
    -- byte size is unknown (e.g. an opaque external struct).
    isOneElement param arg lenArg = fromMaybe False $ do
        t <- resolveType env <$> exprType ctx arg
        let element = elementOf t
        guard (isPointerType t && isByteType env (elementOf (resolveType env (paramType param))) && not (isByteType env element))
        guard (isNothing (rHigh (typeBytes env element)))
        pure (sizeOfType lenArg == Just element)
    sizeOfType (Fix n) = case n of
        ParenExpr x  -> sizeOfType x
        SizeofType t -> Just (resolveType env (typeOfDecl t))
        SizeofExpr x -> resolveType env <$> exprType ctx x
        _            -> Nothing
    -- Extract the single variable lower bound needed to satisfy @needed@.
    requirement (Just (Size l)) needed = single needed l
    requirement _ _                    = Nothing
    -- For @v + c >= needed@, return @(v, needed - c)@.
    single needed l = case normalise facts l of
        Lin vars c | [(v, 1)] <- Map.toList vars -> Just (v, needed - c)
        _                                        -> Nothing

-- | Look up a callee obligation directly or combine across all targets of a
-- function pointer type ('envThrough').
obligedOf :: Env -> (Env -> Map Text v) -> (v -> v -> v) -> v -> Text -> v
obligedOf env field both none name = case Map.lookup name (envThrough env) of
    Just gs -> List.foldl' both none [ Map.findWithDefault none g (field env) | g <- gs ]
    Nothing -> Map.findWithDefault none name (field env)

-- | Check conditions without null tests inside an @assert@ and record deficits
-- as caller requirements on parameters. Skip entry-assert preconditions here;
-- 'callFailuresWith' checks them at call sites.
assertFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
assertFailures ctx facts (Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond]))))
    | Just (L _ _ name) <- fcLoc ctx
    , any ((== cond) . pcCond) (Map.findWithDefault [] name (envPreconditions (fcEnv ctx))) = []
    | otherwise = [ Failure (getLexeme c) (AssertFails (showNodePlain c)) Nothing Nothing short | (c, short) <- unheld ctx facts cond ]
assertFailures _ _ _ = []

-- | Whether the null checks ('Nullability') look at a condition of an assert. The
-- size checks look at all others.
testsNull :: Env -> Map Text CType -> C.Node (Lexeme Text) -> Bool
testsNull env types = go
  where
    go (Fix n) = case n of
        ParenExpr x             -> go x
        UnaryExpr C.UopNot x    -> go x
        BinaryExpr a C.BopAnd b -> go a || go b
        BinaryExpr a C.BopOr b  -> go a || go b
        BinaryExpr a op b
            | op `elem` [C.BopEq, C.BopNe] -> isNullptr a || isNullptr b
        _                       -> isNullptr (Fix n) || maybe False isPointerType (typeOfExpr env types (Fix n))

-- | Parts of an @&&@ condition that can't be proved (by assuming the negation,
-- linear inequalities, or ranges), paired with any single-inequality deficit.
-- Leaves out the ones that the null checks look at ('testsNull').
unheld :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [(C.Node (Lexeme Text), Maybe (Lin, Lin))]
unheld _ Unreached _ = []
unheld ctx facts cond =
    [ (c, short e)
    | c <- conjuncts cond
    , not (testsNull (fcEnv ctx) (fcTypes ctx) c)
    , e <- take 1 (filter (not . holds) (conjuncts (asIntegers c)))
    ]
  where
    holds c = narrow ctx False c facts == Unreached
        || maybe False (\ls -> not (null ls) && all atLeast0 ls) (holding c)
        || ranged c
    -- Replace a call of a small function by the returned expression. Replace a
    -- comparison of two pointers by a comparison of the distance with 0.
    asIntegers e@(Fix n) = case n of
        ParenExpr x          -> Fix (ParenExpr (asIntegers x))
        UnaryExpr C.UopNot x -> Fix (UnaryExpr C.UopNot (asIntegers x))
        CastExpr ty x
            | resolveType (fcEnv ctx) (typeOfDecl ty) == CType "bool" 0 [] -> asIntegers x
        BinaryExpr a op b
            | op `elem` [C.BopAnd, C.BopOr] -> Fix (BinaryExpr (asIntegers a) op (asIntegers b))
            | isJust (comparison op), all isPointer [a, b] ->
                Fix (BinaryExpr (Fix (ParenExpr (Fix (BinaryExpr a C.BopMinus b)))) op (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))))
        FunctionCall{}
            | Just x <- inlinedCall ctx e -> asIntegers x
        _                    -> e
    isPointer x = pointerSide ctx facts x && not (isNullptr x)
    -- Check whether the operands' interval ranges alone decide the comparison
    -- (incorporating global field ranges).
    ranged (Fix n) = case n of
        ParenExpr e -> ranged e
        BinaryExpr a op b | Just cmp <- comparison op, t@(Just _) <- comparedIn a b ->
            let Range alo ahi = convertedRange ctx facts t a
                Range blo bhi = convertedRange ctx facts t b
                below x y = fromMaybe False ((<) <$> x <*> y)
                atMost x y = fromMaybe False ((<=) <$> x <*> y)
            in case cmp of
                CLt -> below ahi blo
                CLe -> atMost ahi blo
                CGt -> below bhi alo
                CGe -> atMost bhi alo
                CNe -> below ahi blo || below bhi alo
                CEq -> isJust alo && alo == ahi && alo == blo && alo == bhi
        _ -> False
    conjuncts (Fix n) = case n of
        ParenExpr e             -> conjuncts e
        BinaryExpr a C.BopAnd b -> conjuncts a ++ conjuncts b
        _                       -> [Fix n]
    -- Linear expressions that must be >= 0 for the comparison to hold in its
    -- common promoted type (e.g. @b - a - 1@ for @a < b@).
    holding (Fix (BinaryExpr a op b)) = do
        t <- comparedIn a b
        la <- convertedForm ctx facts (Just t) a
        lb <- convertedForm ctx facts (Just t) b
        return $ case op of
            C.BopLt -> [lb `linMinus` la `linMinus` linConstant 1]
            C.BopLe -> [lb `linMinus` la]
            C.BopGt -> [la `linMinus` lb `linMinus` linConstant 1]
            C.BopGe -> [la `linMinus` lb]
            C.BopEq -> [lb `linMinus` la, la `linMinus` lb]
            _       -> []
    holding _ = Nothing
    -- The type that both sides of a comparison are converted to.
    comparedIn a b = commonType <$> ivType (intValue ctx facts a) <*> ivType (intValue ctx facts b)
    atLeast0 l = lowerLinAtLeast (typedFacts ctx facts l) 0 l
    -- Deficit pair @(expr, 0)@ when the comparison reduces to a single
    -- inequality.
    short c = case holding c of
        Just [l] -> Just (normalise facts l, linConstant 0)
        _        -> Nothing

-- | Check for signed overflow, division by zero, division overflow, and bad
-- shifts across @&&@, @||@, and @?:@. Signed overflow is undefined behaviour,
-- so it's reported here and assumed not to happen elsewhere. Tightens linear
-- forms with inequalities before reporting.
overflowFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> [Failure]
overflowFailures ctx = walkEvalFacts ctx (\_ facts e rest -> check facts e ++ rest)
  where
    env = fcEnv ctx
    check facts e@(Fix node) = case node of
        BinaryExpr a op b
            | op `elem` [C.BopPlus, C.BopMinus, C.BopMul]
            , not (pointerSide ctx facts a || pointerSide ctx facts b) ->
                let ia = intValue ctx facts a
                    ib = intValue ctx facts b
                    t = binaryType op (ivType ia) (ivType ib)
                in past facts e t (rangeArith op (converted facts t ia) (converted facts t ib)) (exactForm (intValue ctx facts e))
        BinaryExpr a op b
            | op `elem` [C.BopDiv, C.BopMod] ->
                checkDiv facts e a b
        BinaryExpr a op b
            | op `elem` [C.BopLsh, C.BopRsh] ->
                checkShift facts e op a b
        UnaryExpr C.UopMinus x ->
            let ix = intValue ctx facts x
                t = promote <$> ivType ix
            in past facts e t (rangeArith C.BopMinus (exactly 0) (converted facts t ix)) (exactForm (intValue ctx facts e))
        AssignExpr lhs op rhs
            | Just bop <- lookup op [(C.AopPlus, C.BopPlus), (C.AopMinus, C.BopMinus), (C.AopMul, C.BopMul)]
            , not (pointerSide ctx facts lhs)
            , Just tl <- exprType ctx lhs >>= integerType env
            , let ir = intValue ctx facts rhs
            , let tc = commonType (promote tl) . promote <$> ivType ir
            , maybe False itMayBeSigned tc ->
                let il = intValue ctx facts lhs
                    sumForm = guard (bop /= C.BopMul && tc == Just tl && itSigned tl)
                        >> (if bop == C.BopPlus then linPlus else linMinus) <$> formOf ctx facts lhs <*> exactForm ir
                in past facts e tc (rangeArith bop (converted facts tc il) (converted facts tc ir)) sumForm
        AssignExpr lhs op rhs
            | op `elem` [C.AopDiv, C.AopMod] ->
                checkDiv facts e lhs rhs
        AssignExpr lhs op rhs
            | Just bop <- lookup op [(C.AopLsh, C.BopLsh), (C.AopRsh, C.BopRsh)] ->
                checkShift facts e bop lhs rhs
        UnaryExpr op x
            | Just k <- lookup op [(C.UopIncr, 1), (C.UopDecr, -1)]
            , Just t <- exprType ctx x >>= integerType env
            , undefinedIn t (Just intType) ->
                past facts e (Just t) (rangeArith C.BopPlus (rangeOf ctx facts x) (exactly k)) ((`linPlus` linConstant k) <$> formOf ctx facts x)
        _ -> []
    converted facts t = ivRange . convertValue ctx facts t
    tight = relatedRange ctx
    mayContain k (Range lo hi) = maybe True (<= k) lo && maybe True (>= k) hi
    -- Representable range on platforms where @it@ is signed. When @itSigned@ is
    -- false (e.g. @long + uint32_t@), the operation is signed only on the wider
    -- platform, where @itCanHold@ spans @[min_s, 2 * max_s + 1]@.
    signedRange it
        | itSigned it = itHolds it
        | otherwise   = Range (rLow (itCanHold it)) ((`div` 2) <$> rHigh (itCanHold it))
    isFloat x = maybe False (isFloatType env) (exprType ctx x) || case unFix x of
            LiteralExpr C.Float _ -> True
            ParenExpr y           -> isFloat y
            UnaryExpr _ y         -> isFloat y
            CastExpr ty _         -> isFloatType env (typeOfDecl ty)
            BinaryExpr l _ r      -> isFloat l || isFloat r
            TernaryExpr _ l r     -> isFloat l || isFloat r
            _                     -> False
    checkDiv facts e a b
        | isFloat a || isFloat b = []
        | otherwise =
        let ia = intValue ctx facts a
            ib = intValue ctx facts b
            t = commonType <$> ivType ia <*> ivType ib
            ib' = convertValue ctx facts t ib
            -- We can prove @l /= k@.
            apart k l = let tf = typedFacts ctx facts l in lowerLinAtLeast tf (k + 1) l || upperLinAtMost tf (k - 1) l || isApart facts (l `linMinus` linConstant k)
            mayBe k iv = mayContain k (ivRange iv) && not (maybe False (apart k) (exactForm iv))
        in [ Failure (getLexeme b) (DivByZero (showNodePlain b)) Nothing Nothing Nothing
           | mayBe 0 ib' ]
        ++ [ Failure (getLexeme e) (DivOverflow (showNodePlain e)) Nothing Nothing Nothing
           | Just it <- [t]
           , itMayBeSigned it
           , Range (Just least) _ <- [signedRange it]
           , mayBe (-1) ib'
           , mayBe least (convertValue ctx facts t ia) ]
    checkShift facts e op a b =
        let ia = intValue ctx facts a
            ib = intValue ctx facts b
            ta = promote <$> ivType ia
            tb = promote <$> ivType ib
            ra = tight facts (convertValue ctx facts ta ia)
            rb = tight facts (convertValue ctx facts tb ib)
            w = fewestBits ta
            badCount = w == 0 || not (maybe False (>= 0) (rLow rb) && maybe False (< w) (rHigh rb))
            badNeg = maybe False itMayBeSigned ta && not (maybe False (>= 0) (rLow ra))
            badOvf = case (op, ta) of
                (C.BopLsh, Just it) | itMayBeSigned it, not badCount, not badNeg ->
                    not (rangeArith C.BopLsh ra rb `within` signedRange it)
                _ -> False
        in [ Failure (getLexeme e) (BadShift (showNodePlain e) rb w) Nothing Nothing Nothing
           | badCount || badNeg || badOvf ]
    past facts e t numbers form =
        [ Failure (getLexeme e) (Overflows (rLow r) (rHigh r) least most) Nothing Nothing Nothing
        | Just it <- [t]
        , itMayBeSigned it
        , let sr = signedRange it
        , Range (Just least) (Just most) <- [sr]
        , not (numbers `within` sr)
        , let tf = maybe facts (typedFacts ctx facts) form
              lowOk = maybe False (>= least) (rLow numbers) || maybe False (lowerLinAtLeast tf least) form
              highOk = maybe False (<= most) (rHigh numbers) || maybe False (upperLinAtMost tf most) form
        , not (lowOk && highOk)
        , let r = maybe numbers (\l -> intersectRange numbers (rangeOfLin tf l)) form
        , not (r `within` sr)
        ]

-- | Whether a buffer's 'Size' provably satisfies a length requirement (either
-- symbolically via @size - len >= 0@ or numerically via @minSize >= maxLen@).
holdsLength :: Facts -> Maybe Size -> Maybe Lin -> Range -> Bool
holdsLength facts size lenForm lenRange = case size of
    Just (Size s) ->
        maybe False (provedNonNegative facts . linMinus s) lenForm
        || maybe False (\most -> lowerLinAtLeast facts most s) (rHigh lenRange)
    -- There is at least one row, and all rows are as long as the stride.
    Just (Strided s l) | lowerLinAtLeast facts 1 l -> holdsLength facts (Just (Size (linVar s))) lenForm lenRange
    _ -> False

-- | Verify buffer/length and count/capacity invariants for the given pairs
-- (treating @nullptr@ as having 0 elements).
checkPairs :: FunctionCtx Text -> Facts -> Maybe (Lexeme Text) -> [Pair] -> [Failure]
checkPairs = checkPairsWith True

checkPairsWith :: Bool -> FunctionCtx Text -> Facts -> Maybe (Lexeme Text) -> [Pair] -> [Failure]
checkPairsWith _ _ Unreached _ _ = []
checkPairsWith includeErrors ctx facts loc prs =
    [ Failure loc (CountOverCapacity (sourceNamed ctx c) (sourceNamed ctx (prLength pr))) Nothing Nothing
        (Just (normalise facts (linVar (prLength pr)), normalise facts used))
    | pr <- prs
    , Just c <- [prCount pr]
    , let used = maybe (linVar c) (\o -> linPlus (linVar o) (linVar c)) (prOffset pr)
          room = linVar (prLength pr) `linMinus` used
    , not (lowerLinAtLeast (typedFacts ctx facts room) 0 room)
    ] ++ (if includeErrors then
    [ Failure loc (if isJust (prSpare pr) then MadeForMore (sourceNamed ctx (prBuffer pr)) (sourceNamed ctx (prLength pr)) else PairShorterThanLength pr { prBuffer = sourceNamed ctx (prBuffer pr), prLength = sourceNamed ctx (prLength pr) } (rHigh lenRange)) (max 0 <$> (size >>= lowerBound facts)) Nothing Nothing
    | pr <- prs
    , not (isJust (prSpare pr) && isNull (Map.lookup (prBuffer pr) (fPointers facts)))
    , let ofField = maybe unknownRange (\t -> pathRange t (prLength pr) facts) (prLengthType pr)
          lenRange = maybe ofField (\most -> rangeArith C.BopMinus (exactly most) ofField) (prSpare pr)
          size = case prElements pr of
              Just n  -> Just (elements n)
              Nothing -> case Map.lookup (prBuffer pr) (fPointers facts) of
                  Just (Pointer _ (Size base)) | isNothing (prStride pr) -> Just (Size (base `linMinus` linVar (offsetVar (prBuffer pr))))
                  -- Strided buffer at offset 0: length is measured in strides.
                  Just (Pointer _ (Strided s base))
                      | Just s == prStride pr, atStart facts (linVar (offsetVar (prBuffer pr))) -> Just (Size base)
                  Just (Pointer _ NullPointer) -> Just (elements 0)
                  _ -> Nothing
    , not (holdsLength facts size (Just (pairForm pr)) lenRange)
    ] else [])
  where
    isNull = \case
        Just (Pointer _ NullPointer) -> True
        _                            -> False

-- | Check a store to a member of a pair that has no tracked place, like
-- @o->bufs[i + 1].length = n@. No later check sees this pair, so the store
-- itself must keep it: a length of 0, or one that fits a buffer of a fixed
-- size. The value is 'Nothing' where the member's address is taken.
untrackedFailures :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (C.Node (Lexeme Text)) -> [Failure]
untrackedFailures _ Unreached _ _ = []
untrackedFailures ctx facts lhs value =
    [ failureOf (MadeForMore (shown x) (shown n)) Nothing
    | Just (st, f) <- [fieldKey ctx (unParen lhs)]
    , (x, n) <- Map.findWithDefault [] st (envObjects env), f `elem` [x, n], isNothing (placeOf ctx lhs)
    , not (f == x && maybe False (isNullptr . stripped) value) ]
    ++ concat
    [ stored st f pr
    | Just (st, f) <- [fieldKey ctx (unParen lhs)]
    , pr <- Map.findWithDefault [] st (envPairs env)
    , f `elem` (fpBuffer pr : fpLength pr : toList (fpCount pr) ++ toList (fpOffset pr) ++ toList (fpStride pr))
    , isNothing (placeOf ctx lhs)
    ]
  where
    env = fcEnv ctx
    valueRange = case exprType ctx lhs >>= integerType env of
        Just t  -> maybe (itCanHold t) (convertedRange ctx facts (Just t)) value
        Nothing -> unknownRange
    fits most = maybe False (<= most) (rHigh valueRange)
    shown g = showNodePlain (sibling (unParen lhs) g)
    failureOf kind known = Failure (getLexeme lhs) kind known Nothing Nothing
    stored st f pr
        -- Storing in an array that's part of the struct can't make it shorter.
        | f == fpBuffer pr = [ tooShort (value >>= sizeOf ctx facts >>= lowerBound facts) Nothing | isNothing fixed ]
        | f == fpLength pr =
            [ tooShort fixed (rHigh valueRange) | not (fits (fromMaybe 0 fixed)) ]
            ++ [ failureOf (CountOverCapacity (shown c) (shown f)) Nothing | Just c <- [fpCount pr] ]
        | Just f == fpCount pr || Just f == fpOffset pr = [ failureOf (CountOverCapacity (shown f) (shown (fpLength pr))) Nothing | not (fits 0) ]
        | otherwise = [ tooShort Nothing Nothing ]
      where
        fixed = do
            t <- resolveType env <$> (Map.lookup st (envStructs env) >>= Map.lookup (fpBuffer pr))
            Range (Just n) _ : _ <- Just (ctDims t)
            Just n
        tooShort known most = failureOf (PairShorterThanLength (untracked (shown (fpBuffer pr)) (shown (fpLength pr))) most) (max 0 <$> known)

-- | A pair to report that has no tracked places.
untracked :: Text -> Text -> Pair
untracked buffer len = Pair
    { prBuffer = buffer
    , prLength = len
    , prElements = Nothing
    , prLengthType = Nothing
    , prOutlives = True
    , prCount = Nothing
    , prSpare = Nothing
    , prOffset = Nothing
    , prCountType = Nothing
    , prOffsetType = Nothing
    , prLengthKey = Nothing
    , prCountKey = Nothing
    , prOffsetKey = Nothing
    , prStride = Nothing
    }

-- | A struct that an initialiser list of a variable sets to more than zeros.
data StartedPart = StartedPart
    { spName    :: Text
    , spStruct  :: Text
    , spInArray :: Bool
    , spLoc     :: Maybe (Lexeme Text)
    , spGiven   :: Maybe [(Text, CType, Maybe (C.Node (Lexeme Text)))]
      -- ^ The fields and their elements ('fieldsGiven').
    }

-- | Find the structs that a declaration sets with an initialiser list,
-- including those in arrays and in other structs.
structsStarted :: FunctionCtx Text -> C.Node (Lexeme Text) -> [StartedPart]
structsStarted ctx stmt = case unFix stmt of
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) (Just ini)
        | Just t <- resolveType env <$> Map.lookup v (fcTypes ctx) -> go False v t ini
    _ -> []
  where
    env = fcEnv ctx
    go inArray name t ini = case unFix ini of
        _ | zeroInitialiser ini -> []
        ParenExpr x -> go inArray name t x
        CompoundLiteral _ x -> go inArray name t x
        InitialiserList es
            | _ : ds <- ctDims t, t' <- t { ctDims = ds } ->
                if all (hasOwnBraces env (exprType ctx) t') es
                then concat [ go True (name <> "[" <> T.pack (show k) <> "]") t' e | (k, e) <- zip [0 :: Int ..] es ]
                else unmatched True name t ini
            | Just given <- fieldsGiven env (exprType ctx) t es ->
                StartedPart name (ctName t) inArray (getLexeme ini) (Just given)
                    : concat [ go inArray (name <> "." <> f) ft e | (f, ft, Just e) <- given ]
            | otherwise -> unmatched inArray name t ini
        _ -> []
    unmatched inArray name t ini =
        [ StartedPart name st inArray (getLexeme ini) Nothing
        | ctPointers t == 0, st <- Set.toList (structsWithin env (Set.singleton (ctName t))) ]

-- | Check the pairs of a struct that an initialiser list sets.
startFailures :: FunctionCtx Text -> Facts -> StartedPart -> [Failure]
startFailures ctx facts part = concatMap failures (Map.findWithDefault [] (spStruct part) (envPairs env))
  where
    env = fcEnv ctx
    shown f = spName part <> "." <> f
    failureOf kind known = Failure (spLoc part) kind known Nothing Nothing
    failures pr =
        [ failureOf (PairShorterThanLength (untracked (shown (fpBuffer pr)) (shown (fpLength pr))) (rHigh lenRange)) (max 0 <$> (size >>= lowerBound facts))
        | not (isZero len || isNothing (fpStride pr) && holdsLength facts size lenForm lenRange) ]
        ++ [ failureOf (CountOverCapacity (shown c) (shown (fpLength pr))) Nothing
           | Just c <- [fpCount pr]
           , let count = element c
                 offZero = maybe True (isZero . element) (fpOffset pr)
           , not (offZero && (isZero count || holdsLength facts (Size <$> lenForm) (formAs count) (rangeAs count))) ]
      where
        len = element (fpLength pr)
        lenForm = formAs len
        lenRange = rangeAs len
        size = case element (fpBuffer pr) of
            Just (ft, _) | Just n <- arrayElements ft -> Just n
            Just (_, Nothing)                         -> Just (elements 0)
            Just (_, Just e)                          -> case sizeOf ctx facts e of
                Just NullPointer -> Just (elements 0)
                sz               -> sz
            Nothing                                   -> Nothing
    element f = listToMaybe [ (ft, e) | (g, ft, e) <- concat (spGiven part), g == f ]
    isZero = \case
        Just (_, e) -> maybe True zeroInitialiser e
        Nothing     -> False
    formAs = \case
        Just (ft, Just e)  -> convertedForm ctx facts (integerType env ft) e
        Just (_, Nothing)  -> Just (linConstant 0)
        Nothing            -> Nothing
    rangeAs = \case
        Just (ft, Just e)  -> convertedRange ctx facts (integerType env ft) e
        Just (_, Nothing)  -> exactly 0
        Nothing            -> unknownRange

data Function = Function
    { fnFile         :: FilePath
    , fnName         :: Text
    , fnDefn         :: C.Node (Lexeme Text)
    , fnCtx          :: FunctionCtx Text
    , fnStart        :: Facts
      -- ^ Entry facts derived from parameter declarations and initial pairs.
    , fnInit         :: Facts
      -- ^ Entry facts combining 'fnStart' with interprocedural caller
      -- summaries.
    , fnArgs         :: [Text]
      -- ^ Parameter names in declaration order.
    , fnDirect       :: Bool
      -- ^ Whether the function is called within the program via known call
      -- sites (directly by name, or only through tracked pointers when used as
      -- a value).
    , fnClosed       :: Bool
      -- ^ Whether every possible caller is visible in the analysed program
      -- (static or non-exported under 'ClosedExcept', and if used as a value,
      -- only called through tracked pointers).
    , fnParams       :: Map Text Int
      -- ^ Unmodified parameters, mapped to their 0-based positions.
    , fnStores       :: Map Text Int
      -- ^ Unmodified integer-pointer parameters that the function only
      -- dereferences, writes to, or compares with @nullptr@, mapped to 0-based
      -- positions.
    , fnCopies       :: Map Text Int
      -- ^ Local variables initialised by dereferencing an 'fnStores'
      -- parameter, mapped to that parameter's 0-based position.
    , fnSelfCalling  :: Bool
      -- ^ Whether the function directly calls itself by name.
    , fnKey          :: Text
      -- ^ Lookup key for caller-supplied facts: the function name, or a
      -- distinct specialisation key for a copy ('planCopies').
    , fnCallees      :: Map Int Text
      -- ^ For a specialised copy, maps call-site source offsets to the
      -- specialised callee keys receiving its arguments.
    , fnSuperseded   :: Bool
      -- ^ Whether specialised copies replace this original function during
      -- analysis.
    , fnCfg          :: CFG Text Facts
      -- ^ Prebuilt skeleton CFG for 'fnDefn' (with 'Unreached' facts), reused
      -- across interprocedural summary rounds by seeding block 0 with 'fnInit'.
    , fnStoredPlaces :: [Text]
      -- ^ Precomputed stored place names in the function body.
    , fnNullTested   :: Set.Set Text
      -- ^ Unmodified parameter names tested with @p == nullptr@ in an @if@
      -- condition (used by 'leavesOf').
    }

-- | Check outliving buffer/length pairs at implicit fallthrough exits (blocks
-- reaching exit without a @return@ statement).
endFailures :: Function -> CFG Text Facts -> [Failure]
endFailures fn cfg =
    [ fl
    | node <- endNodes cfg
    , not (endsInReturn node)
    , fl <- checkPairs ctx (cfgOutFacts node) (fcLoc ctx) (filter prOutlives (fcPairs ctx))
    ]
  where
    ctx = fnCtx fn

-- | Deduplicate buffer needs and drop any need dominated by another with the
-- same variable terms and a strictly larger constant.
pruneNeeds :: [Lin] -> [Lin]
pruneNeeds needs = nub [ n | n <- needs, not (any (covers n) needs) ]
  where
    covers n m = linVars m == linVars n && linConst m > linConst n

-- | Decode a parameter position from an 'eachKey' key.
eachAt :: Int -> Maybe Int
eachAt key = if key < 0 then Just (negate key - 1) else Nothing

-- | Whether a type is a pointer-to-pointer or 1D array of pointers.
pointerArray :: Env -> CType -> Bool
pointerArray env ty = let t = resolveType env ty in ctPointers t >= 1 && ctPointers t + length (ctDims t) == 2

-- | The reachable 'exitNodes'.
endNodes :: CFG Text Facts -> [CFGNode Text Facts]
endNodes = filter ((/= Unreached) . cfgOutFacts) . exitNodes

-- | Deduplicate 'Overflows' reports at the same source location using the union
-- range across CFG statement copies.
overflowsOnce :: [Failure] -> [Failure]
overflowsOnce fls = Map.elems (Map.fromListWith widest [ ((flLoc fl, tag (flKind fl)), fl) | fl <- fls ])
  where
    tag = \case
        Overflows{}   -> 0 :: Int
        DivByZero{}   -> 1
        DivOverflow{} -> 2
        BadShift{}    -> 3
        _             -> 4
    widest a b = case (flKind a, flKind b) of
        (Overflows alo ahi least most, Overflows blo bhi _ _) ->
            a { flKind = Overflows (min <$> alo <*> blo) (max <$> ahi <*> bhi) least most }
        _ -> a

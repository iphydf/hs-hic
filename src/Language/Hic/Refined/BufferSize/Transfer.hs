{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TupleSections     #-}

-- | The buffer size facts after each statement. An expression can contain
-- statements, so the values of expressions are here, too.
module Language.Hic.Refined.BufferSize.Transfer
    ( cursorOf
    , pointerSide
    , bytesOf
    , sizeOf
    , stridesOf
    , intValue
    , countValue
    , formOf
    , rangeOf
    , convertedForm
    , transferStmt
    , countedDown
    , resultBounds
    , divisionOf
    , narrow
    , narrowAfter
    ) where

import           Control.Applicative                      ((<|>))
import           Control.Monad                            (guard, mfilter)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (find, nub, sort)
import qualified Data.List                                as List
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (catMaybes, fromMaybe,
                                                           isJust, isNothing,
                                                           listToMaybe,
                                                           mapMaybe)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Cimple.Pretty                   (showNodePlain)
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Refined.BufferSize.Context
import           Language.Hic.Refined.BufferSize.Env
import           Language.Hic.Refined.BufferSize.Facts
import           Language.Hic.Refined.BufferSize.Integers
import           Language.Hic.Refined.BufferSize.Paths
import           Language.Hic.Refined.Effects             (callEffects,
                                                           footprint, mayChange,
                                                           storeAt)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries
import qualified Language.Hic.Refined.Inference.Platform  as Platform

-- | Resolve a pointer expression to @(origin, offset, baseSize)@, where
-- @offset@ is the distance from @origin@ and @baseSize@ is the buffer's size
-- from @origin@.
cursorOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Size)
cursorOf _ Unreached _ = Nothing
cursorOf ctx facts e@(Fix node) = case node of
    ParenExpr x -> cursorOf ctx facts x
    CastExpr ty x | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> cursorOf ctx facts x
    _ | Just v <- placeOf ctx e, Just (Pointer o base) <- Map.lookup v (fPointers facts) ->
        Just (o, linVar (offsetVar v), base)
    VarExpr (L _ _ v) | Just size <- exprType ctx e >>= arrayElements -> Just (arrayOrigin v, linConstant 0, size)
    -- Trailing array field of a struct allocated with extra element capacity.
    PointerAccess (Fix (VarExpr (L _ _ p))) (L _ _ f)
        | Just (f', v) <- Map.lookup p (fcTrailed ctx), f == f' ->
            Just (arrayOrigin (p <> "->" <> f), linConstant 0, Size (linVar (roomVar v)))
    BinaryExpr a C.BopPlus b
        | pointerSide ctx facts a, Just k <- formOf ctx facts b -> moved k <$> cursorOf ctx facts a
        | pointerSide ctx facts b, Just k <- formOf ctx facts a -> moved k <$> cursorOf ctx facts b
    UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) | Just k <- formOf ctx facts i ->
        moved k <$> cursorOf ctx facts a
    -- Pointer subtraction, provided the resulting offset stays non-negative.
    BinaryExpr a C.BopMinus b
        | pointerSide ctx facts a, not (pointerSide ctx facts b), Just k <- formOf ctx facts b
        , Just (o, off, base) <- cursorOf ctx facts a
        , lowerLinAtLeast facts 0 (off `linMinus` k) -> Just (o, off `linMinus` k, base)
    -- Call returning a pointer argument advanced by a known expression
    -- ('envReturnsInto'), when the relevant arguments are constants or
    -- non-escaped variables and the element types match.
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Map.notMember f (fcTypes ctx)
        , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
        , arg : _ <- drop k args
        , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
        , sameElements ctx (sigReturn sig) (exprType ctx arg)
        , all (\a -> own a && not (changesArg ctx (fe, args) a)) (arg : [ a | (v, _) <- Map.toList vars, Just j <- [parseParamIndex v], a <- take 1 (drop j args) ])
        , Just terms <- traverse (term args) (Map.toList vars) ->
            (\(o, off, base) -> (o, normalise facts (off `linPlus` List.foldl' linPlus (linConstant c) terms), base)) <$> cursorOf ctx facts arg
    _ -> Nothing
  where
    moved k (o, off, base) = (o, off `linPlus` k, base)
    term args (v, n) = do
        j <- parseParamIndex v
        a <- listToMaybe (drop j args)
        linScale n <$> formOf ctx facts a
    -- Literals and non-escaped variables.
    own (Fix x) = case x of
        ParenExpr y       -> own y
        LiteralExpr{}     -> True
        VarExpr (L _ _ v) -> not (Set.member v (fcEscaped ctx))
        _                 -> False

pointerSide :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Bool
pointerSide ctx facts x = maybe (isJust (sizeOf ctx facts x)) isPointerType (exprType ctx x)

-- | Size of a pointer expression in bytes. A non-byte pointer with unknown
-- element count is assumed to point to at least one element.
bytesOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
bytesOf ctx facts e = case sizeOf ctx facts e of
    Just NullPointer -> Just NullPointer
    size -> case resolveType env <$> exprType ctx e of
        Just t | isPointerType t, not (isByteType env (elementOf t)) -> do
            each <- bytesLin env (elementOf t)
            case fromMaybe (elements 1) size of
                NullPointer -> Just NullPointer
                Strided{} -> Nothing
                Size l
                    | Map.null (linVars l) -> Just (Size (linScale (linConst l) each))
                    | Map.null (linVars each) -> Just (Size (linScale (linConst each) l))
                    | otherwise -> (\n -> Size (linScale n each)) <$> lowerLin facts l
        _ -> size
  where
    env = fcEnv ctx

sizeOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
sizeOf _ Unreached _ = Nothing
sizeOf ctx facts e@(Fix node) = case cursorOf ctx facts e of
    Just (_, off, Size base) -> Just (Size (base `linMinus` off))
    Just (_, off, Strided s base) | atStart facts off -> Just (Strided s base)
    Just (_, _, NullPointer) -> Just NullPointer
    Just (_, _, Strided{}) -> Nothing
    Nothing -> case node of
        ParenExpr x -> sizeOf ctx facts x
        ArrayAccess a _ | Just sz <- eachSize ctx a -> Just sz
        CastExpr ty x
            | Just sz <- allocated ctx facts (typeOfDecl ty) x -> Just sz
            | sameElements ctx (typeOfDecl ty) (exprType ctx x) -> sizeOf ctx facts x
            -- Reinterpreting a pointer as bytes yields its byte size.
            | isByteType (fcEnv ctx) (elementOf (resolveType (fcEnv ctx) (typeOfDecl ty))) -> bytesOf ctx facts x
            | otherwise -> Nothing
        BinaryExpr a C.BopPlus b
            | pointerSide ctx facts a -> sizeOf ctx facts a >>= past b
            | pointerSide ctx facts b -> sizeOf ctx facts b >>= past a
        UnaryExpr C.UopAddress (Fix (ArrayAccess a i)) ->
            sizeOf ctx facts a >>= past i
        UnaryExpr C.UopAddress _ -> Just (elements 1)
        FunctionCall f _
            | Just (_, sig) <- signatureOf ctx f, Just sz <- allocated ctx facts (sigReturn sig) e -> Just sz
        -- Call returning a buffer with a linear argument-dependent size
        -- ('envReturnsSized').
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (Lin vars c) <- Map.lookup f (envReturnsSized (fcEnv ctx)) <|> made f
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace k [], n) | (v, n) <- Map.toList vars, Just k <- [parseParamIndex v] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (l `linPlus` linConstant c))
        -- Call returning a pointer into argument @k@ advanced by a linear
        -- expression ('envReturnsInto').
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just (k, Lin vars c) <- Map.lookup f (envReturnsInto (fcEnv ctx))
            , Just sig <- Map.lookup f (envFunctions (fcEnv ctx))
            , arg : _ <- drop k args
            , not (changesArg ctx (fe, args) arg)
            , Just (Size base) <- sizeOf ctx facts arg
            , Just l <- madeSum ctx fe sig args facts (Map.fromList [ (ParamPlace j [], n) | (v, n) <- Map.toList vars, Just j <- [parseParamIndex v] ])
            , Map.size vars == length [ () | v <- Map.keys vars, "#" `T.isPrefixOf` v ] ->
                Just (Size (base `linMinus` l `linMinus` linConstant c))
        -- Character search in a string (e.g. @strchr@): at least 2 bytes when
        -- the target character is known non-NUL (character plus terminator),
        -- otherwise at least 1.
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Map.notMember f (fcTypes ctx)
            , Just k <- Platform.findsCharacter f
            , c : _ <- drop k args ->
                Just $ case rangeOf ctx facts c of
                    Range (Just lo) (Just hi) | lo == hi, lo /= 0 -> elements 2
                    _                                             -> elements 1
        -- Ignore a 0-element lower bound from 'envReturns' (uninformative),
        -- unless the callee may return the end of something.
        FunctionCall (Fix (VarExpr (L _ _ f))) _ | Map.notMember f (fcTypes ctx) ->
            elements <$> (mfilter (> 0) (Map.lookup f (envReturns (fcEnv ctx))) <|> (0 <$ Map.lookup f (envReturnsEnd (fcEnv ctx))))
        -- Indirect call: minimum buffer size returned by any matching callee.
        FunctionCall f _ -> elements <$> returnedThrough ctx f
        PointerAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        MemberAccess{} | Just n <- fieldKey ctx e >>= (`Map.lookup` envFields (fcEnv ctx)) -> Just (elements n)
        _ | isNullptr e -> Just NullPointer
        -- String literal: character count including the NUL terminator.
        LiteralExpr C.String (L _ _ t) -> Just (elements (stringBytes t))
        LiteralExpr C.ConstId (L _ _ v) | Just n <- Map.lookup v (envConstStrings (fcEnv ctx)) -> Just (elements n)
        TernaryExpr c a b ->
            let ft = narrow ctx True c facts
                ff = narrow ctx False c facts
                bound fs = \case
                    Size l -> case lowerLin fs l of
                        Just n | n > 0 -> Just n
                        lo             -> lowerLin (typedFacts ctx fs l) l <|> lo
                    sz -> lowerBound fs sz
            in case (ft, ff) of
                (Unreached, _) -> sizeOf ctx ff b
                (_, Unreached) -> sizeOf ctx ft a
                _ -> case (sizeOf ctx ft a, sizeOf ctx ff b) of
                    (Just NullPointer, y) -> y
                    (x, Just NullPointer) -> x
                    (x, y)                -> do
                        x' <- x >>= bound ft
                        y' <- y >>= bound ff
                        return (elements (min x' y'))
        _ -> exprType ctx e >>= arrayElements
  where
    -- The room that an object of a library leaves up to the greatest number.
    made f = (\k -> Lin (Map.singleton ("#" <> T.pack (show k)) (-1)) Libraries.objectMost) <$> Map.lookup f Libraries.objectMakers
    -- Advance a buffer size by index @i@, subtracting the symbolic linear form
    -- when @i >= 0@ to preserve relational bounds.
    past i size = case (size, formOf ctx facts i) of
        (Size l, Just off) | maybe False (>= 0) (rLow (rangeOf ctx facts i)) -> Just (Size (l `linMinus` off))
        -- Advance a strided buffer by a multiple of its stride.
        (Strided s l, _) | Just (n, _) <- stridesOf ctx facts s i -> Just (Strided s (l `linMinus` n))
        _ -> advance (rangeOf ctx facts i) size

-- | Decompose a byte-offset expression matching @s@, @s * n@, or @n * s@ for
-- a stride variable @s@ ('Strided') into @(countForm, countRange)@ when
-- @n >= 0@. Because the buffer already holds at least that many strides, a
-- fitting stride count cannot overflow in bytes.
stridesOf :: FunctionCtx Text -> Facts -> Text -> C.Node (Lexeme Text) -> Maybe (Lin, Range)
stridesOf ctx facts s e = case unFix (unParen e) of
    _ | isStride e -> Just (linConstant 1, exactly 1)
    BinaryExpr a C.BopMul b
        | isStride a -> times b
        | isStride b -> times a
    _ -> Nothing
  where
    isStride x = case unFix (unParen x) of
        CastExpr ty y | let iv = intValue ctx facts y, keepsValue (ivType iv) (integerType (fcEnv ctx) (typeOfDecl ty)) (ivRange iv) -> isStride y
        _ -> placeOf ctx (unParen x) == Just s
    times n = do
        let iv = countValue ctx facts n
        form <- exactForm iv
        guard (maybe False (>= 0) (rLow (ivRange iv)))
        return (form, ivRange iv)

-- | Element count of an allocation expression viewed as target pointer type
-- @T *@ (e.g. allocating @n * sizeof(T)@ yields @n@ elements).
allocated :: FunctionCtx Text -> Facts -> CType -> C.Node (Lexeme Text) -> Maybe Size
allocated ctx facts ty (Fix node) = case node of
    ParenExpr x -> allocated ctx facts ty x
    FunctionCall f args -> do
        (name, sig) <- signatureOf ctx f
        positions <- Map.lookup name (envAllocSizes env)
        sizeArgs <- traverse (\i -> (,) (paramInt env sig (i - 1)) <$> lookup i (zip [1 ..] args)) positions
        let target = resolveType env ty
        guard (ctPointers target > 0)
        let element = target { ctPointers = ctPointers target - 1 }
            elementSize = if ctPointers element > 0 then pointerSize else envNamedSize env (ctName element)
            ofElements arg = case unFix (snd arg) of
                SizeofType t -> resolveType env (typeOfDecl t) == element && unchanged arg
                _            -> False
            -- C converts the size to the parameter type of the allocator.
            given (t, arg) = convertRelated ctx facts t (intValue ctx facts arg)
            unchanged (t, arg) = let iv = intValue ctx facts arg in keepsValue (ivType iv) t (relatedRange ctx facts iv)
            form = exactForm . given
            -- We know nothing about a count if the conversion may have changed
            -- it.
            counted arg = maybe (if unchanged arg then Nothing else Just (linVar (newOrigin "size" (snd arg)))) Just (form arg)
        case sizeArgs of
            [count, each] | ofElements each -> Size <$> counted count
            -- Byte allocation with a dynamic unsigned stride (e.g.
            -- @calloc(n, stride)@).
            [count, each]
                | isByteType env element
                , Just s <- placeOf ctx (unParen (snd each))
                , Just it <- exprType ctx (snd each) >>= integerType env
                , not (itSigned it), unchanged each -> Strided s <$> counted count
            _ | elementSize == exactly 1 || isByteType env element, [bytes] <- sizeArgs -> Size <$> counted bytes
            -- Byte count is a multiple of @sizeof(element)@.
            _ | [bytes] <- sizeArgs, Just n <- form bytes, Just one <- bytesLin env element, Just k <- timesOf one n -> Just (Size k)
            -- The same where @sizeof(element)@ depends on the platform.
            _ | [(t, bytes)] <- sizeArgs, Just count <- countIn element bytes
              , let iv = intValue ctx facts count
              , Range (Just least) (Just most) <- relatedRange ctx facts iv
              , Just each <- rHigh elementSize
              , least >= 0, Range (Just 0) (Just (most * each)) `within` maybe unknownRange itHolds t
              , Range (Just 0) (Just (most * each)) `within` itHolds sizeType
              , Just n <- exactForm iv -> Just (Size n)
            -- The same for a product of two numbers that aren't constant.
            _ | [(t, bytes)] <- sizeArgs, Just count <- countIn element bytes
              , Fix (BinaryExpr a C.BopMul b) <- unParen count
              , let iv = intValue ctx facts count
              , Range (Just least) (Just most) <- relatedRange ctx facts iv
              , Just each <- rHigh elementSize
              , least >= 0, Range (Just 0) (Just (most * each)) `within` maybe unknownRange itHolds t
              , Range (Just 0) (Just (most * each)) `within` itHolds sizeType
              , (x, s) : _ <- [ (x, s) | (x, y) <- [(a, b), (b, a)], Just s <- [placeOf ctx (unParen y)], all (maybe False (>= 0) . rLow . ivRange . intValue ctx facts) [x, y] ]
              , Just n <- exactForm (intValue ctx facts x) -> Just (Strided s n)
            -- Byte count for a struct with a trailing array ('fcRooms' or 'roomFor'):
            -- allocates at least 1 struct instance.
            _ | [bytes] <- filter (not . isOne . snd) sizeArgs, ctPointers element == 0, null (ctDims element)
              , Just st <- roomIn bytes
              , st == ctName element -> Just (elements 1)
            -- Byte count is proved at least @sizeof(element)@ (e.g. a struct
            -- with a flexible/trailing array: @sizeof(T) + extra@).
            _ | [bytes] <- sizeArgs, Just one <- bytesLin env element
              , any (\n -> let d = n `linMinus` one in provedNonNegative (typedFacts ctx facts d) d)
                    (lowerForms (given bytes)) ->
                Just (elements (max 1 (fromMaybe 1 $ do
                    b <- rLow (ivRange (given bytes))
                    most <- rHigh elementSize
                    guard (most > 0)
                    return (b `div` most))))
            _ -> do
                lows <- traverse (rLow . ivRange . given) sizeArgs
                guard (all (>= 0) lows)
                let bytes = product lows
                most <- rHigh elementSize
                guard (most > 0)
                return (elements (bytes `div` most))
    _ -> Nothing
  where
    env = fcEnv ctx
    -- Get @n@ in @n * sizeof(element)@.
    countIn element e = case unFix (unParen e) of
        BinaryExpr a C.BopMul b
            | isSizeOf element b -> Just a
            | isSizeOf element a -> Just b
        _ -> Nothing
    isSizeOf element e = case unFix (unParen e) of
        SizeofType t -> resolveType env (typeOfDecl t) == element
        SizeofExpr x -> (resolveType env <$> exprType ctx x) == Just element
        _            -> False
    -- Get the struct with extra room that a byte count is for, if the count
    -- wasn't cut off on the way to the allocator.
    roomIn (t, bytes) = case unFix (unParen bytes) of
        VarExpr (L _ _ v)
            | Just (st, _, _, _) <- Map.lookup v (fcRooms ctx)
            , maybe False (>= 0) (lowerLin facts (linVar (roomVar v)))
            , keepsValue (ivType iv) t (relatedRange ctx facts iv) -> Just st
        _   | Just room@(st, _, _, _) <- roomFor env bytes, roomFits ctx facts t room -> Just st
        _ -> Nothing
      where
        iv = intValue ctx facts bytes

intValue :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
intValue ctx facts e = case (unFix e, facts) of
    -- Intersect with the summary range for tracked local numeric arrays.
    (ArrayAccess (Fix (VarExpr (L _ _ a))) _, Facts{fInts = is})
        | Set.member a (fcElements ctx), Just r <- Map.lookup (elementVar a) is ->
            let iv = intValueOf ctx facts e in iv { ivRange = intersectRange r (ivRange iv) }
    _ -> intValueOf ctx facts e

intValueOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
intValueOf _ Unreached _ = IntValue Nothing unknownRange Nothing [] []
intValueOf ctx facts e@(Fix node) = case node of
    VarExpr (L _ _ v)
        | Just ty <- Map.lookup v (fcTypes ctx) ->
            let t = integerType env ty
            in IntValue t (maybe id (intersectRange . itCanHold) t (Map.findWithDefault unknownRange v (fInts facts))) ((linVar v, Nothing) <$ t) [] []
        | otherwise -> constant v
    _ | Just (n, info) <- trackedPath ctx e, Just t <- piType info >>= integerType env ->
        IntValue (Just t) (intersectRange given (pathRange t n facts)) (Just (linVar n, Nothing)) [] []
    LiteralExpr C.Bool (L _ _ "true") -> bounded (Map.lookup "bool" intTypes) (exactly 1)
    LiteralExpr C.Bool (L _ _ "false") -> bounded (Map.lookup "bool" intTypes) (exactly 0)
    LiteralExpr C.ConstId (L _ _ v) -> constant v
    LiteralExpr C.Int (L _ _ t) -> bounded (literalType t) (maybe unknownRange exactly (parseIntLiteral t))
    LiteralExpr C.Char (L _ _ t) -> bounded (Map.lookup "int" intTypes) (maybe unknownRange exactly (charValue t))
    ParenExpr x -> value x
    -- A floating-point value isn't an integer, so we don't know what arithmetic
    -- on it gives: @(double)7 / 2@ is 3.5.
    CastExpr ty _ | isFloatType env (typeOfDecl ty) -> IntValue Nothing unknownRange Nothing [] []
    CastExpr ty x -> convertValue ctx facts (integerType env (typeOfDecl ty)) (value x)
    SizeofType t -> sizeofValue (typeOfDecl t) (envConstRange env e)
    -- @sizeof@ of an array with a symbolic length equals length * element size.
    SizeofExpr x
        | Just v <- placeOf ctx x
        , Just (Pointer o (Size l)) <- Map.lookup v (fPointers facts)
        , o == arrayOrigin v
        , Just t <- resolveType env <$> exprType ctx x
        , not (null (ctDims t))
        , Range (Just k) (Just k') <- typeBytes env t { ctDims = drop 1 (ctDims t) }
        , k == k'
        , let bytes = linScale k l
        -> IntValue (Just sizeType) (rangeOfLin facts bytes) (Just (bytes, Nothing)) [] []
    SizeofExpr x -> maybe (bounded (Just sizeType) unknownRange) (\t -> sizeofValue t (typeBytes env t)) (exprType ctx x)
    UnaryExpr C.UopMinus x ->
        let ix = value x
            t = promote <$> ivType ix
        in arithmetic t C.BopMinus (bounded t (exactly 0)) (convertValue ctx facts t ix)
    -- Idiom @sizeof(a) / sizeof(a[0])@ or @sizeof(a) / sizeof(*a)@.
    BinaryExpr (Fix (SizeofExpr a)) C.BopDiv (Fix (SizeofExpr el))
        | Just k <- elementsOf a el -> bounded (Just sizeType) (exactly k)
    -- Division by a constant matching a tracked quotient variable ('divided').
    BinaryExpr a C.BopDiv b
        | Just (q, _, k) <- division ctx facts e
        , let t = binaryType C.BopDiv (ivType (value a)) (ivType (value b))
        -- Intersect with the direct range of @a / k@ so global field ranges
        -- (not stored in 'Facts') still tighten the quotient.
        , let read' = rangeArith C.BopDiv (ivRange (value a)) (exactly k) ->
            IntValue t (intersectRange read' (Map.findWithDefault unknownRange q (fInts facts))) (Just (linVar q, Nothing)) [] []
    BinaryExpr a C.BopMinus b
        | pointerSide ctx facts a && pointerSide ctx facts b ->
            case (cursorOf ctx facts a, cursorOf ctx facts b) of
                (Just (oa, offA, _), Just (ob, offB, _)) | oa == ob && comparableOrigin oa ->
                    let l = offA `linMinus` offB
                    in IntValue (Just ptrdiffType) (rangeOfLin facts l `intersectRange` itCanHold ptrdiffType) (Just (l, Nothing)) [] []
                _ -> bounded (Just ptrdiffType) (itCanHold ptrdiffType)
    BinaryExpr a op b
        | pointerSide ctx facts a || pointerSide ctx facts b -> IntValue Nothing unknownRange Nothing [] []
        | otherwise ->
            let ia = value a
                ib = value b
                t = binaryType op (ivType ia) (ivType ib)
                tb = if op `elem` [C.BopLsh, C.BopRsh] then promote <$> ivType ib else t
            in if isJust (comparison op) || op `elem` [C.BopAnd, C.BopOr]
               then bounded t (Range (Just 0) (Just 1))
               else arithmetic t op (convertValue ctx facts t ia) (convertValue ctx facts tb ib)
    -- C99 @<stdint.h>@ integer-constant macros (@UINT32_C@, @UINT64_C@, etc.).
    FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ m))) [x]
        | Just t <- intConstMacro m -> convertValue ctx facts (Just t) (value x)
    -- @strlen@ of a fixed-size array is at most @size - 1@ (excluding NUL).
    FunctionCall (Fix (VarExpr (L _ _ "strlen"))) [s]
        | Just n <- stringArray s ->
            (bounded (Just sizeType) (Range (Just 0) (Just (n - 1)))) { ivAtMost = [linConstant (n - 1)] }
    -- Call returning @[0, arg - 1]@ when @arg >= 1@, or @0@ otherwise.
    FunctionCall f args
        | Just k <- callBelow ctx f
        , arg : _ <- drop k args
        , let t = exprType ctx e >>= integerType env
        , let ia = if changesArg ctx (f, args) arg then bounded (ivType (value arg)) unknownRange else value arg ->
            let nonNeg = maybe False (>= 0) (rLow (ivRange ia))
                hi = if nonNeg
                     then maybe (rHigh (maybe unknownRange itCanHold t)) (Just . max 0 . subtract 1) (rHigh (ivRange ia))
                     else rHigh (maybe unknownRange itCanHold t)
                positive = maybe False (>= 1) (rLow (ivRange ia)) || maybe False (lowerLinAtLeast facts 1) (exactForm ia)
            in (bounded t (Range (Just 0) hi)) { ivAtMost = [ l `linMinus` linConstant 1 | positive, Just l <- [exactForm ia] ] }
    -- Indirect call: hull of callee return ranges and common linear upper
    -- bounds across all possible callees.
    FunctionCall fe args
        | not (isNamed fe)
        , gs@(_ : _) <- everyCalleeOf ctx fe
        , all (`Map.member` envFunctions env) gs ->
            let ivs = [ called fe g args | g <- gs ]
                atMost u = all (\iv -> any (\l -> lowerLinAtLeast facts 0 (u `linMinus` l)) (ivAtMost iv)) ivs
            in (bounded (ivType =<< listToMaybe ivs) (foldl1 hull (map ivRange ivs)))
                { ivAtMost = filter atMost (nub (concatMap ivAtMost ivs)) }
    -- Inlined body of a small function, intersected with summary facts from
    -- the call itself.
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Just inlined <- inlinedCall ctx e ->
            let iv = value inlined
                c = called fe f args
            in iv { ivRange = intersectRange (ivRange iv) (ivRange c)
                  , ivAtMost = nub (ivAtMost iv ++ ivAtMost c)
                  , ivAtLeast = nub (ivAtLeast iv ++ ivAtLeast c)
                  }
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> called fe f args
    -- Ternary on a 0/1 variable choosing between two linear forms that differ
    -- by a constant @d@: @c ? b + d : b@ simplifies to @b + d * c@, preserving
    -- exact correlation with @c@.
    TernaryExpr c a b
        | Just v <- placeOf ctx (unParen c)
        , Range (Just lo) (Just hi) <- rangeOf ctx facts c, lo >= 0, hi <= 1
        , let t = commonType <$> ivType (value a) <*> ivType (value b)
        , Just la <- exactForm (convertValue ctx facts t (value a))
        , Just lb <- exactForm (convertValue ctx facts t (value b))
        , let d = la `linMinus` lb
        , Map.null (linVars d) ->
            let l = lb `linPlus` linScale (linConst d) (linVar v)
            in IntValue t (rangeOfLin facts l) (Just (l, Nothing)) [] []
    -- General ternary: evaluate each branch under its narrowed condition and
    -- keep linear bounds that hold on both reachable branches.
    TernaryExpr c a b ->
        let ia = value a
            ib = value b
            t = commonType <$> ivType ia <*> ivType ib
            sides = [ (fs, convertValue ctx fs t (operandBound truth x fs (intValue ctx fs x)))
                    | (truth, x) <- [(True, a), (False, b)], let fs = narrow ctx truth c facts ]
            -- Refine min/max idioms (e.g. @a > b ? a : b@) using the comparison
            -- condition when both operands and result share the same integer
            -- type.
            operandBound truth x fs iv = case unFix (unParen c) of
                BinaryExpr p op q
                    | Just cmp <- comparison op
                    , let ip = value p
                          iq = value q
                    , sameType (ivType ip) (ivType iq) && sameType (ivType ip) (ivType iv) ->
                        let cmp' = if truth then cmp else negateCmp cmp
                            against other k = iv { ivRange = intersectRange (ivRange iv) (asCmp k (rangeOf ctx fs other)) }
                        in if unParen x == unParen p then against q cmp'
                           else if unParen x == unParen q then against p (flipCmp cmp')
                           else iv
                _ -> iv
            sameType (Just i) (Just j) = i == j
            sameType _ _               = False
            -- Range implied for @x@ given @x <op> y@ where @y@ lies in the
            -- given range.
            asCmp k (Range lo hi) = case k of
                CLt -> Range Nothing (subtract 1 <$> hi)
                CLe -> Range Nothing hi
                CGt -> Range ((+ 1) <$> lo) Nothing
                CGe -> Range lo Nothing
                CEq -> Range lo hi
                CNe -> unknownRange
            uppers = [ (fs, upperForms fs iv) | (fs, iv) <- sides ]
            lowers = [ (fs, lowerForms iv) | (fs, iv) <- sides ]
            atMost u (fs, ls) = fs == Unreached || any (\l -> lowerLinAtLeast fs 0 (u `linMinus` l)) ls
            atLeast u (fs, ls) = fs == Unreached || any (\l -> lowerLinAtLeast fs 0 (l `linMinus` u)) ls
            -- Hull of reachable branch ranges; fall back to unnarrowed sides
            -- if neither branch appears reachable.
            reached = [ ivRange iv | (fs, iv) <- sides, fs /= Unreached ]
            range = case reached of
                r : rs -> List.foldl' hull r rs
                []     -> hull (ivRange (convertValue ctx facts t ia)) (ivRange (convertValue ctx facts t ib))
        in (bounded t range)
            { ivAtMost = [ u | u <- nub (concatMap snd uppers), all (atMost u) uppers ]
            , ivAtLeast = [ u | u <- nub (concatMap snd lowers), all (atLeast u) lowers ]
            }
    _ -> let t = exprType ctx e >>= integerType env in bounded t (intersectRange given (maybe unknownRange itCanHold t))
  where
    -- Match @sizeof(a) / sizeof(a[0])@ or @sizeof(a) / sizeof(*a)@, returning
    -- the exact first dimension of array @a@.
    elementsOf a el = do
        t <- resolveType env <$> exprType ctx (unParen a)
        Range (Just k) (Just k') : _ <- Just (ctDims t)
        guard (k == k' && elementOf' (unParen el) (unParen a))
        return k
    elementOf' (Fix el) arr = case el of
        ArrayAccess b _        -> sameExpr b arr
        UnaryExpr C.UopDeref b -> sameExpr b arr
        _                      -> False
    sameExpr x y = showNodePlain (unParen x) == showNodePlain (unParen y)
    env = fcEnv ctx
    -- Abstract return value of calling @f@ with @args@.
    called fe f args =
        let sig = Map.lookup f (envFunctions env)
            -- Undeclared platform functions listed in 'Platform.returnsAtMost'
            -- or 'Platform.returnsUpTo' are assumed to return @int@.
            t = (sig >>= integerType env . sigReturn) <|> (intType <$ guard (isNothing sig && (not (Map.null (Platform.returnsAtMost f)) || isJust upTo)))
            -- Upper bound for undeclared library functions
            -- ('Platform.returnsUpTo').
            upTo = guard (isNothing sig) *> Platform.returnsUpTo f
            -- We know the signatures of some library functions ('builtinFunctions').
            atMost = (if isNothing sig || Map.member f builtinFunctions then systemAtMost fe f args else [])
                ++ maybe [] (returnedAtMost fe f args) sig ++ placedAtMost fe f args
            returned = intersectRange (Range Nothing upTo) (Map.findWithDefault (maybe unknownRange itCanHold t) f (envIntReturns env))
            -- When @f@ has known failure return values and a symbolic upper
            -- bound fitting in its return type, the result lies in
            -- @[0, minUpper]@ or in the failure ranges.
            range = case (Map.lookup f (envFailures env), mapMaybe (upperLin facts) atMost, t) of
                (Just fails, most@(_ : _), Just it)
                    | Just top <- rHigh (itHolds it), minimum most <= top ->
                        intersectRange returned (List.foldl' hull (Range (Just 0) (Just (minimum most))) fails)
                (_, most@(_ : _), _) -> intersectRange returned (Range Nothing (Just (minimum most)))
                _ -> returned
        in (bounded t range) { ivAtMost = atMost }
    -- Direct call to a function name (not a local/parameter function pointer).
    isNamed fe = case fe of
        Fix (VarExpr (L _ _ name)) -> not (Map.member name (fcTypes ctx))
        _                          -> False
    -- Global field range from 'envFieldRanges', preferring the held-array key.
    given = atMostOf (fromMaybe unknownRange ((heldKey ctx e >>= (`Map.lookup` envFieldRanges env)) <|> (fieldKey ctx e >>= (`Map.lookup` envFieldRanges env))))
    -- Cap ranges of OS-populated fields using 'Libraries.fieldAtMost'.
    atMostOf r = case fieldKey ctx e >>= (`Map.lookup` Libraries.fieldAtMost) of
        Just hi -> Range (rLow r) (Just (maybe hi (min hi) (rHigh r)))
        Nothing -> r
    value = intValue ctx facts
    -- Element count of the fixed-size array backing a string expression,
    -- either directly or via an immutable local returned at offset 0 from an
    -- 'envReturnsInto' call.
    stringArray s = case wholeArray s of
        Just n -> Just n
        Nothing -> do
            Fix (VarExpr (L _ _ v)) <- Just (unParen s)
            (f, args, _) <- Map.lookup v (fcCallVars ctx)
            (k, Lin vars 0) <- Map.lookup f (envReturnsInto env)
            arg : _ <- Just (drop k args)
            if Map.null vars then wholeArray arg else Nothing
    -- Exact element count of a 1D non-parameter array (local, global, or
    -- struct field).
    wholeArray x@(Fix inner) = case inner of
        ParenExpr y                                         -> wholeArray y
        VarExpr (L _ _ v) | Set.member v (fcParams ctx)     -> Nothing
        _ | isWhole inner, Just t <- exprType ctx x
          , [Range (Just lo) (Just hi)] <- ctDims (resolveType env t)
          , lo == hi                                        -> Just lo
        _                                                   -> Nothing
    isWhole = \case
        VarExpr{}       -> True
        MemberAccess{}  -> True
        PointerAccess{} -> True
        _               -> False
    constant v = case Map.lookup v (envConstForms env) of
        Just body -> value body
        Nothing   -> bounded (Map.lookup v (envConstTypes env)) (Map.findWithDefault unknownRange v (envConstants env))
    -- Linear upper bounds on the return value derived from 'envAtMost', kept
    -- only when the bound is at least -1 (so negative error returns still
    -- satisfy it).
    returnedAtMost fe f args sig =
        [ bound
        | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMost env))
        , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
        , u <- upperForms facts (convertValue ctx facts (integerType env (paramType param)) (value arg))
        , steadyForm ctx (fe, args) u
        , let bound = u `linPlus` linConstant d
        , lowerLinAtLeast (typedFacts ctx facts bound) (-1) bound
        ]
    -- Linear upper bounds for platform functions
    -- ('Platform.returnsAtMost'), kept when at least -1.
    systemAtMost fe f args =
        [ bound
        | (k, d) <- Map.toList (Platform.returnsAtMost f)
        , arg <- take 1 (drop k args)
        , u <- upperForms facts (value arg)
        , steadyForm ctx (fe, args) u
        , let bound = u `linPlus` linConstant d
        , lowerLinAtLeast (typedFacts ctx facts bound) (-1) bound
        ]
    -- Linear upper bounds from 'envAtMostPlaces' for tracked argument paths
    -- that the call cannot modify.
    placedAtMost fe f args =
        [ linVar name `linPlus` linConstant d
        | (ParamPlace k steps, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMostPlaces env))
        , Fix (VarExpr (L _ _ v)) <- take 1 (drop k args)
        , steadyIn ctx (fe, args) v
        , Just steps' <- [argSteps (\j -> case drop j args of
                                           Fix (VarExpr (L _ _ i)) : _ | steadyIn ctx (fe, args) i -> Just i
                                           _ -> Nothing) steps]
        , Just name <- [placeName ctx (Path v steps')]
        , name `notElem` changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
        ]
    -- Represent a non-constant @sizeof@ result using its symbolic linear form.
    sizeofValue t r0 = case bytesLin env t of
        Just l | not (Map.null (linVars l)) -> IntValue (Just sizeType) r (Just (l, Nothing)) [] []
        _                                   -> bounded (Just sizeType) r
      where r = sizeRange r0
    -- Evaluate arithmetic on operands already converted to result type @t@.
    -- Preserves exact numeric and linear bounds when overflow cannot occur;
    -- otherwise falls back to the full type range, keeping linear sums and
    -- differences valid modulo @2^bits@.
    arithmetic t op ia ib =
        let ra = ivRange ia
            -- Tighten divisor lower bound using relational facts.
            rb | op `elem` [C.BopDiv, C.BopMod], Just l <- exactForm ib, Just lo <- lowerLin (typedFacts ctx facts l) l =
                   intersectRange (ivRange ib) (Range (Just lo) Nothing)
               | otherwise = ivRange ib
            -- Signed overflow in +, -, * is undefined behaviour (checked
            -- separately by 'overflowFailures'), so clamp to the signed range.
            undefinedOverflow = op `elem` [C.BopPlus, C.BopMinus, C.BopMul] && maybe False itSigned t
            inType = maybe id (\it -> if undefinedOverflow then intersectRange (itHolds it) else id) t
            -- When operand ranges alone might overflow, tighten them using
            -- relational inequalities before rechecking wrap.
            related iv r' = maybe r' (\x -> intersectRange r' (rangeOfLin (typedFacts ctx facts x) x)) (exactForm iv)
            evalArith r1 r2
                | op `elem` [C.BopLsh, C.BopRsh] =
                    let w = fewestBits t
                    in if w == 0 || maybe True (< 0) (rLow r1) || maybe True (< 0) (rLow r2) || maybe True (>= w) (rHigh r2)
                       then unknownRange
                       else let res = rangeArith op r1 r2
                            in case (op, t) of
                                (C.BopLsh, Just it) | itSigned it, Just hi <- rHigh res, Just maxV <- rHigh (itCanHold it), hi > maxV -> unknownRange
                                _ -> res
                | otherwise = rangeArith op r1 r2
            (ra', rb')
                | undefinedOverflow || noWrap t op ra rb (inType (evalArith ra rb)) = (ra, rb)
                | otherwise = (related ia ra, related ib rb)
            numbers = inType (evalArith ra' rb')
            fits r = undefinedOverflow || noWrap t op ra' rb' r
            anything = maybe unknownRange itCanHold t
            sumForm = do
                guard (op `elem` [C.BopPlus, C.BopMinus])
                (la, ma) <- ivForm ia
                (lb, mb) <- ivForm ib
                Just ((if op == C.BopPlus then linPlus else linMinus) la lb, ma, mb)
            -- Multiplication of a linear form by a constant, if it cannot wrap.
            productForm = do
                guard (op == C.BopMul)
                la <- exactForm ia
                lb <- exactForm ib
                l <- case (Map.null (linVars la), Map.null (linVars lb)) of
                    (True, _) -> Just (linScale (linConst la) lb)
                    (_, True) -> Just (linScale (linConst lb) la)
                    _         -> Nothing
                let numbers' = inType (rangeArith op (related ia ra) (related ib rb))
                guard (undefinedOverflow || maybe False (numbers' `within`) (itHolds <$> t))
                return (IntValue t (rangeOfLin facts l `intersectRange` numbers') (Just (l, Nothing)) [] [])
            -- Bound @la / s@ when @la >= 0@ and @s >= 1@ is a single variable
            -- (such as symbolic @sizeof(T)@) by checking multiples @c * s@
            -- present in relational inequalities.
            quotient = do
                guard (op == C.BopDiv)
                la <- exactForm ia
                lb <- exactForm ib
                [(s, 1)] <- Just (Map.toList (linVars lb))
                guard (linConst lb == 0)
                let fs = typedFacts ctx (typedFacts ctx facts la) lb
                    holds l = lowerLinAtLeast fs 0 l
                    times = sort (nubOrd [ abs c | Facts{} <- [fs], cg <- Map.keys (fIneqs fs), Just c <- [Map.lookup s (coeffsMap cg)], c /= 0 ])
                guard (holds (lb `linMinus` linConstant 1) && holds la)
                hi <- find (\c -> holds (linScale c lb `linMinus` la)) times
                let lo = fromMaybe 0 (find (\c -> holds (la `linMinus` linScale c lb)) (reverse times))
                return (bounded t (Range (Just lo) (Just hi) `intersectRange` numbers))
            -- Bitwise @|@ or @&@ equivalent to adding a constant offset
            -- ('bitsAsSum').
            bitForm = listToMaybe
                [ IntValue t (rangeOfLin facts l `intersectRange` numbers) (Just (l, Nothing)) [] []
                | op `elem` [C.BopBitOr, C.BopBitAnd]
                , (ix, ry) <- [(ia, rb), (ib, ra)]
                , Just lx <- [exactForm ix]
                , Just d <- [bitsAsSum op (ivRange ix) ry]
                , let l = lx `linPlus` linConstant d ]
            -- Propagate linear upper bounds through +, -, and % (for @a % b@
            -- with @a >= 0@ and @b >= 1@, the remainder is at most @b - 1@).
            atMost
                | not (fits numbers) = []
                | op == C.BopPlus = moved linPlus ia ib ++ moved linPlus ib ia ++ ranged rHigh ia rb ++ ranged rHigh ib ra
                | op == C.BopMinus = moved linMinus ia ib ++ ranged (fmap negate . rLow) ia rb
                | op == C.BopMod, maybe False (>= 0) (rLow ra), maybe False (>= 1) (rLow rb) =
                    [ l `linMinus` linConstant 1 | Just l <- [exactForm ib] ]
                | otherwise = []
            -- Propagate linear lower bounds through + and -.
            atLeast
                | not (fits numbers) = []
                | op == C.BopPlus = movedUp linPlus ia ib ++ movedUp linPlus ib ia ++ ranged rLow ia rb ++ ranged rLow ib ra
                | op == C.BopMinus = movedUp linMinus ia ib ++ ranged (fmap negate . rHigh) ia rb
                | otherwise = []
            moved f ix iy = [ f u l | u <- ivAtMost ix, Just l <- [exactForm iy] ]
            movedUp f ix iy = [ f u l | u <- ivAtLeast ix, Just l <- [exactForm iy] ]
            -- Shift a non-constant linear form by a range endpoint of the other
            -- operand.
            ranged end ix ry = [ l `linPlus` linConstant k | Just l <- [exactForm ix], not (Map.null (linVars l)), Just k <- [end ry] ]
            value' = case (productForm <|> quotient <|> bitForm, sumForm) of
                (Just iv, _) -> iv
                (_, Just (l, Nothing, Nothing))
                    | let r = rangeOfLin facts l `intersectRange` numbers
                    , fits r -> IntValue t r (Just (l, Nothing)) [] []
                (_, Just (l, ma, mb)) ->
                    let range = if fits numbers then numbers else anything
                    in IntValue t range (Just (l, Just (minimum (fewestBits t : catMaybes [ma, mb])))) [] []
                (_, Nothing) -> bounded t (if fits numbers then numbers else anything)
        in value' { ivAtMost = atMost, ivAtLeast = if isJust (exactForm value') then [] else atLeast }

-- | Get the value of a count that is multiplied by a size. It's converted to at
-- least @size_t@ before that, so a negative count becomes a huge one.
countValue :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> IntValue
countValue ctx facts e = convertRelated ctx facts (commonType sizeType <$> ivType iv) iv
  where iv = intValue ctx facts e

-- | Exact linear form of an integer expression, if known.
formOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Lin
formOf ctx facts = exactForm . intValue ctx facts

rangeOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Range
rangeOf ctx facts = ivRange . intValue ctx facts

-- | Exact linear form of an integer expression after conversion to @to@.
convertedForm :: FunctionCtx Text -> Facts -> Maybe IntType -> C.Node (Lexeme Text) -> Maybe Lin
convertedForm ctx facts to = exactForm . convertValue ctx facts to . intValue ctx facts

transferStmt :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
transferStmt ctx facts stmt = transferOne ctx (keptPlaces ctx stmt) (countedDown ctx facts stmt) stmt

-- | Before decrementing an object-count field in 'envLive', assume the count
-- is non-zero (since the object being released is still counted).
countedDown :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
countedDown ctx facts = \case
    Fix (ExprStmt (Fix (UnaryExpr C.UopDecr x)))
        | Just k <- fieldKey ctx (unParen x), Set.member k (envLive (fcEnv ctx)) ->
            narrow ctx True (Fix (BinaryExpr x C.BopNe (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger "0"))))) facts
    _ -> facts

-- | Add 'envAtMost'/'envAtLeast' bounds for a call result tested straight
-- after, once the test shows it's >= 0 (negative means failure).
testedCall :: FunctionCtx Text -> C.Node (Lexeme Text) -> Facts -> Facts
testedCall _ _ Unreached = Unreached
testedCall ctx cond facts = case getLexeme cond >>= \(L pos _ _) -> Map.lookup pos (fcCallTests ctx) of
    Just (v, f, args, casts) | lowerLinAtLeast facts 0 (linVar v) -> resultBounds ctx (const True) v f args casts facts
    _ -> facts

-- | Add 'envAtMost' and 'envAtLeast' bounds for local @v@ holding @f(args)@
-- (callers check @v >= 0@). Only uses arguments made from constants and
-- unescaped non-global locals where @steady@ holds, so @f@ can't change them.
resultBounds :: FunctionCtx Text -> (Text -> Bool) -> Text -> Text -> [C.Node (Lexeme Text)] -> [CType] -> Facts -> Facts
resultBounds ctx steady v f args casts facts
    | Map.notMember f (fcTypes ctx), Set.notMember v (fcEscaped ctx)
    , Just sig <- Map.lookup f (envFunctions env)
    , Just vt <- Map.lookup v (fcTypes ctx) >>= integerType env
    , let rt = integerType env (sigReturn sig)
          callRange = Map.findWithDefault (maybe unknownRange itCanHold rt) f (envIntReturns env)
          preserves = \case
              (cur, ct : rest) -> maybe False (\it -> keepsValue cur (Just it) callRange && preserves (Just it, rest)) (integerType env ct)
              (cur, [])        -> keepsValue cur (Just vt) callRange
    , preserves (rt, casts) =
        List.foldl' (flip addIneq) facts $
            [ (u `linPlus` linConstant d) `linMinus` linVar v
            | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtMost env))
            , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
            , own arg
            , u <- upperForms facts (convertValue ctx facts (integerType env (paramType param)) (intValue ctx facts arg))
            ] ++
            [ linVar v `linMinus` (l `linPlus` linConstant d)
            | (k, d) <- Map.toList (Map.findWithDefault Map.empty f (envAtLeast env))
            , (Just param, arg) <- take 1 (drop k (zip (sigParams sig) args))
            , own arg
            , Just l <- [exactForm (convertValue ctx facts (integerType env (paramType param)) (intValue ctx facts arg))]
            ]
    | otherwise = facts
  where
    env = fcEnv ctx
    own arg = and
        [ case x of
            VarExpr (L _ _ w) -> Map.member w (envConstants env) || (Map.member w (fcTypes ctx) && Set.notMember w (fcEscaped ctx) && not (Map.member w (envGlobals env)) && steady w)
            LiteralExpr{}     -> True
            BinaryExpr{}      -> True
            ParenExpr{}       -> True
            CastExpr{}        -> True
            SizeofType{}      -> True
            _                 -> False
        | Fix x <- subnodes arg ]

-- | Check that the byte count of a struct with extra room ('roomFor') isn't cut
-- off when it's converted to an integer type. We assume that it fits in the
-- target's @size_t@ if it fits in 64 bits.
roomFits :: FunctionCtx Text -> Facts -> Maybe IntType -> (Text, Text, C.Node (Lexeme Text), Integer) -> Bool
roomFits ctx facts t (st, f, n, _) = fromMaybe False $ do
    let iv = intValue ctx facts n
        Range lo hi = relatedRange ctx facts iv
    least <- lo
    most <- hi
    whole <- rHigh (sizeRange (envNamedSize env st))
    each <- Map.lookup st (envStructs env) >>= Map.lookup f >>= rHigh . sizeRange . typeBytes env . (\t' -> (resolveType env t') { ctDims = [] })
    let bytes = Range (Just 0) (Just (whole + most * each))
    return (least >= 0 && bytes `within` itCanHold sizeType && keepsValue (Just sizeType) t bytes)
  where
    env = fcEnv ctx

-- | The places in the caller that we keep the old values of ('beforeVar') when a
-- function is called.
snapshotsFor :: FunctionCtx Text -> Call -> [Text]
snapshotsFor ctx call@(f, _) = nub
    [ n
    | Just (name, _) <- [signatureOf ctx f]
    , pl <- [ p | (p, _, _, _) <- Map.findWithDefault [] name (envMadeChanges env) ] ++ [ p | (p, _, _) <- Map.findWithDefault [] name (envKeptSums env) ]
    , Just n <- [argPlace ctx call pl]
    ]
  where
    env = fcEnv ctx

-- | Forget the old values if a condition has calls that we haven't applied yet.
-- They belong to another call.
withoutSnapshots :: C.Node (Lexeme Text) -> Facts -> Facts
withoutSnapshots c facts = case facts of
    Facts{fInts = is, fLinear = linear, fIneqs = ineqs} | not (changesNothing c) ->
        List.foldl' (flip forgetInt) facts (Set.filter ("#before" `T.isSuffixOf`) (Map.keysSet is <> Map.keysSet linear <> foldMap (Map.keysSet . coeffsMap) (Map.keys ineqs)))
    _ -> facts

-- | Apply a statement's effects while sparing places in @spared@ (places a
-- fallible call leaves unchanged on failure, which are forgotten on the
-- non-failure branch by 'settled').
transferOne :: FunctionCtx Text -> [Text] -> Facts -> C.Node (Lexeme Text) -> Facts
transferOne _ _ Unreached _ = Unreached
transferOne ctx spared facts stmt@(Fix node) = case node of
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [cond])) ->
        testedCall ctx cond (narrowAfter ctx True cond facts)
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_false"))) [cond])) ->
        testedCall ctx cond (narrowAfter ctx False cond facts)
    -- Assume an @assert@ condition holds afterwards; unprovable assertions are
    -- reported separately by 'assertFailures'.
    ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "assert"))) [cond])) ->
        narrowAfter ctx True cond (transferStmt ctx facts (Fix (ExprStmt cond)))
    VLA _ (L _ _ name) size ->
        let facts' = changed
        in case lengthSize ctx facts' size of
            Just sz -> setNewPointer name (arrayOrigin name) sz facts'
            Nothing -> forgetVar name facts'
    VarDeclStmt d mInit -> case declType (fcEnv ctx) d of
        -- Preserve paths through a parameter copy ('fcParamCopies') instead of
        -- resetting them.
        Just (name, ty) -> roomy name mInit (zeroed (sized d name mInit (declare ctx name ty mInit ((if name `elem` fcParamCopies ctx then id else fresh name mInit) (forgetVar name changed)))))
        Nothing         -> changed
    _ -> changed
  where
    roomy name mInit fs
        -- Snapshot the trailing-array element count at declaration.
        | Just room@(_, _, n, extra) <- Map.lookup name (fcRooms ctx) =
            case formOf ctx fs n of
                Just l | roomFits ctx fs (Map.lookup name (fcTypes ctx) >>= integerType (fcEnv ctx)) room ->
                    setIntLin (roomVar name) (l `linPlus` linConstant extra) (forgetInt (roomVar name) fs)
                _ -> forgetInt (roomVar name) fs
        -- The allocator may have been given fewer bytes than that.
        | Just (_, v) <- Map.lookup name (fcTrailed ctx)
        , maybe True (< 1) (mInit >>= sizeOf ctx facts >>= lowerBound facts) = forgetInt (roomVar v) fs
        | Just (f, v) <- Map.lookup name (fcTrailed ctx)
        , field <- name <> "->" <> f = setNewPointer field (arrayOrigin field) (Size (linVar (roomVar v))) fs
        | otherwise = fs
    -- Order: call effects -> address-taken -> out-pointers/postconditions ->
    -- assignments -> escaped stores -> out-params and zeroing.
    exprs = statementExprs stmt
    calls = callsIn exprs
    effectsOf (f, args) = callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) f args
    callsWithEffects = [ (call, effectsOf call) | call <- calls ]
    effects = foldMap snd callsWithEffects
    called
        | null calls = marked
        | otherwise = forgetTyped ctx (unspared (writtenThrough ctx calls)) (forgetPaths ctx (unspared (changedByCalls ctx calls effects)) marked)
    unspared = if null spared then id else filter (`notElem` spared)
    marked = if null spared then snapshotted else List.foldl' (\fs n -> setRange (sparedMark n) (exactly 1) fs) snapshotted spared
    -- Snapshot pre-call values of places in 'envMadeChanges', 'envKeptSums' or
    -- @inOut@.
    snapshotted
        | null calls = facts
        | otherwise = List.foldl' (\fs n -> setIntLin (beforeVar n) (linVar n) (forgetInt (beforeVar n) fs)) facts
            (concatMap (snapshotsFor ctx) calls ++ inOut)
    -- In-out length fields of OS structs passed to undeclared functions, which
    -- are guaranteed not to increase ('Libraries.inOutLengths').
    inOut =
        [ n
        | call@(Fix (VarExpr (L _ _ f)), args) <- calls
        , Map.notMember f (envFunctions (fcEnv ctx))
        , (k, arg) <- zip [0 ..] args
        , Just t <- [resolveType (fcEnv ctx) <$> exprType ctx arg]
        , ctPointers t == 1, null (ctDims t)
        , Just field <- [Map.lookup (ctName t) Libraries.inOutLengths]
        , Just n <- [lengthIn call k arg field]
        ]
    -- Resolve @&s@ to @s.field@ so the path stays valid if fields change.
    lengthIn call k arg field = case arg of
        Fix (UnaryExpr C.UopAddress x) -> do
            p <- canonical ctx <$> pathOf x
            placeName ctx p { pathSteps = pathSteps p ++ [Field field] }
        _ -> argPlace ctx call (ParamPlace k [Deref, Field field])
    givenNoMore fs = List.foldl' (flip addIneq) fs (concat [ [linVar (beforeVar n) `linMinus` linVar n, linVar n] | n <- inOut ])
    -- Apply postcondition 'envLeaves' ranges and 'envLeavesSums' bounds.
    leftBy fs = case statementCall of
        Just (fe, f, args) ->
            let libLeaves =
                    [ (ParamPlace k [Deref, Field fld], Range (Just lo) Nothing)
                    | Map.notMember f (envFunctions (fcEnv ctx))
                    , (k, fld, lo) <- Map.findWithDefault [] f Libraries.outFieldAtLeast
                    ]
                ranged = List.foldl' (leaveAt (fe, args)) fs (Map.toList (Map.findWithDefault Map.empty f (envLeaves (fcEnv ctx))) ++ libLeaves)
            in List.foldl' (leftSum fe f args) ranged (Map.findWithDefault [] f (envLeavesSums (fcEnv ctx)))
        Nothing -> fs
    statementCall = case unFix stmt of
        ExprStmt e             -> callOf e
        VarDeclStmt _ (Just e) -> callOf e
        -- Bare condition expression from a branch.
        _                      -> callOf stmt
    callOf (Fix e) = case e of
        ParenExpr x                                    -> callOf x
        CastExpr _ x                                   -> callOf x
        UnaryExpr C.UopNot x                           -> callOf x
        AssignExpr _ C.AopEq x                         -> callOf x
        FunctionCall fe@(Fix (VarExpr (L _ _ f))) args -> Just (fe, f, args)
        _                                              -> Nothing
    -- Instantiate a postcondition linear inequality in caller terms.
    leftSum fe f args fs (g, b) = fromMaybe fs $ do
        sig <- Map.lookup f (envFunctions (fcEnv ctx))
        l <- madeSum ctx fe sig args fs g
        return (addIneq (l `linMinus` linConstant b) fs)
    leaveAt call@(_, args) fs (ParamPlace k steps, r) = fromMaybe fs $ do
        steps' <- argSteps (\j -> case drop j args of
                                    Fix (VarExpr (L _ _ i)) : _ | steadyIn ctx call i -> Just i
                                    _ -> Nothing) steps
        path <- case drop k args of
            Fix (VarExpr (L _ _ v)) : _ | steadyIn ctx call v -> Just (Path v steps')
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) : _ | Deref : rest <- steps' -> Just (Path v rest)
            -- Also handle @&path@ arguments for paths with steps.
            Fix (UnaryExpr C.UopAddress x) : _
                | Deref : rest <- steps', Just p <- canonical ctx <$> pathOf x
                , Deref `notElem` pathSteps p || not (changesPlace ctx call (pathRoot p)) -> Just p { pathSteps = pathSteps p ++ rest }
            _ -> Nothing
        name <- placeName ctx path
        return (setRange name (intersectRange r (placeRange ctx name fs)) fs)
    -- Apply call postconditions after forgetting address-taken locations, then
    -- process statement assignments.
    addressed = addressTaken ctx spared callsWithEffects (addressesIn ctx stmt) called
    afterCalls = if null calls then addressed else unordered (leftBy (givenNoMore (givenBack ctx facts calls exprs addressed)))
    assigned = assignments ctx afterCalls stmt
    -- An operand next to a call may still have been read before it.
    unordered fs
        | not (null calls), readsChanged ctx Unordered stmt = joinFacts (sizeHints ctx) facts fs
        | otherwise = fs
    stored
        | Set.null (fcEscaped ctx) = assigned
        | otherwise = forgetTyped ctx
            (nubOrd ([ v | not (null calls), v <- Set.toList (fcEscaped ctx), mayChange (fcSummaries ctx) effects (footprint (fcEnv ctx) (fcTypes ctx) (reachedVar ctx) (Path v [])) ]
                     ++ filter (storedTo ctx exprs) (Set.toList (fcEscaped ctx))))
            assigned
    changed = assignedZeros (if null calls then stored else givenOut ctx spared calls stored)
    -- Initialise tracked integer fields to 0 for freshly zeroed allocations
    -- ('envZeroed').
    zeroed fs = case unFix stmt of
        VarDeclStmt (Fix (VarDecl _ (L _ _ v) [])) (Just rhs) | fromZeroed rhs -> zeros v fs
        _ -> fs
    assignedZeros fs = case unFix stmt of
        ExprStmt (Fix (AssignExpr (Fix (VarExpr (L _ _ v))) C.AopEq rhs)) | fromZeroed rhs -> zeros v fs
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) | zeroConstant rhs, Just p <- pathOf lhs -> zerosIn (canonical ctx p) fs
        _ -> fs
    zeroConstant (Fix e) = case e of
        ParenExpr x       -> zeroConstant x
        VarExpr (L _ _ c) -> Set.member c (envZeroConsts (fcEnv ctx))
        _                 -> False
    -- Set all non-pointer-dereferenced tracked integer fields within @p@ to 0.
    zerosIn p fs = List.foldl' (\acc n -> setRange n (exactly 0) acc) fs
        [ n
        | (n, q) <- Map.findWithDefault [] (pathRoot p) (ixByRoot (fcIndex ctx))
        , q `isPartOf` p
        , Deref `notElem` drop (length (pathSteps p)) (pathSteps q)
        , isJust (Map.lookup n (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx))
        ]
    fromZeroed (Fix e) = case e of
        ParenExpr x -> fromZeroed x
        CastExpr _ x -> fromZeroed x
        FunctionCall (Fix (VarExpr (L _ _ f))) _ -> Set.member f (envZeroed (fcEnv ctx))
        _ -> False
    zeros v fs = List.foldl' (\acc n -> setRange n (exactly 0) acc) fs
        [ n
        | (n, Path _ (Deref : rest)) <- Map.findWithDefault [] v (ixByRoot (fcIndex ctx))
        , Deref `notElem` rest
        , isJust (Map.lookup n (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx))
        ]
    -- Record symbolic sizes (like symbolic @sizeof@) for non-constant array
    -- dimensions, and per-declaration lengths for unsized or 'fcSentinels' 1D
    -- initialiser lists so same-named arrays in separate blocks don't collide.
    sized (Fix (VarDecl _ _ (Fix (DeclSpecArray _ (Just dim)) : _))) name _ fs
        | Just l <- formOf ctx fs dim, not (Map.null (linVars l)) = setNewPointer name (arrayOrigin name) (Size l) fs
    sized d@(Fix (VarDecl _ _ [Fix (DeclSpecArray _ mDim)])) name (Just (Fix (InitialiserList xs))) fs
        | let origin = newOrigin name d
        , Map.member origin (fcSentinels ctx) || isNothing mDim
        , Just sz <- case mDim of
            Nothing -> Just (elements (toInteger (length xs)))
            Just dim -> case rangeOf ctx noFacts dim of
                Range (Just lo) (Just hi) | lo == hi -> Just (elements lo)
                _                                    -> Nothing
        = setNewPointer name origin sz fs
    sized _ _ _ fs = fs
    -- Reset paths rooted at a newly declared variable. Trust buffer/length
    -- pairs unless initialised with a non-zero initialiser list (which may not
    -- yet establish the pair invariant). The parts of a struct that the list
    -- leaves out or sets to zero start as 0, so we trust the pairs in them.
    fresh name mInit fs =
        let ps = pathsWith ctx name
            zeroed' n = or
                [ startsZero ctx t ini (pathSteps q)
                | Just ini@(Fix InitialiserList{}) <- [mInit]
                , Just t <- [resolveType (fcEnv ctx) <$> Map.lookup name (fcTypes ctx)]
                , Just q <- [piPath <$> Map.lookup n (fcPaths ctx)]
                , pathRoot q == name ]
            zeros' = filter zeroed' ps
            reset
                | maybe True given mInit = forgetPaths ctx ps fs
                | otherwise = trust ctx (const False)
                    [ pr | pr <- pairsTouching ctx zeros', all (`elem` zeros') (prBuffer pr : prLength pr : toList (prCount pr) ++ toList (prOffset pr)) ]
                    (forgetPlaces (ps ++ concat [ [prBuffer pr, prLength pr] | pr <- pairsTouching ctx ps ]) fs)
        in List.foldl' (\acc n -> setRange n (exactly 0) acc) reset
            [ n | n <- zeros', isJust (Map.lookup n (fcPaths ctx) >>= piType >>= integerType (fcEnv ctx)) ]
    given (Fix (InitialiserList es)) = all zeroInitialiser es
    given _                          = True

-- | Convert an integer length expression to a buffer 'Size' (symbolic form if
-- known, otherwise its numeric lower bound).
lengthSize :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe Size
lengthSize ctx facts e = case formOf ctx facts e of
    Just l  -> Just (Size l)
    Nothing -> elements <$> rLow (rangeOf ctx facts e)

declare :: FunctionCtx Text -> Text -> CType -> Maybe (C.Node (Lexeme Text)) -> Facts -> Facts
declare ctx name ty mInit facts = case mInit of
    Nothing -> facts
    Just e
        | isPointerType ty && null (ctDims ty) -> assignPointer ctx name e facts
        | isIntegerType (fcEnv ctx) ty -> setInt ctx name ty e facts
        | otherwise -> facts

-- | Update pointer facts for @p = e@: preserve the buffer origin/offset when
-- @e@ has a known cursor, otherwise assign a fresh origin with @e@'s size.
assignPointer :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts
assignPointer ctx p e facts0 = nonNullGiven ctx p e facts0 $ case cursorOf ctx facts e of
    _ | maybe False (\t -> seenAnew ctx t e) (Map.lookup p (fcTypes ctx)) -> forgetVar p facts
    Just (o, off, base) -> setPointer p o off base facts
    Nothing -> case sizeOf ctx facts e of
        Just sz -> setNewPointer p (newOrigin p e) sz facts
        Nothing -> forgetVar p facts
  where
    facts = forgetInt (nullVar p) facts0

-- | Record postconditions ('envNonNull' and 'envMadeSums') that hold once
-- call-returned pointer @p@ is proved non-null, gated on a 0/1 indicator
-- @'nullVar' p@ (1 when null). Indirect calls keep only facts that hold for
-- every possible callee.
nonNullGiven :: FunctionCtx Text -> Text -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
nonNullGiven ctx p e before after = case unParen e of
    Fix (CastExpr _ x) -> nonNullGiven ctx p x before after
    Fix (FunctionCall fe args)
        | gs@(_ : _) <- everyCalleeOf ctx fe
        , Just (sig : _) <- traverse (`Map.lookup` envFunctions env) gs ->
            let z = nullVar p
                ranges = maybe Map.empty (foldl1 (Map.intersectionWith hull)) (traverse (`Map.lookup` envNonNull env) gs)
                -- Linear bounds common to all possible callees, using the
                -- weakest (minimum) lower bound across callees.
                sums = Map.toList $ foldl1 (Map.intersectionWith min)
                    [ Map.fromListWith max (Map.findWithDefault [] g (envMadeSums env)) | g <- gs ]
                -- Encode @s >= b@ when @z == 0@ as @s - b + m * z >= 0@, where
                -- @m@ is the maximum possible shortfall.
                made =
                    [ Lin (Map.insert z m vars) (c - b)
                    | (g, b) <- sums
                    , Just l@(Lin vars c) <- [madeSum ctx fe sig args after g]
                    , not (Map.member z vars)
                    , Just lo <- [lowerLin (typedFacts ctx after l) l]
                    , let m = b - lo
                    , m > 0
                    ]
                bounds =
                    [ ineq
                    | (k, r) <- Map.toList ranges
                    , Just arg <- [lookup k (zip [0 ..] args)]
                    , Just (Just param) <- [lookup k (zip [0 ..] (sigParams sig))]
                    , not (changesArg ctx (fe, args) arg)
                    , let iv = intValue ctx before arg
                    , keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv)
                    , Just (Lin vars c) <- [exactForm iv]
                    , [(v, 1)] <- [Map.toList vars]
                    , Just t <- [Map.lookup v (fcTypes ctx) >>= integerType env]
                    , Range (Just tlo) (Just thi) <- [itCanHold t]
                    , let m = thi - tlo
                    , ineq <- [ Lin (Map.fromList [(v, 1), (z, m)]) (c - lo) | Just lo <- [rLow r] ]
                           ++ [ Lin (Map.fromList [(v, -1), (z, m)]) (hi - c) | Just hi <- [rHigh r] ]
                    ]
            in if null (bounds ++ made) then after else List.foldl' (flip addIneq) (setRange z (Range (Just 0) (Just 1)) after) (bounds ++ made)
    _ -> after
  where
    env = fcEnv ctx

-- | Instantiate a callee linear expression ('envMadeSums') in the caller's
-- variables and tracked paths, succeeding only when every referenced variable
-- or path is unmodified by the call.
madeSum :: FunctionCtx Text -> C.Node (Lexeme Text) -> Signature -> [C.Node (Lexeme Text)] -> Facts -> Map ParamPlace Integer -> Maybe Lin
madeSum ctx fe sig args fs g = List.foldl' linPlus (linConstant 0) <$> traverse (madeTerm ctx fe sig args fs) (Map.toList g)

-- | Instantiate one scaled term of a 'madeSum' expression.
madeTerm :: FunctionCtx Text -> C.Node (Lexeme Text) -> Signature -> [C.Node (Lexeme Text)] -> Facts -> (ParamPlace, Integer) -> Maybe Lin
madeTerm ctx fe sig args fs (ParamPlace k steps, n) = do
    arg <- lookup k (zip [0 ..] args)
    linScale n <$> case steps of
        [] -> do
            Just param <- lookup k (zip [0 ..] (sigParams sig))
            let iv = intValue ctx fs arg
            guard (keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv))
            exactForm iv <* guard (not (changesArg ctx (fe, args) arg))
        _ -> case arg of
            Fix (VarExpr (L _ _ v)) | steadyIn ctx (fe, args) v -> do
                steps' <- argSteps fixedArg steps
                linVar <$> placeName ctx (Path v steps')
            -- Dereferencing @&v@ simplifies directly to @v@.
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) | Deref : rest <- steps -> do
                steps' <- argSteps fixedArg rest
                linVar <$> placeName ctx (Path v steps')
            Fix (UnaryExpr C.UopAddress x)
                | Deref : rest <- steps, Just p <- canonical ctx <$> pathOf x
                , Deref `notElem` pathSteps p || not (changesPlace ctx (fe, args) (pathRoot p)) -> do
                    steps' <- argSteps fixedArg rest
                    linVar <$> placeName ctx p { pathSteps = pathSteps p ++ steps' }
            _ -> Nothing
  where
    env = fcEnv ctx
    fixedArg j = case drop j args of
        Fix (VarExpr (L _ _ i)) : _ | steadyIn ctx (fe, args) i -> Just i
        _                                                       -> Nothing

-- | Match integer division @a / k@ of a non-negative non-constant linear
-- expression @a@ by a constant @k >= 1@, returning @(quotientVar, a, k)@
-- constrained by @k * q <= a <= k * q + k - 1@. 'divided' re-establishes these
-- constraints after each statement whenever they are invalidated.
divisionOf :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Integer)
divisionOf ctx facts e = case unFix e of
    BinaryExpr a C.BopDiv b
        | Range (Just k) (Just k') <- rangeOf ctx facts b, k == k', k >= 1
        , let ia = intValue ctx facts a
        , Just la <- exactForm ia
        , not (Map.null (linVars la))
        , maybe False (>= 0) (rLow (ivRange ia)) ->
            Just ("div#" <> showNodePlain e, la, k)
    _ -> Nothing

division :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Maybe (Text, Lin, Integer)
division _ Unreached _ = Nothing
division ctx facts e = do
    d@(q, la, k) <- divisionOf ctx facts e
    d <$ guard (all (\(Lin vars c) -> maybe False (>= negate c) (Map.lookup (mkCoeffs vars) (fIneqs facts))) (divisionSums q la k))

-- | Assign an integer expression @e@ to variable @v@ of type @ty@, preserving
-- exact forms when @ty@ does not truncate or wrap, and retaining symbolic
-- upper/lower bounds ('upperForms') otherwise.
setInt :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
setInt ctx v ty e facts = case unParen e of
    -- For an inlined pure-ternary call, combine direct summary facts with
    -- per-branch relational bounds from 'fromSides'.
    e' | Just (Fix (TernaryExpr c a b)) <- unParen <$> inlinedCall ctx e', all changesNothing [c, a, b] ->
        fromSides v (related [c, a, b]) (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts)) plain
    -- Pure ternary with no single linear form: evaluate both branches and join.
    Fix (TernaryExpr c a b) | all changesNothing [c, a, b], isNothing (formOf ctx facts e) ->
        choice ctx v (setInt ctx v ty a (narrow ctx True c facts)) (setInt ctx v ty b (narrow ctx False c facts))
    _ -> plain
  where
    plain = strung (named (countedBuffers ctx v ty e (returned (unlessNone ctx v ty e facts (givenNone ctx v ty e facts (setIntValue ctx v ty e facts))))))
    -- For @v = strlen(p) + c@, @p@ must have at least @strlen(p) + 1@ elements
    -- remaining (including NUL). This gives @size(p) >= v + 1 - c@. Apply this
    -- only when @p@ uses an unknown size symbol. Concrete or external sizes are
    -- lower bounds and the string could be longer.
    strung fs = case (stringLength (unParen e), fs) of
        (Just (s@(Fix (VarExpr (L _ _ p))), c), Facts{})
            | Just t <- Map.lookup p (fcTypes ctx)
            , let t' = resolveType (fcEnv ctx) t
            , ctPointers t' == 1, null (ctDims t')
            , p /= v
            , Just (Size l) <- sizeOf ctx facts s
            , Map.lookup (sizeName p) (linVars l) == Just 1
            , all (`elem` [sizeName p, offsetVar p]) (Map.keys (linVars l)) ->
                addIneq (l `linMinus` (linVar v `linPlus` linConstant (1 - c))) fs
        _ -> fs
    stringLength (Fix x) = case x of
        FunctionCall (Fix (VarExpr (L _ _ "strlen"))) [s] | Map.notMember "strlen" (fcTypes ctx) -> Just (unParen s, 0)
        BinaryExpr a C.BopPlus b
            | Just (s, c) <- stringLength (unParen a), Range (Just k) (Just k') <- rangeOf ctx facts b, k == k' -> Just (s, c + k)
            | Just (s, c) <- stringLength (unParen b), Range (Just k) (Just k') <- rangeOf ctx facts a, k == k' -> Just (s, c + k)
        _ -> Nothing
    -- For a @bool@ assigned an ordered comparison @a <op> b@ of linear forms,
    -- relate @v@ (0 or 1) to both the comparison and its negation via big-M
    -- linear inequalities.
    named fs = case (unFix (unParen e), fs) of
        (BinaryExpr a op b, Facts{})
            | resolveType (fcEnv ctx) ty == CType "bool" 0 []
            , Just cmp <- comparison op
            , cmp `notElem` [CEq, CNe]
            , let ia = intValue ctx facts a
                  ib = intValue ctx facts b
                  t = commonType <$> ivType ia <*> ivType ib
            , Just la <- exactForm (convertRelated ctx facts t ia)
            , Just lb <- exactForm (convertRelated ctx facts t ib)
            , not (linMentions v la || linMentions v lb) ->
                let d = la `linMinus` lb
                    -- Linear form >= 0 iff comparison @k@ is true.
                    holdsWhere k = case k of
                        CLt -> linConstant (-1) `linMinus` d
                        CLe -> linScale (-1) d
                        CGt -> d `linMinus` linConstant 1
                        _   -> d
                    -- Big-M slack needed when the comparison does not hold.
                    offBy l = max 0 . negate <$> lowerLin (typedFacts ctx facts l) l
                    yes = holdsWhere cmp
                    no = holdsWhere (negateCmp cmp)
                    withYes gs = maybe gs (\m -> addIneq (yes `linPlus` linConstant m `linMinus` linScale m (linVar v)) gs) (offBy yes)
                    withNo gs = maybe gs (\m -> addIneq (no `linPlus` linScale m (linVar v)) gs) (offBy no)
                in withNo (withYes fs)
        _ -> fs
    -- Variables in @es@ plus any variables linked to them in 'fIneqs'.
    related es = case facts of
        Facts{} ->
            let vs = Set.fromList [ w | x <- es, Fix (VarExpr (L _ _ w)) <- subnodes x ]
            in Set.toList (vs <> Set.fromList [ w | cg <- Map.keys (fIneqs facts), let g = coeffsMap cg, any (`Map.member` g) vs, w <- Map.keys g ])
        Unreached -> []
    returned fs = List.foldl' (\gs u -> addIneq (u `linMinus` linVar v) gs) fs
        [ u | (u, rt) <- placesReturnedAtMost ctx e, rt == integerType (fcEnv ctx) ty, isJust rt ]

-- | Track a 0/1 sentinel indicator ('noneVar') for an unsigned variable in
-- 'fcCompared' where type maximum @k@ means "none". Set @z = 1@ when assigned
-- @k@, @z = 0@ when assigned @< k@ (if already tracked), and @[0, 1]@
-- otherwise. Link them with @k*z <= v <= k - 1 + z@.
givenNone :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
givenNone ctx v ty e before after = case integerType (fcEnv ctx) ty of
    Just t | Set.member v (fcCompared ctx), not (itSigned t), Just k <- rHigh (itHolds t) ->
        let r = ivRange (convertValue ctx before (Just t) (intValue ctx before e))
            z = noneVar v k
            linked zr = List.foldl' (flip addIneq) (setRange z zr (forgetInt z after))
                [ linVar v `linMinus` linScale k (linVar z)
                , linConstant (k - 1) `linPlus` linVar z `linMinus` linVar v ]
        in if r == exactly k then linked (exactly 1)
           else if not (had z) then after
           else if maybe False (< k) (rHigh r) then linked (exactly 0)
           else linked (Range (Just 0) (Just 1))
    _ -> after
  where
    had z = case before of
        Facts{fInts = is} -> Map.member z is
        Unreached         -> False

-- | Encode conditional call upper bounds ('envAtMostUnless') when @v@ is
-- assigned a call that returns at most @u@ unless it returns sentinel @k@.
-- Introduces 0/1 indicator @z = 'noneVar' v k@ with @k*z <= v <= k - 1 + z@
-- and @v <= u + (k + 1)*z@ (for @u >= -1@), so proving @v != k@ forces @z = 0@
-- and yields @v <= u@.
unlessNone :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts -> Facts
unlessNone ctx v ty e before after = case e of
    Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args)
        | Just (k, most) <- Map.lookup f (envAtMostUnless env)
        , Just sig <- Map.lookup f (envFunctions env)
        , Just t <- integerType env (sigReturn sig)
        , integerType env ty == Just t
        , let z = noneVar v k
        , let us = [ u `linPlus` linConstant d
                   | (j, d) <- Map.toList most
                   , (Just param, arg) <- take 1 (drop j (zip (sigParams sig) args))
                   , not (changesArg ctx (fe, args) arg)
                   , u <- upperForms before (convertValue ctx before (integerType env (paramType param)) (intValue ctx before arg))
                   , not (linMentions v u)
                   , lowerLinAtLeast before (-1) (u `linPlus` linConstant d)
                   ]
        , not (null us) ->
            let linked = List.foldl' (flip addIneq) (setRange z (Range (Just 0) (Just 1)) (forgetInt z after))
                    [ linVar v `linMinus` linScale k (linVar z)
                    , linConstant (k - 1) `linPlus` linVar z `linMinus` linVar v ]
            in List.foldl' (\fs u -> addIneq (u `linMinus` linVar v `linPlus` linScale (k + 1) (linVar z)) fs) linked us
    _ -> after
  where
    env = fcEnv ctx

setIntValue :: FunctionCtx Text -> Text -> CType -> C.Node (Lexeme Text) -> Facts -> Facts
setIntValue ctx v ty e facts =
    let iv = convertValue ctx facts (integerType (fcEnv ctx) ty) (intValue ctx facts e)
        r = ivRange iv
    in case exactForm iv of
        -- Populate path ranges before linking @v@ to @l@, and tighten the
        -- 'fLinear' root's range to match @v@.
        Just l | not (linMentions v l) ->
            let known = List.foldl' (\acc w -> if Map.member w (fcPaths ctx) then withRange ctx w acc else acc) facts (Map.keys (linVars l))
                fs = setIntLin v l known
                r' = intersectRange r (placeRange ctx v fs)
                fs' = setRange v r' fs
            in case fs' of
                Facts{} | Just (root, d) <- Map.lookup v (fLinear fs') ->
                    setRange root (intersectRange (Range (subtract d <$> rLow r') (subtract d <$> rHigh r')) (placeRange ctx root fs')) fs'
                _ -> fs'
        -- Unsigned sum that can wrap at most once (@0 <= l < 2^(bits+1)@):
        -- introduce 0/1 'wrapVar' @w@ with @v = l - 2^bits * w@ so a later
        -- overflow check can distinguish wrapped from unwrapped cases.
        _ | Just (l, Just bits) <- ivForm iv
          , not (linMentions v l)
          , Just t <- integerType (fcEnv ctx) ty
          , not (itSigned t), itHolds t == itCanHold t
          , rHigh (itHolds t) == Just (2 ^ bits - 1)
          , Range (Just lo) (Just hi) <- rangeOfLin facts l
          , lo >= 0, hi < 2 ^ (bits + 1) ->
            let w = wrapVar v
                back = linVar v `linMinus` l `linPlus` linScale (2 ^ bits) (linVar w)
            in List.foldl' (flip addIneq) (setRange w (Range (Just 0) (Just 1)) (setRange v r (forgetInt w facts)))
                   [back, linScale (-1) back]
        _ -> List.foldl' (flip addIneq) (setRange v r facts)
                 ([ l `linMinus` linVar v | l <- upperForms facts iv, not (linMentions v l) ]
                  ++ [ linVar v `linMinus` l | l <- ivAtLeast iv, not (linMentions v l) ])

-- | Apply all assignments, increments, and decrements in a statement in
-- evaluation order, handling short-circuiting @&&@/@||@ and @?:@ path-
-- sensitively and skipping unevaluated @sizeof@ operands.
assignments :: FunctionCtx Text -> Facts -> C.Node (Lexeme Text) -> Facts
assignments ctx = go
  where
    go Unreached _ = Unreached
    go fs e = stepEval fs (go fs)
        (\truth a b ->
            let fa = go fs a
            in if hasSideAssign b
               then joinFacts (sizeHints ctx) (narrowAfter ctx (not truth) a fa) (go (narrowAfter ctx truth a fa) b)
               else fa)
        (\c a b ->
            let fc = go fs c
            in if hasSideAssign a || hasSideAssign b
               then joinFacts (sizeHints ctx) (go (narrowAfter ctx True c fc) a) (go (narrowAfter ctx False c fc) b)
               else fc)
        (\(Fix node) -> case node of
            AssignExpr lhs op rhs -> apply (go fs rhs) (Left (lhs, op, rhs))
            UnaryExpr C.UopIncr x -> apply (go fs x) (Right (x, 1))
            UnaryExpr C.UopDecr x -> apply (go fs x) (Right (x, -1))
            _                     -> List.foldl' go fs node)
        e
    hasSideAssign = anyEvaluated $ \case
        Fix AssignExpr{}                                    -> True
        Fix (UnaryExpr o _) | o `elem` [C.UopIncr, C.UopDecr] -> True
        _                                                   -> False
    typeOfVar = typeOfPlace ctx
    apply before = \case
        Left (lhs, op, rhs) -> case placeOf ctx lhs of
            Nothing -> unknownStore lhs before
            Just v -> let facts = (if op == C.AopEq then id else inField lhs v before) (beforeStore lhs (rhs <$ guard (op == C.AopEq)) v before) in case (typeOfVar v, op) of
                (Just ty, C.AopEq)
                    | isPointerType ty -> assignPointer ctx v rhs facts
                    | Just (op', e) <- selfMove facts v rhs -> apply before (Left (lhs, op', e))
                    | isPairMember ctx v -> fromItself v ty rhs facts (setInt ctx v ty rhs (keepingOld v facts))
                    | otherwise        -> fromItself v ty rhs facts (setInt ctx v ty rhs (forgetInt v facts))
                (Just ty, C.AopPlus)
                    | isPointerType ty -> movePointer v (formOf ctx facts rhs) (rangeOf ctx facts rhs) facts
                    | Just l <- formOf ctx facts rhs, not (linMentions v l) -> moveIntFitting v ty (ivType (intValue ctx facts rhs)) l facts
                    | let iv = intValue ctx facts rhs, isJust (rLow (ivRange iv)) || isJust (rHigh (ivRange iv)) ->
                        fromItself v ty (Fix (BinaryExpr (var v) C.BopPlus rhs)) facts (moveIntRangeFitting v ty (ivType iv) (ivRange iv) facts)
                    | otherwise -> fromItself v ty (Fix (BinaryExpr (var v) C.BopPlus rhs)) facts (forgetVar v facts)
                (Just ty, C.AopMinus)
                    | isPointerType ty ->
                        movePointer v (linScale (-1) <$> formOf ctx facts rhs) (rangeArith C.BopMinus (exactly 0) (rangeOf ctx facts rhs)) facts
                    | Just l <- formOf ctx facts rhs, not (linMentions v l) ->
                        moveIntFitting v ty (ivType (intValue ctx facts rhs)) (linScale (-1) l) facts
                    | let iv = intValue ctx facts rhs, let r' = rangeArith C.BopMinus (exactly 0) (ivRange iv), isJust (rLow r') || isJust (rHigh r') ->
                        fromItself v ty (Fix (BinaryExpr (var v) C.BopMinus rhs)) facts (moveIntRangeFitting v ty (ivType iv) r' facts)
                    | otherwise -> fromItself v ty (Fix (BinaryExpr (var v) C.BopMinus rhs)) facts (forgetVar v facts)
                (Just ty, _)
                    | not (isPointerType ty), Just bop <- assignToBinOp op ->
                        fromItself v ty (Fix (BinaryExpr (var v) bop rhs)) facts (forgetVar v facts)
                _ -> forgetVar v facts
        Right (x, k) -> case placeOf ctx x of
            Nothing -> unknownStore x before
            Just v -> let facts = inField x v before (beforeStore x Nothing v before) in case typeOfVar v of
                Just ty
                    | isPointerType ty -> movePointer v (Just (linConstant k)) (exactly k) facts
                    | otherwise        -> moveIntFitting v ty (Just intType) (linConstant k) facts
                Nothing -> forgetVar v facts
    -- Reading a field gives its global range, but the facts don't have it. We
    -- need it to know the new value if the store changes the old one.
    inField x v before fs = case typeOfVar v of
        Just ty | Map.member v (fcPaths ctx), not (isPointerType ty) ->
            let known = intersectRange (placeRange ctx v fs) (ivRange (intValue ctx before x))
            -- We may not know the range of the field yet.
            in if isEmptyRange known then fs else setRange v known fs
        _ -> fs
    -- For self-referential assignments (e.g. @n += f(m - n)@), intersect with
    -- the pre-update result range and keep any @v@-free linear bounds (e.g.
    -- @n <= m@ when @f@ returns at most its argument).
    fromItself v ty e before after
        | mentionsVar v e, Just t <- integerType (fcEnv ctx) ty =
            let iv = convertValue ctx before (Just t) (intValue ctx before e)
                inRange = setRange v (intersectRange (ivRange iv) (Map.findWithDefault (itCanHold t) v (intsOf after))) after
            in List.foldl' (flip addIneq) inRange
                ([ u `linMinus` linVar v | u <- ivAtMost iv, not (linMentions v u) ]
                 ++ [ linVar v `linMinus` l | l <- ivAtLeast iv, not (linMentions v l) ])
        | otherwise = after
    -- Treat @v = v + e@ and @v = v - e@ identically to @v += e@ and @v -= e@
    -- (C performs the same arithmetic conversions for both).
    selfMove fs v (Fix (ParenExpr e)) = selfMove fs v e
    selfMove fs v (Fix (BinaryExpr a op b))
        | placeOf ctx a == Just v, op == C.BopPlus, keeps b  = Just (C.AopPlus, b)
        | placeOf ctx a == Just v, op == C.BopMinus, keeps b = Just (C.AopMinus, b)
        | placeOf ctx b == Just v, op == C.BopPlus, keeps a  = Just (C.AopPlus, a)
      where keeps e = maybe False (not . linMentions v) (formOf ctx fs e)
    selfMove _ _ _ = Nothing
    -- Forget dependent and potentially aliasing paths before storing to @lhs@
    -- (at @v@). We keep the place that @value@ is read from: if @lhs@ is
    -- another name for it, the store doesn't change it.
    beforeStore lhs value v fs = case Map.lookup v (fcPaths ctx) of
        Nothing -> forgetPaths ctx (pathsWith ctx v) fs
        Just info ->
            let mayHit = storeHits ctx lhs (Just (piPath info))
                stored n = (value >>= placeOf ctx) == Just n && typeOfVar n == typeOfVar v
                aliases = [ i | (n, i) <- Map.toList (fcPaths ctx), n /= v, not (stored n), mayHit i ]
                from q = filter (/= pathName (piPath q)) (partsOf ctx (piPath q))
            in forgetPaths ctx (nubOrd (concatMap from (info : aliases) ++ [ pathName (piPath i) | i <- aliases ])) fs
    -- Indirect store to an untracked lvalue: forget paths (including pair
    -- members) with footprints flagged as potentially affected by
    -- 'Effects.mayChange', keeping distinct own-memory roots separate.
    unknownStore lhs fs =
        let sm = fcSummaries ctx
            eff = storeAt sm (fcTypes ctx) (reachedVar ctx) lhs
            inside = [ q | Just q <- [pathOf lhs], inOwnMemory ctx q ]
            mayBe i = all (\q -> pathRoot (piPath i) == pathRoot q || not (inOwnMemory ctx (piPath i))) inside
                && maybe True (\e -> mayChange sm e (piFoot i)) eff
        in forgetPaths ctx [ n | (n, i) <- Map.toList (fcPaths ctx), mayBe i ] fs
    -- Move pointer @p@ by delta @(mForm, r)@: shift its tracked offset when
    -- the resulting offset stays non-negative, or reset to a new origin with
    -- the remaining size when moving forward with only a range known.
    movePointer p mForm r fs = case Map.lookup p (pointersOf fs) of
        Nothing
            | Just sz <- typeOfVar p >>= arrayElements ->
                movePointer p mForm r (setNewPointer p (arrayOrigin p) sz fs)
            | otherwise -> forgetVar p fs
        Just _ -> case mForm of
            Just l | not (linMentions (offsetVar p) l), let fs' = ranged l fs
                   , lowerLinAtLeast fs' 0 l
                     || lowerLinAtLeast fs' 0 (linVar (offsetVar p) `linPlus` l) ->
                moveInt (offsetVar p) l fs'
            _ | maybe False (>= 0) (rLow r) -> case sizeOf ctx fs (var p) >>= advance r of
                Just sz -> setNewPointer p (p <> "#moved") sz fs
                Nothing -> forgetVar p fs
            _ -> forgetVar p fs
    -- Update @v@ by linear delta @l@. Check wrap as @v - (-l)@ so 'noWrap'
    -- rules out crossing the opposite endpoint. On potential overflow: signed
    -- arithmetic in @v@'s type is UB (reported separately), so clamp to the
    -- type range; unsigned addition by a positive constant keeps
    -- @v <= v#before + l@ via 'keepingOld'; otherwise forget @v@.
    moveIntFitting v ty other l fs0 =
        let fs = ranged l (withRange ctx v fs0)
            moved0 = moveInt v l fs
            -- Tighten the updated range using relational bounds on @v + l@.
            exact = rangeOfLin fs (linVar v `linPlus` l)
            moved = setRange v (intersectRange exact (Map.findWithDefault unknownRange v (intsOf moved0))) moved0
            old = Map.findWithDefault unknownRange v (intsOf fs)
            new = Map.findWithDefault unknownRange v (intsOf moved)
            back = rangeOfLin fs (linScale (-1) l)
            t = integerType (fcEnv ctx) ty
        in if noWrap t C.BopMinus old back new then moved
           else case t of
               Just it | undefinedIn it other -> setRange v (intersectRange (itHolds it) new) moved
               Just it | not (itSigned it), Map.null (linVars l), linConst l > 0 ->
                   addIneq (linVar (oldOf v) `linPlus` l `linMinus` linVar v)
                       (setRange v (Range (Just 0) (rHigh (intersectRange (itCanHold it) new))) (keepingOld v fs))
               _                              -> forgetInt v fs0
    -- Update @v@ by an interval delta @r@ when no exact linear form is known
    -- (e.g. summing an array element into a wider accumulator).
    moveIntRangeFitting v ty other r fs0 =
        let fs = withRange ctx v fs0
            old = intersectRange (rangeOfLin fs (linVar v)) (Map.findWithDefault unknownRange v (intsOf fs))
            moved0 = moveIntRange v r fs
            new = rangeArith C.BopPlus old r
            moved = setRange v (intersectRange new (Map.findWithDefault unknownRange v (intsOf moved0))) moved0
            back = rangeArith C.BopMinus (exactly 0) r
            t = integerType (fcEnv ctx) ty
        in if noWrap t C.BopMinus old back new then moved
           else case t of
               Just it | undefinedIn it other -> setRange v (intersectRange (itHolds it) new) moved
               _                              -> forgetVar v fs0
    -- Snapshot @v@ under @v#before@ before forgetting @v@, preserving bounds
    -- relative to its prior value (e.g. a buffer staying at least as large as
    -- a decreased count).
    oldOf v = v <> "#before"
    keepingOld v fs = forgetInt v (setIntLin (oldOf v) (linVar v) (forgetInt (oldOf v) fs))
    -- Populate default C-type ranges for any untracked variables mentioned in
    -- @l@ (such as out-parameter targets).
    ranged l fs = List.foldl' typeRange fs (Map.keys (linVars l))
    typeRange fs v = case typeOfVar v >>= integerType (fcEnv ctx) of
        Just t | Map.notMember v (intsOf fs) -> setRange v (itCanHold t) fs
        _                                    -> fs
    pointersOf Unreached = Map.empty
    pointersOf fs        = fPointers fs
    intsOf Unreached = Map.empty
    intsOf fs        = fInts fs
    var p = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))

-- | Like 'narrowAfter', for a condition with effects that we may not have applied.
narrow :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrow ctx truth e = narrowAfter ctx truth e . withoutSnapshots e

-- | Refine 'Facts' assuming condition @e@ evaluates to @truth@. We must
-- have applied the effects of @e@ just before.
narrowAfter :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrowAfter _ _ _ Unreached   = Unreached
narrowAfter ctx truth e facts
    -- Fold constant boolean and integer conditions directly.
    | Fix (LiteralExpr C.Bool (L _ _ "true")) <- unParen e = if truth then facts else Unreached
    | Fix (LiteralExpr C.Bool (L _ _ "false")) <- unParen e = if truth then Unreached else facts
    | Fix (LiteralExpr C.Int (L _ _ n)) <- unParen e, Just k <- parseIntLiteral n =
        if (k /= 0) == truth then facts else Unreached
    -- Fold comparisons of compile-time constants directly.
    | Fix (BinaryExpr a op b) <- unParen e
    , Just cmp <- comparison op
    , Range (Just x) (Just x') <- envConstRange (fcEnv ctx) a, x == x'
    , Range (Just y) (Just y') <- envConstRange (fcEnv ctx) b, y == y'
    -- A type that can't hold both would change one of them: @-1 < 4U@ is false.
    , let common = commonType <$> ivType (intValue ctx facts a) <*> ivType (intValue ctx facts b)
    , all (\k -> exactly k `within` maybe arithmeticHolds itHolds common) [x, y]
    = if holdsFor cmp x y == truth then facts else Unreached
    | otherwise = unwrapped (madeBy ctx truth e (narrowed ctx truth e (settled ctx truth e facts)))
  where
    holdsFor cmp x y = case cmp of
        CLt -> x < y
        CLe -> x <= y
        CGt -> x > y
        CGe -> x >= y
        CEq -> x == y
        CNe -> x /= y

-- | When a branch confirms a call succeeded, apply success postconditions in
-- caller terms for unmodified arguments: allocated sizes ('envMadeSizes'),
-- pointer stores ('envMadeStores'), linear invariants ('envMadeSums'), and
-- deltas ('envMadeChanges').
madeBy :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
madeBy _ _ _ Unreached = Unreached
madeBy ctx truth (Fix node) facts = case node of
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | Just sig <- Map.lookup f (envFunctions env)
        , if resolveType env (sigReturn sig) == CType "bool" 0 [] then truth else not truth && isJust (integerType env (sigReturn sig)) ->
            made fe f sig args
    BinaryExpr a op b
        | op == (if truth then C.BopNe else C.BopEq)
        , [Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args)] <- [ x | (x, y) <- [(a, b), (b, a)], isNullptr y ]
        , Just sig <- Map.lookup f (envLibrary env)
        , Just fields <- Map.lookup f Libraries.nonNullSets ->
            List.foldl' (summed fe sig args) facts
                [ (Map.fromList [(ParamPlace k [Deref, Field field], n), (ParamPlace j [], negate n)], 0) | (k, field, j) <- fields, n <- [1, -1] ]
    BinaryExpr a op b
        | Just cmp <- comparison op
        , let cmp' = if truth then cmp else negateCmp cmp
        , Just (fe, f, args, c, cmp'') <- case (a, b) of
            (Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args), _) | Just c <- number b -> Just (fe, f, args, c, cmp')
            (_, Fix (FunctionCall fe@(Fix (VarExpr (L _ _ f))) args)) | Just c <- number a -> Just (fe, f, args, c, flipCmp cmp')
            _ -> Nothing
        , Just sig <- Map.lookup f (envFunctions env)
        , Just (Range (Just lo) (Just hi)) <- Map.lookup f (envIntReturns env)
        , hi - lo <= 64
        , [0] <- filter (\v -> holdsCmp cmp'' v c) [lo .. hi] ->
            made fe f sig args
    _ -> facts
  where
    env = fcEnv ctx
    number x = case rangeOf ctx facts x of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing
    holdsCmp cmp v c = case cmp of
        CLt -> v < c
        CLe -> v <= c
        CGt -> v > c
        CGe -> v >= c
        CEq -> v == c
        CNe -> v /= c
    made fe f sig args =
        let sizes = Map.findWithDefault Map.empty f (envMadeSizes env)
            stores = Map.findWithDefault Map.empty f (envMadeStores env)
            kepts = Map.findWithDefault [] f (envKeptSums env)
            sums = Map.findWithDefault [] f (envMadeSums env)
            changes = Map.findWithDefault [] f (envMadeChanges env)
        in if Map.null sizes && Map.null stores && null kepts && null sums && null changes
           then facts
           else
               let changed = changedBy ctx (callEffects (fcSummaries ctx) (fcTypes ctx) (reachedVar ctx) (const Nothing) fe args)
                   sized' = List.foldl' (sized fe sig args) facts (Map.toList sizes)
                   stored' = List.foldl' (storedIn (fe, args)) sized' (Map.toList stores)
                   kept' = List.foldl' (kept fe sig args) stored' kepts
                   summed' = List.foldl' (summed fe sig args) kept' sums
               in tightened changed (List.foldl' (changedTo fe sig args) summed' changes)
    -- Re-tighten existing inequalities involving places modified by the call
    -- using the newly added postconditions.
    tightened changed fs = case fs of
        Facts{} ->
            let low = lowerLin fs
            in List.foldl' (flip addIneq) fs
                [ Lin g (negate b')
                | (cg, b) <- Map.toList (fIneqs fs)
                , let g = coeffsMap cg
                , any (`elem` changed) (Map.keys g)
                , Just b' <- [low (Lin g 0)]
                , b' > b ]
        Unreached -> Unreached
    -- Bound place changes relative to the pre-call snapshot ('beforeVar') plus
    -- a linear combination of integer arguments.
    changedTo fe sig args fs (pl, lin, lo, hi) = fromMaybe fs $ do
        name <- argPlace ctx (fe, args) pl
        terms <- traverse (\(v, n) -> do
                    k <- parseParamIndex v
                    madeTerm ctx fe sig args fs (ParamPlace k [], n)) (Map.toList (linVars lin))
        let d = linVar name `linMinus` linVar (beforeVar name) `linMinus` List.foldl' linPlus (linConstant (linConst lin)) terms
        return $ List.foldl' (flip addIneq) fs
            ([ d `linMinus` linConstant l | Just l <- [lo] ] ++ [ linConstant h `linMinus` d | Just h <- [hi] ])
    kept fe sig args fs (pl, g, b) = fromMaybe fs $ do
        name <- argPlace ctx (fe, args) pl
        rest <- madeSum ctx fe sig args fs (Map.delete pl g)
        let withPlace v = rest `linPlus` linScale (Map.findWithDefault 0 pl g) (linVar v) `linMinus` linConstant b
        addIneq (withPlace name) fs <$ guard (lowerLinAtLeast fs 0 (withPlace (beforeVar name)))
    summed fe sig args fs (g, b) = case madeSum ctx fe sig args fs g of
        Just l  -> addIneq (l `linMinus` linConstant b) fs
        Nothing -> fs
    -- Intersect the pointee of argument @k@ (@&v@ or @*v@ for an unmodified
    -- variable @v@) with the postcondition range @r@.
    storedIn call@(_, args) fs (k, r) = fromMaybe fs $ do
        arg <- lookup k (zip [0 ..] args)
        name <- case arg of
            Fix (UnaryExpr C.UopAddress (Fix (VarExpr (L _ _ v)))) -> Just v
            Fix (VarExpr (L _ _ v)) | steadyIn ctx call v -> placeName ctx (Path v [Deref])
            _ -> Nothing
        return (setRange name (intersectRange r (placeRange ctx name fs)) fs)
    sized fe sig args fs (pl, l) = fromMaybe fs $ do
        name <- argPlace ctx (fe, args) pl
        terms <- traverse (\(p, n) -> do
                    j <- parseParamIndex p
                    arg <- listToMaybe (drop j args)
                    Just param <- listToMaybe (drop j (sigParams sig))
                    let iv = intValue ctx fs arg
                    guard (keepsValue (ivType iv) (integerType env (paramType param)) (ivRange iv))
                    form <- exactForm iv
                    guard (not (changesArg ctx (fe, args) arg))
                    return (linScale n form)) (Map.toList (linVars l))
        let size = List.foldl' linPlus (linConstant (linConst l)) terms
        -- Keep an existing offset-0 size unless the new size is provably >= it.
        case fs of
            Facts{fPointers = ps, fInts = is}
                | Just (Pointer _ (Size known)) <- Map.lookup name ps
                , Map.lookup (offsetVar name) is == Just (exactly 0)
                , not (lowerLinAtLeast fs 0 (size `linMinus` known)) -> Nothing
            _ -> return (setNewPointer name (newOrigin name fe) (Size size) fs)

narrowed :: FunctionCtx Text -> Bool -> C.Node (Lexeme Text) -> Facts -> Facts
narrowed _ _ _ Unreached = Unreached
narrowed ctx truth (Fix node) facts = case node of
    ParenExpr e -> narrowAfter ctx truth e facts
    UnaryExpr C.UopNot e -> narrowAfter ctx (not truth) e facts
    BinaryExpr a C.BopAnd b
        -- Pure conjunction of @!=@ checks: iterate to fixpoint so trimming one
        -- endpoint enables trimming the next (e.g. @x != -1 && x != -2@ when
        -- @x >= -2@).
        | truth, all isUnequal conjuncts -> settleUnequal (length conjuncts) facts
        | truth     -> narrowAfter ctx True b (evaluated b (first True a b))
        | otherwise -> joinFacts (sizeHints ctx) (first False a b) (narrowAfter ctx False b (second True a b))
      where
        conjuncts = andOf a ++ andOf b
        andOf x = case unFix (unParen x) of
            BinaryExpr l C.BopAnd r -> andOf l ++ andOf r
            _                       -> [x]
        isUnequal x = case unFix (unParen x) of
            BinaryExpr _ C.BopNe _ -> changesNothing x
            _                      -> False
        settleUnequal n fs =
            let fs' = List.foldl' (flip (narrowAfter ctx True)) fs conjuncts
            in if n <= 1 || fs' == fs then fs' else settleUnequal (n - 1 :: Int) fs'
    BinaryExpr a C.BopOr b
        | truth     -> joinFacts (sizeHints ctx) (first True a b) (narrowAfter ctx True b (second False a b))
        | otherwise -> narrowAfter ctx False b (evaluated b (first False a b))
    -- Handle @p == nullptr@ / @p != nullptr@ checks.
    BinaryExpr a op b
        | op `elem` [C.BopEq, C.BopNe], isNullptr b -> nullAs (truth == (op == C.BopEq)) a
        | op `elem` [C.BopEq, C.BopNe], isNullptr a -> nullAs (truth == (op == C.BopEq)) b
    -- Compare the offsets of two pointers into the same buffer.
    BinaryExpr a op b
        | Just op' <- comparison op
        , Just (oa, offA, _) <- cursorOf ctx facts a
        , Just (ob, offB, _) <- cursorOf ctx facts b
        , oa == ob, comparableOrigin oa ->
            let op'' = if truth then op' else negateCmp op'
            in holding op'' offA offB (rangeOfLin facts offA) (rangeOfLin facts offB)
    -- Compare integers in the common type. This is valid if conversion
    -- preserves both values or, for @==@, if the operand range span is below
    -- @2^bits@ of the common type.
    BinaryExpr a op b
        | Just op' <- comparison op
        , let op'' = if truth then op' else negateCmp op'
        , let ia = intValue ctx facts a
        , let ib = intValue ctx facts b
        , let t = commonType <$> ivType ia <*> ivType ib
        , all (\iv -> keepsValue (ivType iv) t (ivRange iv)) [ia, ib] || op'' == CEq && closer t [ia, ib] ->
            case (exactForm ia, exactForm ib) of
                (Just fa, Just fb) -> none op'' fa fb (holding op'' fa fb (ivRange ia) (ivRange ib))
                (fa, fb)           -> withBounds op'' fa fb (ivRange ia) (ivRange ib)
    -- Apply argument range guarantees when an 'envTrue' predicate returns true.
    FunctionCall fe@(Fix (VarExpr (L _ _ f))) args
        | truth, Just checked <- Map.lookup f (envTrue (fcEnv ctx)), Just sig <- Map.lookup f (envFunctions (fcEnv ctx)) ->
            List.foldl' (given fe sig args) facts (Map.toList checked)
    _ | maybe False isPointerType (exprType ctx (Fix node)) -> nullAs (not truth) (Fix node)
    -- Treat a bare integer variable or path condition as @x != 0@.
    _ | isJust (readPathOf (Fix node)), isJust (exprType ctx (Fix node) >>= integerType (fcEnv ctx)) ->
        narrowAfter ctx truth (Fix (BinaryExpr (Fix node) C.BopNe (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.IdVar "0"))))) facts
    _ -> facts
  where
    -- Learn that @fa <op> fb@ holds, for two forms with these ranges.
    holding op fa fb ra rb = equated op fa fb (distinct (List.foldl' (flip addIneq) (withBounds op (Just fa) (Just fb) ra rb) (compared op d ++ unequal op d)))
      where
        d = fa `linMinus` fb
        distinct = if op == CNe then addApart d else id
    -- Narrow a variable+constant side (and linearly linked variables).
    withBounds op fa fb ra rb = case (fa >>= single, fb >>= single) of
        (Just (v, k), _) -> boundWithRelated v (shiftRange (negate k) rb) op facts
        (_, Just (v, k)) -> boundWithRelated v (shiftRange (negate k) ra) (flipCmp op) facts
        _                -> facts
    -- The right side of @&&@ and @||@ is evaluated after the left side was
    -- tested, so it can change what we learned from that.
    evaluated e fs
        | changesNothing e = fs
        | otherwise = transferStmt ctx fs (Fix (ExprStmt e))
    -- We only need the result of the left side if the right side has calls.
    second result a b
        | changesNothing b = facts
        | otherwise = evaluated b (first result a b)
    -- Get the facts after the left side, before the right side is evaluated. The
    -- calls on the right didn't change anything yet, so we go back to the old values
    -- of numbers that the left side doesn't change. We leave out lengths, because we
    -- don't have the old size of the buffer.
    first result a b = case callsIn (subnodes b) of
        []    -> narrowAfter ctx result a facts
        calls -> List.foldl' old (narrowAfter ctx result a facts)
            [ n | n <- nub (concatMap (snapshotsFor ctx) calls), not (isPairMember ctx n), not (or [ changesPlace ctx call n | call <- callsIn (subnodes a) ]) ]
    old fs n = case fs of
        Facts{fInts = is} | Map.member (beforeVar n) is -> setIntLin n (linVar (beforeVar n)) (forgetInt n fs)
        _                                               -> fs
    nullAs isNull p = sentinel isNull p (marked isNull p (lengthless isNull p))
    -- If @*q != nullptr@ (or @q[i] != nullptr@) for a pointer into a
    -- sentinel-terminated @const@ local array with literal @nullptr@ at element
    -- @k@, the accessed offset cannot equal @k@.
    sentinel isNull p fs
        | not isNull
        , Just (o, off) <- indexed p
        , Just k <- Map.lookup o (fcSentinels ctx)
        , Just (v, c) <- single (normalise fs off)
        = boundWithRelated v (exactly (k - c)) CNe fs
        | otherwise = fs
    indexed x = case unFix (unParen x) of
        UnaryExpr C.UopDeref q -> (\(o, off, _) -> (o, off)) <$> cursorOf ctx facts q
        ArrayAccess q ix -> do
            (o, off, _) <- cursorOf ctx facts q
            i <- formOf ctx facts ix
            return (o, off `linPlus` i)
        _ -> Nothing
    -- Resolve the 'nullVar' indicator for a call-returned pointer and tighten
    -- variables linked to it ('nonNullGiven').
    marked isNull p fs = case (placeOf ctx p, fs) of
        (Just v, Facts{fInts = is, fIneqs = ineqs}) | Map.member (nullVar v) is ->
            let z = nullVar v
                fs' = setRange z (exactly (if isNull then 1 else 0)) fs
                related = nub [ w | cg <- Map.keys ineqs, let g = coeffsMap cg, Map.member z g, w <- Map.keys g, w /= z ]
            in List.foldl' (\acc w -> setRange w (intersectRange (Map.findWithDefault unknownRange w (fInts acc)) (rangeOfLin acc (linVar w))) acc) fs' related
        _ -> fs
    -- If a parameter or paired buffer at offset 0 of the original origin is
    -- null, the paired length must be 0. Allocations use a distinct origin,
    -- because a failed allocation says nothing about the requested size.
    lengthless isNull p
        | isNull
        , Just v <- placeOf ctx p
        , Just (Pointer o (Size (Lin vars 0))) <- Map.lookup v (fPointers facts)
        , o == arrayOrigin v
        , [(len, 1)] <- Map.toList vars
        , not ("size(" `T.isPrefixOf` len)
        , Map.lookup (offsetVar v) (fInts facts) == Just (exactly 0)
        = addIneq (linScale (-1) (linVar len)) facts
        | otherwise = facts
    -- Values separated by less than @2^w@ are equal after @w@-bit conversion
    -- iff they were already equal.
    closer t ivs =
        let ranges = [ maybe id (intersectRange . itCanHold) (ivType iv) (ivRange iv) | iv <- ivs ]
        in case (traverse rLow ranges, traverse rHigh ranges) of
            (Just los, Just his) -> maximum his - minimum los < 2 ^ fewestBits t
            _                    -> False
    -- Apply an 'envTrue' range @r@ to an argument of the form @v + c@ when
    -- parameter conversion preserves its value.
    given fe sig args fs (k, r)
        | Just arg <- lookup k (zip [0 ..] args)
        , not (changesArg ctx (fe, args) arg)
        , Just (Just param) <- lookup k (zip [0 ..] (sigParams sig))
        , let iv = intValue ctx fs arg
        , keepsValue (ivType iv) (integerType (fcEnv ctx) (paramType param)) (ivRange iv)
        , Just (v, c) <- exactForm iv >>= single
        = boundWithRelated v (shiftRange (negate c) r) CEq fs
        | otherwise = fs
    -- Match @v + c@.
    single (Lin vars c) = case Map.toList vars of
        [(v, 1)] -> Just (v, c)
        _        -> Nothing
    shiftRange k (Range lo hi) = Range ((+ k) <$> lo) ((+ k) <$> hi)
    -- Record @v == w + (cb - ca)@ when equating two @var + const@ forms.
    equated cmp (Lin va ca) (Lin vb cb) fs
        | cmp == CEq, [(v, 1)] <- Map.toList va, [(w, 1)] <- Map.toList vb, v /= w = equate v w (cb - ca) fs
    equated _ _ _ fs = fs
    -- Resolve a 'noneVar' indicator when @v@ is compared to sentinel @k@
    -- ('unlessNone').
    none cmp fa fb fs
        | cmp `elem` [CEq, CNe]
        , Just (v, k) <- case (Map.toList (linVars fa), Map.toList (linVars fb)) of
            ([(x, 1)], []) | linConst fa == 0 -> Just (x, linConst fb)
            ([], [(x, 1)]) | linConst fb == 0 -> Just (x, linConst fa)
            _                                 -> Nothing
        , let z = noneVar v k
        , Facts{fIneqs = ineqs} <- fs
        , Map.lookup (mkCoeffs (Map.fromList [(v, 1), (z, negate k)])) ineqs == Just 0 =
            settle z (if cmp == CEq then 1 else 0) fs
        | otherwise = fs
    -- Refine @f != 0@ to @f >= 1@ (if @f >= 0@) or @f <= -1@ (if @f <= 0@).
    unequal cmp f
        | cmp /= CNe = []
        | lowerLinUpTo facts 1 f == Just 0 = [f `linMinus` linConstant 1]
        | lowerLinUpTo facts 1 (linScale (-1) f) == Just 0 = [linScale (-1) f `linMinus` linConstant 1]
        | otherwise = []
    -- Encode @f <cmp> 0@ as linear forms constrained to be >= 0.
    compared cmp f = case cmp of
        CGe -> [f]
        CGt -> [f `linMinus` linConstant 1]
        CLe -> [linScale (-1) f]
        CLt -> [linScale (-1) f `linMinus` linConstant 1]
        CEq -> [f, linScale (-1) f]
        CNe -> []
    -- Propagate a bound on @v@ to its linear root (@v = root + c@) and sibling
    -- variables (@u = root + d@, hence @u = v - c + d@).
    boundWithRelated v r cmp fs =
        let linear = case fs of
                Unreached -> Map.empty
                _         -> fLinear fs
            (root, offset) = fromMaybe (v, 0) (Map.lookup v linear)
            related = [ (root, negate offset) | root /= v ]
                   ++ [ (u, d - offset) | (u, (w, d)) <- Map.toList linear, w == root, u /= v ]
        in List.foldl' (\acc (x, c) -> bound x (shiftRange c r) cmp acc) (bound v r cmp fs) related
    bound v (Range lo hi) cmp fs =
        let current = placeRange ctx v fs
            -- For @!=@, only trim an endpoint when comparing against a single
            -- value.
            point = if lo == hi then lo else Nothing
            newLow = case cmp of
                CGt                                           -> (+ 1) <$> lo
                CGe                                           -> lo
                CEq                                           -> lo
                CNe | Just k <- point, rLow current == Just k -> Just (k + 1)
                _                                             -> Nothing
            newHigh = case cmp of
                CLt -> subtract 1 <$> hi
                CLe -> hi
                CEq -> hi
                CNe | Just k <- point, rHigh current == Just k -> Just (k - 1)
                _   -> Nothing
        in setRange v (intersectRange current (Range newLow newHigh)) fs

-- | Apply 'envStores' ranges and upper bounds for int out-pointers (hulled
-- with the old value, in case the call doesn't write it). Skips places
-- changed elsewhere in the statement, bounds referencing changed variables,
-- and bounds that didn't already hold before the call.
givenBack :: FunctionCtx Text -> Facts -> [Call] -> [C.Node (Lexeme Text)] -> Facts -> Facts
givenBack _ Unreached _ _ facts = facts
givenBack ctx before calls exprs facts = List.foldl' put facts
    [ (n, values) | (n, values) <- Map.toList stored, n `notElem` elsewhere, taken n == length [ () | (_, _, n', True, _) <- given, n' == n ] ]
  where
    env = fcEnv ctx
    given =
        [ (i, k, n, isAddress arg, (r, [ linPlus u (linConstant d) | (j, d) <- Map.toList most, Just u <- [argForm sig args j] ]))
        | (i, (f, args)) <- zip [0 :: Int ..] calls
        , Just (name, sig) <- [signatureOf ctx f]
        , (k, (r, most)) <- Map.toList (Map.findWithDefault Map.empty name (envStores env))
        , Just arg <- [lookup k (zip [0 ..] args)]
        , Just n <- [outTarget ctx arg]
        ]
    stored = Map.fromListWith (\(r1, u1) (r2, u2) -> (hull r1 r2, filter (`elem` u2) u1)) [ (n, v) | (_, _, n, _, v) <- given ]
    -- Arguments not accounted for by 'envStores'.
    others = [ (f, [ a | (k, a) <- zip [0 ..] args, (i, k) `notElem` [ (i', k') | (i', k', _, _, _) <- given ] ]) | (i, (f, args)) <- zip [0 ..] calls ]
    elsewhere = callsReach ctx others ++ writtenThrough ctx others
    changed = callsReach ctx calls ++ writtenThrough ctx calls
    taken n = length [ () | Fix (UnaryExpr C.UopAddress x) <- exprs, placeOf ctx x == Just n ]
    isAddress (Fix x) = case x of
        ParenExpr y              -> isAddress y
        UnaryExpr C.UopAddress _ -> True
        _                        -> False
    argForm sig args j = do
        arg <- mfilter (\a -> not (any (\call -> changesArg ctx call a) calls)) (lookup j (zip [0 ..] args))
        let t = case drop j (sigParams sig) of
                Just param : _ -> integerType env (paramType param)
                _              -> Nothing
        convertedForm ctx before t arg
    put fs (n, (r, uppers)) =
        let old = placeRange ctx n before
            kept = [ u | u <- uppers
                       , not (any (`elem` (n : changed)) (Map.keys (linVars u)))
                       , lowerLinAtLeast before 0 (u `linMinus` linVar n) ]
        in List.foldl' (\acc u -> addIneq (u `linMinus` linVar n) acc) (setRange n (intersectRange (hull old r) (placeRange ctx n fs)) fs) kept

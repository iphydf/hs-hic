{-# LANGUAGE LambdaCase      #-}
{-# LANGUAGE RecordWildCards #-}
module Language.Hic.TypeSystem.Core.Transition
    ( module Language.Hic.TypeSystem.Core.Transition.Types
    , stepTransition
    , toRigid
    , fromRigid
    ) where

import           Data.Fix                                         (Fix (..))
import           Data.Functor                                     (void)
import           Data.Maybe                                       (fromMaybe,
                                                                   isNothing)
import           Data.Set                                         (Set)
import qualified Data.Set                                         as Set
import           Data.Text                                        (Text)
import qualified Data.Text                                        as Text
import qualified Debug.Trace                                      as Debug
import           Language.Cimple                                  (Lexeme (..))
import           Language.Hic.Core.TypeSystem                     (FlatType (..),
                                                                   FullTemplateF (..),
                                                                   Qualifier (..),
                                                                   StdType (..),
                                                                   TemplateId (..),
                                                                   TypeInfo,
                                                                   TypeInfoF (..),
                                                                   TypeRef (..),
                                                                   toFlat)
import qualified Language.Hic.TypeSystem.Core.Base                as TS (isInt)
import           Language.Hic.TypeSystem.Core.Qualification       (Constness (..),
                                                                   Nullability (..),
                                                                   Ownership (..),
                                                                   QualState (..),
                                                                   allowCovariance,
                                                                   fromQuals,
                                                                   shield,
                                                                   stepQual,
                                                                   toQuals)
import           Language.Hic.TypeSystem.Core.Transition.Atoms
import           Language.Hic.TypeSystem.Core.Transition.Types
import           Language.Hic.TypeSystem.Core.Transition.Variance

debugging :: Bool
debugging = False

dtrace :: String -> a -> a
dtrace msg x = if debugging then Debug.trace msg x else x

-- | Projects a TypeInfo into its RigidNode form (one level).
toRigid :: TypeInfo p -> Maybe (RigidNodeF (TemplateId p) (TypeInfo p))
toRigid ty =
    let FlatType structure quals size = toFlat ty
        (nullability, ownership, constness) = toQuals quals
    in case structure of
        UnconstrainedF -> Just $ RSpecial SUnconstrained
        ConflictF      -> Just $ RSpecial SConflict
        FunctionF r ps -> Just $ RFunction r ps constness size
        UnsupportedF _ -> Just $ RSpecial SConflict
        _ -> RValue <$> toValueStructure structure nullability ownership <*> pure constness <*> pure size

toValueStructure :: TypeInfoF tid a -> Nullability -> Ownership -> Maybe (ValueStructure tid a)
toValueStructure structure n o = case structure of
    TypeRefF r l args -> Just $ VTypeRef r l args
    PointerF a        -> Just $ VPointer a n o
    BuiltinTypeF s    -> Just $ VBuiltin s
    ExternalTypeF l   -> Just $ VExternal l
    ArrayF m ds       -> Just $ VArray m ds n o
    TemplateF ft      -> Just $ VTemplate ft n o
    SingletonF s i    -> Just $ VSingleton s i
    IntLitF l         -> Just $ VIntLit l
    NameLitF l        -> Just $ VNameLit l
    EnumMemF l        -> Just $ VEnumMem l
    VarArgF           -> Just $ VVarArg
    _                 -> Nothing

-- | Reconstructs a TypeInfo from a RigidNode.
fromRigid :: (a -> TypeInfo p) -> RigidNodeF (TemplateId p) a -> TypeInfo p
fromRigid f = \case
    RFunction r ps c s -> fromValueNode' f r ps c s
    RValue v c s   -> fromValueNode f v c s
    RSpecial s     -> fromSpecialNode s

fromValueNode' :: (a -> TypeInfo p) -> a -> [a] -> Constness -> Maybe (Lexeme (TemplateId p)) -> TypeInfo p
fromValueNode' f r ps c s =
    let base = Fix (FunctionF (f r) (map f ps))
        qs = fromQuals QUnspecified QNonOwned' c
        withQuals = if Set.null qs then base else Fix (QualifiedF qs base)
    in maybe withQuals (Fix . SizedF withQuals) s

fromValueNode :: (a -> TypeInfo p) -> ValueStructure (TemplateId p) a -> Constness -> Maybe (Lexeme (TemplateId p)) -> TypeInfo p
fromValueNode f v c s =
    let (base, n, o) = fromValueStructure f v
        -- Arrays default to non-null in toFlat: omit QNonnull, mark
        -- unspecified nullability with QNullUnspecified, and keep QNullable.
        qs = case (v, n) of
            (VArray{}, QNonnull')    -> fromQuals QUnspecified o c
            (VArray{}, QUnspecified) -> Set.insert QNullUnspecified (fromQuals QUnspecified o c)
            _                        -> fromQuals n o c
        withQuals = if Set.null qs then base else Fix (QualifiedF qs base)
    in maybe withQuals (Fix . SizedF withQuals) s

fromValueStructure :: (a -> TypeInfo p) -> ValueStructure (TemplateId p) a -> (TypeInfo p, Nullability, Ownership)
fromValueStructure f = \case
    VBuiltin s       -> (Fix (BuiltinTypeF s), QUnspecified, QNonOwned')
    VPointer a n o   -> (Fix (PointerF (f a)), n, o)
    VTemplate ft n o -> (Fix (TemplateF (fmap f ft)), n, o)
    VTypeRef r l as  -> (Fix (TypeRefF r l (map f as)), QUnspecified, QNonOwned')
    VArray m ds n o  -> (Fix (ArrayF (fmap f m) (map f ds)), n, o)
    VSingleton s i   -> (Fix (SingletonF s i), QUnspecified, QNonOwned')
    VExternal l      -> (Fix (ExternalTypeF l), QUnspecified, QNonOwned')
    VIntLit l        -> (Fix (IntLitF l), QUnspecified, QNonOwned')
    VNameLit l       -> (Fix (NameLitF l), QUnspecified, QNonOwned')
    VEnumMem l       -> (Fix (EnumMemF l), QUnspecified, QNonOwned')
    VVarArg          -> (Fix VarArgF, QUnspecified, QNonOwned')

fromSpecialNode :: SpecialNode -> TypeInfo p
fromSpecialNode = \case
    SUnconstrained -> Fix UnconstrainedF
    SConflict      -> Fix ConflictF

nodeQual :: RigidNodeF tid a -> Constness
nodeQual = \case
    RValue _ c _ -> c
    RFunction _ _ c _ -> c
    _ -> QMutable'

nodeWithQual :: RigidNodeF tid a -> Constness -> RigidNodeF tid a
nodeWithQual n c = case n of
    RValue v _ s      -> RValue v c s
    RFunction r p _ s -> RFunction r p c s
    _                 -> n

-- | The core transition function for the product automaton.
stepTransition :: (Eq tid, Show tid, Eq a, Show a, Ord a)
               => ProductState
               -> (a -> Maybe (RigidNodeF tid a)) -- ^ Rigid node lookup
               -> (a -> (Nullability, Ownership, Constness)) -- ^ Lookup quals for children
               -> (a, a) -- ^ (bot, top)
               -> Bool -- ^ True if nodes are strictly identical
               -> RigidNodeF tid a
               -> RigidNodeF tid a
               -> RigidNodeF tid (a, a, ProductState)
stepTransition ps lookupNode getQuals terminals identical nL nR =
    -- If this level is const (or becomes const under PJoin because either side
    -- is const), shield its QualState when all enclosing levels allow it.
    let joinedConst = psPolarity ps == PJoin && QConst' `elem` [nodeQual nL, nodeQual nR]
        constState n q = if nodeQual n == QConst' || joinedConst then fromMaybe q (shield q) else q
        ps' = ps { psQualL = constState nL (psQualL ps), psQualR = constState nR (psQualR ps) }
        res = step ps' lookupNode getQuals terminals identical nL nR
    in dtrace ("stepTransition: ps=" ++ show ps ++ " nL=" ++ show (void nL) ++ " nR=" ++ show (void nR) ++ " -> res=" ++ show (void res)) res

step :: (Eq tid, Show tid, Eq a, Show a, Ord a)
     => ProductState
     -> (a -> Maybe (RigidNodeF tid a))
     -> (a -> (Nullability, Ownership, Constness))
     -> (a, a)
     -> Bool
     -> RigidNodeF tid a
     -> RigidNodeF tid a
     -> RigidNodeF tid (a, a, ProductState)
step ps@ProductState{..} lookupNode getQuals terminals isStrictlyIdentical nL nR
    | isIdentityFor psPolarity nL = stepSpecial ps getQuals terminals nR True
    | isIdentityFor psPolarity nR = stepSpecial ps getQuals terminals nL False
    | isZeroFor psPolarity nL || isZeroFor psPolarity nR = zero ps
    | otherwise = case (nL, nR) of
        (RValue vL cL sL, RValue vR cR sR)
            -- At a mutable (invariant) level inside a pointer, each side must
            -- match the combined level (sameLevel). Under PJoin, retry with
            -- psForceConst if both sides can be shielded by adding const;
            -- otherwise return the polarity's zero (Conflict or Bottom).
            | not psForceConst
            , psPolarity == PMeet || max cL cR == QMutable'
            , not (levelFits (void vL) psQualL && levelFits (void vR) psQualR) ->
                case (psPolarity, shield psQualL, shield psQualR) of
                    (PJoin, Just qL, Just qR) -> step ps { psQualL = qL, psQualR = qR, psForceConst = True } lookupNode getQuals terminals isStrictlyIdentical nL nR
                    _                         -> zero ps
            | otherwise ->
            case stepValueStructure ps lookupNode getQuals terminals cL cR vL vR of
                Just (resV, _, _) ->
                    let resC = case psPolarity of { PJoin -> max cL cR; PMeet -> min cL cR }
                        resC' = if psForceConst then QConst' else resC
                        (resS, sizeConflict) = case psPolarity of
                            PJoin -> (if sL == sR then sL else Nothing, False)
                            PMeet -> case (sL, sR) of
                                (Just l1, Just l2) -> if l1 == l2 then (Just l1, False) else (Nothing, True)
                                (Just l, Nothing)  -> (Just l, False)
                                (Nothing, Just l)  -> (Just l, False)
                                (Nothing, Nothing) -> (Nothing, False)

                    in if sizeConflict then zero ps
                       else RValue resV resC' resS
                Nothing -> zero ps

        (RFunction rL pL cL sL, RFunction rR pR cR sR) ->
            if length pL /= length pR then zero ps
            else
                let resC = case psPolarity of { PJoin -> max cL cR; PMeet -> min cL cR }
                    resC' = if psForceConst then QConst' else resC

                    psRes = ps { psQualL = QualTop, psQualR = QualTop, psForceConst = False }
                    psContra = psRes { psPolarity = flipPol psPolarity }

                    (resS, sizeConflict) = case psPolarity of
                        PJoin -> (if sL == sR then sL else Nothing, False)
                        PMeet -> case (sL, sR) of
                            (Just l1, Just l2) -> if l1 == l2 then (Just l1, False) else (Nothing, True)
                            (Just l, Nothing)  -> (Just l, False)
                            (Nothing, Just l)  -> (Just l, False)
                            (Nothing, Nothing) -> (Nothing, False)
                in if sizeConflict then zero ps
                   else RFunction (rL, rR, psRes) (zipWith (\l r -> (l, r, psContra)) pL pR) resC' resS

        _ -> zero ps
  where
    combined = case (nL, nR) of
        (RValue vL cL _, RValue vR cR _) -> (\(resV, _, _) -> void resV) <$> stepValueStructure ps lookupNode getQuals terminals cL cR vL vR
        _                                -> Nothing
    levelFits v q
        | allowCovariance q = True
        | otherwise = case combined of
            Nothing  -> False
            Just res -> if psPolarity == PJoin then sameLevel v res else sameLevel res v

-- | Check whether @a@ is compatible with @b@ at an invariant (non-const)
-- level, matching "Language.Hic.TypeSystem.Core.Subtype": equal structures, a
-- singleton of its builtin type, or an array matching a pointer with identical
-- nullability and ownership.
sameLevel :: (Eq tid) => ValueStructure tid () -> ValueStructure tid () -> Bool
sameLevel a b = a == b || case (a, b) of
    (VSingleton s _, VBuiltin t)       -> s == t
    (VArray _ _ n o, VPointer _ n' o') -> n == n' && o == o'
    _                                  -> False

-- | Handles stepping through an identity node (Unconstrained in Join, Conflict in Meet).
-- This ensures that the identity acts as a neutral element even inside structures.
stepSpecial :: (Eq tid, Eq a, Show a, Ord a)
            => ProductState
            -> (a -> (Nullability, Ownership, Constness)) -- ^ Qualifier lookup
            -> (a, a)
            -> RigidNodeF tid a
            -> Bool -- ^ True if nL was identity
            -> RigidNodeF tid (a, a, ProductState)
stepSpecial ps getQuals terminals n isLeft =
    let c = nodeQual n
        resC = if psForceConst ps then QConst' else c
        n' = nodeWithQual n resC
        ident = if psPolarity ps == PJoin then fst terminals else snd terminals
    in fmap (\child ->
        let (ps', _) = if isLeft
                       then getTargetState ps (== ident) getQuals QMutable' c ident child
                       else getTargetState ps (== ident) getQuals c QMutable' child ident
            resPs = if isLeft then ps' { psQualL = QualTop } else ps' { psQualR = QualTop }
            resTriple = if isLeft then (ident, child, resPs) else (child, ident, resPs)
        in resTriple) n'

isNull :: ValueStructure tid a -> Bool
isNull (VBuiltin NullPtrTy)     = True
isNull (VSingleton NullPtrTy _) = True
isNull _                        = False

stepValueStructure :: (Eq tid, Eq a, Show a, Ord a)
                   => ProductState
                   -> (a -> Maybe (RigidNodeF tid a))
                   -> (a -> (Nullability, Ownership, Constness))
                   -> (a, a)
                   -> Constness
                   -> Constness
                   -> ValueStructure tid a
                   -> ValueStructure tid a
                   -> Maybe (ValueStructure tid (a, a, ProductState), Bool, Bool)
stepValueStructure ps@ProductState{..} lookupNode getQuals terminals cL cR sL sR =
    let bot = fst terminals
        top = snd terminals

        isNodeIdentity t tgt = t == tgt || case lookupNode t of
            Just (RSpecial SUnconstrained)      -> tgt == fst terminals
            Just (RSpecial SConflict)           -> tgt == snd terminals
            Just (RValue (VTemplate _ _ _) _ _) -> t == tgt
            Just (RValue (VSingleton _ _) _ _)  -> t == tgt
            Just (RValue (VBuiltin _) _ _)      -> t == tgt
            Just (RValue (VIntLit _) _ _)       -> t == tgt
            Just (RValue (VNameLit _) _ _)      -> t == tgt
            Just (RValue (VEnumMem _) _ _)      -> t == tgt
            Just (RValue (VVarArg) _ _)         -> t == tgt
            Just (RValue (VExternal _) _ _)     -> t == tgt
            Just (RValue (VTypeRef _ _ _) _ _)  -> t == tgt
            Just (RFunction _ _ _ _)            -> t == tgt
            _                                   -> False

        isIdentity t = isNodeIdentity t (if psPolarity == PJoin then bot else top)
        isNeutral' t = isIdentity t
        isTerminal' t = isNodeIdentity t bot || isNodeIdentity t top
        -- Check whether targets are structurally incompatible even at QualTop
        -- under PJoin. Their join is Conflict (which sits above both even at
        -- an invariant level), so the outer level need not require target
        -- equality. One level suffices because compatible outer nodes always
        -- join under QualTop.
        clash tL tR = psPolarity == PJoin && case (lookupNode tL, lookupNode tR) of
            (Just (RValue a cA _), Just (RValue b cB _)) ->
                isNothing (stepValueStructure free lookupNode getQuals terminals cA cB a b)
            (Just RFunction{}, Just RValue{}) -> True
            (Just RValue{}, Just RFunction{}) -> True
            _ -> False
        free = ps { psQualL = QualTop, psQualR = QualTop, psForceConst = False }
        targetState tL tR =
            let (resState, canJoin) = getTargetState ps isTerminal' getQuals cL cR tL tR
            in (resState, canJoin || clash tL tR)
    in case mergeAtoms ps sL sR of
        Just (res, identL, identR) -> Just (fmap (\x -> (x, x, ps)) res, identL, identR)
        Nothing -> case (sL, sR) of
            (VPointer tL nL oL, VPointer tR nR oR) ->
                let (resState, canJoin) = targetState tL tR
                    resN = case psPolarity of { PJoin -> max nL nR; PMeet -> min nL nR }
                    resO = case psPolarity of { PJoin -> max oL oR; PMeet -> min oL oR }
                    identL = tL == tR || isTerminal' tL || isNeutral' tR
                    identR = tR == tL || isTerminal' tR || isNeutral' tL
                in if canJoin then Just (VPointer (tL, tR, resState) resN resO, identL, identR)
                   -- In PJoin, pointers whose targets cannot join at an
                   -- invariant level join to a pointer to Conflict (matching
                   -- the join of any pointer with a pointer to Conflict).
                   else if psPolarity == PJoin then Just (VPointer (top, top, resState) resN resO, False, False)
                   else Nothing

            (VPointer tL nullL oL, VArray mR dsR nullR oR) ->
                let tR = fromMaybe bot mR
                    (resState, canJoin) = targetState tL tR
                    resN = case psPolarity of { PJoin -> max nullL nullR; PMeet -> min nullL nullR }
                    resO = case psPolarity of { PJoin -> max oL oR; PMeet -> min oL oR }
                    identL = (tL == tR || isTerminal' tL || isNeutral' tR) && null dsR
                    identR = (tR == tL || isTerminal' tR || isNeutral' tL) && null dsR
                in if canJoin then case psPolarity of
                    PJoin -> Just (VPointer (tL, tR, resState) resN resO, identL, identR)
                    PMeet -> Just (VArray (Just (tL, tR, resState)) (map (\r -> (top, r, ps { psQualL = QualTop, psQualR = QualTop })) dsR) resN resO, identL, False)
                   else Nothing

            (VArray mL dsL nullL oL, VPointer tR nullR oR) ->
                let tL = fromMaybe bot mL
                    (resState, canJoin) = targetState tL tR
                    resN = case psPolarity of { PJoin -> max nullL nullR; PMeet -> min nullL nullR }
                    resO = case psPolarity of { PJoin -> max oL oR; PMeet -> min oL oR }
                    identL = (tL == tR || isTerminal' tL || isNeutral' tR) && null dsL
                    identR = (tR == tL || isTerminal' tR || isNeutral' tL) && null dsL
                in if canJoin then case psPolarity of
                    PJoin -> Just (VPointer (tL, tR, resState) resN resO, identL, identR)
                    PMeet -> Just (VArray (Just (tL, tR, resState)) (map (\l -> (l, top, ps { psQualL = QualTop, psQualR = QualTop })) dsL) resN resO, identL, False)
                   else Nothing

            (VArray mL dsL nullL oL, VArray mR dsR nullR oR) ->
                let tL = fromMaybe bot mL
                    tR = fromMaybe bot mR
                    resN = case psPolarity of { PJoin -> max nullL nullR; PMeet -> min nullL nullR }
                    resO = case psPolarity of { PJoin -> max oL oR; PMeet -> min oL oR }
                    (resState, canJoin) = targetState tL tR
                    isNeutralL = isNeutral' tL
                    isNeutralR = isNeutral' tR
                    isTermL = isTerminal' tL
                    isTermR = isTerminal' tR
                in if not canJoin then Nothing
                   else case psPolarity of
                    PJoin ->
                        let resDs = if length dsL == length dsR then zipWith (\l r -> (l, r, ps { psQualL = QualTop, psQualR = QualTop })) dsL dsR
                                    else []
                            resM = case (mL, mR) of { (Nothing, Nothing) -> Nothing; _ -> Just (tL, tR, resState) }
                            identL = (tL == tR || isTermL || isNeutralR) && (length dsL == length dsR || null dsL)
                            identR = (tR == tL || isTermR || isNeutralL) && (length dsL == length dsR || null dsR)
                        in Just (VArray resM resDs resN resO, identL, identR)
                    PMeet ->
                        let resDs = if null dsL then map (\r -> (top, r, ps { psQualL = QualTop, psQualR = QualTop })) dsR
                                    else if null dsR then map (\l -> (l, top, ps { psQualL = QualTop, psQualR = QualTop })) dsL
                                    else if length dsL == length dsR then zipWith (\l r -> (l, r, ps { psQualL = QualTop, psQualR = QualTop })) dsL dsR
                                    else []
                            resM = case (mL, mR) of { (Nothing, Nothing) -> Nothing; _ -> Just (tL, tR, resState) }
                            identL = (tL == tR || isTermL || isNeutralR) && (null dsR || length dsL == length dsR)
                            identR = (tR == tL || isTermR || isNeutralL) && (null dsL || length dsL == length dsR)
                        in if null dsL || null dsR || length dsL == length dsR
                           then Just (VArray resM resDs resN resO, identL, identR)
                           else Nothing

            -- nullptr_t vs Pointer/Array
            (vL, VPointer tR nullR oR) | isNull vL ->
                let (resState, _) = getTargetState ps isTerminal' getQuals cL cR bot tR
                in case psPolarity of
                    -- NullPtrTy <= Pointer (when not Nonnull), so join uses
                    -- max with QUnspecified; fail at invariant positions where
                    -- the types must match.
                    PJoin -> if allowCovariance psQualR
                             then Just (VPointer (bot, tR, resState) (max QUnspecified nullR) oR, False, True)
                             else Nothing
                    PMeet -> if allowCovariance psQualR && nullR /= QNonnull'
                             then Just (fmap (\x -> (x, x, ps)) vL, True, False)
                             else Nothing

            (VPointer tL nullL oL, vR) | isNull vR ->
                let (resState, _) = getTargetState ps isTerminal' getQuals cL cR tL bot
                in case psPolarity of
                    PJoin -> if allowCovariance psQualL
                             then Just (VPointer (tL, bot, resState) (max nullL QUnspecified) oL, True, False)
                             else Nothing
                    PMeet -> if allowCovariance psQualL && nullL /= QNonnull'
                             then Just (fmap (\x -> (x, x, ps)) vR, False, True)
                             else Nothing

            -- A nullable or unspecified-nullability array handles nullptr like
            -- a pointer.
            (vL, VArray mR dsR nullR oR) | isNull vL ->
                let tR = fromMaybe bot mR
                    (resState, _) = getTargetState ps isTerminal' getQuals cL cR bot tR
                    dimState = resState { psQualL = QualTop, psQualR = QualTop }
                in case psPolarity of
                    PJoin -> if allowCovariance psQualR
                             then Just (VArray (fmap (\t -> (bot, t, resState)) mR)
                                         (map (\d -> (bot, d, dimState)) dsR) (max QUnspecified nullR) oR, False, True)
                             else Nothing
                    PMeet -> if allowCovariance psQualR && nullR /= QNonnull'
                             then Just (fmap (\x -> (x, x, ps)) vL, True, False)
                             else Nothing

            (VArray mL dsL nullL oL, vR) | isNull vR ->
                let tL = fromMaybe bot mL
                    (resState, _) = getTargetState ps isTerminal' getQuals cL cR tL bot
                    dimState = resState { psQualL = QualTop, psQualR = QualTop }
                in case psPolarity of
                    PJoin -> if allowCovariance psQualL
                             then Just (VArray (fmap (\t -> (t, bot, resState)) mL)
                                         (map (\d -> (d, bot, dimState)) dsL) (max nullL QUnspecified) oL, True, False)
                             else Nothing
                    PMeet -> if allowCovariance psQualL && nullL /= QNonnull'
                             then Just (fmap (\x -> (x, x, ps)) vR, False, True)
                             else Nothing

            -- Identical non-standard constructors (TypeRef, External, etc.)
            (l, r) | void l == void r ->
                Just (fmap (\(a, b) -> (a, b, ps { psForceConst = False })) (zipValueStructures l r), True, True)

            _ -> Nothing

zipValueStructures :: ValueStructure tid a -> ValueStructure tid b -> ValueStructure tid (a, b)
zipValueStructures (VBuiltin s) (VBuiltin _) = VBuiltin s
zipValueStructures (VPointer a n o) (VPointer b _ _) = VPointer (a, b) n o
zipValueStructures (VTemplate ft n o) (VTemplate ft2 _ _) = VTemplate (zipFT ft ft2) n o
zipValueStructures (VTypeRef r l as1) (VTypeRef _ _ as2) = VTypeRef r l (zip as1 as2)
zipValueStructures (VArray m1 ds1 n o) (VArray m2 ds2 _ _) = VArray (zipWithMaybe (,) m1 m2) (zip ds1 ds2) n o
zipValueStructures (VSingleton s i) (VSingleton _ _) = VSingleton s i
zipValueStructures (VExternal l) (VExternal _) = VExternal l
zipValueStructures (VIntLit l) (VIntLit _) = VIntLit l
zipValueStructures (VNameLit l) (VNameLit _) = VNameLit l
zipValueStructures (VEnumMem l) (VEnumMem _) = VEnumMem l
zipValueStructures VVarArg VVarArg = VVarArg
zipValueStructures _ _ = error "zipValueStructures: mismatch"

zipFT :: FullTemplateF tid a -> FullTemplateF tid b -> FullTemplateF tid (a, b)
zipFT (FT tid i1) (FT _ i2) = FT tid (zipWithMaybe (,) i1 i2)

zipWithMaybe :: (a -> b -> c) -> Maybe a -> Maybe b -> Maybe c
zipWithMaybe f (Just a) (Just b) = Just (f a b)
zipWithMaybe _ _ _               = Nothing

flipPol :: Polarity -> Polarity
flipPol PJoin = PMeet
flipPol PMeet = PJoin

zero :: ProductState -> RigidNodeF tid (a, b, ProductState)
zero ps = case psPolarity ps of
    PJoin -> RSpecial SConflict
    PMeet -> RSpecial SUnconstrained

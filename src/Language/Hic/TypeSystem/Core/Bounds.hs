{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE PatternSynonyms     #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Find the least type above two types, or the greatest one below both, with the
-- order of "Language.Hic.TypeSystem.Core.Subtype".
--
-- For @int **@ and @short **@, there are two ways to go up. The pointer that they
-- point to can stay writable, if it's the same in both. If not, it has to be @const@:
-- @const int *const *@ is above both. We can't see on one level which of the two
-- works, because that depends on everything further down.
--
-- So we collect all possible answers for each pair of nodes, best first. Then we
-- leave out the ones that have a part without an answer, until all others work.
module Language.Hic.TypeSystem.Core.Bounds
    ( Polarity (..)
    , boundGraph
    ) where

import           Data.Foldable                                 (toList)
import qualified Data.IntMap.Strict                            as IntMap
import           Data.Map.Strict                               (Map)
import qualified Data.Map.Strict                               as Map
import           Data.Maybe                                    (fromMaybe,
                                                                isNothing,
                                                                listToMaybe,
                                                                maybeToList)
import           Language.Cimple                               (Lexeme)
import           Language.Hic.Core.TypeSystem                  (FullTemplateF (..),
                                                                TemplateId)
import           Language.Hic.TypeSystem.Core.Qualification    (Constness (..),
                                                                Nullability (..))
import           Language.Hic.TypeSystem.Core.Subtype
import           Language.Hic.TypeSystem.Core.RigidNode        (RigidNodeF (..),
                                                                SpecialNode (..),
                                                                ValueStructure (..))
import           Language.Hic.TypeSystem.Core.TypeGraph        (Node, NodeId,
                                                                TypeGraph,
                                                                getNode,
                                                                minimizeGraph,
                                                                tgRoot,
                                                                pattern TypeGraph)

-- | The bound that we want: the least type above two types ('PJoin'), or the
-- greatest one below them ('PMeet').
data Polarity = PJoin | PMeet
    deriving (Show, Eq, Ord)

type Node' p = RigidNodeF (TemplateId p) Question

flipPolarity :: Polarity -> Polarity
flipPolarity = \case
    PJoin -> PMeet
    PMeet -> PJoin

-- | Check one side against the bound. The bound is above both sides in a join, and
-- below them in a meet.
allowed :: Polarity -> (Variance -> a -> a -> b) -> Variance -> a -> a -> b
allowed polarity check variance side bound = case polarity of
    PJoin -> check variance side bound
    PMeet -> check variance bound side

-- | Sort values from low to high so that the best bound comes first.
prefer :: Polarity -> [a] -> [a]
prefer = \case
    PJoin -> id
    PMeet -> reverse

-- | One of the two types, with how it may differ from the bound.
data Side = Side
    { sdVariance :: Variance
    , sdNode     :: NodeId
    }
    deriving (Show, Eq, Ord)

-- | A question: what is the bound of these two parts?
data Question = Question
    { quPolarity :: Polarity
    , quPlace    :: Place
    , quLeft     :: Side
    , quRight    :: Side
    }
    deriving (Show, Eq, Ord)

data Which = OnLeft | OnRight

-- | Find the bound of two types. @isVar@ is for types that we don't know yet. They
-- don't change the bound when paired with another type.
boundGraph :: forall p. (Node p -> Bool) -> Polarity -> TypeGraph p -> TypeGraph p -> TypeGraph p
boundGraph isVar polarity gLeft gRight = minimizeGraph (TypeGraph nodes (idOf start))
  where
    left = minimizeGraph gLeft
    right = minimizeGraph gRight
    start = Question polarity Value (Side Covariant (tgRoot left)) (Side Covariant (tgRoot right))
    possible = withAnswers (reachable (answers isVar left right) (concatMap toList) start)
    chosen = reachable (\q -> listToMaybe (Map.findWithDefault [] q possible)) (concatMap toList) start
    ids = Map.fromList (zip [ q | (q, Just node) <- Map.toList chosen, not (isSpecial node) ] [0 ..])
    idOf q = case Map.findWithDefault Nothing q chosen of
        Just (RSpecial SUnconstrained) -> -1
        Just (RSpecial SConflict)      -> -2
        _                              -> ids Map.! q
    nodes = IntMap.fromList [ (ids Map.! q, fmap idOf node) | (q, Just node) <- Map.toList chosen, not (isSpecial node) ]
    isSpecial = \case
        RSpecial _ -> True
        _          -> False

-- | Everything that we get to from a question, with what @look@ says about it.
reachable :: Foldable f => (Question -> f a) -> (f a -> [Question]) -> Question -> Map Question (f a)
reachable look next start = go Map.empty [start]
  where
    go seen [] = seen
    go seen (q : qs)
        | Map.member q seen = go seen qs
        | otherwise         = let found = look q in go (Map.insert q found seen) (next found ++ qs)

-- | Leave out answers with a part that has no answer.
withAnswers :: Map Question [RigidNodeF tid Question] -> Map Question [RigidNodeF tid Question]
withAnswers possible
    | count left == count possible = possible
    | otherwise                    = withAnswers left
  where
    count = sum . fmap length
    left = Map.map (filter (all (\q -> not (null (Map.findWithDefault [] q possible))))) possible

-- | The possible answers for a question, the best one first.
answers :: (Node p -> Bool) -> TypeGraph p -> TypeGraph p -> Question -> [Node' p]
answers isVar gLeft gRight (Question polarity place left right)
    | lMasked && rMasked         = [RSpecial best]
    | lMasked || fitsAll left l  = [alone polarity OnRight r]
    | rMasked || fitsAll right r = [alone polarity OnLeft l]
    | otherwise = concat
        [ regular
        , [ RSpecial best | l `is` best, r `is` best ]
        , [ RSpecial worst | allowsWorst left l, allowsWorst right r ]
        ]
  where
    l = getNode (sdNode left) gLeft
    r = getNode (sdNode right) gRight
    (best, worst, loose) = case polarity of
        PJoin -> (SUnconstrained, SConflict, Invariant)
        PMeet -> (SConflict, SUnconstrained, InvariantParam)
    n `is` special = case n of
        RSpecial s -> s == special
        _          -> False
    sameVar (RValue (VTemplate a _ _) _ _) (RValue (VTemplate b _ _) _ _) =
        ftId a == ftId b && isNothing (ftIndex a) == isNothing (ftIndex b)
    sameVar _ _ = False
    -- A variable acts as the identity against a different type (regardless of
    -- variance), but stays intact when paired with the identity or with itself.
    lMasked = isVar l && not (r `is` best) && not (isVar r && sameVar l r)
    rMasked = isVar r && not (l `is` best) && not (isVar l && sameVar l r)
    fitsAll side node = node `is` best && sdVariance side `elem` [Covariant, loose]
    allowsWorst side node = node `is` worst || sdVariance side /= loose
    consts p cA cB =
        [ (c, vL, vR)
        | c <- prefer polarity [QMutable', QConst']
        , Just vL <- [allowed polarity (constBelow p) (sdVariance left) cA c]
        , Just vR <- [allowed polarity (constBelow p) (sdVariance right) cB c]
        ]
    regular = case (l, r) of
        (RValue a cA sA, RValue b cB sB) ->
            [ RValue s c z
            | (c, vL, vR) <- consts place cA cB
            , z <- maybeToList (boundSize polarity sA sB)
            , s <- structures place polarity vL vR a b
            ]
        (RFunction x ps cA sA, RFunction y qs cB sB) | length ps == length qs ->
            [ RFunction (Question polarity Value (Side vL x) (Side vR y))
                [ Question (flipPolarity polarity) Value (Side (flipVariance vL) p) (Side (flipVariance vR) q)
                | (p, q) <- zip ps qs
                ]
                c z
            | (c, vL, vR) <- consts Code cA cB
            , z <- maybeToList (boundSize polarity sA sB)
            ]
        _ -> []

-- | Keep one side unchanged when the other side allows anything.
alone :: Polarity -> Which -> Node p -> Node' p
alone polarity which = fmap $ \child ->
    let other = Side Covariant (identityId polarity)
    in case which of
        OnLeft  -> Question polarity Value (Side Covariant child) other
        OnRight -> Question polarity Value other (Side Covariant child)

identityId :: Polarity -> NodeId
identityId PJoin = -1
identityId PMeet = -2

boundSize :: Eq tid => Polarity -> Maybe (Lexeme tid) -> Maybe (Lexeme tid) -> Maybe (Maybe (Lexeme tid))
boundSize PJoin a b = Just (if a == b then a else Nothing)
boundSize PMeet a b = case (a, b) of
    (Just x, Just y) -> if x == y then Just (Just x) else Nothing
    (Just x, Nothing) -> Just (Just x)
    (Nothing, Just y) -> Just (Just y)
    (Nothing, Nothing) -> Just Nothing

-- | The possible bounds of two value structures, once their constness is fixed.
structures :: Eq tid => Place -> Polarity -> Variance -> Variance -> ValueStructure tid NodeId -> ValueStructure tid NodeId -> [ValueStructure tid Question]
structures place polarity vL vR a b = case (a, b) of
    (VPointer x n o, VPointer y n' o') ->
        VPointer (pointee x y) <$> qual n n' <*> qual o o'
    (VPointer x n o, VArray y ds n' o') -> case polarity of
        PJoin | place == Value, vR == Covariant -> VPointer (pointee x (element y)) <$> qual n n' <*> qual o o'
        PMeet | place == Value, vL == Covariant -> VArray (Just (pointee x (element y))) (map onlyR ds) <$> qual n n' <*> qual o o'
        _                                       -> []
    (VArray x ds n o, VPointer y n' o') -> case polarity of
        PJoin | place == Value, vL == Covariant -> VPointer (pointee (element x) y) <$> qual n n' <*> qual o o'
        PMeet | place == Value, vR == Covariant -> VArray (Just (pointee (element x) y)) (map onlyL ds) <$> qual n n' <*> qual o o'
        _                                       -> []
    (VArray x ds n o, VArray y ds' n' o') -> do
        ds'' <- [ zipWith dim ds ds' | length ds == length ds' ] ++ case polarity of
            PJoin             -> [ [] | not (null ds && null ds') ]
            PMeet | null ds   -> [ map onlyR ds' | not (null ds') ]
                  | null ds'  -> [ map onlyL ds ]
                  | otherwise -> []
        let elemQ = case (x, y) of
                (Nothing, Nothing) -> Nothing
                _                  -> Just (pointee (element x) (element y))
        VArray elemQ ds'' <$> qual n n' <*> qual o o'
    _ | isNull a -> withNull vL OnRight vR b (noParts a)
      | isNull b -> withNull vR OnLeft vL a (noParts b)
    (VTemplate (FT t i) n o, VTemplate (FT t' i') n' o') | t == t' -> do
        i'' <- case (i, i') of
            (Nothing, Nothing) -> [Nothing]
            (Just x, Just y)   -> [Just (value x y)]
            _                  -> []
        VTemplate (FT t i'') <$> qual n n' <*> qual o o'
    (VTypeRef r l as n o, VTypeRef r' l' as' n' o') | r == r', l == l', length as == length as' ->
        VTypeRef r l (zipWith value as as') <$> qual n n' <*> qual o o'
    (VExternal l, VExternal l') | l == l' -> [VExternal l]
    (VIntLit l, VIntLit l') | l == l' -> [VIntLit l]
    (VNameLit l, VNameLit l') | l == l' -> [VNameLit l]
    (VEnumMem l, VEnumMem l') | l == l' -> [VEnumMem l]
    (VVarArg, VVarArg) -> [VVarArg]
    _ -> atoms
  where
    ident = identityId polarity
    element = fromMaybe (-1)
    pointee x y = Question polarity Pointee (Side vL x) (Side vR y)
    value x y = Question polarity Value (Side vL x) (Side vR y)
    dim x y = Question polarity Value (Side (dimVariance vL) x) (Side (dimVariance vR) y)
    -- Only one array has this dimension.
    onlyL x = Question polarity Value (Side (dimVariance vL) x) (Side Covariant ident)
    onlyR y = Question polarity Value (Side Covariant ident) (Side (dimVariance vR) y)
    copy OnLeft x = Question polarity Value (Side Covariant x) (Side Covariant ident)
    copy OnRight y = Question polarity Value (Side Covariant ident) (Side Covariant y)
    noParts = fmap (const (error "an atom has no parts"))
    qual :: (Bounded q, Enum q, Ord q) => q -> q -> [q]
    qual qL qR = take 1 $ filter (\q -> allowed polarity qualBelow vL qL q && allowed polarity qualBelow vR qR q) (prefer polarity [minBound .. maxBound])
    -- @vNull@ is the variance of nullptr_t, and @vOther@ that of the other side.
    withNull vNull which vOther other nullNode = case other of
        VPointer x n o
            | polarity == PJoin, vNull == Covariant -> (\n' -> VPointer (copy which x) n' o) <$> nullable vOther n
            | polarity == PMeet, vOther == Covariant, n /= QNonnull' -> [nullNode]
        VArray x ds n o
            | polarity == PJoin, vNull == Covariant -> (\n' -> VArray (copy which <$> x) (map (copy which) ds) n' o) <$> nullable vOther n
            | polarity == PMeet, vOther == Covariant, n /= QNonnull' -> [nullNode]
        _ -> atoms
    nullable vOther n = take 1 $ filter (qualBelow vOther n) [QUnspecified, QNullable']
    atoms = noParts <$> take 1 (filter (\x -> all (allowed polarity atomBelow Covariant x) bounds) bounds)
    bounds = filter (\x -> allowed polarity atomBelow vL a x && allowed polarity atomBelow vR b x) candidates
    candidates = [ VBuiltin t | t <- bases ] ++ [ VSingleton t i | t <- bases, i <- ints ]
    bases = concatMap (\case { VBuiltin t -> [t]; VSingleton t _ -> [t]; _ -> [] }) [a, b]
    ints = concatMap (\case { VSingleton _ i -> [i]; _ -> [] }) [a, b]

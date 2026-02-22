{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Check that the code only uses a union member if the tag next to the union
-- allows it. The other checks trust the type of a pointer in a union, so we
-- need this for every union with a pointer in it. Numbers can be read through
-- any member.
--
-- The tag is the only enum in the struct around the union. We know the value of
-- the tag after a @switch@ or a comparison with a constant. A store to the tag
-- right next to a store to the member is also fine.
module Language.Hic.Refined.Unions
    ( checkUnions
    ) where

import           Control.Monad                            (guard)
import           Data.Containers.ListUtils                (nubOrd)
import           Data.Fix                                 (Fix (..), unFix)
import           Data.Foldable                            (toList)
import           Data.List                                (mapAccumL, partition)
import           Data.Map.Strict                          (Map)
import qualified Data.Map.Strict                          as Map
import           Data.Maybe                               (isJust, mapMaybe,
                                                           maybeToList)
import           Data.Set                                 (Set)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import           Language.Cimple                          (Lexeme (..),
                                                           NodeF (..))
import qualified Language.Cimple                          as C
import           Language.Hic.Core.AstUtils               (getLexeme)
import           Language.Hic.Core.Errors                 (Context (..),
                                                           ErrorInfo (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           envConstRange,
                                                           escapedVars,
                                                           functionDefns,
                                                           resolveType,
                                                           stripped,
                                                           structsWithin,
                                                           subnodes,
                                                           topSubnodes,
                                                           typeOfDecl,
                                                           typeOfExpr, typesIn,
                                                           zeroInitialiser)
import           Language.Hic.Refined.BufferSize.Integers (Range (..))
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..),
                                                           isPartOf, pathOf,
                                                           pathVars, readPathOf)
import           Language.Hic.Refined.Desugar             (unscopeStatic)
import           Language.Hic.Refined.Effects             (Summaries,
                                                           callEffects,
                                                           footprint, mayChange,
                                                           storeAt)
import qualified Language.Hic.Refined.Inference.Libraries as Libraries

type Node = C.Node (Lexeme Text)

-- | A union in a struct next to its tag.
data Tagged = Tagged
    { tgUnion :: Text
      -- ^ Field that holds the union.
    , tgTag   :: Text
      -- ^ Field that holds the tag.
    }

data Finding
    = Uses Bool Text Text (Set Integer) (Maybe (Lexeme Text))
      -- ^ A use of a member of the union in a struct, with what the tag can be.
      -- The first part is whether this stores both.
    | Unguarded Text (Maybe (Lexeme Text))
      -- ^ A use where we don't know the tag: the member or union.
    | SetsTag Text (Maybe Integer) (Maybe (Lexeme Text))
      -- ^ A store to the tag in a struct without one to a member.

-- | Report the uses of union members that the tag doesn't allow.
checkUnions :: Env -> Summaries -> [(FilePath, [Node])] -> [ErrorInfo p]
checkUnions env sm files
    | Set.null pointing = []
    | otherwise =
        [ ErrorInfo loc [InFile path] (CustomError text) []
        | (path, found) <- findings, (loc, text) <- nubOrd (concatMap problem found) ]
  where
    declared = Set.fromList [ u | Fix (Union (L _ _ u) _) <- concatMap topSubnodes (concatMap snd files ++ Libraries.libraryDecls) ]
    pointing = Set.filter (any hasPointer . structsWithin env . Set.singleton) declared
    hasPointer st = any ((> 0) . ctPointers . resolveType env) (maybe [] Map.elems (Map.lookup st (envStructs env)))
    isPointing t = ctPointers t == 0 && Set.member (ctName t) pointing
    tagged = Map.mapMaybe taggedIn (envStructs env)
    taggedIn fields = case ([ f | (f, t) <- types, null (ctDims t), isPointing t ], [ f | (f, t) <- types, null (ctDims t), ctPointers t == 0, Map.member (ctName t) (envEnums env) ]) of
        ([u], [tag]) -> Just (Tagged u tag)
        _            -> Nothing
      where
        types = Map.toList (Map.map (resolveType env) fields)
    -- Only look at functions that name one of the fields.
    names = Set.fromList $
        concat [ [tgUnion t, tgTag t] | t <- Map.elems tagged ]
        ++ concat [ Map.keys fields | (st, fields) <- Map.toList (envStructs env), Set.member st pointing ]
    named (Fix n) = case n of
        MemberAccess _ (L _ _ f)  -> Set.member f names
        PointerAccess _ (L _ _ f) -> Set.member f names
        InitialiserList{}         -> True
        CompoundLiteral{}         -> True
        _                         -> False
    findings =
        [ (path, usesIn env sm tagged isPointing (typesIn env params body) body)
        | (path, nodes) <- files
        , Fix (FunctionDefn _ (Fix (FunctionPrototype _ _ params)) body) <- concatMap functionDefns nodes
        , any named (subnodes body)
        ] ++
        [ (path, usesIn env sm tagged isPointing (envGlobals env) defn)
        | (path, nodes) <- files, defn@(Fix ConstDefn{}) <- concatMap topSubnodes nodes ]
    -- The members that go with each tag, by whether the code stores both.
    members stores = Map.fromListWith (<>)
        [ ((st, k), Set.singleton m) | (_, found) <- findings, Uses s st m ks _ <- found, s || not stores, k <- Set.toList ks ]
    stored = Map.union (Map.map Set.singleton Libraries.unionTags) (members True)
    used = members False
    problem = \case
        Uses _ st m ks loc
            | or [ wrong st m k | k <- Set.toList ks ] -> [(loc, "union member " <> m <> " is used where the tag of the union belongs to another member")]
        Unguarded what loc ->
            [(loc, "union member " <> unscopeStatic what <> " is used where the tag of the union isn't known")]
        SetsTag st k loc
            | maybe True (\k' -> Map.member (st, k') used) k -> [(loc, "the tag of a union is set without the member that belongs to it")]
        _ -> []
    wrong st m k = case Map.lookup (st, k) stored of
        Just ms | Set.size ms == 1 -> Set.notMember m ms
        _                          -> maybe False ((> 1) . Set.size) (Map.lookup (st, k) used)

-- | Find the uses of unions in a function.
usesIn :: Env -> Summaries -> Map Text Tagged -> (CType -> Bool) -> Map Text CType -> Node -> [Finding]
usesIn env sm tagged isPointing types whole = expr Map.empty whole
  where
    -- The variables that a pointer may point to.
    addressed = escapedVars env types whole
    typeOf = typeOfExpr env types
    -- Get the struct type and the object around a union or tag.
    holder pick x = do
        (b, L _ _ f, t) <- case unFix (unparen x) of
            MemberAccess b l  -> (,,) b l <$> typeOf b
            PointerAccess b l -> (,,) b l . pointee <$> typeOf b
            _                 -> Nothing
        tg <- Map.lookup (ctName t) tagged
        guard (ctPointers t == 0 && f == pick tg)
        return (b, ctName t, tg)
    pointee t = case ctDims t of
        _ : ds -> t { ctDims = ds }
        []     -> t { ctPointers = ctPointers t - 1 }
    -- Get the path of the tag next to a union, or of a tag.
    besideUnion x = do
        (_, st, tg) <- holder tgUnion x
        Path r steps <- readPathOf x
        guard (not (null steps))
        return (st, Path r (init steps ++ [Field (tgTag tg)]))
    asTag x = do
        (_, st, _) <- holder tgTag x
        (,) st <$> readPathOf x
    constant e = case envConstRange env e of
        Range (Just lo) (Just hi) | lo == hi -> Just lo
        _                                    -> Nothing

    statement g n@(Fix node) = case node of
        CompoundStmt ss -> block g ss
        Group ss        -> block g ss
        IfStmt c t e    -> let g' = keeping [c] g in expr g c ++ statement (learn True c g') t ++ concatMap (statement (learn False c g')) (maybeToList e)
        SwitchStmt c cases -> expr g c ++ concat (snd (mapAccumL (labelled c (keeping [c] g)) (Just Set.empty) cases))
        WhileStmt c b   -> let g' = keeping [n] g in expr g' c ++ statement (learn True c g') b
        DoWhileStmt b c -> let g' = keeping [n] g in statement g' b ++ expr g' c
        ForStmt i c s b -> let g' = keeping [n] g in statement g i ++ expr g' c ++ expr g' s ++ statement (learn True c g') b
        PreprocIfdef _ ss e  -> block g ss ++ statement g e
        PreprocIfndef _ ss e -> block g ss ++ statement g e
        PreprocIf _ ss e     -> block g ss ++ statement g e
        PreprocElif _ ss e   -> block g ss ++ statement g e
        PreprocElse ss       -> block g ss
        PreprocScopedDefine _ ss _ -> block g ss
        Label _ s       -> statement Map.empty s
        ExprStmt e      -> expr g e
        _               -> expr g n

    -- A case can be fallen into with the tags of the one before.
    labelled c g before s = (if leaves body then Just Set.empty else guard kept >> tags, statement g' body)
      where
        (labels, body) = labelsOf s
        -- The next case doesn't start with these tags if this one changes them.
        kept = maybe False (\(_, p) -> Map.member p (keeping [body] (Map.singleton p Set.empty))) (asTag c)
        tags = (<>) <$> before <*> (Set.fromList <$> traverse (>>= constant) labels)
        g' = case (asTag c, tags) of
            (Just (_, p), Just ks) -> Map.insert p ks g
            (Just (_, p), Nothing) -> Map.delete p g
            _                      -> g
    labelsOf = \case
        Fix (Case l s)  -> let (ls, b) = labelsOf s in (Just l : ls, b)
        Fix (Default s) -> let (ls, b) = labelsOf s in (Nothing : ls, b)
        s               -> ([], s)

    block g = \case
        [] -> []
        Fix Comment{} : rest -> block g rest
        s : rest | (t, rest') : _ <- together s (dropWhile isComment rest) -> constructed g t rest'
        s : rest -> statement g s ++ block (after s (keeping [s] g)) rest
    isComment = \case
        Fix Comment{} -> True
        _             -> False
    after (Fix s) g = case s of
        IfStmt c t Nothing | leaves t -> learn False c g
        _                             -> g

    -- Match a store to a tag next to one to a member, in either order.
    together a (b : rest) = [ (x, rest) | Just x <- [both a b, both b a] ]
    together _ []         = []
    both a b = do
        (tag, k) <- assigned a
        (member, v) <- assigned b
        (st, p) <- asTag tag
        (u, L _ _ m) <- memberOf member
        (_, p') <- besideUnion u
        guard (p == p')
        return (st, p, k, m, v, start member)
    constructed g (st, p, k, m, v, loc) rest = expr g k ++ expr g v ++ (case constant k of
        Just n  -> Uses True st m (Set.singleton n) loc : block (Map.insert p (Set.singleton n) kept) rest
        Nothing -> SetsTag st Nothing loc : block kept rest)
      where
        kept = Map.filterWithKey (\q _ -> pathRoot q /= pathRoot p && not (any isDeref (pathSteps q)) && not (throughPointer && Set.member (pathRoot q) addressed)) (keeping [v] g)
        throughPointer = any isDeref (pathSteps p)
    isDeref s = s == Deref
    assigned (Fix s) = case s of
        ExprStmt (Fix (AssignExpr lhs C.AopEq rhs)) -> Just (unparen lhs, rhs)
        _                                           -> Nothing
    memberOf x = case unFix x of
        MemberAccess u l | maybe False isUnion (typeOf u)            -> Just (u, l)
        PointerAccess u l | maybe False (isUnion . pointee) (typeOf u) -> Just (Fix (UnaryExpr C.UopDeref u), l)
        _                                                            -> Nothing
    isUnion t = null (ctDims t) && isPointing t

    expr g n@(Fix node)
        | Just (u, L _ _ m) <- memberOf n = use g u m (start n) : inside g u
        | maybe False isUnion (typeOf n), accessed n = Unguarded (fieldName n) (start n) : concatMap (expr g) (toList node)
        | otherwise = case node of
            SizeofExpr{}         -> []
            CompoundStmt{}       -> statement g n
            BinaryExpr a C.BopAnd b -> expr g a ++ expr (learn True a (keeping [a] g)) b
            BinaryExpr a C.BopOr b  -> expr g a ++ expr (learn False a (keeping [a] g)) b
            TernaryExpr c a b    -> let g' = keeping [c] g in expr g c ++ expr (learn True c g') a ++ expr (learn False c g') b
            AssignExpr lhs op rhs | Just (_, st, _) <- holder tgTag lhs -> SetsTag st (guard (op == C.AopEq) >> constant rhs) (start lhs) : expr g rhs
            UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr], Just (_, st, _) <- holder tgTag x -> [SetsTag st Nothing (start x)]
            -- We don't follow a pointer to a tag. If a function gets one, we
            -- assume that it sets the tag for the next member.
            FunctionCall f args | (tags, others@(_ : _)) <- partition isTagAddress (f : args), not (null tags) -> concat [ expr (keeping rest g) x | (x, rest) <- apart others ]
            UnaryExpr C.UopAddress x | Just (_, st, _) <- holder tgTag x -> [SetsTag st Nothing (start x)]
            PreprocDefineMacro{} -> []
            VarDeclStmt (Fix (VarDecl ty _ _)) (Just e) -> given (typeOfDecl ty) e ++ expr g e
            ConstDefn _ ty _ e   -> given (typeOfDecl ty) e ++ expr g e
            CompoundLiteral ty e -> given (typeOfDecl ty) e ++ expr g e
            _ | isStatement node -> statement g n
            _                    -> concat [ expr (keeping others g) x | (x, others) <- apart (toList node) ]
    isTagAddress e = case unFix (stripped e) of
        UnaryExpr C.UopAddress x -> isJust (holder tgTag x)
        _                        -> False
    -- The object that a union is in.
    inside g u = case unFix (unparen u) of
        UnaryExpr C.UopDeref x -> expr g x
        x                      -> concatMap (expr g) (toList x)
    use g u m loc = case besideUnion u of
        Just (st, p) | Just ks <- Map.lookup p g -> Uses False st m ks loc
        _                                        -> Unguarded m loc
    accessed (Fix x) = case x of
        MemberAccess{}  -> True
        PointerAccess{} -> True
        ArrayAccess{}   -> True
        UnaryExpr{}     -> True
        _               -> False
    fieldName (Fix x) = case x of
        MemberAccess _ (L _ _ f)  -> f
        PointerAccess _ (L _ _ f) -> f
        _                         -> "*"
    -- Non-zero initialiser lists emit SetsTag; only a direct tagged struct
    -- with a zero/absent union init and constant tag gets Just k (Nothing
    -- flags it unconditionally).
    given ty e@(Fix (InitialiserList es)) =
        [ SetsTag (ctName t) (tagIn t es) (getLexeme e)
        | let t = resolveType env ty, ctPointers t == 0, not (zeroInitialiser e)
        , any (`Map.member` tagged) (structsWithin env (Set.singleton (ctName t))) ]
    given _ _ = []
    tagIn t es = do
        tg <- Map.lookup (ctName t) tagged
        order <- Map.lookup (ctName t) (envFieldOrder env)
        let values = zip order es
        guard (null (ctDims t) && maybe True zeroInitialiser (lookup (tgUnion tg) values))
        constant =<< lookup (tgTag tg) values
    isStatement = \case
        IfStmt{}        -> True
        SwitchStmt{}    -> True
        WhileStmt{}     -> True
        DoWhileStmt{}   -> True
        ForStmt{}       -> True
        Group{}         -> True
        Label{}         -> True
        ExprStmt{}      -> True
        PreprocIfdef{}  -> True
        PreprocIfndef{} -> True
        PreprocIf{}     -> True
        PreprocElif{}   -> True
        PreprocScopedDefine{} -> True
        PreprocElse{}   -> True
        _               -> False
    apart xs = [ (x, take k xs ++ drop (k + 1) xs) | (k, x) <- zip [0 ..] xs ]

    -- Add the possible values of tags after a condition is true or false.
    learn truth c g = foldr (uncurry Map.insert) g (filter unchanged (says truth c))
      where
        unchanged (p, _) = Map.member p (keeping [c] (Map.singleton p Set.empty))
    says truth (Fix c) = case c of
        ParenExpr x                          -> says truth x
        UnaryExpr C.UopNot x                 -> says (not truth) x
        BinaryExpr a C.BopAnd b | truth      -> says truth a ++ says truth b
        BinaryExpr a C.BopOr b | not truth   -> says truth a ++ says truth b
        BinaryExpr a op b | op == (if truth then C.BopEq else C.BopNe) -> mapMaybe (uncurry is) [(a, b), (b, a)]
        _                                    -> []
    is x e = (,) . snd <$> asTag x <*> (Set.singleton <$> constant e)

    -- Drop the tags that these nodes may change.
    keeping xs g
        | Map.null g = g
        | any jumpedTo nodes = Map.empty
        | otherwise = Map.filterWithKey (\p _ -> not (any (changes p) nodes)) g
      where
        nodes = concatMap subnodes xs
        jumpedTo = \case
            Fix Label{} -> True
            _           -> False
    changes p (Fix n) = case n of
        AssignExpr lhs _ _ -> storesTo p lhs
        UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> storesTo p x
        VarDecl _ (L _ _ v) _ -> v `elem` pathVars p
        VLA _ (L _ _ v) _ -> v `elem` pathVars p
        FunctionCall f args -> mayChange sm (callEffects sm types (const True) (const Nothing) f args) (foot p)
        _ -> False
    storesTo p lhs = case pathOf lhs of
        Just (Path v [])                -> v `elem` pathVars p
        Just q | p `isPartOf` q         -> True
        _                               -> maybe True (\e -> mayChange sm e (foot p)) (storeAt sm types (const True) lhs)
    foot = footprint env types (const True)

    -- Check whether a statement never goes on to the next one.
    leaves (Fix s) = case s of
        Return{}                -> True
        Goto{}                  -> True
        Break                   -> True
        Continue                -> True
        CompoundStmt ss@(_ : _) -> leaves (last ss)
        IfStmt _ t (Just e)     -> leaves t && leaves e
        _                       -> False

-- | Get the first word of an expression. Fields don't always keep their place in
-- the file when we lift tagged unions.
start :: Node -> Maybe (Lexeme Text)
start e@(Fix node) = case node of
    MemberAccess x _  -> start x
    PointerAccess x _ -> start x
    ArrayAccess x _   -> start x
    UnaryExpr _ x     -> start x
    ParenExpr x       -> start x
    _                 -> getLexeme e

unparen :: Node -> Node
unparen (Fix (ParenExpr x)) = unparen x
unparen x                   = x

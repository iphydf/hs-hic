{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Source-to-source desugaring passes run before the refined analyses.
-- Each pass lowers a syntactic construct into an equivalent simpler form so
-- downstream analyses only need to handle the core forms (for example,
-- inlining getter calls to field accesses and expanding statement macros).
module Language.Hic.Refined.Desugar
    ( desugar
    , scopeStatics
    , unscopeStatic
    , inlineGetters
    , settleDefined
    , nameConditionCalls
    , unrollSmallLoops
    , writeOutMacros
    ) where

import qualified Control.Monad.State                 as State
import           Data.Bifunctor                      (bimap)
import           Data.Char                           (isDigit)
import           Data.Fix                            (Fix (..), unFix)
import           Data.Foldable                       (traverse_)
import           Data.List                           (isSuffixOf, mapAccumL)
import           Data.Map.Strict                     (Map)
import qualified Data.Map.Strict                     as Map
import           Data.Maybe                          (isJust, mapMaybe)
import           Data.Set                            (Set)
import qualified Data.Set                            as Set
import           Data.Text                           (Text)
import qualified Data.Text                           as T
import           Language.Cimple                     (Lexeme (..), NodeF (..))
import qualified Language.Cimple                     as C
import           Language.Cimple.Pretty              (showNodePlain)
import           Language.Hic.Core.AstUtils          (getParamName,
                                                      parseInteger, unwrapParam)
import           Language.Hic.Refined.BufferSize.Env (subnodes)

type Node = C.Node (Lexeme Text)

-- | Apply all desugaring passes in order.
desugar :: [(FilePath, [Node])] -> [(FilePath, [Node])]
desugar = unrollSmallLoops . nameConditionCalls . inlineGetters . storeInitialisers . scopeStatics . settleDefined . writeOutMacros . splitBuilds . dropDisabled

-- | Alpha-rename colliding file-local @static@ functions in @.c@ files so
-- downstream analyses keyed by bare function name cannot mix unrelated
-- translation units. Non-colliding names are left untouched. Same-file
-- @#ifdef@ variants (and 'splitBuilds' copies sharing a 'FilePath') receive the
-- same @#tu<n>@ suffix, and parameter/local shadowing is respected.
scopeStatics :: [(FilePath, [Node])] -> [(FilePath, [Node])]
scopeStatics files =
    [ (path, if ".c" `isSuffixOf` path then rewriteFor path nodes else nodes)
    | (path, nodes) <- files
    ]
  where
    staticsOf nodes = Set.fromList
        [ name
        | Fix n <- concatMap subnodes nodes
        , Fix (FunctionPrototype _ (L _ _ name) _) <- case n of
            FunctionDefn C.Static proto _ -> [proto]
            FunctionDecl C.Static proto   -> [proto]
            _                             -> []
        ]
    globalsOf nodes = Set.fromList
        [ name
        | Fix n <- concatMap subnodes nodes
        , Fix (FunctionPrototype _ (L _ _ name) _) <- case n of
            FunctionDefn sc proto _ | sc /= C.Static -> [proto]
            FunctionDecl sc proto | sc /= C.Static   -> [proto]
            _                                        -> []
        ]
    staticsByPath = Map.fromListWith (<>)
        [ (path, staticsOf nodes) | (path, nodes) <- files, ".c" `isSuffixOf` path ]
    pathIds = Map.fromList (zip (Map.keys staticsByPath) [1 :: Int ..])
    staticCounts = Map.fromListWith (+)
        [ (name, 1 :: Int) | names <- Map.elems staticsByPath, name <- Set.toList names ]
    allGlobals = foldMap (globalsOf . snd) files
    colliding name = Map.findWithDefault 0 name staticCounts > 1 || Set.member name allGlobals
    rewriteFor path nodes =
        let idx = Map.findWithDefault 0 path pathIds
            rename = Map.fromList
                [ (name, name <> "#tu" <> T.pack (show idx))
                | name <- Set.toList (Map.findWithDefault Set.empty path staticsByPath)
                , colliding name
                ]
        in if Map.null rename then nodes else map (go rename Set.empty) nodes
    go rename shadowed (Fix node) = case node of
        FunctionDefn C.Static (Fix (FunctionPrototype ret l ps)) body ->
            let ps' = map (go rename shadowed) ps
                shadowed' = shadowed <> Set.fromList (mapMaybe getParamName ps)
            in Fix (FunctionDefn C.Static (Fix (FunctionPrototype (go rename shadowed ret) (renLex l) ps')) (go rename shadowed' body))
        FunctionDecl C.Static (Fix (FunctionPrototype ret l ps)) ->
            Fix (FunctionDecl C.Static (Fix (FunctionPrototype (go rename shadowed ret) (renLex l) (map (go rename shadowed) ps))))
        FunctionDefn sc (Fix (FunctionPrototype ret l ps)) body ->
            let ps' = map (go rename shadowed) ps
                shadowed' = shadowed <> Set.fromList (mapMaybe getParamName ps)
            in Fix (FunctionDefn sc (Fix (FunctionPrototype (go rename shadowed ret) l ps')) (go rename shadowed' body))
        CallbackDecl ty l ->
            Fix (CallbackDecl ty (renLex l))
        PreprocDefineMacro l ps body ->
            let shadowed' = shadowed <> Set.fromList [ p | Fix (MacroParam (L _ _ p)) <- ps ]
            in Fix (PreprocDefineMacro l ps (go rename shadowed' body))
        CompoundStmt stmts ->
            Fix (CompoundStmt (snd (mapAccumL (stepStmt rename) shadowed stmts)))
        ForStmt initS cond stepS body ->
            let (shadowed', initS') = stepStmt rename shadowed initS
            in Fix (ForStmt initS' (go rename shadowed' cond) (go rename shadowed' stepS) (go rename shadowed' body))
        VarExpr l@(L _ _ v)
            | Set.notMember v shadowed -> Fix (VarExpr (renLex l))
            | otherwise                -> Fix (VarExpr l)
        _ -> Fix (fmap (go rename shadowed) node)
      where
        renLex l@(L p c name) = maybe l (L p c) (Map.lookup name rename)
    stepStmt rename shadowed s = case unFix s of
        VarDeclStmt d@(Fix (VarDecl _ (L _ _ v) _)) mInit ->
            (Set.insert v shadowed, Fix (VarDeclStmt (go rename shadowed d) (go rename shadowed <$> mInit)))
        _ -> (shadowed, go rename shadowed s)

-- | Strip @#tu<digits>@ disambiguation suffixes introduced by 'scopeStatics'
-- from either a bare identifier or a rendered expression.
unscopeStatic :: Text -> Text
unscopeStatic t = case T.breakOn "#tu" t of
    (_, rest) | T.null rest -> t
    (pre, rest) ->
        let after = T.drop 3 rest
            (digits, tail') = T.span isDigit after
        in if not (T.null digits)
           then pre <> unscopeStatic tail'
           else pre <> "#tu" <> unscopeStatic after

-- | Strip enclosing parentheses from an expression.
unparen :: Node -> Node
unparen (Fix (ParenExpr x)) = unparen x
unparen x                   = x

-- | Unwrap the fallback arm of a conditional directive, promoting @#elif@ to
-- @#if@ and unwrapping @#else@.
restBranch :: Node -> [Node]
restBranch e = case unFix e of
    PreprocElse xs         -> xs
    PreprocElif c thens e' -> [Fix (PreprocIf c thens e')]
    _                      -> [e]

-- | Apply @block@ to child declaration/statement lists and @go@ to all other
-- child nodes.
mapBlocks :: ([Node] -> [Node]) -> (Node -> Node) -> Node -> Node
mapBlocks block go (Fix node) = case node of
    CompoundStmt stmts         -> Fix (CompoundStmt (block stmts))
    ExternC decls              -> Fix (ExternC (block decls))
    Struct l members           -> Fix (Struct l (block members))
    Union l members            -> Fix (Union l (block members))
    CommentSection a xs b      -> Fix (CommentSection a (block xs) b)
    Group xs                   -> Fix (Group (block xs))
    PreprocScopedDefine d xs u -> Fix (PreprocScopedDefine (go d) (block xs) u)
    SwitchStmt e cases         -> Fix (SwitchStmt (go e) (block cases))
    PreprocIfdef l thens e     -> Fix (PreprocIfdef l (block thens) (go e))
    PreprocIfndef l thens e    -> Fix (PreprocIfndef l (block thens) (go e))
    PreprocIf c thens e        -> Fix (PreprocIf c (block thens) (go e))
    PreprocElif c thens e      -> Fix (PreprocElif c (block thens) (go e))
    PreprocElse xs             -> Fix (PreprocElse (block xs))
    _                          -> Fix (fmap go node)

-- | True when a @#ifndef G ... #endif@ block (with no @#else@) defines @G@ at
-- its top level, matching a standard header include guard.
isIncludeGuard :: Text -> [Node] -> Node -> Bool
isIncludeGuard g body (Fix (PreprocElse [])) =
    or [ g' == g | Fix (PreprocDefine (L _ _ g')) <- body ]
isIncludeGuard _ _ _ = False

-- | Top-level nodes outside any @#if@ except header include guards, descending
-- into @extern "C"@, comment wrappers, comment sections, and groups.
topNodes :: [Node] -> [Node]
topNodes nodes = concat
    [ n : case unFix n of
        PreprocIfndef (L _ _ g) body e | isIncludeGuard g body e -> topNodes body
        ExternC body                                             -> topNodes body
        Commented _ x                                            -> topNodes [x]
        CommentSection _ body _                                  -> topNodes body
        Group body                                               -> topNodes body
        _                                                        -> []
    | n <- nodes ]

-- | Keep the unique value when all entries for a key agree under @eq@; drop
-- keys with conflicting entries.
uniqueBy :: Ord k => (a -> a -> Bool) -> [(k, Maybe a)] -> Map k a
uniqueBy eq = Map.mapMaybe id . Map.fromListWith merge
  where
    merge (Just a) (Just b) | eq a b = Just a
    merge _ _                        = Nothing

-- | Strip leading @const@ qualifiers while keeping qualifiers inside pointers.
stripOuterConst :: Node -> Node
stripOuterConst (Fix (TyConst t)) = stripOuterConst t
stripOuterConst t                 = t

-- | Merge two normalized types when they differ only by unspecified
-- nullability (matching header prototypes annotated with @_Nullable@/@_Nonnull@
-- against unannotated @.c@ definitions). Reject conflicting nullability,
-- qualifiers, or base types.
mergeNullType :: Node -> Node -> Maybe Node
mergeNullType a0 b0 = case (a0, b0) of
    (Fix (TyConst a), Fix (TyConst b))           -> Fix . TyConst <$> mergeNullType a b
    (Fix (TyPointer a), Fix (TyPointer b))       -> Fix . TyPointer <$> mergeNullType a b
    (Fix (TyNonnull a), Fix (TyNonnull b))       -> Fix . TyNonnull <$> mergeNullType a b
    (Fix (TyNullable a), Fix (TyNullable b))     -> Fix . TyNullable <$> mergeNullType a b
    (Fix (TyOwner a), Fix (TyOwner b))           -> Fix . TyOwner <$> mergeNullType a b
    (Fix (TyNonnull a), b) | not (isNullQual b)  -> Fix . TyNonnull <$> mergeNullType a b
    (a, Fix (TyNonnull b)) | not (isNullQual a)  -> Fix . TyNonnull <$> mergeNullType a b
    (Fix (TyNullable a), b) | not (isNullQual b) -> Fix . TyNullable <$> mergeNullType a b
    (a, Fix (TyNullable b)) | not (isNullQual a) -> Fix . TyNullable <$> mergeNullType a b
    (a, b) | a == b                              -> Just a
    _                                            -> Nothing
  where
    isNullQual (Fix TyNonnull{})  = True
    isNullQual (Fix TyNullable{}) = True
    isNullQual _                  = False

-- | Merge declared return types across all 'FunctionPrototype' declarations
-- using 'mergeNullType'. Drop functions with conflicting prototypes.
mergedReturns :: (Node -> Node) -> [Node] -> Map Text Node
mergedReturns norm nodes = Map.mapMaybe id $ Map.fromListWith merge
    [ (name, Just (stripOuterConst (norm ret)))
    | Fix (FunctionPrototype ret (L _ _ name) _) <- nodes
    ]
  where
    merge (Just a) (Just b) = mergeNullType a b
    merge _ _               = Nothing

-- | Parameter names bound by a parameter list.
paramNames :: [Node] -> Set Text
paramNames params = Set.fromList [ p | pr <- params, Fix (VarDecl _ (L _ _ p) _) <- [unwrapParam pr] ]

-- | Variable name declared by a declaration statement, if any.
declName :: Node -> Maybe Text
declName (Fix node) = case node of
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) _ -> Just v
    VLA _ (L _ _ v) _                           -> Just v
    _                                           -> Nothing

-- | Visit every 'FunctionDefn' under top-level containers, skipping macro
-- definitions and other non-function declarations.
mapFunctionDefns :: (C.Scope -> Node -> Node -> Node) -> Node -> Node
mapFunctionDefns f n@(Fix node) = case node of
    FunctionDefn scope proto body -> f scope proto body
    ExternC xs                    -> Fix (ExternC (map (mapFunctionDefns f) xs))
    Commented c x                 -> Fix (Commented c (mapFunctionDefns f x))
    CommentSection a xs b         -> Fix (CommentSection a (map (mapFunctionDefns f) xs) b)
    Group xs                      -> Fix (Group (map (mapFunctionDefns f) xs))
    PreprocIfdef l xs e           -> Fix (PreprocIfdef l (map (mapFunctionDefns f) xs) (mapFunctionDefns f e))
    PreprocIfndef l xs e          -> Fix (PreprocIfndef l (map (mapFunctionDefns f) xs) (mapFunctionDefns f e))
    PreprocIf c xs e              -> Fix (PreprocIf c (map (mapFunctionDefns f) xs) (mapFunctionDefns f e))
    PreprocElif c xs e            -> Fix (PreprocElif c (map (mapFunctionDefns f) xs) (mapFunctionDefns f e))
    PreprocElse xs                -> Fix (PreprocElse (map (mapFunctionDefns f) xs))
    _                             -> n

-- | Extract the path of a quoted @#include "..."@ directive.
quotedInclude :: Node -> Maybe (Int, FilePath)
quotedInclude (Fix (PreprocInclude (L (C.AlexPn off _ _) C.LitString inc))) =
    Just (off, T.unpack (T.dropAround (== '"') inc))
quotedInclude _ = Nothing

-- | Expand statement-macro calls in place by substituting arguments for
-- parameters. Expand only macros that assign, increment, decrement, address an
-- argument, dereference, index an array or access a pointer member. Regular
-- calls cannot perform those operations directly on caller arguments (for
-- example, @VALUE_MEMBER(data, temp->status);@ advances @data@).
--
-- Track definitions sequentially within each file and across included headers
-- (with no cross-file global fallback), respecting @#undef@ and non-statement
-- redefinitions. Isolate @#ifdef@/@#ifndef@/@#if@/@#elif@ branches and keep
-- after @#endif@ only definitions identical in every branch. Guard recursive
-- macro expansions with an active-macro set (C11 blue paint). Expanded nodes
-- inherit the call site source position.
writeOutMacros :: [(FilePath, [Node])] -> [(FilePath, [Node])]
writeOutMacros files = [ (path, State.evalState (traverse (go True Set.empty) nodes) (Map.empty, Set.singleton path)) | (path, nodes) <- files ]
  where
    byPath = Map.fromList files
    go :: Bool -> Set Text -> Node -> State.State (Map Text ([Node], Node), Set FilePath) Node
    go expand active n@(Fix node) = case node of
        PreprocDefineMacro (L _ _ name) params (Fix (MacroBodyStmt body)) ->
            n <$ State.modify (\(ms, ds) -> (Map.insert name (params, body) ms, ds))
        PreprocDefineMacro (L _ _ name) _ _ -> n <$ dropMacro name
        PreprocDefine (L _ _ name)          -> n <$ dropMacro name
        PreprocDefineConst (L _ _ name) _   -> n <$ dropMacro name
        PreprocUndef (L _ _ name)           -> n <$ dropMacro name
        PreprocInclude{} | Just (_, dst) <- quotedInclude n -> do
            (ms, ds) <- State.get
            case (Set.member dst ds, Map.lookup dst byPath) of
                (False, Just hdrNodes) -> do
                    State.put (ms, Set.insert dst ds)
                    traverse_ (go False active) hdrNodes
                    return n
                _ -> return n
        FunctionDefn{} | not expand -> return n
        PreprocIfndef l@(L _ _ g) body e | isIncludeGuard g body e -> do
            body' <- traverse (go expand active) body
            return (Fix (PreprocIfndef l body' e))
        PreprocIfdef l thens e -> do
            (thens', e') <- branch expand active thens e
            return (Fix (PreprocIfdef l thens' e'))
        PreprocIfndef l thens e -> do
            (thens', e') <- branch expand active thens e
            return (Fix (PreprocIfndef l thens' e'))
        PreprocIf c thens e -> do
            (thens', e') <- branch expand active thens e
            return (Fix (PreprocIf c thens' e'))
        ExprStmt (Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L pos _ name))) args)) | expand -> do
            (current, _) <- State.get
            case Map.lookup name current of
                Just (params, body)
                    | Set.notMember name active
                    , names <- [ p | Fix (MacroParam (L _ _ p)) <- params ]
                    , length names == length params, length names == length args
                    , doesMore body ->
                        go True (Set.insert name active) (putIn (Map.fromList (zip names args)) (moved pos body))
                _ -> Fix <$> traverse (go True active) node
        _ -> Fix <$> traverse (go expand active) node
    dropMacro :: Text -> State.State (Map Text ([Node], Node), Set FilePath) ()
    dropMacro name = State.modify (\(ms, ds) -> (Map.delete name ms, ds))
    branch expand active thens e = do
        (before, doneBefore) <- State.get
        thens' <- traverse (go expand active) thens
        (afterThen, _) <- State.get
        State.put (before, doneBefore)
        (e', afterElse) <- elseChain expand active before doneBefore e
        State.put (intersectMacros afterThen afterElse, doneBefore)
        return (thens', e')
    elseChain expand active before doneBefore e = case unFix e of
        PreprocElse xs -> do
            xs' <- traverse (go expand active) xs
            (afterXs, _) <- State.get
            return (Fix (PreprocElse xs'), afterXs)
        PreprocElif c thens e' -> do
            thens' <- traverse (go expand active) thens
            (afterThen, _) <- State.get
            State.put (before, doneBefore)
            (e'', afterRest) <- elseChain expand active before doneBefore e'
            return (Fix (PreprocElif c thens' e''), intersectMacros afterThen afterRest)
        _ -> return (e, before)
    intersectMacros x y = Map.mapMaybe id (Map.intersectionWith (\a b -> if sameDef a b then Just a else Nothing) x y)
    sameDef (p1, b1) (p2, b2) = map C.removeSloc p1 == map C.removeSloc p2 && C.removeSloc b1 == C.removeSloc b2
    moved pos (Fix node) = Fix (bimap (\(L _ c t) -> L pos c t) (moved pos) node)
    putIn given (Fix node) = case node of
        VarExpr (L _ _ v) | Just a <- Map.lookup v given -> bracketed a
        _                                                -> Fix (fmap (putIn given) node)
    bracketed a = case unFix a of
        VarExpr{}     -> a
        LiteralExpr{} -> a
        ParenExpr{}   -> a
        _             -> Fix (ParenExpr a)
    doesMore body = or
        [ case unFix x of
            AssignExpr{}    -> True
            UnaryExpr o _   -> o `elem` [C.UopIncr, C.UopDecr, C.UopAddress, C.UopDeref]
            ArrayAccess{}   -> True
            PointerAccess{} -> True
            _               -> False
        | x <- subnodes body ]

-- | Split a function containing @#ifdef@ or @#ifndef@ on a macro that also
-- gates struct fields into two definitions: one under @#ifdef@ and one under
-- @#else@. Both builds then pair consistent struct fields with matching
-- statements without mixing sides.
splitBuilds :: [(FilePath, [Node])] -> [(FilePath, [Node])]
splitBuilds files = [ (path, map top nodes) | (path, nodes) <- files ]
  where
    macros = Set.fromList
        [ m
        | (_, nodes) <- files, Fix (Struct _ members) <- concatMap subnodes nodes
        , d <- concatMap directives members, Just (L _ _ m) <- [macroOf d]
        ]
    macroOf (Fix d) = case d of
        PreprocIfdef l _ _  -> Just l
        PreprocIfndef l _ _ -> Just l
        _                   -> Nothing
    top n@(Fix node) = case node of
        FunctionDefn scope proto body
            | l@(L _ _ m) : _ <- [ l | d <- directives body, Just l@(L _ _ x) <- [macroOf d], Set.member x macros ] ->
                let build on = top (Fix (FunctionDefn scope proto (only m on body)))
                in Fix (PreprocIfdef l [build True] (Fix (PreprocElse [build False])))
        FunctionDefn{} -> n
        _ -> Fix (fmap top node)
    -- Keep only the branch where macro m is defined (on = True) or
    -- undefined (on = False).
    only m on = go
      where
        block = concatMap one
        one n = case unFix n of
            PreprocIfdef (L _ _ x) thens e | x == m  -> block (if on then thens else restBranch e)
            PreprocIfndef (L _ _ x) thens e | x == m -> block (if on then restBranch e else thens)
            _                                        -> [go n]
        go = mapBlocks block go

-- | Remove dead code guarded by @#if 0@, keeping any @#else@ branch and
-- promoting any @#elif@ branch to @#if@.
dropDisabled :: [(FilePath, [Node])] -> [(FilePath, [Node])]
dropDisabled files =
    [ (path, if or [ off c | Fix (PreprocIf c _ _) <- concatMap directives nodes ] then block nodes else nodes)
    | (path, nodes) <- files
    ]
  where
    off (Fix c) = case c of
        ParenExpr x                   -> off x
        LiteralExpr C.Int (L _ _ "0") -> True
        _                             -> False
    block = concatMap one
    one n = case unFix n of
        PreprocIf c _ e | off c -> block (restBranch e)
        _                       -> [go n]
    go = mapBlocks block go

-- | Collect all @#if@, @#ifdef@, @#ifndef@, and @#undef@ directives among
-- declarations and statements (directives do not appear inside expressions).
directives :: Node -> [Node]
directives n@(Fix node) = case node of
    PreprocIfdef _ thens e     -> n : concatMap directives thens ++ directives e
    PreprocIfndef _ thens e    -> n : concatMap directives thens ++ directives e
    PreprocIf _ thens e        -> n : concatMap directives thens ++ directives e
    PreprocElif _ thens e      -> concatMap directives thens ++ directives e
    PreprocElse xs             -> concatMap directives xs
    PreprocUndef{}             -> [n]
    PreprocScopedDefine _ xs u -> u : concatMap directives xs
    ExternC xs                 -> concatMap directives xs
    Commented _ x              -> directives x
    CommentSection _ xs _      -> concatMap directives xs
    Group xs                   -> concatMap directives xs
    Struct _ xs                -> concatMap directives xs
    Union _ xs                 -> concatMap directives xs
    Typedef t _ _              -> directives t
    FunctionDefn _ _ body      -> directives body
    CompoundStmt xs            -> concatMap directives xs
    IfStmt _ t e               -> directives t ++ maybe [] directives e
    WhileStmt _ b              -> directives b
    DoWhileStmt b _            -> directives b
    ForStmt _ _ _ b            -> directives b
    SwitchStmt _ cases         -> concatMap directives cases
    Case _ s                   -> directives s
    Default s                  -> directives s
    Label _ s                  -> directives s
    _                          -> []

-- | Simplify @#ifdef@ directives when a macro is unconditionally defined
-- earlier in the file (via valueless @#define M@) or in an included header
-- matched by normalised include path (effective from the @#include@ offset).
-- Ignore definitions inside @#if@ blocks (except header include guards) and
-- macros @#undef@ed anywhere in the program. Replace @#ifndef@ on a defined
-- macro with the @#else@ branch or promoted @#elif@ branch.
settleDefined :: [(FilePath, [Node])] -> [(FilePath, [Node])]
settleDefined files =
    [ (path, if any (uncurry (has defs)) tested then block defs nodes else nodes)
    | ((path, nodes), tested) <- zip files tests
    , let defs = always nodes
    ]
  where
    tests = [ [ (x, o) | Fix n <- concatMap directives nodes, Just (L (C.AlexPn o _ _) _ x) <- [testOf n] ] | (_, nodes) <- files ]
    testOf = \case
        PreprocIfdef l _ _  -> Just l
        PreprocIfndef l _ _ -> Just l
        _                   -> Nothing
    undefined'
        | all null tests = Set.empty
        | otherwise = Set.fromList [ x | (_, nodes) <- files, Fix (PreprocUndef (L _ _ x)) <- concatMap directives nodes ]
    definesOf nodes = [ (x, o) | Fix (PreprocDefine (L (C.AlexPn o _ _) _ x)) <- topNodes nodes, Set.notMember x undefined' ]
    byPath = Map.fromList [ (path, map fst (definesOf nodes)) | (path, nodes) <- files ]
    always nodes = Map.fromListWith min $ definesOf nodes ++
        [ (x, incOff)
        | n <- topNodes nodes
        , Just (incOff, dst) <- [quotedInclude n]
        , x <- Map.findWithDefault [] dst byPath
        ]
    has defs x o = maybe False (< o) (Map.lookup x defs)
    block defs = concatMap (one defs)
    one defs n = case unFix n of
        PreprocIfdef (L (C.AlexPn o _ _) _ x) thens _ | has defs x o -> block defs thens
        PreprocIfndef (L (C.AlexPn o _ _) _ x) _ e | has defs x o    -> block defs (restBranch e)
        _                                                            -> [go defs n]
    go defs = mapBlocks (block defs) (go defs)

-- | Scalar field category for synthesizing trailing zero initialisers.
data FieldKind = PtrField | BoolField | IntField
    deriving (Eq)

-- | Append explicit field assignments after a struct initialiser list,
-- including trailing zero initialisers for omitted contiguous scalar fields.
-- Downstream analyses then handle the struct with normal assignment logic:
--
-- @ struct Ctx ctx = {buf, 8}; ctx.buf = buf; ctx.size = 8; ctx.used = 0; @
--
-- Apply this pass when the struct definition is unambiguous across the
-- program, every explicitly initialised field is a scalar (standard or
-- pointer) non-bitfield, every initialiser is pure and self-independent, and
-- the list is not all zeroes (@0@ / @false@ / @nullptr@).
storeInitialisers :: [(FilePath, [Node])] -> [(FilePath, [Node])]
storeInitialisers files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    structs = uniqueBy (==)
        [ (name, Just fs) | (_, nodes) <- files, n <- concatMap subnodes nodes, (name, fs) <- fieldsOf n ]
    fieldsOf (Fix node) = case node of
        Typedef (Fix (Struct _ members)) (L _ _ name) _ -> [(name, map field members)]
        Struct (L _ _ tag) members                      -> [(tag, map field members)]
        _                                               -> []
    field (Fix (MemberDecl (Fix (VarDecl ty (L _ _ f) [])) Nothing)) = fmap (\k -> (f, k)) (scalarKind ty)
    field _ = Nothing
    scalarKind (Fix ty) = case ty of
        TyConst t            -> scalarKind t
        TyNonnull t          -> scalarKind t
        TyNullable t         -> scalarKind t
        TyPointer _          -> Just PtrField
        TyStd (L _ _ "bool") -> Just BoolField
        TyStd _              -> Just IntField
        _                    -> Nothing
    typeName (Fix ty) = case ty of
        TyConst t                  -> typeName t
        TyStruct (L _ _ name)      -> Just name
        TyUserDefined (L _ _ name) -> Just name
        _                          -> Nothing
    go (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (concatMap (\s -> go s : stores s) stmts))
        _                  -> Fix (fmap go node)
    stores (Fix (VarDeclStmt (Fix (VarDecl ty x@(L p _ v) [])) (Just (Fix (InitialiserList es)))))
        | Just fs <- typeName ty >>= (`Map.lookup` structs)
        , length es <= length fs
        , Just named <- sequence (take (length es) fs)
        , all (plain v) es
        , not (all zero es) =
            [ assign f e | ((f, _), e) <- zip named es ]
            ++ [ assign f (zeroLit p k) | Just (f, k) <- takeWhile isJust (drop (length es) fs) ]
      where
        assign f e = Fix (ExprStmt (Fix (AssignExpr (Fix (MemberAccess (Fix (VarExpr x)) (L p C.IdVar f))) C.AopEq e)))
    stores _ = []
    zeroLit p = \case
        PtrField  -> Fix (LiteralExpr C.ConstId (L p C.IdConst "nullptr"))
        BoolField -> Fix (LiteralExpr C.Bool (L p C.LitFalse "false"))
        IntField  -> Fix (LiteralExpr C.Int (L p C.LitInteger "0"))
    zero (Fix (LiteralExpr C.Int (L _ _ "0")))           = True
    zero (Fix (LiteralExpr C.Bool (L _ _ "false")))      = True
    zero (Fix (LiteralExpr C.ConstId (L _ _ "nullptr"))) = True
    zero _                                               = False
    -- Check that the expression has no side effects (calls, assignments,
    -- increments/decrements), no nested initialisers or compound literals,
    -- and does not reference the variable being declared.
    plain v e = null
        [ ()
        | Fix n <- subnodes e
        , case n of
            FunctionCall{}     -> True
            AssignExpr{}       -> True
            InitialiserList{}  -> True
            CompoundLiteral{}  -> True
            UnaryExpr o _      -> o `elem` [C.UopIncr, C.UopDecr]
            VarExpr (L _ _ v') -> v' == v
            _                  -> False
        ]

-- | Maximum iteration count that 'unrollSmallLoops' will unroll.
mostUnrolled :: Int
mostUnrolled = 4

-- | Unroll a @for@ loop with a small statically known trip count (at most
-- 'mostUnrolled'), where the bound is either an integer literal (@j < 2@)
-- or @sizeof(a) / sizeof(a[0])@ for an unsized 1D array initialised earlier in
-- the same block. The counter must start at 0, increment by 1 in the step, and
-- never be modified or have its address taken in the body, and the body must
-- not contain @break@, @continue@, @goto@, or labels. Each unrolled copy binds
-- the counter as a @const@ literal so each iteration is analysed separately.
unrollSmallLoops :: [(FilePath, [Node])] -> [(FilePath, [Node])]
unrollSmallLoops files = [ (path, map go nodes) | (path, nodes) <- files ]
  where
    go (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (block Map.empty stmts))
        _                  -> Fix (fmap go node)
    block _ [] = []
    block arrays (s : rest) = case unFix s of
        VarDeclStmt (Fix (VarDecl _ (L _ _ a) [Fix (DeclSpecArray _ Nothing)])) (Just (Fix (InitialiserList xs))) ->
            go s : block (Map.insert a (length xs) arrays) rest
        VarDeclStmt (Fix (VarDecl _ (L _ _ a) _)) _ ->
            go s : block (Map.delete a arrays) rest
        ForStmt (Fix (VarDeclStmt (Fix (VarDecl ty lj@(L _ _ j) [])) (Just (Fix (LiteralExpr C.Int (L _ _ "0"))))))
                cond (Fix (UnaryExpr C.UopIncr (Fix (VarExpr (L _ _ j'))))) body
            | j' == j
            , Just n <- steps arrays j cond
            , n <= mostUnrolled
            , free j body ->
                let body' = go body
                    one k = Fix (CompoundStmt
                        [ Fix (VarDeclStmt (Fix (VarDecl (Fix (TyConst ty)) lj []))
                              (Just (Fix (LiteralExpr C.Int (L (C.AlexPn 0 0 0) C.LitInteger (T.pack (show k)))))))
                        , body' ])
                in Fix (CompoundStmt (map one [0 .. n - 1])) : block arrays rest
        _ -> go s : block arrays rest
    steps arrays j (Fix c) = case c of
        BinaryExpr (Fix (VarExpr (L _ _ j'))) C.BopLt bound | j' == j -> count arrays bound
        _                                                            -> Nothing
    count arrays (Fix b) = case b of
        LiteralExpr C.Int (L _ _ t) | Just n <- parseInteger t -> Just (fromInteger n)
        BinaryExpr (Fix (SizeofExpr (Fix (VarExpr (L _ _ a)))))
                   C.BopDiv
                   (Fix (SizeofExpr (Fix (ArrayAccess (Fix (VarExpr (L _ _ a'))) (Fix (LiteralExpr C.Int (L _ _ "0")))))))
            | a == a' -> Map.lookup a arrays
        ParenExpr x -> count arrays x
        _ -> Nothing
    free j body = null
        [ ()
        | Fix n <- subnodes body
        , case n of
            Break                                                       -> True
            Continue                                                    -> True
            Goto{}                                                      -> True
            Label{}                                                     -> True
            AssignExpr lhs _ _ | Fix (VarExpr (L _ _ v)) <- unparen lhs -> v == j
            UnaryExpr o x | Fix (VarExpr (L _ _ v)) <- unparen x        -> v == j && o `elem` [C.UopIncr, C.UopDecr, C.UopAddress]
            _                                                           -> False
        ]

-- | Inline calls to trivial getter functions into direct field accesses:
-- @get_data(o)@ becomes @o->data@. A getter is unambiguously defined with one
-- struct-pointer parameter, body @return p->field;@, and return type matching
-- the unambiguous field type (modulo outer @const@ and typedef resolution,
-- preserving inner qualifiers, nullability, signedness, and width). Only calls
-- inside function bodies, unshadowed by parameters or locals, and with a plain
-- variable or field-access chain argument are inlined.
inlineGetters :: [(FilePath, [Node])] -> [(FilePath, [Node])]
inlineGetters files = [ (path, map (mapFunctionDefns defn) nodes) | (path, nodes) <- files ]
  where
    allNodes = [ n | (_, nodes) <- files, n <- concatMap subnodes nodes ]
    sameNode a b = C.removeSloc a == C.removeSloc b
    typedefs = uniqueBy sameNode
        [ (nm, val)
        | Fix (Typedef t (L _ _ nm) dims) <- allNodes
        , let val = case (dims, unFix t) of
                ([], Struct l _) -> Just (Fix (TyStruct l))
                ([], Union l _)  -> Just (Fix (TyUnion l))
                ([], _)          -> Just t
                _                -> Nothing
        ]
    structFields = uniqueBy sameFieldMap
        [ (nm, Just (memberMap members))
        | Fix node <- allNodes
        , (nm, members) <- case node of
            Typedef (Fix (Struct _ members)) (L _ _ nm) [] -> [(nm, members)]
            Struct (L _ _ tag) members                     -> [(tag, members)]
            _                                              -> []
        ]
    sameFieldMap a b = Map.keys a == Map.keys b && and (Map.intersectionWith sameNode a b)
    memberMap members = uniqueBy sameNode (concatMap oneMember members)
    oneMember (Fix node) = case node of
        Commented _ m                                      -> oneMember m
        MemberDecl (Fix (VarDecl ty (L _ _ f) [])) Nothing -> [(f, Just ty)]
        MemberDecl (Fix (VarDecl _ (L _ _ f) _)) _         -> [(f, Nothing)]
        _                                                  -> []
    normType :: Int -> Node -> Node
    normType 0 t = C.removeSloc t
    normType fuel t@(Fix node) = case node of
        TyUserDefined (L _ _ nm) | Just u <- Map.lookup nm typedefs -> normType (fuel - 1) u
        TyPointer x                                                 -> Fix (TyPointer (normType fuel x))
        TyConst x                                                   -> Fix (TyConst (normType fuel x))
        TyNonnull x                                                 -> Fix (TyNonnull (normType fuel x))
        TyNullable x                                                -> Fix (TyNullable (normType fuel x))
        TyOwner x                                                   -> Fix (TyOwner (normType fuel x))
        _                                                           -> C.removeSloc t
    structPtr :: Int -> Node -> Maybe Text
    structPtr 0 _ = Nothing
    structPtr fuel (Fix node) = case node of
        TyConst x                                                   -> structPtr fuel x
        TyNonnull x                                                 -> structPtr fuel x
        TyNullable x                                                -> structPtr fuel x
        TyOwner x                                                   -> structPtr fuel x
        TyUserDefined (L _ _ nm) | Just u <- Map.lookup nm typedefs -> structPtr (fuel - 1) u
        TyPointer x                                                 -> structVal fuel x
        _                                                           -> Nothing
    structVal :: Int -> Node -> Maybe Text
    structVal 0 _ = Nothing
    structVal fuel (Fix node) = case node of
        TyConst x           -> structVal fuel x
        TyStruct (L _ _ nm) -> Just nm
        TyUserDefined (L _ _ nm)
            | Map.member nm structFields     -> Just nm
            | Just u <- Map.lookup nm typedefs -> structVal (fuel - 1) u
        _                   -> Nothing
    protoReturns = mergedReturns (normType 10) allNodes
    getters :: Map Text Text
    getters = uniqueBy (==)
        [ (name, candidate name params body)
        | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- allNodes
        ]
    candidate name [param] (Fix (CompoundStmt [Fix (Return (Just e))]))
        | Fix (VarDecl pTy (L _ _ p) []) <- unwrapParam param
        , Fix (PointerAccess (Fix (VarExpr (L _ _ p'))) (L _ _ field)) <- unparen e
        , p' == p
        , Just st <- structPtr 10 pTy
        , Just fTy <- Map.lookup st structFields >>= Map.lookup field
        , Just protoRet <- Map.lookup name protoReturns
        , protoRet == stripOuterConst (normType 10 fTy) = Just field
    candidate _ _ _ = Nothing
    defn scope proto@(Fix (FunctionPrototype _ _ params)) body =
        Fix (FunctionDefn scope proto (rewrite (paramNames params) body))
    defn scope proto body = Fix (FunctionDefn scope proto body)
    rewrite sh (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (snd (mapAccumL stepStmt sh stmts)))
        ForStmt init' cond step body ->
            let (sh', init'') = stepStmt sh init'
            in Fix (ForStmt init'' (rewrite sh' cond) (rewrite sh' step) (rewrite sh' body))
        FunctionCall callee [arg] ->
            let arg' = rewrite sh arg
            in case unFix callee of
                VarExpr (L pos _ f)
                    | Set.notMember f sh, Just field <- Map.lookup f getters, plain arg' ->
                        Fix (PointerAccess arg' (L pos C.IdVar field))
                _ -> Fix (FunctionCall (rewrite sh callee) [arg'])
        _ -> Fix (fmap (rewrite sh) node)
    stepStmt sh s = case unFix s of
        VarDeclStmt d mInit ->
            let s' = Fix (VarDeclStmt d (rewrite sh <$> mInit))
            in (maybe sh (`Set.insert` sh) (declName s), s')
        VLA ty l sz ->
            let s' = Fix (VLA ty l (rewrite sh sz))
            in (maybe sh (`Set.insert` sh) (declName s), s')
        _ -> (sh, rewrite sh s)
    plain (Fix e) = case e of
        VarExpr{}         -> True
        ParenExpr x       -> plain x
        PointerAccess x _ -> plain x
        MemberAccess x _  -> plain x
        _                 -> False

-- | Hoist a function call out of an @if@ comparison into a @const@ local
-- variable so analyses treat the result like a normal variable: @if (i >=
-- size(x))@ becomes @const uint32_t s = size(x); if (i >= s)@ (named from the
-- printed call text).
--
-- Apply this pass when the callee has an unambiguous declared non-void return
-- type, is not shadowed by a parameter or local, has pure arguments, and is
-- compared against a pure expression containing a variable that cannot be
-- mutated by the call (either the other operand reads only non-addressed
-- locals/parameters, or the callee is transitively read-only).
nameConditionCalls :: [(FilePath, [Node])] -> [(FilePath, [Node])]
nameConditionCalls files = [ (path, map (mapFunctionDefns defn) nodes) | (path, nodes) <- files ]
  where
    allNodes = [ n | (_, nodes) <- files, n <- concatMap subnodes nodes ]
    returns :: Map Text Node
    returns = Map.filter (not . isVoid) (mergedReturns C.removeSloc allNodes)
    -- Greatest fixed point of defined functions that perform no writes outside
    -- their own parameters/locals and make no indirect, shadowed, or
    -- non-read-only calls.
    defnList =
        [ (name, params, body)
        | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ name) params)) body) <- allNodes
        ]
    defnsByName = Map.fromListWith (++) [ (name, [(params, body)]) | (name, params, body) <- defnList ]
    localInfo = Map.map (map inspect) defnsByName
    inspect (params, body) = (noHeapWrite, noIndirectCall, directCalls)
      where
        owned = paramNames params <> Set.fromList [ v | n <- subnodes body, Just v <- [declName n] ]
        nodes = subnodes body
        noHeapWrite = null
            [ ()
            | Fix n <- nodes
            , case n of
                AssignExpr lhs _ _ -> case unparen lhs of
                    Fix (VarExpr (L _ _ v)) -> Set.notMember v owned
                    _                       -> True
                UnaryExpr o x | o `elem` [C.UopIncr, C.UopDecr] -> case unparen x of
                    Fix (VarExpr (L _ _ v)) -> Set.notMember v owned
                    _                       -> True
                _ -> False
            ]
        noIndirectCall = null
            [ ()
            | Fix (FunctionCall callee _) <- nodes
            , case unFix callee of
                VarExpr (L _ _ g) -> Set.member g owned
                _                 -> True
            ]
        directCalls = [ g | Fix (FunctionCall (Fix (VarExpr (L _ _ g))) _) <- nodes ]
    readOnlyFns = gfp (Map.keysSet (Map.filter (all (\(w, i, _) -> w && i)) localInfo))
    gfp cur =
        let next = Set.filter (\f -> all (\(_, _, cs) -> all (`Set.member` cur) cs) (Map.findWithDefault [] f localInfo)) cur
        in if next == cur then cur else gfp next
    defn scope proto@(Fix (FunctionPrototype _ _ params)) body =
        Fix (FunctionDefn scope proto (stmt locals addressed (paramNames params) body))
      where
        locals = paramNames params <> Set.fromList [ v | n <- subnodes body, Just v <- [declName n] ]
        addressed = Set.fromList
            [ v | Fix (UnaryExpr C.UopAddress x) <- subnodes body, Fix (VarExpr (L _ _ v)) <- [unparen x] ]
    defn scope proto body = Fix (FunctionDefn scope proto body)
    stmt locals addressed sh (Fix node) = case node of
        CompoundStmt stmts -> Fix (CompoundStmt (snd (mapAccumL stepStmt sh stmts)))
        ForStmt init' cond step body ->
            let (sh', init'') = stepStmt sh init'
            in Fix (ForStmt init'' cond step (stmt locals addressed sh' body))
        IfStmt c t e
            | Just (call, ret, c') <- named locals addressed sh c ->
                let name = showNodePlain call
                    l = case call of
                        Fix (FunctionCall (Fix (VarExpr (L pos _ _))) _) -> L pos C.IdVar name
                        _                                                -> L (C.AlexPn 0 0 0) C.IdVar name
                    decl = Fix (VarDeclStmt (Fix (VarDecl (Fix (TyConst ret)) l [])) (Just call))
                in Fix (CompoundStmt [decl, Fix (IfStmt (c' (Fix (VarExpr l))) (stmt locals addressed sh t) (stmt locals addressed sh <$> e))])
        _ -> Fix (fmap (stmt locals addressed sh) node)
      where
        stepStmt cur s =
            let s' = stmt locals addressed cur s
            in (maybe cur (`Set.insert` cur) (declName s), s')
    named locals addressed sh (Fix c) = case c of
        ParenExpr x -> fmap (\(call, ret, k) -> (call, ret, Fix . ParenExpr . k)) (named locals addressed sh x)
        BinaryExpr a op b | op `elem` comparisons -> case (callOf sh a, callOf sh b) of
            (Just (f, ret), Nothing) | canHoist f b -> Just (a, ret, \v -> Fix (BinaryExpr v op b))
            (Nothing, Just (f, ret)) | canHoist f a -> Just (b, ret, \v -> Fix (BinaryExpr a op v))
            _                                       -> Nothing
        _ -> Nothing
      where
        canHoist f other = pure' other && variable other && (isLocalOnly locals addressed other || Set.member f readOnlyFns)
    comparisons = [C.BopEq, C.BopNe, C.BopLt, C.BopLe, C.BopGt, C.BopGe]
    callOf sh (Fix e) = case e of
        FunctionCall (Fix (VarExpr (L _ _ f))) args
            | Set.notMember f sh, all pure' args -> fmap (\ret -> (f, ret)) (Map.lookup f returns)
        _ -> Nothing
    isLocalOnly locals addressed (Fix e) = case e of
        VarExpr (L _ _ v) -> Set.member v locals && Set.notMember v addressed
        LiteralExpr{}     -> True
        SizeofExpr{}      -> True
        SizeofType{}      -> True
        ParenExpr x       -> isLocalOnly locals addressed x
        CastExpr _ x      -> isLocalOnly locals addressed x
        MemberAccess x _  -> isLocalOnly locals addressed x
        UnaryExpr o x     -> o `notElem` [C.UopDeref, C.UopIncr, C.UopDecr] && isLocalOnly locals addressed x
        BinaryExpr x _ y  -> isLocalOnly locals addressed x && isLocalOnly locals addressed y
        _                 -> False
    variable (Fix e) = case e of
        VarExpr{} -> True
        _         -> any variable e
    pure' (Fix e) = case e of
        VarExpr{}         -> True
        LiteralExpr{}     -> True
        SizeofExpr{}      -> True
        SizeofType{}      -> True
        ParenExpr x       -> pure' x
        CastExpr _ x      -> pure' x
        PointerAccess x _ -> pure' x
        MemberAccess x _  -> pure' x
        ArrayAccess x i   -> pure' x && pure' i
        UnaryExpr o x     -> o `notElem` [C.UopIncr, C.UopDecr] && pure' x
        BinaryExpr x _ y  -> pure' x && pure' y
        _                 -> False
    isVoid (Fix t) = case t of
        TyStd (L _ _ "void") -> True
        TyConst x            -> isVoid x
        _                    -> False

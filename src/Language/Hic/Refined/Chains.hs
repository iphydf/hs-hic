{-# LANGUAGE BangPatterns      #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Singly linked lists and queues, in any shape of code.
--
-- A list is a chain of nodes that ends in null. A holder struct has a pointer to
-- the first node, and maybe one to the last node. We check that every function
-- keeps these rules:
--
-- * Exactly one link points to each node of a list.
--
-- * No link points to a freed node.
--
-- * The pointer to the last node points to it, or is null if the list is empty.
--
-- A function may break them for a while, but not when it returns or calls a
-- function that looks at a list.
--
-- We walk through each function with a small drawing of the memory ('State'). It
-- has the nodes that the function has pointers to, and the parts of the list
-- between them that we don't know. When the function reads a link that we don't
-- know, we continue with one drawing for each answer. We leave out nodes that
-- nothing in the function points to, so there are only few drawings.
module Language.Hic.Refined.Chains
    ( Chain (..)
    , Broken (..)
    , Program (..)
    , chains
    , isLink
    ) where

import           Control.Monad                           (ap, liftM, unless,
                                                          when)
import           Control.Parallel.Strategies             (parMap, rseq)
import           Data.Fix                                (Fix (..), unFix)
import           Data.Foldable                           (for_, toList,
                                                          traverse_)
import qualified Data.List                               as List
import           Data.Map.Strict                         (Map)
import qualified Data.Map.Strict                         as Map
import           Data.Maybe                              (fromMaybe, isJust,
                                                          listToMaybe)
import           Data.Set                                (Set)
import qualified Data.Set                                as Set
import           Data.Text                               (Text)
import           Language.Cimple                         (Lexeme (..),
                                                          NodeF (..))
import qualified Language.Cimple                         as C
import           Language.Hic.Core.CFG                   (CFG, CFGNode (..))
import           Language.Hic.Core.Errors                (ListBreak (..))
import           Language.Hic.Refined.BufferSize.Env     (CType (..), Env (..),
                                                          addressedRoot,
                                                          isFreshAlloc,
                                                          isNullptr,
                                                          resolveType, stripped,
                                                          structsAround,
                                                          subnodes, typeOfExpr)
import           Language.Hic.Refined.BufferSize.Paths   (Path (..), Step (..),
                                                          pathName, pathVars,
                                                          readPathOf)
import qualified Language.Hic.Refined.Inference.Platform as Platform
import           Language.Hic.Refined.Linked             (onlyMoved, wipesNode)
import           Language.Hic.Refined.SameObjects        (Fn (..), Stores (..),
                                                          buildFnCFG, fieldOf,
                                                          structName, zeroIn)

type Node = C.Node (Lexeme Text)

-- | A field of a struct: @(struct, field)@.
type Field = (Text, Text)

-- | A kind of list. We report the functions that break its rules ('chBreaks'), and
-- expect the rules to hold everywhere else.
data Chain = Chain
    { chNode   :: Text
      -- ^ The struct of the nodes.
    , chNext   :: Text
      -- ^ The field with the next node.
    , chFirsts :: Set Field
      -- ^ Fields with the first node of a list, or arrays of them.
    , chLasts  :: Map Field Field
      -- ^ Fields with the last node, and the field with the first node beside it.
    , chData   :: Set Text
      -- ^ Pointers in a node to memory that only this node has. They never point
      -- to freed memory while the node is in a list.
    , chProved :: Set Text
      -- ^ Functions that keep the rules and don't use a node after it was freed.
    , chBreaks :: [(Text, Broken)]
      -- ^ What breaks the rules, with the name of the function.
    }
    deriving (Show, Eq)

-- | A link that isn't in order when a function returns or calls another one.
data Broken = Broken
    { brWhat :: Text
    , brHow  :: ListBreak
    }
    deriving (Show, Eq, Ord)

-- | What we need to know about the whole program.
data Program = Program
    { pgEnv      :: Env
    , pgFns      :: [Fn]
    , pgStores   :: Stores
    , pgReleases :: Map Text CType -> Node -> Int -> Bool
      -- ^ Check whether a call frees an argument and does nothing else.
    , pgTargets  :: Fn -> Node -> ([Text], Bool)
      -- ^ The functions that a call through a pointer may reach, and whether it
      -- may reach a function outside the program.
    , pgExpand   :: Text -> [Node] -> Maybe Node
      -- ^ What a call of a macro stands for.
    , pgMoves    :: Fn -> (Text -> Bool) -> Node -> Path -> Bool
      -- ^ Check whether a call or a store may change a pointer or an index on a
      -- path. We also say which variables have other names.
    , pgOnce     :: Set Field
      -- ^ Pointer fields to memory that nothing else points to.
    }

-- | Check whether a field links the nodes of a list, or its ends.
isLink :: Chain -> Field -> Bool
isLink ch field = field == (chNode ch, chNext ch) || Set.member field (chFirsts ch) || Map.member field (chLasts ch)

-- | Find the lists in the program. A pointer to the same struct could also be
-- something else, like the parent in a tree. So if a function breaks the rules, we
-- only take it for a list if another one keeps them where it links two nodes, and
-- if we know which field has the first node.
--
-- The second result has the fields with the last and the first node of a queue that
-- some function adds nodes to, if we can't check what others do with it.
chains :: Program -> ([Chain], [(Field, Field)])
chains pg0 = (concatMap fst found, concatMap snd found)
  where
    pg = pg0 { pgReleases = releasesArg pg0 fnNodes }
    fnNodes = [ (fn, nodesIn pg0 (fnBody fn)) | fn <- pgFns pg0 ]
    found = parMap rseq (\(node, next, ends, once, possible) ->
        let tried = [ (lasts, verified pg fnNodes (candidate node next ends once lasts)) | lasts <- lastsAmong ends ]
            !res = case List.sortOn (length . List.nub . map fst . chBreaks) [ ch | possible, (_, (Just ch, _)) <- tried ] of
                ch : _ -> ([ch], [])
                []     -> ([], concat (take 1 [ Map.toList lasts | (lasts, (_, True)) <- tried, not (Map.null lasts) ]))
        in length (fst res) `seq` length (snd res) `seq` res) candidates
    candidate node next ends once lasts = Chain node next (Set.fromList (map fst ends) `Set.difference` Map.keysSet lasts) lasts once Set.empty []
    candidates =
        [ (node, next, ends, once, possible)
        | (node, fields) <- Map.toList (envStructs env)
        , [next] <- [[ f | (f, t) <- Map.toList fields, pointerTo node t, null (ctDims (resolveType env t)) ]]
        , any (freesNode node) fnNodes
        , let ends = [ ((st, f), null (ctDims (resolveType env t))) | (st, fs) <- Map.toList (envStructs env), st /= node, (f, t) <- Map.toList fs, pointerTo node t ]
              links = (node, next) : map fst ends
              once = Set.fromList [ f | (st, f) <- Set.toList (pgOnce pg), st == node, f /= next ]
              -- Nothing changes a link in a way that we don't see in 'checked'.
              possible = and
                [ null [ () | t <- concatMap Map.elems (Map.elems (envStructs env)) ++ Map.elems (envGlobals env), pointsAtLinks node t ]
                , null [ () | t <- Map.elems (envGlobals env), pointerTo node t ]
                , Set.disjoint (stCopied stores) (structsAround env (Set.singleton node))
                , all (onlyMoved env (pgFns pg) stores) (Set.intersection (stCopied stores) (structsAround env (Set.fromList (map (fst . fst) ends))))
                , all (`Map.notMember` stInitialised stores) links
                , not (any (wipesNode env stores node) (pgFns pg))
                ]
        ]
    env = pgEnv pg
    stores = pgStores pg
    pointerTo node t = let t' = resolveType env t in ctPointers t' == 1 && ctName t' == node
    pointsAtLinks node t = let t' = resolveType env t in ctPointers t' > 1 && ctName t' == node
    freesNode node (fn, ns) = or
        [ pgReleases pg (fnTypes fn) f k && maybe False (pointerTo node) (typeOfExpr env (fnTypes fn) (stripped arg))
        | Fix (FunctionCall f args) <- ns, (k, arg) <- zip [0 ..] args ]

-- | The nodes in some code and in the macros that it uses.
nodesIn :: Program -> Node -> [Node]
nodesIn pg = go Set.empty
  where
    go active code = concat [ n : maybe [] (\(name, body) -> if Set.member name active then [] else go (Set.insert name active) body) (macroCall pg n) | n <- subnodes code ]

-- | The name and the expanded code of a macro call.
macroCall :: Program -> Node -> Maybe (Text, Node)
macroCall pg = \case
    Fix (FunctionCall (Fix (LiteralExpr C.ConstId (L _ _ name))) args) -> (,) name <$> pgExpand pg name args
    _ -> Nothing

-- | Check whether a call frees an argument. 'pgReleases' is also true for a
-- function that has a parameter and doesn't use it.
releasesArg :: Program -> [(Fn, [Node])] -> Map Text CType -> Node -> Int -> Bool
releasesArg pg fnNodes = given (go Map.empty)
  where
    defined = Set.fromList (map (fnName . fst) fnNodes)
    given known types f k = pgReleases pg types f k && case f of
        Fix (VarExpr (L _ _ g)) | Map.notMember g types, Set.member g defined -> maybe False (Set.member k) (Map.lookup g known)
        _ -> True
    go known
        | known' == known = known
        | otherwise       = go known'
      where
        known' = Map.fromListWith (<>)
            [ (fnName fn, Set.singleton i)
            | (fn, ns) <- fnNodes
            , Fix (FunctionCall f args) <- ns
            , (k, arg) <- zip [0 ..] args
            , Fix (VarExpr (L _ _ v)) <- [stripped arg]
            , Just i <- [List.elemIndex v (fnParams fn)]
            , given known (fnTypes fn) f k
            ]

-- | The ways to choose fields with the last node. A struct has one only if it has
-- exactly two pointers to nodes.
lastsAmong :: [(Field, Bool)] -> [Map Field Field]
lastsAmong ends = map Map.unions . traverse options $ Map.elems (Map.fromListWith (++) [ (st, [end]) | end@((st, _), _) <- ends ])
  where
    options = \case
        [(a, True), (b, True)] -> [Map.singleton a b, Map.singleton b a, Map.empty]
        _                      -> [Map.empty]

-- | What the callers of a function need to know.
data Summary = Summary
    { suFrees :: Set Int
      -- ^ Parameters with a node that the function frees.
    , suGives :: Gives
    }
    deriving (Eq)

-- | The nodes that a function returns.
data Gives
    = Kept
      -- ^ Some may be in a list.
    | Alone
      -- ^ None is in a list. Its next node may be in one.
    | Ended
      -- ^ None is in a list or has a next node.
    deriving (Eq, Ord)

-- | Check a possible list with all functions. We start with what each function
-- could at best return, and take back what isn't true until nothing changes. We
-- also get whether some function links two nodes and keeps the rules.
verified :: Program -> [(Fn, [Node])] -> Chain -> (Maybe Chain, Bool)
verified pg fnNodes ch = go initKnown
  where
    reach = reaches pg fnNodes ch
    isConcerned (fn, ns) = any (concerns (contextOf pg ch fn reach Map.empty)) ns
    (concernedFns, otherFns) = List.partition isConcerned fnNodes
    fns = [ (fn, buildFnCFG fn) | (fn, _) <- concernedFns ]
    otherNames = Set.fromList (map (fnName . fst) otherFns)
    initKnown = Map.fromListWith both
        ([ (fnName fn, Summary Set.empty Ended) | (fn, _) <- concernedFns ]
         ++ [ (fnName fn, Summary Set.empty Kept) | (fn, _) <- otherFns ])
    go known
        | known' /= known = go known'
        | not (any (fdLost . snd) found), null breaks || oneFirst && linked = (Just proved, linked)
        | otherwise = (Nothing, linked)
      where
        proved = ch
            { chData = chData ch `Set.difference` foldMap (fdLeft . snd) found
            , chProved = (otherNames <> Set.fromList (map fst found)) `Set.difference` Set.fromList [ name | (name, fd) <- found, fdMisused fd || not (Set.null (fdBreaks fd)) ]
            , chBreaks = breaks
            }
        linked = or [ fdLinks fd && not (fdLost fd) && Set.null (fdBreaks fd) | (_, fd) <- found ]
        found = parMap rseq (\(fn, cfg) -> let !fd = checked (contextOf pg ch fn reach known) cfg in (fnName fn, fd)) fns
        breaks = [ (name, br) | (name, fd) <- found, br <- Set.toList (fdBreaks fd) ]
        oneFirst = Set.size (Set.map fst (chFirsts ch)) == Set.size (chFirsts ch)
        -- A name may have a definition for each platform.
        known' = Map.unionWith both (Map.fromListWith both
            [ (fnName fn, Summary (Set.fromList [ k | (k, p) <- zip [0 ..] (fnParams fn), Set.member p (fdFrees fd) ]) (min (fdGives fd) (maybe Ended suGives (Map.lookup (fnName fn) known))))
            | ((fn, _), (_, fd)) <- zip fns found ])
            (Map.fromList [ (name, Summary Set.empty Kept) | name <- Set.toList otherNames ])
    both (Summary f g) (Summary f' g') = Summary (f <> f') (min g g')

-- | Which functions may look at a list or change it, and which may free a node,
-- also through other functions.
data Reach = Reach
    { rcTouches :: Set Text
    , rcFrees   :: Set Text
    }

reaches :: Program -> [(Fn, [Node])] -> Chain -> Reach
reaches pg fnNodes ch = Reach (upwards touching) (upwards freeing)
  where
    env = pgEnv pg
    touching = [ fnName fn | (fn, ns) <- fnNodes, any (maybe False (isLink ch) . fieldOf env (fnTypes fn)) ns ] ++ freeing
    freeing = outside :
        [ fnName fn
        | (fn, ns) <- fnNodes, Fix (FunctionCall f args) <- ns, (k, arg) <- zip [0 ..] args
        , pgReleases pg (fnTypes fn) f k, isNode env ch (fnTypes fn) arg ]
    calls = Map.fromListWith (<>)
        [ (g, Set.singleton (fnName fn)) | (fn, ns) <- fnNodes, Fix (FunctionCall f args) <- ns, g <- calleesOf pg fn f args ]
    upwards = go Set.empty
    go seen = \case
        []                         -> seen
        g : rest | Set.member g seen -> go seen rest
                 | otherwise         -> go (Set.insert g seen) (Set.toList (Map.findWithDefault Set.empty g calls) ++ rest)

-- | The name that we use for functions outside the program.
outside :: Text
outside = "*"

-- | The functions that a call may reach. We leave out calls that only allocate
-- memory, and calls that free memory with a function outside the program.
calleesOf :: Program -> Fn -> Node -> [Node] -> [Text]
calleesOf pg fn f args
    | isFreshAlloc (pgEnv pg) (Fix (FunctionCall f args)) = []
    | otherwise = case f of
        Fix (VarExpr (L _ _ g)) | Map.notMember g (fnTypes fn) -> [g]
        Fix (LiteralExpr C.ConstId _) -> concat [ calleesOf pg fn g as | Just (_, body) <- [macroCall pg (Fix (FunctionCall f args))], Fix (FunctionCall g as) <- nodesIn pg body, not (isMacro g) ]
        _ | or [ pgReleases pg (fnTypes fn) f k | k <- [0 .. length args - 1] ] -> []
          | otherwise -> let (gs, client) = pgTargets pg fn f in gs ++ [ outside | client ]

isMacro :: Node -> Bool
isMacro = \case
    Fix (LiteralExpr C.ConstId _) -> True
    _                             -> False

isNode :: Env -> Chain -> Map Text CType -> Node -> Bool
isNode env ch types e = case typeOfExpr env types (stripped e) of
    Just t -> ctPointers t == 1 && null (ctDims t) && ctName t == chNode ch
    _      -> False

-- * The drawing

-- | A pointer to a node or to a link.
data Val
    = Null
    | At Int
      -- ^ A node of the drawing.
    | Given Text
      -- ^ The node that the caller gave us in a parameter.
    | Shared
      -- ^ Some node that isn't freed. It may be in a list.
    | Freed
      -- ^ It may point to a freed node, or was never set.
    | FirstLink
      -- ^ The place with the first node of the open list.
    | NextLink Int
      -- ^ The place with the next node of a node.
    | Other
    deriving (Show, Eq, Ord)

-- | What a link has.
data Cell
    = Holds Val
    | Until Bool Int
      -- ^ Nodes that we don't know, and then this one. 'True' if there is at least one
      -- before it.
    | Rest Bool
      -- ^ Any number of nodes that we don't know, and then null. 'True' if the
      -- holder points to the last of them.
    deriving (Show, Eq, Ord)

data Last
    = Is Val
    | Ends
      -- ^ The last node of the 'Rest' that has the mark, or the node with that link if
      -- the 'Rest' is empty.
    deriving (Show, Eq, Ord)

-- | The list that the function looks at. All others are in order.
data Open = Open
    { opPath  :: Path
      -- ^ The way to the pointer with the first node.
    , opField :: Field
    , opFirst :: Cell
    , opLast  :: Maybe Last
    }
    deriving (Show, Eq, Ord)

data State = State
    { stVars   :: Map Text Val
    , stNodes  :: Map Int Cell
      -- ^ What the link of each node has.
    , stShared :: Set Int
      -- ^ Nodes of lists that we closed in this statement.
    , stGone   :: Set (Val, Text)
      -- ^ Freed fields of nodes.
    , stOpen   :: Maybe Open
    , stOwes   :: Map (Path, Field) Owed
      -- ^ Lists that aren't in order, by their struct and the field with the first
      -- node. The function has to free the struct before it returns.
    }
    deriving (Show, Eq, Ord)

data Owed = Owed
    { owIndex  :: Maybe Text
      -- ^ If only elements before an index aren't in order, the variable with the
      -- index.
    , owBroken :: Broken
    }
    deriving (Show, Eq, Ord)

-- | What we learn from walking through a function.
data Found = Found
    { fdBreaks  :: Set Broken
    , fdLost    :: Bool
      -- ^ It does something that we can't follow, so it may do anything to a list.
    , fdLinks   :: Bool
      -- ^ It links two nodes.
    , fdMisused :: Bool
      -- ^ It may use a freed node.
    , fdLeft    :: Set Text
      -- ^ Fields of nodes that it may leave pointing to freed memory.
    , fdFrees   :: Set Text
    , fdGives   :: Gives
    }

instance Semigroup Found where
    Found b n k m l f g <> Found b' n' k' m' l' f' g' = Found (b <> b') (n || n') (k || k') (m || m') (l <> l') (f <> f') (min g g')

instance Monoid Found where
    mempty = Found Set.empty False False False Set.empty Set.empty Ended

-- | Walk with one drawing and get one for each way to go on.
newtype Walk a = Walk { walkFrom :: State -> (Found, [(a, State)]) }

instance Functor Walk where
    fmap = liftM

instance Applicative Walk where
    pure x = Walk $ \st -> (mempty, [(x, st)])
    (<*>) = ap

instance Monad Walk where
    Walk m >>= k = Walk $ \st ->
        let (found, ways) = m st
            next = [ walkFrom (k x) st' | (x, st') <- ways ]
        in (found <> foldMap fst next, concatMap snd next)

-- | Go on in two ways.
orElse :: Walk a -> Walk a -> Walk a
orElse (Walk a) (Walk b) = Walk $ \st -> a st <> b st

-- | This can't happen.
never :: Walk a
never = Walk (const (mempty, []))

tell :: Found -> Walk ()
tell found = Walk $ \st -> (found, [((), st)])

broken :: Broken -> Walk ()
broken br = tell mempty { fdBreaks = Set.singleton br }

lost, misused :: Walk ()
lost = tell mempty { fdLost = True }
misused = tell mempty { fdMisused = True }

get :: Walk State
get = Walk $ \st -> (mempty, [(st, st)])

modify :: (State -> State) -> Walk ()
modify f = Walk $ \st -> (mempty, [((), f st)])

-- | Change every pointer in the drawing.
mapVals :: (Val -> Val) -> State -> State
mapVals f st = st
    { stVars = Map.map f (stVars st)
    , stNodes = Map.map cell (stNodes st)
    , stGone = Set.map (\(v, g) -> (f v, g)) (stGone st)
    , stOpen = (\o -> o { opFirst = cell (opFirst o), opLast = lastOf <$> opLast o }) <$> stOpen st
    }
  where
    cell = \case
        Holds v -> Holds (f v)
        Until some i | At j <- f (At i) -> Until some j
                     | otherwise        -> Holds (f (At i))
        c -> c
    lastOf = \case
        Is v -> Is (f v)
        Ends -> Ends

-- * Links

-- | A link: the one to the first node, or the one in a node.
data Link
    = First
    | Next Int

cellOf :: Link -> State -> Maybe Cell
cellOf link st = case link of
    First  -> opFirst <$> stOpen st
    Next i -> Map.lookup i (stNodes st)

setCell :: Link -> Cell -> Walk ()
setCell link c = modify (withCell link c)

withCell :: Link -> Cell -> State -> State
withCell link c st = case link of
    First  -> st { stOpen = (\o -> o { opFirst = c }) <$> stOpen st }
    Next i -> st { stNodes = Map.insert i c (stNodes st) }

setLast :: Last -> Walk ()
setLast l = modify $ \st -> st { stOpen = (\o -> o { opLast = l <$ opLast o }) <$> stOpen st }

newNode :: Cell -> Walk Int
newNode c = do
    st <- get
    let i = maybe 0 ((+ 1) . fst) (Map.lookupMax (stNodes st)) `max` maybe 0 (+ 1) (Set.lookupMax (stShared st))
    i <$ modify (\st' -> st' { stNodes = Map.insert i c (stNodes st') })

-- | The node with the link.
ownerOf :: Link -> Val
ownerOf = \case
    First  -> Null
    Next i -> At i

readLink :: Link -> Walk Val
readLink link = maybe (pure Shared) go . cellOf link =<< get
  where
    go = \case
        Holds v -> pure v
        Until False i -> found i `orElse` between i
        Until True i -> between i
        Rest m  -> end m `orElse` (found =<< newNode (Rest m))
    found i = At i <$ setCell link (Holds (At i))
    between i = found =<< newNode (Until False i)
    end m = do
        setCell link (Holds Null)
        when m (setLast (Is (ownerOf link)))
        pure Null

readLast :: Walk Val
readLast = do
    st <- get
    case stOpen st >>= opLast of
        Just (Is v) -> pure v
        Just Ends | link : _ <- [ l | l <- First : map Next (Map.keys (stNodes st)), cellOf l st == Just (Rest True) ] ->
            (do setCell link (Holds Null)
                setLast (Is (ownerOf link))
                pure (ownerOf link))
            `orElse`
            (do i <- newNode (Holds Null)
                setCell link (Until False i)
                setLast (Is (At i))
                pure (At i))
        _ -> pure Shared

-- | Store a pointer in a link. If we lose the rest of the list that way, we don't
-- know the last node any more.
writeLink :: Link -> Val -> Walk ()
writeLink link v = do
    v' <- current v
    setCell link (Holds v')
    modify forgetEnd

forgetEnd :: State -> State
forgetEnd st = case stOpen st of
    Just o | opLast o == Just Ends, Rest True `notElem` (opFirst o : Map.elems (stNodes st)) -> st { stOpen = Just o { opLast = Just (Is Shared) } }
    _ -> st

-- | What a pointer that we read before in this statement is now.
current :: Val -> Walk Val
current v = now <$> get
  where
    now st = case v of
        At i | Map.member i (stNodes st)  -> v
             | Set.member i (stShared st) -> Shared
             | otherwise                  -> Freed
        _ -> v

-- | Look at the list at this path.
openList :: Cx -> Field -> Path -> Walk ()
openList cx first path = do
    st <- get
    unless (fmap opPath (stOpen st) == Just path) $ do
        closeList cx
        owes <- stOwes <$> get
        -- Another path may lead to the same struct, unless only we have it.
        let own (Path v steps) = null steps && not (cxShared cx v)
            inOrder (holder, field) owed
                | field /= first          = True
                | holder == holderOf path = maybe False (\i -> Index i True `elem` pathSteps path) (owIndex owed)
                | otherwise               = own holder || own (holderOf path)
        for_ (Map.toList owes) $ \(list, owed) -> unless (inOrder list owed) (broken (owBroken owed))
        let hasLast = first `elem` Map.elems (chLasts (cxChain cx))
        modify $ \st' -> st' { stOpen = Just (Open path first (Rest hasLast) (if hasLast then Just Ends else Nothing)) }

-- | The way to the struct that has a path.
holderOf :: Path -> Path
holderOf (Path root steps) = Path root (reverse (dropWhile (/= Deref) (reverse steps)))

-- | We don't look at the open list any more. It has to be in order now, or the
-- function has to free the struct that has it.
closeList :: Cx -> Walk ()
closeList cx = do
    st <- get
    for_ (stOpen st) $ \o -> do
        let (inside, end) = chainFrom st (opFirst o)
        for_ (wrong st o end) $ \br -> modify $ \st' -> st' { stOwes = Map.insertWith worse (holderOf (opPath o), opField o) (Owed (indexOf (opPath o)) br) (stOwes st') }
        for_ (stGone st) $ \(v, g) -> when (v `elem` map At inside) (left g)
        dropList inside
  where
    ch = cxChain cx
    -- The link that isn't in order, if there is one.
    wrong st o end = case end of
        (link, Just how) -> Just (Broken (nameOf o link) how)
        (link, Nothing)  -> case opLast o of
            Just (Is v) | cellOf link st { stOpen = Just o } /= Just (Holds Null) || v /= ownerOf link -> Just (Broken (lastName o) (if v == Freed then LinksFreed else NotTheLast))
            _ -> Nothing
    nameOf o = \case
        First  -> pathName (opPath o)
        Next _ -> pathName (opPath o) <> "->..->" <> chNext ch
    lastName o = mconcat (take 1 [ pathName (beside (st, f) (opPath o)) | ((st, f), (_, first)) <- Map.toList (chLasts ch), Field first `elem` take 1 (reverse (pathSteps (opPath o))) ])
    indexOf (Path _ steps) = listToMaybe [ i | Index i True <- steps, not (cxShared cx i) ]
    worse a b = if a == b then a else a { owIndex = Nothing }

left :: Text -> Walk ()
left g = tell mempty { fdLeft = Set.singleton g }

-- | The nodes on the way from a link, and the last link. If that one isn't in
-- order, we have what's wrong with it.
chainFrom :: State -> Cell -> ([Int], (Link, Maybe ListBreak))
chainFrom st = go [] First
  where
    go seen link = \case
        Holds (At i) -> next i
        Until _ i    -> next i
        Holds Null   -> (seen, (link, Nothing))
        Rest _       -> (seen, (link, Nothing))
        Holds Freed  -> (seen, (link, Just LinksFreed))
        Holds _      -> (seen, (link, Just LinksTwice))
      where
        next i = case Map.lookup i (stNodes st) of
            Just c | i `notElem` seen -> go (i : seen) (Next i) c
            _                         -> (seen, (link, Just LinksTwice))

-- | Forget the open list. The nodes in it are still there.
dropList :: [Int] -> Walk ()
dropList inside = modify $ \st -> mapVals shared st
    { stNodes = Map.withoutKeys (stNodes st) nodes
    , stShared = stShared st <> nodes
    , stGone = Set.filter (\(v, _) -> v `notElem` map At inside) (stGone st)
    , stOpen = Nothing
    }
  where
    nodes = Set.fromList inside
    shared = \case
        At i | Set.member i nodes -> Shared
        NextLink i | Set.member i nodes -> Other
        FirstLink -> Other
        v -> v

-- | The nodes that we don't know may be freed now.
loseShared :: Walk ()
loseShared = modify $ \st -> (mapVals gone st) { stShared = Set.empty }
  where
    gone = \case
        Shared  -> Freed
        Given _ -> Freed
        v       -> v

-- | Free a node.
freeNode :: Val -> Walk ()
freeNode v0 = current v0 >>= \case
    Null    -> pure ()
    Freed   -> misused
    Given p -> tell mempty { fdFrees = Set.singleton p } >> modify (forgetGone (Given p)) >> loseShared
    At i    -> do
        modify $ \st -> forgetEnd (mapVals (gone i) (forgetGone (At i) st { stNodes = Map.delete i (stNodes st) }))
        loseShared
    _       -> lost
  where
    forgetGone v st = st { stGone = Set.filter ((/= v) . fst) (stGone st) }
    gone i = \case
        At j | j == i -> Freed
        NextLink j | j == i -> Freed
        v -> v

-- * Walking through a function

-- | What we need to know to walk through a function.
data Cx = Cx
    { cxProgram :: Program
    , cxChain   :: Chain
    , cxFn      :: Fn
    , cxReach   :: Reach
    , cxShared  :: Text -> Bool
      -- ^ Whether something other than the function itself may change a variable.
    , cxKnown   :: Map Text Summary
    }

contextOf :: Program -> Chain -> Fn -> Reach -> Map Text Summary -> Cx
contextOf pg ch fn reach = Cx pg ch fn reach (`Set.member` shared)
  where
    shared = Map.keysSet (envGlobals (pgEnv pg)) `Set.difference` Map.keysSet (fnTypes fn)
        <> Set.fromList [ v | v <- fnParams fn, maybe False (not . null . ctDims . resolveType (pgEnv pg)) (Map.lookup v (fnTypes fn)) ]
        <> Set.fromList [ v | Fix (UnaryExpr C.UopAddress x) <- subnodes (fnBody fn), Just v <- [addressedRoot isPointer x] ]
    isPointer v = maybe True (\t -> let t' = resolveType (pgEnv pg) t in ctPointers t' > 0 && null (ctDims t')) (Map.lookup v (fnTypes fn))

-- | The most drawings that we look at for one place in a function.
mostStates :: Int
mostStates = 200

checked :: Cx -> CFG Text -> Found
checked cx cfg
    | Map.null cfg = mempty { fdLost = concerned }
    | not concerned = mempty { fdGives = Kept }
    | otherwise = go Map.empty [(0, Set.singleton start)]
  where
    fn = cxFn cx
    env = pgEnv (cxProgram cx)
    concerned = any (concerns cx) (nodesIn (cxProgram cx) (fnBody fn))
    start = State (Map.fromList [ (p, Given p) | p <- fnParams fn, isNode env (cxChain cx) (fnTypes fn) (var p) ]) Map.empty Set.empty Set.empty Nothing Map.empty
    var p = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar p))
    go _ [] = mempty
    go seen ((n, sts) : rest)
        | Set.null new = go seen rest
        | Set.size (sts <> old) > mostStates = mempty { fdLost = True }
        | otherwise =
            let (found, ways) = foldMap (walkFrom (block n)) new
                out = Set.fromList (map snd ways)
            in found <> go (Map.insert n (sts <> old) seen) ([ (s, out) | s <- succsOf n ] ++ rest)
      where
        old = Map.findWithDefault Set.empty n seen
        new = sts `Set.difference` old
    succsOf n = maybe [] cfgSuccs (Map.lookup n cfg)
    block n = do
        traverse_ (\s -> statement cx s >> modify tidied) (statements n)
        when (null (succsOf n)) (leave cx Nothing)
    -- The branches after a condition walk through it themselves.
    statements n = case maybe [] cfgStmts (Map.lookup n cfg) of
        ss | not (null ss), any (maybe False (any (isJust . assumed) . take 1 . cfgStmts) . (`Map.lookup` cfg)) (succsOf n) -> init ss
           | otherwise -> ss

-- | Check whether an expression is a node or a link.
concerns :: Cx -> Node -> Bool
concerns cx e = maybe False ((== chNode (cxChain cx)) . ctName) (typeIn cx e) || maybe False (isLink (cxChain cx)) (fieldOf (pgEnv (cxProgram cx)) (fnTypes (cxFn cx)) e)

-- | A condition that is true or false from here.
assumed :: Node -> Maybe (Bool, Node)
assumed = \case
    Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_true"))) [c])))  -> Just (True, c)
    Fix (ExprStmt (Fix (FunctionCall (Fix (VarExpr (L _ _ "__tokstyle_assume_false"))) [c]))) -> Just (False, c)
    _ -> Nothing

statement :: Cx -> Node -> Walk ()
statement cx s = case unFix s of
    _ | Just (truth, c) <- assumed s -> test cx truth c
    ExprStmt e -> () <$ value cx e
    VarDeclStmt (Fix (VarDecl _ (L _ _ v) _)) ini -> do
        x <- maybe (pure Freed) (valueFor cx (isNodeExpr cx (Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))))) ini
        setVar cx False v x
        modify $ \st -> st { stOwes = Map.filterWithKey (\(holder, _) _ -> holder /= Path v []) (stOwes st) }
    Return e -> do
        x <- traverse (\r -> (,) (isNodeExpr cx r) <$> valueFor cx (isNodeExpr cx r) r) e
        leave cx (snd <$> List.find fst x)
        never
    _ -> () <$ value cx s

-- | Leave the function with this node.
leave :: Cx -> Maybe Val -> Walk ()
leave cx result = do
    closeList cx
    for_ result $ \v -> current v >>= \case
        Null -> pure ()
        At i -> do
            st <- get
            tell mempty { fdGives = if Map.lookup i (stNodes st) == Just (Holds Null) then Ended else Alone }
            for_ (stGone st) $ \(v', g) -> when (v' == At i) (left g)
        Freed -> misused >> tell mempty { fdGives = Kept }
        _ -> tell mempty { fdGives = Kept }
    st <- get
    for_ (stGone st) $ \case
        (Given _, g) -> left g
        _            -> pure ()
    -- A local struct is gone now.
    traverse_ (broken . owBroken) (Map.filterWithKey (\(Path _ steps, _) _ -> not (null steps)) (stOwes st))

isNodeExpr :: Cx -> Node -> Bool
isNodeExpr cx = isNode (pgEnv (cxProgram cx)) (cxChain cx) (fnTypes (cxFn cx))

typeIn :: Cx -> Node -> Maybe CType
typeIn cx = typeOfExpr (pgEnv (cxProgram cx)) (fnTypes (cxFn cx))

-- | A pointer to a pointer to a node.
isLinkPointer :: Cx -> Node -> Bool
isLinkPointer cx e = case typeIn cx (stripped e) of
    Just t -> ctName t == chNode (cxChain cx) && ctPointers t + length (ctDims t) == 2
    _      -> False

-- | A place that an expression names.
data Place
    = Var Text
    | InNode Val Text
    | FirstAt Field (Maybe Path)
    | LastAt Field (Maybe Path)
    | Through Val
    | Whole Val
    | Elsewhere

placeOf :: Cx -> Node -> Walk Place
placeOf cx e = case unFix e of
    ParenExpr x -> placeOf cx x
    VarExpr (L _ _ v) -> pure (Var v)
    PointerAccess b (L _ _ f) | isNodeExpr cx b -> (`InNode` f) <$> (live =<< value cx b)
    MemberAccess b (L _ _ f) | Fix (UnaryExpr C.UopDeref x) <- unwrapped b, isNodeExpr cx x -> (`InNode` f) <$> (live =<< value cx x)
                             | (structName env =<< typeIn cx b) == Just (chNode ch) -> InNode Shared f <$ value cx b
    PointerAccess b _ -> inField <$ value cx b
    MemberAccess b _ -> inField <$ placeOf cx b
    ArrayAccess a i -> do
        _ <- value cx i
        placeOf cx a >>= \case
            FirstAt field _ -> pure (FirstAt field (readPathOf e))
            LastAt field _  -> pure (LastAt field Nothing)
            place           -> Elsewhere <$ readPlace cx a place
    UnaryExpr C.UopDeref x
        | isNodeExpr cx x    -> Whole <$> (live =<< value cx x)
        | isLinkPointer cx x -> Through <$> (live =<< value cx x)
        | otherwise          -> Elsewhere <$ value cx x
    _ -> Elsewhere <$ value cx e
  where
    ch = cxChain cx
    env = pgEnv (cxProgram cx)
    unwrapped = \case
        Fix (ParenExpr x) -> unwrapped x
        x                 -> x
    inField = case fieldOf env (fnTypes (cxFn cx)) e of
        Just field | Set.member field (chFirsts ch) -> FirstAt field (readPathOf e)
                   | Map.member field (chLasts ch)  -> LastAt field (readPathOf e)
        _ -> Elsewhere

-- | We follow this pointer.
live :: Val -> Walk Val
live v = current v >>= \case
    Null  -> never
    Freed -> Shared <$ misused
    v'    -> pure v'

-- | Read the place that an expression names.
readPlace :: Cx -> Node -> Place -> Walk Val
readPlace cx e = \case
    Var v -> Map.findWithDefault unknown v . stVars <$> get
    InNode v f
        | f == chNext (cxChain cx) -> case v of
            At i -> readLink (Next i)
            _    -> Shared <$ when (v == Shared) (lookAt cx Nothing)
        | otherwise -> do
            st <- get
            unknown <$ when (Set.member (v, f) (stGone st)) misused
    FirstAt field path
        | isLinkPointer cx e -> Other <$ lost
        | Just p <- path     -> openList cx field p >> readLink First
        | otherwise          -> Shared <$ lookAt cx (Just field)
    LastAt field path
        | Just p <- path, Just first <- Map.lookup field (chLasts (cxChain cx)) -> openList cx first (beside first p) >> readLast
        | otherwise -> Shared <$ lookAt cx (Map.lookup field (chLasts (cxChain cx)))
    Through v -> case v of
        FirstLink  -> readLink First
        NextLink i -> readLink (Next i)
        _          -> Shared <$ lookAt cx Nothing
    Whole _ -> pure Other
    Elsewhere -> pure unknown
  where
    unknown = if isNodeExpr cx e then Shared else Other

-- | The path of the other field in the same struct.
beside :: Field -> Path -> Path
beside (_, first) (Path root steps) = Path root (init steps ++ [Field first])

-- | Store a value in the place that an expression names. @moves@ is set if it only
-- becomes one larger.
writePlace :: Cx -> Bool -> Node -> Node -> Place -> Val -> Walk ()
writePlace cx moves e rhs place v = case place of
    Var x -> setVar cx moves x v
    InNode o f
        | f == chNext (cxChain cx) -> case o of
            At i -> do
                v' <- current v
                case v' of
                    At _ -> tell mempty { fdLinks = True }
                    _    -> pure ()
                writeLink (Next i) v'
            _ -> lost
        | otherwise -> modify $ \st -> st { stGone = Set.delete (o, f) (stGone st) }
    FirstAt field (Just p) -> openList cx field p >> writeLink First v
    LastAt field (Just p) | Just first <- Map.lookup field (chLasts (cxChain cx)) -> do
        openList cx first (beside first p)
        v' <- current v
        setLast (Is v')
    Through FirstLink -> writeLink First v
    Through (NextLink i) -> writeLink (Next i) v
    Whole (At i) -> setCell (Next i) (Holds (if zeroIn (stZeros (pgStores (cxProgram cx))) rhs then Null else Shared))
    Elsewhere
        | isNodeExpr cx e -> lost
        | otherwise -> moved cx e
    _ -> lost

-- | A call or a store may change the way to a list. We don't know any more which
-- list that was, so it has to be in order.
moved :: Cx -> Node -> Walk ()
moved cx e = do
    st <- get
    when (maybe False (changes . opPath) (stOpen st)) (closeList cx)
    settle changes
  where
    fn = cxFn cx
    env = pgEnv (cxProgram cx)
    changes path = or [ pgMoves (cxProgram cx) fn (cxShared cx) e way | way <- wayTo path ] || stored path
    -- A store to a struct that only this function has.
    stored (Path _ steps) = case (unFix e, fieldOf env (fnTypes fn) e) of
        (FunctionCall _ _, _) -> False
        (_, Just (_, f))      -> Field f `elem` steps || or [ Field f `elem` pathSteps q | IndexAt q <- steps ]
        (_, Nothing)          -> or [ True | IndexAt _ <- steps ] || maybe True (\t -> ctPointers t > 0 || isJust (structName env t)) (typeIn cx e)

-- | Get the pointer to the struct and the indices from a path.
wayTo :: Path -> [Path]
wayTo path@(Path _ steps) = holder ++ concat [ case s of { Index i True -> [Path i []]; IndexAt q -> [q]; _ -> [] } | s <- steps ]
  where
    holder = case holderOf path of
        Path root hs | not (null hs) -> [Path root (init hs)]
        _                            -> []

-- | Report the lists that aren't in order if we can't find their structs again.
settle :: (Path -> Bool) -> Walk ()
settle gone = do
    st <- get
    let (away, rest) = Map.partitionWithKey (\(holder, _) _ -> gone holder) (stOwes st)
    traverse_ (broken . owBroken) away
    modify $ \st' -> st' { stOwes = rest }

-- | Look at a list that we only know the field of. It may be one that isn't in
-- order.
lookAt :: Cx -> Maybe Field -> Walk ()
lookAt cx first = do
    closeList cx
    st <- get
    traverse_ (broken . owBroken) (Map.filterWithKey (\(_, field) _ -> maybe True (== field) first) (stOwes st))

setVar :: Cx -> Bool -> Text -> Val -> Walk ()
setVar cx moves v x = do
    st <- get
    when (maybe False ((v `elem`) . pathVars . opPath) (stOpen st)) (closeList cx)
    settle (\holder -> not (null (pathSteps holder)) && v `elem` pathVars holder)
    x' <- current x
    modify $ \st' -> st'
        { stVars = if isNodeExpr cx var then Map.insert v (if x' == Other then Shared else x') (stVars st')
                   else if isLinkPointer cx var then Map.insert v x' (stVars st')
                   else stVars st'
        , stOwes = if moves then stOwes st' else Map.map (\owed -> if owIndex owed == Just v then owed { owIndex = Nothing } else owed) (stOwes st')
        }
  where
    var = Fix (VarExpr (L (C.AlexPn 0 0 0) C.IdVar v))

-- | The value of an expression. For a new node, we go on with and without one.
valueFor :: Cx -> Bool -> Node -> Walk Val
valueFor cx node e
    | node, isFreshAlloc (pgEnv (cxProgram cx)) e, Fix (FunctionCall f args) <- stripped e = do
        traverse_ (value cx) args
        pure Null `orElse` (At <$> newNode (Holds (if zeroed f then Null else Freed)))
    | otherwise = value cx e
  where
    zeroed = \case
        Fix (VarExpr (L _ _ f)) -> Platform.returnsZeros f
        _                       -> False

value :: Cx -> Node -> Walk Val
value cx e = case unFix e of
    _ | isNullptr e -> pure Null
    ParenExpr x -> value cx x
    CastExpr _ x -> value cx x
    SizeofExpr _ -> pure Other
    BinaryExpr _ op _ | op `elem` [C.BopAnd, C.BopOr] -> Other <$ (test cx True e `orElse` test cx False e)
    TernaryExpr c a b -> (test cx True c >> value cx a) `orElse` (test cx False c >> value cx b)
    AssignExpr l op r -> do
        v <- valueFor cx (isNodeExpr cx l) r
        place <- placeOf cx l
        v <$ writePlace cx False l r place (if op == C.AopEq then v else Other)
    UnaryExpr op x
        | op `elem` [C.UopIncr, C.UopDecr] -> do
            place <- placeOf cx x
            Other <$ writePlace cx (op == C.UopIncr) x x place Other
        | op == C.UopAddress -> placeOf cx x >>= \case
            InNode (At i) f | f == chNext (cxChain cx) -> pure (NextLink i)
            FirstAt field (Just p) -> FirstLink <$ openList cx field p
            FirstAt _ Nothing -> Other <$ lost
            LastAt _ _ -> Other <$ lost
            Var _ | isNodeExpr cx x || isLinkPointer cx x -> Other <$ lost
            Whole v -> pure v
            _ -> pure Other
    FunctionCall f args -> call cx e f args
    VarExpr _ -> named
    PointerAccess _ _ -> named
    MemberAccess _ _ -> named
    ArrayAccess _ _ -> named
    UnaryExpr C.UopDeref _ -> named
    node -> Other <$ traverse_ (value cx) (toList node)
  where
    named = placeOf cx e >>= readPlace cx e

call :: Cx -> Node -> Node -> [Node] -> Walk Val
call cx e f args = do
    -- We don't walk through macros.
    when (maybe False (any (concerns cx) . nodesIn pg . snd) (macroCall pg e)) lost
    vs <- traverse (value cx) args
    st0 <- get
    when (any isPointer vs) lost
    -- Free what the callee frees.
    for_ (zip3 [0 ..] args vs) $ \(k, arg, v) ->
        if freed k then freeArg (stripped arg) v else do
            v' <- current v
            when (v' == Freed || any ((== v') . fst) (stGone st0)) misused
    unless (or [ pgReleases pg (fnTypes fn) f k | k <- [0 .. length args - 1] ] || isFreshAlloc (pgEnv pg) e) (moved cx e)
    -- The callee may look at all lists.
    when (any (`Set.member` rcTouches reach) callees) $ do
        closeList cx
        st <- get
        traverse_ (broken . owBroken) (stOwes st)
        taken <- traverse current vs
        modify $ \st' -> mapVals (\v -> if v `elem` [ At i | At i <- taken ] then Shared else v) st'
        when (any (`Set.member` rcFrees reach) callees) loseShared
    if not (isNodeExpr cx e) then pure Other
    else case [ maybe Kept suGives (Map.lookup g (cxKnown cx)) | g <- callees ] of
        gs@(_ : _) | minimum gs /= Kept -> pure Null `orElse` (At <$> newNode (Holds (if minimum gs == Ended then Null else Shared)))
        _ -> pure Shared
  where
    pg = cxProgram cx
    fn = cxFn cx
    reach = cxReach cx
    callees = calleesOf pg fn f args
    freed k = pgReleases pg (fnTypes fn) f k || or [ maybe False (Set.member k . suFrees) (Map.lookup g (cxKnown cx)) | g <- callees ]
    isPointer = \case
        FirstLink  -> True
        NextLink _ -> True
        _          -> False
    freeArg arg v
        | isNodeExpr cx arg = freeNode v
        | otherwise = case unFix arg of
            PointerAccess b (L _ _ g) | isNodeExpr cx b -> do
                o <- live =<< value cx b
                st <- get
                when (Set.member (o, g) (stGone st)) misused
                if o == Shared then left g else modify (\st' -> st' { stGone = Set.insert (o, g) (stGone st') })
            _ -> for_ (readPathOf arg) $ \(Path root steps) -> do
                let holder = Path root (steps ++ [Deref])
                st <- get
                for_ (stOpen st) $ \o -> when (holderOf (opPath o) == holder) (dropList (fst (chainFrom st (opFirst o))))
                modify $ \st' -> st' { stOwes = Map.filterWithKey (\(h, _) _ -> h /= holder) (stOwes st') }

-- | Go on only if the condition is true (or false).
test :: Cx -> Bool -> Node -> Walk ()
test cx truth e = case unFix e of
    ParenExpr x -> test cx truth x
    UnaryExpr C.UopNot x -> test cx (not truth) x
    BinaryExpr a C.BopAnd b
        | truth     -> test cx True a >> test cx True b
        | otherwise -> test cx False a `orElse` (test cx True a >> test cx False b)
    BinaryExpr a C.BopOr b
        | truth     -> test cx True a `orElse` (test cx False a >> test cx True b)
        | otherwise -> test cx False a >> test cx False b
    BinaryExpr a op b | op `elem` [C.BopEq, C.BopNe], isNodeExpr cx a || isNodeExpr cx b -> do
        x <- value cx a
        y <- value cx b
        compared cx (truth == (op == C.BopEq)) (a, x) (b, y)
    _ | isNodeExpr cx e -> do
            x <- value cx e
            compared cx (not truth) (e, x) (e, Null)
      | otherwise -> () <$ value cx e

-- | Learn that two pointers are the same or not.
compared :: Cx -> Bool -> (Node, Val) -> (Node, Val) -> Walk ()
compared cx same (a, x0) (b, y0) = do
    x <- current x0
    y <- current y0
    case (x, y) of
        (Null, Null)                      -> unless same never
        (At i, At j)                      -> unless (same == (i == j)) never
        (Null, At _)                      -> when same never
        (At _, Null)                      -> when same never
        _ | same, known y                 -> becomes a x y
          | same, known x                 -> becomes b y x
          | otherwise                     -> pure ()
  where
    known = \case
        Null -> True
        At _ -> True
        _    -> False
    becomes e v v' = case v of
        Given _ -> modify (mapVals (\u -> if u == v then v' else u))
        Shared | Fix (VarExpr (L _ _ name)) <- stripped e -> setVar cx False name v'
        _ -> pure ()

-- * Tidying up

-- | Leave out nodes that no variable points to, and number the others in the order
-- in which we find them. Two drawings are the same then if they look the same.
tidied :: State -> State
tidied st = numbered (folded (used st { stShared = Set.empty }))

-- | The numbers of the nodes, from the ones that the variables and the list point
-- to.
order :: State -> [Int]
order st = List.foldl' visit [] $
    maybe [] (\o -> inCell (opFirst o) ++ [ i | Just (Is v) <- [opLast o], i <- inVal v ]) (stOpen st) ++ concatMap inVal (Map.elems (stVars st))
  where
    visit seen i
        | i `elem` seen = seen
        | otherwise     = List.foldl' visit (seen ++ [i]) (maybe [] inCell (Map.lookup i (stNodes st)))

inCell :: Cell -> [Int]
inCell = \case
    Holds v -> inVal v
    Until _ i -> [i]
    Rest _  -> []

inVal :: Val -> [Int]
inVal = \case
    At i       -> [i]
    NextLink i -> [i]
    _          -> []

used :: State -> State
used st = forgetEnd st
    { stNodes = Map.restrictKeys (stNodes st) nodes
    , stGone = Set.filter (all (`Set.member` nodes) . inVal . fst) (stGone st)
    }
  where nodes = Set.fromList (order st)

numbered :: State -> State
numbered st = (mapVals rename st) { stNodes = Map.mapKeys number (stNodes (mapVals rename st)) }
  where
    numbers = Map.fromList (zip (order st) [0 ..])
    number i = fromMaybe i (Map.lookup i numbers)
    rename = \case
        At i       -> At (number i)
        NextLink i -> NextLink (number i)
        v          -> v

-- | Make a node that only one link points to a part of the list that we don't
-- know. We keep the last node if the holder points to it. The list isn't empty
-- then.
folded :: State -> State
folded st = case [ st' | (i, c) <- Map.toList (stNodes st), Set.notMember i named, Just st' <- [without i c] ] of
    st' : _ -> folded st'
    []      -> st
  where
    named = Set.fromList (concatMap inVal (Map.elems (stVars st) ++ map fst (Set.toList (stGone st)) ++ [ v | Just (Is v) <- [stOpen st >>= opLast] ]))
    without i c = case [ l | l <- First : map Next (Map.keys (stNodes st)), maybe False ((i `elem`) . inCell) (cellOf l st) ] of
        [link] -> (\c' -> let st' = withCell link c' st in st' { stNodes = Map.delete i (stNodes st') }) <$> shorter i c
        _      -> Nothing
    shorter i = \case
        Holds Null   -> Just (Rest False)
        Holds (At j) | j /= i -> Just (Until True j)
        Until _ j | j /= i -> Just (Until True j)
        Rest m       -> Just (Rest m)
        _            -> Nothing

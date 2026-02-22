{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Find counted objects ('Counted') that a function loses.
--
-- Only the releaser knows where else there's a pointer to the object. If a
-- function frees the struct that has the object, or stores something else in the
-- field, nobody can release it any more.
module Language.Hic.Refined.Lifetimes.Lost
    ( countedIn
    , lostAt
    ) where

import           Data.Containers.ListUtils              (nubOrd)
import           Data.Fix                               (Fix (..))
import           Data.Map.Strict                        (Map)
import qualified Data.Map.Strict                        as Map
import           Data.Set                               (Set)
import qualified Data.Set                               as Set
import           Data.Text                              (Text)
import           Language.Cimple                        (Lexeme, NodeF (..))
import qualified Language.Cimple                        as C
import           Language.Hic.Core.AstUtils             (getLexeme)
import           Language.Hic.Refined.BufferSize        (Counted (..))
import           Language.Hic.Refined.BufferSize.Env    (CType (..), Env (..),
                                                         Signature (..),
                                                         stripped, subnodes)
import           Language.Hic.Refined.BufferSize.Paths  (Step (..))
import           Language.Hic.Refined.Lifetimes.Changes
import           Language.Hic.Refined.Lifetimes.Types
import           Language.Hic.Refined.Lifetimes.Values
import           Language.Hic.Refined.Lifetimes.Walk    (describePlace)
import           Language.Hic.Refined.SameObjects       (Fn (..), fieldOf)

-- | Get the fields that new counted objects are stored in. The field may also have
-- an array of them.
countedIn :: Env -> [Fn] -> [Counted] -> Map (Text, Text) Counted
countedIn env fns counted = Map.fromList
    [ (field, cn)
    | not (null counted), fn <- fns
    , let nodes = subnodes (fnBody fn)
          made e = case stripped e of
            Fix (FunctionCall (Fix (VarExpr (C.L _ _ g))) _) -> [ cn | cn <- counted, cnMaker cn == g ]
            _                                                -> []
          locals = Map.fromListWith (++) $
            [ (v, made e) | Fix (VarDeclStmt (Fix (VarDecl _ (C.L _ _ v) _)) (Just e)) <- nodes ]
            ++ [ (v, made e) | Fix (AssignExpr (Fix (VarExpr (C.L _ _ v))) C.AopEq e) <- nodes ]
    , Fix (AssignExpr lhs C.AopEq rhs) <- nodes
    , cn <- made rhs ++ case stripped rhs of { Fix (VarExpr (C.L _ _ v)) -> Map.findWithDefault [] v locals; _ -> [] }
    , Just field <- [fieldOf env (fnTypes fn) (array lhs)]
    ]
  where
    array e = case stripped e of
        Fix (ArrayAccess x _) -> array x
        x                     -> x

-- | Get the counted objects that a function loses, with the place that had them. It
-- needs the facts before each statement, and the facts and returned objects at each
-- end of the function.
lostAt :: Ctx Text -> Map (Text, Text) Counted -> [(Facts, C.Node (Lexeme Text))] -> [(Facts, Set Target)] -> [(Maybe (Lexeme Text), Text, Counted)]
lostAt ctx counted stmts ends
    | Map.null counted = []
    | otherwise = Map.elems . Map.fromList . map (\x@(l, what, _) -> ((C.lexemePosn <$> l, what), x)) $
        [ (getLexeme f, describePlace ctx pl, cn)
        | (facts@Facts{}, n) <- stmts, Fix (FunctionCall f args) <- subnodes n
        , let at = atCall ctx facts args
        , fr <- calleeFreesAt ctx f args
        -- A callee that knows the type looked at these itself. A reallocation keeps
        -- the objects.
        , fsType fr == "", not (fsAlong fr), not (fsUnlessNull fr)
        , o <- Set.toList (rootObjects at (fsRoot fr) (fsSteps fr))
        , (pl, w, cn) <- countedAt o, x <- had facts o pl w, lost facts o x
        ] ++
        [ (Just (cxLoc ctx), describePlace ctx pl, cn)
        | (facts@Facts{ fPoints = pts, fFreed = freed }, _) <- ends, o <- pmObjects pts, fromStart o, Map.notMember o freed
        , (pl, w, cn) <- countedAt o
        -- If the struct was copied whole, only the caller knows whether it was empty.
        , Set.member 0 (wholeAt facts pl)
        , Just now <- [pmLookup pl pts], Set.notMember w (objectsOf now)
        , lost facts o w
        ] ++
        -- Only a local variable has the new object.
        [ (Just (cxLoc ctx), describePlace ctx pl, cn)
        | (facts@Facts{ fPoints = pts }, returned) <- ends, (o@(Frame v), obj) <- Map.toList (pmByObject pts), Set.member v (cxLocals ctx)
        , Just value <- [Map.lookup (mkStepKey []) obj]
        , let pl = Place o []
        , w@(Made pos) <- Set.toList (objectsOf value), Set.notMember w returned
        , Just (f, _, _) <- [Map.lookup pos (cxCalls ctx)], cn <- Map.elems counted, cnMaker cn == f
        , lost facts o w
        ]
  where
    env = cxEnv ctx
    -- The places in a struct with a counted object and the name that each object has
    -- at the start.
    countedAt o =
        [ (pl, if array pl then storedAt ctx first [Index "*" False] 0 else first, cn)
        | Just st <- [targetType ctx o], st `notElem` map (fst . cnCount) (Map.elems counted)
        , steps <- pointerSteps env (CType st 0 [])
        , Field f : pre <- [dropWhile isIndexStep (reverse steps)]
        , Just holder <- [if null pre then Just st else ctName <$> placeType ctx (Place o (reverse pre))]
        , Just cn <- [Map.lookup (holder, f) counted]
        , let pl = Place o steps
              first = storedAt ctx o steps 0
        ]
    array pl = maybe False ((> 1) . ctPointers) (placeType ctx pl)
    -- The objects that the place had. The first one may be gone from there by now,
    -- such as after a memset.
    had Facts{ fPoints = pts } o pl w = nubOrd $ [ w | fromStart o || pmNotMember pl pts && constructed o ]
        ++ concat [ Set.toList (objectsOf value) | not (array pl), Just value <- [pmLookup pl pts] ]
    had Unreached _ _ _ = []
    lost Facts{ fAbsent = absent, fHanded = handed, fPoints = pts } o w = Set.notMember w absent && Set.notMember w handed
        -- We don't know whether a loop releases all elements of an array, only that it
        -- releases some.
        && not (any (\o' -> (inArray w || inArray o') && overlaps ctx w o') released)
        -- The releaser may keep it for later. Another struct may have it as well.
        && not (or [ Set.member w (objectsOf value) | (t, obj) <- Map.toList (pmByObject pts), t /= o, elsewhere t, value <- Map.elems obj ])
    lost Unreached _ _ = False
    inArray = \case
        Stored _ steps _ -> any isIndexStep steps
        Within{}         -> True
        _                -> False
    elsewhere = \case
        Frame v -> Map.member v (envGlobals env)
        _       -> True
    released = nubOrd
        [ o
        | (facts@Facts{}, n) <- stmts, Fix (FunctionCall f args) <- subnodes n
        , let at = atCall ctx facts args
        , fr <- calleeFreesAt ctx f args, o <- Set.toList (rootObjects at (fsRoot fr) (fsSteps fr)) ]
    -- Non-void* return implies typed memory that can already hold objects.
    constructed = \case
        Made pos -> or [ ctName (sigReturn sig) /= "void" | Just (f, _, _) <- [Map.lookup pos (cxCalls ctx)], Just sig <- [Map.lookup f (envFunctions env)] ]
        _        -> False
    -- The object was there before the function started.
    fromStart = \case
        Stored u _ 0 -> fromStart u
        Frame v      -> Set.notMember v (cxLocals ctx)
        _            -> False

{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE KindSignatures    #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms   #-}
module Language.Hic.Core.Pretty
    ( ppErrorInfo
    , ppTypeError
    , ppContext
    , ppReason
    , ppProvenance
    , explainType
    , ppType
    , ppStdType
    , showType
    , renderPlain
    , dedupDocs
    ) where

import           Data.Fix                      (Fix (..), foldFix)
import qualified Data.Graph                    as Graph
import           Data.Map.Strict               (Map)
import qualified Data.Map.Strict               as Map
import           Data.Maybe                    (mapMaybe)
import qualified Data.Set                      as Set
import           Data.Text                     (Text)
import qualified Data.Tree                     as Tree
import           Language.Cimple               (AlexPosn (..), Lexeme (..),
                                                sloc)
import qualified Language.Cimple               as C
import           Language.Hic.Core.Errors
import           Language.Hic.Core.TypeSystem  (FullTemplate,
                                                FullTemplateF (..),
                                                StdType (..), TypeInfo,
                                                TypeInfoF (..), TypeRef (..),
                                                pattern FullTemplate,
                                                pattern Template)
import qualified Language.Hic.Core.TypeSystem  as TypeSystem
import           Prettyprinter
import           Prettyprinter.Render.Terminal (AnsiStyle, Color (..), bold,
                                                color, renderStrict)

ppLexeme :: Pretty a => C.Lexeme a -> Doc AnsiStyle
ppLexeme = pretty . C.lexemeText

keywordStyle :: Doc AnsiStyle -> Doc AnsiStyle
keywordStyle = annotate (color Magenta)

typeStyle :: Doc AnsiStyle -> Doc AnsiStyle
typeStyle = annotate (color Cyan)

varStyle :: Doc AnsiStyle -> Doc AnsiStyle
varStyle = annotate (color Yellow)

literalStyle :: Doc AnsiStyle -> Doc AnsiStyle
literalStyle = annotate (color Blue)

errorStyle :: Doc AnsiStyle -> Doc AnsiStyle
errorStyle = annotate (color Red <> bold)

locationStyle :: Doc AnsiStyle -> Doc AnsiStyle
locationStyle = annotate (color White <> bold)

ppErrorInfo :: FilePath -> ErrorInfo p -> Maybe Text -> Doc AnsiStyle
ppErrorInfo path ei mSnippet =
    let locStr = case errLoc ei of
                    Just l  -> locationStyle (pretty (sloc path l) <> ":") <> " "
                    Nothing -> locationStyle (pretty path <> ":") <> " "
        interestingCtxs = dedupUnifications $ filterInteresting (errContext ei)
        ctxDocs = map ppContext interestingCtxs
        ctxPart = if null ctxDocs
                 then mempty
                 else line <> indent 2 (vsep ctxDocs)
        errPart = errorStyle (ppTypeError (errType ei))
        explPart = if null (errExplanation ei)
                  then mempty
                  else line <> indent 2 ("where" <+> align (vsep (errExplanation ei)))
        snippetPart = case (mSnippet, errLoc ei) of
            (Just snippet, Just (L (AlexPn _ _ col) _ _)) ->
                let caret = replicate (col - 1) ' ' ++ "^"
                in line <> line <> indent 2 (pretty snippet <> line <> errorStyle (pretty caret))
            _ -> mempty
    in locStr <> errPart <> ctxPart <> explPart <> snippetPart

dedupUnifications :: [Context p] -> [Context p]
dedupUnifications = \case
    [] -> []
    (c1@(InUnification e1 a1 _) : c2@(InUnification e2 a2 _) : rest)
        | e1 == e2 && a1 == a2 -> dedupUnifications (c1:rest)
        | otherwise -> c1 : dedupUnifications (c2:rest)
    (c:cs) -> c : dedupUnifications cs

filterInteresting :: [Context p] -> [Context p]
filterInteresting [] = []
filterInteresting (c:cs) =
    let cs' = filterInteresting cs
    in if isBoring c && any (not . isBoring) cs'
       then cs'
       else c : cs'

isBoring :: Context p -> Bool
isBoring = \case
    InExpr _ -> True
    InStmt _ -> True
    InUnification {} -> False
    _        -> False

ppContext :: Context p -> Doc AnsiStyle
ppContext = \case
    InFile _ -> mempty
    InFunction n -> "in function" <+> squotes (varStyle (pretty n))
    InMacro n -> "in macro" <+> squotes (varStyle (pretty n))
    InMemberAccess n -> "in member access" <+> squotes (varStyle (pretty n))
    InExpr (Fix node) -> "in expression:" <+> ppNodeSnippet node
    InStmt (Fix (C.Return _)) -> "in return statement"
    InStmt (Fix (C.IfStmt _ _ _)) -> "in if statement"
    InStmt (Fix (C.WhileStmt _ _)) -> "in while loop"
    InStmt (Fix (C.ForStmt _ _ _ _)) -> "in for loop"
    InStmt (Fix (C.VarDeclStmt _ _)) -> "in variable declaration"
    InStmt (Fix node) -> "in statement:" <+> ppNodeSnippet node
    InInitializer _ -> "in initializer"
    InUnification e a reason -> "while unifying" <+> ppType e <+> "and" <+> ppType a <+> parens (ppReason reason)

ppReason :: MismatchReason -> Doc AnsiStyle
ppReason = \case
    GeneralMismatch -> "general mismatch"
    ReturnMismatch -> "return type"
    ArgumentMismatch i -> "argument" <+> pretty i
    AssignmentMismatch -> "assignment"
    InitializerMismatch -> "initializer"
    CastMismatch -> "cast"

ppNodeSnippet :: C.NodeF (Lexeme Text) a -> Doc AnsiStyle
ppNodeSnippet = \case
    C.VarExpr (L _ _ n) -> varStyle (pretty n)
    C.LiteralExpr _ (L _ _ n) -> literalStyle (pretty n)
    C.BinaryExpr _ op _ -> "binary" <+> pretty (show op)
    C.UnaryExpr op _ -> "unary" <+> pretty (show op)
    C.FunctionCall _ _ -> "function call"
    C.AssignExpr _ _ _ -> "assignment"
    C.Return _ -> "return"
    C.IfStmt {} -> "if"
    C.WhileStmt {} -> "while"
    C.ForStmt {} -> "for"
    C.MemberAccess _ (L _ _ n) -> "." <> varStyle (pretty n)
    C.PointerAccess _ (L _ _ n) -> "->" <> varStyle (pretty n)
    _ -> "..."

ppTypeError :: TypeError p -> Doc AnsiStyle
ppTypeError = \case
    TypeMismatch exp' act reason mDetail ->
        let reasonDoc = case reason of
                            GeneralMismatch -> "type mismatch"
                            ReturnMismatch -> "return type mismatch"
                            ArgumentMismatch i -> "argument" <+> literalStyle (pretty i) <+> "type mismatch"
                            AssignmentMismatch -> "assignment type mismatch"
                            InitializerMismatch -> "initializer type mismatch"
                            CastMismatch -> "cast type mismatch"
            baseErr = reasonDoc <> ":" <+> "expected" <+> ppType exp' <> "," <+> "got" <+> ppType act
        in case mDetail of
            Just detail -> baseErr <> line <> indent 2 (ppMismatchDetail detail)
            Nothing     -> baseErr
    UndefinedVariable n -> "undefined variable:" <+> varStyle (pretty n)
    UndefinedType n -> "undefined type:" <+> typeStyle (pretty n)
    MemberNotFound f ty -> "member" <+> varStyle (pretty f) <+> "not found in type" <+> ppType ty
    NotAStruct ty -> "not a struct or union:" <+> ppType ty
    TooManyArgs exp' act -> "too many arguments in function call: expected" <+> literalStyle (pretty exp') <> "," <+> "got" <+> literalStyle (pretty act)
    TooFewArgs exp' act -> "too few arguments in function call: expected" <+> literalStyle (pretty exp') <> "," <+> "got" <+> literalStyle (pretty act)
    NotALValue -> "assignment to non-lvalue"
    CallingNonFunction n ty -> "calling non-function type:" <+> varStyle (pretty n) <+> parens ("type:" <+> ppType ty)
    SwitchConditionNotIntegral ty -> "switch condition must be an integral type or enum (got" <+> ppType ty <> ")"
    DereferencingNonPointer ty -> "dereferencing non-pointer type:" <+> ppType ty
    ArrayAccessNonArray ty -> "array access on non-array type:" <+> ppType ty
    MacroArgumentMismatch n exp' act -> "macro" <+> varStyle (pretty n) <+> "expected" <+> literalStyle (pretty exp') <+> "arguments, got" <+> literalStyle (pretty act)
    MissingReturnValue ty -> "return statement with no value in function returning" <+> ppType ty
    InfiniteType n ty -> "infinite type detected: template" <+> typeStyle (pretty n) <+> "occurs in" <+> ppType ty
    UnhandledConstruct n -> "unhandled construct:" <+> pretty n
    CustomError msg -> pretty msg
    RefinedVariantMismatch -> "refined variant mismatch"
    RefinedNullabilityMismatch -> "refined nullability mismatch"
    RefinedCastMismatch -> "cast between incompatible types"
    ArgumentTooShort f i needed known ->
        "argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "needs" <+> literalStyle (pretty needed)
            <+> "elements, but" <+> maybe "its size isn't known" (\k -> "it's only known to have" <+> literalStyle (pretty k)) known
    ArgumentTooSmall f i needed known ->
        "argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "must be at least" <+> literalStyle (pretty needed)
            <> ", but" <+> maybe "no lower bound is known" (\k -> "it is only known to be at least" <+> literalStyle (pretty k)) known
    ArgumentTooBig f i most known ->
        "argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "must be at most" <+> literalStyle (pretty most)
            <> ", but" <+> maybe "no upper bound is known" (\k -> "it can be up to" <+> literalStyle (pretty k)) known
    PointeeTooBig f i most known ->
        "target of argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "must be at most" <+> literalStyle (pretty most)
            <> ", but" <+> maybe "no upper bound is known" (\k -> "it can be up to" <+> literalStyle (pretty k)) known
    ArgumentsUnbalanced f terms c known ->
        let argument i = "argument" <+> literalStyle (pretty i)
            times n i = if n == 1 then argument i else literalStyle (pretty n) <+> "times" <+> argument i
            -- Terms for one side of the sum, tagged True if added and False if
            -- subtracted.
            parts ts k = [ (n > 0, times (abs n) i) | (n, i) <- ts ] ++ [ (k > 0, literalStyle (pretty (abs k))) | k /= 0 ]
            side ps = case ps of
                (True, x) : rest -> hsep (x : concatMap op rest)
                _                -> hsep (literalStyle "0" : concatMap op ps)
            op (plus, x) = [if plus then "+" else "-", x]
            relation = case break ((== 1) . fst) terms of
                (before, (_, i) : after) ->
                    argument i <+> "of" <+> varStyle (pretty f) <+> "must be at least"
                        <+> side (parts [ (negate n, j) | (n, j) <- before ++ after ] (negate c))
                _ -> "the arguments of" <+> varStyle (pretty f) <+> "must make" <+> side (parts terms c) <+> "at least 0"
        in relation <> ", but" <+> maybe "nothing is known about how they relate" (\k -> "it's only known to be" <+> literalStyle (pretty (negate k)) <+> "short") known
    SignedOverflow lo hi least most ->
        "signed arithmetic may overflow: value ranges from" <+> maybe "any number" (literalStyle . pretty) lo
            <+> "to" <+> maybe "any number" (literalStyle . pretty) hi
            <> ", outside type range" <+> literalStyle (pretty least) <+> "to" <+> literalStyle (pretty most)
    DivisionByZero what ->
        "divisor" <+> varStyle (pretty what) <+> "may be zero"
    DivisionOverflow what ->
        "signed division" <+> varStyle (pretty what) <+> "may overflow (minimum value divided by -1)"
    InvalidShift what lo hi bits ->
        "shift" <+> varStyle (pretty what) <+> "may be invalid for width" <+> literalStyle (pretty bits)
            <> ": count can be from" <+> maybe "any number" (literalStyle . pretty) lo
            <+> "to" <+> maybe "any number" (literalStyle . pretty) hi
    AssertMayFail cond ->
        "assert may fail:" <+> literalStyle (pretty cond) <+> "isn't known to hold here"
    PreconditionMayFail f cond ->
        "assert in" <+> varStyle (pretty f) <+> "may fail:" <+> literalStyle (pretty cond) <+> "is not proven at this call site"
    PlatformOutsideItsLayer what ->
        varStyle (pretty what) <+> "is OS-specific; only platform files (os_*.c) may use it"
    NegativeToUnsigned what ty least ->
        varStyle (pretty what) <+> "may be negative where it's converted to" <+> varStyle (pretty ty)
            <> ", which changes it: it can be as low as" <+> maybe "any number" (literalStyle . pretty) least
    TooBigForSigned what ty most ->
        varStyle (pretty what) <+> "may exceed the range of" <+> varStyle (pretty ty) <+> "on conversion; value can be up to"
            <+> maybe "any number" (literalStyle . pretty) most
    IndexOutOfBounds arr ix known least most ->
        varStyle (pretty ix) <+> "may be out of bounds of" <+> varStyle (pretty arr) <> ": it can be from"
            <+> maybe "any number" (literalStyle . pretty) least <+> "to" <+> maybe "any number" (literalStyle . pretty) most
            <> "," <+> maybe "and buffer size is unknown" (\k -> "and buffer size is" <+> literalStyle (pretty k)) known
    PointerPastEnd ptr by known least most ->
        varStyle (pretty ptr <+> "+" <+> pretty by) <+> "may be past the end of" <+> varStyle (pretty ptr) <> ":" <+> varStyle (pretty by)
            <+> "can be from" <+> maybe "any number" (literalStyle . pretty) least <+> "to" <+> maybe "any number" (literalStyle . pretty) most
            <> "," <+> maybe "and buffer size is unknown" (\k -> "and buffer size is" <+> literalStyle (pretty k)) known
    MayBeNull what use surely ->
        let state = if surely then "is null" else "may be null"
        in case use of
            Dereferenced     -> varStyle (pretty what) <+> state <+> "where it's dereferenced"
            Offset           -> varStyle (pretty what) <+> state <+> "where it's offset"
            Called           -> varStyle (pretty what) <+> state <+> "where it's called"
            ArgumentOf f i   -> varStyle (pretty what) <+> state <> ", but argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "must not be"
            StoredIn place   -> varStyle (pretty what) <+> state <> ", but" <+> varStyle (pretty place) <+> "must not be"
            ReturnedFrom f   -> varStyle (pretty what) <+> state <> ", but what" <+> varStyle (pretty f) <+> "returns must not be"
            UsedBy f         -> varStyle (pretty what) <+> state <> ", but" <+> varStyle (pretty f) <+> "follows it"
    MayBeUnset what ->
        varStyle (pretty what) <+> "may be used before it's set"
    MayBeFreed what use ->
        let state = "may point to freed memory"
        in case use of
            Dereferenced     -> varStyle (pretty what) <+> state <+> "where it's dereferenced"
            Offset           -> varStyle (pretty what) <+> state <+> "where it's offset"
            Called           -> varStyle (pretty what) <+> state <+> "where it's called"
            ArgumentOf f i   -> varStyle (pretty what) <+> state <+> "where it's argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f)
            StoredIn place   -> varStyle (pretty what) <+> state <+> "where it's stored in" <+> varStyle (pretty place)
            ReturnedFrom f   -> varStyle (pretty what) <+> state <+> "where" <+> varStyle (pretty f) <+> "returns it"
            UsedBy f         -> varStyle (pretty what) <+> state <+> "where" <+> varStyle (pretty f) <+> "uses it"
    LeftFreed what f ->
        varStyle (pretty what) <+> "may point to freed memory when" <+> varStyle (pretty f) <+> "returns"
    FreedInside what ->
        varStyle (pretty what) <+> "may not point to the start of allocated memory where it's freed"
    WrongObject what given f taken ->
        varStyle (pretty what) <+> "is a" <+> typeStyle (pretty given) <> ", but" <+> varStyle (pretty f) <+> "takes it for a" <+> typeStyle (pretty taken)
    FreesAsValue f ->
        "using" <+> varStyle (pretty f) <+> "as a value isn't supported: hic wouldn't see what is freed through it"
    MacroUnread m ->
        "macro" <+> varStyle (pretty m) <+> "isn't supported: hic can't tell what it does here, e.g. because it differs between builds"
    FreedOnList what flag ->
        varStyle (pretty what) <+> "may still be on a list where it's freed:" <+> literalStyle (pretty flag) <+> "isn't known to be false here"
    BreaksCount what count maker releaser how ->
        let counted = varStyle (pretty count) <+> "counts the objects" <+> varStyle (pretty maker) <+> "makes"
        in case how of
            NotCounted  -> varStyle (pretty what) <+> "is not proven to belong to the same holder from" <+> varStyle (pretty maker) <+> "expected by" <+> varStyle (pretty releaser) <> ":" <+> counted
            OtherHolder -> varStyle (pretty what) <+> "gets an object made for another holder than" <+> varStyle (pretty releaser) <+> "is given for it:" <+> counted
            MayMove     -> varStyle (pretty what) <+> "is copied whole and may come from another holder with tracked objects:" <+> counted
            NotLetGo    -> varStyle (pretty what) <+> "isn't known to be freed where" <+> varStyle (pretty releaser) <+> "ends:" <+> counted
            Lost        -> varStyle (pretty what) <+> "may be lost here without a call to" <+> varStyle (pretty releaser) <> ":" <+> counted
    BreaksList what listName how ->
        let onList = "the list of" <+> varStyle (pretty listName)
        in case how of
            ClearsFlag   -> varStyle (pretty what) <+> "is cleared while the node may still be on" <+> onList
            StoresLink   -> varStyle (pretty what) <+> "receives a node not inserted at the head of" <+> onList <+> "with flag set"
            TakesAddress -> varStyle (pretty what) <+> "has address taken and may be mutated as a field of" <+> onList
            Overwrites   -> varStyle (pretty what) <+> "is stored to whole where it may be on" <+> onList
            LinksFreed   -> varStyle (pretty what) <+> "may point to a freed node of" <+> onList
            LinksTwice   -> varStyle (pretty what) <+> "may point to a node that another link points to in" <+> onList
            NotTheLast   -> varStyle (pretty what) <+> "may not point to the last node of" <+> onList
    ArgumentShorterThanLength f i j known most ->
        "argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "may have fewer elements than argument" <+> literalStyle (pretty j) <+> "says:"
            <+> maybe "its size isn't known" (\k -> "it's known to have" <+> literalStyle (pretty k)) known
            <> "," <+> maybe "and length is unknown" (\m -> "and length can reach" <+> literalStyle (pretty m)) most
    PointersShorterThanNeeded f i known most ->
        "the pointers in argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "may point to fewer elements than it needs:"
            <+> maybe "their sizes aren't known" (\k -> "each is known to have" <+> literalStyle (pretty k)) known
            <> "," <+> maybe "and nothing is known about how many it needs" (\m -> "and it may need" <+> literalStyle (pretty m)) most
    ArgumentShorterThanNeeded f i known most ->
        "argument" <+> literalStyle (pretty i) <+> "of" <+> varStyle (pretty f) <+> "may have fewer elements than it needs:"
            <+> maybe "its size isn't known" (\k -> "it's known to have" <+> literalStyle (pretty k)) known
            <> "," <+> maybe "and nothing is known about how many it needs" (\m -> "and it may need" <+> literalStyle (pretty m)) most
    BufferShorterThanLength buf len known most ->
        varStyle (pretty buf) <+> "may have fewer elements than" <+> varStyle (pretty len) <+> "says:"
            <+> maybe "its size isn't known" (\k -> "it's known to have" <+> literalStyle (pretty k)) known
            <> "," <+> maybe "and length is unknown" (\m -> "and length can reach" <+> literalStyle (pretty m)) most
    CountAboveCapacity count capacity ->
        varStyle (pretty count) <+> "may be more than" <+> varStyle (pretty capacity)
    HeldIndexOutOfBounds v table buf least most ->
        varStyle (pretty v) <+> "may be out of bounds of" <+> varStyle (pretty buf) <> ", which" <+> varStyle (pretty table) <+> "holds indices into:"
            <+> "it can be from" <+> maybe "anything" (literalStyle . pretty) least <+> "to" <+> maybe "anything" (literalStyle . pretty) most
    HeldNotFollowed f table buf ->
        varStyle (pretty table) <+> "holds indices into" <+> varStyle (pretty buf) <> ","
            <+> (if f == "" then "but stored entries are not tracked here" else "but" <+> varStyle (pretty f) <+> "may store arbitrary values")
    HeldBufferShrinks len table buf ->
        varStyle (pretty len) <+> "may get smaller, but" <+> varStyle (pretty table) <+> "holds indices into" <+> varStyle (pretty buf)

ppMismatchDetail :: MismatchDetail p -> Doc AnsiStyle
ppMismatchDetail = \case
    MismatchDetail e a _ Nothing ->
        "types" <+> ppType e <+> "and" <+> ppType a <+> "are incompatible"
    MismatchDetail e a _ (Just (ctx, inner)) ->
        "while checking" <+> ppMismatchContext ctx <+> "of" <+> ppType e <+> "and" <+> ppType a <> ":" <> line <> indent 2 (ppMismatchDetail inner)
    MissingQualifier q _ _ ->
        "actual type is missing" <+> ppQualifier q <+> "qualifier"
    UnexpectedQualifier q _ _ ->
        "actual type has unexpected" <+> ppQualifier q <+> "qualifier"
    BaseMismatch e a ->
        "expected" <+> ppType e <> "," <+> "but got" <+> ppType a
    ArityMismatch e a ->
        "expected" <+> literalStyle (pretty e) <+> "arguments, but got" <+> literalStyle (pretty a)

ppMismatchContext :: MismatchContext -> Doc AnsiStyle
ppMismatchContext = \case
    InPointer -> "pointer target"
    InArray -> "array element"
    InFunctionReturn -> "return type"
    InFunctionParam i -> "parameter" <+> literalStyle (pretty i)

ppQualifier :: Qualifier -> Doc AnsiStyle
ppQualifier = keywordStyle . \case
    QOwner -> "owner"
    QNonnull -> "nonnull"
    QNullable -> "nullable"
    QNullUnspecified -> "null_unspecified"
    QConst -> "const"

ppProvenance :: Provenance p -> Doc AnsiStyle
ppProvenance = \case
    FromDefinition n (Just (L _ _ _)) -> parens ("definition of" <+> varStyle (pretty n))
    FromDefinition n Nothing -> parens ("definition of" <+> varStyle (pretty n))
    FromContext info -> "due to" <+> ppTypeError (errType info)
    FromInference _ -> parens "inferred from context"
    Builtin -> parens "builtin"

-- | Trace the template bindings behind a type to explain its origin.
explainType :: Map (FullTemplate p) (TypeInfo p, Provenance p) -> TypeInfo p -> [Doc AnsiStyle]
explainType bindings ty =
    let initialKeys = TypeSystem.collectUniqueTemplateVars [ty]
        allTargetTemplates = concatMap (TypeSystem.collectUniqueTemplateVars . return . fst) (Map.elems bindings)
        allKeys = Set.fromList (initialKeys ++ Map.keys bindings ++ allTargetTemplates)

        mkNode key =
            let (tid, mIdx) = (ftId key, ftIndex key) in
            case Map.lookup key bindings of
                Just (target, prov) ->
                    let doc = "template" <+> typeStyle (ppType (Template tid mIdx)) <+> "was bound to" <+> ppType target <+> ppProvenance prov
                        deps = TypeSystem.collectUniqueTemplateVars [target]
                    in (doc, key, deps)
                Nothing ->
                    let doc = case mIdx of
                                Just idx -> "template" <+> pretty (TypeSystem.templateIdToText tid) <+> "indexed by" <+> pretty (showType idx)
                                Nothing  -> "template" <+> typeStyle (pretty (TypeSystem.templateIdToText tid)) <+> "is unbound"
                    in (doc, key, [])

        nodes = map mkNode (Set.toList allKeys)
        (graph, nodeFromVertex, vertexFromKey) = Graph.graphFromEdges nodes

        startVertices = mapMaybe vertexFromKey initialKeys
        forest = Graph.dfs graph startVertices
    in concatMap (Tree.flatten . fmap ((\(d, _, _) -> d) . nodeFromVertex)) forest


ppStdType :: StdType -> Doc AnsiStyle
ppStdType = typeStyle . \case
    VoidTy    -> "void"
    BoolTy    -> "bool"
    CharTy    -> "char"
    U08Ty     -> "uint8_t"
    S08Ty     -> "int8_t"
    U16Ty     -> "uint16_t"
    S16Ty     -> "int16_t"
    U32Ty     -> "uint32_t"
    S32Ty     -> "int32_t"
    U64Ty     -> "uint64_t"
    S64Ty     -> "int64_t"
    SizeTy    -> "size_t"
    F32Ty     -> "float"
    F64Ty     -> "double"
    NullPtrTy -> "nullptr_t"

ppType :: TypeInfo p -> Doc AnsiStyle
ppType = foldFix $ \case
    TypeRefF ref l args ->
        let prefix = keywordStyle $ case ref of
                StructRef -> "struct "
                UnionRef  -> "union "
                EnumRef   -> "enum "
                _         -> ""
        in prefix <> typeStyle (ppLexeme l) <> if null args then mempty else angles (hsep $ punctuate comma args)
    PointerF t -> t <> "*"
    SizedF t l -> t <> brackets (varStyle (ppLexeme l))
    QualifiedF qs t ->
        t <+> hsep (map ppQualifier (Set.toList qs))
    BuiltinTypeF std -> ppStdType std
    ExternalTypeF l -> typeStyle (ppLexeme l)
    ArrayF mt dims ->
        maybe (typeStyle "void") id mt <> hcat (map brackets dims)
    VarF l t -> t <+> varStyle (ppLexeme l)
    FunctionF ret params ->
        ret <> parens (hsep $ punctuate comma params)
    TemplateF (FullTemplate t i) -> typeStyle (pretty t) <> maybe mempty brackets i
    SingletonF std v -> ppStdType std <> "=" <> literalStyle (pretty v)
    VarArgF -> "..."
    IntLitF l -> literalStyle (ppLexeme l)
    NameLitF l -> varStyle (ppLexeme l)
    EnumMemF l -> varStyle (ppLexeme l)
    UnconstrainedF -> errorStyle "unconstrained"
    ConflictF -> errorStyle "conflict"
    ProxyF t -> t
    UnsupportedF msg -> errorStyle "unsupported" <> parens (pretty msg)

showType :: TypeInfo p -> Text
showType = renderPlain . ppType

renderPlain :: Doc AnsiStyle -> Text
renderPlain = renderStrict . layoutPretty defaultLayoutOptions . unAnnotate

dedupDocs :: [Doc AnsiStyle] -> [Doc AnsiStyle]
dedupDocs = go Set.empty
  where
    go _ [] = []
    go seen (d:ds) =
        let rendered = renderPlain d
        in if Set.member rendered seen
           then go seen ds
           else d : go (Set.insert rendered seen) ds

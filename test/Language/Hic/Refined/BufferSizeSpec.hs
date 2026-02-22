{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.BufferSizeSpec (spec) where

import           Data.Fix                                  (Fix (..))
import qualified Data.Map.Strict                           as Map
import qualified Data.Set                                  as Set
import           Data.Text                                 (Text)
import qualified Data.Text                                 as T
import qualified Language.Cimple                           as C
import           Language.Hic.Core.Errors                  (ErrorInfo (..),
                                                            TypeError (..))
import           Language.Hic.Inference                    (lower)
import           Language.Hic.Inference.Engine             (inferProgram)
import           Language.Hic.Refined.BufferSize           (World (..),
                                                            checkBufferSizes,
                                                            checkBufferSizesWith)
import           Language.Hic.Refined.BufferSize.Callbacks (growingFields,
                                                            registeredIn)
import           Language.Hic.Refined.BufferSize.Env       (Env (..),
                                                            Registered (..),
                                                            collectEnv,
                                                            stringBytes,
                                                            subnodes, typesIn)
import           Language.Hic.Refined.BufferSize.Escape    (addressesKept,
                                                            keptParams)
import           Language.Hic.Refined.BufferSize.Facts     (Lin (..), addIneq,
                                                            forgetInt, linVar,
                                                            lowerLin, noFacts,
                                                            setIntLin,
                                                            setLinear, setRange)
import           Language.Hic.Refined.BufferSize.Held      (withHeld)
import           Language.Hic.Refined.BufferSize.Integers  (Range (..), arith,
                                                            intTypes,
                                                            keepsValue,
                                                            rangeArith,
                                                            unknownRange)
import           Language.Hic.TestUtils                    (mustParse,
                                                            mustParseNodes,
                                                            wrapParamAt)
import           Test.Hspec

-- | Runs buffer size checking on a single file and returns the formatted
-- error descriptions.
sizeErrors :: HasCallStack => [Text] -> IO [Text]
sizeErrors = sizeErrorsOn id

-- | Like 'sizeErrors', transforming the parsed AST before analysis.
sizeErrorsOn :: HasCallStack => ([C.Node (C.Lexeme Text)] -> [C.Node (C.Lexeme Text)]) -> [Text] -> IO [Text]
sizeErrorsOn transform code = do
    nodes <- transform <$> mustParseNodes code
    return [ describe' (errType ei) | ei <- checkBufferSizes [("test.c", nodes)] ]

-- | Like 'sizeErrors', across multiple translation units under 'OpenWorld'.
filesSizeErrors :: HasCallStack => [(FilePath, [Text])] -> IO [Text]
filesSizeErrors = filesSizeErrorsIn OpenWorld

-- | Fixture defining @Net@ in the given file, plus @a.c@ with a static handler
-- called through @Net.handler@ after a length check.
handlerIn :: FilePath -> [(FilePath, [Text])]
handlerIn file =
    [ (file,
        [ "typedef int handler_cb(const uint8_t *packet, uint16_t length);"
        , "typedef struct Net { handler_cb *handler; } Net;"
        ])
    , ("a.c",
        [ "typedef int handler_cb(const uint8_t *packet, uint16_t length);"
        , "typedef struct Net { handler_cb *handler; } Net;"
        , "static int handle(const uint8_t *packet, uint16_t length) { return packet[0]; }"
        , "static const Net net = { handle };"
        , "const Net *get_net(void) { return &net; }"
        , "int poll_one(const Net *n, const uint8_t *data, uint16_t length) { if (length < 1) { return 0; } return n->handler(data, length); }"
        ])
    ]

-- | Fixture defining a static function @get@ called through @Funcs.get@ with
-- an in-bounds index, plus extra declarations appended to @a.c@.
through :: [Text] -> [(FilePath, [Text])]
through more =
    [ ("a.c",
        [ "typedef struct Table { int entries[8]; } Table;"
        , "typedef int get_cb(const Table *t, uint32_t i);"
        , "static int get(const Table *t, uint32_t i) { return t->entries[i]; }"
        , "typedef struct Funcs { get_cb *get; } Funcs;"
        , "static const Funcs funcs = { get };"
        , "const Funcs *get_funcs(void) { return &funcs; }"
        , "int last(const Funcs *f, const Table *t) { return f->get(t, 7); }"
        ] ++ more)
    ]

-- | Fixture counting live @Watch@ objects in @Loop.count@ with the given maker
-- and releaser, plus a reader converting the count to @int32_t@.
countedLoop :: Text -> Text -> [Text]
countedLoop add del =
    [ "#define MAX_WATCHES 65536"
    , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
    , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
    , add
    , del
    , "int32_t loop_count(const Loop *_Nonnull l) { return (int32_t)l->count; }"
    , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
    , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
    ]

countedAdd :: Text
countedAdd = "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"

countedDel :: Text
countedDel = "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"

-- | Run 'filesSizeErrors' using an explicit 'World' for external callers.
filesSizeErrorsIn :: HasCallStack => World -> [(FilePath, [Text])] -> IO [Text]
filesSizeErrorsIn world files = do
    parsed <- traverse (traverse mustParseNodes) files
    return [ describe' (errType ei) | ei <- checkBufferSizesWith world parsed ]

-- | Like 'sizeErrors', but runs 'inferProgram' and lowers the result back to
-- C before checking buffer sizes.
loweredSizeErrors :: HasCallStack => [Text] -> IO [Text]
loweredSizeErrors code = do
    prog <- mustParse code
    return [ describe' (errType ei) | ei <- checkBufferSizes [ (f, map lower ns) | (f, ns) <- Map.toList (fst (inferProgram prog)) ] ]

-- | Returns the source line numbers of buffer size errors reported directly
-- and after 'inferProgram' and lowering.
errorLines :: HasCallStack => [Text] -> IO ([Int], [Int])
errorLines code = do
    nodes <- mustParseNodes code
    prog <- mustParse code
    let lowered = [ (f, map lower ns) | (f, ns) <- Map.toList (fst (inferProgram prog)) ]
        lineOf ei = maybe 0 (\(C.L (C.AlexPn _ l _) _ _) -> l) (errLoc ei)
    return (map lineOf (checkBufferSizes [("test.c", nodes)]), map lineOf (checkBufferSizes lowered))

describe' :: TypeError p -> Text
describe' (ArgumentTooShort f i needed known) =
    f <> "#" <> T.pack (show i) <> " needs " <> T.pack (show needed) <> ", " <> maybe "unknown" (("has " <>) . T.pack . show) known
describe' (ArgumentTooSmall f i needed known) =
    f <> "#" <> T.pack (show i) <> " at least " <> T.pack (show needed) <> ", " <> maybe "unknown" (("is " <>) . T.pack . show) known
describe' (ArgumentTooBig f i needed known) =
    f <> "#" <> T.pack (show i) <> " at most " <> T.pack (show needed) <> ", " <> maybe "unknown" (("is " <>) . T.pack . show) known
describe' (PointeeTooBig f i needed known) =
    f <> "#" <> T.pack (show i) <> " points to at most " <> T.pack (show needed) <> ", " <> maybe "unknown" (("is " <>) . T.pack . show) known
describe' (SignedOverflow lo hi _ _) =
    "overflow " <> maybe "any" (T.pack . show) lo <> ".." <> maybe "any" (T.pack . show) hi
describe' (DivisionByZero what) = "div0 " <> what
describe' (DivisionOverflow what) = "divovf " <> what
describe' (InvalidShift what _ _ width) = "shift " <> what <> " w=" <> T.pack (show width)
describe' (AssertMayFail cond) = "assert " <> cond
describe' (PreconditionMayFail f cond) = f <> " asserts " <> cond
describe' (ArgumentsUnbalanced f terms c known) =
    f <> " " <> T.unwords [ T.pack (show n) <> "*#" <> T.pack (show i) | (n, i) <- terms ] <> " " <> T.pack (show c)
        <> ", " <> maybe "unknown" (("least " <>) . T.pack . show) known
describe' (ArgumentShorterThanLength f i j known most) =
    f <> "#" <> T.pack (show i) <> " vs #" <> T.pack (show j) <> ": " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any length" (("up to " <>) . T.pack . show) most
describe' (PointersShorterThanNeeded f i known most) =
    f <> "#" <> T.pack (show i) <> " points: " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any length" (("up to " <>) . T.pack . show) most
describe' (ArgumentShorterThanNeeded f i known most) =
    f <> "#" <> T.pack (show i) <> " needs: " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any length" (("up to " <>) . T.pack . show) most
describe' (BufferShorterThanLength buf len known most) =
    buf <> " vs " <> len <> ": " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any length" (("up to " <>) . T.pack . show) most
describe' (CountAboveCapacity count capacity) = count <> " over " <> capacity
describe' (IndexOutOfBounds arr ix known least most) =
    "index " <> arr <> "[" <> ix <> "]: " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any" (T.pack . show) least <> ".." <> maybe "any" (T.pack . show) most
describe' (PointerPastEnd ptr by known least most) =
    "past " <> ptr <> " + " <> by <> ": " <> maybe "unknown" (("has " <>) . T.pack . show) known
        <> ", " <> maybe "any" (T.pack . show) least <> ".." <> maybe "any" (T.pack . show) most
describe' (NegativeToUnsigned what ty least) =
    "unsigned " <> what <> " to " <> ty <> ", least " <> maybe "any" (T.pack . show) least
describe' (TooBigForSigned what ty most) =
    "signed " <> what <> " to " <> ty <> ", most " <> maybe "any" (T.pack . show) most
describe' (HeldIndexOutOfBounds v table buf least most) =
    v <> " into " <> buf <> " in " <> table <> ": " <> maybe "any" (T.pack . show) least <> ".." <> maybe "any" (T.pack . show) most
describe' (HeldNotFollowed f table buf) =
    table <> " for " <> buf <> " not followed" <> (if T.null f then "" else " through " <> f)
describe' (HeldBufferShrinks len table buf) = len <> " shrinks under " <> table <> " for " <> buf
describe' e = T.pack (show e)

num :: Int -> Text
num = T.pack . show

shouldBeShort :: HasCallStack => [Text] -> [Text] -> Expectation
shouldBeShort code expected = sizeErrors code >>= (`shouldMatchList` expected)

-- | Expects at least one buffer size error.
shouldBeReported :: HasCallStack => [Text] -> Expectation
shouldBeReported code = sizeErrors code >>= (`shouldSatisfy` (not . null))

spec :: Spec
spec = describe "Buffer sizes" $ do
    describe "where sizes come from" $ do
        it "accepts a local array of the right size" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t key[32]; use(key); }"
            ] `shouldBeShort` []

        it "reports a local array that is too small" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t key[16]; use(key); }"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "reports a pointer parameter, whose size isn't known" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *key) { use(key); }"
            ] `shouldBeShort` ["use#1 needs 32, has 1"]

        it "accepts an array parameter with a size passed on" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t key[32]) { use(key); }"
            ] `shouldBeShort` []

        it "evaluates sizes given by constants" $
            [ "#define KEY_SIZE 32"
            , "#define NONCE_SIZE (KEY_SIZE - 8)"
            , "void use(const uint8_t nonce[NONCE_SIZE]);"
            , "void f(void) { uint8_t key[KEY_SIZE]; use(key); }"
            ] `shouldBeShort` []

        it "evaluates sizes given by enumerators" $
            [ "typedef enum Sizes { SIZE_SMALL = 4, SIZE_BIG } Sizes;"
            , "void use(const uint8_t b[SIZE_BIG]);"
            , "void f(void) { uint8_t s[SIZE_SMALL]; use(s); }"
            ] `shouldBeShort` ["use#1 needs 5, has 4"]

        it "counts at least the fields of a struct in its size" $
            [ "typedef struct Inner { uint32_t a; uint8_t b[4]; } Inner;"
            , "typedef struct Outer { uint8_t key[32]; Inner inner; } Outer;"
            , "#define MAX_LENGTH (1 + sizeof(Outer) * 2)"
            , "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t plain[MAX_LENGTH]; use(plain + 1 + 40 + 40 - 32); }"
            ] `shouldBeShort` []

        it "counts an enum field of a struct as an int" $
            [ "typedef enum Kind { KIND_A, KIND_B } Kind;"
            , "typedef struct Tagged { Kind kind; uint8_t b[4]; } Tagged;"
            , "void use(const uint8_t key[8]);"
            , "void use9(const uint8_t key[9]);"
            , "void f(void) { uint8_t plain[sizeof(Tagged)]; use(plain); }"
            , "void g(void) { uint8_t plain[sizeof(Tagged)]; use9(plain); }"
            ] `shouldBeShort` ["use9#1 needs 9, has 8"]

        it "doesn't take a struct's size as what a parameter needs" $
            [ "typedef struct Pair { uint32_t a; uint32_t b; } Pair;"
            , "void use(const uint8_t p[sizeof(Pair)]);"
            , "void f(void) { uint8_t buf[8]; use(buf); }"
            ] `shouldBeShort` []

        it "doesn't take the smallest size of size_t as what a parameter needs" $
            [ "void use(const uint8_t p[sizeof(size_t)]);"
            , "void f(void) { uint8_t buf[4]; use(buf); }"
            ] `shouldBeShort` ["use#1 needs 8, has 4"]

        it "keeps the size of a type in the size of a local array" $
            [ "typedef struct Thing { void *p; uint32_t n; } Thing;"
            , "void use(const uint8_t *data, uint16_t length);"
            , "void f(void) { uint8_t buf[sizeof(Thing) * 2]; use(buf, sizeof(Thing) * 2); use(buf + sizeof(Thing), sizeof(Thing)); use(buf, sizeof(buf)); }"
            , "void g(void) { uint16_t nums[sizeof(Thing)]; use((uint8_t *)nums, sizeof(nums)); }"
            ] `shouldBeShort` []

        it "takes the size of a field that is an array" $
            [ "typedef struct Peer { uint8_t pk[32]; } Peer;"
            , "void use(const uint8_t key[32]);"
            , "void f(const Peer *p) { use(p->pk); }"
            ] `shouldBeShort` []

        it "takes the size of what a function returns" $
            [ "typedef struct Peer { uint8_t pk[32]; } Peer;"
            , "void use(const uint8_t key[32]);"
            , "static const uint8_t *peer_key(const Peer *p) { return p->pk; }"
            , "void f(const Peer *p) { use(peer_key(p)); }"
            ] `shouldBeShort` []

        it "takes the size of what a pointer set in a loop points to" $
            [ "typedef struct Entry { uint8_t key[32]; } Entry;"
            , "void use(const uint8_t key[32]);"
            , "static const uint8_t *find(const Entry *entries, int entries_count) {"
            , "    const uint8_t *found = nullptr;"
            , "    for (int i = 0; i < entries_count; ++i) {"
            , "        if (entries[i].key[0] == 1) { found = entries[i].key; break; }"
            , "    }"
            , "    return found;"
            , "}"
            , "void f(const Entry e[3]) { const uint8_t *k = find(e, 3); use(k); }"
            ] `shouldBeShort` []

        it "takes the size of a pointer field from what is put in it" $
            [ "typedef struct Dht { uint8_t pk[32]; } Dht;"
            , "typedef struct Announce { const uint8_t *public_key; } Announce;"
            , "void use(const uint8_t key[32]);"
            , "void init(Announce *a, const Dht *d) { a->public_key = d->pk; }"
            , "void f(const Announce *a) { use(a->public_key); }"
            ] `shouldBeShort` []

        it "doesn't know a pointer field's size when something unknown is put in it" $
            [ "typedef struct Announce { const uint8_t *public_key; } Announce;"
            , "void use(const uint8_t key[32]);"
            , "void init(Announce *a, const uint8_t *pk) { a->public_key = pk; }"
            , "void f(const Announce *a) { use(a->public_key); }"
            ] `shouldBeShort` ["use#1 needs 32, has 1"]

        it "checks calls through a function pointer" $
            [ "typedef void key_cb(const uint8_t key[32]);"
            , "void f(key_cb *cb, const uint8_t *p) { cb(p); }"
            ] `shouldBeShort` ["key_cb#1 needs 32, has 1"]

    describe "pointers into a buffer" $ do
        it "takes an offset off the size" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t packet[33]; use(packet + 1); use(&packet[2]); }"
            ] `shouldBeShort` ["use#1 needs 32, has 31"]

        it "takes an offset back off a pointer past the start" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t packet[40]; use(packet + 40 - 32); }"
            , "void g(const uint8_t *data, uint16_t length) { if (length < 40) { return; } use(data + length - 32); }"
            ] `shouldBeShort` []

        it "doesn't take one that may go before the start" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length, uint16_t back) { if (length < 40) { return; } use(data + 8 - back); }"
            ] `shouldBeShort` ["use#1 needs 32, unknown", "past data + 8 + -back: has 32, -65535..0"]

        it "knows what's left past an offset is as much less as the offset" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "void f(uint16_t i, uint16_t n) { uint8_t buf[64]; if (n > 64 || i > n) { return; } use(buf + i, n - i); }"
            ] `shouldBeShort` []

        it "follows a local pointer into a buffer" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) { uint8_t packet[40]; const uint8_t *pk = packet + 8; use(pk); }"
            ] `shouldBeShort` []

        describe "dereferences and pointer arithmetic" $ do
            it "reports advancing a pointer past the end via += or ++" $
                [ "void bad_add(void) { uint8_t buf[4]; uint8_t *p = buf; p += 5; }"
                , "void bad_inc(void) { uint8_t buf[4]; uint8_t *p = buf + 4; ++p; }"
                , "void ok(void) { uint8_t buf[4]; uint8_t *p = buf; p += 4; }"
                ] `shouldBeShort` ["past p + 5: has 4, 5..5", "past p + 1: has 0, 1..1"]

            it "reports moving a pointer before the start via -, -=, or --" $
                [ "void bad_sub(void) { uint8_t buf[4]; const uint8_t *p = buf - 1; }"
                , "void bad_subeq(void) { uint8_t buf[4]; uint8_t *p = buf; p -= 1; }"
                , "void bad_dec(void) { uint8_t buf[4]; uint8_t *p = buf; --p; }"
                , "uint8_t ok(void) { uint8_t buf[4]; uint8_t *p = buf + 4; --p; p -= 3; return *p; }"
                ] `shouldBeShort` ["past buf + -1: has 4, -1..-1", "past p + -1: has 4, -1..-1", "past p + -1: has 4, -1..-1"]

            it "narrows a ternary condition when sizing a dereferenced pointer" $
                [ "typedef struct Peer { uint32_t x; } Peer;"
                , "typedef struct Group { Peer *_Nonnull peers; uint16_t num_peers; Peer *_Nonnull frozen; uint16_t num_frozen; } Group;"
                , "uint32_t ok(const Group *_Nonnull g) {"
                , "    uint32_t sum = 0;"
                , "    for (uint32_t j = 0; j < g->num_peers + g->num_frozen; ++j) {"
                , "        const Peer *peer = (j < g->num_peers) ? &g->peers[j] : &g->frozen[j - g->num_peers];"
                , "        sum += peer->x;"
                , "    }"
                , "    return sum;"
                , "}"
                ] `shouldBeShort` []

            it "doesn't treat an error-code-only function as returning an out-pointer element count" $
                [ "typedef struct Item { int x; } Item;"
                , "typedef struct Box { Item items[16]; } Box;"
                , "static int find_item(const Box *_Nonnull b, uint32_t idx, const Item *_Nullable *_Nonnull out) {"
                , "    if (idx >= 16) { return -1; }"
                , "    *out = &b->items[idx];"
                , "    return 0;"
                , "}"
                , "int get_item(const Box *_Nonnull b, uint32_t idx) {"
                , "    const Item *it = nullptr;"
                , "    const int ret = find_item(b, idx, &it);"
                , "    if (ret != 0) { return ret; }"
                , "    return it->x;"
                , "}"
                ] `shouldBeShort` []

            it "preserves a field's global range when copied to a local and used as an element offset" $
                [ "#define BUF_SIZE 16"
                , "typedef struct Entry { uint64_t val; } Entry;"
                , "typedef struct Conn { uint16_t start; Entry *_Nonnull entries; } Conn;"
                , "void init(Conn *_Nonnull c, uint64_t id) {"
                , "    Entry *p = (Entry *)calloc(BUF_SIZE, sizeof(Entry));"
                , "    if (p == nullptr) { return; }"
                , "    c->entries = p;"
                , "    c->start = id % BUF_SIZE;"
                , "}"
                , "uint64_t read_first(const Conn *_Nonnull c) {"
                , "    const uint16_t s = c->start;"
                , "    const Entry *e = &c->entries[s];"
                , "    return e->val;"
                , "}"
                ] `shouldBeShort` []

            it "follows a sentinel-terminated loop over a const pointer array" $
                [ "typedef struct Pair { uint32_t a; uint32_t b; } Pair;"
                , "uint32_t ok(const Pair *_Nonnull p) {"
                , "    const uint32_t *const xs[] = { &p->a, &p->b, nullptr };"
                , "    uint32_t sum = 0;"
                , "    for (const uint32_t *const *it = xs; *it != nullptr; ++it) {"
                , "        sum += **it;"
                , "    }"
                , "    return sum;"
                , "}"
                , "uint32_t ok_five_elems(const Pair *_Nonnull p) {"
                , "    const uint32_t *const xs[] = { &p->a, &p->b, &p->a, &p->b, nullptr };"
                , "    uint32_t sum = 0;"
                , "    for (const uint32_t *const *it = xs; *it != nullptr; ++it) {"
                , "        sum += **it;"
                , "    }"
                , "    return sum;"
                , "}"
                , "uint32_t ok_nested(const Pair ps[_Nonnull 8]) {"
                , "    uint32_t sum = 0;"
                , "    for (uint32_t i = 0; i < 8; ++i) {"
                , "        const uint32_t *const xs[] = { &ps[i].a, &ps[i].b, nullptr };"
                , "        for (const uint32_t *const *it = xs; *it != nullptr; ++it) {"
                , "            sum += **it;"
                , "        }"
                , "    }"
                , "    return sum;"
                , "}"
                , "uint32_t ok_two_scopes(const Pair *_Nonnull p) {"
                , "    uint32_t sum = 0;"
                , "    {"
                , "        const uint32_t *const xs[] = { &p->a, &p->b, nullptr };"
                , "        for (const uint32_t *const *it = xs; *it != nullptr; ++it) {"
                , "            sum += **it;"
                , "        }"
                , "    }"
                , "    {"
                , "        const uint32_t *const xs[] = { &p->a, &p->b };"
                , "        for (size_t i = 0; i < sizeof(xs) / sizeof(xs[0]); ++i) {"
                , "            sum += *xs[i];"
                , "        }"
                , "    }"
                , "    return sum;"
                , "}"
                , "uint32_t bad_no_sentinel(const Pair *_Nonnull p) {"
                , "    const uint32_t *const xs[] = { &p->a, &p->b };"
                , "    uint32_t sum = 0;"
                , "    for (const uint32_t *const *it = xs; *it != nullptr; ++it) {"
                , "        sum += **it;"
                , "    }"
                , "    return sum;"
                , "}"
                , "uint32_t bad_step_two(const Pair *_Nonnull p) {"
                , "    const uint32_t *const xs[] = { &p->a, &p->b, nullptr };"
                , "    uint32_t sum = 0;"
                , "    for (const uint32_t *const *it = xs; *it != nullptr; it += 2) {"
                , "        sum += **it;"
                , "    }"
                , "    return sum;"
                , "}"
                ] `shouldBeShort`
                [ "index it[0]: unknown, 0..0"
                , "index it[0]: unknown, 0..0"
                , "past it + 1: unknown, 1..1"
                , "index it[0]: unknown, 0..0"
                , "index it[0]: unknown, 0..0"
                , "past it + 2: unknown, 2..2"
                ]

        it "measures a buffer by the length after it" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length) { use(data + 1); }"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "knows the length after a guard" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length < 33) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the length after an exact guard with a sum" $
            [ "#define KEY_SIZE 32"
            , "void use(const uint8_t key[KEY_SIZE]);"
            , "int f(const uint8_t data[], uint16_t length) {"
            , "    if (data == nullptr || length != 1 + KEY_SIZE) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the length after a guard on a length made from it" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const int32_t rest = (int32_t)length - 1;"
            , "    if (rest < 32) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the length after a guard on a length made from one made from it" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const int32_t rest = (int32_t)length - 1;"
            , "    const int32_t last = rest - 31;"
            , "    if (last < 1) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "keeps a pointer chosen in one loop, null or as long, through another loop" $
            [ "typedef struct Key { uint8_t shared_key[32]; uint64_t time; } Key;"
            , "typedef struct Cache { Key keys[1024]; } Cache;"
            , "void use(const uint8_t key[32]);"
            , "bool is_empty(const Key *k);"
            , "void f(Cache *cache, uint8_t b) {"
            , "    Key *bucket = &cache->keys[b * 4];"
            , "    const uint8_t *found = nullptr;"
            , "    for (size_t i = 0; i < 4; ++i) { if (bucket[i].time == 1) { found = bucket[i].shared_key; break; } }"
            , "    for (size_t j = 0; j < 4; ++j) { if (is_empty(&bucket[j])) { continue; } }"
            , "    if (found == nullptr) { return; }"
            , "    use(found);"
            , "}"
            ] `shouldBeShort` []

        it "keeps what a branch knew about a pointer that is null on the other" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const uint8_t *hash = nullptr;"
            , "    if (length == 64) { hash = data + 32; }"
            , "    if (hash != nullptr) { use(hash); }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the size of a VLA from a guard on a length made from the same one" $
            [ "void use(const uint8_t key[32]);"
            , "int f(uint16_t length) {"
            , "    const int32_t plain_len = (int32_t)length - 1;"
            , "    const int32_t rest = plain_len - 32;"
            , "    if (rest < 0) { return -1; }"
            , "    VLA(uint8_t, plain, plain_len);"
            , "    use(plain);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the smallest length when a guard allows several" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length != 32 && length != 64) { return -1; }"
            , "    use(data);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the length after a guard on what a function returns" $
            [ "void use(const uint8_t key[32]);"
            , "static uint32_t key_data_size(void) { return sizeof(uint32_t) + 32; }"
            , "int f(const uint8_t *data, uint32_t length) {"
            , "    if (length != key_data_size()) { return -1; }"
            , "    use(data + sizeof(uint32_t));"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't trust a guard through a cast that can wrap" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if ((uint32_t)(length - 1) < 32) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["unsigned (length - 1) to uint32_t, least -1", "use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "trusts a guard through a cast that can't wrap" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if ((int32_t)length - 1 < 32) { return -1; }"
            , "    use(data + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't know the length in the branch the guard leaves" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    if (length < 33) { use(data + 1); }"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "follows a cursor and its length through a loop" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    while (length >= 32) {"
            , "        use(data);"
            , "        data += 32;"
            , "        length -= 32;"
            , "    }"
            , "}"
            ] `shouldBeShort` []

        it "keeps what it knows of a count when a loop removes the elements from the end" $ do
            let peers =
                    [ "typedef struct Peer {"
                    , "    int id;"
                    , "} Peer;"
                    , "typedef struct Chat {"
                    , "    Peer *_Nullable peers;"
                    , "    uint32_t num_peers;"
                    , "} Chat;"
                    , "static bool peer_number_is_valid(const Chat *_Nonnull chat, int peer_number)"
                    , "{"
                    , "    return peer_number >= 0 && peer_number < (int)chat->num_peers;"
                    , "}"
                    , "static Peer *_Nullable get_peer(const Chat *_Nonnull chat, int peer_number)"
                    , "{"
                    , "    if (!peer_number_is_valid(chat, peer_number)) {"
                    , "        return nullptr;"
                    , "    }"
                    , "    return &chat->peers[peer_number];"
                    , "}"
                    , "static bool peer_remove(Chat *_Nonnull chat, int peer_number)"
                    , "{"
                    , "    Peer *peer = get_peer(chat, peer_number);"
                    , "    if (peer == nullptr) {"
                    , "        return false;"
                    , "    }"
                    , "    --chat->num_peers;"
                    , "    if (chat->num_peers != (uint32_t)peer_number) {"
                    , "        chat->peers[peer_number] = chat->peers[chat->num_peers];"
                    , "    }"
                    , "    chat->peers[chat->num_peers] = (Peer) {"
                    , "        0"
                    , "    };"
                    , "    return true;"
                    , "}"
                    , "int peer_add(Chat *_Nonnull chat)"
                    , "{"
                    , "    if (chat->num_peers >= INT32_MAX) {"
                    , "        return -1;"
                    , "    }"
                    , "    const int peer_number = chat->num_peers;"
                    , "    Peer *tmp = (Peer *)realloc(chat->peers, (chat->num_peers + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) {"
                    , "        return -1;"
                    , "    }"
                    , "    ++chat->num_peers;"
                    , "    chat->peers = tmp;"
                    , "    chat->peers[peer_number].id = 0;"
                    , "    return peer_number;"
                    , "}"
                    , "void do_delete(Chat *_Nonnull chat)"
                    , "{"
                    , "    for (uint32_t i = 1; i < chat->num_peers; ++i) {"
                    , "        peer_remove(chat, i);"
                    , "    }"
                    , "}"
                    ]
                removeAll =
                    [ "void remove_all(Chat *_Nonnull chat)"
                    , "{"
                    , "    for (uint32_t i = chat->num_peers; i > 1; --i) {"
                    , "        peer_remove(chat, i - 1);"
                    , "    }"
                    , "}"
                    ]
            without <- sizeErrors peers
            sizeErrors (peers ++ removeAll) >>= (`shouldMatchList` without)

        it "follows a cursor and its length moved by an amount read into an out-parameter" $
            [ "void use(const uint8_t key[4]);"
            , "void sub(const uint8_t *data, uint32_t length);"
            , "void read(uint32_t *dest, const uint8_t key[4]) { memcpy(dest, key, 4); }"
            , "int f(const uint8_t *data, uint32_t length) {"
            , "    while (length >= 8) {"
            , "        uint32_t length_sub;"
            , "        read(&length_sub, data);"
            , "        use(data + 4);"
            , "        data += 8;"
            , "        length -= 8;"
            , "        if (length < length_sub) { return -1; }"
            , "        sub(data, length_sub);"
            , "        data += length_sub;"
            , "        length -= length_sub;"
            , "    }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "follows a cursor moved a step each time round a loop" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) {"
            , "    uint8_t buf[64];"
            , "    const uint8_t *p = buf;"
            , "    for (int i = 0; i < 4; ++i) {"
            , "        use(p);"
            , "        p += 16;"
            , "    }"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

    describe "allocated buffers" $ do
        let allocators =
                [ "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
                , "GNU_ALLOC_SIZE(2, 3) void *mem_valloc(const Memory *mem, uint32_t nmemb, uint32_t size);"
                , "void use(const uint8_t key[32]);"
                ]
        it "takes the size of an allocation from its size argument" $
            (allocators ++
            [ "void f(const Memory *mem) {"
            , "    uint8_t *p = (uint8_t *)mem_balloc(mem, 40);"
            , "    use(p + 8);"
            , "}"
            ]) `shouldBeShort` []

        it "reports an allocation that is too small" $
            (allocators ++
            [ "void f(const Memory *mem) {"
            , "    uint8_t *p = (uint8_t *)mem_balloc(mem, 16);"
            , "    use(p);"
            , "}"
            ]) `shouldBeShort` ["use#1 needs 32, has 16"]

        it "takes the size of an allocation from a checked length" $
            (allocators ++
            [ "void f(const Memory *mem, uint32_t length) {"
            , "    if (length < 32) { return; }"
            , "    uint8_t *p = (uint8_t *)mem_balloc(mem, length);"
            , "    use(p);"
            , "}"
            ]) `shouldBeShort` []

        it "counts one element of a size that differs between platforms" $
            (allocators ++
            [ "typedef struct Holder { void *p; uint16_t port; } Holder;"
            , "Holder *_Nullable make(const Memory *mem) {"
            , "    Holder *h = (Holder *)mem_balloc(mem, sizeof(Holder));"
            , "    if (h == nullptr) { return nullptr; }"
            , "    h[0].port = 1;"
            , "    return h;"
            , "}"
            ]) `shouldBeShort` []

        it "sizes an array by a size that differs between platforms, times a number" $
            [ "typedef struct Holder { void *p; uint16_t port; } Holder;"
            , "void fill(uint8_t *data, uint16_t length);"
            , "#define MIN_LENGTH (1 + sizeof(uint64_t))"
            , "#define MAX_LENGTH (MIN_LENGTH + sizeof(Holder) * 4)"
            , "void f(void) { uint8_t data[1 + sizeof(Holder) * 4]; fill(data + 1, sizeof(Holder) * 4); fill(data, 1 + sizeof(Holder) * 4); }"
            , "void g(void) { uint8_t data[MAX_LENGTH]; fill(data + MIN_LENGTH, MAX_LENGTH - MIN_LENGTH); fill(data, MAX_LENGTH); }"
            ] `shouldBeShort` []

        it "counts the elements of an allocation of an array" $
            (allocators ++
            [ "typedef struct Pair { uint8_t a[32]; uint8_t b[32]; } Pair;"
            , "void use_pairs(const Pair pairs[2]);"
            , "void f(const Memory *mem) {"
            , "    Pair *pairs = (Pair *)mem_valloc(mem, 2, sizeof(Pair));"
            , "    use_pairs(pairs);"
            , "}"
            ]) `shouldBeShort` []

        it "takes the size of an allocation of the type it returns" $
            [ "GNU_ALLOC_SIZE(3) uint8_t *memdup(const Memory *mem, const uint8_t *data, size_t data_size);"
            , "void use(const uint8_t *data, uint16_t length);"
            , "void f(const Memory *mem, const uint8_t *data, uint16_t length) {"
            , "    uint8_t *copy = memdup(mem, data, length);"
            , "    if (copy == nullptr) { return; }"
            , "    use(copy, length);"
            , "}"
            ] `shouldBeShort` []

        it "doesn't take the memory given to a reallocation to have its new size" $
            [ "GNU_ALLOC_SIZE(3) void *mem_brealloc(const Memory *mem, void *ptr, uint32_t size);"
            , "void *f(const Memory *mem, void *ptr, uint32_t size) { return mem_brealloc(mem, ptr, size + 1); }"
            ] `shouldBeShort` []

        it "takes the size of an allocation from a callback of an allocator type" $
            [ "GNU_ALLOC_SIZE(2) typedef void *alloc_cb(void *self, uint32_t size);"
            , "GNU_ALLOC_SIZE(3) typedef void *realloc_cb(void *self, void *ptr, uint32_t size);"
            , "typedef struct Funcs { alloc_cb *alloc; realloc_cb *resize; } Funcs;"
            , "void use(const uint8_t key[32]);"
            , "void f(const Funcs *funcs, void *self, void *old) {"
            , "    uint8_t *p = (uint8_t *)funcs->alloc(self, 40);"
            , "    uint8_t *q = (uint8_t *)funcs->resize(self, old, 16);"
            , "    if (p == nullptr || q == nullptr) { return; }"
            , "    use(p);"
            , "    use(q);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "knows the C library's allocators" $
            [ "void use(const uint8_t key[32]);"
            , "void f(void) {"
            , "    uint8_t *p = (uint8_t *)malloc(40);"
            , "    uint8_t *q = (uint8_t *)calloc(2, 16);"
            , "    if (p == nullptr || q == nullptr) { return; }"
            , "    use(p);"
            , "    use(q);"
            , "    uint8_t *r = (uint8_t *)realloc(q, 16);"
            , "    if (r == nullptr) { return; }"
            , "    use(r);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

    describe "cursors" $ do
        it "knows a call that gives back a pointer it's given moved on is that pointer moved on" $
            [ "size_t put16(uint8_t bytes[_Nonnull 2], uint16_t v) { bytes[0] = (uint8_t)(v >> 8); bytes[1] = (uint8_t)(v & 0xff); return sizeof(v); }"
            , "static uint8_t *_Nonnull adv(uint8_t *_Nonnull data, uint16_t v) { ++data; data += put16(data, v); return data; }"
            , "static uint8_t *_Nonnull skip(uint8_t *_Nonnull data, uint32_t n) { data += n; return data; }"
            , "void f(uint8_t d[_Nonnull 8]) { uint8_t *n = adv(d, 1); assert(n - d == 3); n = skip(n, 2); assert(n - d == 5); }"
            , "void g(uint8_t d[_Nonnull 8]) { uint8_t *n = adv(d, 1); assert(n - d == 2); }"
            ] `shouldBeShort` ["assert n - d == 2"]

        it "follows a cursor checked against what's left of its buffer" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const uint8_t *d = data;"
            , "    while ((unsigned int)(length - (d - data)) >= 2 + 32 * 2 + 1) {"
            , "        d += 2;"
            , "        use(d);"
            , "        use(d + 32);"
            , "        d += 32 * 2;"
            , "        const uint8_t name_length = *d;"
            , "        d += 1;"
            , "        if (name_length > (length - (d - data))) { return -1; }"
            , "        d += name_length;"
            , "    }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't trust a wrapping check when the cursor can pass the end" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const uint8_t *d = data;"
            , "    while ((unsigned int)(length - (d - data)) >= 2 + 32 * 2 + 1) {"
            , "        d += 2;"
            , "        use(d);"
            , "        d += 32 * 2;"
            , "        const uint8_t name_length = *d;"
            , "        d += 1;"
            , "        d += name_length;"
            , "    }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort`
            [ "unsigned (length - (d - data)) to unsigned int, least -2147483648"
            , "past d + 2: unknown, 2..2"
            , "use#1 needs 32, unknown"
            , "past d + 32 * 2: unknown, 64..64"
            , "index d[0]: unknown, 0..0"
            , "past d + 1: unknown, 1..1"
            , "past d + name_length: unknown, 0..255"
            , "overflow -9223372036854775807..65535"
            ]

        it "follows a cursor measured from where it started" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint32_t length, uint32_t count) {"
            , "    const uint8_t *init_data = data;"
            , "    if (length < 2) { return 0; }"
            , "    ++data;"
            , "    const uint8_t title_len = *data;"
            , "    ++data;"
            , "    if (length - (uint32_t)(data - init_data) < title_len) { return 0; }"
            , "    data += title_len;"
            , "    for (uint32_t j = 0; j < count; ++j) {"
            , "        if (length - (uint32_t)(data - init_data) < 64) { return 0; }"
            , "        use(data);"
            , "        data += 32;"
            , "        use(data);"
            , "        data += 32;"
            , "    }"
            , "    return 1;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't trust a guard on where a cursor would be that can wrap" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint32_t length, uint32_t skip) {"
            , "    const uint8_t *init_data = data;"
            , "    if (length < skip) { return 0; }"
            , "    data += skip;"
            , "    if (length < (uint32_t)(data - init_data) + 32) { return 0; }"
            , "    use(data);"
            , "    return 1;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0"]

    describe "what static functions need from their callers" $ do
        it "lets a static function rely on its callers' length checks" $
            [ "void use(const uint8_t key[32]);"
            , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length != 40) { return -1; }"
            , "    return helper(data, length);"
            , "}"
            ] `shouldBeShort` []

        it "reports a caller that doesn't check" $
            [ "void use(const uint8_t key[32]);"
            , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            , "int f(const uint8_t *data, uint16_t length) { return helper(data, length); }"
            ] `shouldBeShort` ["helper#2 at least 33, is 0"]

        let getter =
                [ ("a.c",
                    [ "typedef struct Entry { int v; } Entry;"
                    , "typedef struct Table { Entry entries[8]; } Table;"
                    , "int get(const Table *t, uint32_t i) { return t->entries[i].v; }"
                    ])
                , ("b.c",
                    [ "typedef struct Entry { int v; } Entry;"
                    , "typedef struct Table { Entry entries[8]; } Table;"
                    , "int get(const Table *t, uint32_t i);"
                    , "int last(const Table *t) { return get(t, 7); }"
                    ])
                ]
        it "lets a function no code it doesn't see calls rely on its callers' checks" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["last"])) getter >>= (`shouldMatchList` [])

        it "reports a caller that doesn't check, there" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["last", "any"])) (getter ++ [("c.c", [ "typedef struct Table Table;", "int get(const Table *t, uint32_t i);", "int any(const Table *t, uint32_t i) { return get(t, i); }" ])])
                >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])

        let unused =
                [ ("a.c",
                    [ "typedef struct Table { int entries[8]; } Table;"
                    , "int get(const Table *t, uint32_t i) { return t->entries[i]; }"
                    , "int twice(const Table *t, uint32_t i) { return 2 * get(t, i); }"
                    ])
                ]
        it "doesn't check a function nothing calls, nor what only that calls" $
            filesSizeErrorsIn (ClosedExcept Set.empty) unused >>= (`shouldMatchList` [])

        it "checks it where code it doesn't see may call it" $
            filesSizeErrorsIn (ClosedExcept (Set.singleton "twice")) unused >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295", "overflow -4294967296..4294967294"])

        it "doesn't for one that code it doesn't see may call" $ do
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get", "last"])) getter >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])
            filesSizeErrors getter >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])

        it "gives a function called only through pointers what every call through them gives" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_net", "poll_one"]))
                [ ("a.c",
                    [ "typedef int handler_cb(const uint8_t *packet, uint16_t length);"
                    , "static int handle(const uint8_t *packet, uint16_t length) { return packet[0]; }"
                    , "typedef struct Net { handler_cb *handler; } Net;"
                    , "static const Net net = { handle };"
                    , "const Net *get_net(void) { return &net; }"
                    , "int poll_one(const Net *n, const uint8_t *data, uint16_t length) { if (length < 1) { return 0; } return n->handler(data, length); }"
                    ])
                ] >>= (`shouldMatchList` [])

        it "gives a function what calls through the types it's put in give, not another of its prototype" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_net", "poll_one", "poll_other"]))
                [ ("a.c",
                    [ "typedef int handler_cb(const uint8_t *packet, uint16_t length);"
                    , "typedef int other_cb(const uint8_t *packet, uint16_t length);"
                    , "static int handle(const uint8_t *packet, uint16_t length) { return packet[0]; }"
                    , "static int ignore(const uint8_t *packet, uint16_t length) { return 0; }"
                    , "typedef struct Net { handler_cb *handler; other_cb *other; } Net;"
                    , "static const Net net = { handle, ignore };"
                    , "const Net *get_net(void) { return &net; }"
                    , "int poll_one(const Net *n, const uint8_t *data, uint16_t length) { if (length < 1) { return 0; } return n->handler(data, length); }"
                    , "int poll_other(const Net *n, const uint8_t *data, uint16_t length) { return n->other(data, length); }"
                    ])
                ] >>= (`shouldMatchList` [])

        it "doesn't where a value of one type is put where another goes" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_net", "poll_one", "poll_other", "share"]))
                [ ("a.c",
                    [ "typedef int handler_cb(const uint8_t *packet, uint16_t length);"
                    , "typedef int other_cb(const uint8_t *packet, uint16_t length);"
                    , "static int handle(const uint8_t *packet, uint16_t length) { return packet[0]; }"
                    , "typedef struct Net { handler_cb *handler; other_cb *other; } Net;"
                    , "static const Net net = { handle, nullptr };"
                    , "const Net *get_net(void) { return &net; }"
                    , "void share(Net *n) { n->other = n->handler; }"
                    , "int poll_one(const Net *n, const uint8_t *data, uint16_t length) { if (length < 1) { return 0; } return n->handler(data, length); }"
                    , "int poll_other(const Net *n, const uint8_t *data, uint16_t length) { if (n->other == nullptr) { return 0; } return n->other(data, length); }"
                    ])
                ] >>= (`shouldMatchList` ["index packet[0]: has 0, 0..0"])

        it "doesn't where a field holding one is named elsewhere and other files see it" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["handler", "get_net", "poll_one"])) (handlerIn "net.h")
                >>= (`shouldMatchList` ["index packet[0]: has 0, 0..0"])

        it "does where a field holding one is named elsewhere but only its own file sees it" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["handler", "get_net", "poll_one"])) (handlerIn "net.c")
                >>= (`shouldMatchList` [])

        it "gives a function the bounds of the places its callers give it" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["add"]))
                [ ("a.c",
                    [ "typedef struct Server { uint32_t count; uint32_t used; } Server;"
                    , "static void grow(Server *s) { assert(s->count < 1024); s->count += 4; }"
                    , "void add(Server *s) { if (s->used >= 1024 || s->count != s->used) { return; } grow(s); }"
                    ])
                ] >>= (`shouldMatchList` [])

        it "knows a count is no more than what it's ever given, worked out from what its callers give" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["add", "kill", "server_new"]))
                [ ("a.c",
                    [ "#define MAX_ACCEPTED 1024"
                    , "typedef struct Con { int status; } Con;"
                    , "typedef struct Server { Con *cons; uint32_t cons_count; uint32_t num_accepted; } Server;"
                    , "GNU_ALLOC_SIZE(2, 3) void *vrealloc(void *p, uint32_t count, uint32_t size);"
                    , "void *vrealloc(void *p, uint32_t count, uint32_t size) { if (size != 0 && count > UINT32_MAX / size) { return nullptr; } return realloc(p, count * size); }"
                    , "static int alloc_new(Server *s, uint32_t num)"
                    , "{"
                    , "    const uint32_t new_size = s->cons_count + num;"
                    , "    if (new_size < s->cons_count) {"
                    , "        return -1;"
                    , "    }"
                    , "    Con *cons = (Con *)vrealloc(s->cons, new_size, sizeof(Con));"
                    , "    if (cons == nullptr) {"
                    , "        return -1;"
                    , "    }"
                    , "    s->cons = cons;"
                    , "    s->cons_count = new_size;"
                    , "    return 0;"
                    , "}"
                    , "int add(Server *s)"
                    , "{"
                    , "    if (s->num_accepted >= MAX_ACCEPTED) {"
                    , "        return -1;"
                    , "    }"
                    , "    int index = -1;"
                    , "    if (s->cons_count == s->num_accepted) {"
                    , "        if (alloc_new(s, 4) == -1) {"
                    , "            return -1;"
                    , "        }"
                    , "        index = s->num_accepted;"
                    , "    } else {"
                    , "        for (uint32_t i = s->cons_count; i != 0; --i) {"
                    , "            if (s->cons[i - 1].status == 0) {"
                    , "                index = i - 1;"
                    , "                break;"
                    , "            }"
                    , "        }"
                    , "    }"
                    , "    if (index == -1) {"
                    , "        return -1;"
                    , "    }"
                    , "    s->cons[index].status = 1;"
                    , "    ++s->num_accepted;"
                    , "    return index;"
                    , "}"
                    , "void kill(Server *s, uint32_t i)"
                    , "{"
                    , "    if (i >= s->cons_count || s->num_accepted == 0) {"
                    , "        return;"
                    , "    }"
                    , "    s->cons[i].status = 0;"
                    , "    --s->num_accepted;"
                    , "}"
                    , "Server *server_new(void)"
                    , "{"
                    , "    Server *s = (Server *)calloc(1, sizeof(Server));"
                    , "    return s;"
                    , "}"
                    ])
                ] >>= (`shouldMatchList` [])

        it "lets a function called only through pointers rely on the checks of every call through them" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_funcs", "last"])) (through []) >>= (`shouldMatchList` [])

        it "reports a call through a pointer that doesn't check, there" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_funcs", "last", "any"])) (through ["int any(const Funcs *f, const Table *t, uint32_t i) { return f->get(t, i); }"])
                >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])

        it "doesn't where a macro calls through what it's given" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["get_funcs", "last"])) (through ["#define CALL(cb, t, i) cb(t, i)"])
                >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])

        it "doesn't for a function given to one it doesn't see" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["start"]))
                [ ("a.c",
                    [ "typedef struct Table { int entries[8]; } Table;"
                    , "typedef int get_cb(const Table *t, uint32_t i);"
                    , "void call_later(get_cb *cb);"
                    , "static int get(const Table *t, uint32_t i) { return t->entries[i]; }"
                    , "void start(void) { call_later(get); }"
                    ])
                ] >>= (`shouldMatchList` ["index t->entries[i]: has 8, 0..4294967295"])

        it "isn't taken for one used as a value by a name in another file" $
            filesSizeErrors
                [ ("a.c",
                    [ "void use(const uint8_t key[32]);"
                    , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
                    , "int f(const uint8_t *data, uint16_t length) {"
                    , "    if (length != 40) { return -1; }"
                    , "    return helper(data, length);"
                    , "}"
                    ])
                , ("b.c", [ "int g(int x) { const bool helper = x > 3; return helper ? 1 : 0; }" ])
                ] >>= (`shouldMatchList` [])

        it "passes what a static function needs up to its static callers" $
            [ "void use(const uint8_t key[32]);"
            , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            , "static int middle(const uint8_t *data, uint16_t length) { return helper(data, length); }"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length < 33) { return -1; }"
            , "    return middle(data, length);"
            , "}"
            ] `shouldBeShort` []

        it "doesn't let a function rely on callers it can't see" $
            [ "void use(const uint8_t key[32]);"
            , "int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "doesn't let a static function used as a callback rely on its callers" $
            [ "void use(const uint8_t key[32]);"
            , "typedef int handler_cb(const uint8_t *data, uint16_t length);"
            , "void register_handler(handler_cb *cb);"
            , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            , "void init(void) { register_handler(helper); }"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "doesn't let a static function rely on a length it changes" $
            [ "void use(const uint8_t key[32]);"
            , "static int helper(const uint8_t *data, uint16_t length) { length = 1; use(data + 1); return 0; }"
            , "int f(const uint8_t *data, uint16_t length) { return helper(data, length); }"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + 1: has 0, 1..1"]

        it "lets a function rely on its callers keeping a length small enough" $
            [ "typedef struct Chat { uint8_t name[48]; } Chat;"
            , "static void set_name(Chat *chat, const uint8_t *name, uint16_t name_length) { memcpy(chat->name, name, name_length); }"
            , "void f(Chat *chat, const uint8_t *name, uint16_t name_length) {"
            , "    if (name_length > 48) { return; }"
            , "    set_name(chat, name, name_length);"
            , "}"
            , "void g(Chat *chat, const uint8_t *name, uint16_t name_length) { set_name(chat, name, name_length); }"
            ] `shouldBeShort` ["set_name#3 at most 48, is 65535"]

        it "lets a static function rely on its callers relating its parameters" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "static void take(const uint8_t *packet, uint16_t length, uint16_t plain_size) { use(packet + 8, plain_size + 16); }"
            , "void f(const uint8_t *packet, uint16_t length) { if (length < 40) { return; } take(packet, length, length - 24); }"
            , "void g(const uint8_t *packet, uint16_t length) { if (length < 44) { return; } take(packet, length, 20); }"
            , "void h(const uint8_t *packet, uint16_t length) { take(packet, length, 20); }"
            ] `shouldBeShort` ["take 1*#2 -1*#3 -24, least -44"]

        it "knows what a function that returns true has checked of its parameters" $
            [ "void use(const uint8_t key[32]);"
            , "static bool check(const uint8_t *packet, uint16_t length) { if (length < 40) { return false; } return true; }"
            , "int f(const uint8_t *packet, uint16_t length) { if (!check(packet, length)) { return 1; } use(packet + 1); return 0; }"
            , "int g(const uint8_t *packet, uint16_t length) { if (check(packet, length)) { return 1; } use(packet + 1); return 0; }"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past packet + 1: has 0, 1..1"]

        it "passes a length that must be small enough up to the callers" $
            [ "typedef struct Chat { uint8_t name[48]; } Chat;"
            , "static void set_name(Chat *chat, const uint8_t *name, uint16_t name_length) { memcpy(chat->name, name, name_length); }"
            , "static void rename(Chat *chat, const uint8_t *name, uint16_t name_length) { set_name(chat, name, name_length); }"
            , "void f(Chat *chat, const uint8_t *name, uint16_t name_length) {"
            , "    if (name_length > 48) { return; }"
            , "    rename(chat, name, name_length);"
            , "}"
            , "void g(Chat *chat, const uint8_t *name, uint16_t name_length) { rename(chat, name, name_length); }"
            ] `shouldBeShort` ["rename#3 at most 48, is 65535"]

        it "lets a function rely on its callers keeping a count it goes on with small enough" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "static bool has(const Node *nodes, uint32_t length, const uint8_t key[32]) {"
            , "    for (uint32_t i = 0; i < length; ++i) { if (nodes[i].key[0] == key[0]) { return true; } }"
            , "    return false;"
            , "}"
            , "static void fill(Node nodes[4], uint32_t *count_ptr, const Node from[8]) {"
            , "    uint32_t count = *count_ptr;"
            , "    for (uint32_t i = 0; i < 8; ++i) {"
            , "        if (has(nodes, count, from[i].key)) { continue; }"
            , "        if (count < 4) { nodes[count] = from[i]; ++count; }"
            , "    }"
            , "    *count_ptr = count;"
            , "}"
            , "int32_t f(Node nodes[4], const Node a[8], const Node b[8]) {"
            , "    uint32_t count = 0;"
            , "    fill(nodes, &count, a);"
            , "    fill(nodes, &count, b);"
            , "    return count;"
            , "}"
            , "void g(Node nodes[4], const Node a[8], uint32_t count) { fill(nodes, &count, a); }"
            ] `shouldBeShort` ["fill#2 points to at most 4, is 4294967295"]

        it "doesn't ask callers to keep a count small for a buffer whose size isn't fixed" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "static void fill(Node *nodes, uint32_t *count_ptr, const Node from[8]) {"
            , "    uint32_t count = *count_ptr;"
            , "    for (uint32_t i = 0; i < 8; ++i) {"
            , "        if (count < 4) { nodes[count] = from[i]; ++count; }"
            , "    }"
            , "    *count_ptr = count;"
            , "}"
            , "void f(Node nodes[4], const Node a[8], uint32_t count) { fill(nodes, &count, a); }"
            ] `shouldBeShort` ["index nodes[count]: has 1, 0..3"]

    describe "what calls return at most" $ do
        it "knows the least of two numbers is at most a field it's given" $
            [ "typedef struct Table { uint16_t num_friends; } Table;"
            , "uint32_t min_u32(uint32_t a, uint32_t b) { return a < b ? a : b; }"
            , "uint32_t f(const Table *t) { const uint32_t m = min_u32(2, t->num_friends); assert(m <= t->num_friends); return m; }"
            ] `shouldBeShort` []

    describe "memory that starts as zeros" $ do
        let server alloc =
                [ "typedef struct Server { uint8_t *socks; uint32_t num_socks; } Server;"
                , "Server *make(uint32_t n) {"
                , "    Server *s = (Server *)" <> alloc <> ";"
                , "    if (s == nullptr) { return nullptr; }"
                , "    uint8_t *socks = (uint8_t *)malloc(n);"
                , "    if (socks == nullptr) { free(s); return nullptr; }"
                , "    s->socks = socks;"
                , "    return s;"
                , "}"
                ]
        it "knows the fields of what calloc gives start at 0" $
            server "calloc(1, sizeof(Server))" `shouldBeShort` []

        it "knows the fields of what a function that sets all it allocates to zeros gives start at 0" $
            ([ "void *zalloc(uint32_t size) {"
             , "    uint8_t *const ptr = (uint8_t *)malloc(size);"
             , "    if (ptr != nullptr) { memset(ptr, 0, size); }"
             , "    return ptr;"
             , "}"
             ] ++ server "zalloc(sizeof(Server))") `shouldBeShort` []

        it "doesn't take what a function gives back after storing to it as zeros" $
            [ "typedef struct Arr { uint8_t *data; uint32_t count; } Arr;"
            , "static Arr *arr_new(void) {"
            , "    Arr *a = (Arr *)calloc(1, sizeof(Arr));"
            , "    if (a == nullptr) { return nullptr; }"
            , "    a->count = 7;"
            , "    return a;"
            , "}"
            , "uint8_t f(void) {"
            , "    const uint8_t buf[4] = {0};"
            , "    Arr *a = arr_new();"
            , "    if (a == nullptr) { return 0; }"
            , "    const uint8_t r = buf[a->count];"
            , "    free(a);"
            , "    return r;"
            , "}"
            ] `shouldBeShort` ["index buf[a->count]: has 4, 7..7"]

        it "doesn't take memory only partly set to zeros to start at 0" $
            ([ "void *zalloc(uint32_t size) {"
             , "    uint8_t *const ptr = (uint8_t *)malloc(size);"
             , "    if (ptr != nullptr) { memset(ptr, 0, 1); }"
             , "    return ptr;"
             , "}"
             ] ++ server "zalloc(sizeof(Server))") `shouldBeShort` ["s->socks vs s->num_socks: has 0, up to 4294967295"]

    describe "structs set to zeros" $ do
        let group =
                [ "typedef struct Group { uint8_t *items; uint32_t num_items; } Group;"
                , "static const Group empty_group = {0};"
                ]
        it "knows the fields of a struct given a constant of zeros are 0" $
            (group ++
            [ "uint8_t f(Group *g) { *g = empty_group; const uint8_t buf[4] = {0}; return buf[g->num_items]; }"
            ]) `shouldBeShort` []

        it "knows what a function leaves the fields it's given a pointer to at" $
            (group ++
            [ "static void setup(Group *g) { *g = empty_group; }"
            , "uint8_t f(Group *g) { setup(g); const uint8_t buf[4] = {0}; return buf[g->num_items]; }"
            ]) `shouldBeShort` []

        it "doesn't take what a call made only on one side of a condition leaves" $
            (group ++
            [ "static bool setup(Group *g) { *g = empty_group; return true; }"
            , "uint8_t f(Group *g, bool b) { if (b && setup(g)) { return 0; } const uint8_t buf[4] = {0}; return buf[g->num_items]; }"
            ]) `shouldBeShort` ["index buf[g->num_items]: has 4, 0..4294967295"]

    describe "buffers made through an address" $ do
        it "knows how many elements a call made a field have through its address" $
            [ "typedef struct Conn { uint8_t status; } Conn;"
            , "typedef struct Table { Conn *conns; uint32_t conns_count; } Table;"
            , "static int resize(Conn **array, size_t num) {"
            , "    if (num == 0) { free(*array); *array = nullptr; return 0; }"
            , "    Conn *temp = (Conn *)realloc(*array, num * sizeof(Conn));"
            , "    if (temp == nullptr) { return -1; }"
            , "    *array = temp;"
            , "    return 0;"
            , "}"
            , "uint8_t set(uint32_t n) {"
            , "    Table t = {nullptr, 0};"
            , "    if (n == 0 || resize(&t.conns, n) != 0) { return 0; }"
            , "    t.conns[n - 1].status = 1;"
            , "    const uint8_t status = t.conns[0].status;"
            , "    free(t.conns);"
            , "    return status;"
            , "}"
            ] `shouldBeShort` []

    describe "fields set before what they're in is let go" $ do
        let arr made =
                [ "typedef struct Entry { int x; } Entry;"
                , "typedef struct Arr { Entry *entries; uint32_t last; uint32_t entries_count; } Arr;"
                , "void use(Arr *a);"
                , "Arr *arr_new(uint32_t size) {"
                , "    if (size == 0) { return nullptr; }"
                , "    Arr *a = (Arr *)malloc(sizeof(Arr));"
                , "    if (a == nullptr) { return nullptr; }"
                , "    Entry *e = (Entry *)calloc(size, sizeof(Entry));"
                , "    if (e == nullptr) { free(a); return nullptr; }"
                , "    a->entries = e;"
                ] ++ made ++
                [ "    return a;"
                , "}"
                , "int get(const Arr *a) { return a->entries[a->last % a->entries_count].x; }"
                ]
        it "knows a count only ever given at least 1 is at least 1" $
            arr
            [ "    a->entries_count = size;"
            , "    a->last = 0;"
            ] `shouldBeShort` []

        it "doesn't take a count to be set where what it's in is given away before" $
            arr
            [ "    use(a);"
            , "    a->entries_count = size;"
            , "    a->last = 0;"
            ] `shouldBeShort`
            [ "a->entries vs a->entries_count: has 1, up to 4294967295", "a->entries vs a->entries_count: has 0, up to 4294967295"
            , "index a->entries[a->last % a->entries_count]: has 0, 0..4294967295", "div0 a->entries_count" ]

        it "doesn't take a count to be set where what it's in is let go without it" $
            arr
            [ "    a->last = 0;"
            ] `shouldBeShort` ["a->entries vs a->entries_count: has 1, up to 4294967295", "index a->entries[a->last % a->entries_count]: has 0, 0..4294967295", "div0 a->entries_count"]

        it "doesn't take a count to be set where one is made some other way" $
            (arr
            [ "    a->entries_count = size;"
            , "    a->last = 0;"
            ] ++
            [ "int other(void) { Arr b = {nullptr, 0, 0}; use(&b); return 0; }"
            ]) `shouldBeShort` ["index a->entries[a->last % a->entries_count]: has 0, 0..4294967295", "div0 a->entries_count"]

        it "doesn't take a count to be set where one is set to zeros" $
            (arr
            [ "    a->entries_count = size;"
            , "    a->last = 0;"
            ] ++
            [ "void clear(Arr *a) { memset(a, 0, sizeof(Arr)); }"
            ]) `shouldBeShort` ["index a->entries[a->last % a->entries_count]: has 0, 0..4294967295", "div0 a->entries_count"]

        it "knows freeing what's half made through a function that only frees lets nothing see it" $
            [ "typedef void dealloc_cb(void *self, void *ptr);"
            , "typedef struct Memory { dealloc_cb *dealloc; void *self; } Memory;"
            , "static void os_dealloc(void *self, void *ptr) { free(ptr); }"
            , "static const Memory os_memory = {os_dealloc, nullptr};"
            , "void mem_delete(const Memory *mem, void *ptr) { mem->dealloc(mem->self, ptr); }"
            , "typedef struct Entry { int x; } Entry;"
            , "typedef struct Arr { Entry *entries; uint32_t last; uint32_t entries_count; } Arr;"
            , "Arr *arr_new(const Memory *mem, uint32_t size) {"
            , "    if (size == 0) { return nullptr; }"
            , "    Arr *a = (Arr *)malloc(sizeof(Arr));"
            , "    if (a == nullptr) { return nullptr; }"
            , "    Entry *e = (Entry *)calloc(size, sizeof(Entry));"
            , "    if (e == nullptr) { mem_delete(mem, a); return nullptr; }"
            , "    a->entries = e;"
            , "    a->entries_count = size;"
            , "    a->last = 0;"
            , "    return a;"
            , "}"
            , "int get(const Arr *a) { return a->entries[a->last % a->entries_count].x; }"
            ] `shouldBeShort` []

    describe "what a call leaves in a struct given by its address" $ do
        let list extra =
                [ "typedef struct List { int *ids; uint32_t n; uint32_t capacity; } List;"
                , "typedef struct Store { List list; uint8_t b[1]; } Store;"
                , "void bump(List *l) { if (l->n < l->capacity) { ++l->n; } }"
                , "static void zero_n(List *l) { l->n = 0; }"
                ] ++ extra
        it "knows a count a call set to 0 through the address of a field" $
            list [ "int f(Store *s) { zero_n(&s->list); return s->b[s->list.n]; }" ] `shouldBeShort` []

        it "doesn't once another call may have changed it" $
            list [ "int f(Store *s) { zero_n(&s->list); bump(&s->list); return s->b[s->list.n]; }" ]
                `shouldBeShort` ["index s->b[s->list.n]: has 1, 0..4294967295"]

        it "knows it where the call only leaves it alone without a list" $
            list
            [ "static void clear(List *l) { if (l == nullptr) { return; } l->n = 0; }"
            , "int f(Store *s) { clear(&s->list); return s->b[s->list.n]; }"
            ] `shouldBeShort` []

        it "doesn't where the call leaves it alone without another pointer" $
            list
            [ "static void clear(List *l, const int *o) { if (l == nullptr || o == nullptr) { return; } l->n = 0; }"
            , "int f(Store *s, const int *o) { clear(&s->list, o); return s->b[s->list.n]; }"
            ] `shouldBeShort` ["index s->b[s->list.n]: has 1, 0..4294967295"]

        it "doesn't where the call tests another list" $
            list
            [ "static void clear(List *l, List *d) { l = d; if (l == nullptr) { return; } l->n = 0; }"
            , "int f(Store *s, List *d) { clear(&s->list, d); return s->b[s->list.n]; }"
            ] `shouldBeShort` ["index s->b[s->list.n]: has 1, 0..4294967295"]

    describe "linked lists with a count" $ do
        let list =
                [ "typedef struct Item { struct Item *next; int id; } Item;"
                , "typedef struct List { Item *items; uint32_t items_count; } List;"
                , "int add(List *l) {"
                , "    if (l->items_count >= 100) { return -1; }"
                , "    Item *i = (Item *)calloc(1, sizeof(Item));"
                , "    if (i == nullptr) { return -1; }"
                , "    i->next = l->items;"
                , "    l->items = i;"
                , "    ++l->items_count;"
                , "    return 0;"
                , "}"
                ]
        it "doesn't take the count of a list to be the length of an array" $
            list `shouldBeShort` []

        it "doesn't let the count of a list allow an index" $
            (list ++ [ "int last(const List *l) { return l->items_count == 0 ? 0 : l->items[l->items_count - 1].id; }" ])
                `shouldBeShort` ["index l->items[l->items_count - 1]: has 1, 0..99"]

    describe "counts made smaller" $ do
        let table =
                [ "typedef struct Conn { uint8_t status; } Conn;"
                , "typedef struct Table { Conn *conns; uint32_t conns_count; } Table;"
                , "int add(Table *t) {"
                , "    if (t->conns_count >= 1000) { return -1; }"
                , "    Conn *temp = (Conn *)realloc(t->conns, (t->conns_count + 1) * sizeof(Conn));"
                , "    if (temp == nullptr) { return -1; }"
                , "    t->conns = temp;"
                , "    t->conns[t->conns_count].status = 1;"
                , "    ++t->conns_count;"
                , "    return 0;"
                , "}"
                ]
        it "keeps a buffer at least as long as a count made no bigger than it was" $
            (table ++
            [ "void wipe(Table *t) {"
            , "    uint32_t i;"
            , "    for (i = t->conns_count; i != 0; --i) {"
            , "        if (t->conns[i - 1].status != 0) { break; }"
            , "    }"
            , "    t->conns_count = i;"
            , "}"
            ]) `shouldBeShort` []

        it "doesn't keep a buffer as long as a count made bigger" $
            (table ++
            [ "void grow(Table *t, uint32_t i) {"
            , "    if (i < t->conns_count) { return; }"
            , "    t->conns_count = i;"
            , "}"
            ]) `shouldBeShort` ["t->conns vs t->conns_count: has 0, up to 4294967295"]

    describe "calls that leave what they're given as it was where they fail" $ do
        let table resize =
                [ "typedef struct Conn { uint8_t status; } Conn;"
                , "typedef struct Table { Conn *conns; uint32_t conns_count; } Table;"
                ] ++ resize ++
                [ "int add(Table *t) {"
                , "    if (t->conns_count >= 1000) { return -1; }"
                , "    if (resize(&t->conns, t->conns_count + 1) != 0) { return -1; }"
                , "    t->conns[t->conns_count].status = 1;"
                , "    ++t->conns_count;"
                , "    return 0;"
                , "}"
                , "int wipe(Table *t) {"
                , "    uint32_t i;"
                , "    for (i = t->conns_count; i != 0; --i) {"
                , "        if (t->conns[i - 1].status != 0) { break; }"
                , "    }"
                , "    if (t->conns_count != i) {"
                , "        t->conns_count = i;"
                , "        if (resize(&t->conns, t->conns_count) != 0) { return -1; }"
                , "    }"
                , "    return 0;"
                , "}"
                ]
        it "keeps a buffer as it was where a call given its address fails" $
            table
            [ "static int resize(Conn **array, size_t num) {"
            , "    if (num == 0) { free(*array); *array = nullptr; return 0; }"
            , "    Conn *temp = (Conn *)realloc(*array, num * sizeof(Conn));"
            , "    if (temp == nullptr) { return -1; }"
            , "    *array = temp;"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't keep a buffer a call given its address changed before it failed" $
            table
            [ "static int resize(Conn **array, size_t num) {"
            , "    Conn *temp = (Conn *)realloc(*array, num * sizeof(Conn));"
            , "    if (temp == nullptr) { free(*array); *array = nullptr; return -1; }"
            , "    *array = temp;"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["t->conns vs t->conns_count: unknown, up to 999", "t->conns vs t->conns_count: unknown, up to 999"]

    describe "counts taken up that may wrap round" $ do
        let grow check =
                [ "int fill(uint32_t count, uint32_t num) {"
                , "    const uint32_t new_size = count + num;"
                , "    " <> check
                , "    int *p = (int *)calloc(new_size, sizeof(int));"
                , "    if (p == nullptr) { return -1; }"
                , "    for (uint32_t i = 0; i < num; ++i) { p[count + i] = 0; }"
                , "    free(p);"
                , "    return 0;"
                , "}"
                ]
        it "knows a sum checked not to have wrapped round is the sum" $
            grow "if (new_size < count) { return -1; }" `shouldBeShort` []

        it "doesn't where the check doesn't show it" $
            grow "if (new_size < num / 2) { return -1; }" `shouldBeShort` ["index p[count + i]: has 0, 0..4294967295"]

        it "keeps a buffer at least as long as a count that may wrap when it's taken up" $
            [ "typedef struct Table { uint8_t *data; uint16_t data_length; } Table;"
            , "int add(Table *t) {"
            , "    uint8_t *const temp = (uint8_t *)realloc(t->data, t->data_length + 1);"
            , "    if (temp == nullptr) { return -1; }"
            , "    t->data = temp;"
            , "    t->data[t->data_length] = 0;"
            , "    ++t->data_length;"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "keeps what's known through a copy of a count that may wrap when it's taken up" $
            [ "typedef struct Table { uint8_t *data; uint16_t data_length; } Table;"
            , "int add(Table *t) {"
            , "    uint8_t *const temp = (uint8_t *)realloc(t->data, t->data_length + 1);"
            , "    if (temp == nullptr) { return -1; }"
            , "    t->data = temp;"
            , "    const uint16_t id = t->data_length;"
            , "    ++t->data_length;"
            , "    t->data[id] = 0;"
            , "    return id;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't keep what a count that may wrap was at least" $
            [ "uint8_t g(uint16_t n) {"
            , "    const uint8_t d[65536] = {0};"
            , "    if (n < 1) { return 0; }"
            , "    ++n;"
            , "    return d[n - 1];"
            , "}"
            ] `shouldBeShort` ["index d[n - 1]: has 65536, -1..65534"]

    describe "what static functions are given" $ do
        it "keeps what fields hold where what's given takes many times round to settle" $
            ([ "typedef struct List { uint32_t count; } List;"
            , "static int find(const List *l, uint32_t x) { for (uint32_t i = 0; i < l->count; ++i) { if (i == x) { return i; } } return -1; }"
            , "static void drop(List *l, int i) { --l->count; }"
            , "void remove_x(List *l, uint32_t x) { if (l->count == 0) { return; } const int i = find(l, x); if (i >= 0) { drop(l, i); } }"
            , "void add(List *l) { if (l->count >= INT32_MAX) { return; } ++l->count; }"
            ]
            -- Call chain where argument bounds propagate one hop per fixpoint
            -- iteration.
            ++ [ "static int c" <> num k <> "(uint32_t n);" | k <- [1 .. 16 :: Int] ]
            ++ [ "static int c" <> num k <> "(uint32_t n) { return c" <> num (k + 1) <> "(n + 1); }" | k <- [1 .. 15 :: Int] ]
            ++ [ "static int c16(uint32_t n) { return (int)(n & 0xff); }"
               , "int start(void) { return c1(0); }"
               ]) `shouldBeShort` []

        it "knows what all callers of a static function give it" $
            [ "static int32_t scaled(int32_t n) { return n * 1000; }"
            , "int32_t f(uint8_t x) { return scaled(x); }"
            , "int32_t g(void) { return scaled(2000); }"
            ] `shouldBeShort` []

        it "takes the most any caller gives" $
            [ "static int32_t scaled(int32_t n) { return n * 1000; }"
            , "int32_t f(uint8_t x) { return scaled(x); }"
            , "int32_t g(uint32_t x) { if (x > 3000000) { return 0; } return scaled(x); }"
            ] `shouldBeShort` ["overflow 0..3000000000"]

        it "keeps a total at most so many times the counter of its loop" $
            [ "typedef int32_t wait_cb(void *_Nullable self, int32_t max);"
            , "typedef struct Loop { wait_cb *_Nonnull wait; void *_Nullable self; uint32_t count; } Loop;"
            , "int32_t run(Loop *_Nonnull l) { int32_t total = 0; for (uint32_t batch = 0; batch < 1000; ++batch) { const int32_t count = l->wait(l->self, 64); if (count < 0 || count > 64) { break; } total += count; } return total; }"
            ] `shouldBeShort` []

        it "reports such a total where nothing bounds the counter" $
            [ "typedef int32_t wait_cb(void *_Nullable self, int32_t max);"
            , "typedef struct Loop { wait_cb *_Nonnull wait; void *_Nullable self; uint32_t count; } Loop;"
            , "int32_t run(Loop *_Nonnull l, uint32_t n) { int32_t total = 0; for (uint32_t batch = 0; batch < n; ++batch) { const int32_t count = l->wait(l->self, 64); if (count < 0 || count > 64) { break; } total += count; } return total; }"
            ] `shouldBeShort` ["overflow 0..2147483711"]

        it "keeps it through a loop inside that changes neither" $
            [ "typedef int32_t wait_cb(void *_Nullable self, int32_t max);"
            , "typedef struct Loop { wait_cb *_Nonnull wait; void *_Nullable self; uint32_t count; } Loop;"
            , "int32_t run(Loop *_Nonnull l, int *_Nonnull seen) { int32_t total = 0; for (uint32_t batch = 0; batch < 1000; ++batch) { const int32_t count = l->wait(l->self, 64); if (count < 0 || count > 64) { break; } for (int32_t i = 0; i < count; ++i) { if (*seen < 100) { ++*seen; } } total += count; } return total; }"
            ] `shouldBeShort` []

        it "knows a count of objects is at least 1 where one is let go" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "int32_t loop_count(const Loop *_Nonnull l) { return (int32_t)l->count; }"
            , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
            , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
            ] `shouldBeShort` []

        it "doesn't where the function letting go doesn't test the object's flag" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "int32_t loop_count(const Loop *_Nonnull l) { return (int32_t)l->count; }"
            , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
            , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
            ] `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where the flag test lets a flagged object through" $
            countedLoop countedAdd
                "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || !w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where a way out after the decrement neither flags nor lets go" $
            countedLoop countedAdd
                "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } if (w->sock < 0) { return; } free(w); }"
            `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where the flag is toggled rather than set" $
            countedLoop countedAdd
                "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } if (w->sock < 0) { w->deleted ^= true; } free(w); }"
            `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where an object with the flag is overwritten whole" $
            (countedLoop countedAdd countedDel ++ ["void watch_reset(Watch *_Nonnull w) { const Watch z = {0}; *w = z; }"])
            `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where the holder of the count is overwritten whole" $
            (countedLoop countedAdd countedDel ++ ["void loop_reset(Loop *_Nonnull l) { const Loop z = {0}; *l = z; }"])
            `shouldBeShort` ["signed l->count to int32_t, most 4294967295"]

        it "doesn't where the count can wrap around to 0" $
            [ "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint8_t count; bool running; Watch *_Nullable deleted; uint8_t slots[255]; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; l->slots[l->count] = 1; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
            , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
            ] `shouldBeShort` ["index l->slots[l->count]: has 255, 0..255"]

        it "knows a count of objects can't wrap where making one checks it first" $
            [ "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint8_t count; bool running; Watch *_Nullable deleted; uint8_t slots[255]; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= 255) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; l->slots[l->count] = 1; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
            , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
            ] `shouldBeShort` []

        let watches bound extra =
                [ "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
                , "typedef struct Loop { uint8_t count; bool running; Watch *_Nullable deleted; uint8_t slots[255]; } Loop;"
                , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= " <> bound <> ") { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
                , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; l->slots[l->count] = 1; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
                , "Watch *_Nullable use_add(Loop *_Nonnull l) { return loop_add(l, 1); }"
                , "void use_del(Loop *_Nonnull l, Watch *_Nullable w) { loop_del(l, w); }"
                ] ++ extra

        it "doesn't where a struct holding the count's struct is overwritten whole" $
            watches "255"
                [ "typedef struct Outer { Loop loop; int x; } Outer;"
                , "void reset(Outer *_Nonnull o) { const Outer z = {0}; *o = z; }"
                ] `shouldBeShort` ["index l->slots[l->count]: has 255, 0..255"]

        it "doesn't where a call writes over the count's struct" $
            watches "255" ["void reset(Loop *_Nonnull l) { memset(l, 0, sizeof(Loop)); }"]
                `shouldBeShort` ["index l->slots[l->count]: has 255, 0..255"]

        it "doesn't where the bound tested is more than the count can hold" $
            watches "300" [] `shouldBeShort` ["index l->slots[l->count]: has 255, 0..255"]

        it "knows a field divided by a number from what the field is ever given" $
            [ "typedef int32_t wait_cb(void *_Nullable self, int32_t max);"
            , "typedef struct Loop { wait_cb *_Nonnull wait; void *_Nullable self; uint32_t count; } Loop;"
            , "bool loop_add(Loop *_Nonnull l) { if (l->count >= 65536) { return false; } ++l->count; return true; }"
            , "int16_t batches(const Loop *_Nonnull l) { return (int16_t)(l->count / 64); }"
            ] `shouldBeShort` []

        it "knows what a static function's static callers are given" $
            [ "static int32_t scaled(int32_t n) { return n * 1000; }"
            , "static int32_t middle(int32_t n) { return scaled(n + 1); }"
            , "int32_t f(uint8_t x) { return middle(x); }"
            ] `shouldBeShort` []

        it "doesn't take what callers give a function others may call" $
            [ "int32_t scaled(int32_t n) { return n * 1000; }"
            , "int32_t f(uint8_t x) { return scaled(x); }"
            ] `shouldBeShort` ["overflow -2147483648000..2147483647000"]

        it "doesn't take what callers give a static function used as a value" $
            [ "typedef int32_t scale_cb(int32_t n);"
            , "void register_scale(scale_cb *cb);"
            , "static int32_t scaled(int32_t n) { return n * 1000; }"
            , "int32_t f(uint8_t x) { register_scale(scaled); return scaled(x); }"
            ] `shouldBeShort` ["overflow -2147483648000..2147483647000"]

        it "doesn't take what callers give a static function a macro calls" $
            [ "static int32_t scaled(int32_t n) { return n * 1000; }"
            , "#define SCALED(n) scaled(n)"
            , "int32_t f(uint8_t x) { return scaled(x); }"
            ] `shouldBeShort` ["overflow -2147483648000..2147483647000"]

    describe "lengths passed with buffers" $ do
        let useDecl = "void use(const uint8_t *data, uint16_t length);"
        it "reports a buffer shorter than the length passed with it" $
            [ useDecl
            , "void f(void) { uint8_t buf[16]; use(buf, 32); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 32"]

        it "accepts a buffer passed with its size" $
            [ useDecl
            , "void f(void) { uint8_t buf[16]; use(buf, sizeof(buf)); }"
            ] `shouldBeShort` []

        it "accepts the rest of a buffer passed with what's left of its length" $
            [ useDecl
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length < 1) { return -1; }"
            , "    use(data + 1, length - 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "follows a length given itself less something, like -=" $
            [ useDecl
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    if (length <= 33) { return -1; }"
            , "    const uint8_t *payload = data + 1;"
            , "    uint16_t payload_len = length - 1;"
            , "    payload_len = payload_len - 32;"
            , "    payload = payload + 32;"
            , "    use(payload, payload_len);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "checks a call with what's known where it's made" $
            [ "bool eq(const uint8_t *a, size_t a_size, const uint8_t *b, size_t b_size) { return a_size == b_size && memcmp(a, b, a_size) == 0; }"
            , "bool f(const uint8_t *a, size_t a_size, const uint8_t *b, size_t b_size) { return a_size != b_size || memcmp(a, b, a_size) == 0; }"
            , "bool g(const uint8_t *a, size_t a_size, const uint8_t *b, size_t b_size) { return a_size <= b_size ? memcmp(a, b, a_size) == 0 : false; }"
            ] `shouldBeShort` []

        it "accepts a buffer and its length passed on" $
            [ useDecl
            , "void f(const uint8_t *data, uint16_t length) { use(data, length); }"
            ] `shouldBeShort` []

        it "reports a length that isn't known to fit the buffer" $
            [ useDecl
            , "void f(uint16_t n) { uint8_t buf[16]; use(buf, n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 65535"]

        it "accepts a length made smaller by an unsigned type" $
            [ useDecl
            , "void f(const uint8_t *data, size_t length) { use(data, length); }"
            , "void g(const uint8_t *data, size_t length) { const uint16_t n = length; use(data, n); }"
            ] `shouldBeShort` []

        it "knows the range of a shift" $
            [ useDecl
            , "void f(uint32_t n) { uint8_t buf[16]; if (n > 4) { return; } use(buf, 1 << n); }"
            , "void g(uint16_t n) { uint8_t buf[16]; use(buf, n >> 12); }"
            , "void h(uint32_t n) { uint8_t buf[16]; if (n > 5) { return; } use(buf, 1 << n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 32"]

        it "doesn't pair a length with a pointer named as one value" $
            [ "bool read_max(uint8_t data[48], uint16_t *data_length_ptr, uint16_t max_data_length);"
            , "void f(void) { uint8_t buf[48]; uint16_t len; read_max(buf, &len, sizeof(buf)); }"
            ] `shouldBeShort` []

        it "knows a number equal to a size it's compared with as one" $
            [ useDecl
            , "int get(void);"
            , "void f(void) { uint8_t buf[64]; const int n = get(); if (n != sizeof(buf)) { return; } use(buf, n); }"
            ] `shouldBeShort` []

        it "doesn't take numbers equal as unsigned to be equal" $
            [ useDecl
            , "int get(void);"
            , "void f(unsigned int u) { uint8_t buf[64]; const int n = get(); if (n != u) { return; } use(buf, n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 64, up to 65535", "unsigned n to uint16_t, least -2147483648"]

        it "accepts a length a function returns that's at most what it's given" $
            [ useDecl
            , "static int create(const uint8_t *plain, uint16_t plain_length, uint8_t *packet, uint16_t length) {"
            , "    if (length < plain_length + 1) { return -1; }"
            , "    packet[0] = 1;"
            , "    memcpy(packet + 1, plain, plain_length);"
            , "    return plain_length + 1;"
            , "}"
            , "void f(const uint8_t *plain, uint16_t plain_length) {"
            , "    uint8_t packet[64];"
            , "    const int len = create(plain, plain_length, packet, sizeof(packet));"
            , "    if (len == -1) { return; }"
            , "    use(packet, len);"
            , "}"
            ] `shouldBeShort` []

        it "accepts a length a call through a pointer returns that each function it may be returns at most" $
            [ useDecl
            , "typedef int create_cb(uint8_t *packet, uint16_t length);"
            , "static int create(uint8_t *packet, uint16_t length) { if (length < 1) { return -1; } packet[0] = 1; return 1; }"
            , "static int create_all(uint8_t *packet, uint16_t length) { memset(packet, 0, length); return length; }"
            , "typedef struct Funcs { create_cb *create; } Funcs;"
            , "static const Funcs one = { create };"
            , "static const Funcs all = { create_all };"
            , "const Funcs *get(bool b) { return b ? &one : &all; }"
            , "void f(const Funcs *funcs) {"
            , "    uint8_t packet[64];"
            , "    const int len = funcs->create(packet, sizeof(packet));"
            , "    if (len == -1) { return; }"
            , "    use(packet, len);"
            , "}"
            ] `shouldBeShort` []

        it "knows what a call through a pointer parameter returns, from the functions given as one" $
            [ useDecl
            , "typedef int get_cb(int x);"
            , "static int four(int x) { return 4; }"
            , "typedef struct Funcs { get_cb *get; } Funcs;"
            , "static const Funcs os_funcs = { four };"
            , "const Funcs *funcs(void) { return &os_funcs; }"
            , "void f(get_cb *get) { uint8_t b[4]; const int n = get(0); use(b, n); }"
            ] `shouldBeShort` []

        it "reports a length a call through a pointer returns that one function it may be returns more than" $
            [ useDecl
            , "typedef int create_cb(uint8_t *packet, uint16_t length);"
            , "static int create(uint8_t *packet, uint16_t length) { if (length < 1) { return -1; } packet[0] = 1; return 1; }"
            , "static int create_more(uint8_t *packet, uint16_t length) { return 100; }"
            , "typedef struct Funcs { create_cb *create; } Funcs;"
            , "static const Funcs one = { create };"
            , "static const Funcs more = { create_more };"
            , "const Funcs *get(bool b) { return b ? &one : &more; }"
            , "void f(const Funcs *funcs) {"
            , "    uint8_t packet[64];"
            , "    const int len = funcs->create(packet, sizeof(packet));"
            , "    if (len == -1) { return; }"
            , "    use(packet, len);"
            , "}"
            ] `shouldBeShort` ["use#1 vs #2: has 64, up to 100"]

        it "accepts a length a function returns, at most what it's given, cast to what it returns" $
            [ useDecl
            , "bool more(void);"
            , "int fill(uint8_t *buf, uint32_t length) {"
            , "    uint32_t count = 0;"
            , "    while (more() && count < length) { buf[count] = 1; ++count; }"
            , "    return (int)count;"
            , "}"
            , "void f(void) { uint8_t buf[64]; const int n = fill(buf, sizeof(buf)); if (n < 0) { return; } use(buf, n); }"
            ] `shouldBeShort` ["signed count to int, most 4294967295"]

        it "knows a buffer a function gives back through an out-parameter has as many elements as it returns" $
            [ useDecl
            , "static int get(uint8_t **out) { uint8_t *tmp = (uint8_t *)calloc(4, 1); if (tmp == nullptr) { return 0; } *out = tmp; return 4; }"
            , "void f(void) { uint8_t *xs = nullptr; const int n = get(&xs); if (n <= 0) { return; } use(xs, n); free(xs); }"
            ] `shouldBeShort` []

        it "doesn't know a buffer a function gives back through an out-parameter has more elements than it made" $
            [ useDecl
            , "static int get(uint8_t **out) { uint8_t *tmp = (uint8_t *)calloc(4, 1); if (tmp == nullptr) { return 0; } *out = tmp; return 5; }"
            , "void f(void) { uint8_t *xs = nullptr; const int n = get(&xs); if (n <= 0) { return; } use(xs, n); free(xs); }"
            ] `shouldBeShort` ["use#1 vs #2: unknown, up to 5"]

        it "forgets what the left side of && and || tested where the right side changes it" $ do
            let conn body =
                    [ "typedef struct Conn { uint32_t count; int other; int xs[8]; } Conn;"
                    , "static bool grow(Conn *c) { c->count = 100; return true; }"
                    , "static bool touch(Conn *c) { c->other = 1; return true; }"
                    , "int f(Conn *c) { " <> body <> " }"
                    ]
            conn "if (c->count < 8 && grow(c)) { return c->xs[c->count]; } return 0;" `shouldBeShort` ["index c->xs[c->count]: has 8, 100..100"]
            conn "if (c->count >= 8 || !grow(c)) { return 0; } return c->xs[c->count];" `shouldBeShort` ["index c->xs[c->count]: has 8, 100..100"]
            conn "if (c->count < 8 && touch(c)) { return c->xs[c->count]; } return 0;" `shouldBeShort` []

        it "knows how many elements a field has where a function sets it through its address" $ do
            let array ensure extra =
                    [ "typedef struct Entry { int data; int length; } Entry;"
                    , "typedef struct Conn { Entry *sent; Entry *received; } Conn;"
                    , "static bool ensure(Entry **array) { " <> ensure <> " }"
                    , "int add(Conn *c, uint32_t id) { if (!ensure(&c->sent)) { return -1; } return c->sent[id % 8].length; }"
                    , "int look(const Conn *c, uint32_t id) { if (c->sent == nullptr) { return -1; } return c->sent[id % 8].length; }"
                    , "bool other(Conn *c) { return ensure(&c->received); }"
                    ] ++ extra
                short size = replicate 2 ("index c->sent[id % 8]: " <> size <> ", 0..7")
            array "if (*array == nullptr) { *array = (Entry *)calloc(8, sizeof(Entry)); } return *array != nullptr;" [] `shouldBeShort` []
            array "if (*array != nullptr) { return true; } Entry *made = (Entry *)calloc(8, sizeof(Entry)); if (made == nullptr) { return false; } *array = made; return true;" [] `shouldBeShort` []
            array "if (*array == nullptr) { *array = (Entry *)calloc(7, sizeof(Entry)); } return *array != nullptr;" [] `shouldBeShort` short "has 7"
            array "Entry **const same = array; *same = (Entry *)calloc(7, sizeof(Entry)); return *array != nullptr;" [] `shouldBeShort` short "unknown"
            array "*array = (Entry *)calloc(8, sizeof(Entry)); return *array != nullptr;"
                ["void set(Conn *c, Entry *e) { c->sent = e; }"] `shouldBeShort` ["index c->sent[id % 8]: has 1, 0..7"]

        it "keeps a buffer's size at least what's known to be at most what it was, when that changes" $
            [ useDecl
            , "bool more(void);"
            , "static int get(uint8_t **out) {"
            , "    int count = 0;"
            , "    while (more() && count < 100) { ++count; }"
            , "    uint8_t *tmp = (uint8_t *)calloc((size_t)count, sizeof(uint8_t));"
            , "    if (tmp == nullptr) { return 0; }"
            , "    int i = 0;"
            , "    while (more() && i < count) { tmp[i] = 1; ++i; }"
            , "    count = i;"
            , "    *out = tmp;"
            , "    return count;"
            , "}"
            , "void f(void) { uint8_t *xs = nullptr; const int n = get(&xs); if (n <= 0) { return; } use(xs, n); free(xs); }"
            ] `shouldBeShort` []

        it "knows a buffer given back through calls that pass on where to put it has as many elements as they return" $
            [ useDecl
            , "typedef int get_cb(uint8_t **out);"
            , "static int os_get(uint8_t **out) { uint8_t *tmp = (uint8_t *)calloc(4, 1); if (tmp == nullptr) { return 0; } *out = tmp; return 4; }"
            , "typedef struct Funcs { get_cb *get; } Funcs;"
            , "static const Funcs os_funcs = { os_get };"
            , "const Funcs *funcs(void) { return &os_funcs; }"
            , "int ns_get(const Funcs *f, uint8_t **out) { return f->get(out); }"
            , "int lookup(const Funcs *f, uint8_t **res) { uint8_t *xs = nullptr; const int rc = ns_get(f, &xs); if (rc <= 0) { return -1; } *res = xs; return rc; }"
            , "void g(const Funcs *f) { uint8_t *xs = nullptr; const int n = lookup(f, &xs); if (n < 1) { return; } use(xs, n); free(xs); }"
            ] `shouldBeShort` []

        it "knows a buffer given back through a callback has as many elements as it returns, also where one function gives none" $ do
            let lookups other =
                    [ useDecl
                    , "typedef int get_cb(uint8_t **out);"
                    , "static int os_get(uint8_t **out) { uint8_t *tmp = (uint8_t *)calloc(4, 1); if (tmp == nullptr) { return 0; } *out = tmp; return 4; }"
                    , "typedef struct Funcs { get_cb *get; } Funcs;"
                    , "static const Funcs os_funcs = { os_get };"
                    , "const Funcs *funcs(void) { return &os_funcs; }"
                    , "static int other_get(uint8_t **out) { " <> other <> " }"
                    , "static const Funcs other_funcs = { other_get };"
                    , "const Funcs *others(void) { return &other_funcs; }"
                    , "void g(const Funcs *f) { uint8_t *xs = nullptr; const int n = f->get(&xs); if (n < 1) { return; } use(xs, n); free(xs); }"
                    ]
            lookups "return 0;" `shouldBeShort` []
            lookups "return -1;" `shouldBeShort` []
            lookups "return 3;" `shouldBeShort` ["use#1 vs #2: unknown, up to 4"]

        it "accepts a length a function returns, at most a size it's given that its type holds" $
            [ useDecl
            , "int32_t check(size_t length, uint16_t stored) { if (stored > length) { return -1; } return stored; }"
            , "void f(uint16_t stored) { uint8_t buf[64]; const int32_t n = check(sizeof(buf), stored); if (n == -1) { return; } use(buf, n); }"
            ] `shouldBeShort` []

        it "doesn't take a function to fail only with what it returns below 0 on purpose" $
            [ useDecl
            , "int32_t check(size_t length, uint16_t stored, int32_t other) { if (stored > length) { return other; } return stored; }"
            , "void f(uint16_t stored, int32_t other) { uint8_t buf[64]; const int32_t n = check(sizeof(buf), stored, other); if (n == -1) { return; } use(buf, n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 64, up to 65535", "unsigned n to uint16_t, least -2147483648"]

        it "accepts the smaller of 2 lengths" $
            [ "uint16_t min_u16(uint16_t a, uint16_t b) { return a < b ? a : b; }"
            , "void f(const uint8_t *data, uint16_t length) { uint8_t buf[16]; memcpy(buf, data, min_u16(length, sizeof(buf))); }"
            ] `shouldBeShort` []

        it "reports a length a function returns that's more than what it's given" $
            [ useDecl
            , "static int more(uint16_t length) { return length + 1; }"
            , "void f(const uint8_t *data, uint16_t length) { use(data, more(length)); }"
            ] `shouldBeShort` ["use#1 vs #2: has 0, up to 65535"]

        it "reports a length that wraps from below 0" $
            [ useDecl
            , "void f(const uint8_t *data, size_t length) { use(data, length - 1); }"
            ] `shouldBeShort` ["use#1 vs #2: has 0, up to 65535"]

    describe "counts passed with arrays" $ do
        let sanctions =
                [ "typedef struct Sanction { uint8_t sig[64]; } Sanction;"
                , "static bool hash(const Sanction *sanctions, uint32_t version, uint16_t num_sanctions, uint8_t *out) {"
                , "    for (uint16_t i = 0; i < num_sanctions; ++i) { out[0] ^= sanctions[i].sig[0]; }"
                , "    return version != 0;"
                , "}"
                ]
        it "takes num_x for x's count wherever it is" $
            (sanctions ++ [ "bool f(const Sanction s[4], uint8_t out[1]) { return hash(s, 1, 4, out); }" ]) `shouldBeShort` []

        it "and checks it where it's called" $
            (sanctions ++ [ "bool f(const Sanction s[4], uint8_t out[1]) { return hash(s, 1, 5, out); }" ]) `shouldBeShort` ["hash#1 vs #3: has 4, up to 5"]

        it "doesn't take a length after an array of a fixed size as its size" $
            [ "static bool check(const uint8_t password[32], const uint8_t stored[32], uint16_t length) {"
            , "    if (length > 32) { return false; }"
            , "    return memcmp(stored, password, length) == 0;"
            , "}"
            , "bool f(const uint8_t *data, uint16_t data_length, const uint8_t stored[32]) {"
            , "    if (data_length < 36) { return false; }"
            , "    uint16_t length;"
            , "    net_unpack_u16(data, &length);"
            , "    return check(data + 4, stored, length);"
            , "}"
            ] `shouldBeShort` []

        it "pairs an array with the most it may hold wherever that comes" $
            [ "typedef struct Entry { uint8_t type; } Entry;"
            , "static uint32_t fill(Entry entries[], const uint8_t *flags, uint32_t max_entries, uint32_t n) {"
            , "    uint32_t count = 0;"
            , "    for (uint32_t i = 0; i < n && count < max_entries; ++i) { entries[count].type = flags[0]; ++count; }"
            , "    return count;"
            , "}"
            , "uint32_t f(const uint8_t flags[1]) { Entry e[4]; return fill(e, flags, 4, 9); }"
            ] `shouldBeShort` []

        it "pairs an array with the most it may hold after it" $
            [ "static uint32_t fill(uint32_t results[], uint32_t max_results, uint32_t n) {"
            , "    uint32_t count = 0;"
            , "    for (uint32_t i = 0; i < n && count < max_results; ++i) { results[count] = i; ++count; }"
            , "    return count;"
            , "}"
            , "uint32_t f(void) { uint32_t r[4]; return fill(r, 4, 9); }"
            , "uint32_t g(void) { uint32_t r[4]; return fill(r, 8, 9); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 4, up to 8"]

        let items =
                [ "typedef struct Item { uint8_t key[32]; uint32_t n; } Item;"
                , "void use_items(const Item *items, uint16_t num_items);"
                , "void use_counted(const Item *items, uint16_t items_count);"
                ]
        it "reports an array with fewer elements than the count passed with it" $
            (items ++
            [ "void f(void) { Item items[4]; use_items(items, 8); use_counted(items, 8); }"
            ]) `shouldBeShort` ["use_items#1 vs #2: has 4, up to 8", "use_counted#1 vs #2: has 4, up to 8"]

        it "accepts an array and its count passed on, from parameters or fields" $
            (items ++
            [ "typedef struct List { Item *items; uint16_t num_items; } List;"
            , "void f(const Item *items, uint16_t num_items) { use_items(items, num_items); }"
            , "void g(const List *list) { use_items(list->items, list->num_items); }"
            ]) `shouldBeShort` []

        it "doesn't take a bare size next to a pointer to a struct as its count" $
            [ "typedef struct Node { struct Node *next; uint16_t size; } Node;"
            , "void f(Node *n, Node *m) { n->next = m; }"
            ] `shouldBeShort` []

        it "doesn't take a count of what isn't known as bytes" $
            [ "void use_any(const void *arr, uint32_t arr_count);"
            , "void f(void) { uint8_t buf[4]; use_any(buf, 8); }"
            ] `shouldBeShort` []

    describe "arrays with room for more than they hold" $ do
        let list =
                [ "typedef struct Memory Memory;"
                , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
                , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
                , "typedef struct Item { int x; } Item;"
                , "typedef struct List { const Memory *mem; Item *items; uint32_t items_count; uint32_t items_capacity; } List;"
                , "bool add(List *l, int x) {"
                , "  if (l->items_count == l->items_capacity) {"
                , "    if (l->items_capacity >= 1000) { return false; }"
                , "    const uint32_t new_capacity = l->items_capacity + 8;"
                , "    Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, new_capacity, sizeof(Item));"
                , "    if (tmp == nullptr) { return false; }"
                , "    l->items = tmp;"
                , "    l->items_capacity = new_capacity;"
                , "  }"
                , "  l->items[l->items_count].x = x;"
                , "  ++l->items_count;"
                , "  return true;"
                , "}"
                , "int get(const List *l, uint32_t i) { if (i >= l->items_count) { return 0; } return l->items[i].x; }"
                ]
        it "knows an array has room for its capacity, and holds at most that many" $
            list `shouldBeShort` []

        it "gives a static function an index below the count for an array of the capacity" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4)"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Watch { uint32_t backend_index; int sock; } Watch;"
            , "typedef struct Pfd { int fd; int events; } Pfd;"
            , "typedef struct Back { Watch *_Nullable *_Nullable watches; Pfd *_Nullable pfds; uint32_t watches_count; uint32_t watches_capacity; const Memory *_Nonnull mem; } Back;"
            , "static bool back_reserve(Back *_Nonnull b) { if (b->watches_count >= 65536) { return false; } if (b->watches_count < b->watches_capacity) { return true; } const uint32_t new_capacity = b->watches_capacity == 0 ? 8 : b->watches_capacity * 2; Watch **new_watches = (Watch **)mem_vrealloc(b->mem, b->watches, new_capacity, sizeof(Watch *)); if (new_watches == nullptr) { return false; } b->watches = new_watches; Pfd *new_pfds = (Pfd *)mem_vrealloc(b->mem, b->pfds, new_capacity, sizeof(Pfd)); if (new_pfds == nullptr) { return false; } b->pfds = new_pfds; b->watches_capacity = new_capacity; return true; }"
            , "static void back_set(Back *_Nonnull b, uint32_t index, int sock) { Pfd *pfd = &b->pfds[index]; pfd->fd = sock; pfd->events = 0; }"
            , "static bool back_add(Back *_Nonnull b, Watch *_Nonnull watch, int sock) { if (!back_reserve(b)) { return false; } const uint32_t index = b->watches_count; watch->backend_index = index; b->watches[index] = watch; ++b->watches_count; back_set(b, index, sock); return true; }"
            , "static bool back_mod(Back *_Nonnull b, const Watch *_Nonnull watch, int sock) { const uint32_t index = watch->backend_index; if (index >= b->watches_count) { return false; } back_set(b, index, sock); return true; }"
            , "bool back_use(Back *_Nonnull b, Watch *_Nonnull watch, int sock, int how) { return how != 0 ? back_add(b, watch, sock) : back_mod(b, watch, sock); }"
            , "Back *_Nullable back_new(const Memory *_Nonnull mem) { Back *b = (Back *)calloc(1, sizeof(Back)); if (b == nullptr) { return nullptr; } b->mem = mem; return b; }"
            ] `shouldBeShort` []

        it "reports the index of such a function where a caller doesn't test it" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4)"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Watch { uint32_t backend_index; int sock; } Watch;"
            , "typedef struct Pfd { int fd; int events; } Pfd;"
            , "typedef struct Back { Watch *_Nullable *_Nullable watches; Pfd *_Nullable pfds; uint32_t watches_count; uint32_t watches_capacity; const Memory *_Nonnull mem; } Back;"
            , "static bool back_reserve(Back *_Nonnull b) { if (b->watches_count >= 65536) { return false; } if (b->watches_count < b->watches_capacity) { return true; } const uint32_t new_capacity = b->watches_capacity == 0 ? 8 : b->watches_capacity * 2; Watch **new_watches = (Watch **)mem_vrealloc(b->mem, b->watches, new_capacity, sizeof(Watch *)); if (new_watches == nullptr) { return false; } b->watches = new_watches; Pfd *new_pfds = (Pfd *)mem_vrealloc(b->mem, b->pfds, new_capacity, sizeof(Pfd)); if (new_pfds == nullptr) { return false; } b->pfds = new_pfds; b->watches_capacity = new_capacity; return true; }"
            , "static void back_set(Back *_Nonnull b, uint32_t index, int sock) { Pfd *pfd = &b->pfds[index]; pfd->fd = sock; pfd->events = 0; }"
            , "static bool back_add(Back *_Nonnull b, Watch *_Nonnull watch, int sock) { if (!back_reserve(b)) { return false; } const uint32_t index = b->watches_count; watch->backend_index = index; b->watches[index] = watch; ++b->watches_count; back_set(b, index, sock); return true; }"
            , "static bool back_mod(Back *_Nonnull b, const Watch *_Nonnull watch, int sock) { const uint32_t index = watch->backend_index; back_set(b, index, sock); return true; }"
            , "bool back_use(Back *_Nonnull b, Watch *_Nonnull watch, int sock, int how) { return how != 0 ? back_add(b, watch, sock) : back_mod(b, watch, sock); }"
            , "Back *_Nullable back_new(const Memory *_Nonnull mem) { Back *b = (Back *)calloc(1, sizeof(Back)); if (b == nullptr) { return nullptr; } b->mem = mem; return b; }"
            ] `shouldBeShort` ["index b->pfds[index]: has 0, 0..65535", "index pfd[0]: has 0, 0..0", "index pfd[0]: has 0, 0..0"]

        it "reports a count that may grow past the capacity" $
            (list ++
            [ "void grow(List *l) { ++l->items_count; }"
            ]) `shouldBeShort` ["l->items_count over l->items_capacity"]

        it "reports a capacity that may shrink below the count" $
            (list ++
            [ "void shrink(List *l) { l->items_capacity = 0; }"
            ]) `shouldBeShort` ["l->items_count over l->items_capacity"]

        let partial =
                [ "typedef struct Memory Memory;"
                , "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
                , "void mem_delete(const Memory *mem, void *p);"
                , "typedef struct Partial { const Memory *mem; uint8_t *data; uint16_t data_length; uint16_t data_wanted; } Partial;"
                , "bool start(Partial *p, uint16_t length) {"
                , "  uint8_t *data = (uint8_t *)mem_balloc(p->mem, length);"
                , "  if (data == nullptr) { return false; }"
                , "  p->data = data;"
                , "  p->data_length = 0;"
                , "  p->data_wanted = length;"
                , "  return true;"
                , "}"
                , "void stop(Partial *p) { mem_delete(p->mem, p->data); p->data = nullptr; p->data_length = 0; p->data_wanted = 0; }"
                ]
        it "takes a buffer's length from what it's allocated with where its name says less" $
            (partial ++
            [ "bool add(Partial *p, const uint8_t *src, uint16_t length) {"
            , "  if (p->data == nullptr || length > p->data_wanted - p->data_length) { return false; }"
            , "  memcpy(p->data + p->data_length, src, length);"
            , "  p->data_length += length;"
            , "  return true;"
            , "}"
            ]) `shouldBeShort` []

        it "reports a length named for a buffer that may grow past what it's allocated with" $
            (partial ++
            [ "void add(Partial *p, uint16_t n) { p->data_length += n; }"
            ]) `shouldBeShort` ["p->data_length over p->data_wanted"]

        let push =
                [ "bool push(List *l, int x) {"
                , "  if (l->items_count >= 1000) { return false; }"
                , "  if (reserve(l, l->items_count + 1) == -1) { return false; }"
                , "  l->items[l->items_count].x = x;"
                , "  ++l->items_count;"
                , "  return true;"
                , "}"
                ]
        it "knows what a function has made sure of where it says it did" $
            (list ++
            [ "static int reserve(List *l, uint32_t num) {"
            , "  if (num <= l->items_capacity) { return 0; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, num, sizeof(Item));"
            , "  if (tmp == nullptr) { return -1; }"
            , "  l->items = tmp;"
            , "  l->items_capacity = num;"
            , "  return 0;"
            , "}"
            ] ++ push) `shouldBeShort` []

        it "doesn't take a function to have made sure of what it hasn't everywhere it says it did" $
            -- push requests up to 1000, so reserve returning 0 for num > 500
            -- does not guarantee capacity on all success paths.
            (list ++
            [ "static int reserve(List *l, uint32_t num) {"
            , "  if (num > 500) { return 0; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, num, sizeof(Item));"
            , "  if (tmp == nullptr) { return -1; }"
            , "  l->items = tmp;"
            , "  l->items_capacity = num;"
            , "  return 0;"
            , "}"
            ] ++ push) `shouldBeShort` ["index l->items[l->items_count]: has 0, 0..999", "l->items_count over l->items_capacity"]

    describe "elements of a size only known when it runs" $ do
        let list stride more =
                [ "typedef struct Memory Memory;"
                , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
                , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
                , "typedef struct List { const Memory *mem; uint32_t n; uint32_t capacity; " <> stride <> " element_size; uint8_t *data; int *ids; } List;"
                , "static bool resize(List *l, uint32_t new_size) {"
                , "  uint8_t *data = (uint8_t *)mem_vrealloc(l->mem, l->data, new_size, l->element_size);"
                , "  if (data == nullptr) { return false; }"
                , "  l->data = data;"
                , "  int *ids = (int *)mem_vrealloc(l->mem, l->ids, new_size, sizeof(int));"
                , "  if (ids == nullptr) {"
                , "    if (new_size < l->capacity) { l->capacity = new_size; }"
                , "    return false;"
                , "  }"
                , "  l->ids = ids;"
                , "  l->capacity = new_size;"
                , "  return true;"
                , "}"
                , "bool add(List *l, uint32_t i) {"
                , "  if (i > l->n || l->n >= 1000) { return false; }"
                , "  if (l->n == l->capacity) {"
                , "    const uint32_t new_capacity = l->n + l->n / 2 + 1;"
                , "    if (!resize(l, new_capacity)) { return false; }"
                , "  }"
                , "  memmove(l->data + (i + 1) * l->element_size, l->data + i * l->element_size, (l->n - i) * l->element_size);"
                , "  memmove(&l->ids[i + 1], &l->ids[i], (l->n - i) * sizeof(int));"
                , "  ++l->n;"
                , "  return true;"
                , "}"
                , "const uint8_t *get(const List *l, uint32_t i) { if (i >= l->n) { return nullptr; } return l->data + l->element_size * i; }"
                ] ++ more
        it "knows a buffer has so many elements of the size a field says" $
            list "uint32_t" [] `shouldBeShort` []

        it "reports a pointer moved past its elements" $
            list "uint32_t"
            [ "const uint8_t *end(const List *l) { return l->data + (l->capacity + 1) * l->element_size; }"
            ] `shouldBeShort` ["past l->data + (l->capacity + 1) * l->element_size: unknown, 0..4294967295"]

        it "reports a length of more elements than there are" $
            list "uint32_t"
            [ "void clear(List *l) { if (l->data != nullptr) { memset(l->data, 0, (l->capacity + 1) * l->element_size); } }"
            ] `shouldBeShort` ["memset#1 vs #3: has 0, up to 1500"]

        it "reports where the size of the elements changes" $
            list "uint32_t"
            [ "void set(List *l, uint32_t size) { l->element_size = size; }"
            ] `shouldBeShort` ["l->data vs l->capacity: unknown, up to 4294967295"]

        it "doesn't take a number that may be less than 0 for the size of an element" $
            list "int32_t" [] `shouldBeShort`
                [ "unsigned l->element_size to uint32_t, least -2147483648"
                , "memmove#1 vs #3: has 0, up to 4294967295"
                , "memmove#2 vs #3: has 0, up to 4294967295"
                , "past l->data + (i + 1) * l->element_size: has 0, 0..4294967295"
                , "past l->data + i * l->element_size: has 0, 0..4294967295"
                , "past l->data + l->element_size * i: has 0, 0..4294967295"
                ]

    describe "lookup tables" $ do
        let items more =
                [ "typedef struct Memory Memory;"
                , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
                , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
                , "typedef struct Table { uint32_t n; uint8_t keys[16]; int ids[16]; } Table;"
                , "int table_find(const Table *t, uint8_t key) {"
                , "  for (uint32_t i = 0; i < t->n && i < 16; ++i) { if (t->keys[i] == key) { return t->ids[i]; } }"
                , "  return -1;"
                , "}"
                , "bool table_add(Table *t, uint8_t key, int id) {"
                , "  if (t->n >= 16) { return false; }"
                , "  t->keys[t->n] = key;"
                , "  t->ids[t->n] = id;"
                , "  ++t->n;"
                , "  return true;"
                , "}"
                , "typedef struct Item { int x; } Item;"
                , "typedef struct Items { const Memory *mem; Item *items; uint32_t items_capacity; Table lookup; } Items;"
                , "static int grow(Items *s, uint32_t num) {"
                , "  if (num <= s->items_capacity) { return 0; }"
                , "  Item *tmp = (Item *)mem_vrealloc(s->mem, s->items, num, sizeof(Item));"
                , "  if (tmp == nullptr) { return -1; }"
                , "  s->items = tmp;"
                , "  s->items_capacity = num;"
                , "  return 0;"
                , "}"
                , "int get(const Items *s, uint8_t key) {"
                , "  const int i = table_find(&s->lookup, key);"
                , "  if (i == -1) { return 0; }"
                , "  return s->items[i].x;"
                , "}"
                ] ++ more
            add index =
                [ "int add(Items *s, uint8_t key, uint32_t index) {"
                , "  if (index >= 1000) { return -1; }"
                , "  if (grow(s, index + 1) == -1) { return -1; }"
                , "  if (!table_add(&s->lookup, key, " <> index <> ")) { return -1; }"
                , "  s->items[index].x = 0;"
                , "  return 0;"
                , "}"
                ]
        it "knows what a lookup table gives back is an index into the buffer it was put in for" $
            items (add "(int)index") `shouldBeShort` []

        it "reports a number put in a lookup table that may be out of bounds of the buffer" $
            items (add "(int)index + 1") `shouldBeShort` ["(int)index + 1 into s->items in s->lookup: 1..1000"]

        it "reports a buffer that may get smaller while a lookup table holds indices into it" $
            items (add "(int)index" ++ [ "void shrink(Items *s) { s->items_capacity = 0; }" ])
                `shouldBeShort` ["s->items_capacity shrinks under s->lookup for s->items"]

        let counted beforeClear =
                [ "typedef struct Table { uint32_t n; uint32_t capacity; int *ids; } Table;"
                , "int table_find(const Table *t, uint32_t k) { if (t->ids == nullptr || k >= t->n) { return -1; } return t->ids[k]; }"
                , "bool table_add(Table *t, int id) { if (t->ids == nullptr || t->n >= t->capacity) { return false; } t->ids[t->n] = id; ++t->n; return true; }"
                , "void table_clear(Table *t) { t->n = 0; }"
                , "bool table_init(Table *t, uint32_t capacity) {"
                , "  int *ids = (int *)calloc(capacity, sizeof(int));"
                , "  if (ids == nullptr) { return false; }"
                , "  t->ids = ids;"
                , "  t->n = 0;"
                , "  t->capacity = capacity;"
                , "  return true;"
                , "}"
                , "typedef struct Item { int x; } Item;"
                , "typedef struct Items { Item *items; uint32_t items_count; Table lookup; } Items;"
                , "int get(const Items *s, uint32_t k) { const int i = table_find(&s->lookup, k); if (i == -1 || s->items == nullptr) { return 0; } return s->items[i].x; }"
                , "bool add(Items *s, uint32_t index) { if (s->items == nullptr || index >= s->items_count) { return false; } return table_add(&s->lookup, (int)index); }"
                , "void drop(Items *s) { " <> beforeClear <> " s->items_count = 0; }"
                ]
        it "reports a count that may get smaller under a table that counts what it holds" $
            counted "" `shouldBeShort` ["s->items_count shrinks under s->lookup for s->items"]

        it "lets the count get smaller where the table was emptied" $
            counted "table_clear(&s->lookup);" `shouldBeShort` []

        it "reports it where something was put in the table since" $
            counted "table_clear(&s->lookup); table_add(&s->lookup, 0);" `shouldBeShort` ["0 into s->items in s->lookup: 0..0", "s->items_count shrinks under s->lookup for s->items"]

        it "reports a lookup table given to a function that may put anything in it" $
            items (add "(int)index" ++
            [ "void scribble(Table *t) { t->ids[0] = 99; }"
            , "void f(Items *s) { scribble(&s->lookup); }"
            ]) `shouldBeShort` ["s->lookup for s->items not followed through scribble"]

        it "reports a lookup table of a struct in another given to a function that may put anything in it" $
            items (add "(int)index" ++
            [ "void scribble(Table *t) { t->ids[0] = 99; }"
            , "typedef struct Outer { Items items; } Outer;"
            , "void f(Outer *o) { scribble(&o->items.lookup); }"
            ]) `shouldBeShort` ["o->items.lookup for o->items.items not followed through scribble"]

        it "reports a lookup table whose address is kept" $
            items (add "(int)index" ++
            [ "void f(Items *s) { Table *t = &s->lookup; table_add(t, 1, 99); }"
            ]) `shouldBeShort` ["s->lookup for s->items not followed"]

        let written = ["s->lookup for s->items not followed"]
            lent more = items (add "(int)index" ++ more)
        it "reports a write through a pointer to the numbers in a lookup table" $
            lent [ "void f(Items *s) { int *ids = s->lookup.ids; ids[0] = 99; }" ] `shouldBeShort` written

        it "reports the numbers in a lookup table given to a function that writes them" $
            lent
            [ "static void set(int d[16]) { d[0] = 99; }"
            , "void f(Items *s) { set(s->lookup.ids); }"
            ] `shouldBeShort` written

        it "reports the address of one number in a lookup table" $
            lent
            [ "static void set(int *d) { *d = 99; }"
            , "void f(Items *s) { set(&s->lookup.ids[0]); }"
            ] `shouldBeShort` written

        it "reports a lookup table that an initialiser fills or copies" $ do
            lent [ "void f(Items *s) { const Items i = {s->mem, nullptr, 0, {1, {3}, {99}}}; *s = i; }" ] `shouldBeShort` ["i.lookup for i.items not followed"]
            lent [ "void f(Items *s) { const Items i = {s->mem, nullptr, 0, s->lookup}; *s = i; }" ] `shouldBeShort` ["i.lookup for i.items not followed"]

        it "allows an initialiser that leaves it empty" $
            lent [ "void f(Items *s) { const Items i = {s->mem}; *s = i; }" ] `shouldBeShort` []

        it "reports bytes written over the numbers in a lookup table" $ do
            lent [ "void f(Items *s) { memset(s->lookup.ids, 0x7f, 64); }" ] `shouldBeShort` written
            lent [ "void f(Items *s, const uint8_t d[64]) { memcpy(s->lookup.ids, d, 64); }" ] `shouldBeShort` written

        it "reports a number in a lookup table counted up" $
            lent [ "void f(Items *s) { if (s->lookup.ids[0] < 99) { ++s->lookup.ids[0]; } }" ] `shouldBeShort` written

        it "accepts reading the numbers in a lookup table" $
            lent
            [ "int f(const Items *s) { int ids[16]; memcpy(ids, s->lookup.ids, 64); return ids[0] == s->lookup.ids[1] ? 1 : 0; }"
            ] `shouldBeShort` []

        it "doesn't take numbers from a lookup table nothing indexes a buffer with as indices" $
            items
            [ "typedef struct Other { Item *items; uint32_t items_capacity; Table lookup; } Other;"
            , "void f(Other *o) { table_add(&o->lookup, 1, 99); }"
            , "int g(const Other *o) { return table_find(&o->lookup, 1); }"
            ] `shouldBeShort` []

    describe "how much of a buffer is sent" $ do
        let con more =
                [ "typedef struct Con { uint8_t last_packet[64]; uint16_t last_packet_length; uint16_t last_packet_sent; } Con;"
                , "int put(const uint8_t *data, uint16_t length) { if (length > 8) { return 8; } return length; }"
                , "int flush(Con *con) {"
                , "  if (con->last_packet_length == 0) { return 0; }"
                , "  const uint16_t left = con->last_packet_length - con->last_packet_sent;"
                , "  const int len = put(con->last_packet + con->last_packet_sent, left);"
                , "  if (len <= 0) { return -1; }"
                , "  if (len == left) { con->last_packet_length = 0; con->last_packet_sent = 0; return 0; }"
                , "  con->last_packet_sent += len;"
                , "  return -1;"
                , "}"
                , "void queue(Con *con, const uint8_t *data, uint16_t length) {"
                , "  if (length > 64) { return; }"
                , "  memcpy(con->last_packet, data, length);"
                , "  con->last_packet_length = length;"
                , "  con->last_packet_sent = 0;"
                , "}"
                ] ++ more
        it "knows what's sent of a buffer is at most its length" $
            con [] `shouldBeShort` []

        it "reports what's sent going past the length" $
            con [ "void skip(Con *con) { ++con->last_packet_sent; }" ]
                `shouldBeShort` ["con->last_packet_sent over con->last_packet_length"]

        it "knows it of a buffer allocated as long as its length" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
            , "void *mem_balloc(const Memory *mem, uint32_t size) { return malloc(size); }"
            , "typedef struct Item { struct Item *next; uint16_t size; uint16_t sent; uint8_t *data; } Item;"
            , "int put(const uint8_t *data, uint16_t length) { if (length > 8) { return 8; } return length; }"
            , "Item *make(const Memory *mem, uint16_t size) {"
            , "  Item *it = (Item *)mem_balloc(mem, sizeof(Item));"
            , "  if (it == nullptr) { return nullptr; }"
            , "  uint8_t *data = (uint8_t *)mem_balloc(mem, size);"
            , "  if (data == nullptr) { return nullptr; }"
            , "  it->data = data;"
            , "  it->size = size;"
            , "  it->next = nullptr;"
            , "  it->sent = 0;"
            , "  return it;"
            , "}"
            , "bool flush(Item *it) {"
            , "  const uint16_t left = it->size - it->sent;"
            , "  const int len = put(it->data + it->sent, left);"
            , "  if (len != left) { if (len > 0) { it->sent += len; } return false; }"
            , "  return true;"
            , "}"
            ] `shouldBeShort` []

        it "has a static function's callers give it what's sent at most the length" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
            , "void *mem_balloc(const Memory *mem, uint32_t size) { return malloc(size); }"
            , "typedef struct Item { uint16_t size; uint16_t sent; uint8_t *data; } Item;"
            , "int put(const uint8_t *_Nonnull data, uint16_t length) { if (length > 8) { return 8; } return length; }"
            , "static bool add(const Memory *mem, Item *_Nonnull it, const uint8_t *_Nonnull p, uint16_t size, uint16_t sent) {"
            , "  uint8_t *data = (uint8_t *)mem_balloc(mem, size);"
            , "  if (data == nullptr) { return false; }"
            , "  memcpy(data, p, size);"
            , "  it->data = data;"
            , "  it->size = size;"
            , "  it->sent = sent;"
            , "  return true;"
            , "}"
            , "bool right(const Memory *mem, Item *_Nonnull it, const uint8_t p[4]) {"
            , "  int len = put(p, 4);"
            , "  if (len <= 0) { len = 0; }"
            , "  return add(mem, it, p, 4, len);"
            , "}"
            , "bool wrong(const Memory *mem, Item *_Nonnull it, const uint8_t p[4]) { return add(mem, it, p, 4, 5); }"
            ] `shouldBeShort` ["add 1*#4 -1*#5 0, least -1"]

        it "doesn't pair a buffer with a length put in without it" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
            , "void *mem_balloc(const Memory *mem, uint32_t size) { return malloc(size); }"
            , "typedef struct Buf { uint8_t *data; uint32_t data_n; } Buf;"
            , "bool set(const Memory *mem, Buf *b, const uint8_t *data, uint32_t length) {"
            , "  uint8_t *d = (uint8_t *)mem_balloc(mem, length);"
            , "  if (d == nullptr) { return false; }"
            , "  memcpy(d, data, length);"
            , "  b->data = d;"
            , "  b->data_n = length;"
            , "  return true;"
            , "}"
            , "void set_n(Buf *b, uint32_t n) { b->data_n = n; }"
            ] `shouldBeShort` []

    describe "what fields are given" $ do
        let item =
                [ "typedef struct Item { uint16_t n; } Item;"
                , "void use(const uint8_t *data, uint16_t length);"
                , "void set(Item *it, uint16_t v) { if (v > 16) { return; } it->n = v; }"
                , "void f(const Item *it) { uint8_t buf[16]; use(buf, it->n); }"
                ]
            unknown = ["use#1 vs #2: has 16, up to 65535"]
        it "knows a field is only ever given what's stored in it" $
            item `shouldBeShort` []

        it "knows a count kept below a number it's compared with stays below it" $
            [ "typedef struct List { uint32_t num; } List;"
            , "typedef struct Other { uint32_t num; } Other;"
            , "bool is_used(const List *_Nonnull l, uint32_t i);"
            , "int add(List *_Nonnull l) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < l->num; ++i) { if (!is_used(l, i)) { index = i; break; } }"
            , "  if (index == UINT32_MAX) { if (l->num >= INT32_MAX) { return -1; } index = l->num; }"
            , "  if (index == l->num) { ++l->num; }"
            , "  return index;"
            , "}"
            , "int count(const List *_Nonnull l) { return l->num; }"
            , "void add_other(Other *_Nonnull o) { if (o->num > INT32_MAX) { return; } ++o->num; }"
            , "int count_other(const Other *_Nonnull o) { return o->num; }"
            ] `shouldBeShort` ["signed o->num to int, most 2147483648"]

        it "knows how many elements a pointer field is given in an initialiser" $
            [ "typedef struct Cmp { int32_t n; const uint8_t *key; } Cmp;"
            , "void use(const uint8_t key[32]);"
            , "static void compare(const Cmp *cmp) { use(cmp->key); }"
            , "void f(const uint8_t key[32]) { const Cmp cmp = { 1, key }; compare(&cmp); }"
            , "void g(const uint8_t key[16]) { const Cmp cmp = { 2, key }; compare(&cmp); }"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "knows a signed field only ever given numbers that aren't negative isn't" $
            [ "typedef struct Chat { int number; } Chat;"
            , "void use(uint32_t n);"
            , "void set(Chat *c, int n) { if (n < 0) { return; } c->number = n; }"
            , "void f(const Chat *c) { use(c->number); }"
            ] `shouldBeShort` []

        it "knows a count kept from growing too far" $
            [ "typedef struct List { uint32_t count; } List;"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void add(List *l) { if (l->count >= 16) { return; } ++l->count; }"
            , "void f(const List *l) { uint8_t buf[16]; use(buf, l->count); }"
            ] `shouldBeShort` []

        it "knows a count taken down only when it isn't 0 stays in what it's given" $
            [ "typedef struct List { uint32_t count; } List;"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void add(List *l) { if (l->count >= 16) { return; } ++l->count; }"
            , "void drop(List *l) { if (l->count == 0) { return; } --l->count; }"
            , "void f(const List *l) { uint8_t buf[16]; use(buf, l->count); }"
            ] `shouldBeShort` []

        it "keeps what's known of a count where another is given up on that many calls use" $
            ([ "typedef struct List { uint32_t count; uint32_t other; } List;"
             , "void use(const uint8_t *data, uint32_t length);"
             , "void add(List *l) { if (l->count >= 16) { return; } ++l->count; }"
             , "void drop(List *l) { if (l->count == 0) { return; } --l->count; }"
             , "void f(const List *l) { uint8_t buf[16]; use(buf, l->count); }"
             , "void more(List *l) { if (l->other >= 16) { return; } ++l->other; }"
             , "void less(List *l) { --l->other; }"
             , "static uint32_t get0(const List *l) { return l->other; }"
             ] ++
             [ "static uint32_t get" <> T.pack (show k) <> "(const List *l) { return get" <> T.pack (show (k - 1)) <> "(l); }" | k <- [1 .. 12 :: Int] ] ++
             [ "void h(const List *l) { uint8_t buf[16]; use(buf, get12(l)); }"
             ]) `shouldBeShort` ["use#1 vs #2: has 16, up to 4294967295"]

        it "doesn't take a count taken down past 0 as smaller" $
            [ "typedef struct List { uint32_t count; } List;"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void add(List *l) { if (l->count >= 16) { return; } ++l->count; }"
            , "void drop(List *l) { --l->count; }"
            , "void f(const List *l) { uint8_t buf[16]; use(buf, l->count); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 4294967295"]

        it "doesn't know a field given through its address" $
            (item ++
            [ "void read16(uint16_t *v);"
            , "void g(Item *it) { read16(&it->n); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct given bytes" $
            (item ++
            [ "void g(Item *it, const uint8_t data[8]) { memcpy(it, data, sizeof(Item)); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct passed on as something else" $
            (item ++
            [ "void fill(void *p, size_t n);"
            , "void g(Item *it) { fill(it, sizeof(Item)); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct a function gives bytes through what it's given" $
            (item ++
            [ "static void fill(void *p, size_t n) { memset(p, 0xff, n); }"
            , "void g(Item *it) { fill(it, sizeof(Item)); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct a function stores bytes in" $
            (item ++
            [ "static void poke(uint8_t *p) { p[0] = 0xff; }"
            , "void g(Item *it) { poke((uint8_t *)it); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct converted to bytes elsewhere" $
            (item ++
            [ "void g(Item *it) { uint8_t *b = (uint8_t *)it; b[0] = 0xff; }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct a function stores bytes in through its own pointer" $
            (item ++
            [ "static void poke(void *p) { uint8_t *b = (uint8_t *)p; b[0] = 0xff; }"
            , "void g(Item *it) { poke(it); }"
            ]) `shouldBeShort` unknown

        it "knows a field of a struct kept as a callback's object" $
            (item ++
            [ "static void *kept = nullptr;"
            , "static void keep(void *object) { kept = object; }"
            , "void g(Item *it) { keep(it); }"
            ]) `shouldBeShort` []

        it "knows a field of a struct kept as a callback's object by an initialiser" $
            (item ++
            [ "typedef struct Kept { int n; void *object; } Kept;"
            , "static void keep(Kept *out, void *object) { const Kept k = {0, object}; *out = k; }"
            , "void g(Kept *out, Item *it) { keep(out, it); }"
            ]) `shouldBeShort` []

        it "doesn't know a field of a struct an initialiser makes bytes" $
            (item ++
            [ "typedef struct Kept { int n; uint8_t *bytes; } Kept;"
            , "static void keep(Kept *out, void *object) { const Kept k = {0, object}; *out = k; }"
            , "void poke(Kept *k) { k->bytes[0] = 0xff; }"
            , "void g(Kept *out, Item *it) { keep(out, it); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct kept for a callback that writes bytes through it" $
            (item ++
            [ "typedef void object_cb(void *object);"
            , "typedef struct Later { object_cb *cb; void *object; } Later;"
            , "static void wipe(void *object) { memset(object, 0xff, 1); }"
            , "void later(Later *l, Item *it) { l->cb = &wipe; l->object = it; }"
            , "void fire(const Later *l) { l->cb(l->object); }"
            ]) `shouldBeShort` unknown

        it "knows a field of a struct wiped with zeros" $
            (item ++
            [ "void g(Item *it) { memset(it, 0, sizeof(Item)); }"
            ]) `shouldBeShort` []

        it "knows a field of a struct copied whole through what a function is given" $
            (item ++
            [ "static void set_at(void *arr, const Item *v) { Item *dst = (Item *)arr; *dst = *v; }"
            , "void g(Item *items, const Item *v) { set_at(items, v); }"
            ]) `shouldBeShort` []

        it "knows a field of a struct only given to a function that frees it" $
            (item ++
            [ "static void release(void *p) { free(p); }"
            , "void g(Item *it) { release(it); }"
            ]) `shouldBeShort` []

        it "doesn't know a field of a struct inside one given bytes" $
            (item ++
            [ "typedef struct Outer { Item item; } Outer;"
            , "void g(Outer *o, const uint8_t data[8]) { memcpy(o, data, sizeof(Outer)); }"
            ]) `shouldBeShort` unknown

        it "doesn't know a field of a struct in a union" $
            (item ++
            [ "typedef union Both { Item item; uint32_t word; } Both;"
            ]) `shouldBeShort` unknown

        it "doesn't know a field initialised with something else" $
            (item ++
            [ "static const Item big = {100};"
            , "void g(Item *it) { *it = big; }"
            ]) `shouldBeShort` unknown

        it "knows a field of a struct initialised with zeros" $
            (item ++
            [ "void g(void) { Item it = {0}; set(&it, 3); }"
            ]) `shouldBeShort` []

    describe "fields with lengths" $ do
        it "pairs a field named as the data of something with that something's length" $
            [ "typedef struct Opts { const uint8_t *_Nullable blob_data; size_t blob_length; } Opts;"
            , "int f(const Opts *_Nonnull o) { if (o->blob_data == nullptr || o->blob_length < 8) { return 0; } return memcmp(o->blob_data, \"ABCDEFGH\", 8); }"
            , "int g(const Opts *_Nonnull o) { if (o->blob_data == nullptr || o->blob_length < 7) { return 0; } return memcmp(o->blob_data, \"ABCDEFGH\", 8); }"
            ] `shouldBeShort` ["memcmp#1 vs #3: has 7, up to 8"]

        it "doesn't take what's allocated with a paired buffer to have its length where it's ever made nullptr" $
            [ "typedef struct Opts { const uint8_t *_Nullable blob_data; size_t blob_length; bool owned; uint8_t *_Nullable owned_blob; } Opts;"
            , "bool set(Opts *_Nonnull o, const uint8_t *_Nullable data, size_t length) {"
            , "    if (!o->owned) { o->blob_data = data; o->blob_length = length; return true; }"
            , "    free(o->owned_blob);"
            , "    o->owned_blob = nullptr;"
            , "    if (data == nullptr) { o->blob_data = nullptr; o->blob_length = 0; return true; }"
            , "    uint8_t *copy = (uint8_t *)malloc(length);"
            , "    if (copy == nullptr) { o->blob_data = data; o->blob_length = length; return false; }"
            , "    memcpy(copy, data, length);"
            , "    o->blob_data = copy;"
            , "    o->blob_length = length;"
            , "    o->owned_blob = copy;"
            , "    return true;"
            , "}"
            ] `shouldBeShort` []

        let decls =
                [ "void use(const uint8_t *data, uint16_t length);"
                , "void use_key(const uint8_t key[32]);"
                , "typedef struct Event { uint8_t *data; uint16_t data_length; } Event;"
                , "typedef struct Name { uint16_t name_length; uint8_t name[16]; } Name;"
                , "typedef struct Packet { uint8_t *data; uint16_t length; } Packet;"
                ]
            allocator = "GNU_ALLOC_SIZE(2) void *mem_balloc(const Memory *mem, uint32_t size);"
            unpack =
                [ "typedef struct State { uint8_t name[48]; uint16_t name_len; } State;"
                , "bool read_size(uint32_t *size);"
                , "bool unpack_max(uint8_t *data, uint16_t max_data_length, uint16_t *data_length_ptr) {"
                , "    uint32_t size;"
                , "    if (!read_size(&size) || size > max_data_length) { return false; }"
                , "    *data_length_ptr = size;"
                , "    return true;"
                , "}"
                ]
        it "trusts a buffer field and its length field where they're read" $
            (decls ++
            [ "void f(const Event *e) { use(e->data, e->data_length); }"
            ]) `shouldBeShort` []

        it "trusts an array field and its length field where they're read" $
            (decls ++
            [ "void f(const Name *n) { use(n->name, n->name_length); }"
            ]) `shouldBeShort` []

        it "pairs a length called length with the buffer next to it" $
            (decls ++
            [ "typedef struct Apart { uint8_t *data; uint32_t id; uint16_t length; } Apart;"
            , "void f(const Packet *p, const Apart *a) { use(p->data, p->length); use(a->data, a->length); }"
            ]) `shouldBeShort` ["use#1 vs #2: unknown, up to 65535"]

        it "accepts a buffer stored with its length, in either order" $
            (decls ++
            [ "void f(Event *e, Event *g, uint8_t *data, uint16_t length) {"
            , "    e->data = data;"
            , "    e->data_length = length;"
            , "    g->data_length = length;"
            , "    g->data = data;"
            , "}"
            ]) `shouldBeShort` []

        it "reports a buffer stored with a length it doesn't have" $
            (decls ++
            [ "void f(Event *e, uint8_t buf[16]) {"
            , "    e->data = buf;"
            , "    e->data_length = 32;"
            , "}"
            ]) `shouldBeShort` ["e->data vs e->data_length: has 16, up to 32"]

        it "reports a length stored that its array doesn't have" $
            (decls ++
            [ "void f(Name *n, uint16_t length) { n->name_length = length; }"
            , "int g(Name *n, uint16_t length) {"
            , "    if (length > sizeof(n->name)) { return -1; }"
            , "    n->name_length = length;"
            , "    return 0;"
            , "}"
            ]) `shouldBeShort` ["n->name vs n->name_length: has 16, up to 65535"]

        it "accepts a buffer emptied with nullptr" $
            (decls ++
            [ "void f(Event *e, uint8_t *data, uint16_t length) {"
            , "    if (e->data != nullptr) {"
            , "        e->data = nullptr;"
            , "        e->data_length = 0;"
            , "    }"
            , "    if (length == 0) { return; }"
            , "    e->data = data;"
            , "    e->data_length = length;"
            , "}"
            ]) `shouldBeShort` []

        let siblings =
                [ "GNU_ALLOC_SIZE(2, 3) void *mem_valloc(const Memory *mem, uint32_t nmemb, uint32_t size);"
                , "void mem_delete(const Memory *mem, void *p);"
                , "int new_sock(uint32_t i) { return i % 2 == 0 ? -1 : 3; }"
                , "typedef struct Watch { int sock; } Watch;"
                , "typedef struct Server { int *socks; Watch **watches; uint32_t num_socks; } Server;"
                , "bool make(const Memory *mem, Server *s, uint32_t n) {"
                , "    int *socks = (int *)mem_valloc(mem, n, sizeof(int));"
                , "    Watch **watches = (Watch **)mem_valloc(mem, n, sizeof(Watch *));"
                , "    if (socks == nullptr || watches == nullptr) { mem_delete(mem, socks); mem_delete(mem, watches); return false; }"
                , "    s->socks = socks;"
                , "    s->watches = watches;"
                , "    s->num_socks = 0;"
                , "    for (uint32_t i = 0; i < n; ++i) {"
                , "        const int sock = new_sock(i);"
                , "        if (sock < 0) { continue; }"
                , "        s->socks[s->num_socks] = sock;"
                , "        ++s->num_socks;"
                , "    }"
                , "    return true;"
                , "}"
                , "Watch *get(const Server *s, uint32_t i) { if (i >= s->num_socks) { return nullptr; } return s->watches[i]; }"
                ]
        it "pairs an array allocated with as many elements as a counted one with that count too" $
            siblings `shouldBeShort` []

        it "reports a count made larger than an array allocated with its counted one" $
            (siblings ++
            [ "void set(Server *s) { s->num_socks = 4; }"
            ]) `shouldBeShort` ["s->socks vs s->num_socks: has 0, up to 4", "s->watches vs s->num_socks: has 0, up to 4"]

        it "checks a pair where a call can see it" $
            (decls ++
            [ "void g(Event *e);"
            , "void f(Event *e, uint8_t buf[16]) {"
            , "    e->data = buf;"
            , "    g(e);"
            , "}"
            ]) `shouldBeShort` ["e->data vs e->data_length: has 16, up to 65535"]

        it "doesn't check a pair at a call that is only given the buffer" $
            (decls ++
            [ "void f(Event *e, uint8_t buf[16]) {"
            , "    e->data = buf;"
            , "    fill(e->data);"
            , "    e->data_length = 16;"
            , "}"
            ]) `shouldBeShort` []

        it "keeps what's known of a length across a call that only stores its buffer" $
            (decls ++
            [ "void set(Event *e, uint8_t buf[65535]) { e->data = buf; }"
            , "void f(Event *e, uint8_t buf[65535]) {"
            , "    if (e->data_length > 16) { return; }"
            , "    set(e, buf);"
            , "    uint8_t copy[16];"
            , "    use(copy, e->data_length);"
            , "}"
            ]) `shouldBeShort` []

        it "checks a local struct's pair where it's passed" $
            (decls ++
            [ "void send(const Packet *p);"
            , "void f(uint8_t buf[16]) {"
            , "    Packet p;"
            , "    p.data = buf;"
            , "    p.length = 32;"
            , "    send(&p);"
            , "}"
            ]) `shouldBeShort` ["p.data vs p.length: has 16, up to 32"]

        it "reports a length field read by a call until it's checked" $
            (decls ++
            [ "void read_u16(uint16_t *value);"
            , "void f(Name *n) { read_u16(&n->name_length); }"
            , "void g(Name *n) {"
            , "    read_u16(&n->name_length);"
            , "    if (n->name_length > 16) { n->name_length = 16; }"
            , "}"
            ]) `shouldBeShort` ["n->name vs n->name_length: has 16, up to 65535"]

        it "pairs a field with the count it's made with and kept in" $
            [ "typedef struct Queue { int **queue; uint32_t size; uint32_t capacity; uint16_t bottom; } Queue;"
            , "Queue *queue_new(unsigned int capacity) {"
            , "    unsigned int size = 1;"
            , "    while (size <= capacity) { size *= 2; }"
            , "    Queue *q = (Queue *)calloc(1, sizeof(Queue));"
            , "    if (q == nullptr) { return nullptr; }"
            , "    int **queue = (int **)calloc(size, sizeof(int *));"
            , "    if (queue == nullptr) { free(q); return nullptr; }"
            , "    q->queue = queue;"
            , "    q->size = size;"
            , "    q->capacity = capacity;"
            , "    return q;"
            , "}"
            , "void queue_clear(Queue *q, uint16_t top) { while (q->bottom != top) { if (q->size == 0) { return; } const size_t idx = q->bottom % q->size; q->queue[idx] = nullptr; ++q->bottom; } }"
            ] `shouldBeShort` []

        it "doesn't pair a field with a count it's made with but not kept in" $
            [ "typedef struct Queue { int **queue; uint32_t size; } Queue;"
            , "bool queue_init(Queue *q, uint32_t size) {"
            , "    int **queue = (int **)calloc(size, sizeof(int *));"
            , "    if (queue == nullptr) { return false; }"
            , "    q->queue = queue;"
            , "    q->size = size + 1;"
            , "    return true;"
            , "}"
            , "void queue_clear(Queue *q, uint16_t bottom) { if (q->size == 0) { return; } const size_t idx = bottom % q->size; q->queue[idx] = nullptr; }"
            ] `shouldBeShort` ["index q->queue[idx]: has 0, 0..65535"]

        it "trusts what out-parameters for a buffer and its length are given" $
            (decls ++
            [ "typedef struct Event32 { uint8_t *data; uint32_t data_length; } Event32;"
            , "bool unpack(uint8_t **data_ptr, uint32_t *data_length_ptr);"
            , "bool f(Event32 *e) { return unpack(&e->data, &e->data_length); }"
            ]) `shouldBeShort` []

        it "checks what out-parameters for a buffer and its length are given" $
            (decls ++
            [ "bool unpack(uint8_t **data_ptr, uint32_t *data_length_ptr, uint8_t buf[16]) {"
            , "    *data_ptr = buf;"
            , "    *data_length_ptr = 32;"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` ["*data_ptr vs *data_length_ptr: has 16, up to 32"]

        it "follows a field through a guard" $
            (decls ++
            [ "int f(const Packet *p) {"
            , "    if (p->length < 33) { return -1; }"
            , "    use_key(p->data + 1);"
            , "    return 0;"
            , "}"
            ]) `shouldBeShort` []

        it "forgets what a call can change" $
            (decls ++
            [ "void g(Packet *p);"
            , "int f(Packet *p) {"
            , "    if (p->length < 33) { return -1; }"
            , "    g(p);"
            , "    use_key(p->data + 1);"
            , "    return 0;"
            , "}"
            ]) `shouldBeShort` ["use_key#1 needs 32, has 0", "past p->data + 1: has 0, 1..1"]

        it "keeps a buffer with its length where branches meet" $
            (decls ++
            [ allocator
            , "bool f(Event *e, const Memory *mem, const uint8_t *data, uint16_t length) {"
            , "    if (length == 0) {"
            , "        e->data = nullptr;"
            , "        e->data_length = 0;"
            , "    } else {"
            , "        uint8_t *copy = (uint8_t *)mem_balloc(mem, length);"
            , "        if (copy == nullptr) { return false; }"
            , "        e->data = copy;"
            , "        e->data_length = length;"
            , "    }"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` []

        it "keeps a length read by a call through stores of something else" $
            (decls ++
            [ allocator
            , "bool read_size(uint32_t *size);"
            , "bool f(const Memory *mem, uint8_t **data_ptr, uint32_t *data_length_ptr) {"
            , "    uint32_t size;"
            , "    if (!read_size(&size)) { return false; }"
            , "    uint8_t *const data = (uint8_t *)mem_balloc(mem, size);"
            , "    *data_ptr = data;"
            , "    *data_length_ptr = size;"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` []

        it "doesn't trust a length a call is given a pointer to" $
            (decls ++
            [ "void read_u32(uint32_t *value);"
            , "bool f(uint8_t **data_ptr, uint32_t *data_length_ptr) { read_u32(data_length_ptr); return true; }"
            ]) `shouldBeShort` ["*data_ptr vs *data_length_ptr: has 0, up to 4294967295"]

        it "takes what's read off a buffer from its length" $
            (decls ++
            [ "typedef struct Reader { const uint8_t *bytes; uint32_t bytes_size; } Reader;"
            , "bool f(Reader *r, uint8_t *out, size_t limit) {"
            , "    if (limit > r->bytes_size) { return false; }"
            , "    r->bytes += limit;"
            , "    r->bytes_size -= limit;"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` []

        it "takes one more than a length that isn't the most there is" $
            (decls ++
            [ allocator
            , "typedef struct Text { char *text; uint32_t text_length; } Text;"
            , "bool f(Text *t, const Memory *mem, uint32_t length) {"
            , "    if (length == UINT32_MAX) { return false; }"
            , "    char *copy = (char *)mem_balloc(mem, length + 1);"
            , "    if (copy == nullptr) { return false; }"
            , "    t->text = copy;"
            , "    t->text_length = length;"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` []

        it "lets a call fill in a local struct" $
            (decls ++
            [ "void fill(Packet *p);"
            , "void send(const Packet *p);"
            , "void f(void) { Packet p; fill(&p); send(&p); }"
            ]) `shouldBeShort` []

        it "reports a length changed in a loop" $
            (decls ++
            [ "void f(Packet *p) { while (p->length < 100) { ++p->length; } }"
            ]) `shouldBeShort` ["p->data vs p->length: unknown, up to 65535"]

        it "knows what a call stores through a pointer it's given" $
            (unpack ++
            [ "bool load(State *s) {"
            , "    if (!unpack_max(s->name, sizeof(s->name), &s->name_len)) { return false; }"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` []

        it "knows what a call stored through a pointer where it says it succeeded" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "void use(const Node *node);"
            , "static bool fetch(uint32_t size, uint32_t *count_out) { if (size > 4) { return false; } *count_out = size; return true; }"
            , "static bool maybe(uint32_t size, uint32_t *count_out) { if (size > 4) { return true; } *count_out = size; return true; }"
            , "int f(uint32_t size) {"
            , "    Node nodes[4] = {{{0}}};"
            , "    uint32_t count;"
            , "    if (!fetch(size, &count)) { return 1; }"
            , "    for (uint32_t i = 0; i < count; ++i) { use(&nodes[i]); }"
            , "    return 0;"
            , "}"
            , "int g(uint32_t size) {"
            , "    Node nodes[4] = {{{0}}};"
            , "    uint32_t count;"
            , "    if (!maybe(size, &count)) { return 1; }"
            , "    for (uint32_t i = 0; i < count; ++i) { use(&nodes[i]); }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["index nodes[i]: has 4, 0..4294967294"]

        it "doesn't know what's stored where another call may store too" $ do
            let load calls =
                    unpack ++
                    [ "bool unpack_u16(uint16_t *val);"
                    , "bool load(State *s) {"
                    , "    if (!(" <> calls <> ")) { return false; }"
                    , "    return true;"
                    , "}"
                    ]
                name = "unpack_max(s->name, sizeof(s->name), &s->name_len)"
                short = "s->name vs s->name_len: has 48, up to 65535"
            load ("unpack_u16(&s->name_len) && " <> name) `shouldBeShort` [short]
            load (name <> " && unpack_u16(&s->name_len)") `shouldBeShort` [short, short]
            load (name <> " || unpack_u16(&s->name_len)") `shouldBeShort` [short, short]

        it "doesn't know what's stored by a call that does more with the pointer" $
            (unpack ++
            [ "void keep(uint16_t *p);"
            , "bool unpack_keep(uint16_t *data_length_ptr) { *data_length_ptr = 0; keep(data_length_ptr); return true; }"
            , "bool load(State *s) {"
            , "    if (!unpack_keep(&s->name_len)) { return false; }"
            , "    return true;"
            , "}"
            ]) `shouldBeShort` ["s->name vs s->name_len: has 48, up to 65535", "s->name vs s->name_len: has 48, up to 65535"]

        it "knows a string is shorter than what holds it" $
            [ "typedef struct Ip_Ntoa { char buf[96]; uint16_t length; } Ip_Ntoa;"
            , "void f(Ip_Ntoa *ip_str) {"
            , "    snprintf(ip_str->buf, sizeof(ip_str->buf), \"(none)\");"
            , "    ip_str->length = (uint16_t)strlen(ip_str->buf);"
            , "}"
            ] `shouldBeShort` []

        it "doesn't take an array parameter's size as the most its string has" $
            [ "typedef struct Ip_Ntoa { char buf[96]; uint16_t length; } Ip_Ntoa;"
            , "void f(Ip_Ntoa *ip_str, const char s[96]) {"
            , "    snprintf(ip_str->buf, sizeof(ip_str->buf), \"%s\", s);"
            , "    ip_str->length = (uint16_t)strlen(s);"
            , "}"
            ] `shouldBeShort` ["ip_str->buf vs ip_str->length: has 96, up to 65535"]

    describe "bytes" $ do
        let randomBytes = "void random_bytes(uint8_t *bytes, size_t length);"
        it "counts the bytes of a value seen as bytes" $
            [ randomBytes
            , "uint16_t f(void) { uint16_t r; random_bytes((uint8_t *)&r, sizeof(r)); return r; }"
            ] `shouldBeShort` []

        it "reports a value seen as more bytes than it has" $
            [ randomBytes
            , "uint16_t f(void) { uint16_t r; random_bytes((uint8_t *)&r, 4); return r; }"
            ] `shouldBeShort` ["random_bytes#1 vs #2: has 2, up to 4"]

        it "measures a void pointer and its length in bytes" $
            [ "void zero(void *data, size_t length);"
            , "void f(void) { uint32_t words[4]; zero(words, sizeof(words)); zero(words, 17); }"
            ] `shouldBeShort` ["zero#1 vs #2: has 16, up to 17"]

        it "checks what memcpy, memmove, memset and memcmp are given" $
            [ "void f(const uint8_t *src, uint16_t length) {"
            , "    uint8_t buf[16];"
            , "    memset(buf, 0, sizeof(buf));"
            , "    if (length <= sizeof(buf)) { memcpy(buf, src, length); }"
            , "    memmove(buf, buf + 1, 16);"
            , "    if (memcmp(buf, src, 20) == 0) { return; }"
            , "}"
            ] `shouldBeShort`
                [ "memmove#2 vs #3: has 15, up to 16"
                , "memcmp#1 vs #3: has 16, up to 20"
                , "memcmp#2 vs #3: has 0, up to 20"
                ]

        it "counts the bytes of structs by their size" $
            [ "typedef struct Pair { uint32_t a; uint8_t *b; } Pair;"
            , "void f(Pair *dst, const Pair *src, const Pair pairs[2]) {"
            , "    memcpy(dst, src, sizeof(Pair));"
            , "    memcpy(dst, pairs, 2 * sizeof(Pair));"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 1, up to 2"]

        it "knows the most a struct's size can be" $
            [ "typedef union Ip4 { uint32_t uint32; uint8_t uint8[4]; } Ip4;"
            , "void use(const uint8_t *data, uint16_t length);"
            , "void f(void) { uint8_t buf[64]; uint16_t length = 2 + sizeof(Ip4); use(buf, length); }"
            ] `shouldBeShort` []

        it "bounds what's left of a division and a mask" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "void f(uint32_t n) { uint8_t buf[16]; use(buf, n % 16); use(buf, n & 15); use(buf, n % 18); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 17"]

        it "checks each side of a choice of length" $
            [ "void f(const uint8_t *data, size_t length) {"
            , "    uint8_t out[16];"
            , "    memcpy(out, data, length < 16 ? length : 16);"
            , "    memcpy(out, data, length < 32 ? length : 32);"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 16, up to 32"]

        it "knows a variable an unknown call fills in holds what its type does" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "bool read_size(uint32_t *size);"
            , "void f(void) { uint8_t buf[48]; uint32_t size; if (!read_size(&size) || size > 48) { return; } use(buf, size); }"
            ] `shouldBeShort` []

        it "knows a choice is at least what each side is" $
            [ "void f(uint8_t *packet, uint16_t packet_size, const uint8_t *data, uint16_t length, bool lossless) {"
            , "    const uint32_t needed = lossless ? length + 9 : length + 1;"
            , "    if (needed > packet_size) { return; }"
            , "    memcpy(packet + 1, data, length);"
            , "}"
            , "void g(uint8_t *packet, uint16_t packet_size, const uint8_t *data, uint16_t length, bool lossless) {"
            , "    const uint32_t needed = lossless ? length + 9 : length;"
            , "    if (needed > packet_size) { return; }"
            , "    memcpy(packet + 1, data, length);"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 0, up to 65535", "past packet + 1: has 0, 1..1"]

        it "knows a variable is the sum it was given" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "void f(uint8_t *packet, uint16_t packet_size, uint16_t a, uint16_t b, bool c) {"
            , "    const uint32_t needed = c ? a + b + 9 : a + b + 1;"
            , "    if (needed > packet_size) { return; }"
            , "    const uint32_t used = a + b;"
            , "    use(packet, used);"
            , "}"
            ] `shouldBeShort` []

        it "knows a variable made from one that is a sum" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "void f(uint8_t *packet, uint16_t packet_size, uint16_t a, uint16_t b) {"
            , "    const uint32_t needed = a + b + 9;"
            , "    if (needed > packet_size) { return; }"
            , "    const uint32_t plain_len = a + b;"
            , "    const uint32_t enc_len = plain_len + 8;"
            , "    use(packet, enc_len);"
            , "}"
            ] `shouldBeShort` []

        it "forgets that a variable equals a sum when one operand changes" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "void f(uint8_t *packet, uint16_t packet_size, uint16_t a, uint16_t b) {"
            , "    if (b + 1 > packet_size) { return; }"
            , "    const uint32_t used = a + b;"
            , "    a = b % 2;"
            , "    use(packet, used);"
            , "}"
            ] `shouldBeShort` ["use#1 vs #2: has 1, up to 131069"]

        it "counts a length in elements of what the buffers hold" $
            [ "GNU_ALLOC_SIZE(2, 3) void *mem_valloc(const Memory *mem, uint32_t nmemb, uint32_t size);"
            , "typedef struct Item { uint32_t a; uint8_t *b; } Item;"
            , "void f(const Memory *mem, const Item items[4], uint32_t n) {"
            , "    if (n > 4) { return; }"
            , "    Item *copy = (Item *)mem_valloc(mem, n, sizeof(Item));"
            , "    if (copy == nullptr) { return; }"
            , "    memcpy(copy, items, n * sizeof(Item));"
            , "    memcpy(copy, items, sizeof(Item) * (n + 1));"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 0, up to 5", "memcpy#2 vs #3: has 4, up to 5"]

        it "takes the size of a local array from the sizes of other locals" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "void f(void) {"
            , "    uint8_t plain[40];"
            , "    uint8_t request[1 + sizeof(plain)];"
            , "    use(request, sizeof(request));"
            , "}"
            ] `shouldBeShort` []

    describe "what functions need of the buffers they're given" $ do
        it "infers what a function needs of a buffer it's given" $
            [ "static void put_key(uint8_t *out, const uint8_t key[32]) { memcpy(out, key, 32); }"
            , "void f(void) {"
            , "    uint8_t big[32];"
            , "    uint8_t small[16];"
            , "    uint8_t k[32] = {0};"
            , "    put_key(big, k);"
            , "    put_key(small, k);"
            , "}"
            ] `shouldBeShort` ["put_key#1 needs: has 16, up to 32"]

        it "holds callers to what a loop takes off a buffer" $
            [ "static void each(uint8_t *out, const uint8_t *keys, uint16_t n) {"
            , "    for (uint16_t j = 0; j < n; ++j) { memcpy(out, keys + j * 32, 32); }"
            , "}"
            , "void f(void) {"
            , "    uint8_t out[32];"
            , "    uint8_t four[128] = {0};"
            , "    uint8_t three[96] = {0};"
            , "    each(out, four, 4);"
            , "    each(out, three, 4);"
            , "}"
            ] `shouldBeShort` ["each#2 needs: has 96, up to 128"]

        it "infers a need that depends on another parameter" $
            [ "void seal(uint8_t *out, const uint8_t *data, uint16_t length) { memcpy(out, data, length); memset(out + length, 0, 16); }"
            , "void g(const uint8_t *data, uint16_t length) {"
            , "    uint8_t buf[64];"
            , "    if (length > 48) { return; }"
            , "    seal(buf, data, length);"
            , "}"
            , "void h(const uint8_t *data, uint16_t length) {"
            , "    uint8_t buf[64];"
            , "    if (length > 49) { return; }"
            , "    seal(buf, data, length);"
            , "}"
            ] `shouldBeShort` ["seal#1 needs: has 64, up to 65"]

        it "passes a need on to the function's own callers" $
            [ "static void put_key(uint8_t *out, const uint8_t key[32]) { memcpy(out, key, 32); }"
            , "static void wrap(uint8_t *packet, const uint8_t key[32]) { packet[0] = 1; put_key(packet + 1, key); }"
            , "void f(void) { uint8_t p[32]; uint8_t k[32] = {0}; wrap(p, k); }"
            ] `shouldBeShort` ["wrap#1 needs: has 32, up to 33"]

        it "infers a need from an index that's a parameter, through a chain of calls" $
            [ "static int at(const int *_Nonnull a, uint32_t i) { return a[i]; }"
            , "static int mid(const int *_Nonnull a, uint32_t i) { return at(a, i); }"
            , "int f(const int a[_Nonnull 10]) { return mid(a, 5); }"
            , "int g(const int a[_Nonnull 10]) { return mid(a, 10); }"
            ] `shouldBeShort` ["mid#1 needs: has 10, up to 11"]

        it "infers a need from an index a loop keeps between parameters" $
            [ "static int at(const int *_Nonnull a, uint32_t i) { return a[i]; }"
            , "static int last(const int *_Nonnull a, uint32_t start, uint32_t end) {"
            , "  int s = 0;"
            , "  for (uint32_t i = start; i <= end; ++i) { s = at(a, i); }"
            , "  return s;"
            , "}"
            , "int f(const int a[_Nonnull 10]) { return last(a, 2, 9); }"
            , "int g(const int a[_Nonnull 10]) { return last(a, 2, 10); }"
            ] `shouldBeShort` ["last#1 needs: has 10, up to 11"]

        it "infers a need from a loop bound by a count of parameters" $
            [ "static void put(int *_Nonnull arr, uint32_t index) { arr[index] = 0; }"
            , "static void fill(int *_Nonnull tmp, uint32_t start, uint32_t end) {"
            , "  const uint32_t count = end - start + 1;"
            , "  for (uint32_t i = 0; i < count; ++i) { put(tmp, i); }"
            , "}"
            , "void f(int tmp[_Nonnull 16], uint32_t n) { if (n == 0 || n > 16) { return; } fill(tmp, 0, n - 1); }"
            , "void g(int tmp[_Nonnull 16], uint32_t n) { if (n == 0 || n > 16) { return; } fill(tmp, 0, n); }"
            ] `shouldBeShort` ["fill#1 needs: has 16, up to 17"]

        it "infers a need of what's left past a count of parameters" $
            [ "static void put(int *_Nonnull arr, uint32_t index) { arr[index] = 0; }"
            , "static int *_Nonnull subarr(int *_Nonnull arr, uint32_t index) { return &arr[index]; }"
            , "static void split(int *_Nonnull tmp, uint32_t start, uint32_t mid, uint32_t end) {"
            , "  const uint32_t l_count = mid - start + 1;"
            , "  const uint32_t r_count = end - mid;"
            , "  int *r_arr = subarr(tmp, l_count);"
            , "  for (uint32_t i = 0; i < r_count; ++i) { put(r_arr, i); }"
            , "}"
            , "void f(int tmp[_Nonnull 16], uint32_t m, uint32_t n) { if (m > 7 || n < m || n > 15) { return; } split(tmp, 0, m, n); }"
            , "void g(int tmp[_Nonnull 16], uint32_t m, uint32_t n) { if (m > 7 || n < m || n > 16) { return; } split(tmp, 0, m, n); }"
            ] `shouldBeShort` ["split#1 needs: has 16, up to 17"]

        it "knows a function returns where it moved its parameter to" $
            [ "uint8_t *_Nonnull put_header(uint8_t data[_Nonnull 2], uint16_t cookie, uint32_t total, uint32_t type);"
            , "uint8_t *put_header(uint8_t data[2], uint16_t cookie, uint32_t total, uint32_t type) {"
            , "  data[0] = 0;"
            , "  ++data;"
            , "  data[0] = 0;"
            , "  ++data;"
            , "  return data;"
            , "}"
            , "void f(uint8_t buf[_Nonnull 10]) { uint8_t *rest = put_header(buf, 1, 2, 3); rest[7] = 0; }"
            , "void g(uint8_t buf[_Nonnull 10]) { uint8_t *rest = put_header(buf, 1, 2, 3); rest[8] = 0; }"
            ] `shouldBeShort` ["index rest[8]: has 8, 8..8"]

        it "infers a need from what several facts say together" $
            [ "static void set(int *_Nonnull arr, uint32_t index) { arr[index] = 0; }"
            , "static void merge_back(int *_Nonnull arr, uint32_t l_count, uint32_t r_count, uint32_t left_start) {"
            , "  uint32_t li = 0;"
            , "  uint32_t ri = 0;"
            , "  uint32_t k = left_start;"
            , "  while (li < l_count && ri < r_count) {"
            , "    if (li <= ri) { set(arr, k); ++li; } else { set(arr, k); ++ri; }"
            , "    ++k;"
            , "  }"
            , "  while (li < l_count) { set(arr, k); ++li; ++k; }"
            , "  while (ri < r_count) { set(arr, k); ++ri; ++k; }"
            , "}"
            , "void f(int arr[_Nonnull 64], uint32_t s, uint32_t l, uint32_t r) { if (s > 0 || l > 32 || r > 32) { return; } merge_back(arr, l, r, s); }"
            , "void g(int arr[_Nonnull 64], uint32_t s, uint32_t l, uint32_t r) { if (s > 1 || l > 32 || r > 32) { return; } merge_back(arr, l, r, s); }"
            ] `shouldBeShort` ["merge_back#1 needs: has 64, up to 65"]

        it "doesn't infer what a function used as a value needs" $
            [ "typedef void put_cb(uint8_t *out);"
            , "void set_handler(put_cb *handler);"
            , "static void put(uint8_t *out) { memset(out, 0, 32); }"
            , "void f(uint8_t buf[16]) { set_handler(put); put(buf); }"
            ] `shouldBeShort` ["memset#1 vs #3: has 1, up to 32"]

        it "doesn't pass on a need for a length only its type bounds" $
            [ "void clear(uint8_t *data, size_t data_size);"
            , "static void seal(const uint8_t *plain, size_t length, uint8_t *out) {"
            , "    memcpy(out, plain, length);"
            , "    clear(out + length, PADDING);"
            , "}"
            , "void f(void) { uint8_t p[16] = {0}; uint8_t buf[64]; seal(p, 16, buf); }"
            ] `shouldBeShort` ["clear#1 vs #2: has 0, up to 18446744073709551615"]

        it "doesn't pass on a need for an argument only its type bounds" $
            [ "uint16_t read_length(void);"
            , "static void put(uint8_t *out, uint16_t count) { memset(out, 0, count); }"
            , "static void get(uint8_t *out) { put(out, read_length()); }"
            , "void f(void) { uint8_t buf[16]; get(buf); }"
            ] `shouldBeShort` ["put#1 needs: has 1, up to 65535"]

    describe "pointers kept in an array" $ do
        let seen stored extra =
                [ "typedef struct Node { uint8_t key[32]; uint8_t tag[16]; } Node;"
                , "static bool has(const uint8_t *const *keys, uint16_t keys_size, const uint8_t *key) {"
                , "    for (uint16_t i = 0; i < keys_size; ++i) { if (memcmp(keys[i], key, 32) == 0) { return true; } }"
                , "    return false;"
                , "}"
                ] ++ extra ++
                [ "int f(const Node *a, const Node *b) {"
                , "    const uint8_t *seen[2];"
                , "    uint16_t count = 0;"
                , "    if (!has(seen, count, a->key)) { seen[count] = a->key; ++count; }"
                , "    if (!has(seen, count, b->key)) { seen[count] = " <> stored <> "; ++count; }"
                , "    return count;"
                , "}"
                ]
        it "holds the pointers in an array a function is given to what it needs of each" $
            seen "b->key" [] `shouldBeShort` []

        it "reports a pointer kept there to an array that's too short" $
            seen "b->tag" [] `shouldBeShort` ["has#1 points: has 16, up to 32", "has#1 points: has 16, up to 32"]

        it "knows nothing of a pointer kept there that isn't to a whole array" $
            seen "&b->key[0]" [] `shouldBeShort` ["has#1 points: unknown, up to 32", "has#1 points: unknown, up to 32"]

        it "knows nothing of an array given to a function that may store to it" $
            seen "b->key; fill(seen)" ["void fill(const uint8_t **out);"] `shouldBeShort` ["has#1 points: unknown, up to 32", "has#1 points: unknown, up to 32"]

        it "reports the use in a function that stores to the array itself" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "static bool swap_has(const uint8_t **keys, uint16_t keys_size, const uint8_t *key) {"
            , "    if (keys_size < 2) { return false; }"
            , "    keys[0] = keys[1];"
            , "    return memcmp(keys[0], key, 32) == 0;"
            , "}"
            , "int f(const Node *a, const Node *b) {"
            , "    const uint8_t *seen[2];"
            , "    seen[0] = a->key;"
            , "    seen[1] = b->key;"
            , "    return swap_has(seen, 2, a->key) ? 1 : 0;"
            , "}"
            ] `shouldBeShort` ["memcmp#1 vs #3: unknown, up to 32"]

    describe "every way a value can change" $ do
        it "knows a choice of two numbers on a bool is the one the bool says where it's tested" $
            [ "size_t net_unpack_u16(const uint8_t bytes[_Nonnull 2], uint16_t *_Nonnull v);"
            , "uint16_t f(const uint8_t *_Nonnull data, uint16_t length) {"
            , "    if (length == 0) { return 0; }"
            , "    const bool member = data[0] == 2;"
            , "    if (length != (member ? 7 : 5)) { return 0; }"
            , "    uint16_t x = 0;"
            , "    net_unpack_u16(data + 1, &x);"
            , "    if (member) { net_unpack_u16(data + 5, &x); }"
            , "    return x;"
            , "}"
            , "uint16_t g(const uint8_t *_Nonnull data, uint16_t length) {"
            , "    if (length == 0) { return 0; }"
            , "    const bool member = data[0] == 2;"
            , "    if (length != (member ? 7 : 5)) { return 0; }"
            , "    uint16_t x = 0;"
            , "    if (!member) { net_unpack_u16(data + 5, &x); }"
            , "    return x;"
            , "}"
            ] `shouldBeShort` ["net_unpack_u16#1 needs 2, has 0"]

        it "knows a copy of a number stays as far from it as it's moved by a variable" $
            [ "uint32_t f(uint32_t length, uint32_t size) {"
            , "    if (size > 100 || length < size) { return 0; }"
            , "    const uint32_t given = length;"
            , "    length -= size;"
            , "    assert(length + size <= given);"
            , "    assert(size <= given);"
            , "    return length;"
            , "}"
            , "uint32_t g(uint32_t length, uint32_t size) {"
            , "    if (size > 100) { return 0; }"
            , "    const uint32_t given = length;"
            , "    length += size;"
            , "    assert(length <= given);"
            , "    return length;"
            , "}"
            ] `shouldBeShort` ["assert length <= given"]

        it "knows a buffer's size stays as a loop moves along it and takes off what's left by what isn't constant" $
            [ "typedef struct Peer { uint8_t nick[128]; uint8_t nick_len; } Peer;"
            , "typedef struct Conf { uint8_t title[128]; uint8_t title_len; Peer *peers; uint32_t num_peers; } Conf;"
            , "static uint32_t save_peer(const Peer *_Nonnull peer, uint8_t *_Nonnull data, uint32_t length) {"
            , "    const uint32_t size = 1 + peer->nick_len;"
            , "    if (length < size) { return 0; }"
            , "    *data = peer->nick_len;"
            , "    ++data;"
            , "    memcpy(data, peer->nick, peer->nick_len);"
            , "    return size;"
            , "}"
            , "uint32_t save_conf(const Conf *_Nonnull g, uint8_t *_Nonnull data, uint32_t length) {"
            , "    uint32_t size = 1 + g->title_len;"
            , "    if (length < size) { return 0; }"
            , "    *data = g->title_len;"
            , "    ++data;"
            , "    memcpy(data, g->title, g->title_len);"
            , "    data += g->title_len;"
            , "    length -= size;"
            , "    for (uint32_t j = 0; j < g->num_peers; ++j) {"
            , "        const uint32_t peer_size = save_peer(&g->peers[j], data, length);"
            , "        if (peer_size == 0) { return 0; }"
            , "        data += peer_size;"
            , "        length -= peer_size;"
            , "        size += peer_size;"
            , "    }"
            , "    return size;"
            , "}"
            , "uint32_t bad(const Conf *_Nonnull g, uint8_t *_Nonnull data, uint32_t length) {"
            , "    if (length < 2) { return 0; }"
            , "    data += 2;"
            , "    for (uint32_t j = 0; j < g->num_peers; ++j) {"
            , "        const uint32_t peer_size = save_peer(&g->peers[j], data, length);"
            , "        if (peer_size == 0) { return 0; }"
            , "        data += peer_size;"
            , "        length -= peer_size;"
            , "    }"
            , "    return 1;"
            , "}"
            ] `shouldBeShort` ["save_peer#2 vs #3: has 0, up to 4294967295", "past data + peer_size: has 0, 1..129"]

        it "knows a sum doesn't wrap where how its sides relate to others says so" $
            [ "static uint32_t random_range(uint32_t n) { return randombytes_uniform(n); }"
            , "int f(const int arr[_Nonnull 16], const bool ok[_Nonnull 16]) {"
            , "    uint32_t num = 0;"
            , "    for (uint32_t i = 0; i < 16; ++i) { if (ok[i]) { ++num; } }"
            , "    if (num == 0) { return 0; }"
            , "    uint32_t r = random_range(num);"
            , "    if ((num - 1) != r) { r += random_range(num - (r + 1)); }"
            , "    return arr[r];"
            , "}"
            , "int g(const int arr[_Nonnull 15], const bool ok[_Nonnull 16]) {"
            , "    uint32_t num = 0;"
            , "    for (uint32_t i = 0; i < 16; ++i) { if (ok[i]) { ++num; } }"
            , "    if (num == 0) { return 0; }"
            , "    uint32_t r = random_range(num);"
            , "    if ((num - 1) != r) { r += random_range(num - (r + 1)); }"
            , "    return arr[r];"
            , "}"
            ] `shouldBeShort` ["index arr[r]: has 15, 0..4294967294"]

        it "knows a count only a loop over a pair adds to in each way round an outer loop is at most twice that loop's count" $
            [ "typedef struct Client { int a; int b; } Client;"
            , "uint32_t f(Client list[_Nonnull 8], int *_Nonnull out[_Nonnull 16]) {"
            , "    uint32_t num = 0;"
            , "    for (uint32_t i = 0; i < 8; ++i) {"
            , "        int *const ps[] = { &list[i].a, &list[i].b };"
            , "        for (uint32_t j = 0; j < sizeof(ps) / sizeof(ps[0]); ++j) {"
            , "            if (*ps[j] > 0) { out[num] = ps[j]; ++num; }"
            , "        }"
            , "    }"
            , "    return num;"
            , "}"
            , "uint32_t g(Client list[_Nonnull 8], int *_Nonnull out[_Nonnull 15]) {"
            , "    uint32_t num = 0;"
            , "    for (uint32_t i = 0; i < 8; ++i) {"
            , "        int *const ps[] = { &list[i].a, &list[i].b };"
            , "        for (uint32_t j = 0; j < sizeof(ps) / sizeof(ps[0]); ++j) {"
            , "            if (*ps[j] > 0) { out[num] = ps[j]; ++num; }"
            , "        }"
            , "    }"
            , "    return num;"
            , "}"
            ] `shouldBeShort` ["index out[num]: has 15, 0..4294967295"]

        it "knows a cursor and what's left of its buffer moved by the same amount each way round stay together" $
            [ "typedef struct Peer { uint8_t nick[128]; uint8_t nick_len; } Peer;"
            , "static uint32_t save_peer(const Peer *_Nonnull peer, uint8_t *_Nonnull data, uint32_t length) {"
            , "    const uint32_t size = 1 + peer->nick_len;"
            , "    if (length < size) { return 0; }"
            , "    *data = peer->nick_len;"
            , "    ++data;"
            , "    memcpy(data, peer->nick, peer->nick_len);"
            , "    return size;"
            , "}"
            , "uint32_t save(const Peer *_Nonnull peers, uint32_t num_peers, uint8_t *_Nonnull data, uint32_t length) {"
            , "    uint32_t size = 4;"
            , "    if (length < size) { return 0; }"
            , "    memset(data, 0, 4);"
            , "    data += 4;"
            , "    length -= size;"
            , "    for (uint32_t j = 0; j < num_peers; ++j) {"
            , "        const uint32_t peer_size = save_peer(&peers[j], data, length);"
            , "        if (peer_size == 0) { return 0; }"
            , "        data += peer_size;"
            , "        length -= peer_size;"
            , "        size += peer_size;"
            , "    }"
            , "    return size;"
            , "}"
            , "uint32_t save2(const Peer *_Nonnull peers, uint32_t num_peers, uint8_t *_Nonnull data, uint32_t length) {"
            , "    for (uint32_t j = 0; j < num_peers; ++j) {"
            , "        uint32_t peer_size = save_peer(&peers[j], data, length);"
            , "        if (peer_size == 0) { return 0; }"
            , "        data += peer_size;"
            , "        peer_size = 0;"
            , "        length -= peer_size;"
            , "    }"
            , "    return 1;"
            , "}"
            ] `shouldBeShort` ["save_peer#2 vs #3: unknown, up to 4294967295", "past data + peer_size: unknown, 1..129"]

        describe "loop sum soundness" $ do
            it "doesn't synthesise a loop sum when an unsigned counter can underflow" $
                [ "void bad(void) {"
                , "    uint8_t buf[8];"
                , "    uint8_t rem = 5;"
                , "    for (uint32_t i = 0; i < 100; ++i) {"
                , "        buf[i] = 0;"
                , "        --rem;"
                , "    }"
                , "}"
                ] `shouldBeShort` ["index buf[i]: has 8, 0..99"]

            it "keeps the loop sum when the unsigned decrement is guarded against underflow" $
                [ "void ok(void) {"
                , "    uint8_t buf[8];"
                , "    uint8_t rem = 5;"
                , "    for (uint32_t i = 0; i < 100 && rem > 0; ++i) {"
                , "        buf[i] = 0;"
                , "        --rem;"
                , "    }"
                , "}"
                ] `shouldBeShort` []

            it "doesn't synthesise a loop sum when a narrower unsigned counter can overflow" $
                [ "void bad(void) {"
                , "    uint8_t buf[256];"
                , "    uint8_t b = 0;"
                , "    for (uint32_t i = 0; i < 300; ++i) {"
                , "        buf[i] = 0;"
                , "        ++b;"
                , "    }"
                , "}"
                ] `shouldBeShort` ["index buf[i]: has 256, 0..299"]

            it "keeps the loop sum for a narrower unsigned counter when the trip count prevents wraparound" $
                [ "void ok(void) {"
                , "    uint8_t buf[200];"
                , "    uint8_t b = 0;"
                , "    for (uint32_t i = 0; i < 200; ++i) {"
                , "        buf[b] = 0;"
                , "        assert(b == i);"
                , "        ++b;"
                , "    }"
                , "}"
                ] `shouldBeShort` []

        it "knows a count added to with what a call gives back of what's left is at most what there was room for" $
            [ "typedef struct Node { uint8_t pk[32]; } Node;"
            , "static uint16_t fill(const Node from[_Nonnull 8], Node *_Nonnull nodes, uint16_t max_num) {"
            , "    uint16_t count = 0;"
            , "    for (uint16_t i = 0; i < 8; ++i) { if (count >= max_num) { break; } nodes[count] = from[i]; ++count; }"
            , "    return count;"
            , "}"
            , "uint16_t f(const Node from[_Nonnull 8], Node nodes[_Nonnull 16], uint16_t max_num) {"
            , "    if (max_num > 16 || max_num == 0) { return 0; }"
            , "    uint16_t count = 0;"
            , "    for (uint32_t i = 0; i < 2; ++i) { count += fill(from, nodes + count, max_num - count); if (count >= max_num) { break; } }"
            , "    assert(count <= max_num);"
            , "    return count;"
            , "}"
            , "uint16_t g(const Node from[_Nonnull 8], Node nodes[_Nonnull 16], uint16_t max_num) {"
            , "    if (max_num > 16 || max_num == 0) { return 0; }"
            , "    uint16_t count = 0;"
            , "    count += fill(from, nodes + count, max_num - count);"
            , "    count += fill(from, nodes + count, max_num);"
            , "    assert(count <= max_num);"
            , "    return count;"
            , "}"
            ] `shouldBeShort` ["fill#2 needs: has 8, up to 16", "assert count <= max_num"]

        it "knows a number times a constant is a sum where how it relates to others keeps it from wrapping" $
            [ "uint32_t f(uint32_t cap, uint32_t count) {"
            , "    if (count >= 4096 || count < cap) { return 0; }"
            , "    const uint32_t n = cap == 0 ? 8 : cap * 2;"
            , "    assert(n >= cap);"
            , "    return n;"
            , "}"
            , "uint32_t g(uint32_t cap) { const uint32_t n = cap * 2; assert(n >= cap); return n; }"
            ] `shouldBeShort` ["assert n >= cap"]

        it "checks a call in a case that returns it" $
            [ "int use(const uint8_t key[32]);"
            , "int f(int kind) {"
            , "    uint8_t small[16];"
            , "    switch (kind) {"
            , "        case 1: return use(small);"
            , "    }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "sees what a function returns in a case" $
            [ "void use(const uint8_t key[32]);"
            , "static uint32_t key_size(int kind) {"
            , "    switch (kind) {"
            , "        case 1: return 16;"
            , "    }"
            , "    return 32;"
            , "}"
            , "int f(const uint8_t *data, uint32_t length, int kind) {"
            , "    if (length != key_size(kind)) { return -1; }"
            , "    use(data);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "takes every definition of a function into account" $
            [ "void use(const uint8_t key[32]);"
            , "#ifdef SMALL_KEYS"
            , "static uint32_t key_size(void) { return 16; }"
            , "#else"
            , "static uint32_t key_size(void) { return 32; }"
            , "#endif /* SMALL_KEYS */"
            , "int f(const uint8_t *data, uint32_t length) {"
            , "    if (length != key_size()) { return -1; }"
            , "    use(data);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 16"]

        it "doesn't trust a guard on a subtraction that can wrap" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint32_t length, uint32_t offset) {"
            , "    if (length - offset < 32) { return -1; }"
            , "    use(data + offset);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + offset: has 0, 0..4294967295"]

        it "trusts a guard on a subtraction that can't wrap" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint32_t length, uint32_t offset) {"
            , "    if (offset > length) { return -1; }"
            , "    if (length - offset < 32) { return -1; }"
            , "    use(data + offset);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "follows a difference done in size_t back into an int" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length) {"
            , "    const int plain_len = (int)length - 16;"
            , "    const int body_len = plain_len - (sizeof(uint32_t) + 1);"
            , "    if (body_len < 32) { return -1; }"
            , "    use(data + 16 + sizeof(uint32_t) + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't trust a difference that wraps in 32 bits as a 64 bit number" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint32_t length, uint32_t used) {"
            , "    const uint64_t rest = length - used;"
            , "    if (rest < 32) { return -1; }"
            , "    use(data + used);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past data + used: has 0, 0..4294967295"]

        it "doesn't trust a comparison that makes a negative number unsigned" $
            [ "void use(const uint8_t key[32]);"
            , "void f(uint32_t length, int32_t limit) {"
            , "    uint8_t buf[64];"
            , "    if (limit > 32) { return; }"
            , "    if (length > limit) { return; }"
            , "    use(buf + length);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "past buf + length: has 64, 0..4294967295"]

        it "takes an argument as the parameter's type holds it" $
            [ "void use(const uint8_t key[32]);"
            , "static int helper(const uint8_t *data, uint16_t length) { use(data + 1); return 0; }"
            , "int f(const uint8_t *data) {"
            , "    const uint32_t big = 65546;"
            , "    return helper(data, big);"
            , "}"
            ] `shouldBeShort` ["helper#2 at least 33, is 0", "helper#1 vs #2: has 1, up to 65535"]

        it "takes a return value as the return type holds it" $
            [ "void use(const uint8_t key[32]);"
            , "static uint16_t key_size(void) { return 65536 + 16; }"
            , "int f(const uint8_t *data, uint32_t length) {"
            , "    if (length != key_size()) { return -1; }"
            , "    use(data);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0"]

        it "forgets a variable written through a pointer to it" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    uint16_t checked = 0;"
            , "    uint16_t *alias = &checked;"
            , "    checked = 40;"
            , "    *alias = 0;"
            , "    if (length < checked) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0"]

        it "joins an if without an else with what comes after it" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "void f(const uint8_t *src, uint16_t length) {"
            , "    if (length <= 16) { use(src, 0); }"
            , "    use(src, 20);"
            , "}"
            ] `shouldBeShort` ["use#1 vs #2: has 0, up to 20"]

        it "keeps a variable a function writes through a pointer it doesn't keep" $
            [ "void use(const uint8_t key[32]);"
            , "void other(void);"
            , "static void read_size(uint16_t *size) { *size = 40; }"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    uint16_t size;"
            , "    read_size(&size);"
            , "    if (size < 40) { return; }"
            , "    other();"
            , "    if (length < size) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` []

        it "keeps a variable a call through a pointer writes through, where no function given as one keeps it" $
            [ "void use(const uint8_t key[32]);"
            , "void other(void);"
            , "typedef void read_cb(uint16_t *size);"
            , "static void read_size(uint16_t *size) { *size = 40; }"
            , "typedef struct Funcs { read_cb *read; } Funcs;"
            , "static const Funcs os_funcs = { read_size };"
            , "const Funcs *funcs(void) { return &os_funcs; }"
            , "void f(const Funcs *fs, const uint8_t *data, uint16_t length) {"
            , "    uint16_t size;"
            , "    fs->read(&size);"
            , "    if (size < 40) { return; }"
            , "    other();"
            , "    if (length < size) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` []

        it "forgets a variable a call through a pointer may keep, where a function given as one does" $
            [ "void use(const uint8_t key[32]);"
            , "void other(void);"
            , "typedef void read_cb(uint16_t *size);"
            , "static uint16_t *g_kept = nullptr;"
            , "static void read_size(uint16_t *size) { *size = 40; }"
            , "static void keep(uint16_t *size) { g_kept = size; }"
            , "typedef struct Funcs { read_cb *read; } Funcs;"
            , "static const Funcs os_funcs = { read_size };"
            , "static const Funcs keep_funcs = { keep };"
            , "const Funcs *funcs(bool b) { return b ? &os_funcs : &keep_funcs; }"
            , "void f(const Funcs *fs, const uint8_t *data, uint16_t length) {"
            , "    uint16_t size;"
            , "    fs->read(&size);"
            , "    size = 40;"
            , "    other();"
            , "    if (length < size) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0"]

        it "forgets a variable a function may keep a pointer to" $
            [ "void use(const uint8_t key[32]);"
            , "void other(void);"
            , "void read_unseen(uint16_t *size);"
            , "static uint16_t *g_kept = nullptr;"
            , "static void keep(uint16_t *size) { g_kept = size; }"
            , "static void pass_on(uint16_t *size) { keep(size + 0); }"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    uint16_t a;"
            , "    uint16_t b;"
            , "    uint16_t c;"
            , "    read_unseen(&a);"
            , "    pass_on(&b);"
            , "    uint16_t *alias = &c;"
            , "    a = 40;"
            , "    b = 40;"
            , "    c = 40;"
            , "    other();"
            , "    if (length < a) { return; }"
            , "    use(data);"
            , "    if (length < b) { return; }"
            , "    use(data);"
            , "    if (length < c) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0", "use#1 needs 32, has 0", "use#1 needs 32, has 0"]

        it "doesn't take the address of what a pointer points to as the pointer's" $
            [ "void use(const uint8_t key[32]);"
            , "void other(void);"
            , "void lookup(const uint8_t *public_key);"
            , "int f(const uint8_t *packet, uint16_t length) {"
            , "    if (length < 40) { return -1; }"
            , "    const uint8_t *public_key = &packet[1];"
            , "    lookup(public_key);"
            , "    other();"
            , "    use(packet + 1);"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "forgets a global variable a call can change" $
            [ "void use(const uint8_t key[32]);"
            , "static uint16_t g_size = 0;"
            , "void change(void);"
            , "void f(const uint8_t *data, uint16_t length) {"
            , "    g_size = 40;"
            , "    change();"
            , "    if (length < g_size) { return; }"
            , "    use(data);"
            , "}"
            ] `shouldBeShort` ["use#1 needs 32, has 0"]

        it "doesn't know a pointer field's size when it's set through its address" $
            [ "typedef struct Announce { const uint8_t *public_key; } Announce;"
            , "void use(const uint8_t key[32]);"
            , "void set_key(const uint8_t **slot, const uint8_t *pk);"
            , "void init(Announce *a, const uint8_t pk[32]) { a->public_key = pk; }"
            , "void init2(Announce *a, const uint8_t *pk) { set_key(&a->public_key, pk); }"
            , "void f(const Announce *a) { use(a->public_key); }"
            ] `shouldBeShort` ["use#1 needs 32, unknown"]

        it "takes a pointer field's size from what an initialiser gives it" $
            [ "typedef struct Announce { const uint8_t *public_key; } Announce;"
            , "void use(const uint8_t key[32]);"
            , "void announce(const Announce *a);"
            , "void init(Announce *a, const uint8_t pk[32]) { a->public_key = pk; }"
            , "void init2(const uint8_t *pk) { const Announce a = {pk}; announce(&a); }"
            , "void f(const Announce *a) { use(a->public_key); }"
            ] `shouldBeShort` ["use#1 needs 32, has 1"]

        it "knows a pointer field's size where an initialiser sets it to nullptr" $
            [ "typedef struct Announce { const uint8_t *public_key; } Announce;"
            , "typedef struct Peer { Announce announce; int x; } Peer;"
            , "void use(const uint8_t key[32]);"
            , "void announce(const Announce *a);"
            , "void init(Announce *a, const uint8_t pk[32]) { a->public_key = pk; }"
            , "void reset(Peer *p) { *p = (Peer) {0}; }"
            , "void none(void) { const Announce a = {nullptr}; announce(&a); }"
            , "void f(const Announce *a) { if (a->public_key != nullptr) { use(a->public_key); } }"
            ] `shouldBeShort` []

    describe "what's known through a variable given something else" $ do
        it "keeps what was known of a variable through one equal to it" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "int read_length(void);"
            , "void f(uint8_t *buf, uint16_t buf_size) {"
            , "    int expected = read_length();"
            , "    if (expected < 0 || expected > buf_size) { return; }"
            , "    const int got = read_length();"
            , "    if (got != expected) { return; }"
            , "    expected = 0;"
            , "    use(buf, got);"
            , "}"
            ] `shouldBeShort` []

        it "keeps what's known after a loop given a variable of the same name as an earlier one" $
            [ "void f(bool again) {"
            , "    unsigned int index = 4;"
            , "    for (unsigned int i = 0; i < 4; ++i) { if (again) { index = i; break; } }"
            , "    if (index == 4) { for (unsigned int i = 0; i < 2; ++i) { if (again) { index = i; } } assert(index <= 4); }"
            , "}"
            ] `shouldBeShort` []

        it "keeps a variable made from another no bigger than it where a branch made it smaller" $
            [ "void f(uint32_t n) { uint32_t i = n; if (i > 0) { --i; } assert(i <= n); }"
            ] `shouldBeShort` []

        it "keeps a copy of a field no bigger than it where a loop left by a break made it smaller" $
            [ "typedef struct List { uint32_t count; } List;"
            , "void f(const List *l) {"
            , "    uint32_t i = l->count;"
            , "    while (i > 0) { if (i == 7) { break; } --i; }"
            , "    assert(i <= l->count);"
            , "}"
            ] `shouldBeShort` []

    describe "what calls return" $ do
        it "knows a function returns at most what a parameter it changes was given" $
            [ "static uint32_t put(uint32_t length) {"
            , "    uint32_t size = 4;"
            , "    if (length < size) { return 0; }"
            , "    length -= size;"
            , "    if (length > 10) { size += 2; length -= 2; }"
            , "    return size;"
            , "}"
            , "static uint32_t more(uint32_t length) {"
            , "    if (length > 100) { return 0; }"
            , "    length += 1;"
            , "    return length;"
            , "}"
            , "void f(uint32_t length) { const uint32_t n = put(length); assert(n <= length); }"
            , "void g(uint32_t length) { const uint32_t n = more(length); assert(n <= length); }"
            ] `shouldBeShort` ["assert n <= length"]

        it "knows a call of a function that only works out a choice of its parameters is that choice of what it's given" $
            [ "uint32_t min_u32(uint32_t a, uint32_t b) { return a < b ? a : b; }"
            , "static void need(int *_Nonnull arr, uint32_t index) { arr[index] = 0; }"
            , "void f(int tmp[_Nonnull 16], uint32_t x, uint32_t y) { if (x < 4 || y < 4 || x > 19) { return; } const uint32_t m = min_u32(x, y); need(tmp, m - 4); }"
            , "void g(int tmp[_Nonnull 16], uint32_t x, uint32_t y) { if (x < 4 || y < 3 || x > 19) { return; } const uint32_t m = min_u32(x, y); need(tmp, m - 4); }"
            ] `shouldBeShort` ["need#1 needs: has 16, up to 4294967296"]

        it "knows a call of a function that only works out a sum of what its parameter points to is that sum" $
            [ "typedef struct Peer { uint8_t nick[128]; uint8_t nick_len; } Peer;"
            , "static uint32_t peer_size(const Peer *_Nonnull peer) { return 3 + peer->nick_len; }"
            , "uint32_t f(const Peer *_Nonnull peer, uint8_t data[_Nonnull], uint32_t length) {"
            , "  const uint32_t size = peer_size(peer);"
            , "  if (length < size) { return 0; }"
            , "  memcpy(data + 3, peer->nick, peer->nick_len);"
            , "  return size;"
            , "}"
            , "uint32_t g(const Peer *_Nonnull peer, uint8_t data[_Nonnull], uint32_t length) {"
            , "  const uint32_t size = peer_size(peer);"
            , "  if (length < size) { return 0; }"
            , "  memcpy(data + 4, peer->nick, peer->nick_len);"
            , "  return size;"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 0, up to 128", "past data + 4: has 3, 4..4"]

        it "knows a call of a function returning a narrower number is its sum where that fits" $
            [ "uint16_t packet_size(uint16_t count, uint16_t data_length) { return count * 33 + data_length; }"
            , "bool make(uint16_t count, const uint8_t *_Nonnull data, uint16_t data_length, uint8_t packet[_Nonnull], uint16_t packet_length) {"
            , "  if (count == 0 || count > 4 || data_length > 100 || packet_length < packet_size(count, data_length)) { return false; }"
            , "  memcpy(packet + count * 33, data, data_length);"
            , "  return true;"
            , "}"
            ] `shouldBeShort` []

        it "knows what a function returns has as many elements as it was asked for" $
            [ "typedef struct Mem Mem;"
            , "GNU_ALLOC_SIZE(2, 3) void *mem_valloc(const Mem *mem, uint32_t nmemb, uint32_t size);"
            , "void *mem_valloc(const Mem *mem, uint32_t nmemb, uint32_t size) { return calloc(nmemb, size); }"
            , "typedef struct Item { int key; } Item;"
            , "static Item *_Nullable item_alloc(const Mem *_Nonnull m, uint32_t count) {"
            , "  Item *tmp = (Item *)mem_valloc(m, count, sizeof(Item));"
            , "  if (tmp == nullptr) { return nullptr; }"
            , "  return tmp;"
            , "}"
            , "int f(const Mem *_Nonnull m, uint32_t n) {"
            , "  if (n == 0 || n > 100) { return 0; }"
            , "  Item *a = item_alloc(m, n);"
            , "  if (a == nullptr) { return 0; }"
            , "  return a[n - 1].key;"
            , "}"
            ] `shouldBeShort` []

        it "knows what a function returns is a place so far into what it's given" $
            [ "typedef struct Item { int key; } Item;"
            , "static Item *_Nonnull item_subarr(Item *_Nonnull arr, uint32_t index, uint32_t count) { return &arr[index]; }"
            , "int f(Item items[_Nonnull 8], uint32_t n) {"
            , "  if (n > 4) { return 0; }"
            , "  Item *rest = item_subarr(items, n, 8 - n);"
            , "  return rest[3].key;"
            , "}"
            ] `shouldBeShort` []

    describe "values kept in local arrays" $ do
        let closest store =
                [ "int f(const int conns[16]) {"
                , "  unsigned int closest[4] = {0};"
                , "  unsigned int n = 0;"
                , "  for (unsigned int i = 0; i < 16; ++i) {"
                , "    if (conns[i] != 0 && n < 4) { closest[n] = " <> store <> "; ++n; }"
                , "  }"
                , "  unsigned int to_send[2] = {0, 0};"
                , "  for (unsigned int i = 0; i < n && i < 4; ++i) { to_send[i % 2] = closest[i]; }"
                , "  if (conns[closest[0]] == 0) { return 0; }"
                , "  return conns[to_send[1]];"
                , "}"
                ]
        it "knows what an array is given holds where it's read" $
            closest "i" `shouldBeShort` []

        it "reports what an array may be given that's too big" $
            closest "i + 1" `shouldBeShort` ["index conns[to_send[1]]: has 16, 0..16", "index conns[closest[0]]: has 16, 0..16"]

        let good decl store =
                [ "typedef struct Node { int stored; int key; } Node;"
                , "int pick(const Node nodes[_Nonnull 8], uint32_t n) {"
                , "  " <> decl
                , "  unsigned int num_good = 0;"
                , "  for (unsigned int i = 0; i < 8 && num_good < n; ++i) {"
                , "    if (nodes[i].stored != 0) { good[num_good] = " <> store <> "; ++num_good; }"
                , "  }"
                , "  for (unsigned int i = 0; i < num_good; ++i) { if (nodes[good[i]].key == 0) { return 1; } }"
                , "  return 0;"
                , "}"
                ]
        it "knows what an array without an initialiser is given holds where it's read" $
            good "unsigned int good[8]; if (n > 8) { return 0; }" "i" `shouldBeShort` []

        it "reports what an array without an initialiser may be given that's too big" $
            good "unsigned int good[8]; if (n > 8) { return 0; }" "i + 1" `shouldBeShort` ["index nodes[good[i]]: has 8, 1..8"]

        it "takes what an array is given as its elements' type holds it" $
            [ "int f(const int conns[_Nonnull 100], int v) {"
            , "  uint8_t t[2] = {0};"
            , "  if (v != -1) { return 0; }"
            , "  t[0] = v;"
            , "  return conns[t[0]];"
            , "}"
            ] `shouldBeShort` ["unsigned v to uint8_t, least -1", "index conns[t[0]]: has 100, 0..255"]

        it "knows what a variable length array is given holds where it's read" $
            good "if (n == 0 || n > 8) { return 0; } VLA(unsigned int, good, n);" "i" `shouldBeShort` []

    describe "a count that ends the loop when it equals a limit" $ do
        let filled limit body =
                [ "static uint32_t fill(uint32_t n, uint8_t *_Nonnull out, uint32_t max_out) {"
                , "    uint32_t count = 0;"
                , "    for (uint32_t i = 0; i < n; ++i) { if (i == 3) { continue; } " <> body <> " }"
                , "    return count;"
                , "}"
                , "uint32_t f(uint32_t n) { uint8_t out[64]; return fill(n, out, " <> limit <> "); }"
                ]
            tested = "out[count] = 1; ++count; if (count == max_out) { return count; }"
            tooFar = ["index out[count]: has 64, 0..4294967295"]
        it "stays below the limit" $
            filled "64" tested `shouldBeShort` []

        it "reports the count where the limit is 0" $
            filled "0" tested `shouldBeShort` ["index out[count]: has 0, 0..4294967295"]

        it "reports the count where it goes up by 2" $
            filled "63" "out[count] = 1; count += 2; if (count == max_out) { return count; }" `shouldBeShort` ["index out[count]: has 63, 0..4294967295"]

        it "reports the count where the loop changes the limit" $
            filled "64" (tested <> " --max_out;") `shouldBeShort` tooFar

        it "reports the count where a way back doesn't test it" $
            filled "64" "out[count] = 1; ++count; if (i == 64) { continue; } if (count == max_out) { return count; }" `shouldBeShort` tooFar

        it "reports the count where it goes up again after the test" $
            filled "64" (tested <> " if (i == 63) { ++count; }") `shouldBeShort` tooFar

        it "stays below the limit where only an early round doesn't test it" $ do
            filled "64" "out[count] = 1; ++count; if (i == 5) { continue; } if (count == max_out) { return count; }" `shouldBeShort` []
            filled "64" (tested <> " if (i == 5) { ++count; }") `shouldBeShort` []

    describe "array parameters without a size" $ do
        let put arg = [ "static void put(uint8_t out[_Nonnull], uint32_t n) { for (uint32_t i = 0; i < n; ++i) { out[i] = 1; } }", "void f(void) { uint8_t out[" <> arg <> "]; put(out, 6); }" ]
        it "are as long as what the callers give" $
            put "6" `shouldBeShort` []

        it "reports a caller that gives less" $
            put "5" `shouldBeShort` ["put#1 needs: has 5, up to 6"]

    describe "loops" $ do
        let capped inc =
                [ "#define DESIRED 4"
                , "bool online(unsigned int i);"
                , "unsigned int f(void) {"
                , "    unsigned int closest[DESIRED];"
                , "    unsigned int num = 0;"
                , "    for (unsigned int i = 0; i < 16; ++i) {"
                , "        if (!online(i)) { continue; }"
                , "        if (num < DESIRED) {"
                , "            closest[num] = i;"
                , "            ++num;"
                , "        }"
                , "    " <> inc
                , "    }"
                , "    unsigned int t = 0;"
                , "    for (unsigned int i = 0; i < num; ++i) { t |= closest[i]; }"
                , "    return t;"
                , "}"
                ]
        it "keeps a count it only adds 1 to below a number at most that number" $
            capped "" `shouldBeShort` []

        it "doesn't where the count is added to elsewhere too" $
            capped "if (online(i + 1)) { ++num; }" `shouldBeShort` ["index closest[i]: has 4, 0..32"]

        it "knows a pointer and a count moved together through a loop" $
            [ "int get(void);"
            , "static int dec(uint16_t n) { const int r = get(); if (r < 0 || r > n - 16) { return -1; } return r; }"
            , "int g(const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 64) { return -1; }"
            , "  uint8_t *plain = (uint8_t *)malloc(length);"
            , "  if (plain == nullptr) { return -1; }"
            , "  int plain_len = dec(length - 24);"
            , "  if (plain_len <= 0) { free(plain); return -1; }"
            , "  const uint8_t *real_plain = plain;"
            , "  while (real_plain[0] == 0) {"
            , "    ++real_plain;"
            , "    --plain_len;"
            , "    if (plain_len < 1) { free(plain); return -3; }"
            , "  }"
            , "  const int type = real_plain[0];"
            , "  free(plain);"
            , "  return type;"
            , "}"
            ] `shouldBeShort` []

        it "knows the middle of what's left of a binary search is in it" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "bool has(const List *_Nonnull l, int key) {"
            , "  uint32_t lo = 0;"
            , "  uint32_t hi = l->num_items;"
            , "  while (lo < hi) {"
            , "    const uint32_t mid = lo + (hi - lo) / 2;"
            , "    if (l->items[mid] == key) { return true; }"
            , "    if (l->items[mid] < key) { lo = mid + 1; } else { hi = mid; }"
            , "  }"
            , "  return false;"
            , "}"
            ] `shouldBeShort` []

        it "knows where a binary search found what it was looking for" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "static bool find(const List *_Nonnull l, int key, uint32_t *_Nonnull index) {"
            , "  uint32_t lo = 0;"
            , "  uint32_t hi = l->num_items;"
            , "  while (lo < hi) {"
            , "    const uint32_t mid = lo + (hi - lo) / 2;"
            , "    if (l->items[mid] == key) { *index = mid; return true; }"
            , "    if (l->items[mid] < key) { lo = mid + 1; } else { hi = mid; }"
            , "  }"
            , "  *index = lo;"
            , "  return false;"
            , "}"
            , "int get(const List *_Nonnull l, int key) {"
            , "  uint32_t i;"
            , "  if (!find(l, key, &i)) { return -1; }"
            , "  return l->items[i];"
            , "}"
            ] `shouldBeShort` []

        it "knows how many elements an array given its elements has, and sizeof over its element's" $
            [ "typedef struct Pair { int a; int b; } Pair;"
            , "int f(Pair *p) {"
            , "  int *const fields[] = { &p->a, &p->b };"
            , "  int *last = nullptr;"
            , "  for (uint32_t j = 0; j < sizeof(fields) / sizeof(fields[0]); ++j) { last = fields[j]; }"
            , "  return last == nullptr;"
            , "}"
            ] `shouldBeShort` []

        it "knows a count-down loop's index stays within what its type holds" $
            [ "typedef struct Client { int x; } Client;"
            , "static int last(const Client *list, size_t length) {"
            , "  int s = 0;"
            , "  for (size_t i = length; i != 0; --i) { s = list[i - 1].x; }"
            , "  return s;"
            , "}"
            , "int f(void) { Client list[8] = {{0}}; return last(list, 8); }"
            ] `shouldBeShort` []

        it "keeps what a loop doesn't change as it was before the loop" $
            [ "int f(const uint8_t list[8], uint8_t n) {"
            , "  uint32_t i = 0;"
            , "  while (i < 8 && list[i] != n) { ++i; }"
            , "  if (i == 8) { return -1; }"
            , "  uint32_t j = 0;"
            , "  while (j < 8) { ++j; }"
            , "  return list[i];"
            , "}"
            ] `shouldBeShort` []

        it "narrows a for loop's body by its condition" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t keys[128]) { for (int i = 0; i < 4; ++i) { use(keys + i * 32); } }"
            ] `shouldBeShort` []

        it "keeps what a loop's condition says past branches in its body" $
            [ "void use(const uint8_t key[32]);"
            , "bool ready(int k);"
            , "void f(const uint8_t keys[128]) {"
            , "    for (int i = 0; i < 4; ++i) {"
            , "        if (ready(i)) { if (ready(0)) { ready(1); } }"
            , "        use(keys + i * 32);"
            , "    }"
            , "}"
            ] `shouldBeShort` []

        it "puts a loop's bound and a length check together" $
            [ "void use(const uint8_t key[32]);"
            , "int f(const uint8_t *data, uint16_t length, uint16_t count) {"
            , "    if (length < count * 32) { return -1; }"
            , "    for (uint16_t i = 0; i < count; ++i) { use(&data[i * 32]); }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "keeps a count made in a loop no bigger than the loop's index" $
            [ "void use(const uint8_t key[32]);"
            , "bool good(int k);"
            , "int f(void) {"
            , "    int found[8];"
            , "    int count = 0;"
            , "    for (int i = 0; i < 8; ++i) {"
            , "        if (good(i)) { found[count] = i; ++count; }"
            , "    }"
            , "    return count;"
            , "}"
            ] `shouldBeShort` []

        it "keeps a cursor moved by the same step as a loop's index" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t data[256]) {"
            , "    uint16_t offset = 0;"
            , "    for (uint16_t j = 0; j < 8; ++j) { use(data + offset); offset += 32; }"
            , "}"
            ] `shouldBeShort` []

        let merge step skip =
                [ "int f(int out[_Nonnull 16], const int a[_Nonnull 8], uint32_t na, const int b[_Nonnull 8], uint32_t nb) {"
                , "  if (na > 8 || nb > 8) { return 0; }"
                , "  uint32_t i = 0;"
                , "  uint32_t j = 0;"
                , "  uint32_t k = 0;"
                , "  while (i < na && j < nb) {"
                , "    " <> skip
                , "    if (a[i] <= b[j]) { out[k] = a[i]; ++i; } else { out[k] = b[j]; ++j; }"
                , "    " <> step
                , "  }"
                , "  return 0;"
                , "}"
                ]
        it "keeps a sum of counters that no way round a loop makes bigger" $
            merge "++k;" "" `shouldBeShort` []

        it "takes a way round a loop that goes back early as one of its ways" $
            merge "++k;" "if (a[i] == b[j]) { ++i; continue; }" `shouldBeShort` []

        it "doesn't take a counter moved by what isn't a constant as one" $
            merge "k += na;" "" `shouldBeShort` ["index out[k]: has 16, 0..4294967295", "index out[k]: has 16, 0..4294967295"]

        let doubling step =
                [ "static void need(int *_Nonnull arr, uint32_t index) { arr[index] = 0; }"
                , "void f(int tmp[_Nonnull 1024], uint32_t count) {"
                , "  if (count > 1024 || count < 2) { return; }"
                , "  for (uint32_t size = 1; size < count; " <> step <> ") { need(tmp, size - 1); }"
                , "}"
                ]
        it "keeps what a variable given twice itself was at least" $
            doubling "size = 2 * size" `shouldBeShort` []

        it "keeps what a variable added to itself was at least" $
            doubling "size += size" `shouldBeShort` []

        it "doesn't keep what a variable given half itself was at least" $
            doubling "size = size / 2" `shouldBeShort` ["need#1 needs: has 1024, up to 4294967296"]

        it "knows an index is within a buffer from several facts together" $
            [ "void f(int *_Nonnull buf, uint32_t buf_size, uint32_t left, uint32_t n) {"
            , "  if (left > buf_size || n > buf_size - left) { return; }"
            , "  uint32_t k = left;"
            , "  for (uint32_t i = 0; i < n; ++i) { buf[k] = 0; ++k; }"
            , "}"
            ] `shouldBeShort` []

        it "reaches a for loop's step only through its body" $
            [ "int f(int n) { int j = 0; for (int i = 0; i < n; i = j + 1) { j = i; } return j; }"
            ] `shouldBeShort` []

        it "keeps an outer loop's bound on its index past an inner loop" $
            [ "bool same(uint32_t a, uint32_t b);"
            , "void f(void) {"
            , "    int32_t found[16];"
            , "    for (uint32_t i = 0; i < 16; ++i) {"
            , "        for (uint32_t j = 0; j < 4; ++j) { if (same(i, j)) { break; } }"
            , "        found[i] = 1;"
            , "    }"
            , "}"
            ] `shouldBeShort` []

        it "doesn't take a for loop left by a break as its condition being false" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "bool stop(uint32_t i);"
            , "void f(void) { uint32_t i; for (i = 10; i > 0; --i) { if (stop(i)) { break; } } uint8_t buf[4]; use(buf, i); }"
            ] `shouldBeShort` ["use#1 vs #2: has 4, up to 10"]

        it "doesn't take a while loop left by a break as its condition being false" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "bool stop(uint32_t i);"
            , "void f(void) { uint32_t i = 10; while (i > 0) { if (stop(i)) { break; } --i; } uint8_t buf[4]; use(buf, i); }"
            ] `shouldBeShort` ["use#1 vs #2: has 4, up to 10"]

    describe "tables of functions" $ do
        let table use =
                [ "typedef const void *_Nonnull get_cb(const void *_Nonnull arr, uint32_t index);"
                , "typedef void set_cb(void *_Nonnull arr, uint32_t index, const void *_Nonnull val);"
                , "typedef struct Funcs { get_cb *_Nonnull get; set_cb *_Nonnull set; } Funcs;"
                , "typedef struct Item { int key; } Item;"
                , "static const void *_Nonnull item_get(const void *_Nonnull arr, uint32_t index) { const Item *items = (const Item *)arr; return &items[index]; }"
                , "static void item_set(void *_Nonnull arr, uint32_t index, const void *_Nonnull val) { Item *items = (Item *)arr; const Item *item = (const Item *)val; items[index] = *item; }"
                , "static const Funcs item_funcs = { item_get, item_set };"
                , "static void reverse(void *_Nonnull arr, uint32_t count, const Funcs *_Nonnull funcs) {"
                , "  for (uint32_t i = 0; i < count / 2; ++i) {"
                , "    const void *a = funcs->get(arr, i);"
                , "    funcs->set(arr, count - 1 - i, a);"
                , "  }"
                , "}"
                , "void f(Item items[_Nonnull 8]) { reverse(items, 8, &item_funcs); }"
                , use
                ]
        it "checks what's given a table as if written for each table it's given" $
            table "void g(Item items[_Nonnull 8]) { reverse(items, 9, &item_funcs); }"
                `shouldBeShort` ["reverse@item_funcs#1 needs: has 8, up to 9"]

        it "doesn't copy for a table used other than by giving its address" $
            table "void g(Item items[_Nonnull 8]) { const Funcs *funcs = &item_funcs; reverse(items, 8, funcs); }"
                `shouldBeShort` ["index items[index]: unknown, 0..4294967295", "index items[index]: unknown, 0..4294967295"]

    describe "functions given as arguments" $ do
        let each use =
                [ "typedef int get_cb(const void *_Nonnull arr, uint32_t index);"
                , "typedef struct Item { int key; } Item;"
                , "static int item_get(const void *_Nonnull arr, uint32_t index) { const Item *items = (const Item *)arr; return items[index].key; }"
                , "static int last(get_cb *_Nonnull get, const void *_Nonnull arr, uint32_t count) {"
                , "  int s = 0;"
                , "  for (uint32_t i = 0; i < count; ++i) { s = get(arr, i); }"
                , "  return s;"
                , "}"
                , use
                ]
        it "checks what's given a function as if written for that function" $
            each "int f(const Item items[_Nonnull 8]) { return last(item_get, items, 8); }"
                `shouldBeShort` []

        it "reports an array too short for the function it's given with" $
            each "int f(const Item items[_Nonnull 8]) { return last(item_get, items, 9); }"
                `shouldBeShort` ["last@item_get#1 needs: has 8, up to 9"]

        it "doesn't copy for a function used other than by giving it to a call" $
            each "int f(const Item items[_Nonnull 8]) { get_cb *get = item_get; return last(get, items, 8); }"
                `shouldBeShort` ["index items[index]: unknown, 0..4294967295"]

        it "tells a variable with the name of a function apart from it" $
            each "int g(const Item items[_Nonnull 8]) { return last(item_get, items, 8); }\nint f(get_cb *_Nonnull item_get, const Item items[_Nonnull 8]) { return last(item_get, items, 9); }"
                `shouldBeShort` []

        it "leaves out a copied function that nothing calls any more" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["size", "create", "drop"])) [("test.c",
                [ "typedef struct Friend { int list[8]; } Friend;"
                , "typedef struct Dht { Friend *_Nullable friends; uint32_t num_friends; } Dht;"
                , "typedef void gather_cb(int v, void *_Nonnull userdata);"
                , "Dht *_Nullable create(void) {"
                , "  Dht *dht = (Dht *)calloc(1, sizeof(Dht));"
                , "  if (dht == nullptr) { return nullptr; }"
                , "  dht->friends = (Friend *)calloc(4, sizeof(Friend));"
                , "  if (dht->friends == nullptr) { return nullptr; }"
                , "  dht->num_friends = 4;"
                , "  return dht;"
                , "}"
                , "void drop(Dht *_Nonnull dht) { if (dht->num_friends > 0) { --dht->num_friends; } }"
                , "static bool in_lists(const Dht *_Nonnull dht, uint32_t num_friends, int v) {"
                , "  for (uint32_t i = 0; i < num_friends; ++i) { if (dht->friends[i].list[0] == v) { return true; } }"
                , "  return false;"
                , "}"
                , "static uint32_t gather_one(const Dht *_Nonnull dht, uint32_t friend_index, int v, gather_cb *_Nonnull callback, void *_Nonnull userdata) {"
                , "  if (in_lists(dht, friend_index, v)) { return 0; }"
                , "  callback(v, userdata);"
                , "  return 1;"
                , "}"
                , "static void gather(const Dht *_Nonnull dht, gather_cb *_Nonnull callback, void *_Nonnull userdata) {"
                , "  uint32_t entries = 0;"
                , "  for (uint32_t i = 0; i < 2 && i < dht->num_friends; ++i) {"
                , "    entries += gather_one(dht, i, 1, callback, userdata);"
                , "    entries += gather_one(dht, i, 2, callback, userdata);"
                , "  }"
                , "}"
                , "static void count(int v, void *_Nonnull userdata) { uint32_t *n = (uint32_t *)userdata; *n += 1; }"
                , "uint32_t size(const Dht *_Nonnull dht) { uint32_t n = 0; gather(dht, count, &n); return n; }"
                ])] >>= (`shouldMatchList` [])

    describe "a void pointer given without a cast" $ do
        let nodes use =
                [ "typedef struct Node { int x; int y; } Node;"
                , use
                , "int f(void) { Node nodes[2] = {{0}}; return last(nodes, 16); }"
                ]
        it "doesn't take its bytes for as many elements of a parameter" $
            nodes "static int get(const Node *_Nonnull nodes, uint32_t index) { return nodes[index].x; }\nstatic int last(const void *_Nonnull arr, uint32_t count) { int s = 0; for (uint32_t i = 0; i < count; ++i) { s = get(arr, i); } return s; }"
                `shouldBeShort` ["get#1 needs: unknown, up to 16"]

        it "doesn't take its bytes for as many elements of a variable" $
            nodes "static int last(const void *_Nonnull arr, uint32_t count) { const Node *nodes = arr; int s = 0; for (uint32_t i = 0; i < count; ++i) { s = nodes[i].x; } return s; }"
                `shouldBeShort` ["index nodes[i]: unknown, 0..15"]

    describe "a struct variable starting with a list" $ do
        let filled capacity =
                [ "typedef struct Node { int x; int y; } Node;"
                , "struct Ctx { Node *_Nonnull clients; uint32_t clients_capacity; uint32_t num_clients; };"
                , "static void put(struct Ctx *_Nonnull ctx, int v) {"
                , "  if (ctx->num_clients >= ctx->clients_capacity) { return; }"
                , "  ctx->clients[ctx->num_clients].x = v;"
                , "  ++ctx->num_clients;"
                , "}"
                , "void f(uint32_t n) {"
                , "  Node vals[8] = {{0}};"
                , "  struct Ctx ctx = {vals, " <> capacity <> ", 0};"
                , "  for (uint32_t i = 0; i < n; ++i) { put(&ctx, 1); }"
                , "}"
                ]
        it "knows the fields have the values of the list" $
            filled "8" `shouldBeShort` []

        it "reports a length in the list that's more than the array given with it has" $
            filled "9" `shouldBeShort` ["ctx.clients vs ctx.clients_capacity: has 8, up to 9"]

    describe "a struct variable given to a call by its address" $ do
        let given stored =
                [ "typedef struct Node { int x; int y; } Node;"
                , "struct Ctx { Node *_Nonnull clients; uint32_t clients_capacity; uint32_t num_clients; };"
                , "static void put(struct Ctx *_Nonnull ctx, int v) {"
                , stored
                , "  if (ctx->num_clients >= ctx->clients_capacity) { return; }"
                , "  ctx->clients[ctx->num_clients].x = v;"
                , "  ++ctx->num_clients;"
                , "}"
                , "static int last(const Node *_Nonnull nodes, uint32_t number) { int s = 0; for (uint32_t i = 0; i < number; ++i) { s = nodes[i].x; } return s; }"
                , "int f(void) {"
                , "  Node vals[8] = {{0}};"
                , "  struct Ctx ctx = {vals, 8, 0};"
                , "  put(&ctx, 1);"
                , "  return last(vals, ctx.clients_capacity);"
                , "}"
                ]
        it "keeps what's known of the fields the call doesn't store to" $
            given "" `shouldBeShort` []

        it "forgets a field the call may store to" $
            given "  if (v == 7) { ctx->clients_capacity = 100; return; }"
                `shouldBeShort` ["last#1 needs: has 8, up to 4294967295"]

    describe "a size chosen by a flag" $ do
        let packed cond =
                [ "void net_pack_u16(uint8_t bytes[_Nonnull 2], uint16_t v);"
                , "int f(bool member, uint16_t n) {"
                , "  const uint32_t response_size = member ? 40 : 38;"
                , "  VLA(uint8_t, response, response_size);"
                , "  response[0] = 0;"
                , "  if (" <> cond <> ") { net_pack_u16(response + 38, n); }"
                , "  return 0;"
                , "}"
                ]
        it "is the size for the flag where the flag is tested again" $
            packed "member" `shouldBeShort` []

        it "is the other size where the flag isn't set" $
            packed "!member" `shouldBeShort` ["net_pack_u16#1 needs 2, has 0"]

    describe "a count stored through a function given its new value" $ do
        let counted most step =
                [ "typedef struct Mod { uint16_t num; } Mod;"
                , "static void apply_new(Mod *_Nonnull mod, uint16_t num) { mod->num = num; }"
                , "bool add(Mod *_Nonnull mod) { if (mod->num >= " <> most <> ") { return false; } apply_new(mod, mod->num + 1); return true; }"
                , "bool del(Mod *_Nonnull mod) { if (mod->num == 0) { return false; } apply_new(mod, mod->num " <> step <> "); return true; }"
                , "void clear(Mod *_Nonnull mod) { mod->num = 0; }"
                , "int use(const Mod *_Nonnull mod) { int table[31] = {0}; return table[mod->num]; }"
                ]
            checked code = filesSizeErrorsIn (ClosedExcept (Set.fromList ["add", "del", "clear", "use"])) [("test.c", code)]
        it "is no more than the most it's compared with before it's counted up" $
            checked (counted "30" "- 1") >>= (`shouldMatchList` [])

        it "reports the count where that's one more than the array has" $
            checked (counted "31" "- 1") >>= (`shouldMatchList` ["index table[mod->num]: has 31, 0..31"])

        it "reports the count where a function gives it more than that" $
            checked (counted "30" "+ 2") >>= (`shouldMatchList` ["index table[mod->num]: has 31, 0..65535"])

    describe "a count kept in the elements of a struct's array" $ do
        let counted value =
                [ "typedef struct Cnt { uint32_t n; uint8_t b[8]; } Cnt;"
                , "typedef struct Out { Cnt cs[4]; } Out;"
                , "bool add(Cnt *_Nonnull c) { if (c->n >= 8) { return false; } c->b[c->n] = 1; ++c->n; return true; }"
                , "uint8_t get(const Cnt *_Nonnull c) { return c->n == 0 ? 0 : c->b[c->n - 1]; }"
                , "void set(Out *_Nonnull o, uint32_t i) { if (i < 4) { o->cs[i].n = " <> value <> "; } }"
                ]
        it "is no more than what it's compared with where the elements are given no more" $
            counted "8" `shouldBeShort` []

        it "reports the count where an element is given more" $
            counted "200" `shouldBeShort` ["index c->b[c->n - 1]: has 8, 0..199"]

    describe "a signed number counted up from 0" $ do
        let counted more =
                [ "typedef struct Ids { int last; int id; } Ids;"
                , "bool add(Ids *_Nonnull s) { if (s->last == INT32_MAX) { return false; } ++s->last; s->id = s->last; return true; }"
                , "uint32_t get(const Ids *_Nonnull s) { return (uint32_t)s->id; }"
                ] ++ more
            negative low = ["unsigned s->id to uint32_t, least " <> low]
        it "is never negative, nor is a field given its value" $
            counted [] `shouldBeShort` []

        it "may be where it's counted down too" $
            counted ["void down(Ids *_Nonnull s) { if (s->last > -5) { --s->last; } }"] `shouldBeShort` negative "-2147483646"

        it "may be where something else is stored" $
            counted ["void put(Ids *_Nonnull s) { s->id = -1; }"] `shouldBeShort` negative "-2147483646"

        it "may be where an object starts with another value" $
            counted ["uint32_t start(void) { Ids s = {-5, -5}; add(&s); return get(&s); }"] `shouldBeShort` negative "-2147483648"

    describe "an object of an array found by a loop's counter" $ do
        let chats call =
                [ "typedef struct Peer { uint8_t key; bool nick; } Peer;"
                , "typedef struct Chat { uint8_t status; Peer *_Nullable peers; uint32_t num_peers; } Chat;"
                , "typedef struct Chats { Chat *_Nullable chats; uint16_t num_chats; } Chats;"
                , "GNU_ALLOC_SIZE(2, 3) void *vrealloc(void *p, uint32_t count, uint32_t size) { if (size != 0 && count > UINT32_MAX / size) { return nullptr; } return realloc(p, count * size); }"
                , "static Chat *_Nullable get(const Chats *_Nonnull c, uint32_t n) { if (!(n < c->num_chats && c->chats != nullptr && c->chats[n].status != 0)) { return nullptr; } return &c->chats[n]; }"
                , "static int peer_in(const Chat *_Nonnull g, uint8_t key) { for (uint32_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].key == key) { return i; } } return -1; }"
                , "static bool set_nick(Chats *_Nonnull c, uint32_t n, int peer) { Chat *g = get(c, n); if (g == nullptr) { return false; } g->peers[peer].nick = true; return true; }"
                , "bool add(Chats *_Nonnull c, uint32_t n) { Chat *g = get(c, n); if (g == nullptr || g->num_peers >= 1024) { return false; } Peer *t = (Peer *)vrealloc(g->peers, g->num_peers + 1, sizeof(Peer)); if (t == nullptr) { return false; } g->peers = t; ++g->num_peers; return true; }"
                , "void name_all(Chats *_Nonnull c) { for (uint16_t i = 0; i < c->num_chats; ++i) { Chat *g = get(c, i); if (g == nullptr) { continue; } const int p = peer_in(g, 3); if (p != -1) { " <> call <> " } } }"
                ]
        it "is the one another function finds by it" $
            chats "set_nick(c, i, p);" `shouldBeShort` []

        it "isn't once the counter has changed in the loop" $
            chats "++i; set_nick(c, i, p);" `shouldBeShort` ["index g->peers[peer]: has 0, 0..1023"]

        it "is the one a pointer to a field in it leads to" $
            [ "typedef struct Friend { uint8_t nodes[4]; uint32_t num_nodes; } Friend;"
            , "typedef struct Dht { Friend *_Nullable friends; uint16_t num_friends; } Dht;"
            , "static bool has(const uint8_t *_Nonnull array, uint32_t length, uint8_t k) { for (uint32_t i = 0; i < length; ++i) { if (array[i] == k) { return true; } } return false; }"
            , "void add(Dht *_Nonnull d, uint8_t k) { for (uint32_t i = 0; i < d->num_friends; ++i) { Friend *f = &d->friends[i]; uint32_t *const num = &f->num_nodes; if (!has(f->nodes, *num, k) && *num < 4) { f->nodes[*num] = k; ++*num; } } }"
            ] `shouldBeShort` []

    describe "two arrays made by a function given their field" $ do
        let connection more =
                [ "typedef struct Ent { uint16_t len; } Ent;"
                , "typedef struct Con { Ent *_Nullable sent; Ent *_Nullable got; } Con;"
                , "static uint8_t look(uint16_t len) { uint8_t p[501] = {0}; return p[len]; }"
                , "static bool ensure(Ent *_Nullable *_Nonnull array) { if (*array != nullptr) { return true; } Ent *n = (Ent *)calloc(8, sizeof(Ent)); if (n == nullptr) { return false; } *array = n; return true; }"
                , "bool send(Con *_Nonnull c, uint16_t i) { if (!ensure(&c->sent)) { return false; } Ent *e = &c->sent[i % 8]; e->len = 500; return true; }"
                , "bool receive(Con *_Nonnull c, uint16_t i) { if (!ensure(&c->got)) { return false; } Ent *e = &c->got[i % 8]; e->len = 1403; return true; }"
                , "uint8_t resend(const Con *_Nonnull c, uint16_t i) { if (c->sent == nullptr) { return 0; } const Ent *e = &c->sent[i % 8]; return look(e->len); }"
                ] ++ more
        it "keep the numbers in one apart from those in the other" $
            connection [] `shouldBeShort` []

        it "don't where such a function stores one in the other's field" $
            sizeErrors (connection
                [ "static void set(Ent *_Nullable *_Nonnull to, Ent *_Nullable e) { *to = e; }"
                , "void share(Con *_Nonnull c) { set(&c->sent, c->got); }"
                ]) >>= (`shouldSatisfy` elem "index p[len]: has 501, 0..1403")

    describe "a size that depends on what the callers checked" $ do
        let unwrapped atLeast result =
                [ "int32_t decrypt(uint8_t *_Nonnull plain, const uint8_t *_Nonnull data, size_t length) { if (length <= 16 || length > INT32_MAX || data[0] == 0) { return -1; } memset(plain, 0, length - 16); return (int32_t)(length - 16); }"
                , "static int helper(const uint8_t packet[_Nonnull], uint16_t length, uint8_t *_Nonnull plain) { const uint16_t encrypted = length - 24; const int n = decrypt(plain, packet + 24, encrypted); if (n < 0) { return -1; } return " <> result <> "; }"
                , "static int unwrap(uint8_t *_Nonnull data, const uint8_t packet[_Nonnull], uint16_t length) {"
                , "    if (length < " <> atLeast <> ") { return -1; }"
                , "    uint8_t *plain = (uint8_t *)malloc(length);"
                , "    if (plain == nullptr) { return -1; }"
                , "    const int n = helper(packet, length, plain);"
                , "    if (n > 0) { memcpy(data, plain, n); }"
                , "    free(plain);"
                , "    return n;"
                , "}"
                , "int f(const uint8_t *_Nonnull packet, uint16_t length) { uint8_t *d = (uint8_t *)malloc(length); if (d == nullptr) { return -1; } const int r = unwrap(d, packet, length); free(d); return r; }"
                ]
        it "is no more than a buffer that's large enough for all of them" $
            unwrapped "25" "n" `shouldBeShort` []

        it "reports a buffer that's too small where the function returns more" $
            sizeErrors (unwrapped "25" "n + 41") >>= (`shouldSatisfy` (not . null))

    describe "a number of bytes returned next to a choice of constants" $ do
        let received other =
                [ "typedef struct Sock { bool open; uint32_t have; } Sock;"
                , "static int receive(const Sock *_Nonnull s, uint8_t *_Nonnull buf, uint16_t len) { if (s->have == 0) { return s->open ? -1 : " <> other <> "; } const uint32_t size = len < s->have ? len : s->have; memset(buf, 0, size); return (int)size; }"
                , "static uint8_t sum(const uint8_t *_Nonnull b, uint16_t length) { uint8_t r = 0; for (uint16_t i = 0; i < length; ++i) { r ^= b[i]; } return r; }"
                , "uint8_t f(const Sock *_Nonnull s) { uint8_t buf[5]; const int got = receive(s, buf, 5); return got > 0 ? sum(buf, got) : 0; }"
                ]
        it "is no more than the size it was given" $
            received "0" `shouldBeShort` []

        it "reports a constant that is more" $
            received "7" `shouldBeShort` ["sum#1 vs #2: has 5, up to 7"]

    describe "a struct with a buffer and its length copied whole" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "typedef struct Out { int k; Buf buf; } Out;"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            made = "uint8_t *d = (uint8_t *)malloc(n); if (d == nullptr) { return; } "
            tooShort = ["t.data vs t.data_length: has 0, up to 900"]
        it "holds where its fields are set first" $
            (types ++ [ "void f(Buf *_Nonnull b, uint32_t n) { " <> made <> "Buf t = {nullptr}; t.data = d; t.data_length = n; *b = t; }" ]) `shouldBeShort` []

        it "holds where it starts with them" $
            (types ++ [ "void f(Buf *_Nonnull b, uint32_t n) { " <> made <> "const Buf t = {d, n}; *b = t; }" ]) `shouldBeShort` []

        it "holds where it's all zero but the buffer" $
            (types ++ [ "void f(Buf *_Nonnull b, uint32_t n) { " <> made <> "Buf t = {nullptr}; t.data = d; *b = t; }" ]) `shouldBeShort` []

        it "holds where it moves from one place to another" $
            (types ++ [ "static const Buf empty = {nullptr};", "void f(Buf *_Nonnull b, Buf *_Nonnull c) { *b = *c; *c = empty; }" ]) `shouldBeShort` []

        it "reports a length changed in a copy that's stored back" $
            sizeErrors (types ++ [ "void f(Buf *_Nonnull b) { Buf t = *b; t.data_length = 900; *b = t; }" ]) >>= (`shouldSatisfy` (not . null))

        it "reports a length without a buffer in a struct that's stored" $
            (types ++ [ "void f(Buf *_Nonnull b) { Buf t = {nullptr}; t.data_length = 900; *b = t; }" ]) `shouldBeShort` tooShort

        it "reports it in a struct that's returned" $
            (types ++ [ "static Buf make(void) { Buf t = {nullptr}; t.data_length = 900; return t; }", "void f(Buf *_Nonnull b) { *b = make(); }" ]) `shouldBeShort` tooShort

        it "reports it in a struct passed by value" $
            (types ++ [ "static uint8_t at(Buf b, uint32_t i) { return i < b.data_length ? b.data[i] : 0; }", "uint8_t f(void) { Buf t = {nullptr}; t.data_length = 900; return at(t, 3); }" ]) `shouldBeShort` tooShort

        it "reports it in a struct inside the one that's stored" $
            (types ++ [ "void f(Out *_Nonnull o) { Out t = {0}; t.buf.data_length = 900; *o = t; }" ]) `shouldBeShort` ["t.buf.data vs t.buf.data_length: has 0, up to 900"]

    describe "a struct passed by value" $ do
        let types = [ "typedef struct Idx { uint32_t i; uint8_t arr[4]; } Idx;" ]
            use change = types ++ change ++
                [ "uint8_t f(void) {"
                , "  const uint8_t buf[4] = {0};"
                , "  Idx x = {9};"
                , "  change(x);"
                , "  return buf[x.i];"
                , "}"
                ]
        it "keeps its fields where the function sets its own copy" $
            use [ "static void change(Idx x) { x.i = 0; }" ] `shouldBeShort` ["index buf[x.i]: has 4, 9..9"]

        it "reports an index where the function changes its own copy through a pointer" $
            shouldBeReported $ use
                [ "static void set(uint32_t *_Nonnull p) { *p = 0; }"
                , "static void change(Idx x) { set(&x.i); }"
                ]

        it "keeps a divisor that the function only sets in its own copy" $
            shouldBeReported $ types ++
                [ "static void change(Idx x) { x.i = 1; }"
                , "uint32_t f(uint32_t a) { Idx x = {0}; change(x); return a / x.i; }"
                ]

        it "still knows what the function needs of a struct that it only reads" $
            (types ++
                [ "static uint8_t at(Idx x) { const uint8_t buf[4] = {0}; return buf[x.i]; }"
                , "uint8_t f(void) { const Idx x = {3}; return at(x); }"
                ]) `shouldBeShort` []

    describe "memory for a number of elements" $ do
        let make element size use = [ "typedef struct Pt { int32_t x; void *p; } Pt;"
                , "void f(uint32_t n) {"
                , "  if (n > 1000) { return; }"
                , "  " <> element <> " *p = (" <> element <> " *)" <> size <> ";"
                , "  if (p == nullptr) { return; }"
                , "  for (uint32_t i = 0; i < n; ++i) { " <> use <> " }"
                , "  free(p);"
                , "}"
                ]
            ok element size use = make element size use `shouldBeShort` []
        it "has as many as the count times their size" $ do
            ok "uint32_t" "malloc(n * sizeof(uint32_t))" "p[i] = 0;"
            ok "uint32_t" "malloc(sizeof(uint32_t) * n)" "p[i] = 0;"
            ok "uint16_t" "malloc(n * sizeof(uint16_t))" "p[i] = 0;"
            ok "uint32_t" "malloc((n + 1) * sizeof(uint32_t))" "p[i + 1] = 0;"
            ok "uint32_t" "realloc(nullptr, n * sizeof(uint32_t))" "p[i] = 0;"

        it "has as many where their size depends on the platform" $ do
            ok "Pt" "malloc(n * sizeof(Pt))" "p[i].x = 0;"
            ok "Pt" "malloc(sizeof(Pt) * n)" "p[i].x = 0;"

        it "doesn't have more" $ do
            shouldBeReported $ make "uint32_t" "malloc(n * sizeof(uint32_t))" "p[i + 1] = 0;"
            shouldBeReported $ make "uint32_t" "malloc(n * sizeof(uint16_t))" "p[i] = 0;"
            shouldBeReported $ make "uint32_t" "malloc(n * 3)" "p[i] = 0;"
            shouldBeReported $ make "Pt" "malloc(n * sizeof(Pt))" "p[i + 1].x = 0;"
            shouldBeReported $ make "Pt" "malloc(n * sizeof(int32_t))" "p[i].x = 0;"

        it "doesn't take a size that may wrap round" $ do
            let wraps element use = filter (/= "  if (n > 1000) { return; }") (make element ("malloc(n * sizeof(" <> element <> "))") use)
            shouldBeReported $ wraps "uint32_t" "p[i] = 0;"
            shouldBeReported $ wraps "Pt" "p[i].x = 0;"

    describe "a buffer and its length reached through a pointer that changes" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; struct Buf *next; } Buf;"
                , "typedef struct Out { Buf *_Nullable cur; int k; } Out;"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            changed set change = types ++ [ "void f(Out *_Nonnull o, const Out *_Nonnull p) { if (o->cur == nullptr) { return; } " <> set <> change <> " }" ]
            tooLong = ["o->cur->data vs o->cur->data_length: has 0, up to 900"]
        it "holds where the length is set back first" $
            changed "o->cur->data_length = 0; " "o->cur = o->cur->next;" `shouldBeShort` []

        it "holds where another field changes" $
            changed "o->cur->data_length = 900; " "o->k = 1; o->cur->data_length = 0;" `shouldBeShort` []

        it "reports it where the pointer moves on" $
            changed "o->cur->data_length = 900; " "o->cur = o->cur->next;" `shouldBeShort` tooLong

        it "reports it where the pointer is cleared" $
            changed "o->cur->data_length = 900; " "o->cur = nullptr;" `shouldBeShort` tooLong

        it "reports it where the struct with the pointer is stored whole" $
            changed "o->cur->data_length = 900; " "*o = *p;" `shouldBeShort` tooLong

    describe "a buffer and its length in an element at a computed index" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "typedef struct Bufs { Buf bs[4]; uint32_t i; } Bufs;"
                , "typedef struct Peer { uint8_t nick[8]; uint8_t nick_len; bool seen; } Peer;"
                , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
                , "GNU_ALLOC_SIZE(2, 3) void *vrealloc(void *p, uint32_t count, uint32_t size);"
                , "void *vrealloc(void *p, uint32_t count, uint32_t size) { if (size != 0 && count > UINT32_MAX / size) { return nullptr; } return realloc(p, count * size); }"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                , "uint8_t last(const Peer *_Nonnull p) { return p->nick_len == 0 ? 0 : p->nick[p->nick_len - 1]; }"
                ]
            bufs body = types ++ [ "void f(Bufs *_Nonnull o, uint32_t j) { if (j >= 3 || o->i >= 3) { return; } " <> body <> " }" ]
            add body = types ++ [ "bool add(Group *_Nonnull g) { if (g->num_peers >= 1000) { return false; } Peer *t = (Peer *)vrealloc(g->peers, g->num_peers + 1, sizeof(Peer)); if (t == nullptr) { return false; } g->peers = t; " <> body <> " ++g->num_peers; return true; }" ]
        it "reports a length stored at an index kept in a struct" $
            bufs "o->bs[o->i].data_length = 900;" `shouldBeShort` ["o->bs[o->i].data vs o->bs[o->i].data_length: unknown, up to 900"]

        it "reports a length stored at a sum" $
            bufs "o->bs[j + 1].data_length = 900;" `shouldBeShort` ["o->bs[j + 1].data vs o->bs[j + 1].data_length: unknown, up to 900"]

        it "reports a length counted up there" $
            sizeErrors (bufs "++o->bs[j + 1].data_length;") >>= (`shouldSatisfy` (not . null))

        it "reports a length whose address is given to another function" $
            sizeErrors (types ++
                [ "static void set(uint32_t *_Nonnull p) { *p = 900; }"
                , "void f(Bufs *_Nonnull o, uint32_t j) { if (j >= 3) { return; } set(&o->bs[j + 1].data_length); }"
                ]) >>= (`shouldSatisfy` (not . null))

        it "allows a length of 0 there" $
            bufs "o->bs[j + 1].data_length = 0;" `shouldBeShort` []

        it "allows a length that fits a fixed array, and other fields" $
            add "g->peers[g->num_peers].seen = true; g->peers[g->num_peers].nick_len = 8;" `shouldBeShort` []

        it "reports one that doesn't fit it" $
            add "g->peers[g->num_peers].nick_len = 9;" `shouldBeShort` ["g->peers[g->num_peers].nick vs g->peers[g->num_peers].nick_len: has 8, up to 9"]

        it "allows the last element to take the place of another" $
            (types ++ [ "void drop(Group *_Nonnull g, uint32_t i) { if (i >= g->num_peers) { return; } g->peers[i] = g->peers[g->num_peers - 1]; --g->num_peers; }" ]) `shouldBeShort` []

    describe "a buffer and its length next to a store through another pointer" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "static const Buf empty = {nullptr};"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            both body = types ++ [ "void f(Buf *_Nonnull b, Buf *_Nonnull c) { " <> body <> " }" ]
            tooLong = ["b->data vs b->data_length: has 0, up to 900"]
        it "reports a length that's too long before the other's length is stored" $
            both "b->data_length = 900; c->data_length = 0;" `shouldBeShort` tooLong

        it "reports it before the other struct is stored whole" $
            both "b->data_length = 900; *c = empty;" `shouldBeShort` tooLong

        it "holds where the buffer moves from one to the other" $
            both "b->data = c->data; b->data_length = c->data_length; c->data = nullptr; c->data_length = 0;" `shouldBeShort` []

        it "reports it where only the length moves" $
            both "b->data_length = c->data_length; c->data = nullptr; c->data_length = 0;" `shouldBeShort` ["b->data vs b->data_length: has 0, up to 4294967295"]

    describe "an initialiser list without the inner braces" $ do
        let types = [ "typedef struct In { uint32_t p; uint32_t q; } In;", "typedef struct Out { In in; uint32_t n; uint32_t m; } Out;" ]
            at field list = types ++ [ "uint8_t f(void) { const uint8_t b[4] = {0}; const Out t = {" <> list <> "}; return b[t." <> field <> "]; }" ]
        it "reports an index that a later element sets" $
            at "m" "0, 1, 0, 100" `shouldBeShort` ["index b[t.m]: has 4, 0..4294967295"]

        it "reports the second field of the inner struct" $
            at "in.q" "0, 100, 0, 0" `shouldBeShort` ["index b[t.in.q]: has 4, 0..4294967295"]

        it "knows a field that a list with all braces leaves out or sets to 0" $ do
            at "m" "{0, 1}, 5" `shouldBeShort` []
            at "n" "{0, 1}, 0, 100" `shouldBeShort` []

        it "knows it after a struct that's copied" $
            (types ++ [ "uint8_t f(In in) { const uint8_t b[4] = {0}; const Out t = {in, 5}; return b[t.m]; }" ]) `shouldBeShort` []

    describe "a buffer and its length whose pointer is declared again" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "typedef struct Bufs { Buf bs[4]; } Bufs;"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            blocks n = types ++ [ "void f(Buf *_Nonnull x, Buf *_Nonnull y) { { Buf *b = x; b->data_length = " <> n <> "; } { Buf *b = y; b->data_length = 0; } }" ]
            indices n = types ++ [ "void f(Bufs *_Nonnull o) { { uint32_t i = 1; o->bs[i].data_length = " <> n <> "; } { uint32_t i = 2; o->bs[i].data_length = 0; } }" ]
        it "reports a length that's too long in the first block" $ do
            blocks "900" `shouldBeShort` ["b->data vs b->data_length: has 0, up to 900"]
            indices "900" `shouldBeShort` ["o->bs[i].data vs o->bs[i].data_length: has 0, up to 900"]

        it "holds where both are set right" $ do
            blocks "0" `shouldBeShort` []
            indices "0" `shouldBeShort` []

        it "holds in a loop that sets the buffer and its length" $
            (types ++
                [ "void f(Bufs *_Nonnull o) {"
                , "  for (uint32_t i = 0; i < 4; ++i) {"
                , "    Buf *b = &o->bs[i];"
                , "    uint8_t *d = (uint8_t *)malloc(8);"
                , "    if (d == nullptr) { continue; }"
                , "    b->data = d;"
                , "    b->data_length = 8;"
                , "  }"
                , "}"
                ]) `shouldBeShort` []

    describe "a local struct with a buffer and its length that something points to" $ do
        let types = [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;" ]
            f body = types ++ [ "uint8_t f(uint32_t i) { uint8_t z[4] = {0}; Buf t = {nullptr}; " <> body <> " }" ]
            tooLong = ["t.data vs t.data_length: has 4, up to 900"]
        it "reports a length that's too long where its address is taken" $ do
            f "t.data = z; t.data_length = 900; const Buf *b = &t; return i < b->data_length ? b->data[i] : 0;" `shouldBeShort` tooLong
            f "t.data = z; t.data_length = 900; const Buf *b = nullptr; b = &t; return i < t.data_length ? t.data[i] : 0;" `shouldBeShort` tooLong

        it "reports a length stored through a pointer" $
            sizeErrors (f "t.data = z; uint32_t *p = &t.data_length; *p = 900; return i < t.data_length ? t.data[i] : 0;") >>= (`shouldSatisfy` (not . null))

        it "holds where the length fits" $ do
            f "t.data = z; t.data_length = 4; const Buf *b = &t; return i < b->data_length ? b->data[i] : 0;" `shouldBeShort` []
            f "Buf *b = &t; b->data = z; b->data_length = 4; return i < t.data_length ? t.data[i] : 0;" `shouldBeShort` []

    describe "an array of structs with a buffer and its length that starts with a list" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "typedef struct Out { int k; Buf bufs[2]; } Out;"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            f body = types ++ [ "void f(Buf *_Nonnull b, uint32_t k) { uint8_t z[4] = {0}; if (k >= 2) { return; } " <> body <> " }" ]
        it "reports a length that's too long" $ do
            f "const Buf t[2] = {{nullptr}, {nullptr, 900}}; get(&t[k], 3);" `shouldBeShort` ["t[1].data vs t[1].data_length: has 0, up to 900"]
            f "const Buf t[2] = {{z, 5}}; get(&t[k], 3);" `shouldBeShort` ["t[0].data vs t[0].data_length: has 4, up to 5"]

        it "reports it in an array inside a struct" $
            f "const Out t = {1, {{z, 5}}}; get(&t.bufs[k], 3);" `shouldBeShort` ["t.bufs[0].data vs t.bufs[0].data_length: has 4, up to 5"]

        it "reports a list without the inner braces, which we don't follow" $
            sizeErrors (f "const Buf t[2] = {z, 4, z, 900}; get(&t[k], 3);") >>= (`shouldSatisfy` (not . null))

        it "holds where the lengths fit" $ do
            f "const Buf t[2] = {{z, 4}, {z, sizeof(z)}}; get(&t[k], 3);" `shouldBeShort` []
            f "const Buf t[2] = {{0}}; get(&t[k], 3);" `shouldBeShort` []

    describe "constants" $ do
        let at decls size ix = decls ++ [ "uint8_t f(void) { const uint8_t b[" <> size <> "] = {0}; return b[" <> ix <> "]; }" ]
            small = [ "typedef uint8_t Small;", "typedef Small Tiny;" ]
        it "are cut off by a cast to a typedef" $ do
            at (small ++ [ "#define MAX_N ((Small)300)" ]) "MAX_N" "43" `shouldBeShort` []
            at (small ++ [ "#define MAX_N ((Small)300)" ]) "MAX_N" "44" `shouldBeShort` ["index b[44]: has 44, 44..44"]
            at small "(Tiny)300" "44" `shouldBeShort` ["index b[44]: has 44, 44..44"]

        it "wrap around where they're unsigned" $ do
            at [ "#define MAX_N (4000000000U + 294967304U)" ] "MAX_N" "7" `shouldBeShort` []
            at [ "#define MAX_N (4000000000U + 294967304U)" ] "MAX_N" "8" `shouldBeShort` ["index b[8]: has 8, 8..8"]

        it "aren't calculated in a typedef of a floating-point type" $
            at [ "typedef double Real;", "#define MAX_N ((uint32_t)((Real)7 / 2 * 3))" ] "10" "MAX_N" `shouldBeShort` ["index b[MAX_N]: has 10, 0..4294967295"]

        it "keep their value in other sums" $
            at [ "#define SIZE_A (255 + 1)", "#define SIZE_B (SIZE_A * 2 - sizeof(uint32_t))" ] "SIZE_B" "507" `shouldBeShort` []

    describe "an element whose index is written in two ways" $ do
        let types = [ "#define FIRST 0", "#define SECOND 1", "typedef struct Out { uint32_t a[8]; uint8_t b[8]; } Out;" ]
            f stored read' = types ++ [ "uint8_t f(Out *_Nonnull s, uint32_t v) { if (s->a[" <> read' <> "] >= 8) { return 0; } s->a[" <> stored <> "] = v; return s->b[s->a[" <> read' <> "]]; }" ]
        it "reports it where it changed" $ do
            f "FIRST" "0" `shouldBeShort` ["index s->b[s->a[0]]: has 8, 0..4294967295"]
            f "0x1" "1" `shouldBeShort` ["index s->b[s->a[1]]: has 8, 0..4294967295"]

        it "knows it where another one changed" $ do
            f "SECOND" "0" `shouldBeShort` []
            f "0x2" "SECOND" `shouldBeShort` []

    describe "a pointer to a part of an object that's replaced" $ do
        let types =
                [ "typedef struct In { uint32_t n; } In;"
                , "typedef struct Node { In in; } Node;"
                , "typedef struct Out { Node *_Nonnull sub; uint8_t b[8]; } Out;"
                , "static void swap(Out *_Nonnull s, Node *_Nonnull o) { s->sub = o; }"
                ]
            f body = types ++ [ "uint8_t f(Out *_Nonnull s, Node *_Nonnull o) { " <> body <> " }" ]
            unknown = ["index s->b[s->sub->in.n]: has 8, 0..4294967295"]
        it "says nothing about the new object" $ do
            f "In *p = &s->sub->in; s->sub = o; if (p->n >= 8) { return 0; } return s->b[s->sub->in.n];" `shouldBeShort` unknown
            f "In *p = &s->sub->in; swap(s, o); if (p->n >= 8) { return 0; } return s->b[s->sub->in.n];" `shouldBeShort` unknown

        it "doesn't through a pointer to a part of that" $
            f "In *p = &s->sub->in; uint32_t *q = &p->n; s->sub = o; if (*q >= 8) { return 0; } return s->b[s->sub->in.n];" `shouldBeShort` unknown

        it "doesn't where the next round of a loop reads it" $
            f "In *p = &s->sub->in; for (uint32_t i = 0; i < 2; ++i) { if (p->n >= 8) { return 0; } if (i == 1) { return s->b[s->sub->in.n]; } s->sub = o; } return 0;" `shouldBeShort` unknown

        it "names the same place until then" $ do
            f "In *p = &s->sub->in; if (p->n >= 8) { return 0; } const uint8_t r = s->b[s->sub->in.n]; s->sub = o; return r;" `shouldBeShort` []
            f "In *p = &s->sub->in; if (p->n == 9) { swap(s, o); return 0; } if (p->n >= 8) { return 0; } return s->b[s->sub->in.n];" `shouldBeShort` []

    describe "buffers in a union" $ do
        it "aren't taken to be as long as the length next to them" $
            [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
            , "typedef struct Raw { uint64_t x; uint64_t y; } Raw;"
            , "typedef union Both { Buf buf; Raw raw; } Both;"
            , "void f(Both *_Nonnull b) { b->raw.x = 0; b->raw.y = 900; }"
            , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
            ] `shouldBeShort` ["index b->data[i]: unknown, 0..4294967294"]

    describe "a struct written as raw bytes" $ do
        let types =
                [ "typedef struct Buf { uint8_t *data; uint32_t data_length; } Buf;"
                , "uint8_t get(const Buf *_Nonnull b, uint32_t i) { return i < b->data_length ? b->data[i] : 0; }"
                ]
            holder =
                [ "typedef struct Hold { uint8_t *p; uint8_t k; } Hold;"
                , "void init(Hold *_Nonnull h) { uint8_t *q = (uint8_t *)malloc(8); if (q != nullptr) { h->p = q; } }"
                , "uint8_t get(const Hold *_Nonnull h) { return h->p == nullptr ? 0 : h->p[5]; }"
                ]
            anyLength = ["index b->data[i]: unknown, 0..4294967294"]
        it "doesn't have a buffer as long as its length says" $ do
            (types ++ [ "void f(Buf *_Nonnull b, const uint8_t d[16]) { memcpy(b, d, sizeof(Buf)); }" ]) `shouldBeShort` anyLength
            (types ++ [ "void f(Buf *_Nonnull b) { memset(b, 0xff, sizeof(Buf)); }" ]) `shouldBeShort` anyLength

        it "doesn't where it's part of the one that's written" $
            (types ++ [ "typedef struct Out { int k; Buf buf; } Out;", "void f(Out *_Nonnull o, const uint8_t d[24]) { memcpy(o, d, sizeof(Out)); }" ]) `shouldBeShort` anyLength

        it "doesn't where only a part of another one is copied" $
            (types ++ [ "void f(Buf *_Nonnull b, const Buf *_Nonnull c) { memcpy(b, c, 8); }" ]) `shouldBeShort` anyLength

        it "doesn't have a buffer of the size that's stored in it elsewhere" $
            (holder ++ [ "void f(Hold *_Nonnull h, const uint8_t d[16]) { memcpy(h, d, sizeof(Hold)); }" ]) `shouldBeShort` ["index h->p[5]: unknown, 5..5"]

        it "still does where it's zeroed or another one is copied whole" $ do
            (types ++ [ "void f(Buf *_Nonnull b) { memset(b, 0, sizeof(Buf)); }" ]) `shouldBeShort` []
            (types ++ [ "void f(Buf *_Nonnull b, const Buf *_Nonnull c) { memcpy(b, c, sizeof(Buf)); }" ]) `shouldBeShort` []
            (types ++ [ "void f(Buf b[4], const Buf c[4]) { memcpy(b, c, 4 * sizeof(Buf)); }" ]) `shouldBeShort` []
            (types ++ [ "static int cmp(const void *_Nonnull a, const void *_Nonnull b) { return 0; }", "void f(Buf b[4]) { qsort(b, 4, sizeof(Buf), cmp); }" ]) `shouldBeShort` []
            (holder ++ [ "void f(Hold *_Nonnull h, const Hold *_Nonnull g) { memcpy(h, g, sizeof(Hold)); }" ]) `shouldBeShort` []

        it "still does where bytes only go to another member" $
            (types ++ [ "typedef struct Out { uint8_t key[8]; Buf buf; } Out;", "void f(Out *_Nonnull o, const uint8_t d[8]) { memcpy(o->key, d, 8); }" ]) `shouldBeShort` []

        it "reports a length that's too long in the one that's copied" $
            (types ++ [ "void f(Buf *_Nonnull b) { Buf t = {nullptr}; t.data_length = 900; memcpy(b, &t, sizeof(Buf)); }" ])
                `shouldBeShort` ["t.data vs t.data_length: has 0, up to 900"]

    describe "callbacks that may be the program's or a client's" $ do
        let inside outside code = filesSizeErrorsIn (ClosedExcept (Set.fromList outside)) [("test.c", code)]
            picks =
                [ "typedef uint32_t pick_cb(void);"
                , "static uint32_t first(void) { return 3; }"
                , "static uint32_t last(void) { return 7; }"
                , "static uint8_t use(pick_cb *_Nonnull pick) { const uint8_t b[8] = {0}; return b[pick()]; }"
                ]
        it "knows what the callback gives back where only the program supplies one" $
            inside ["f"] (picks ++ [ "uint8_t f(bool end) { return use(end ? last : first); }" ]) >>= (`shouldMatchList` [])

        it "doesn't where a client may supply one instead" $
            inside ["f"] (picks ++ [ "uint8_t f(pick_cb *_Nullable pick) { return use(pick == nullptr ? first : pick); }" ])
                >>= (`shouldMatchList` ["index b[pick()]: has 8, any..any"])

        it "doesn't where a client may set the field that holds it" $
            inside ["set", "set_first", "f"]
                [ "typedef uint32_t pick_cb(void);"
                , "typedef struct Picker { pick_cb *_Nonnull pick; } Picker;"
                , "static uint32_t first(void) { return 3; }"
                , "void set_first(Picker *_Nonnull p) { p->pick = first; }"
                , "void set(Picker *_Nonnull p, pick_cb *_Nonnull pick) { p->pick = pick; }"
                , "uint8_t f(const Picker *_Nonnull p) { const uint8_t b[8] = {0}; return b[p->pick()]; }"
                ] >>= (`shouldMatchList` ["index b[p->pick()]: has 8, any..any"])

        it "doesn't where a client can fill in the struct that holds it" $ do
            let files =
                    [ ("picker.h", [ "typedef uint32_t pick_cb(void);", "typedef struct Picker { pick_cb *_Nonnull pick; } Picker;", "uint8_t f(const Picker *_Nonnull p);" ])
                    , ("test.c",
                        [ "static uint32_t first(void) { return 3; }"
                        , "static const Picker own = { first };"
                        , "static uint8_t use(const Picker *_Nonnull p) { const uint8_t b[8] = {0}; return b[p->pick()]; }"
                        , "uint8_t g(void) { return use(&own); }"
                        , "uint8_t f(const Picker *_Nonnull p) { return use(p); }"
                        ])
                    ]
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["f", "g", "Picker"])) files >>= (`shouldMatchList` ["index b[p->pick()]: has 8, any..any"])
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["g"])) files >>= (`shouldMatchList` [])

        let event cb =
                [ "typedef struct Store { uint32_t n; uint8_t b[8]; } Store;"
                , "typedef void " <> cb <> "(void *_Nullable u);"
                , "static void ignore(void *_Nullable u) { return; }"
                , "void set(Store *_Nonnull s, uint32_t n) { s->n = n; }"
                ]
            told cb = "uint8_t f(Store *_Nonnull s, " <> cb <> " *_Nullable cb, void *_Nullable u) { " <> cb <> " *g = cb == nullptr ? ignore : cb; if (s->n >= 8) { return 0; } g(u); return s->b[s->n]; }"
        it "forgets what a client's callback may change" $
            inside ["set", "f"] (event "event_cb" ++ [ told "event_cb" ]) >>= (`shouldMatchList` ["index s->b[s->n]: has 8, 0..4294967295"])

        it "keeps it where the client may not call back" $
            inside ["set", "f"] (event "tox_log_cb" ++ [ told "tox_log_cb" ]) >>= (`shouldMatchList` [])

        it "keeps it where the callback is the program's" $
            inside ["set", "f"] (event "event_cb" ++
                [ "static void call(event_cb *_Nonnull cb, void *_Nullable u) { cb(u); }"
                , "uint8_t f(Store *_Nonnull s, void *_Nullable u) { if (s->n >= 8) { return 0; } call(ignore, u); return s->b[s->n]; }"
                ]) >>= (`shouldMatchList` [])

    describe "the length of a string" $ do
        let copied n =
                [ "void *_Nullable malloc(size_t size);"
                , "char *_Nullable f(const char *_Nonnull host) {"
                , "  const size_t length = strlen(host) + 1;"
                , "  char *owned = (char *)malloc(length);"
                , "  if (owned == nullptr) { return nullptr; }"
                , "  memcpy(owned, host, " <> n <> ");"
                , "  return owned;"
                , "}"
                ]
        it "says the string has that many characters and its terminator" $
            copied "length" `shouldBeShort` []

        it "reports a read of more than that" $
            copied "length + 1" `shouldBeShort` ["memcpy#1 vs #3: has 0, up to 18446744073709551615", "memcpy#2 vs #3: has 1, up to 18446744073709551615"]

        it "says nothing of the length from a buffer's size, which is only the least it has" $
            [ "const char *_Nonnull describe(int error, char buf[_Nonnull 256]);"
            , "uint16_t f(int error) { char buf[256]; const char *s = describe(error, buf); const size_t n = strlen(s); assert(n < 256); return (uint16_t)n; }"
            ] `shouldBeShort` ["assert n < 256"]

        it "knows the string a call gives back in the array it was given is shorter than the array" $
            [ "static const char *describe(int error, char *tmp, size_t tmp_size) { snprintf(tmp, tmp_size, \"error %d\", error); return tmp; }"
            , "uint16_t f(int error) { char buf[256]; const char *s = describe(error, buf, 256); const size_t n = strlen(s); assert(n < 256); return (uint16_t)n; }"
            ] `shouldBeShort` []

        it "reports the length of a string that may be the callee's own" $
            [ "static const char *describe(int error, char *tmp, size_t tmp_size) {"
            , "    if (error == 0) { return \"no error\"; }"
            , "    snprintf(tmp, tmp_size, \"error %d\", error);"
            , "    return tmp;"
            , "}"
            , "uint16_t f(int error) { char buf[4]; const char *s = describe(error, buf, 4); const size_t n = strlen(s); assert(n < 4); return (uint16_t)n; }"
            ] `shouldBeShort` ["assert n < 4"]

    describe "allocated memory kept as a pointer to void" $ do
        let zeroed n =
                [ "GNU_ALLOC_SIZE(2) void *_Nullable mem_balloc(const Memory *_Nonnull mem, uint32_t size);"
                , "void *_Nullable f(const Memory *_Nonnull mem, uint32_t size) {"
                , "  void *const ptr = mem_balloc(mem, size);"
                , "  if (ptr != nullptr) { memset(ptr, 0, " <> n <> "); }"
                , "  return ptr;"
                , "}"
                ]
        it "has the bytes it was allocated with" $
            zeroed "size" `shouldBeShort` []

        it "reports a write of more than that" $
            zeroed "size + 1" `shouldBeShort` ["memset#1 vs #3: has 0, up to 4294967295"]

    describe "a field of the elements of two arrays" $ do
        let entries most from extra =
                [ "typedef struct Entry { uint8_t *_Nullable bytes; uint16_t count; } Entry;"
                , "typedef struct Conn { Entry send_array[16]; Entry recv_array[16]; } Conn;"
                , "void transmit(const uint8_t *_Nonnull data, uint16_t length);"
                , "static bool create_entry(Entry *_Nonnull entry, uint16_t length) {"
                , "  if (entry->bytes != nullptr) { return false; }"
                , "  entry->count = length;"
                , "  return true;"
                , "}"
                , "static void send_chunk(uint16_t length) { uint8_t buf[500] = {0}; transmit(buf, length); }"
                , "bool add_send(Conn *_Nonnull conn, uint16_t idx, uint16_t length) {"
                , "  if (idx >= 16 || length > " <> most <> ") { return false; }"
                , "  Entry *entry = &conn->send_array[idx];"
                , "  return create_entry(entry, length);"
                , "}"
                , "bool add_recv(Conn *_Nonnull conn, uint16_t idx, uint16_t length) {"
                , "  if (idx >= 16 || length > 1372) { return false; }"
                , "  Entry *entry = &conn->recv_array[idx];"
                , "  return create_entry(entry, length);"
                , "}"
                , "void resend(const Conn *_Nonnull conn, uint16_t idx) {"
                , "  if (idx >= 16) { return; }"
                , "  const Entry *entry = &conn->" <> from <> "[idx];"
                , "  send_chunk(entry->count);"
                , "}"
                ] ++ extra
            checked code = filesSizeErrorsIn (ClosedExcept (Set.fromList ["add_send", "add_recv", "resend", "move"])) [("test.c", code)]
        it "is what the elements of that array are given" $
            checked (entries "500" "send_array" []) >>= (`shouldMatchList` [])

        it "reports what that array's elements are given that's too much" $
            checked (entries "501" "send_array" []) >>= (`shouldMatchList` ["send_chunk#1 at most 500, is 501"])

        it "reports a read of the other array's elements" $
            checked (entries "500" "recv_array" []) >>= (`shouldMatchList` ["send_chunk#1 at most 500, is 1372"])

        it "gives an element copied whole what the other array's elements are given" $
            checked (entries "500" "send_array" ["void move(Conn *_Nonnull conn, uint16_t idx) { if (idx >= 16) { return; } conn->send_array[idx] = conn->recv_array[idx]; }"])
                >>= (`shouldMatchList` ["send_chunk#1 at most 500, is 65535"])

    describe "an assert on a field" $ do
        let kept most =
                [ "typedef struct Entry { uint8_t *_Nullable bytes; uint16_t count; } Entry;"
                , "typedef struct Conn { Entry send_array[16]; } Conn;"
                , "static bool create_entry(Entry *_Nonnull entry, uint16_t length) { if (entry->bytes != nullptr) { return false; } entry->count = length; return true; }"
                , "static uint16_t checked_count(uint16_t length) { assert(length <= 500); return length; }"
                , "bool add_send(Conn *_Nonnull conn, uint16_t idx, uint16_t length) { if (idx >= 16 || length > " <> most <> ") { return false; } Entry *entry = &conn->send_array[idx]; return create_entry(entry, length); }"
                , "uint16_t resend(const Conn *_Nonnull conn, uint16_t idx) { if (idx >= 16) { return 0; } const Entry *entry = &conn->send_array[idx]; return checked_count(entry->count); }"
                ]
            checked code = filesSizeErrorsIn (ClosedExcept (Set.fromList ["add_send", "resend"])) [("test.c", code)]
        it "holds where the field is never given more" $
            checked (kept "500") >>= (`shouldMatchList` [])

        it "is reported where the field may be given more" $
            checked (kept "501") >>= (`shouldMatchList` ["checked_count asserts entry->count <= 500"])

    describe "values stored with callbacks" $ do
        let watches stored extra =
                [ "typedef void handler_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; uint32_t key; } Watch;"
                , "typedef struct Server { int slots[8]; } Server;"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "static Watch *_Nullable watch_add(handler_cb *_Nullable handler, void *_Nullable obj, uint32_t key) {"
                , "  Watch *w = (Watch *)calloc(1, sizeof(Watch));"
                , "  if (w == nullptr) { return nullptr; }"
                , "  w->handler = handler;"
                , "  w->obj = obj;"
                , "  w->key = key;"
                , "  return w;"
                , "}"
                , "static void watch_set_key(Watch *_Nonnull w, uint32_t key) { w->key = key; }"
                , "void watch_run(const Watch *_Nonnull w) { if (w->handler != nullptr) { w->handler(w->obj, w->key); } }"
                , "static void on_event(void *_Nullable obj, uint32_t key) { Server *s = (Server *)obj; if (s == nullptr) { return; } s->slots[key] = 1; }"
                , "Watch *_Nullable server_watch(Server *_Nonnull s, uint32_t i) { if (i >= " <> stored <> ") { return nullptr; } return watch_add(on_event, s, i); }"
                ] ++ extra
            outside = ClosedExcept (Set.fromList ["watch_run", "server_watch", "server_big", "move", "copy"])
            checked code = filesSizeErrorsIn outside [("test.c", code)]
        it "knows a callback is given the key stored with it" $
            checked (watches "8" []) >>= (`shouldMatchList` [])

        it "reports a key stored with a callback that's too big" $
            checked (watches "9" []) >>= (`shouldMatchList` ["index s->slots[key]: has 8, 0..8"])

        it "takes a key stored without the callback as stored with every callback" $
            checked (watches "8" ["void move(Watch *_Nonnull w, uint32_t i) { if (i > 8) { return; } watch_set_key(w, i); }"])
                >>= (`shouldMatchList` ["index s->slots[key]: has 8, 0..8"])

        let big =
                [ "typedef struct Hall { int seats[16]; } Hall;"
                , "static void on_big(void *_Nullable obj, uint32_t key) { Hall *h = (Hall *)obj; if (h == nullptr) { return; } h->seats[key] = 1; }"
                , "Watch *_Nullable server_big(Hall *_Nonnull h, uint32_t i) { if (i >= 16) { return nullptr; } return watch_add(on_big, h, i); }"
                ]
        it "keeps the keys stored with one callback apart from another's" $
            checked (watches "8" big) >>= (`shouldMatchList` [])

        it "knows nothing of what's stored with a callback copied from another object" $
            checked (watches "8" (big ++ ["void copy(Watch *_Nonnull w, const Watch *_Nonnull other) { w->handler = other->handler; }"]))
                >>= (`shouldMatchList` ["index s->slots[key]: has 8, 0..15"])

        let narrowed param field given cond =
                [ "typedef void handler_cb(void *_Nullable obj, " <> given <> " key, " <> given <> " end);"
                , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; " <> field <> " key; " <> field <> " end; } Watch;"
                , "typedef struct Server { int slots[8]; } Server;"
                , "static Watch *_Nullable watch_add(handler_cb *_Nullable handler, void *_Nullable obj, " <> param <> " key, " <> param <> " end) {"
                , "  Watch *w = (Watch *)calloc(1, sizeof(Watch));"
                , "  if (w == nullptr) { return nullptr; }"
                , "  w->handler = handler;"
                , "  w->obj = obj;"
                , "  w->key = key;"
                , "  w->end = end;"
                , "  return w;"
                , "}"
                , "void watch_run(const Watch *_Nonnull w) { if (w->handler != nullptr) { w->handler(w->obj, w->key, w->end); } }"
                , "static void on_event(void *_Nullable obj, " <> given <> " key, " <> given <> " end) { Server *s = (Server *)obj; if (s == nullptr) { return; } " <> cond <> " }"
                ]
            below = "if (end > 8) { return; } s->slots[key] = 1;"
            pair = [ "Watch *_Nullable server_watch(Server *_Nonnull s, uint32_t i, uint32_t end) { if (i >= end) { return nullptr; } return watch_add(on_event, s, i, end); }" ]
        it "knows that one value stored with a callback is below another" $
            checked (narrowed "uint32_t" "uint32_t" "uint32_t" below ++ pair) >>= (`shouldMatchList` [])

        it "doesn't know it where the fields can't hold the values" $
            checked (narrowed "uint32_t" "uint8_t" "uint32_t" below ++ pair) >>= (`shouldMatchList` ["index s->slots[key]: has 8, 0..255"])

        it "doesn't know it where the callback's parameters can't hold them" $
            checked (narrowed "uint32_t" "uint32_t" "uint8_t" below ++ pair) >>= (`shouldMatchList` ["index s->slots[key]: has 8, 0..255"])

        it "knows the value that the parameter makes of the one given to it" $
            checked (narrowed "uint8_t" "uint16_t" "uint32_t" "if (key > 300) { return; } s->slots[300 - key] = 1;"
                ++ [ "Watch *_Nullable server_watch(Server *_Nonnull s) { return watch_add(on_event, s, 300, 1); }" ])
                >>= (`shouldMatchList` ["index s->slots[300 - key]: has 8, 45..300"])

    describe "callbacks stored with values at a few places" $ do
        let sockets most =
                [ "typedef void handler_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; uint32_t key; } Watch;"
                , "typedef struct Server { int small[4]; int big[64]; } Server;"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "static Watch *_Nullable watch_add(handler_cb *_Nullable handler, void *_Nullable obj, uint32_t key) {"
                , "  Watch *w = (Watch *)calloc(1, sizeof(Watch));"
                , "  if (w == nullptr) { return nullptr; }"
                , "  w->handler = handler;"
                , "  w->obj = obj;"
                , "  w->key = key;"
                , "  return w;"
                , "}"
                , "static void watch_set_key(Watch *_Nonnull w, uint32_t key) { w->key = key; }"
                , "void watch_run(const Watch *_Nonnull w) { if (w->handler != nullptr) { w->handler(w->obj, w->key); } }"
                , "static void read_conn(Server *_Nonnull s, uint32_t type, uint32_t index) {"
                , "  if (type == 1) { s->small[index] = 1; return; }"
                , "  s->big[index] = 1;"
                , "}"
                , "static void on_event(void *_Nullable obj, uint32_t key) {"
                , "  Server *s = (Server *)obj;"
                , "  if (s == nullptr) { return; }"
                , "  const uint32_t type = key >> 24;"
                , "  const uint32_t index = key & 16777215;"
                , "  if (type == 0) { return; }"
                , "  read_conn(s, type, index);"
                , "}"
                , "Watch *_Nullable server_small(Server *_Nonnull s, uint32_t i) { if (i >= 4) { return nullptr; } return watch_add(on_event, s, ((uint32_t)1 << 24) | i); }"
                , "void server_big(Watch *_Nonnull w, uint32_t i) { if (i > " <> most <> ") { return; } watch_set_key(w, ((uint32_t)2 << 24) | i); }"
                ]
            checked code = filesSizeErrorsIn (ClosedExcept (Set.fromList ["watch_run", "server_small", "server_big"])) [("test.c", code)]
        it "keeps apart what each place stores, also in the functions a callback passes it to" $
            checked (sockets "63") >>= (`shouldMatchList` [])

        it "reports what one place stores that's too big for where it goes" $
            checked (sockets "64") >>= (`shouldMatchList` ["index s->big[index]: has 64, 0..64"])

    describe "callbacks stored with values bounded by the object" $ do
        let listening cond extra =
                [ "typedef void handler_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; uint32_t key; uint32_t index; } Watch;"
                , "typedef struct Server { int *_Nullable socks; uint16_t num_socks; } Server;"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "static Watch *_Nullable watch_add(handler_cb *_Nullable handler, void *_Nullable obj, uint32_t key) {"
                , "  Watch *w = (Watch *)calloc(1, sizeof(Watch));"
                , "  if (w == nullptr) { return nullptr; }"
                , "  w->handler = handler;"
                , "  w->obj = obj;"
                , "  w->key = key;"
                , "  return w;"
                , "}"
                , "void watch_run(const Watch *_Nonnull w) { if (w->handler != nullptr) { w->handler(w->obj, w->key); } }"
                , "static void on_listen(void *_Nullable obj, uint32_t key) {"
                , "  Server *s = (Server *)obj;"
                , "  if (s == nullptr) { return; }"
                , "  const uint32_t index = key & 16777215;"
                , "  s->socks[index] = 1;"
                , "}"
                , "void server_listen(Server *_Nonnull s) {"
                , "  for (uint32_t i = 0; " <> cond <> "; ++i) { watch_add(on_listen, s, ((uint32_t)1 << 24) | i); }"
                , "}"
                ] ++ extra
            checked code = filesSizeErrorsIn (ClosedExcept (Set.fromList ["watch_run", "server_listen", "server_clear", "server_more", "watch_move", "watch_place"])) [("test.c", code)]
        it "knows a value stored with a callback is below a count in the object stored with it, which only grows" $
            checked (listening "i < s->num_socks" []) >>= (`shouldMatchList` [])

        it "knows it where another value is stored on its own" $
            checked (listening "i < s->num_socks" ["void watch_place(Watch *_Nonnull w, uint32_t index) { w->index = index; }"]) >>= (`shouldMatchList` [])

        it "reports a value that may be as big as the count" $
            checked (listening "i <= s->num_socks" []) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..65535"])

        it "reports it where the count may get smaller" $
            checked (listening "i < s->num_socks" ["void server_clear(Server *_Nonnull s) { s->num_socks = 0; }"]) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..16777215"])

        it "reports it where the count may be cleared as bytes" $
            checked (listening "i < s->num_socks" ["void server_clear(Server *_Nonnull s) { memset(s, 0, sizeof(Server)); }"]) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..65534"])

        it "reports it where a function clears it through its own pointer" $
            checked (listening "i < s->num_socks"
                [ "static void zero(void *_Nonnull data, size_t length) { memset(data, 0, length); }"
                , "void server_clear(Server *_Nonnull s) { zero(s, sizeof(Server)); }"
                ]) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..65534"])

        it "reports it where the count may wrap round" $
            checked (listening "i < s->num_socks" ["void server_more(Server *_Nonnull s) { ++s->num_socks; }"]) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..65534", "s->socks vs s->num_socks: has 0, up to 65535"])

        it "reports it where the object may be stored without the value" $
            checked (listening "i < s->num_socks" ["void watch_move(Watch *_Nonnull w, void *_Nullable obj) { w->obj = obj; }"]) >>= (`shouldMatchList` ["index s->socks[index]: has 0, 0..65534"])

    describe "callbacks in table slots" $ do
        let table slots dispatch =
                [ "typedef int packet_cb(void *_Nullable obj, const uint8_t *_Nonnull data, uint16_t length);"
                , "typedef struct Handler { packet_cb *_Nullable function; void *_Nullable object; } Handler;"
                , "typedef struct Net { Handler handlers[256]; } Net;"
                , "void net_register(Net *_Nonnull net, uint8_t byte, packet_cb *_Nullable cb, void *_Nullable object) {"
                , "  net->handlers[byte].function = cb;"
                , "  net->handlers[byte].object = object;"
                , "}"
                , "static int on_crypto(void *_Nullable obj, const uint8_t *_Nonnull data, uint16_t length) { assert(data[0] == 32); return length; }"
                , "void net_init(Net *_Nonnull net) { " <> T.concat [ "net_register(net, " <> b <> ", on_crypto, nullptr); " | b <- slots ] <> "}"
                , "void net_poll(const Net *_Nonnull net, const uint8_t data[_Nonnull 10]) {"
                , dispatch
                , "}"
                ]
            local = T.unlines
                [ "  const Handler *const handler = &net->handlers[data[0]];"
                , "  if (handler->function == nullptr) { return; }"
                , "  handler->function(handler->object, data, 10);" ]
            direct = "  if (net->handlers[data[0]].function == nullptr) { return; } net->handlers[data[0]].function(net->handlers[data[0]].object, data, 10);"
            outside = ClosedExcept (Set.fromList ["net_register", "net_init", "net_other", "net_poll"])
            checked code = filesSizeErrorsIn outside [("test.c", code)]
        it "knows a callback in a table is called only at the slot it was put at" $
            checked (table ["32"] local) >>= (`shouldMatchList` [])

        it "reports a callback put at more than one slot where it needs one" $
            checked (table ["32", "33"] local) >>= (`shouldMatchList` ["packet_cb asserts data[0] == 32"])

        it "knows the same through the table at the index" $
            checked (table ["32"] direct) >>= (`shouldMatchList` [])

        it "doesn't mix up two locals of the same name" $ do
            let block ix = "  { const Handler *const handler = &net->handlers[" <> ix <> "]; if (handler->function == nullptr) { return; } handler->function(handler->object, data, 10); }"
            errs <- checked (table ["32"] (block "data[1]" <> "\n" <> block "data[0]"))
            errs `shouldSatisfy` (not . null)

        it "knows no slot of a callback that is also stored in a table by its name" $
            checked (table ["32"] (local <> "}\nvoid net_other(Net *_Nonnull net) { net->handlers[33].function = on_crypto;"))
                >>= (`shouldMatchList` ["packet_cb asserts data[0] == 32"])

        it "keeps the slots of a table apart from those of another struct's" $
            checked (table ["32"] local ++
                [ "typedef void tick_cb(void *_Nullable obj);"
                , "typedef struct Timer { tick_cb *_Nullable tick; void *_Nullable obj; } Timer;"
                , "void timer_set(Timer *_Nonnull t, tick_cb *_Nullable cb) { t->tick = cb; }"
                , "void timer_use(Timer *_Nonnull t, tick_cb *_Nullable cb) { timer_set(t, cb); }"
                ]) >>= (`shouldMatchList` [])

    describe "stores into new memory" $ do
        let boxes made =
                [ "typedef struct Box { uint32_t n; int a[4]; } Box;"
                , "typedef void run_cb(void *_Nullable object);"
                , "static Box *_Nullable kept = nullptr;"
                , "Box *_Nullable box_new(void) { Box *b = (Box *)calloc(1, sizeof(Box)); if (b == nullptr) { return nullptr; } " <> made <> "b->n = 9; return b; }"
                , "void box_use(Box *_Nonnull b, run_cb *_Nonnull run, void *_Nullable object) { if (b->n < 4) { run(object); b->a[b->n] = 1; } }"
                ]
            outside = ClosedExcept (Set.fromList ["box_new", "box_use"])
            checked code = filesSizeErrorsIn outside [("test.c", code)]
        it "knows a store into memory a function allocates changes no object a caller has" $
            checked (boxes "") >>= (`shouldMatchList` [])

        it "takes the store to change one where the variable may hold another object" $
            checked (boxes "b = kept; if (b == nullptr) { return nullptr; } ") >>= (`shouldMatchList` ["index b->a[b->n]: has 4, 9..9"])

    describe "static functions no call to which is reached" $ do
        let picked n =
                [ "static int at(const int *_Nonnull a, uint32_t lo, uint32_t hi) { const uint32_t n = hi - lo; return a[n]; }"
                , "static int pick(const int a[_Nonnull 4], uint32_t n) { if (n <= 16) { return a[0]; } return at(a, 1, n); }"
                , "int f(const int a[_Nonnull 4]) { return pick(a, " <> n <> "); }"
                ]
        it "doesn't check a static function no call to which is reached" $
            picked "8" `shouldBeShort` []

        it "checks one a call to which is reached" $
            picked "20" `shouldBeShort` ["at#1 needs: has 4, up to 20"]

    describe "signed arithmetic that may overflow" $ do
        it "reports a signed product that may overflow" $
            [ "int area(uint16_t w, uint16_t h) { return w * h; }"
            ] `shouldBeShort` ["overflow 0..4294836225"]

        it "accepts signed arithmetic a condition bounds" $
            [ "int less(int x) { if (x < 100) { return x + 1; } return 0; }"
            , "int down(int x) { return x > 0 ? x - 1 : 0; }"
            , "bool small(int x) { return x < 100 && x + 1 < 50; }"
            , "int count(int n) { int k = 0; for (int i = 0; i < n; ++i) { k = i + 1; } return k; }"
            ] `shouldBeShort` []

        it "bounds a product of numbers that may be less than 0" $
            [ "bool is_small(int kind);"
            , "int node_size(int kind) { if (is_small(kind)) { return 39; } return -1; }"
            , "int total(int kind) { return 8 * node_size(kind); }"
            ] `shouldBeShort` []

        it "assumes signed arithmetic doesn't overflow once it's reported" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "int create(uint8_t *packet, size_t length, int body) {"
            , "    if (body < 0 || length < 1 + (size_t)body) { return -1; }"
            , "    packet[0] = 1;"
            , "    return 1 + body;"
            , "}"
            , "void f(int body) {"
            , "    uint8_t packet[64];"
            , "    const int len = create(packet, sizeof(packet), body);"
            , "    if (len == -1) { return; }"
            , "    use(packet, len);"
            , "}"
            ] `shouldBeShort` ["overflow 1..2147483648"]

    describe "asserts" $ do
        it "knows the limits of int and unsigned int" $ do
            [ "int32_t f(uint32_t size, uint16_t length) { if (size > length) { return -1; } assert(size < INT_MAX); return (int32_t)size; }" ] `shouldBeShort` []
            [ "int32_t f(int32_t a, uint32_t b) { if (a == 3) { return 0; } assert(a >= INT_MIN); assert(b <= UINT_MAX); return a; }" ] `shouldBeShort` []
            -- The largest number isn't below the limit.
            [ "int32_t f(int32_t a) { if (a == 3) { return 0; } assert(a < INT_MAX); return a; }" ] `shouldBeShort` ["assert a < INT_MAX"]
        it "knows how far a pointer moved along is from a copy, compared with a limit of another type" $
            [ "static uint32_t rd(const uint8_t *_Nonnull data, uint32_t length) {"
            , "    const uint8_t *init_data = data;"
            , "    if (length < 3) { return 0; }"
            , "    ++data;"
            , "    assert((data - init_data) < UINT32_MAX);"
            , "    return (uint32_t)(data - init_data);"
            , "}"
            , "uint32_t use(const uint8_t *_Nonnull d, uint32_t length) { return rd(d, length); }"
            ] `shouldBeShort` []

        it "reports an assert on several integers it can't show" $ do
            let asserted cond = [ "void f(uint32_t n, uint32_t i) { if (n > 100 || i > 7) { return; } assert(" <> cond <> "); }" ]
            asserted "!(i >= 5)" `shouldBeShort` ["assert !(i >= 5)"]
            asserted "n == 0 || i == 0" `shouldBeShort` ["assert n == 0 || i == 0"]
            asserted "!(i >= 8)" `shouldBeShort` []
            asserted "n < 50 || n >= 50" `shouldBeShort` []

        it "reports every assert it can't show, whatever it's about" $ do
            let asserted first cond =
                    [ "static bool low(uint32_t n) { return n < 8; }"
                    , "static bool lower(uint32_t n) { if (n >= 8) { return false; } return true; }"
                    , "uint8_t f(uint32_t n, double d, const uint8_t p[_Nonnull 4], const uint8_t q[_Nonnull 4]) { const uint8_t b[8] = {0}; const uint8_t *r = p + 2; if (" <> first <> ") { return 0; } assert(" <> cond <> "); return b[n]; }"
                    ]
                unshown cond = asserted "n > 100" cond `shouldBeShort` ["assert " <> cond]
                shown cond = asserted "n > 7" cond `shouldBeShort` []
            mapM_ unshown ["low(n)", "lower(n)", "n < 8 || false", "(n < 8 && p != q) || n < 4", "!(n >= 8 || p == q)", "n < 8 || (n < 5 && d < 2.0)"]
            mapM_ shown ["low(n)", "!(!low(n))", "n < 8 || false", "n < 8 || p != q", "r == p + 2", "r != p"]
            asserted "n > 7" "r == p + 3" `shouldBeShort` ["assert r == p + 3"]
            asserted "n > 7" "p != q" `shouldBeShort` ["assert p != q"]

        it "reports an assert of false that can be reached" $ do
            let given limit = [ "uint8_t f(uint32_t n) { const uint8_t b[8] = {0}; if (n > " <> limit <> ") { return 0; } if (n >= 8) { assert(false); } return b[n]; }" ]
            given "100" `shouldBeShort` ["assert false"]
            given "7" `shouldBeShort` []

        it "converts the arguments of a call before it checks a leading assert" $ do
            let given ty = [ "static int inner(" <> ty <> " n) { assert(n != 0); return 10 / (int)n; }", "int f(uint32_t n) { if (n == 0 || n > 1000) { return 0; } return inner(n); }" ]
            given "uint8_t" `shouldBeShort` ["inner asserts ((uint8_t)n) != 0"]
            given "uint16_t" `shouldBeShort` []

        it "converts both sides of an assert before it compares them" $ do
            let asserted ty = [ "void f(" <> ty <> " i, uint32_t n) { if (i > 4 || n != 5) { return; } assert(i < n); }" ]
            asserted "int" `shouldBeShort` ["assert i < n"]
            asserted "uint8_t" `shouldBeShort` []

        it "reports an assert on integers it can't show" $
            [ "int f(int x) { const int y = x / 2; assert(y < 10); return y; }"
            ] `shouldBeShort` ["assert y < 10"]

        it "reports an assert on a flag it can't show" $
            [ "typedef struct Watch { bool deleted; int sock; } Watch;"
            , "void f(Watch *_Nonnull w) { w->deleted = true; assert(!w->deleted); }"
            ] `shouldBeShort` ["assert !w->deleted"]

        it "relies on a flag a condition tested" $
            [ "typedef struct Watch { bool deleted; int sock; } Watch;"
            , "void f(Watch *_Nonnull w) { if (w->deleted) { return; } w->sock = 3; assert(!w->deleted); }"
            ] `shouldBeShort` []

        it "takes what a function starts by asserting of its parameters to hold of calls from outside" $
            [ "typedef struct Table { uint32_t count; int entries[8]; } Table;"
            , "int get(const Table *t, uint32_t i) { assert(i < t->count); return 0; }"
            ] `shouldBeShort` []

        it "checks what a function starts by asserting of its parameters at each call" $
            [ "typedef struct Table { uint32_t count; int entries[8]; } Table;"
            , "static int get(const Table *t, uint32_t i) { const uint32_t n = t->count; assert(i < t->count); return (int)n; }"
            , "int last(const Table *t) { if (t->count == 0) { return 0; } return get(t, t->count - 1); }"
            , "int any(const Table *t, uint32_t i) { return get(t, i); }"
            , "int mine(uint32_t i) { Table t = {0}; t.count = 4; return i < 4 ? get(&t, i) : 0; }"
            ] `shouldBeShort` ["get asserts i < t->count"]

        it "checks what a function asserts in an if on its parameters it starts with where the if's condition holds" $
            [ "static bool put(const int *arr, uint32_t n) { if (arr == nullptr) { assert(n == 0); return false; } return true; }"
            , "bool f(uint32_t n) { int arr[4] = {0}; return put(nullptr, 0) && put(arr, n) && put(&arr[1], n); }"
            , "bool g(uint32_t n) { return put(nullptr, n); }"
            ] `shouldBeShort` ["put asserts n == 0"]

        it "knows which side of a choice on constants is chosen" $
            [ "typedef enum Kind { KIND_A, KIND_B } Kind;"
            , "static uint16_t wrapped(uint16_t length, Kind k) { assert(length <= (k == KIND_A ? 100 : 200)); return length; }"
            , "uint16_t f(uint16_t length) { if (length > 150) { return 0; } return wrapped(length, KIND_B); }"
            , "uint16_t g(uint16_t length) { if (length > 150) { return 0; } return wrapped(length, KIND_A); }"
            ] `shouldBeShort` ["wrapped asserts length <= (KIND_A == KIND_A ? 100 : 200)"]

        it "doesn't take an assert after what may change what it reads to be what a function starts with" $
            [ "typedef struct Table { uint32_t count; int entries[8]; } Table;"
            , "void bump(Table *t);"
            , "int get(Table *t, uint32_t i) { bump(t); assert(i < t->count); return 0; }"
            , "int get2(const Table *t, uint32_t i) { if (t->count == 0) { return 0; } assert(i < t->count); return 1; }"
            ] `shouldBeShort` ["assert i < t->count", "assert i < t->count"]

        it "accepts an assert it can show" $
            [ "void f(uint8_t x, int *p) { assert(x < 256); assert(p != nullptr); }"
            ] `shouldBeShort` []

        it "knows a buffer that's nullptr has a length of 0" $
            [ "bool set(const uint8_t *data, uint32_t length) { if (data == nullptr) { assert(length == 0); return true; } return false; }"
            , "bool unset(const uint8_t *data, uint32_t length) { if (!data) { assert(length == 0); } return true; }"
            ] `shouldBeShort` []

        it "doesn't take an allocation that failed to have a length of 0" $
            [ "GNU_ALLOC_SIZE(1) void *mem_balloc(uint32_t size);"
            , "typedef struct Entry { uint8_t *data; uint32_t length; } Entry;"
            , "bool store(Entry *entry, uint32_t length) {"
            , "    uint8_t *data = (uint8_t *)mem_balloc(length);"
            , "    if (data == nullptr) { entry->data = nullptr; entry->length = length; return false; }"
            , "    entry->data = data;"
            , "    entry->length = length;"
            , "    return true;"
            , "}"
            ] `shouldBeShort` ["entry->data vs entry->length: has 0, up to 4294967295"]

        it "relies on an assert after it" $
            [ "void use(const uint8_t key[32]);"
            , "void f(const uint8_t *data, uint16_t length) { assert(length >= 32); use(data); }"
            , "void g(void) { const uint8_t data[10] = {0}; f(data, 10); }"
            ] `shouldBeShort` ["f asserts 10 >= 32"]

        it "knows a parameter that can't be null isn't where an assert is only for null" $
            [ "uint32_t size_of(const void *_Nullable arr, uint32_t count);"
            , "int pack(const uint8_t *_Nonnull nodes, uint16_t number);"
            , "uint32_t size_of(const void *arr, uint32_t count) { if (arr == nullptr) { assert(count == 0); } return count; }"
            , "int pack(const uint8_t *nodes, uint16_t number) { return (int)size_of(nodes, number); }"
            , "int pack2(const uint8_t *nodes, uint16_t number) { return (int)size_of(nodes, number); }"
            , "int pack3(const uint8_t *_Nonnull nodes, uint16_t number) { nodes = nullptr; return (int)size_of(nodes, number); }"
            ] `shouldBeShort` ["size_of asserts number == 0", "size_of asserts number == 0"]

        it "passes an assert on to the callers of a function called by name" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "static void put(const uint8_t *data, uint16_t length) { assert(length < 100); use(data, length); }"
            , "void f(const uint8_t *data, uint16_t length) { if (length >= 100) { return; } put(data, length); }"
            , "void g(const uint8_t *data, uint16_t length) { put(data, length); }"
            ] `shouldBeShort` ["put asserts length < 100"]

    describe "libraries" $ do
        it "knows the operating system's structs as its headers declare them" $
            [ "void put(uint8_t out[_Nonnull 16], const struct in6_addr *_Nonnull addr) { memcpy(out, addr->s6_addr, 16); }"
            , "void set(struct in6_addr *_Nonnull addr) { addr->s6_addr[0] = 0xff; addr->s6_addr[15] = 1; }"
            , "void bad(struct in6_addr *_Nonnull addr) { addr->s6_addr[16] = 1; }"
            , "void join(void) { struct ipv6_mreq mreq = {{{{0}}}}; mreq.ipv6mr_multiaddr.s6_addr[15] = 1; }"
            ] `shouldBeShort` ["index addr->s6_addr[16]: has 16, 16..16"]

        it "knows the operating system gives back no more of a length than it was given" $
            [ "int list(int sock) {"
            , "  struct ifreq i_faces[16] = {{{0}}};"
            , "  struct ifconf ifc;"
            , "  ifc.ifc_req = i_faces;"
            , "  ifc.ifc_len = sizeof(i_faces);"
            , "  if (ioctl(sock, SIOCGIFCONF, &ifc) < 0) { return -1; }"
            , "  const int n = ifc.ifc_len / sizeof(struct ifreq);"
            , "  for (int i = 0; i < n; ++i) { i_faces[i].ifr_name[0] = 0; }"
            , "  i_faces[n].ifr_name[0] = 0;"
            , "  return n;"
            , "}"
            ] `shouldBeShort` ["index i_faces[n]: has 16, 0..16"]

        it "knows the cmp library gives its callbacks as many bytes as it says" $
            [ "typedef struct cmp_ctx_s cmp_ctx_t;"
            , "typedef bool cmp_reader(cmp_ctx_t *ctx, void *data, size_t limit);"
            , "typedef size_t cmp_writer(cmp_ctx_t *ctx, const void *data, size_t count);"
            , "struct cmp_ctx_s { uint8_t error; void *buf; cmp_reader *read; cmp_writer *write; };"
            , "void cmp_init(cmp_ctx_t *ctx, void *buf, cmp_reader *read, cmp_writer *write);"
            , "static size_t writer(cmp_ctx_t *ctx, const void *data, size_t count) { uint8_t copy[64]; if (count > sizeof(copy)) { return 0; } memcpy(copy, data, count); return count; }"
            , "static bool reader(cmp_ctx_t *ctx, void *data, size_t limit) { const uint8_t from[64] = {0}; if (limit > sizeof(from)) { return false; } memcpy(data, from, limit); return true; }"
            , "void init(cmp_ctx_t *ctx) { cmp_init(ctx, nullptr, reader, writer); }"
            , "bool put(cmp_ctx_t *ctx, uint8_t b) { return ctx->write(ctx, &b, 1) == 1; }"
            , "bool put2(cmp_ctx_t *ctx, uint8_t b) { return ctx->write(ctx, &b, 2) == 2; }"
            , "bool get2(cmp_ctx_t *ctx) { uint8_t b[2]; return ctx->read(ctx, b, 2) && b[0] == b[1]; }"
            ] `shouldBeShort` ["cmp_writer#2 vs #3: has 1, up to 2"]

    describe "what inference makes of the code" $ do
        it "sees a return inference grouped with what comes before it" $ do
            let code =
                    [ "typedef struct Entry { uint8_t *data; uint32_t length; } Entry;"
                    , "bool store(Entry *entry, uint8_t *entry_data, uint32_t length) {"
                    , "    if (entry_data == nullptr) { entry->data = nullptr; return false; }"
                    , "    entry->data = entry_data;"
                    , "    entry->length = length;"
                    , "    return true;"
                    , "}"
                    ]
            direct <- sizeErrors code
            lowered <- loweredSizeErrors code
            direct `shouldSatisfy` (not . null)
            lowered `shouldMatchList` direct

    describe "what isn't checked here" $ do
        it "leaves nullptr to the nullability check" $
            [ "void use(const uint8_t key[_Nullable 32]);"
            , "void use2(const uint8_t key[_Nonnull 32]);"
            , "void f(void) { use(nullptr); use2(nullptr); }"
            ] `shouldBeShort` []

    describe "what calls change" $ do
        let dispatch cb =
                [ "typedef struct Tox_Event { int type; } Tox_Event;"
                , "typedef struct Tox_Events { Tox_Event *_Nullable events; uint32_t events_count; uint32_t events_capacity; } Tox_Events;"
                , "typedef void " <> cb <> "(const Tox_Event *_Nonnull event, void *_Nullable user_data);"
                , "typedef struct Tox_Dispatch { " <> cb <> " *_Nullable thing_callback; } Tox_Dispatch;"
                , "uint32_t tox_events_get_size(const Tox_Events *_Nullable events) { return events == nullptr ? 0 : events->events_count; }"
                , "void tox_dispatch_invoke(const Tox_Dispatch *_Nonnull dispatch, const Tox_Events *_Nonnull events, void *_Nullable user_data) {"
                , "    const uint32_t size = tox_events_get_size(events);"
                , "    for (uint32_t i = 0; i < size; ++i) {"
                , "        const Tox_Event *event = &events->events[i];"
                , "        if (dispatch->thing_callback != nullptr) { dispatch->thing_callback(event, user_data); }"
                , "    }"
                , "}"
                ]
        it "knows a client's dispatch callback leaves the events being dispatched as they were" $
            dispatch "tox_dispatch_thing_cb" `shouldBeShort` []

        it "doesn't know that of another callback of the client's" $
            dispatch "thing_cb" `shouldBeShort` ["index events->events[i]: has 0, 0..4294967294"]

        let raw16 = "void rd16(uint16_t *_Nonnull v, const uint8_t b[_Nonnull 2]) { memcpy(v, b, 2); }"
            checked call = "int f(uint16_t *_Nonnull n, uint16_t m, char *_Nonnull s) { int arr[8] = {0}; if (*n == 0) { *n = m; } if (*n >= 8) { return 0; } char b[8]; " <> call <> " return arr[*n]; }"
        it "knows the C library's formatting writes only the buffer it's given" $
            [ raw16, checked "snprintf(b, sizeof(b), \"%s\", s);" ] `shouldBeShort` []

        it "knows a string written in the program isn't written to" $
            [ raw16, checked "puts(\"x\");" ] `shouldBeShort` []

        let buffers =
                [ raw16
                , "static int fill(uint8_t *_Nonnull buf, uint16_t n) { memset(buf, 1, n); return n; }"
                , "typedef struct Con { uint8_t *_Nullable partial; uint16_t partial_length; } Con;"
                , "bool start(Con *_Nonnull c, uint16_t n) { uint8_t *p = (uint8_t *)malloc(n); if (p == nullptr) { return false; } c->partial = p; c->partial_length = n; return true; }"
                , "void stop(Con *_Nonnull c) { free(c->partial); c->partial = nullptr; c->partial_length = 0; }"
                , "typedef struct View { uint8_t *_Nullable data; uint16_t data_length; } View;"
                , "void view(View *_Nonnull v, uint8_t *_Nonnull data, uint16_t length) { v->data = data; v->data_length = length; }"
                ]
        it "knows bytes written to what only a field has hold nothing else" $
            (buffers ++
            [ "int f(Con *_Nonnull c, uint16_t *_Nonnull n) { int arr[8] = {0}; if (*n >= 8) { return 0; } if (c->partial != nullptr) { fill(c->partial, c->partial_length); } return arr[*n]; }"
            , "int g(Con *_Nonnull c, uint16_t *_Nonnull n) { int arr[8] = {0}; if (*n >= 8) { return 0; } if (c->partial != nullptr && c->partial_length > 0) { c->partial[0] = 1; } return arr[*n]; }"
            ]) `shouldBeShort` []

        it "takes bytes written through a field given what else has to be anywhere" $
            (buffers ++
            [ "int f(View *_Nonnull v, uint16_t *_Nonnull n) { int arr[8] = {0}; if (*n >= 8) { return 0; } if (v->data != nullptr) { fill(v->data, v->data_length); } return arr[*n]; }"
            ]) `shouldBeShort` ["index arr[*n]: has 8, 0..65535"]

        it "takes what only a field has to change where bytes are written anywhere" $
            (buffers ++
            [ "uint8_t f(Con *_Nonnull c, View *_Nonnull v) { if (c->partial == nullptr || c->partial_length == 0 || v->data == nullptr) { return 0; } const uint8_t k = c->partial[0]; if (k >= 8) { return 0; } fill(v->data, v->data_length); const uint8_t arr[8] = {0}; return arr[c->partial[0]]; }"
            ]) `shouldBeShort` ["index arr[c->partial[0]]: has 8, 0..255"]

        it "knows a function writes through a pointer moved along from one it's given only what that points to" $
            [ raw16
            , "static void fmt(char *_Nonnull str, uint32_t str_length) { if (str_length < 2) { return; } snprintf(str + 1, str_length - 1, \"x\"); }"
            , checked "fmt(b, sizeof(b));"
            ] `shouldBeShort` []

        it "takes a function of the C library it doesn't know to write bytes through what it's given" $
            [ raw16, checked "puts(s);" ] `shouldBeShort` ["index arr[*n]: has 8, 0..65535"]

        it "knows what a call made sure of through the address of a local" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "static bool last(const List *_Nonnull l, uint32_t *_Nonnull index) {"
            , "  if (l->num_items == 0) { return false; }"
            , "  *index = l->num_items - 1;"
            , "  return true;"
            , "}"
            , "int get(const List *_Nonnull l) {"
            , "  uint32_t i;"
            , "  if (!last(l, &i)) { return -1; }"
            , "  return l->items[i];"
            , "}"
            ] `shouldBeShort` []

        it "knows how what a call leaves through the address of a local relates to what else it's given" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "static void count(const List *_Nonnull l, uint32_t *_Nonnull n) { *n = l->num_items; }"
            , "int f(const List *_Nonnull l) {"
            , "  int arr[10] = {0};"
            , "  if (l->num_items > 9) { return 0; }"
            , "  uint32_t i;"
            , "  count(l, &i);"
            , "  return arr[i];"
            , "}"
            ] `shouldBeShort` []

        it "knows what a call in a condition leaves, whichever way it goes" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "static bool count_if_many(const List *_Nonnull l, uint32_t *_Nonnull n) {"
            , "  *n = l->num_items;"
            , "  return l->num_items > 3;"
            , "}"
            , "int f(const List *_Nonnull l) {"
            , "  int arr[10] = {0};"
            , "  if (l->num_items > 9) { return 0; }"
            , "  uint32_t i;"
            , "  if (count_if_many(l, &i)) { return 1; }"
            , "  return arr[i];"
            , "}"
            ] `shouldBeShort` []

        it "keeps what's known of a field of a struct bytes may be written to across a copy into another's array" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "typedef struct Table { uint16_t count; } Table;"
            , "const Table *as_table(const uint8_t *bytes) { return (const Table *)bytes; }"
            , "static void copy(Node *n, const uint8_t k[32]) { memcpy(n->key, k, 32); }"
            , "uint8_t f(const Table *t, Node *n, const uint8_t k[32]) {"
            , "    uint8_t buf[4] = {0};"
            , "    if (t->count >= 4) { return 0; }"
            , "    copy(n, k);"
            , "    return buf[t->count];"
            , "}"
            ] `shouldBeShort` []

        it "keeps what's known of a field across a call that only stores to another" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint32_t n; int y; } Conn;"
            , "static void touch_y(Conn *c) { c->y = 1; }"
            , "void f(Conn *c) { uint8_t buf[8]; if (c->n > 8) { return; } touch_y(c); fill(buf, c->n); }"
            ] `shouldBeShort` []

        it "forgets it across a call that stores to it" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint32_t n; int y; } Conn;"
            , "static void touch_n(Conn *c) { c->n = 100; }"
            , "void f(Conn *c) { uint8_t buf[8]; if (c->n > 8) { return; } touch_n(c); fill(buf, c->n); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 8, up to 100"]

        it "forgets it across a call that stores to the same field of another" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint32_t n; int y; } Conn;"
            , "static void touch_n(Conn *d) { d->n = 100; }"
            , "void f(Conn *c, Conn *d) { uint8_t buf[8]; if (c->n > 8) { return; } touch_n(d); fill(buf, c->n); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 8, up to 100"]

        it "keeps what's known of a field across a call that sets fresh memory" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint32_t n; } Conn;"
            , "static void *zeroed(uint32_t size) { void *p = malloc(size); if (p != nullptr) { memset(p, 0, size); } return p; }"
            , "void f(Conn *c) { uint8_t buf[8]; if (c->n > 8) { return; } void *q = zeroed(4); free(q); fill(buf, c->n); }"
            ] `shouldBeShort` []

        it "forgets a field of a struct given as bytes across a call that writes bytes through a void pointer" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint32_t n; } Conn;"
            , "static void wipe(void *any) { memset(any, 0xff, 1); }"
            , "void f(Conn *c, void *other) { uint8_t buf[8]; if (c->n > 8) { return; } uint8_t *raw = (uint8_t *)c; raw[0] = 1; wipe(other); fill(buf, c->n); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 8, up to 4294967295"]

        it "forgets a number given as bytes across a call that writes bytes through a void pointer" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "static uint32_t g_n = 0;"
            , "static void keep(void) { uint8_t *raw = (uint8_t *)&g_n; raw[0] = 1; }"
            , "static void wipe(void *any) { memset(any, 0xff, 1); }"
            , "void f(void *other) { uint8_t buf[8]; if (g_n > 8) { return; } wipe(other); fill(buf, g_n); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 8, up to 4294967295"]

        it "doesn't know a field of a struct kept as a void pointer that's set as bytes" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "typedef struct Item { uint16_t n; } Item;"
            , "typedef struct Holder { void *object; } Holder;"
            , "void set(Item *it, uint16_t v) { if (v > 16) { return; } it->n = v; }"
            , "void hold(Holder *h, Item *it) { h->object = it; }"
            , "void wipe(Holder *h) { memset(h->object, 0xff, 1); }"
            , "void f(const Item *it) { uint8_t buf[16]; use(buf, it->n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 65535"]

        it "knows a field of a struct kept as a void pointer that a function gives back" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "typedef struct Item { uint16_t n; } Item;"
            , "typedef struct Holder { void *object; } Holder;"
            , "void set(Item *it, uint16_t v) { if (v > 16) { return; } it->n = v; }"
            , "void hold(Holder *h, Item *it) { h->object = it; }"
            , "void *held(const Holder *h) { return h->object; }"
            , "void f(const Item *it) { uint8_t buf[16]; use(buf, it->n); }"
            ] `shouldBeShort` []

        it "doesn't know a field of a struct kept as a void pointer that's set as bytes where it's given back" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "typedef struct Item { uint16_t n; } Item;"
            , "typedef struct Holder { void *object; } Holder;"
            , "void set(Item *it, uint16_t v) { if (v > 16) { return; } it->n = v; }"
            , "void hold(Holder *h, Item *it) { h->object = it; }"
            , "void *held(const Holder *h) { return h->object; }"
            , "void wipe(const Holder *h) { memset(held(h), 0xff, 1); }"
            , "void f(const Item *it) { uint8_t buf[16]; use(buf, it->n); }"
            ] `shouldBeShort` ["use#1 vs #2: has 16, up to 65535"]

        it "keeps what's known of a field across a call that stores only through what it's given" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Conn { uint16_t n; } Conn;"
            , "static void read_into(uint16_t *_Nonnull out) { *out = 1000; }"
            , "void f(Conn *c) { uint8_t buf[8]; uint16_t got; if (c->n > 8) { return; } read_into(&got); fill(buf, c->n); }"
            ] `shouldBeShort` []

        it "keeps what a pointer points to across a store to a field whose address is never taken" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Port { uint16_t port; } Port;"
            , "static void set_port(Port *p) { p->port = 1000; }"
            , "void f(const uint16_t *n, Port *p) { uint8_t buf[8]; if (*n > 8) { return; } set_port(p); fill(buf, *n); }"
            ] `shouldBeShort` []

        it "forgets it where the field's address is taken" $
            [ "void fill(uint8_t *buf, uint32_t length);"
            , "typedef struct Port { uint16_t port; } Port;"
            , "static void set_port(Port *p) { p->port = 1000; }"
            , "uint16_t *port_of(Port *q) { return &q->port; }"
            , "void f(const uint16_t *n, Port *p) { uint8_t buf[8]; if (*n > 8) { return; } set_port(p); fill(buf, *n); }"
            ] `shouldBeShort` ["fill#1 vs #2: has 8, up to 65535"]

        it "keeps an array field's length across writing bytes, which change only what's in it" $
            [ "typedef struct Topic { uint16_t length; uint8_t topic[32]; } Topic;"
            , "static void put_byte(uint8_t *_Nonnull out) { *out = 1; }"
            , "void f(uint8_t *data, uint16_t length, const Topic *t) { if (length < t->length + 1) { return; } put_byte(data); memcpy(data + 1, t->topic, t->length); }"
            ] `shouldBeShort` []

    describe "indexes" $ do
        it "knows half a count of at least 1 is below it" $
            [ "typedef struct List { int *items; uint32_t num_items; } List;"
            , "int middle(const List *_Nonnull l) {"
            , "  if (l->num_items == 0) { return 0; }"
            , "  return l->items[l->num_items / 2];"
            , "}"
            ] `shouldBeShort` []

        it "keeps what's checked of an element at a constant" $
            [ "void fill(uint8_t *data, uint32_t length);"
            , "uint8_t f(void) {"
            , "    uint8_t plain[16];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` []

        it "knows the size of an array as long as an element says" $
            [ "void fill(uint8_t *data, uint16_t length);"
            , "void f(const uint8_t *packet, uint16_t length) {"
            , "    if (length < 2) { return; }"
            , "    const uint8_t count = packet[1];"
            , "    VLA(uint8_t, data, 20 + count);"
            , "    fill(data + 1, 19);"
            , "}"
            ] `shouldBeShort` []

        it "says how many an element may ask a buffer to have" $
            [ "uint8_t first(const uint8_t *data, uint8_t count);"
            , "static uint8_t sum(const uint8_t *data, uint8_t count) {"
            , "    uint8_t total = 0;"
            , "    for (uint8_t i = 0; i < count; ++i) { total += data[i]; }"
            , "    return total;"
            , "}"
            , "uint8_t f(const uint8_t *packet, uint16_t length) {"
            , "    if (length < 2) { return 0; }"
            , "    const uint8_t buf[4] = {0};"
            , "    return sum(buf, packet[1]);"
            , "}"
            ] `shouldBeShort` ["sum#1 needs: has 4, up to 255"]

        it "keeps what's checked of an element across calls given only the rest of the array" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "static void fill(uint8_t *data, uint32_t length) { memset(data, 3, length); }"
            , "static void unpack(Node *nodes, const uint8_t *data) { memcpy(nodes[0].key, data, 32); }"
            , "uint8_t f(Node out[4]) {"
            , "    uint8_t plain[64];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    unpack(out, plain + 1);"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` []

        it "forgets what's checked of an element when a call given the array changes it" $
            [ "static void fill(uint8_t *data, uint32_t length) { memset(data, 3, length); }"
            , "uint8_t f(void) {"
            , "    uint8_t plain[64];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    fill(plain, sizeof(plain));"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            , "static uint8_t *kept = nullptr;"
            , "static void keep(uint8_t *data) { kept = data; }"
            , "static void touch(void) { kept[0] = 200; }"
            , "uint8_t g(void) {"
            , "    uint8_t plain[64];"
            , "    keep(plain);"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    touch();"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` ["index buf[i]: has 4, 0..254", "index buf[i]: has 4, 0..254", "index kept[0]: unknown, 0..0"]

        it "keeps what's checked of an element across a call that may do anything but isn't given the array" $
            [ "typedef void run_cb(uint8_t *data);"
            , "static void fill(uint8_t *data, uint32_t length) { memset(data, 3, length); }"
            , "uint8_t f(run_cb *run, uint8_t *other) {"
            , "    uint8_t plain[64];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    run(other);"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            , "uint8_t g(run_cb *run) {"
            , "    uint8_t plain[64];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    run(plain + 1);"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` ["index buf[i]: has 4, 0..254"]

        it "keeps the size of a parameter written as an array across a store through another pointer" $
            [ "typedef struct Opts { uint8_t *owned; } Opts;"
            , "bool set(Opts *options, const uint8_t data[], size_t length) {"
            , "    if (data == nullptr) { return false; }"
            , "    options->owned = nullptr;"
            , "    uint8_t *copy = (uint8_t *)malloc(length);"
            , "    if (copy == nullptr) { return false; }"
            , "    memcpy(copy, data, length);"
            , "    options->owned = copy;"
            , "    return true;"
            , "}"
            ] `shouldBeShort` []

        it "keeps an array of its own given to libsodium out of what other calls may change" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "static int decrypt(uint8_t *plain, const uint8_t *encrypted, size_t length) {"
            , "    if (crypto_box_open_easy_afternm(plain, encrypted, length, encrypted, encrypted) != 0) { return -1; }"
            , "    return 0;"
            , "}"
            , "static void unpack(Node *nodes, const uint8_t *data) { memcpy(nodes[0].key, data, 32); }"
            , "uint8_t f(const uint8_t encrypted[64], Node out[4]) {"
            , "    uint8_t plain[64];"
            , "    if (decrypt(plain, encrypted, 64) != 0) { return 1; }"
            , "    if (plain[0] > 4) { return 1; }"
            , "    unpack(out, encrypted);"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` []

        it "forgets what's checked of an element when the array changes" $
            [ "void fill(uint8_t *data, uint32_t length);"
            , "uint8_t f(void) {"
            , "    uint8_t plain[16];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    fill(plain, sizeof(plain));"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            , "uint8_t g(uint8_t j) {"
            , "    uint8_t plain[16];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4 || j >= 16) { return 1; }"
            , "    plain[j] = 200;"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            , "uint8_t h(void) {"
            , "    uint8_t plain[16];"
            , "    fill(plain, sizeof(plain));"
            , "    if (plain[0] > 4) { return 1; }"
            , "    uint8_t *p = plain;"
            , "    p[0] = 200;"
            , "    uint8_t buf[4] = {0};"
            , "    for (uint8_t i = 0; i < plain[0]; ++i) { buf[i] = 1; }"
            , "    return buf[0];"
            , "}"
            ] `shouldBeShort` ["index buf[i]: has 4, 0..254", "index buf[i]: has 4, 0..254", "index buf[i]: has 4, 0..254"]

        it "knows what's left of a division by a count a loop shows is at least 1 is in the array" $
            [ "typedef struct Node { uint8_t key[32]; } Node;"
            , "typedef struct Table { Node *loaded_nodes; uint32_t num_loaded_nodes; uint32_t loaded_nodes_index; } Table;"
            , "void boot(Table *t, const uint8_t key[32]);"
            , "void connect(Table *t) {"
            , "    for (uint32_t i = 0; i < t->num_loaded_nodes; ++i) {"
            , "        const uint32_t index = t->loaded_nodes_index % t->num_loaded_nodes;"
            , "        boot(t, t->loaded_nodes[index].key);"
            , "        ++t->loaded_nodes_index;"
            , "    }"
            , "}"
            ] `shouldBeShort` []

        it "reports each of two uses written the same where it is" $ do
            (direct, inferred) <- errorLines
                [ "typedef struct Node { uint8_t key[32]; } Node;"
                , "void note(const Node *node);"
                , "void f(uint32_t n, bool again) {"
                , "    Node nodes[4] = {{{0}}};"
                , "    for (uint32_t i = 0; i < n; ++i) {"
                , "        note(&nodes[i]);"
                , "        if (again) { note(&nodes[i]); }"
                , "    }"
                , "}"
                ]
            (direct, inferred) `shouldBe` ([6, 7], [6, 7])

        it "knows what a callback may change from the functions given as one, whatever names their integer types go by" $
            [ "typedef uint32_t Number;"
            , "typedef void join_cb(void *object, uint32_t n);"
            , "typedef struct Item { int x; } Item;"
            , "typedef struct List { Item *items; uint32_t num_items; join_cb *on_join; void *object; } List;"
            , "static void set_x(List *l, uint32_t i) { if (i < l->num_items) { l->items[i].x = 0; } }"
            , "static void handler(void *object, Number n) { if (object != nullptr) { set_x((List *)object, n); } }"
            , "void reg(List *l) { l->on_join = handler; }"
            , "int f(List *l, uint32_t i) {"
            , "  if (i >= l->num_items) { return 0; }"
            , "  if (l->on_join != nullptr) { l->on_join(l->object, i); }"
            , "  return l->items[i].x;"
            , "}"
            ] `shouldBeShort` []

        it "keeps a relation between two variables when a third variable linking them is reassigned" $
            [ "void f(int out[8], int n, int m) {"
            , "  if (n < 0 || n > 8 || m < 0) { return; }"
            , "  int used = 8 - n;"
            , "  if (used > m) { used = m; }"
            , "  for (int i = 0; i < used; ++i) { out[n + i] = 0; }"
            , "}"
            ] `shouldBeShort` []

        it "knows what a function returns from how it relates to a loop's index" $
            [ "bool ok(int x);"
            , "static int count(int out[8]) {"
            , "  int num = 0;"
            , "  for (size_t i = 0; i < 8; ++i) { if (ok((int)i)) { out[num] = 1; ++num; } }"
            , "  return num;"
            , "}"
            , "static void use(const int *list, uint16_t length) { for (uint16_t i = 0; i < length; ++i) { if (list[i] == 0) { return; } } }"
            , "void g(void) { int out[8]; const int n = count(out); if (n < 4) { return; } use(out, n); }"
            ] `shouldBeShort` []

        it "knows a pointer indexed below a count needs that many elements, and checks the callers" $
            [ "typedef struct Client { int x; } Client;"
            , "static bool in_list(const Client *list, uint16_t length, int x) { for (uint16_t i = 0; i < length; ++i) { if (list[i].x == x) { return true; } } return false; }"
            , "bool f(int x) { Client clients[8] = {0}; return in_list(clients, 8, x); }"
            , "bool g(int x) { Client clients[8] = {0}; return in_list(clients, 9, x); }"
            ] `shouldBeShort` ["in_list#1 needs: has 8, up to 9"]

        it "accepts an index below a local array's size" $
            [ "int f(void) { uint8_t a[4] = {0}; return a[3]; }"
            ] `shouldBeShort` []

        it "reports one past it" $
            [ "int f(void) { uint8_t a[4] = {0}; return a[4]; }"
            ] `shouldBeShort` ["index a[4]: has 4, 4..4"]

        it "accepts where an element is, one past the last" $
            [ "const uint8_t *f(const uint8_t a[4]) { return &a[4]; }"
            ] `shouldBeShort` []

        it "accepts an index checked against a buffer's length" $
            [ "int f(const uint8_t *data, uint16_t length, uint16_t i) { if (i >= length) { return -1; } return data[i]; }"
            ] `shouldBeShort` []

        it "reports one that isn't checked" $
            [ "int f(const uint8_t *data, uint16_t length, uint16_t i) { return data[i]; }"
            ] `shouldBeShort` ["index data[i]: has 0, 0..65535"]

        it "says a buffer moved forward further than it may be long has none" $
            [ "int f(const uint8_t a[8], uint8_t i) { if (i > 20) { return 0; } const uint8_t *p = a + i; return p[0]; }"
            ] `shouldBeShort` ["past a + i: has 8, 0..20", "index p[0]: has 0, 0..0"]

        it "knows what a lookup loop found is below the length it looked up to" $
            [ "int f(const uint8_t *data, uint16_t length, uint8_t key) {"
            , "  int index = -1;"
            , "  for (uint16_t i = 0; i < length; ++i) { if (data[i] == key) { index = i; break; } }"
            , "  if (index == -1) { return 0; }"
            , "  return data[index];"
            , "}"
            ] `shouldBeShort` []

        it "keeps a cursor moved forward as a count goes down" $
            [ "int f(void) {"
            , "  uint8_t data[16] = {0};"
            , "  const uint8_t *p = data + 8;"
            , "  uint16_t n = 8;"
            , "  while (n > 0 && p[0] == 0) { ++p; --n; }"
            , "  return n > 0 ? p[0] : 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows what's left over from dividing by a count is below it" $
            [ "typedef struct Entry { int x; } Entry;"
            , "typedef struct Ring { Entry *entries; uint32_t entries_count; uint32_t last; } Ring;"
            , "int f(const Ring *r) { if (r->entries_count == 0) { return 0; } const uint32_t index = r->last % r->entries_count; return r->entries[index].x; }"
            ] `shouldBeShort` []

        it "knows a number of bytes divided by the size of what's in them is how many there are" $
            [ "typedef struct Entry { uint32_t id; void *data; } Entry;"
            , "void f(int len) {"
            , "  Entry entries[16] = {{0}};"
            , "  if (len < 0 || len > sizeof(entries)) { return; }"
            , "  const int n = len / sizeof(Entry);"
            , "  for (int i = 0; i < n; ++i) { entries[i].id = 1; }"
            , "  entries[n].id = 1;"
            , "}"
            ] `shouldBeShort` ["index entries[n]: has 16, 0..16"]

        it "knows a number at most another and not it is less" $
            [ "int f(const uint8_t *data, uint16_t length) {"
            , "  for (uint32_t i = 0; i <= length; ++i) { if (i == length || data[i] == 0) { return (int)i; } }"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows what a lookup returned is below the count it was given where it isn't the number for none" $
            [ "static uint32_t index_of(const uint8_t *list, uint32_t size, uint8_t x) {"
            , "  for (uint32_t i = 0; i < size; ++i) { if (list[i] == x) { return i; } }"
            , "  return UINT32_MAX;"
            , "}"
            , "int f(const uint8_t *list, uint32_t size, uint8_t x) { const uint32_t i = index_of(list, size, x); if (i == UINT32_MAX) { return -1; } return list[i]; }"
            , "int g(const uint8_t *list, uint32_t size, uint8_t x) { const uint32_t i = index_of(list, size, x); return list[i]; }"
            , "int h(const uint8_t *list, uint32_t size, uint8_t x) { uint32_t i = index_of(list, size, x); ++i; if (i == UINT32_MAX) { return -1; } return list[i]; }"
            ] `shouldBeShort` ["index list[i]: has 0, 0..4294967295", "index list[i]: has 0, 0..4294967294"]

        it "knows the operating system gives back at most as many events as asked for" $
            [ "int f(int fd, int out[8]) {"
            , "  int events[8];"
            , "  const int n = epoll_wait(fd, (void *)events, 8, 0);"
            , "  for (int i = 0; i < n; ++i) { out[i] = events[i]; }"
            , "  return n;"
            , "}"
            ] `shouldBeShort` []

        it "knows the operating system receives at most as many bytes as it's given room for" $
            [ "void use(const uint8_t *data, uint16_t length);"
            , "int f(int sock) {"
            , "  uint8_t buf[1024];"
            , "  const int n = recv(sock, buf, sizeof(buf), 0);"
            , "  if (n <= 0) { return -1; }"
            , "  use(buf, n);"
            , "  const int m = recvfrom(sock, buf, 512, 0, nullptr, nullptr);"
            , "  if (m <= 0) { return -1; }"
            , "  use(buf, m);"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the operating system sends at most as many bytes as it's given" $
            [ "void record(uint8_t b);"
            , "int f(int sock, const uint8_t *data, size_t length) {"
            , "  const int n = send(sock, data, length, 0);"
            , "  if (n > 0) { record(data[0]); }"
            , "  const int m = sendto(sock, data, length, 0, nullptr, 0);"
            , "  if (m > 0) { record(data[0]); }"
            , "  return n;"
            , "}"
            ] `shouldBeShort` []

        it "knows the audio encoder writes at most as many bytes as it's given room for" $
            [ "void send(const uint8_t *data, uint16_t length);"
            , "int f(void *encoder, const int16_t pcm[1920]) {"
            , "  uint8_t encoded[1024];"
            , "  const int32_t size = opus_encode(encoder, pcm, 960, encoded, sizeof(encoded));"
            , "  if (size <= 0) { return -1; }"
            , "  send(encoded, size);"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows the audio decoder returns at most as many samples as it's given room for" $
            [ "int32_t f(void *decoder, const uint8_t *data, int32_t length, int16_t pcm[_Nonnull 11520]) {"
            , "  const int samples = opus_decode(decoder, data, length, pcm, 5760, 0);"
            , "  if (samples < 0) { return -1; }"
            , "  return samples * 1000;"
            , "}"
            ] `shouldBeShort` []

        it "knows the size of a frame that the video encoder made" $
            [ "void send(const uint8_t *data, uint32_t size);"
            , "void f(const vpx_codec_cx_pkt_t *pkt) {"
            , "  send((const uint8_t *)pkt->data.frame.buf, (uint32_t)pkt->data.frame.sz);"
            , "}"
            , "void send(const uint8_t *data, uint32_t size) { for (uint32_t i = 0; i < size; ++i) { record(data[i]); } }"
            ] `shouldBeShort` []

        it "reports indexing the 4th plane of a 3-plane vpx_image_t" $
            [ "uint8_t *f(const vpx_image_t *img) { return img->planes[3]; }"
            ] `shouldBeShort` ["index img->planes[3]: has 3, 3..3"]

        it "keeps a buffer and its length together where a callback stores its object as what it is" $
            [ "typedef struct Av { uint32_t *_Nullable friends; uint32_t friends_count; } Av;"
            , "typedef struct Call { Av *_Nullable av; } Call;"
            , "typedef void handler_cb(void *_Nonnull object, Call *_Nonnull call);"
            , "typedef struct Session { handler_cb *_Nonnull handler; void *_Nonnull object; } Session;"
            , "static void keep(Av *_Nonnull av, Call *_Nonnull call) { call->av = av; }"
            , "static void on_call(void *_Nonnull object, Call *_Nonnull call) { Av *av = (Av *)object; keep(av, call); }"
            , "void start(Session *_Nonnull s, Av *_Nonnull av) { s->handler = on_call; s->object = av; }"
            , "void run(Session *_Nonnull s, Call *_Nonnull call) { s->handler(s->object, call); }"
            , "bool has(const Av *_Nonnull av, uint32_t n) {"
            , "  for (uint32_t i = 0; i < av->friends_count; ++i) { if (av->friends[i] == n) { return true; } }"
            , "  return false;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't keep a buffer and its length together where a callback writes bytes to its object" $ do
            errs <- sizeErrors $
                [ "typedef struct Av { uint32_t *_Nullable friends; uint32_t friends_count; } Av;"
                , "typedef struct Call { Av *_Nullable av; } Call;"
                , "typedef void handler_cb(void *_Nonnull object, Call *_Nonnull call);"
                , "typedef struct Session { handler_cb *_Nonnull handler; void *_Nonnull object; } Session;"
                , "static void keep(Av *_Nonnull av, Call *_Nonnull call) { uint8_t *bytes = (uint8_t *)av; bytes[0] = 1; call->av = av; }"
                , "static void on_call(void *_Nonnull object, Call *_Nonnull call) { Av *av = (Av *)object; keep(av, call); }"
                , "void start(Session *_Nonnull s, Av *_Nonnull av) { s->handler = on_call; s->object = av; }"
                , "void run(Session *_Nonnull s, Call *_Nonnull call) { s->handler(s->object, call); }"
                , "bool has(const Av *_Nonnull av, uint32_t n) {"
                , "  for (uint32_t i = 0; i < av->friends_count; ++i) { if (av->friends[i] == n) { return true; } }"
                , "  return false;"
                , "}"
                ]
            errs `shouldNotBe` []

        it "knows the numbers of a video picture's planes" $
            [ "uint8_t *f(const vpx_image_t *img) { return img->planes[VPX_PLANE_V]; }"
            ] `shouldBeShort` []

        it "takes a call of a getter for an array as the array" $
            [ "typedef struct Msg { uint32_t data_size; uint8_t data[]; } Msg;"
            , "const uint8_t *msg_data(const Msg *msg) { return msg->data; }"
            , "uint32_t msg_size(const Msg *msg) { return msg->data_size; }"
            , "uint8_t f(const Msg *msg) {"
            , "  const uint8_t *data = msg_data(msg);"
            , "  if (msg_size(msg) <= 4) { return 0; }"
            , "  return data[4];"
            , "}"
            , "uint8_t g(const Msg *msg) {"
            , "  const uint8_t *data = msg_data(msg);"
            , "  if (msg_size(msg) <= 3) { return 0; }"
            , "  return data[4];"
            , "}"
            ] `shouldBeShort` ["index data[4]: has 4, 4..4"]

        it "doesn't take the size of a getter's pointer for that of the array" $
            [ "typedef struct Key { uint8_t bytes[32]; } Key;"
            , "const uint8_t *key_bytes(const Key *key) { return key->bytes; }"
            , "void f(const Key *key) {"
            , "  uint8_t copy[8];"
            , "  memcpy(copy, key_bytes(key), sizeof(key_bytes(key)));"
            , "}"
            ] `shouldBeShort` []

        it "knows the audio decoder finds at most 120 ms of samples in a packet" $
            [ "int16_t *f(void *decoder, const uint8_t *data, int32_t length, int channels) {"
            , "  if (channels != 1 && channels != 2) { return nullptr; }"
            , "  const int samples = opus_decoder_get_nb_samples(decoder, data, length);"
            , "  if (samples <= 0) { return nullptr; }"
            , "  return (int16_t *)malloc(samples * channels * sizeof(int16_t));"
            , "}"
            ] `shouldBeShort` []

        it "reports arithmetic on the samples of a packet where finding them may have failed" $
            [ "int16_t *f(void *decoder, const uint8_t *data, int32_t length, int channels) {"
            , "  if (channels != 1 && channels != 2) { return nullptr; }"
            , "  const int samples = opus_decoder_get_nb_samples(decoder, data, length);"
            , "  return (int16_t *)malloc(samples * channels * sizeof(int16_t));"
            , "}"
            ] `shouldBeShort`
            [ "overflow -4294967296..11520" ]

        it "takes a function of the program with the decoder's name as its code says" $
            [ "int opus_decoder_get_nb_samples(void *decoder, const uint8_t *data, int32_t length);"
            , "int opus_decoder_get_nb_samples(void *decoder, const uint8_t *data, int32_t length) { return length; }"
            , "int16_t *f(void *decoder, const uint8_t *data, int32_t length, int channels) {"
            , "  if (channels != 1 && channels != 2) { return nullptr; }"
            , "  const int samples = opus_decoder_get_nb_samples(decoder, data, length);"
            , "  if (samples <= 0) { return nullptr; }"
            , "  return (int16_t *)malloc(samples * channels * sizeof(int16_t));"
            , "}"
            ] `shouldBeShort`
            [ "overflow 1..4294967294" ]

        it "reports a write past a buffer in the statements of a macro" $
            [ "#define VALUE_MEMBER(data, name) do { memcpy(data, &name, sizeof(name)); data += sizeof(name); } while (0)"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void f(const uint32_t *value) {"
            , "  uint8_t buf[2];"
            , "  uint8_t *p = buf;"
            , "  VALUE_MEMBER(p, *value);"
            , "  use(buf, 2);"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 2, up to 4", "past p + sizeof((*value)): has 2, 4..4"]

        it "follows a pointer the statements of a macro move" $
            [ "#define VALUE_MEMBER(data, name) do { memcpy(data, &name, sizeof(name)); data += sizeof(name); } while (0)"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void f(const uint32_t *value) {"
            , "  uint8_t buf[6];"
            , "  uint8_t *p = buf;"
            , "  VALUE_MEMBER(p, value[0]);"
            , "  VALUE_MEMBER(p, value[1]);"
            , "  use(buf, 6);"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 2, up to 4", "memcpy#2 vs #3: has 0, up to 4", "past p + sizeof(value[1]): has 2, 4..4"]

        it "accepts a buffer with room for all that a macro's statements write" $
            [ "#define VALUE_MEMBER(data, name) do { memcpy(data, &name, sizeof(name)); data += sizeof(name); } while (0)"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void f(const uint32_t value[2]) {"
            , "  uint8_t buf[8];"
            , "  uint8_t *p = buf;"
            , "  VALUE_MEMBER(p, value[0]);"
            , "  VALUE_MEMBER(p, value[1]);"
            , "  use(buf, 8);"
            , "}"
            ] `shouldBeShort` []

        it "knows how much a function writes through the statements of a macro" $
            [ "#define VALUE_MEMBER(data, name) do { memcpy(data, &name, sizeof(name)); data += sizeof(name); } while (0)"
            , "typedef struct Rec { uint32_t a; uint32_t b; } Rec;"
            , "static uint8_t *save(const Rec *r, uint8_t *data) {"
            , "  VALUE_MEMBER(data, r->a);"
            , "  ++data;"
            , "  VALUE_MEMBER(data, r->b);"
            , "  return data;"
            , "}"
            , "void use(const uint8_t *data, uint32_t length);"
            , "void f(const Rec *r) { uint8_t buf[4]; save(r, buf); use(buf, 4); }"
            ] `shouldBeShort` ["save#2 needs: has 4, up to 9"]

        it "takes a macro as the one last defined before it's used" $
            [ "void use(const uint8_t *data, uint32_t length);"
            , "void f(void) {"
            , "#define PUT_BYTES(p) do { p[0] = 1; p += 1; } while (0)"
            , "  uint8_t buf[2];"
            , "  uint8_t *p = buf;"
            , "  PUT_BYTES(p);"
            , "  PUT_BYTES(p);"
            , "  use(buf, 2);"
            , "#undef PUT_BYTES"
            , "}"
            , "void g(void) {"
            , "#define PUT_BYTES(p) do { p[0] = 1; p[1] = 2; p += 2; } while (0)"
            , "  uint8_t buf[2];"
            , "  uint8_t *p = buf;"
            , "  PUT_BYTES(p);"
            , "  PUT_BYTES(p);"
            , "  use(buf, 2);"
            , "#undef PUT_BYTES"
            , "}"
            ] `shouldBeShort` ["index p[0]: has 0, 0..0", "index p[1]: has 0, 1..1", "past p + 2: has 0, 2..2"]

        it "knows an offset moved a record for each one counted is so many records" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "uint32_t f(const Rec *recs, uint16_t num_recs) {"
            , "  uint32_t num = 0;"
            , "  uint32_t off = 0;"
            , "  for (uint32_t i = 0; i < num_recs; ++i) {"
            , "    if (recs[i].used) {"
            , "      off += 12;"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  assert(off == num * 12);"
            , "  return off;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't assume a scaled offset can't wrap when the trip count is unbounded" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "uint32_t f(const Rec *recs, uint32_t num_recs) {"
            , "  uint32_t num = 0;"
            , "  uint32_t off = 0;"
            , "  for (uint32_t i = 0; i < num_recs; ++i) {"
            , "    if (recs[i].used) {"
            , "      off += 12;"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  assert(num < 400000000);"
            , "  return off;"
            , "}"
            ] `shouldBeShort` ["assert num < 400000000"]

        it "reports an assert of another size for the records counted" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "uint32_t f(const Rec *recs, uint16_t num_recs) {"
            , "  uint32_t num = 0;"
            , "  uint32_t off = 0;"
            , "  for (uint32_t i = 0; i < num_recs; ++i) {"
            , "    if (recs[i].used) {"
            , "      off += 12;"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  assert(off == num * 11);"
            , "  return off;"
            , "}"
            ] `shouldBeShort` ["assert off == num * 11"]

        it "reports such an assert where a way round counts without moving the offset" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "uint32_t f(const Rec *recs, uint16_t num_recs) {"
            , "  uint32_t num = 0;"
            , "  uint32_t off = 0;"
            , "  for (uint32_t i = 0; i < num_recs; ++i) {"
            , "    if (recs[i].used) {"
            , "      off += 12;"
            , "      ++num;"
            , "    }"
            , "    if (i == 3) { ++num; }"
            , "  }"
            , "  assert(off == num * 12);"
            , "  return off;"
            , "}"
            ] `shouldBeShort` ["assert off == num * 12"]

        it "accepts a writer called for each record counted, where there's room for as many" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "static uint8_t *save(const Rec *r, uint8_t *data) { memcpy(data, r->a, 12); data += 12; return data; }"
            , "uint32_t f(const Rec *recs, uint32_t num_recs, uint8_t *data, uint32_t length, uint16_t count) {"
            , "  const uint32_t len = count * 12;"
            , "  if (length < len) { return 0; }"
            , "  uint32_t num = 0;"
            , "  uint8_t *cur = data;"
            , "  for (uint32_t i = 0; i < num_recs && num < count; ++i) {"
            , "    if (recs[i].used) {"
            , "      cur = save(&recs[i], cur);"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  return len;"
            , "}"
            ] `shouldBeShort` []

        it "follows a cursor given the result of a writer through a local" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "static uint8_t *save(const Rec *r, uint8_t *data) { memcpy(data, r->a, 12); data += 12; return data; }"
            , "uint32_t f(const Rec *recs, uint32_t num_recs, uint8_t *data, uint32_t length, uint16_t count) {"
            , "  const uint32_t len = count * 12;"
            , "  if (length < len) { return 0; }"
            , "  uint32_t num = 0;"
            , "  uint8_t *cur = data;"
            , "  for (uint32_t i = 0; i < num_recs && num < count; ++i) {"
            , "    if (recs[i].used) {"
            , "      uint8_t *next = save(&recs[i], cur); cur = next;"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  return len;"
            , "}"
            ] `shouldBeShort` []

        it "reports a writer called for more records than there's room for" $
            [ "typedef struct Rec { bool used; uint8_t a[12]; } Rec;"
            , "static uint8_t *save(const Rec *r, uint8_t *data) { memcpy(data, r->a, 12); data += 12; return data; }"
            , "uint32_t f(const Rec *recs, uint32_t num_recs, uint8_t *data, uint32_t length, uint16_t count) {"
            , "  const uint32_t len = count * 12;"
            , "  if (length < len) { return 0; }"
            , "  uint32_t num = 0;"
            , "  uint8_t *cur = data;"
            , "  for (uint32_t i = 0; i < num_recs; ++i) {"
            , "    if (recs[i].used) {"
            , "      cur = save(&recs[i], cur);"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  return len;"
            , "}"
            ] `shouldBeShort` ["save#2 needs: has 0, up to 12"]

        it "knows a result tested right after the call is at most what the function returns of its argument" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int unwrap(uint8_t *data, const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24) { return -1; }"
            , "  uint8_t *plain = (uint8_t *)malloc(length);"
            , "  if (plain == nullptr) { return -1; }"
            , "  int plain_len = decrypt(packet + 24, length - 24, plain);"
            , "  if (plain_len <= 0) { free(plain); return -2; }"
            , "  plain_len -= 1;"
            , "  memcpy(data, plain + 1, plain_len);"
            , "  free(plain);"
            , "  return plain_len;"
            , "}"
            , "int handle(const uint8_t *packet, uint16_t length) {"
            , "  if (length < 60) { return -1; }"
            , "  uint8_t *data = (uint8_t *)malloc(length);"
            , "  if (data == nullptr) { return -1; }"
            , "  const int len = unwrap(data, packet, length);"
            , "  free(data);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` []

        it "holds the callers to the most a copy's length is, of the parameters" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int unwrap(uint8_t *data, const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24) { return -1; }"
            , "  uint8_t *plain = (uint8_t *)malloc(length);"
            , "  if (plain == nullptr) { return -1; }"
            , "  int plain_len = decrypt(packet + 24, length - 24, plain);"
            , "  if (plain_len <= 0) { free(plain); return -2; }"
            , "  plain_len -= 1;"
            , "  memcpy(data, plain + 1, plain_len);"
            , "  free(plain);"
            , "  return plain_len;"
            , "}"
            , "int handle(const uint8_t *packet, uint16_t length) {"
            , "  if (length < 60) { return -1; }"
            , "  uint8_t *data = (uint8_t *)malloc(length - 42);"
            , "  if (data == nullptr) { return -1; }"
            , "  const int len = unwrap(data, packet, length);"
            , "  free(data);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` ["unwrap#1 needs: has 18, up to 65494"]

        it "reports the copy where the result may be less than 0" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int unwrap(uint8_t *data, const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24) { return -1; }"
            , "  uint8_t *plain = (uint8_t *)malloc(length);"
            , "  if (plain == nullptr) { return -1; }"
            , "  int plain_len = decrypt(packet + 24, length - 24, plain);"
            , "  if (plain_len == 0) { free(plain); return -2; }"
            , "  plain_len -= 1;"
            , "  memcpy(data, plain + 1, plain_len);"
            , "  free(plain);"
            , "  return plain_len;"
            , "}"
            , "int handle(const uint8_t *packet, uint16_t length) {"
            , "  if (length < 60) { return -1; }"
            , "  uint8_t *data = (uint8_t *)malloc(length);"
            , "  if (data == nullptr) { return -1; }"
            , "  const int len = unwrap(data, packet, length);"
            , "  free(data);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 1, up to 18446744073709551615", "memcpy#2 vs #3: has 59, up to 18446744073709551615", "unsigned plain_len to size_t, least -2"]

        it "reports the copy where the argument changed before the test" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int unwrap(uint8_t *data, const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24) { return -1; }"
            , "  uint8_t *plain = (uint8_t *)malloc(length);"
            , "  if (plain == nullptr) { return -1; }"
            , "  int plain_len = decrypt(packet + 24, length - 24, plain);"
            , "  length = 30;"
            , "  if (plain_len <= 0) { free(plain); return -2; }"
            , "  plain_len -= 1;"
            , "  memcpy(data, plain + 1, plain_len);"
            , "  free(plain);"
            , "  return plain_len;"
            , "}"
            , "int handle(const uint8_t *packet, uint16_t length) {"
            , "  if (length < 60) { return -1; }"
            , "  uint8_t *data = (uint8_t *)malloc(length);"
            , "  if (data == nullptr) { return -1; }"
            , "  const int len = unwrap(data, packet, length);"
            , "  free(data);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` ["memcpy#1 vs #3: has 1, up to 65494"]

        it "knows a result that isn't a failure is exactly what the function returns of its argument, also through one that passes it on" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int32_t decrypt_checked(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (encrypted[0] == 7) { return -1; }"
            , "  const int ret = decrypt(encrypted, length, plain);"
            , "  return ret;"
            , "}"
            , "int f(const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24 || length > 1024) { return -1; }"
            , "  uint8_t plain[1024];"
            , "  const int len = decrypt_checked(packet + 24, length - 24, plain);"
            , "  if (len == -1 || len == 0) { return -1; }"
            , "  assert(len == length - 40);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` []

        it "reports an assert of another length for such a result" $
            [ "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain);"
            , "int32_t decrypt(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (length <= 16) { return -1; }"
            , "  memcpy(plain, encrypted + 16, length - 16);"
            , "  assert(length < INT32_MAX);"
            , "  return (int32_t)(length - 16);"
            , "}"
            , "static int32_t decrypt_checked(const uint8_t *encrypted, size_t length, uint8_t *plain) {"
            , "  if (encrypted[0] == 7) { return -1; }"
            , "  const int ret = decrypt(encrypted, length, plain);"
            , "  return ret;"
            , "}"
            , "int f(const uint8_t *packet, uint16_t length) {"
            , "  if (length <= 24 || length > 1024) { return -1; }"
            , "  uint8_t plain[1024];"
            , "  const int len = decrypt_checked(packet + 24, length - 24, plain);"
            , "  if (len == -1 || len == 0) { return -1; }"
            , "  assert(len == length - 41);"
            , "  return len;"
            , "}"
            ] `shouldBeShort` ["assert len == length - 41"]

        it "knows how much a call that says it did what it was asked grew a count" $
            [ "typedef struct Con { int status; } Con;"
            , "typedef struct Server { Con *cons; uint32_t num_cons; uint32_t num_used; } Server;"
            , "GNU_ALLOC_SIZE(2, 3) void *vrealloc(void *p, uint32_t count, uint32_t size);"
            , "void *vrealloc(void *p, uint32_t count, uint32_t size) { if (size != 0 && count > UINT32_MAX / size) { return nullptr; } return realloc(p, count * size); }"
            , "static int grow(Server *s, uint32_t num) {"
            , "    const uint32_t new_size = s->num_cons + num;"
            , "    if (new_size < s->num_cons) { return -1; }"
            , "    Con *cons = (Con *)vrealloc(s->cons, new_size, sizeof(Con));"
            , "    if (cons == nullptr) { return -1; }"
            , "    s->cons = cons;"
            , "    s->num_cons = new_size;"
            , "    return 0;"
            , "}"
            , "int add(Server *s) {"
            , "    if (s->num_cons != s->num_used) { return -1; }"
            , "    if (grow(s, 4) == -1) { return -1; }"
            , "    const uint32_t index = s->num_used;"
            , "    s->cons[index].status = 1;"
            , "    ++s->num_used;"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows what a function returning a pointer made sure of its arguments where it isn't nullptr" $
            [ "typedef struct Con { int status; } Con;"
            , "typedef struct Cons { Con *cons; uint16_t num_cons; } Cons;"
            , "static Con *get(const Cons *c, int n) { if (n < 0 || (uint32_t)n >= c->num_cons) { return nullptr; } return &c->cons[n]; }"
            , "static int next(int n) { return n + 1; }"
            , "int kill(Cons *c, int n) { Con *con = get(c, n); if (con == nullptr) { return -1; } return next(n); }"
            ] `shouldBeShort` []

        it "doesn't know it where the pointer is something else by then" $
            [ "typedef struct Con { int status; } Con;"
            , "typedef struct Cons { Con *cons; uint16_t num_cons; } Cons;"
            , "static Con *get(const Cons *c, int n) { if (n < 0 || (uint32_t)n >= c->num_cons) { return nullptr; } return &c->cons[n]; }"
            , "static int next(int n) { return n + 1; }"
            , "int kill(Cons *c, int n, Con *other) { Con *con = get(c, n); con = other; if (con == nullptr) { return -1; } return next(n); }"
            ] `shouldBeShort` ["overflow -2147483647..2147483648"]

        it "knows a random callback returns a value below a non-zero upper bound" $
            [ "typedef uint32_t uniform_cb(void *self, uint32_t upper_bound);"
            , "typedef struct Random_Funcs { uniform_cb *uniform; } Random_Funcs;"
            , "typedef struct Random { const Random_Funcs *funcs; void *user_data; } Random;"
            , "static uint32_t os_uniform(void *self, uint32_t upper_bound) { return randombytes_uniform(upper_bound); }"
            , "static const Random_Funcs os_funcs = { os_uniform };"
            , "uint32_t random_range(const Random *rng, uint32_t upper) { return rng->funcs->uniform(rng->user_data, upper); }"
            , "int f(const Random *rng, const uint8_t list[8]) { return list[random_range(rng, 8)]; }"
            , "int g(const Random *rng, const uint8_t *data, uint16_t length) { if (length == 0) { return 0; } const uint32_t i = random_range(rng, length); return data[i]; }"
            , "int h(const Random *rng, const uint8_t *data, uint16_t length) { const uint32_t i = random_range(rng, length); return data[i]; }"
            ] `shouldBeShort` ["index data[i]: has 0, 0..65534"]

        it "knows a remainder is below a count that isn't 0, through a callback with several functions" $ do
            let random returned =
                    [ "typedef uint32_t uniform_cb(void *self, uint32_t upper_bound);"
                    , "typedef struct Random_Funcs { uniform_cb *uniform; } Random_Funcs;"
                    , "typedef struct Random { const Random_Funcs *funcs; void *user_data; } Random;"
                    , "static uint32_t os_uniform(void *self, uint32_t upper_bound) { return randombytes_uniform(upper_bound); }"
                    , "static const Random_Funcs os_funcs = { os_uniform };"
                    , "static uint32_t my_uniform(void *self, uint32_t upper_bound) { const uint32_t *value = (const uint32_t *)self; " <> returned <> " }"
                    , "static const Random_Funcs my_funcs = { my_uniform };"
                    , "int f(const Random *rng, const uint8_t list[8]) { return list[rng->funcs->uniform(rng->user_data, 8)]; }"
                    ]
                upTo most = ["index list[rng->funcs->uniform(rng->user_data, 8)]: has 8, 0.." <> most]
            random "return upper_bound == 0 ? 0 : *value % upper_bound;" `shouldBeShort` []
            random "if (upper_bound == 0) { return 0; } return *value % upper_bound;" `shouldBeShort` []
            random "return upper_bound == 0 ? 0 : *value % (upper_bound + 1);" `shouldBeShort` ("div0 (upper_bound + 1)" : upTo "4294967295")
            random "return upper_bound == 0 ? 1 : *value % upper_bound;" `shouldBeShort` upTo "4294967294"
            random "const int32_t n = (int32_t)*value; return n % upper_bound;" `shouldBeShort` (["signed *value to int32_t, most 4294967295", "div0 upper_bound"] ++ upTo "4294967295")
            random "return *value;" `shouldBeShort` upTo "4294967295"

        it "knows how many elements a call through a pointer gives back from the functions given as one" $
            [ "typedef const uint8_t *get_key_cb(const void *self);"
            , "typedef struct Key_Funcs { get_key_cb *get_key; } Key_Funcs;"
            , "typedef struct Keys { uint8_t key[32]; } Keys;"
            , "static const uint8_t *os_get_key(const void *self) { const Keys *keys = (const Keys *)self; return keys->key; }"
            , "static const Key_Funcs os_funcs = { os_get_key };"
            , "void f(const Key_Funcs *funcs, uint8_t key[32]) { memcpy(key, funcs->get_key(nullptr), 32); }"
            ] `shouldBeShort` []

        it "keeps a count no bigger than a cursor moved at least so far each time round says" $
            [ "int count_entries(const uint8_t *data, uint32_t length);"
            , "int count_entries(const uint8_t *data, uint32_t length) {"
            , "  const uint8_t *init = data;"
            , "  uint32_t n = 0;"
            , "  while (length - (uint32_t)(data - init) >= 8) {"
            , "    const uint8_t skip = data[0];"
            , "    data += 8;"
            , "    if (length - (uint32_t)(data - init) < skip) { return -1; }"
            , "    data += skip;"
            , "    ++n;"
            , "  }"
            , "  return (int)n;"
            , "}"
            ] `shouldBeShort` []

        it "knows a found index is below the count where it isn't the number for none" $
            [ "int f(const uint8_t list[8], uint8_t x) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < 8; ++i) { if (list[i] == x && index == UINT32_MAX) { index = i; } }"
            , "  if (index == UINT32_MAX) { return -1; }"
            , "  return list[index];"
            , "}"
            , "int g(const uint8_t *data, uint16_t length, uint8_t x) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < length; ++i) { if (data[i] == x) { index = i; break; } }"
            , "  if (index == UINT32_MAX) { return -1; }"
            , "  return data[index];"
            , "}"
            ] `shouldBeShort` []

        it "knows a found index is below a count field where it isn't the number for none" $
            [ "typedef struct Item { int x; } Item;"
            , "typedef struct List { Item *items; uint32_t num_items; } List;"
            , "int f(const List *l) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < l->num_items; ++i) { if (l->items[i].x == 0) { index = i; break; } }"
            , "  if (index == UINT32_MAX) { return -1; }"
            , "  return l->items[index].x;"
            , "}"
            ] `shouldBeShort` []

        it "knows an index either found or made room for is in the array" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Item { bool valid; } Item;"
            , "typedef struct List { const Memory *mem; Item *items; uint32_t num_items; uint32_t items_capacity; } List;"
            , "static int reserve(List *l, uint32_t num) {"
            , "  if (num <= l->items_capacity) { return 0; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, num, sizeof(Item));"
            , "  if (tmp == nullptr) { return -1; }"
            , "  l->items = tmp;"
            , "  l->items_capacity = num;"
            , "  return 0;"
            , "}"
            , "int add(List *l) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < l->num_items; ++i) { if (!l->items[i].valid) { index = i; break; } }"
            , "  if (index == UINT32_MAX) {"
            , "    if (l->num_items >= INT32_MAX) { return -1; }"
            , "    if (reserve(l, l->num_items + 1) == -1) { return -1; }"
            , "    index = l->num_items;"
            , "  }"
            , "  if (index == l->num_items) { ++l->num_items; }"
            , "  l->items[index].valid = true;"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows an index found by a second lookup into the same variable" $
            [ "typedef struct Client { int pk; int ip; } Client;"
            , "static uint32_t index_of_pk(const Client *array, uint32_t size, int pk) { for (uint32_t i = 0; i < size; ++i) { if (array[i].pk == pk) { return i; } } return UINT32_MAX; }"
            , "static uint32_t index_of_ip(const Client *array, uint32_t size, int ip) { for (uint32_t i = 0; i < size; ++i) { if (array[i].ip == ip) { return i; } } return UINT32_MAX; }"
            , "static bool in_list(Client *list, uint16_t length, int pk, int ip) {"
            , "  uint32_t index = index_of_pk(list, length, pk);"
            , "  if (index != UINT32_MAX) { list[index].ip = ip; return true; }"
            , "  index = index_of_ip(list, length, ip);"
            , "  if (index == UINT32_MAX) { return false; }"
            , "  list[index].pk = pk;"
            , "  return true;"
            , "}"
            , "bool f(int pk, int ip) { Client list[8] = {{0}}; return in_list(list, 8, pk, ip); }"
            , "bool g(int pk, int ip) { Client big[1024] = {{0}}; return in_list(big, 1024, pk, ip); }"
            ] `shouldBeShort` []

        it "knows a found index fits an int from how it relates to the count" $
            [ "typedef struct Client { uint8_t pk[32]; int ip; int t; } Client;"
            , "bool pk_equal(const uint8_t *a, const uint8_t *b);"
            , "static uint32_t index_of_pk(const Client *array, uint32_t size, const uint8_t pk[32]) { assert(size == 0 || array != nullptr); for (uint32_t i = 0; i < size; ++i) { if (pk_equal(array[i].pk, pk)) { return i; } } return UINT32_MAX; }"
            , "static uint32_t index_of_ip(const Client *array, uint32_t size, int ip) { assert(size == 0 || array != nullptr); for (uint32_t i = 0; i < size; ++i) { if (array[i].ip == ip) { return i; } } return UINT32_MAX; }"
            , "static void update(int index, Client *c, int ip) { c->ip = index; }"
            , "static bool in_list(Client *list, uint16_t length, const uint8_t pk[32], int ip) {"
            , "  uint32_t index = index_of_pk(list, length, pk);"
            , "  if (index != UINT32_MAX) { update(index, &list[index], ip); return true; }"
            , "  index = index_of_ip(list, length, ip);"
            , "  if (index == UINT32_MAX) { return false; }"
            , "  list[index].t = 1;"
            , "  return true;"
            , "}"
            , "bool f(const uint8_t pk[32], Client list[8], int ip) { return in_list(list, 8, pk, ip); }"
            , "bool g(const uint8_t pk[32], Client big[1024], int ip) { return in_list(big, 1024, pk, ip); }"
            ] `shouldBeShort` []

        it "keeps knowing a found index through a second search" $
            [ "int f(const uint8_t list[8], uint8_t x, const uint8_t other[8]) {"
            , "  uint32_t index = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < 8; ++i) { if (list[i] == x && index == UINT32_MAX) { index = i; } }"
            , "  if (index == UINT32_MAX) { return -1; }"
            , "  uint32_t found = UINT32_MAX;"
            , "  for (uint32_t i = 0; i < 8; ++i) { if (other[i] == x) { found = i; break; } }"
            , "  if (found == UINT32_MAX) { return -1; }"
            , "  return list[index] + other[found];"
            , "}"
            ] `shouldBeShort` []

        it "knows a length chosen with a buffer is how long it is" $
            [ "void f(bool big) {"
            , "  uint8_t small_list[8] = {0};"
            , "  uint8_t big_list[12] = {0};"
            , "  uint8_t *list;"
            , "  unsigned int len;"
            , "  if (big) { list = big_list; len = 12; } else { list = small_list; len = 8; }"
            , "  for (unsigned int k = 0; k < len; ++k) { list[k] = 1; }"
            , "}"
            ] `shouldBeShort` []

        it "reports a pointer moved past one past the end" $
            [ "const uint8_t *f(const uint8_t a[8], uint8_t i) { if (i > 20) { return nullptr; } return a + i; }"
            , "const uint8_t *g(const uint8_t a[8], uint8_t i) { if (i > 8) { return nullptr; } return a + i; }"
            ] `shouldBeShort` ["past a + i: has 8, 0..20"]

        it "reports an index that may be negative" $
            [ "int f(const uint8_t a[4], int i) { if (i >= 4) { return 0; } return a[i]; }"
            ] `shouldBeShort` ["index a[i]: has 4, -2147483648..3"]

        it "accepts a loop below a length" $
            [ "int find_zero(const uint8_t *data, uint16_t length) { for (uint16_t i = 0; i < length; ++i) { if (data[i] == 0) { return i; } } return -1; }"
            ] `shouldBeShort` []

        it "accepts an array indexed below its count" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "int f(const Group *g, uint32_t i) { if (i >= g->num_peers) { return -1; } return g->peers[i].x; }"
            ] `shouldBeShort` []

        it "accepts an array indexed by a number a check of its count returned true for" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "bool peer_exists(const Group *g, int32_t n) { return n >= 0 && (uint32_t)n < g->num_peers && g->peers[n].x != 0; }"
            , "int f(const Group *g, int32_t n) { if (!peer_exists(g, n)) { return -1; } return g->peers[n].x; }"
            ] `shouldBeShort` []

        it "doesn't take what such a check knew of a pointer it changed to hold at the call" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "extern Group other;"
            , "bool peer_exists(const Group *g, int32_t n) { g = &other; return n >= 0 && (uint32_t)n < g->num_peers; }"
            , "int f(const Group *g, int32_t n) { if (!peer_exists(g, n)) { return -1; } return g->peers[n].x; }"
            ] `shouldBeShort` ["index g->peers[n]: has 0, 0..2147483647"]

        it "accepts an array indexed in a static function by what every call checked against its count" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "static int get_x(const Group *g, uint32_t i) { return g->peers[i].x; }"
            , "int f(const Group *g, uint32_t i) { if (i >= g->num_peers) { return -1; } return get_x(g, i); }"
            , "void use(int x);"
            , "void h(const Group *g) { for (uint32_t i = 0; i < g->num_peers; ++i) { use(get_x(g, i)); } }"
            ] `shouldBeShort` []

        it "knows a static function's parameters are the same where every call gives them the same" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "static int get_last(const Group *g, uint32_t n) { if (n == 0) { return -1; } return g->peers[n - 1].x; }"
            , "int f(const Group *g) { return get_last(g, g->num_peers); }"
            ] `shouldBeShort` []

        it "reports it where one call didn't check" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "static int get_x(const Group *g, uint32_t i) { return g->peers[i].x; }"
            , "int f(const Group *g, uint32_t i) { if (i >= g->num_peers) { return -1; } return get_x(g, i); }"
            , "int h(const Group *g) { return get_x(g, 5); }"
            ] `shouldBeShort` ["index g->peers[i]: has 0, 0..4294967294"]

        it "accepts an array indexed by what a lookup below its count returned" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint16_t num_peers; } Group;"
            , "static int index_of(const Group *g, int x) { for (uint16_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].x == x) { return i; } } return -1; }"
            , "int f(const Group *g, int x) { const int i = index_of(g, x); if (i == -1) { return 0; } return g->peers[i].x; }"
            ] `shouldBeShort` []

        it "follows a count it doesn't name, of a struct it gives calls, for what they say of it" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint16_t num_peers; } Group;"
            , "static int index_of(const Group *g, int x) { for (uint16_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].x == x) { return i; } } return -1; }"
            , "static int get_x(const Group *g, int i) { return g->peers[i].x; }"
            , "int f(const Group *g, int x) { const int i = index_of(g, x); if (i == -1) { return 0; } return get_x(g, i); }"
            ] `shouldBeShort` []

        it "doesn't take a count a lookup may change to bound what it returned" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *peers; uint16_t num_peers; } Group;"
            , "int index_of(Group *g, int x);"
            , "int found(Group *g, int x) { for (uint16_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].x == x) { return i; } } return -1; }"
            , "int f(Group *g, int x) { if (g->num_peers > 2) { return 0; } const int i = found(g, x); if (i == -1) { return 0; } index_of(g, x); return g->peers[i].x; }"
            ] `shouldBeShort` ["index g->peers[i]: has 0, 0..1"]

        it "knows how many elements a call made a buffer have where it says it did" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "void mem_delete(const Memory *mem, void *ptr) { free(ptr); }"
            , "typedef struct Item { int x; } Item;"
            , "typedef struct List { const Memory *mem; Item *items; uint32_t count; } List;"
            , "static bool resize(List *l, uint32_t n) {"
            , "  if (n == 0) { mem_delete(l->mem, l->items); l->items = nullptr; return true; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, n, sizeof(Item));"
            , "  if (tmp == nullptr) { return false; }"
            , "  l->items = tmp;"
            , "  return true;"
            , "}"
            , "static int grow(List *l, uint32_t n) {"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, n, sizeof(Item));"
            , "  if (tmp == nullptr) { return -1; }"
            , "  l->items = tmp;"
            , "  return 0;"
            , "}"
            , "int add(List *l, int x) {"
            , "  if (l->count >= 100) { return -1; }"
            , "  if (!resize(l, l->count + 1)) { return -1; }"
            , "  l->items[l->count].x = x;"
            , "  ++l->count;"
            , "  return 0;"
            , "}"
            , "int push(List *l, int x) {"
            , "  if (l->count >= 100) { return -1; }"
            , "  if (grow(l, l->count + 1) == -1) { return -1; }"
            , "  l->items[l->count].x = x;"
            , "  ++l->count;"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "keeps knowing more of a buffer than a call says it made it have" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Item { int x; } Item;"
            , "typedef struct List { const Memory *mem; Item *items; uint32_t num_items; } List;"
            , "static bool ensure_one(List *l) {"
            , "  if (l->num_items >= 1) { return true; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, 1, sizeof(Item));"
            , "  if (tmp == nullptr) { return false; }"
            , "  l->items = tmp;"
            , "  return true;"
            , "}"
            , "int f(List *l) {"
            , "  if (l->num_items < 4) { return 0; }"
            , "  if (!ensure_one(l)) { return 0; }"
            , "  return l->items[3].x;"
            , "}"
            ] `shouldBeShort` []

        it "doesn't check what sizeof is of, which isn't evaluated" $
            [ "size_t f(const uint8_t *p) { return sizeof(p[10]); }"
            ] `shouldBeShort` []

    describe "pointers declared as copies of parameters" $ do
        let copied start =
                [ "typedef struct Box { int *_Nullable items; uint32_t num_items; } Box;"
                , "void touch(void *_Nonnull obj);"
                , "static int get(void *_Nonnull obj, uint32_t i) {"
                , start
                , "  const Box *b = (const Box *)obj;"
                , "  return b->items[i];"
                , "}"
                , "int f(Box *_Nonnull box, uint32_t i) { if (i >= box->num_items) { return 0; } return get(box, i); }"
                ]
        it "knows what a function is given of places through a parameter, through a copy of it it starts with" $
            copied "" `shouldBeShort` []

        it "doesn't where the copy is made after a call" $
            copied "  touch(obj);" `shouldBeShort` ["index b->items[i]: unknown, 0..4294967294"]

    describe "pointers looked up again" $ do
        let groups =
                [ "typedef struct Peer { int x; uint16_t peer_number; } Peer;"
                , "typedef struct Group { Peer *peers; uint16_t num_peers; } Group;"
                , "typedef struct Groups { Group *chats; uint16_t num_chats; } Groups;"
                , "static Group *get_group(const Groups *g_c, uint32_t n) { if (n >= g_c->num_chats) { return nullptr; } return &g_c->chats[n]; }"
                , "static int peer_index_of(const Group *g, uint16_t peer_number) { for (uint16_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].peer_number == peer_number) { return i; } } return -1; }"
                , "static int get_x(const Groups *g_c, uint32_t n, int peer_index) { const Group *g = get_group(g_c, n); if (g == nullptr) { return -1; } return g->peers[peer_index].x; }"
                ]
        it "takes a pointer a lookup returns as the place it's the address of, in every function looking it up" $
            (groups ++
            [ "int f(const Groups *g_c, uint32_t n, uint16_t peer_number) {"
            , "    const Group *g = get_group(g_c, n);"
            , "    if (g == nullptr) { return -1; }"
            , "    const int peer_index = peer_index_of(g, peer_number);"
            , "    if (peer_index == -1) { return -1; }"
            , "    return get_x(g_c, n, peer_index);"
            , "}"
            ]) `shouldBeShort` []

        it "knows an index a call returns is below a count the call may have changed" $
            [ "typedef struct Peer { int x; uint16_t peer_number; } Peer;"
            , "typedef struct Group { Peer *peers; uint32_t num_peers; } Group;"
            , "typedef struct Groups { Group *chats; uint16_t num_chats; } Groups;"
            , "static Group *get_group_c(const Groups *g_c, uint32_t groupnumber) { if (groupnumber >= g_c->num_chats) { return nullptr; } return &g_c->chats[groupnumber]; }"
            , "static int get_peer_index(const Group *g, uint16_t peer_number) {"
            , "  for (uint32_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].peer_number == peer_number) { return i; } }"
            , "  return -1;"
            , "}"
            , "static int note_active(Groups *g_c, uint32_t groupnumber, uint16_t peer_number) {"
            , "  Group *g = get_group_c(g_c, groupnumber);"
            , "  if (g == nullptr) { return -1; }"
            , "  const int index = get_peer_index(g, peer_number);"
            , "  if (index != -1) { return index; }"
            , "  if (g->num_peers >= INT32_MAX) { return -1; }"
            , "  const uint32_t added = g->num_peers;"
            , "  ++g->num_peers;"
            , "  return added;"
            , "}"
            , "static int get_x(const Groups *g_c, uint32_t groupnumber, int peer_index) {"
            , "  const Group *g = get_group_c(g_c, groupnumber);"
            , "  if (g == nullptr) { return 0; }"
            , "  assert(peer_index >= 0 && (uint32_t)peer_index < g->num_peers);"
            , "  return 0;"
            , "}"
            , "int handle(Groups *g_c, uint32_t groupnumber, uint16_t peer_number, bool known) {"
            , "  const Group *g = get_group_c(g_c, groupnumber);"
            , "  if (g == nullptr) { return 0; }"
            , "  const int index = known ? get_peer_index(g, peer_number) : note_active(g_c, groupnumber, peer_number);"
            , "  if (index == -1) { return 0; }"
            , "  return get_x(g_c, groupnumber, index);"
            , "}"
            ] `shouldBeShort` ["g->peers vs g->num_peers: has 0, up to 2147483647"]

        it "knows an index a call returns is below a count in what it's given that the caller doesn't name" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Peer { uint16_t peer_number; bool nick_updated; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "typedef struct Groups { const Memory *mem; Group *chats; uint16_t num_chats; } Groups;"
            , "static Group *_Nullable get_group_c(const Groups *_Nonnull g_c, uint32_t n) { if (n >= g_c->num_chats || g_c->chats == nullptr) { return nullptr; } return &g_c->chats[n]; }"
            , "static int get_peer_index(const Group *_Nonnull g, uint16_t peer_number) {"
            , "  for (uint32_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].peer_number == peer_number) { return i; } }"
            , "  return -1;"
            , "}"
            , "static int addpeer(Groups *_Nonnull g_c, uint32_t n, uint16_t peer_number) {"
            , "  Group *g = get_group_c(g_c, n);"
            , "  if (g == nullptr) { return -1; }"
            , "  const int peer_index = get_peer_index(g, peer_number);"
            , "  if (peer_index != -1) { return peer_index; }"
            , "  if (g->num_peers >= 1000) { return -1; }"
            , "  Peer *temp = (Peer *)mem_vrealloc(g_c->mem, g->peers, g->num_peers + 1, sizeof(Peer));"
            , "  if (temp == nullptr) { return -1; }"
            , "  g->peers = temp;"
            , "  const uint32_t new_index = g->num_peers;"
            , "  g->peers[new_index].peer_number = peer_number;"
            , "  ++g->num_peers;"
            , "  return new_index;"
            , "}"
            , "static bool setnick(Groups *_Nonnull g_c, uint32_t n, int peer_index) {"
            , "  Group *g = get_group_c(g_c, n);"
            , "  if (g == nullptr) { return false; }"
            , "  g->peers[peer_index].nick_updated = true;"
            , "  return true;"
            , "}"
            , "int join(Groups *_Nonnull g_c, uint32_t n, uint16_t peer_number) {"
            , "  const int peer_index = addpeer(g_c, n, peer_number);"
            , "  if (peer_index == -1) { return -1; }"
            , "  setnick(g_c, n, peer_index);"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows an index a function returns straight from a call is below the count the call changed" $
            [ "typedef struct Memory Memory;"
            , "GNU_ALLOC_SIZE(3, 4) void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size);"
            , "void *mem_vrealloc(const Memory *mem, void *ptr, uint32_t nmemb, uint32_t size) { return realloc(ptr, nmemb * size); }"
            , "typedef struct Item { int x; } Item;"
            , "typedef struct List { const Memory *mem; Item *items; uint32_t num_items; } List;"
            , "static int add(List *_Nonnull l) {"
            , "  if (l->num_items >= 1000) { return -1; }"
            , "  Item *tmp = (Item *)mem_vrealloc(l->mem, l->items, l->num_items + 1, sizeof(Item));"
            , "  if (tmp == nullptr) { return -1; }"
            , "  l->items = tmp;"
            , "  const uint32_t i = l->num_items;"
            , "  ++l->num_items;"
            , "  return i;"
            , "}"
            , "static int add_checked(List *_Nonnull l, int x) { if (x == 0) { return -2; } return add(l); }"
            , "int f(List *_Nonnull l, int x) { const int i = add_checked(l, x); if (i < 0) { return 0; } return l->items[i].x; }"
            ] `shouldBeShort` []

        it "gives a static function how its integer arguments relate where the facts show it" $
            [ "static int at(const uint8_t *_Nonnull data, uint32_t length, uint32_t n) { return data[n]; }"
            , "int g(const uint8_t *_Nonnull data, uint32_t length, uint32_t n, uint32_t m) { if (n < m && m <= length) { return at(data, length, n); } return 0; }"
            ] `shouldBeShort` []

        it "knows what a function made sure of where it returns what isn't nullptr" $
            [ "typedef struct Ev { int *_Nonnull items; uint32_t items_count; uint32_t items_capacity; } Ev;"
            , "static int *_Nullable prepare(Ev *_Nonnull ev, int *_Nonnull p) {"
            , "  if (ev->items_count >= ev->items_capacity) { return nullptr; }"
            , "  return p;"
            , "}"
            , "static void commit(Ev *_Nonnull ev) { ev->items[ev->items_count] = 1; ++ev->items_count; }"
            , "int add(Ev *_Nonnull ev, int *_Nonnull p) {"
            , "  int *reg = prepare(ev, p);"
            , "  if (reg == nullptr) { return 0; }"
            , "  commit(ev);"
            , "  return 1;"
            , "}"
            ] `shouldBeShort` []

        it "knows how a choice of two relates to what each is chosen by" $
            [ "int f(const int items[9], uint32_t n) { if (n > 8) { return 0; } const uint32_t m = n == 0 ? 8 : n * 2; return items[m - n]; }"
            ] `shouldBeShort` []

        it "takes a pointer made the address of a place, and never changed, as that place" $
            [ "typedef struct Node { int x; } Node;"
            , "typedef struct Table { Node to_bootstrap[8]; unsigned int num_to_bootstrap; } Table;"
            , "void add(Table *t, int x) {"
            , "  unsigned int *const num = &t->num_to_bootstrap;"
            , "  if (*num < 8) {"
            , "    t->to_bootstrap[*num].x = x;"
            , "    ++*num;"
            , "  }"
            , "}"
            ] `shouldBeShort` []

        it "doesn't take one looked up at another number as the same" $
            (groups ++
            [ "int f(const Groups *g_c, uint32_t n, uint32_t other, uint16_t peer_number) {"
            , "    const Group *g = get_group(g_c, n);"
            , "    if (g == nullptr) { return -1; }"
            , "    const int peer_index = peer_index_of(g, peer_number);"
            , "    if (peer_index == -1) { return -1; }"
            , "    return get_x(g_c, other, peer_index);"
            , "}"
            ]) `shouldBeShort` ["index g->peers[peer_index]: has 0, 0..65534"]

    describe "what integer fields hold" $ do
        let list =
                [ "typedef struct List { uint32_t count; } List;"
                , "static int find(const List *l, uint32_t x) { for (uint32_t i = 0; i < l->count; ++i) { if (i == x) { return i; } } return -1; }"
                , "static void drop(List *l, int i) { --l->count; }"
                , "void remove_x(List *l, uint32_t x) { if (l->count == 0) { return; } const int i = find(l, x); if (i >= 0) { drop(l, i); } }"
                , "void add(List *l) { if (l->count >= INT32_MAX) { return; } ++l->count; }"
                ]
        it "keeps a count no more than its growth checks let it be, where what takes it down shows it doesn't wrap round" $
            list `shouldBeShort` []

        it "doesn't where something takes it down that may wrap round" $
            (list ++
            [ "void clear_one(List *l) { --l->count; }"
            ]) `shouldBeShort` ["signed i to int, most 4294967294"]

    describe "enums" $ do
        let friends assign =
                [ "typedef enum Status { STATUS_NONE, STATUS_TCP, STATUS_UDP } Status;"
                , "typedef struct Friend { Status last; int online; } Friend;"
                , "typedef void status_cb(uint32_t s);"
                , "int get(const Friend *f) { if (f->online != 1) { return STATUS_NONE; } return f->last; }"
                , "void check(Friend *f, int now, status_cb *cb) {"
                , "    const int ret = get(f);"
                , "    " <> assign
                , "    cb(ret);"
                , "}"
                ]
        it "knows an enum field holds what it's given" $
            friends "if (now < 0 || now > STATUS_UDP) { return; } f->last = (Status)now;" `shouldBeShort` []

        it "reports a number given to one that it may not hold on every platform" $
            friends "f->last = (Status)now;" `shouldBeShort` ["unsigned now to Status, least -2147483648", "signed f->last to int, most 4294967295", "unsigned ret to uint32_t, least -2147483648"]

    describe "named conditions" $ do
        it "knows a call compared in a condition as a variable it's kept in" $
            [ "typedef struct Ev { int x; } Ev;"
            , "typedef struct Evs { Ev *_Nullable events; uint32_t events_count; uint32_t events_capacity; } Evs;"
            , "uint32_t evs_size(const Evs *_Nullable evs) { return evs == nullptr ? 0 : evs->events_count; }"
            , "const Ev *_Nullable evs_get(const Evs *_Nullable evs, uint32_t index) { if (index >= evs_size(evs)) { return nullptr; } return &evs->events[index]; }"
            ] `shouldBeShort` []

        it "knows what a truth value given a comparison says where it's checked" $
            [ "int g(const int *arr) {"
            , "  const int i = arr[0];"
            , "  const bool small = i < 4;"
            , "  const int a[4] = {0};"
            , "  if (small && i >= 0) { return a[i]; }"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` []

        it "knows what a truth value given a comparison of a field says where it's false" $
            [ "typedef struct Fr { uint32_t run_count; } Fr;"
            , "void f(const Fr *o) { const bool is_new = o->run_count <= 5; if (!is_new) { assert(o->run_count >= 6); } }"
            ] `shouldBeShort` []

        it "doesn't take a truth value to say anything where it isn't checked" $
            [ "int g(const int *arr) {"
            , "  const int i = arr[0];"
            , "  const bool small = i < 4;"
            , "  const int a[4] = {0};"
            , "  if (!small && i >= 0) { return a[i]; }"
            , "  return 0;"
            , "}"
            ] `shouldBeShort` ["index a[i]: has 4, 0..2147483647"]

        it "knows an unsigned function's choice given a number it holds" $
            [ "uint32_t min_u32(uint32_t a, uint32_t b) { return a < b ? a : b; }"
            , "typedef struct Fr { uint32_t run_count; } Fr;"
            , "#define MAX_EXP 12"
            , "void f(const Fr *o) { if (o->run_count > 5) { const uint32_t m = min_u32(12, o->run_count - 2); assert(m >= 4); } }"
            , "void g(const Fr *o) { if (o->run_count > 5) { const uint32_t m = min_u32(MAX_EXP, o->run_count - 2); assert(m >= 4); } }"
            ] `shouldBeShort` []

    describe "asserts of functions called through a pointer" $ do
        it "checks the asserts a function starts with where other code may call through the pointer too" $
            [ "typedef int box_cb(const uint8_t *data, size_t size);"
            , "typedef struct Box { box_cb *callback; } Box;"
            , "static int five(const uint8_t *data, size_t size) { assert(size == 5); return 0; }"
            , "void box_init(Box *box) { box->callback = five; }"
            , "int box_run(const Box *box, const uint8_t *data) { return box->callback(data, 7); }"
            ] `shouldBeShort` ["box_cb#1 vs #2: has 1, up to 7", "box_cb asserts 7 == 5"]

    describe "addresses from getaddrinfo" $ do
        let copy len =
                [ "typedef struct Network_Addr { struct sockaddr_storage addr; size_t size; } Network_Addr;"
                , "void addr_copy(const struct addrinfo *info, Network_Addr *naddr) {"
                , "    naddr->size = info->ai_addrlen;"
                , "    memcpy(&naddr->addr, info->ai_addr, " <> len <> ");"
                , "}"
                ]

        it "knows an address has the bytes its length says, and fits the storage for one" $
            copy "info->ai_addrlen" `shouldBeShort` []

        it "reports a copy of one byte more than the address has" $
            copy "info->ai_addrlen + 1" `shouldBeShort` ["memcpy#1 vs #3: has 128, up to 129", "memcpy#2 vs #3: has 0, up to 129"]

        let looked more =
                copy "info->ai_addrlen" ++
                [ "void look(const char *_Nonnull address, Network_Addr *_Nonnull naddr) {"
                , "    struct addrinfo *infos = nullptr;"
                , "    if (getaddrinfo(address, nullptr, nullptr, &infos) != 0) { return; }"
                , "    for (const struct addrinfo *info = infos; info != nullptr; info = info->ai_next) { addr_copy(info, naddr); }"
                , "    freeaddrinfo(infos);"
                , "}"
                ] ++ more
        it "trusts the addresses it finds" $
            looked [] `shouldBeShort` []

        it "doesn't trust an address written as raw bytes" $
            looked [ "void fill(struct addrinfo *_Nonnull info, const uint8_t bytes[_Nonnull 16]) { memcpy(info, bytes, 16); }" ]
                `shouldBeShort` ["memcpy#2 vs #3: unknown, up to 128"]

    describe "structs that end in an array" $ do
        let poll room loop =
                [ "typedef struct Handle_Info { uint64_t handle; uint32_t events; uint32_t status; } Handle_Info;"
                , "typedef struct Poll_Info { int64_t timeout; uint32_t number_of_handles; uint32_t exclusive; Handle_Info handles[1]; } Poll_Info;"
                , "typedef struct Poller { uint32_t watches_count; } Poller;"
                , "uint32_t poller_wait(const Poller *poller) {"
                , "    if (poller->watches_count == 0) { return 0; }"
                , "    const size_t info_size = sizeof(Poll_Info) + " <> room <> " * sizeof(Handle_Info);"
                , "    Poll_Info *info = (Poll_Info *)malloc(info_size);"
                , "    if (info == nullptr) { return 0; }"
                , "    uint32_t count = 0;"
                , "    for (uint32_t i = 0; " <> loop <> "; ++i) {"
                , "        if (info->handles[i].events != 0) { ++count; }"
                , "    }"
                , "    free(info);"
                , "    return count;"
                , "}"
                ]

        it "knows a struct allocated with room for more elements has them in the array it ends in" $
            poll "(poller->watches_count - 1)" "i < poller->watches_count" `shouldBeShort` []

        it "reports a read past the room allocated" $
            poll "(poller->watches_count - 1)" "i <= poller->watches_count" `shouldBeShort` ["index info->handles[i]: has 1, 0..4294967295"]

        it "reports a read where there's room for one element fewer" $
            poll "(poller->watches_count - 2)" "i < poller->watches_count" `shouldBeShort` ["index info->handles[i]: unknown, 0..4294967294", "index info[0]: has 0, 0..0"]

    describe "builds" $ do
        let slotsOf fields = takeWhile (/= "#ifdef _WIN32") decls ++ fields ++ drop 1 (dropWhile (/= "#endif /* _WIN32 */") decls)
            decls =
                [ "typedef struct Slot {"
                , "    uint32_t events;"
                , "} Slot;"
                , "typedef struct Handle {"
                , "    uint64_t handle;"
                , "} Handle;"
                , "typedef struct Table {"
                , "    uint32_t slots_count;"
                , "    uint32_t slots_capacity;"
                , "#ifdef _WIN32"
                , "    Handle *handles;"
                , "#else"
                , "    Slot *slots;"
                , "#endif /* _WIN32 */"
                , "} Table;"
                ]
            reserve stored =
                [ "bool table_reserve(Table *table)"
                , "{"
                , "    if (table->slots_count >= 65536) {"
                , "        return false;"
                , "    }"
                , "    if (table->slots_count < table->slots_capacity) {"
                , "        return true;"
                , "    }"
                , "    const uint32_t new_capacity = table->slots_capacity == 0 ? 8 : table->slots_capacity * 2;"
                , "#ifdef _WIN32"
                , "    Handle *new_handles = (Handle *)calloc(new_capacity, sizeof(Handle));"
                , "    if (new_handles == nullptr) {"
                , "        return false;"
                , "    }"
                , "    table->handles = new_handles;"
                , "#else"
                , "    Slot *new_slots = (Slot *)calloc(new_capacity, sizeof(Slot));"
                , "    if (new_slots == nullptr) {"
                , "        return false;"
                , "    }"
                , stored
                , "#endif /* _WIN32 */"
                , "    table->slots_capacity = new_capacity;"
                , "    return true;"
                , "}"
                ]

        it "checks a function with code for two builds once for each, with the fields that build has" $
            (decls ++ reserve "    table->slots = new_slots;") `shouldBeShort` []

        it "reports the build that doesn't store its array" $
            (decls ++ reserve "    free(new_slots);")
                `shouldBeShort` ["table->slots vs table->slots_capacity: has 0, up to 131070"]

        it "checks the arrays every build has in each" $
            (slotsOf ["    Handle *handles;", "    Slot *slots;"] ++ reserve "    table->slots = new_slots;")
                `shouldBeShort` ["table->slots vs table->slots_capacity: has 0, up to 131070", "table->handles vs table->slots_capacity: has 0, up to 131070"]

    describe "the C library" $ do
        let sorted =
                [ "static int cmp_keys(const void *_Nonnull a, const void *_Nonnull b) { return memcmp((const uint8_t *)a, (const uint8_t *)b, 32); }"
                , "void sort_keys(uint8_t keys[_Nonnull 128]) { qsort(keys, 4, 32, cmp_keys); }"
                ]
        it "knows qsort gives its comparator elements of the size it's given" $
            sorted `shouldBeShort` []

        it "checks that the array has all the bytes that qsort sorts" $
            [ "typedef struct Pair { uint32_t a; uint32_t b; } Pair;"
            , "static int cmp(const void *_Nonnull a, const void *_Nonnull b) { return 0; }"
            , "void good(void) { uint8_t b[16] = {0}; Pair p[4] = {{0}}; qsort(b, 4, 4, cmp); qsort(p, 4, sizeof(Pair), cmp); }"
            , "void many(void) { uint8_t b[16] = {0}; qsort(b, 5, 4, cmp); }"
            , "void big(void) { Pair p[4] = {{0}}; qsort(p, 5, sizeof(Pair), cmp); }"
            ] `shouldBeShort` ["qsort#1 vs #2: has 16, up to 20", "qsort#1 vs #2: has 4, up to 5"]

        it "knows the sizes that libsodium's functions need" $
            [ "void good(const uint8_t *_Nonnull data, uint16_t length) { uint8_t h[32] = {0}; crypto_hash_sha256(h, data, length); sodium_memzero(h, sizeof(h)); }"
            , "void small(const uint8_t *_Nonnull data, uint16_t length) { uint8_t h[31] = {0}; crypto_hash_sha256(h, data, length); }"
            , "void over(void) { uint8_t b[16] = {0}; sodium_memzero(b, 17); }"
            , "void sign(const uint8_t sk[_Nonnull 32], const uint8_t *_Nonnull data, uint16_t length) { uint8_t s[64] = {0}; crypto_sign_detached(s, nullptr, data, length, sk); }"
            ] `shouldBeShort` ["crypto_hash_sha256#1 needs 32, has 31", "sodium_memzero#1 vs #2: has 16, up to 17", "crypto_sign_detached#5 needs 64, has 32"]

        it "doesn't know that of a comparator called itself" $
            (sorted ++
            [ "int same(const uint8_t a[_Nonnull 4], const uint8_t b[_Nonnull 4]) { return cmp_keys(a, b); }"
            ]) `shouldBeShort` ["memcmp#1 vs #3: has 1, up to 32", "memcmp#2 vs #3: has 1, up to 32"]

        it "knows a character found in a string has the terminator after it" $
            [ "const char *base(const char *file) {"
            , "  const char *filename = strrchr(file, '/');"
            , "  if (filename != nullptr) { file = &filename[1]; }"
            , "  const char *w = strrchr(file, '\\\\');"
            , "  return w != nullptr ? w + 1 : file;"
            , "}"
            ] `shouldBeShort` []

        it "knows a string has its characters and the terminator" $
            [ "#define MAGIC \"toxEsave\""
            , "bool f(const uint8_t data[9]) { return memcmp(data, MAGIC, 9) == 0; }"
            , "bool g(const uint8_t data[2]) { return memcmp(data, \"a\\n\", 2) == 0; }"
            , "#define MAGIC_BYTES ((const uint8_t *)\"toxEsave\")"
            , "bool h(const uint8_t data[9]) { return memcmp(data, MAGIC_BYTES, 9) == 0; }"
            ] `shouldBeShort` []

        it "reports a length past a string's terminator" $
            [ "#define MAGIC \"toxEsave\""
            , "bool f(const uint8_t data[10]) { return memcmp(data, MAGIC, 10) == 0; }"
            ] `shouldBeShort` ["memcmp#2 vs #3: has 9, up to 10"]

        it "doesn't take the terminator found in a string to have more after it" $
            [ "const char *end(const char *file) { const char *z = strchr(file, 0); if (z != nullptr) { return &z[2]; } return file; }"
            ] `shouldBeShort` ["index z[2]: has 1, 2..2"]

    describe "floating-point values" $ do
        let atMost7 value =
                [ "uint8_t f(uint32_t n, bool half) {"
                , "    const uint8_t b[7] = {0};"
                , "    if (n > 7) { return 0; }"
                , "    const uint32_t i = " <> value <> ";"
                , "    return b[i];"
                , "}"
                ]
            anyIndex = ["index b[i]: has 7, 0..4294967295"]
        it "aren't divided like integers" $ do
            atMost7 "(double)n / 2 * 2" `shouldBeShort` anyIndex
            atMost7 "(float)n / 2 * 2" `shouldBeShort` anyIndex
            atMost7 "n / (double)2 * 2" `shouldBeShort` anyIndex
            atMost7 "(half ? (double)n / 2 : 0) * 2" `shouldBeShort` anyIndex

        it "aren't divided like integers where they have another type name" $
            ("typedef double Real;" : atMost7 "(Real)n / 2 * 2") `shouldBeShort` anyIndex

        it "aren't rounded before they're compared" $
            [ "uint8_t f(uint32_t n) {"
            , "    const uint8_t b[1] = {0};"
            , "    if (n > 7) { return 0; }"
            , "    if ((double)n / 2 > 3) { return b[1]; }"
            , "    return 0;"
            , "}"
            ] `shouldBeShort` ["index b[1]: has 1, 1..1"]

        it "aren't divided like integers in a constant" $
            ("#define TWICE_HALF ((double)7 / 2 * 2)" : atMost7 "TWICE_HALF") `shouldBeShort` anyIndex

        it "are only checked where the integer they're converted to is used" $ do
            [ "uint32_t f(double x) { return (uint32_t)x; }" ] `shouldBeShort` []
            atMost7 "(uint32_t)((double)n / 2) % 7" `shouldBeShort` []

    describe "a cast in the size of an array" $ do
        let sized size = [ "typedef struct Buf { uint8_t b[" <> size <> "]; } Buf;", "uint8_t f(const Buf *_Nonnull s) { return s->b[5]; }" ]
        it "cuts off the high bits" $
            sized "(uint8_t)257" `shouldBeShort` ["index s->b[5]: has 1, 5..5"]

        it "keeps a size that fits" $
            sized "(uint8_t)6" `shouldBeShort` []

    describe "signed and unsigned conversions" $ do
        let minMax =
                [ "int32_t max_s32(int32_t a, int32_t b) { return a > b ? a : b; }"
                , "int32_t min_s32(int32_t a, int32_t b) { return a < b ? a : b; }"
                , "int get(void);"
                ]
        it "knows the most of 0 and a number isn't negative" $
            (minMax ++
            [ "uint16_t f(void) { const int count = get(); return (uint16_t)max_s32(0, min_s32(count, UINT16_MAX)); }"
            ]) `shouldBeShort` []

        it "knows past a switch it's none of the cases" $
            [ "int get(void);"
            , "static int sized(void) { const int r = get(); if (r < -2) { return -1; } return r; }"
            , "size_t f(void) {"
            , "  const int ret = sized();"
            , "  switch (ret) {"
            , "    case -1: { return SIZE_MAX; }"
            , "    case -2: { return SIZE_MAX; }"
            , "  }"
            , "  return ret;"
            , "}"
            ] `shouldBeShort` []

        it "checks a case with several labels for each of them" $ do
            let code labels =
                    [ "uint8_t f(uint32_t n) {"
                    , "  const uint8_t b[8] = {0};"
                    , "  switch (n) {"
                    , "    case 1: { return 0; }"
                    ] ++ labels ++
                    [ "    { return b[n]; }"
                    , "  }"
                    , "  return 0;"
                    , "}"
                    ]
            code ["case 2:", "case 3:"] `shouldBeShort` []
            code ["case 100:", "case 2:"] `shouldBeShort` ["index b[n]: has 8, 2..100"]
            code ["case 2:", "case 100:", "case 3:"] `shouldBeShort` ["index b[n]: has 8, 2..100"]
            code ["case 2:", "default:"] `shouldBeShort` ["index b[n]: has 8, 0..4294967295"]
            code ["default:", "case 2:"] `shouldBeShort` ["index b[n]: has 8, 0..4294967295"]

        it "knows in a case it's that case's number, but not when it's fallen into" $
            [ "int get(void);"
            , "int f(void) {"
            , "  const int arr[3] = {0};"
            , "  const int i = get();"
            , "  int s = 0;"
            , "  switch (i) {"
            , "    case 3: { s = arr[i]; break; }"
            , "    case 1: { s = 1; }"
            , "    case 2: { s += arr[i]; break; }"
            , "  }"
            , "  return s;"
            , "}"
            ] `shouldBeShort` ["index arr[i]: has 3, 3..3"]

        it "reports the least of 0 and a number, which may be negative" $
            (minMax ++
            [ "uint16_t f(void) { const int count = get(); return (uint16_t)min_s32(0, count); }"
            ]) `shouldBeShort` ["unsigned min_s32(0, count) to uint16_t, least -2147483648"]

        it "reports a number that may be negative cast to an unsigned type" $
            [ "uint32_t f(int i) { return (uint32_t)i; }"
            ] `shouldBeShort` ["unsigned i to uint32_t, least -2147483648"]

        it "accepts one checked not to be" $
            [ "uint32_t f(int i) { if (i < 0) { return 0; } return (uint32_t)i; }"
            ] `shouldBeShort` []

        it "accepts one checked on the left of &&" $
            [ "bool f(int i, uint32_t n) { return i >= 0 && (uint32_t)i < n; }"
            ] `shouldBeShort` []

        it "reports a negative constant made unsigned" $
            [ "uint16_t f(void) { return (uint16_t) -1; }"
            ] `shouldBeShort` ["unsigned -1 to uint16_t, least -1"]

        it "accepts unsigned numbers and constants that aren't negative" $
            [ "uint32_t f(uint16_t n) { return (uint32_t)n + (uint32_t)5; }"
            ] `shouldBeShort` []

        it "reports one returned from a function with an unsigned result" $
            [ "uint16_t f(void) { return -1; }"
            ] `shouldBeShort` ["unsigned -1 to uint16_t, least -1"]

        it "reports one given for an unsigned parameter" $
            [ "void use(uint32_t n);"
            , "void f(int i) { use(i); }"
            ] `shouldBeShort` ["unsigned i to uint32_t, least -2147483648"]

        it "reports one assigned to an unsigned variable" $
            [ "uint32_t f(int i) { uint32_t n = i; n = i; return n; }"
            ] `shouldBeShort` ["unsigned i to uint32_t, least -2147483648", "unsigned i to uint32_t, least -2147483648"]

        it "accepts ones that can't be negative" $
            [ "void use(uint32_t n);"
            , "uint16_t f(int i) { if (i < 0) { return 0; } use(i); uint32_t n = i; return 1; }"
            ] `shouldBeShort` []

        it "reports converting a value that may overflow a signed type" $
            [ "int32_t f(uint32_t n) { return (int32_t)n; }"
            ] `shouldBeShort` ["signed n to int32_t, most 4294967295"]

        it "accepts one checked to be small enough" $
            [ "int f(uint32_t n) { if (n > 1000) { return -1; } return n; }"
            ] `shouldBeShort` []

        it "accepts unsigned numbers of fewer bits than the signed type" $
            [ "int f(uint16_t n) { return n; }"
            ] `shouldBeShort` []

        it "reports a loop index given for a signed parameter where the count may be too big" $
            [ "void use(int i);"
            , "void f(uint32_t count) { for (uint32_t i = 0; i < count; ++i) { use(i); } }"
            ] `shouldBeShort` ["signed i to int, most 4294967294"]

        it "knows what a function returning a check has made sure of" $
            [ "void use(uint32_t n);"
            , "static bool valid(int i, uint32_t n) { return i >= 0 && (uint32_t)i < n; }"
            , "void f(int i, uint32_t n) { if (!valid(i, n)) { return; } use(i); }"
            , "void g(int i, uint32_t n) { if (valid(i, n)) { return; } use(i); }"
            ] `shouldBeShort` ["unsigned i to uint32_t, least -2147483648"]

        let key most =
                [ "int f(uint32_t i) {"
                , "  if (i > " <> most <> ") { return 0; }"
                , "  const uint32_t key = ((uint32_t)1 << 24) | i;"
                , "  const int a[4] = {0};"
                , "  return a[key & 16777215] + a[(key >> 24) + 2];"
                , "}"
                ]
        it "tracks a helper that asserts on its parameters and returns them combined with bitwise OR" $
            [ "static uint32_t pack(uint8_t type, uint32_t index) { assert(index <= 255); return ((uint32_t)type << 24) | index; }"
            , "int f(uint32_t i) { if (i >= 4) { return 0; } const int a[4] = {0}; return a[pack(1, i) & 16777215]; }"
            , "uint32_t g(uint32_t i) { if (i > 255) { return 0; } return pack(2, i); }"
            ] `shouldBeShort` []

        it "knows what such a function returns given numbers of other types, as they're converted" $
            [ "static uint32_t pack(uint8_t type, uint32_t index) { assert(index <= 255); return ((uint32_t)type << 24) | index; }"
            , "int f(uint16_t i) { if (i >= 4) { return 0; } const int a[4] = {0}; return a[pack(1, i) & 16777215]; }"
            , "uint32_t g(uint32_t i) { if (i > 255) { return 0; } return pack(2, i); }"
            ] `shouldBeShort` []

        it "knows what such a function returns where it has a comment" $
            [ "/** Puts a type above an index. */"
            , "static uint32_t pack(uint8_t type, uint32_t index) { assert(index <= 255); return ((uint32_t)type << 24) | index; }"
            , "int f(uint32_t i) { if (i >= 4) { return 0; } const int a[4] = {0}; return a[pack(1, i) & 16777215]; }"
            , "uint32_t g(uint32_t i) { if (i > 255) { return 0; } return pack(2, i); }"
            ] `shouldBeShort` []

        it "knows a number put below high bits, and the low bits taken back" $
            key "3" `shouldBeShort` []

        it "reports a number put below high bits that's too big once taken back" $
            key "4" `shouldBeShort` ["index a[key & 16777215]: has 4, 0..4"]

        let unpacked most =
                [ "int f(uint32_t n, uint32_t i) {"
                , "  if (n == 0 || n > 64 || i > " <> most <> ") { return 0; }"
                , "  int a[n];"
                , "  const uint32_t key = ((uint32_t)1 << 24) | i;"
                , "  a[key & 16777215] = 1;"
                , "  return a[0];"
                , "}"
                ]
        it "knows the number taken back from below high bits is the one put there" $
            unpacked "n - 1" `shouldBeShort` []

        it "reports the number taken back from below high bits where it may be too big" $
            unpacked "n" `shouldBeShort` ["index a[key & 16777215]: has 1, 0..64"]

        it "knows what dividing or combining the bits of numbers that aren't negative can't be negative" $
            [ "uint8_t quotient(uint16_t index) { const uint8_t i = index / 8; return i; }"
            , "uint8_t either(uint8_t a, uint8_t b) { const uint8_t d = a ^ b; return d; }"
            , "uint16_t both(uint8_t hi, uint8_t lo) { return ((uint16_t)hi << 8) | lo; }"
            , "uint8_t common(uint8_t a, uint8_t b) { const uint8_t d = a & b; return d; }"
            ] `shouldBeShort` []

        it "knows what combining the bits of constants makes" $
            [ "typedef enum Flag { FLAG_A = 0x10, FLAG_B = 0x20 } Flag;"
            , "uint32_t literals(void) { const uint32_t e = 0x10 | 0x20; return e; }"
            , "uint16_t flags(void) { const uint16_t e = FLAG_A | FLAG_B | (FLAG_A & 0x30) | (FLAG_B ^ 0x1); return e; }"
            ] `shouldBeShort` []

        it "accepts a difference cast back to the unsigned type both sides have" $
            [ "typedef struct Queue { uint16_t bottom; uint16_t top; } Queue;"
            , "bool behind(const Queue *q, uint16_t num) { return (uint16_t)(num - q->bottom) < (uint16_t)(q->top - q->bottom); }"
            , "#define WINDOW 256"
            , "uint16_t start(uint16_t num) { return (uint16_t)(num - (WINDOW - 1)); }"
            ] `shouldBeShort` []

        it "still reports a constant the type can't hold" $
            [ "uint16_t start(uint16_t num) { return (uint16_t)(num - 70000); }"
            ] `shouldBeShort` ["unsigned (num - 70000) to uint16_t, least -70000"]

        it "still reports one with a side of another type, or done implicitly" $
            [ "uint16_t f(uint16_t a, int b) { return (uint16_t)(a - b); }"
            , "uint16_t g(uint16_t a, uint16_t b) { const uint16_t d = a - b; return d; }"
            ] `shouldBeShort` ["unsigned (a - b) to uint16_t, least -2147483647", "overflow -2147483647..2147549183", "unsigned a - b to uint16_t, least -65535"]

        it "knows a length made narrower is no more than it was" $
            [ "static void copy16(const uint8_t *_Nonnull buffer, uint16_t buflen, uint8_t *_Nonnull out) { memcpy(out, buffer, buflen); }"
            , "void send_all(const uint8_t *_Nonnull buf, size_t length, uint8_t out[_Nonnull 70000]) { copy16(buf, length, out); }"
            , "uint16_t narrow(const uint8_t *data, uint32_t length) { const uint16_t n = (uint16_t)length; for (uint16_t i = 0; i < n; ++i) { if (data[i] == 0) { return i; } } return n; }"
            ] `shouldBeShort` []

        it "knows each side of a choice under its condition" $
            [ "uint16_t previous(uint16_t s) { const uint16_t t = s > 0 ? s - 1 : 99; return t; }"
            ] `shouldBeShort` []

        it "still reports a ternary branch that may be negative" $
            [ "uint16_t previous(uint16_t s) { const uint16_t t = s < 5 ? s - 1 : 99; return t; }"
            ] `shouldBeShort` ["unsigned s < 5 ? s - 1 : 99 to uint16_t, least -1"]

        it "still reports signed division that may be negative when converted to unsigned" $
            [ "uint32_t quotient(int index) { const uint32_t i = index / 8; return i; }"
            ] `shouldBeShort` ["unsigned index / 8 to uint32_t, least -268435456"]

        it "works out a quotient whose divisor's range is empty" $
            rangeArith C.BopDiv (Range (Just 0) (Just 10)) (Range (Just 2) (Just 0)) `shouldBe` unknownRange

    describe "what's known" $ do
        it "keeps what a variable in a sum twice over says of the others once it's forgotten" $ do
            -- 2 * q <= x and y <= q imply 2 * y <= x even after forgetting q.
            let facts = addIneq (Lin (Map.fromList [("x", 1), ("q", -2)]) 0)
                    (addIneq (Lin (Map.fromList [("q", 1), ("y", -1)]) 0) (setRange "q" (Range (Just 0) Nothing) noFacts))
            lowerLin (forgetInt "q" facts) (Lin (Map.fromList [("x", 1), ("y", -2)]) 0) `shouldBe` Just 0

        it "works bounds out again when a variable has another one value" $ do
            -- x + y >= 5 gives y >= 3 when x = 2, and relaxes to y >= 1 when x = 4.
            let facts = addIneq (Lin (Map.fromList [("x", 1), ("y", 1)]) (-5))
                    (setRange "x" (Range (Just 2) (Just 2)) (setRange "y" (Range (Just 0) Nothing) noFacts))
            lowerLin facts (linVar "y") `shouldBe` Just 3
            lowerLin (setRange "x" (Range (Just 4) (Just 4)) facts) (linVar "y") `shouldBe` Just 1
            lowerLin (setRange "y" (Range (Just 1) Nothing) facts) (linVar "y") `shouldBe` Just 3

        it "does not drop an unbounded variable when another inequality cancels it through fDefs" $ do
            -- s = u + w, a - u >= 0, s - u + z >= 0, w in [0, 0], z in [0, 10].
            -- a = u = s = -1000, w = z = 0 satisfies all constraints with a + z = -1000,
            -- so a + z has no lower bound.
            let facts = addIneq (Lin (Map.fromList [("s", 1), ("u", -1), ("z", 1)]) 0)
                    (addIneq (Lin (Map.fromList [("a", 1), ("u", -1)]) 0)
                        (setIntLin "s" (Lin (Map.fromList [("u", 1), ("w", 1)]) 0)
                            (setRange "w" (Range (Just 0) (Just 0))
                                (setRange "z" (Range (Just 0) (Just 10)) noFacts))))
            lowerLin facts (Lin (Map.fromList [("a", 1), ("z", 1)]) 0) `shouldBe` Nothing

        it "does not drop an unbounded variable when another inequality cancels it through fLinear" $ do
            -- s = u + 0, a - u >= 0, s - u + z >= 0, z in [0, 10].
            -- a = u = s = -1000, z = 0 satisfies all constraints with a + z = -1000.
            let facts = addIneq (Lin (Map.fromList [("s", 1), ("u", -1), ("z", 1)]) 0)
                    (addIneq (Lin (Map.fromList [("a", 1), ("u", -1)]) 0)
                        (setLinear "s" (Just ("u", 0))
                            (setRange "z" (Range (Just 0) (Just 10)) noFacts)))
            lowerLin facts (Lin (Map.fromList [("a", 1), ("z", 1)]) 0) `shouldBe` Nothing

    describe "annotated parameter wrappers" $ do
        let placeCode =
                [ "typedef struct Item { uint8_t *data; uint32_t data_length; } Item;"
                , "typedef struct Box { Item items[4]; } Box;"
                , "static Item *slot(Box *a, Box *b) { return &b->items[0]; }"
                ]

        it "reports OOB on a returned place when an earlier parameter uses NonNullParam" $
            sizeErrorsOn (wrapParamAt "slot" 0 C.NonNullParam)
                (placeCode ++
                [ "uint8_t bad(Box *a, Box *b) { if (a->items[0].data_length < 100) { return 0; } Item *it = slot(a, b); return it->data[50]; }"
                ]) >>= (`shouldMatchList` ["index it->data[50]: has 0, 50..50"])

        it "tracks a returned place when an earlier parameter uses NullableParam" $
            sizeErrorsOn (wrapParamAt "slot" 0 C.NullableParam)
                (placeCode ++
                [ "uint8_t ok(Box *a, Box *b) { if (b->items[0].data_length < 100) { return 0; } Item *it = slot(a, b); return it->data[50]; }"
                ]) >>= (`shouldMatchList` [])

        it "does not treat a nullable array of nonnull elements as a nonnull parameter" $
            [ "static void callee(int *_Nonnull arr[], uint32_t flag) { if (arr == nullptr) { assert(flag == 0); } }"
            , "void bad(int *_Nonnull arr[]) { callee(arr, 5); }"
            ] `shouldBeShort` ["callee asserts 5 == 0"]

        it "treats a nonnull array parameter and a nonnull owner parameter as nonnull" $
            [ "static void callee(const uint8_t *p, uint32_t flag) { if (p == nullptr) { assert(flag == 0); } }"
            , "void ok_array(const uint8_t arr[_Nonnull 4]) { callee(arr, 5); }"
            , "void ok_owner(uint8_t *_Nonnull owner p) { callee(p, 5); }"
            ] `shouldBeShort` []

        it "checks snprintf and memchr buffer sizes" $
            [ "int bad_snprintf(char buf[_Nonnull 8]) { return snprintf(buf, 16, \"hi\"); }"
            , "int ok_snprintf(char buf[_Nonnull 8]) { return snprintf(buf, 8, \"hi\"); }"
            , "int ok_snprintf_null(void) { return snprintf(nullptr, 0, \"hi\"); }"
            , "const void *bad_memchr(const uint8_t buf[_Nonnull 4]) { return memchr(buf, 0, 8); }"
            , "const void *ok_memchr(const uint8_t buf[_Nonnull 4]) { return memchr(buf, 0, 4); }"
            ] `shouldBeShort`
            [ "snprintf#1 vs #2: has 8, up to 16"
            , "memchr#1 vs #3: has 4, up to 8"
            ]

        it "does not treat realloc as a fresh single-struct object for madeFields lower bounds" $
            [ "typedef struct Box { uint32_t n; } Box;"
            , "typedef struct Good { uint32_t n; } Good;"
            , "static void need_pos(uint32_t x) { assert(x >= 1); }"
            , "Box *bad_make(Box *old) { Box *b = (Box *)realloc(old, sizeof(Box)); if (b == nullptr) { return nullptr; } b->n = 1; return b; }"
            , "Good *ok_make(void) { Good *g = (Good *)calloc(1, sizeof(Good)); if (g == nullptr) { return nullptr; } g->n = 1; return g; }"
            , "void use(const Box *b, const Good *g) { need_pos(b->n); need_pos(g->n); }"
            ] `shouldBeShort` ["need_pos asserts b->n >= 1"]

    describe "places that a call changes itself" $ do
        let faults code = filesSizeErrorsIn (ClosedExcept (Set.fromList [ "f", "f_set" ])) [("test.c", code)]
        it "keeps the bound of an argument that stays the same" $ do
            let code result =
                    [ "typedef struct Head { uint32_t size; uint8_t kind; } Head;"
                    , "typedef struct Sock { uint8_t *_Nullable in; uint32_t in_size; } Sock;"
                    , "static uint32_t take(Sock *_Nonnull s, void *_Nonnull data, size_t size) { const uint32_t taken = size < s->in_size ? (uint32_t)size : s->in_size; if (taken == 0 || s->in == nullptr) { return 0; } memcpy(data, s->in, taken); return taken; }"
                    , "static uint32_t receive(Sock *_Nonnull s, uint8_t *_Nonnull buf, size_t len) { Head head; if (take(s, &head, sizeof(head)) != sizeof(head)) { return 0; } return take(s, buf, len < head.size ? len : head.size); }"
                    , "uint8_t f(Sock *_Nonnull s) { uint8_t b[16] = {0}; const uint32_t n = receive(s, b, 16); " <> result <> " }"
                    ]
                about found = filter (T.isInfixOf "index b[") found
            (about <$> faults (code "return n == 0 ? 0 : b[n - 1];")) >>= (`shouldBe` [])
            (length . about <$> faults (code "return b[n];")) >>= (`shouldBe` 1)

        it "doesn't use what a call tested of an argument once the call has changed its place" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static bool next(Box *_Nonnull b, uint32_t n) { if (n >= 8) { return false; } ++b->n; return true; }"
                , "uint8_t f(Box *_Nonnull b) { if (!next(b, b->n)) { return 0; } return b->a[b->n]; }"
                ] >>= (`shouldMatchList` ["index b->a[b->n]: has 8, 1..8"])

        it "uses it where the call changes something else" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static bool next(Box *_Nonnull b, uint32_t n) { if (n >= 8) { return false; } ++b->m; return true; }"
                , "uint8_t f(Box *_Nonnull b) { if (!next(b, b->n)) { return 0; } return b->a[b->n]; }"
                ] >>= (`shouldMatchList` [])

        it "doesn't use it for a local variable the call is also given the address of" $
            faults
                [ "static bool test(uint32_t n, uint32_t *_Nonnull out) { if (n >= 8) { return false; } *out = 100; return true; }"
                , "uint8_t f(uint32_t n) { uint8_t a[8] = {0}; if (!test(n, &n)) { return 0; } return a[n]; }"
                ] >>= (`shouldMatchList` ["index a[n]: has 8, 100..100"])

        it "doesn't bound a result by the changed place of an argument" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static uint32_t half(Box *_Nonnull b, uint32_t n) { b->n = 3; return n / 2; }"
                , "uint8_t f(Box *_Nonnull b) { const uint32_t i = half(b, b->n); return b->a[i]; }"
                ] >>= (`shouldMatchList` ["index b->a[i]: has 8, 0..2147483647"])

        it "bounds a result by the place of an argument that stays the same" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static uint32_t less(Box *_Nonnull b, uint32_t n) { b->m = 3; if (n < 2) { return 0; } return n - 1; }"
                , "uint8_t f(Box *_Nonnull b) { if (b->n > 8) { return 0; } const uint32_t i = less(b, b->n); return b->a[i]; }"
                ] >>= (`shouldMatchList` [])

        it "doesn't put a remainder below the changed place of an argument" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static uint32_t pick(Box *_Nonnull b, uint32_t x, uint32_t n) { b->n = 3; return n == 0 ? 0 : x % n; }"
                , "uint8_t f(Box *_Nonnull b, uint32_t x) { const uint32_t i = pick(b, x, b->n); return b->a[i]; }"
                ] >>= (`shouldMatchList` ["index b->a[i]: has 8, 0..4294967295"])

        it "doesn't put an index that was found below the changed place of an argument" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static uint32_t find(Box *_Nonnull b, uint32_t x, uint32_t n) { b->n = 3; if (x >= n) { return UINT32_MAX; } return x; }"
                , "uint8_t f(Box *_Nonnull b, uint32_t x) { const uint32_t i = find(b, x, b->n); if (i == UINT32_MAX) { return 0; } return b->a[i]; }"
                ] >>= (`shouldMatchList` ["index b->a[i]: has 8, 0..4294967294"])

        it "doesn't keep a sum over an argument whose variable the call changes" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static void clamp(Box *_Nonnull b, uint32_t k, uint32_t *_Nonnull out) { if (b->n > k) { b->n = k; } *out = 7; }"
                , "uint8_t f(Box *_Nonnull b, uint32_t k) { clamp(b, k, &k); return b->a[b->n]; }"
                ] >>= (`shouldMatchList` ["index b->a[b->n]: has 8, 0..4294967295"])

        it "doesn't bound a tested result by an argument that changed before or in the test" $
            faults
                [ "static int32_t half(uint32_t n) { if (n > 1000) { return -1; } return (int32_t)(n / 2); }"
                , "static bool set(uint32_t *_Nonnull p) { *p = 3; return true; }"
                , "static int32_t later(uint32_t n, uint32_t m) { const int32_t i = half(n); n = m; return i; }"
                , "uint8_t f(uint32_t n) { uint8_t a[8] = {0}; const int32_t i = half(n); if (i >= 0 && set(&n)) { return a[i]; } return 0; }"
                , "uint8_t f_set(uint32_t n) { uint8_t b[8] = {0}; const int32_t i = later(n, 3); if (i < 0) { return 0; } return b[i]; }"
                ] >>= (`shouldMatchList` ["index a[i]: has 8, 0..500", "index b[i]: has 8, 0..500"])

        it "doesn't bound what a call stores by an argument it also changes" $
            faults
                [ "static void put(uint32_t *_Nonnull to, uint32_t *_Nonnull out, uint32_t k) { *to = k; *out = 3; }"
                , "uint8_t f(uint32_t n) { uint8_t a[8] = {0}; uint32_t m = 0; put(&m, &n, n); return a[m]; }"
                ] >>= (`shouldMatchList` ["index a[m]: has 8, 0..4294967295"])

        it "doesn't use what a call leaves in an object for the one its argument points to afterwards" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static void clear(Box *_Nonnull b, Box *_Nonnull *_Nonnull out, Box *_Nonnull other) { b->n = 0; *out = other; }"
                , "uint8_t f(Box *_Nonnull b, Box *_Nonnull other) { clear(b, &b, other); return b->a[b->n]; }"
                ] >>= (`shouldMatchList` ["index b->a[b->n]: has 8, 0..4294967295"])

        it "forgets the old pointer when a call that keeps it on failure succeeds" $
            faults
                [ "static bool make(uint8_t *_Nullable *_Nonnull out, uint8_t *_Nonnull s, uint32_t n) { if (n > 8) { return false; } *out = s; return true; }"
                , "uint8_t f(uint32_t n) { uint8_t a[8] = {0}; uint8_t s[2] = {0}; uint8_t *p = a; if (make(&p, s, n)) { return p == nullptr ? 0 : p[7]; } return p[7]; }"
                ] >>= (`shouldMatchList` ["index p[7]: unknown, 7..7"])

        it "counts every way out of a function that isn't under the null test" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static void clear(Box *_Nullable b, bool keep) { if (b == nullptr) { return; } if (keep) { return; } b->n = 0; }"
                , "uint8_t f(Box *_Nonnull b, bool keep) { clear(b, keep); return b->a[b->n]; }"
                ] >>= (`shouldMatchList` ["index b->a[b->n]: has 8, 0..4294967295"])

        it "leaves out the ways out under the null test" $
            faults
                [ "typedef struct Box { uint32_t n; uint32_t m; uint8_t a[8]; } Box;"
                , "void f_set(Box *_Nonnull b, uint32_t n, uint32_t m) { b->n = n; b->m = m; }"
                , "static void clear(Box *_Nullable b, bool set) { if (b == nullptr) { return; } if (set) { b->n = 1; return; } b->n = 0; }"
                , "uint8_t f(Box *_Nonnull b, bool set) { clear(b, set); return b->a[b->n]; }"
                ] >>= (`shouldMatchList` [])

        it "doesn't keep arrays apart where a copy through pointers may go between them" $
            faults
                [ "typedef struct Item { uint32_t n; } Item;"
                , "typedef struct Shop { Item sold[4]; Item kept[4]; uint8_t a[8]; } Shop;"
                , "void f_set(Shop *_Nonnull s, uint32_t i) { if (i < 4) { s->sold[i].n = 3; s->kept[i].n = 200; } }"
                , "static void copy(Item *_Nonnull to, const Item *_Nonnull from) { *to = *from; }"
                , "uint8_t f(Shop *_Nonnull s) { copy(&s->sold[1], &s->kept[1]); return s->a[s->sold[1].n]; }"
                ] >>= (`shouldMatchList` ["index s->a[s->sold[1].n]: has 8, 0..200"])

        it "keeps arrays apart without such a copy" $
            faults
                [ "typedef struct Item { uint32_t n; } Item;"
                , "typedef struct Shop { Item sold[4]; Item kept[4]; uint8_t a[8]; } Shop;"
                , "void f_set(Shop *_Nonnull s, uint32_t i) { if (i < 4) { s->sold[i].n = 3; s->kept[i].n = 200; } }"
                , "uint8_t f(Shop *_Nonnull s) { s->sold[1] = s->sold[2]; return s->a[s->sold[1].n]; }"
                ] >>= (`shouldMatchList` [])

    describe "additional regression tests" $ do
        it "does not pair callback and value across a reassigned local object variable" $ do
            errs <- filesSizeErrorsIn (ClosedExcept (Set.fromList ["entry"]))
                [ ("test.c",
                    [ "typedef struct Box { int arr[4]; } Box;"
                    , "typedef void handler_cb(Box *b, uint32_t k);"
                    , "typedef struct Watch { handler_cb *cb; uint32_t key; } Watch;"
                    , "static void on_run(Box *b, uint32_t k) { b->arr[k] = 1; }"
                    , "static void noop(Box *b, uint32_t k) { return; }"
                    , "static void reg(Watch *w1, Watch *w2, handler_cb *h, uint32_t k) {"
                    , "    Watch *w = w1;"
                    , "    w->cb = h;"
                    , "    w = w2;"
                    , "    w->key = k;"
                    , "}"
                    , "void entry(Box *b, Watch *w1, Watch *w2) {"
                    , "    reg(w1, w2, on_run, 1);"
                    , "    reg(w2, w1, noop, 10);"
                    , "    if (w1->cb != nullptr) { w1->cb(b, w1->key); }"
                    , "}"
                    ])
                ]
            errs `shouldSatisfy` any ("index b->arr[k]" `T.isPrefixOf`)

        it "excludes callback structs written by whole-struct assignment or addressed via enclosing struct" $ do
            nodes <- mustParseNodes
                [ "typedef void handler_cb(void);"
                , "typedef struct Watch { handler_cb *cb; } Watch;"
                , "typedef struct Outer { Watch inner; } Outer;"
                , "typedef struct Good { handler_cb *cb; } Good;"
                , "void copy_outer(Outer *a, const Outer *b) { *a = *b; }"
                , "void set_good(Good *g, handler_cb *h) { g->cb = h; }"
                ]
            let env = collectEnv nodes
                reg = registeredIn env Set.empty nodes
            Map.member "Watch" (rdStructs reg) `shouldBe` False
            Map.member "Good" (rdStructs reg) `shouldBe` True

        it "handles hex literals with U suffix and side-effecting bases in growingFields" $ do
            nodes <- mustParseNodes
                [ "typedef struct St { uint32_t ok; uint32_t bad; } St;"
                , "St *next_st(void);"
                , "void bump(St *s) { s->ok += 0x10U; next_st()->bad = next_st()->bad + 1; }"
                ]
            let env = collectEnv nodes
                gf = growingFields env Set.empty nodes
            Set.member ("St", "ok") gf `shouldBe` True
            Set.member ("St", "bad") gf `shouldBe` False

        it "rejects unsafe Held buffer stores, param reassignments, and memcpy index tricks" $ do
            nodes <- mustParseNodes
                [ "typedef struct Table { int *ids; } Table;"
                , "static int *g_ids = nullptr;"
                , "int *ext_buf(void);"
                , "int get_ok(Table *t) { return t->ids[0]; }"
                , "int get_bad(Table *t, Table *other) { t = other; return t->ids[0]; }"
                , "void put_val(Table *t, int v) { v = 99; t->ids[0] = v; }"
                , "void put_glob(Table *t) { t->ids = g_ids; }"
                , "void put_ext(Table *t) { t->ids = ext_buf(); }"
                , "void put_cpy(Table *t, const int *other) { memcpy(t->ids, other + t->ids[0], sizeof(int)); }"
                , "void put_ok(Table *t, int v, size_t n) { int *tmp = (int *)realloc(t->ids, n); if (tmp != nullptr) { t->ids = tmp; } t->ids[0] = v; }"
                ]
            let env = withHeld nodes (collectEnv nodes)
            Map.member "get_ok" (envHeldReturns env) `shouldBe` True
            Map.member "get_bad" (envHeldReturns env) `shouldBe` False
            Map.member "put_val" (envHeldPuts env) `shouldBe` False
            Map.member "put_glob" (envHeldPuts env) `shouldBe` False
            Map.member "put_ext" (envHeldPuts env) `shouldBe` False
            Map.member "put_cpy" (envHeldPuts env) `shouldBe` False
            Map.member "put_ok" (envHeldPuts env) `shouldBe` True

        it "tracks Escape for struct array decay and complex array element addresses" $ do
            nodes <- mustParseNodes
                [ "typedef struct St { uint32_t arr[4]; uint32_t val; } St;"
                , "static uint32_t *g_p = nullptr;"
                , "static void keep(St *p) { g_p = p->arr; }"
                , "void leak(uint32_t *p);"
                , "void bad_idx(size_t i) { uint32_t a[4] = {0}; uint32_t *p = &a[i + 1]; if (p != nullptr) { leak(p); } }"
                , "void bad_field_decay(void) { St s = {{0, 0, 0, 0}, 0}; leak(s.arr); }"
                ]
            let env = collectEnv nodes
                keeps = keptParams env Map.empty nodes
            Set.member 0 (Map.findWithDefault Set.empty "keep" keeps) `shouldBe` True
            let fnOf name = [ (ps, b) | Fix (C.FunctionDefn _ (Fix (C.FunctionPrototype _ (C.L _ _ n) ps)) b) <- concatMap subnodes nodes, n == name ]
            case fnOf "bad_idx" of
                [(ps, b)] -> Set.member "a" (addressesKept env (typesIn env ps b) (== "p") (== "a") keeps (const []) b) `shouldBe` True
                _         -> expectationFailure "expected bad_idx"
            case fnOf "bad_field_decay" of
                [(ps, b)] -> Set.member "s" (addressesKept env (typesIn env ps b) (const False) (const False) keeps (const []) b) `shouldBe` True
                _         -> expectationFailure "expected bad_field_decay"

        it "doesn't apply return-value bounds across narrowing casts" $ do
            errs <- sizeErrors
                [ "static int32_t helper(uint32_t n) { return n <= 10 ? (int32_t)n : -1; }"
                , "void bad_narrow(uint32_t n) { int8_t v = (int8_t)helper(n); if (v >= 0) { assert(v <= 5); } }"
                , "void bad_unsigned(uint32_t n) { if (n > 100) { return; } uint8_t v = (uint8_t)helper(n); if (v >= 0) { assert(v <= n); } }"
                ]
            errs `shouldSatisfy` any ("assert v <= n" `T.isInfixOf`)

        it "fails closed on pointer-to-array sizeof(&arr) and Arr *p" $
            [ "typedef uint8_t Arr[16];"
            , "void bad_addr(void) { uint8_t a[16]; assert(sizeof(&a) >= 64); }"
            , "void bad_ptr(const Arr *p) { size_t n = sizeof(p); assert(n >= 64); }"
            ] `shouldBeShort` ["assert sizeof(&a) >= 64", "assert n >= 64"]

        it "fails closed on #ifdef-branched structs and bitfield struct sizes" $
            [ "typedef struct Cond { uint32_t a;"
            , "#ifdef FLAG_A"
            , "    uint32_t b;"
            , "#else"
            , "    uint32_t c;"
            , "#endif /* FLAG_A */"
            , "} Cond;"
            , "typedef struct Bits { uint32_t a : 1; uint32_t b : 1; } Bits;"
            , "void bad(void) { size_t c = sizeof(Cond); size_t b = sizeof(Bits); assert(c >= 12); assert(b >= 8); }"
            ] `shouldBeShort` ["assert c >= 12", "assert b >= 8"]

        it "hardens zeroedFunctions against aliases, casts, and modified sizes" $ do
            nodes <- mustParseNodes
                [ "static uint8_t *bad_alias(size_t n) { uint8_t *p = (uint8_t *)calloc(1, n); if (p == nullptr) { return nullptr; } uint8_t *q = p; q[0] = 1; return p; }"
                , "static uint8_t *bad_cast(size_t n) { uint8_t *p = (uint8_t *)calloc(1, n); if (p == nullptr) { return nullptr; } uint32_t *q = (uint32_t *)p; q[0] = 1; return p; }"
                , "static uint8_t *bad_size(size_t n) { uint8_t *p = (uint8_t *)malloc(n); if (p == nullptr) { return nullptr; } n = 1; memset(p, 0, n); return p; }"
                , "static uint8_t *ok_alloc(size_t n) { uint8_t *p = (uint8_t *)malloc(n); if (p == nullptr) { return nullptr; } memset(p, 0, n); return p; }"
                ]
            let z = envZeroed (collectEnv nodes)
            Set.member "bad_alias" z `shouldBe` False
            Set.member "bad_cast" z `shouldBe` False
            Set.member "bad_size" z `shouldBe` False
            Set.member "ok_alloc" z `shouldBe` True

        it "hardens ownedFieldsOf against compound literals, uninit locals, copies, and reuse" $ do
            nodes <- mustParseNodes
                [ "typedef struct StA { int *p; } StA;"
                , "typedef struct StB { int *p; } StB;"
                , "typedef struct StC { int *p; int *q; } StC;"
                , "typedef struct StD { int *p; } StD;"
                , "typedef struct StE { int *p; } StE;"
                , "typedef struct StF { int *p;"
                , "#ifdef FLAG_F"
                , "    int x;"
                , "#endif /* FLAG_F */"
                , "} StF;"
                , "static int g_x = 0;"
                , "static const StE g_e = { &g_x };"
                , "void bad_cl(StA *a, int *x) { *a = (StA){ x }; }"
                , "void bad_uninit(StB *b) { int *u; b->p = u; }"
                , "void bad_twice(StC *c) { int *p = (int *)malloc(sizeof(int)); c->p = p; c->q = p; }"
                , "void bad_copy(StD *d1, const StD *d2) { *d1 = *d2; }"
                , "typedef struct StG { int *p; } StG;"
                , "typedef struct StH { int *p; } StH;"
                , "void ok_move(StG *dst, StG *src) { *dst = *src; memset(src, 0, sizeof(StG)); }"
                , "void ok_swap_pop(StH *arr, size_t i, size_t n) { if (n != i) { arr[i] = arr[n]; } arr[n] = (StH){0}; }"
                , "void bad_ifdef(int *x) { StF f = { x }; }"
                ]
            let owned = envOwnedFields (collectEnv nodes)
            Set.member ("StA", "p") owned `shouldBe` False
            Set.member ("StB", "p") owned `shouldBe` False
            Set.member ("StC", "p") owned `shouldBe` False
            Set.member ("StD", "p") owned `shouldBe` False
            Set.member ("StE", "p") owned `shouldBe` False
            Set.member ("StF", "p") owned `shouldBe` False
            Set.member ("StG", "p") owned `shouldBe` True
            Set.member ("StH", "p") owned `shouldBe` True

        it "does not overcount hex, octal, or unicode escapes in stringBytes" $ do
            stringBytes "\"\\x41\"" `shouldSatisfy` (<= 2)
            stringBytes "\"\\101\"" `shouldSatisfy` (<= 2)
            stringBytes "\"\\u0041\"" `shouldSatisfy` (<= 2)
            stringBytes "\"abc\"" `shouldBe` 4

        it "wraps returnsExprOf for narrow integer promotion" $
            [ "static uint16_t add16(uint16_t a, uint16_t b) { return a + b; }"
            , "void bad(uint16_t a, uint16_t b) { if (a == 40000 && b == 40000) { uint32_t r = add16(a, b); assert(r == 80000); } }"
            ] `shouldBeShort` ["assert r == 80000"]

        describe "public-struct and OpenWorld gating" $ do
            it "gates envFieldRanges on header structs under OpenWorld and public structs under ClosedExcept" $ do
                let pubHdr =
                        [ "typedef struct Inner { uint32_t m; } Inner;"
                        , "typedef struct Pub { uint32_t n; Inner in_val; } Pub;"
                        , "void set_pub(Pub *_Nonnull p);"
                        , "uint8_t read_pub(const Pub *_Nonnull p);"
                        ]
                    privHdr =
                        [ "typedef struct Inner { uint32_t m; } Inner;"
                        , "typedef struct Pub { uint32_t n; Inner in_val; } Pub;"
                        ]
                    fwdHdr =
                        [ "typedef struct Pub Pub;"
                        , "void set_pub(Pub *_Nonnull p);"
                        , "uint8_t read_pub(const Pub *_Nonnull p);"
                        ]
                    impl =
                        [ "void set_pub(Pub *_Nonnull p) { p->n = 4; p->in_val.m = 2; }"
                        , "uint8_t read_pub(const Pub *_Nonnull p) { uint8_t a[8]; return a[p->n] + a[p->in_val.m]; }"
                        ]
                    out = ClosedExcept (Set.fromList ["set_pub", "read_pub"])
                openErrs <- filesSizeErrors [("pub.h", pubHdr), ("impl.c", impl)]
                openErrs `shouldSatisfy` ((== 2) . length)
                pubErrs <- filesSizeErrorsIn out [("pub.h", pubHdr), ("impl.c", impl)]
                pubErrs `shouldSatisfy` ((== 2) . length)
                privErrs <- filesSizeErrorsIn out [("pub.h", fwdHdr), ("priv.h", privHdr), ("impl.c", impl)]
                privErrs `shouldMatchList` []

            it "gates boundFields on header structs under OpenWorld and public structs under ClosedExcept" $ do
                let pubHdr =
                        [ "typedef struct Cnt { uint32_t n; } Cnt;"
                        , "void inc_cnt(Cnt *_Nonnull c);"
                        , "uint8_t read_cnt(const Cnt *_Nonnull c);"
                        ]
                    privHdr = ["typedef struct Cnt { uint32_t n; } Cnt;"]
                    fwdHdr = ["typedef struct Cnt Cnt;", "void inc_cnt(Cnt *_Nonnull c);", "uint8_t read_cnt(const Cnt *_Nonnull c);"]
                    impl =
                        [ "void inc_cnt(Cnt *_Nonnull c) { if (c->n >= 4) { return; } ++c->n; }"
                        , "uint8_t read_cnt(const Cnt *_Nonnull c) { uint8_t a[8]; return a[c->n]; }"
                        ]
                    out = ClosedExcept (Set.fromList ["inc_cnt", "read_cnt"])
                filesSizeErrors [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldSatisfy` any ("a[c->n]" `T.isInfixOf`))
                filesSizeErrorsIn out [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldSatisfy` any ("a[c->n]" `T.isInfixOf`))
                filesSizeErrorsIn out [("pub.h", fwdHdr), ("priv.h", privHdr), ("impl.c", impl)] >>= (`shouldMatchList` [])

            it "gates envFields pointer sizes on header structs under OpenWorld and public structs under ClosedExcept" $ do
                let pubHdr =
                        [ "typedef struct Holder { uint8_t *buf; } Holder;"
                        , "void init_h(Holder *_Nonnull h);"
                        , "void read_h(const Holder *_Nonnull h);"
                        ]
                    privHdr = ["typedef struct Holder { uint8_t *buf; } Holder;"]
                    fwdHdr = ["typedef struct Holder Holder;", "void init_h(Holder *_Nonnull h);", "void read_h(const Holder *_Nonnull h);"]
                    impl =
                        [ "void take8(const uint8_t b[8]);"
                        , "void init_h(Holder *_Nonnull h) { uint8_t *p = (uint8_t *)malloc(8); if (p != nullptr) { h->buf = p; } }"
                        , "void read_h(const Holder *_Nonnull h) { if (h->buf != nullptr) { take8(h->buf); } }"
                        ]
                    out = ClosedExcept (Set.fromList ["init_h", "read_h"])
                filesSizeErrors [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldSatisfy` any ("take8" `T.isInfixOf`))
                filesSizeErrorsIn out [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldSatisfy` any ("take8" `T.isInfixOf`))
                filesSizeErrorsIn out [("pub.h", fwdHdr), ("priv.h", privHdr), ("impl.c", impl)] >>= (`shouldMatchList` [])

            it "gates growingFields on public structs under ClosedExcept" $ do
                let srvDef = "typedef struct Server { int *_Nullable socks; uint16_t num_socks; } Server;"
                    pubHdr =
                        [ srvDef
                        , "void server_listen(Server *_Nonnull s);"
                        ]
                    fwdHdr =
                        [ "typedef struct Server Server;"
                        , "void server_listen(Server *_Nonnull s);"
                        ]
                    impl =
                        [ "typedef void handler_cb(void *_Nullable obj, uint32_t key);"
                        , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; uint32_t key; } Watch;"
                        , "static Watch *_Nullable watch_add(handler_cb *_Nullable handler, void *_Nullable obj, uint32_t key) {"
                        , "  Watch *w = (Watch *)calloc(1, sizeof(Watch));"
                        , "  if (w == nullptr) { return nullptr; }"
                        , "  w->handler = handler; w->obj = obj; w->key = key; return w;"
                        , "}"
                        , "void watch_run(const Watch *_Nonnull w) { if (w->handler != nullptr) { w->handler(w->obj, w->key); } }"
                        , "static void on_listen(void *_Nullable obj, uint32_t key) {"
                        , "  Server *s = (Server *)obj;"
                        , "  if (s == nullptr) { return; }"
                        , "  s->socks[key & 65535] = 1;"
                        , "}"
                        , "void server_listen(Server *_Nonnull s) {"
                        , "  for (uint32_t i = 0; i < s->num_socks; ++i) { watch_add(on_listen, s, ((uint32_t)1 << 16) | i); }"
                        , "}"
                        ]
                    out = ClosedExcept (Set.fromList ["watch_run", "server_listen"])
                filesSizeErrorsIn out [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldSatisfy` any ("s->socks" `T.isInfixOf`))
                filesSizeErrorsIn out [("pub.h", fwdHdr), ("priv.h", [srvDef]), ("impl.c", impl)] >>= (`shouldMatchList` [])

        describe "integer types, conversions, and UB" $ do
            it "distinguishes size_t/unsigned long and ptrdiff_t/long in keepsValue" $ do
                keepsValue (Map.lookup "size_t" intTypes) (Map.lookup "unsigned long" intTypes) (Range (Just 0) (Just 5000000000)) `shouldBe` False
                keepsValue (Map.lookup "ptrdiff_t" intTypes) (Map.lookup "long" intTypes) (Range (Just 0) (Just 5000000000)) `shouldBe` False
                errs <- sizeErrors
                    [ "void bad(size_t n) { if (n > 100 && n < 5000000000ULL) { unsigned long u = (unsigned long)n; assert(u > 100); } }"
                    ]
                errs `shouldSatisfy` any ("assert u > 100" `T.isInfixOf`)

            it "uses itHolds instead of itCanHold for unsigned-to-signed conversions" $
                [ "long bad_l(uint32_t x) { return (long)x; }"
                , "char bad_c(uint8_t x) { return (char)x; }"
                , "long ok_l(uint32_t x) { return x <= 100 ? (long)x : 0; }"
                , "char ok_c(uint8_t x) { return x <= 127 ? (char)x : 0; }"
                ] `shouldBeShort` ["signed x to long, most 4294967295", "signed x to char, most 255"]

            it "recognises missing Cimple-valid integer types" $ do
                let expected =
                        [ "intptr_t", "uintptr_t", "intmax_t", "uintmax_t"
                        , "long int", "long signed int", "u_long", "u_int", "u_short", "u_char"
                        , "DWORD", "WORD", "BYTE", "BOOL", "INT", "UINT", "LONG", "ULONG"
                        , "SHORT", "USHORT", "CHAR", "UCHAR", "LONGLONG"
                        ]
                filter (`Map.notMember` intTypes) expected `shouldBe` []
                errs <- sizeErrors
                    [ "uint32_t bad_li(long int x) { return (uint32_t)x; }"
                    , "uint32_t bad_lsi(long signed int x) { return (uint32_t)x; }"
                    , "uintptr_t bad_uptr(int x) { return (uintptr_t)x; }"
                    , "int bad_dword(DWORD x) { return (int)x; }"
                    ]
                length errs `shouldBe` 4

            it "tracks itMayBeSigned for long + uint32_t" $ do
                errsNeg <- sizeErrors ["uint64_t bad_neg(long a, uint32_t b) { return (uint64_t)(a + b); }"]
                errsNeg `shouldSatisfy` any ("uint64_t" `T.isInfixOf`)
                errsOvf <- sizeErrors ["long bad_ovf(long a, uint32_t b) { if (a > 0) { return a + b; } return 0; }"]
                errsOvf `shouldSatisfy` any ("overflow" `T.isInfixOf`)

            it "checks conversions in compound assignments and non-expanded initialisers" $ do
                sizeErrors ["void bad_sub(void) { uint8_t x = 1; x -= 2; }"] >>= (`shouldSatisfy` (not . null))
                sizeErrors ["void bad_add(uint32_t u) { int32_t x = 1; x += u; }"] >>= (`shouldSatisfy` (not . null))
                sizeErrors ["uint32_t bad_arr(int x) { uint32_t a[1] = { x }; return a[0]; }"] >>= (`shouldSatisfy` any ("uint32_t" `T.isInfixOf`))
                sizeErrors
                    [ "typedef struct In { uint32_t v; } In;"
                    , "typedef struct Out { In inner; } Out;"
                    , "uint32_t bad_nested(int x) { Out o = { { x } }; return o.inner.v; }"
                    ] >>= (`shouldSatisfy` any ("uint32_t" `T.isInfixOf`))

            it "checks division/modulo UB and shift bounds without widening shift count" $ do
                arith C.BopLsh 1 64 `shouldBe` Nothing
                arith C.BopRsh 1 64 `shouldBe` Nothing
                arith C.BopLsh (-1) 1 `shouldBe` Nothing
                arith C.BopRsh (-1) 1 `shouldBe` Nothing
                rangeArith C.BopRsh (Range (Just 0) (Just 100)) (Range (Just 64) (Just 64)) `shouldBe` unknownRange
                rsh32 <- sizeErrors ["uint32_t bad_rsh32(uint32_t x) { uint32_t r = x >> 32; assert(r == 0); return r; }"]
                rsh32 `shouldSatisfy` any ("assert r == 0" `T.isInfixOf`)
                rsh32 `shouldSatisfy` any ("shift " `T.isPrefixOf`)
                sizeErrors ["int bad_div0(int a, int b) { return a / b; }"] >>= (`shouldSatisfy` any ("div0 b" `T.isPrefixOf`))
                sizeErrors ["int ok_div(int a, int b) { if (b <= 0) { return 0; } return a / b; }"] >>= (`shouldBe` [])
                sizeErrors ["int bad_div_min(int a, int b) { if (b == 0) { return 0; } return a / b; }"] >>= (`shouldSatisfy` any ("divovf " `T.isPrefixOf`))
                sizeErrors ["int bad_mod0(int a, int b) { return a % b; }"] >>= (`shouldSatisfy` any ("div0 b" `T.isPrefixOf`))
                sizeErrors ["int bad_mod_min(int a, int b) { if (b == 0) { return 0; } return a % b; }"] >>= (`shouldSatisfy` any ("divovf " `T.isPrefixOf`))
                sizeErrors ["uint32_t bad_lsh_neg(uint32_t a, int s) { return a << s; }"] >>= (`shouldSatisfy` any ("shift " `T.isPrefixOf`))
                sizeErrors ["int bad_lsh_ovf(void) { int a = 1; return a << 31; }"] >>= (`shouldSatisfy` any ("shift " `T.isPrefixOf`))
                sizeErrors ["uint32_t ok_lsh_u(uint32_t a, uint32_t s) { return s < 32 ? a << s : 0; }"] >>= (`shouldBe` [])
                sizeErrors ["void bad_div_assign(int a, int b) { a /= b; }"] >>= (`shouldSatisfy` any ("div0 b" `T.isPrefixOf`))
                sizeErrors ["void bad_lsh_assign(uint32_t a, int s) { a <<= s; }"] >>= (`shouldSatisfy` any ("shift " `T.isPrefixOf`))
                sizeErrors
                    [ "uint32_t ok_u32c(uint32_t i) { return i < 32 ? (UINT32_C(1) << i) : 0; }"
                    , "uint64_t ok_u64c(uint64_t x) { return x / UINT64_C(1000); }"
                    , "uint_fast16_t ok_fast(const uint8_t a[24], const uint8_t b[24]) { uint_fast16_t c = 0; for (uint32_t i = 24; i != 0; --i) { c += (uint_fast16_t)a[i - 1] + (uint_fast16_t)b[i - 1]; c >>= 8; } return c; }"
                    , "double ok_fdiv(double a, double b) { return a / 1000.0 + a / b; }"
                    ] >>= (`shouldBe` [])

        describe "aliasing and pair-member invalidation" $ do
            it "invalidates aliased pair members on store to another pointer of the same struct" $
                [ "typedef struct Buf { uint8_t *_Nullable data; uint32_t length; } Buf;"
                , "uint8_t bad(Buf *_Nonnull a, Buf *_Nonnull b) {"
                , "    if (a->length < 10) { return 0; }"
                , "    uint8_t *p = (uint8_t *)malloc(1);"
                , "    if (p == nullptr) { return 0; }"
                , "    b->data = p;"
                , "    b->length = 1;"
                , "    return a->data[9];"
                , "}"
                ] `shouldBeShort` ["index a->data[9]: has 0, 9..9"]

            it "forgets addressable fields and array elements on *p = 100 while keeping unaddressed fields" $ do
                errs <- sizeErrors
                    [ "typedef struct St { uint32_t x; uint32_t y; } St;"
                    , "uint32_t *take_x(St *_Nonnull s) { return &s->x; }"
                    , "void bad_field(St *_Nonnull s, uint32_t *_Nonnull p) { if (s->x < 4 && s->y < 4) { *p = 100; assert(s->x < 4); assert(s->y < 4); } }"
                    , "void bad_arr(uint32_t *_Nonnull arr, uint32_t *_Nonnull p) { if (arr[0] < 4) { *p = 100; assert(arr[0] < 4); } }"
                    ]
                errs `shouldMatchList` ["assert s->x < 4", "assert arr[0] < 4"]

            it "invalidates array elements on variable-index writes while keeping distinct constant indices" $ do
                errs <- sizeErrors
                    [ "void bad_var(uint32_t a[4], uint32_t i, uint32_t j) {"
                    , "    if (i >= 4 || j >= 4) { return; }"
                    , "    a[0] = 1; a[j] = 1; a[1] = 2;"
                    , "    a[i] = 9;"
                    , "    assert(a[0] < 4); assert(a[j] < 4);"
                    , "}"
                    , "void bad_local(uint32_t i) { if (i >= 4) { return; } uint32_t b[4] = {0}; b[0] = 1; b[i] = 9; assert(b[0] < 4); }"
                    , "void ok_const(uint32_t a[4]) { a[0] = 1; a[1] = 9; assert(a[0] == 1); }"
                    ]
                errs `shouldMatchList` ["assert a[0] < 4", "assert a[j] < 4", "assert b[0] < 4"]

            it "invalidates typed variables written through a byte pointer alias" $ do
                errs <- sizeErrors
                    [ "void bad_byte(void) { uint32_t x = 0; uint8_t *p = (uint8_t *)&x; x = 1; *p = 2; assert(x == 1); }"
                    , "typedef struct St { uint32_t x; } St;"
                    , "void bad_struct_byte(St *_Nonnull s) { if (s->x < 4) { uint8_t *p = (uint8_t *)s; *p = 2; assert(s->x < 4); } }"
                    ]
                errs `shouldMatchList` ["assert x == 1", "assert s->x < 4"]

        describe "scoped static function namespaces" $ do
            it "isolates colliding static functions across .c files and respects local shadowing" $ do
                errs <- filesSizeErrors
                    [ ("a.c",
                        [ "static uint32_t helper(uint32_t x) { return x < 4 ? x : 0; }"
                        , "uint8_t ok_a(uint32_t x) { uint8_t a[8] = {0}; return a[helper(x)]; }"
                        , "uint8_t ok_shadow(uint32_t helper) { return helper < 8 ? (uint8_t)helper : 0; }"
                        , "uint8_t ok_local_shadow(void) { uint32_t helper = 1; return (uint8_t)helper; }"
                        ])
                    , ("b.c",
                        [ "static uint32_t helper(uint32_t x) { return x < 100 ? x : 0; }"
                        , "uint8_t bad_b(uint32_t x) { uint8_t a[8] = {0}; return a[helper(x)]; }"
                        ])
                    ]
                errs `shouldSatisfy` any ("a[helper(x)]" `T.isInfixOf`)
                length errs `shouldBe` 1

            it "isolates colliding static functions from globals and preserves diagnostic names" $ do
                errs <- filesSizeErrors
                    [ ("a.c",
                        [ "static uint32_t helper(void) { return 2; }"
                        , "uint8_t ok_a(void) { uint8_t a[4] = {0}; return a[helper()]; }"
                        ])
                    , ("b.c",
                        [ "uint32_t helper(void) { return 10; }"
                        , "uint8_t bad_b(void) { uint8_t a[4] = {0}; return a[helper()]; }"
                        ])
                    ]
                errs `shouldSatisfy` (not . any ("#" `T.isInfixOf`))
                length errs `shouldBe` 1

            it "keeps same-file #ifdef static function variants unified" $ do
                errs <- filesSizeErrors
                    [ ("a.c",
                        [ "#ifdef USE_ALT"
                        , "static uint32_t helper(void) { return 1; }"
                        , "#else"
                        , "static uint32_t helper(void) { return 2; }"
                        , "#endif /* USE_ALT */"
                        , "uint8_t ok_a(void) { uint8_t a[4] = {0}; return a[helper()]; }"
                        ])
                    , ("b.c",
                        [ "static uint32_t helper(void) { return 10; }"
                        , "uint8_t bad_b(void) { uint8_t a[4] = {0}; return a[helper()]; }"
                        ])
                    ]
                length errs `shouldBe` 1

        it "uses Windows QueryPerformanceFrequency and sockaddr size bounds from Libraries" $
            [ "int64_t ok_qpf(void) {"
            , "    LARGE_INTEGER freq;"
            , "    LARGE_INTEGER count;"
            , "    if (!QueryPerformanceFrequency(&freq)) { return 0; }"
            , "    if (!QueryPerformanceCounter(&count)) { return 0; }"
            , "    struct timespec sp = {0};"
            , "    sp.tv_sec = count.QuadPart / freq.QuadPart;"
            , "    if (freq.QuadPart < 1000000000) {"
            , "        return (count.QuadPart % freq.QuadPart) * 1000000000 / freq.QuadPart;"
            , "    }"
            , "    return count.QuadPart % freq.QuadPart;"
            , "}"
            , "INT ok_sockaddr(void) {"
            , "    struct sockaddr_in s4 = {0};"
            , "    struct sockaddr_in6 s6 = {0};"
            , "    INT n4 = sizeof(s4);"
            , "    INT n6 = sizeof(s6);"
            , "    return n4 < n6 ? n4 : n6;"
            , "}"
            ] `shouldBeShort` []

        describe "locals with the same name" $ do
            it "knows an array by its own size in each block" $
                sizeErrors
                    [ "uint8_t f(int k, uint32_t n) {"
                    , "    if (n > 8) { return 0; }"
                    , "    switch (k) {"
                    , "        case 1: { uint8_t data[4]; for (uint32_t i = 0; i < n; ++i) { data[i] = 1; } return data[0]; }"
                    , "        case 2: { uint8_t data[8]; for (uint32_t i = 0; i < n; ++i) { data[i] = 1; } return data[0]; }"
                    , "        default: { return 0; }"
                    , "    }"
                    , "}"
                    ] >>= (`shouldSatisfy` ((== 1) . length))

            it "knows a number by its own type in each block" $ do
                errs <- sizeErrors
                    [ "uint8_t f(uint32_t x, int k) {"
                    , "    uint8_t b[256] = {0};"
                    , "    if (k > 3) { const uint32_t v = x; b[v] = 1; } else { const uint8_t v = (uint8_t)x; b[v] = 1; }"
                    , "    return b[0];"
                    , "}"
                    ]
                errs `shouldSatisfy` ((== 1) . length)

            it "still pairs a buffer with its size if a function has the name of the size" $
                [ "static uint32_t name_size(const uint8_t *_Nonnull p) { return p[0]; }"
                , "uint32_t f(const uint8_t *_Nonnull p) { return name_size(p); }"
                , "void g(uint8_t *_Nonnull name, uint32_t name_size) { memset(name, 0, name_size); }"
                ] `shouldBeShort` []

            it "forgets an inner variable where its block ends" $ do
                errs <- sizeErrors
                    [ "uint8_t f(uint32_t v) { uint8_t z[4] = {0}; uint32_t n = v; { uint32_t n = 1; z[n] = 2; } return z[n]; }" ]
                errs `shouldSatisfy` ((== 1) . length)

        describe "code from macros" $ do
            it "checks a call a macro makes" $ do
                errs <- sizeErrors
                    [ "#define WIPE(p, n) do { memset(p, 0, n); } while (0)"
                    , "uint8_t f(void) { uint8_t b[4] = {0}; WIPE(b, 4); WIPE(b, 8); return b[0]; }"
                    ]
                errs `shouldSatisfy` ((== 1) . length)

            it "takes sizeof of an array parameter to be the size of a pointer" $ do
                errs <- sizeErrors
                    [ "static void wipe(uint8_t a[4]) { memset(a, 0, sizeof(a)); }"
                    , "uint8_t f(void) { uint8_t b[4] = {0}; wipe(b); return b[0]; }"
                    ]
                errs `shouldSatisfy` (not . null)

        describe "narrow-into-wide loop accumulation" $ do
            it "bounds an accumulator summing a narrower type over a bounded loop" $
                [ "int64_t ok_sum_narrow(const uint32_t a[12], const uint32_t b[12]) {"
                , "    int64_t total_a = 0;"
                , "    int64_t total_b = 0;"
                , "    for (unsigned j = 0; j < 12; ++j) {"
                , "        total_a += a[j];"
                , "        total_b += b[j];"
                , "    }"
                , "    return total_a + total_b;"
                , "}"
                ] `shouldBeShort` []

            it "still reports signed overflow when a narrow sum can overflow a 32-bit accumulator" $ do
                errs <- sizeErrors
                    [ "int32_t bad_narrow_acc(const uint16_t a[100000]) {"
                    , "    int32_t total = 0;"
                    , "    for (unsigned j = 0; j < 100000; ++j) {"
                    , "        total += a[j];"
                    , "    }"
                    , "    return total;"
                    , "}"
                    ]
                errs `shouldSatisfy` any ("overflow" `T.isInfixOf`)

            it "still reports signed overflow when the trip count is too large for an int64_t accumulator" $ do
                errs <- sizeErrors
                    [ "int64_t bad_many_iters(const uint32_t a[1], uint64_t n) {"
                    , "    int64_t total = 0;"
                    , "    for (uint64_t j = 0; j < n; ++j) {"
                    , "        total += a[0];"
                    , "    }"
                    , "    return total;"
                    , "}"
                    ]
                errs `shouldSatisfy` any ("overflow" `T.isInfixOf`)

    describe "what a test changes before the rest of the expression" $ do
        let box rest =
                [ "typedef struct Box { uint32_t n; uint8_t b[8]; } Box;"
                , "static bool set(Box *_Nonnull x, uint32_t v) { x->n = v; return true; }"
                , "static bool cut(Box *_Nonnull x, uint32_t v) { x->n = v < 8 ? v : 0; return true; }"
                ] ++ rest
            tests call =
                [ "return " <> call <> " && x->b[x->n] == 1;"
                , "return !" <> call <> " || x->b[x->n] == 1;"
                , "return " <> call <> " ? x->b[x->n] == 1 : false;"
                , "if (" <> call <> " && x->b[x->n] == 1) { return true; } return false;"
                ]
            code body = box ["bool f(Box *_Nonnull x, uint32_t v) { if (x->n >= 8) { return false; } " <> body <> " }"]
        it "reports an index that the first operand may change" $
            mapM_ (\body -> code body `shouldBeShort` ["index x->b[x->n]: has 8, 0..4294967295"]) (tests "set(x, v)")

        it "accepts an index that the first operand keeps in bounds" $
            mapM_ (\body -> code body `shouldBeShort` []) (tests "cut(x, v)")

        it "reports a variable set through its address" $ do
            let get cond = ["static bool get(uint32_t *_Nonnull n, uint32_t v) { *n = v; return true; }", "bool f(const uint8_t b[8], uint32_t v) { uint32_t n = 0; return get(&n, v) && " <> cond <> "b[n] == 1; }"]
            get "" `shouldBeShort` ["index b[n]: has 8, 0..4294967295"]
            get "n < 8 && " `shouldBeShort` []

        it "counts both calls that add to a field" $ do
            let twice most = box
                    [ "static bool inc(Box *_Nonnull x) { if (x->n > 100) { return false; } x->n += 1; return true; }"
                    , "uint8_t f(Box *_Nonnull x) { if (x->n >= " <> most <> ") { return 0; } if (inc(x) && inc(x)) { return x->b[x->n]; } return 0; }"
                    ]
            errs <- filesSizeErrorsIn (ClosedExcept (Set.fromList ["f"])) [("test.c", twice "7")]
            errs `shouldSatisfy` (not . null)
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["f"])) [("test.c", twice "6")] `shouldReturn` []

    describe "arguments that change what the called function reads" $ do
        let code arg =
                [ "typedef struct Box { uint32_t n; uint8_t b[8]; } Box;"
                , "static uint32_t set(Box *_Nonnull x, uint32_t v) { x->n = v; return 1; }"
                , "static uint8_t use(const Box *_Nonnull x, uint32_t z) { return z > 0 ? x->b[x->n] : 0; }"
                , "uint8_t f(Box *_Nonnull x, uint32_t v) { if (x->n >= 8) { return 0; } return use(x, set(x, " <> arg <> ")); }"
                ]
            check arg = filesSizeErrorsIn (ClosedExcept (Set.fromList ["f"])) [("test.c", code arg)]
        it "reports an index in the function that an argument changed" $ do
            errs <- check "v"
            errs `shouldSatisfy` (not . null)

        it "accepts an argument that leaves the index in bounds" $
            check "v < 8 ? v : 0" `shouldReturn` []

    describe "a struct variable written whole through its address" $ do
        let code write test =
                [ "typedef struct Box { uint32_t n; uint8_t b[8]; } Box;"
                , "static void put(Box *_Nonnull to, const Box *_Nonnull from) { *to = *from; }"
                , "uint8_t f(const Box *_Nonnull from) { Box x = {0}; " <> write <> test <> " return x.b[x.n]; }"
                ]
            writes = ["memcpy(&x, from, sizeof(Box));", "put(&x, from);"]
        it "forgets the fields" $
            mapM_ (\w -> code w "" `shouldBeShort` ["index x.b[x.n]: has 8, 0..4294967295"]) writes

        it "accepts a field checked after that" $
            mapM_ (\w -> code w " if (x.n >= 8) { return 0; }" `shouldBeShort` []) writes

    describe "a pointer kept by copying its bytes" $
        it "forgets a variable that's written through the kept pointer" $ do
            let code keep =
                    [ "typedef struct Keeper { uint32_t *_Nullable w; } Keeper;"
                    , "static void keep(Keeper *_Nonnull k, uint32_t *_Nonnull w) { " <> keep <> " }"
                    , "static void set(const Keeper *_Nonnull k, uint32_t v) { if (k->w != nullptr) { *k->w = v; } }"
                    , "uint8_t f(Keeper *_Nonnull k, const uint8_t b[8], uint32_t v) { uint32_t n = 0; keep(k, &n); if (n < 8) { set(k, v); return b[n]; } return 0; }"
                    ]
            code "memcpy(&k->w, &w, sizeof(w));" `shouldBeShort` ["index b[n]: has 8, 0..4294967295"]
            code "k->w = nullptr;" `shouldBeShort` []

    describe "a name with several definitions" $ do
        let user size = ["uint8_t f(void) { const uint8_t b[" <> size <> "] = {0}; return b[10]; }"]
            branches a b = ["#ifdef HAVE_BIG", a, "#else", b, "#endif /* HAVE_BIG */"]
        it "takes the constants of both builds into account" $ do
            (branches "#define LENGTH 64" "#define LENGTH 8" ++ user "LENGTH") `shouldBeShort` ["index b[10]: has 8, 10..10"]
            (branches "#define LENGTH 8" "#define LENGTH 64" ++ user "LENGTH") `shouldBeShort` ["index b[10]: has 8, 10..10"]
            (branches "#define LENGTH 64" "#define LENGTH 11" ++ user "LENGTH") `shouldBeShort` []

        it "doesn't know a constant that a build can set" $ do
            (["#ifndef LENGTH", "#define LENGTH 64", "#endif /* LENGTH */"] ++ user "LENGTH") `shouldBeShort` ["index b[10]: unknown, 10..10"]
            (["#if !defined(LENGTH)", "#define LENGTH 64", "#endif /* !defined(LENGTH) */"] ++ user "LENGTH") `shouldBeShort` ["index b[10]: unknown, 10..10"]
            (["#ifndef OTHER", "#define LENGTH 64", "#endif /* OTHER */"] ++ user "LENGTH") `shouldBeShort` []

        it "takes the fields of both builds into account" $ do
            let code a b = ["typedef struct Bar {"] ++ branches a b ++ ["  int n;", "} Bar;", "uint8_t f(const Bar *_Nonnull s) { return s->data[10]; }"]
            code "uint8_t data[8];" "uint8_t data[64];" `shouldBeShort` ["index s->data[10]: has 8, 10..10"]
            code "uint8_t data[64];" "uint8_t data[8];" `shouldBeShort` ["index s->data[10]: has 8, 10..10"]
            code "uint8_t data[64];" "uint8_t data[11];" `shouldBeShort` []

        it "takes those of other files into account" $ do
            let files def b = filesSizeErrors [("a.c", [def "64", "uint8_t g(void) { return 0; }"]), ("b.c", def b : user "LENGTH")]
                constant n = "#define LENGTH " <> n
                enumerator n = "typedef enum Len { LENGTH = " <> n <> " } Len;"
            mapM_ (\def -> files def "8" `shouldReturn` ["index b[10]: has 8, 10..10"]) [constant, enumerator]
            mapM_ (\def -> files def "64" `shouldReturn` []) [constant, enumerator]

        it "takes the structs of other files into account" $ do
            let struct n = "typedef struct Priv { uint8_t data[" <> n <> "]; } Priv;"
                files n = filesSizeErrors [("a.c", [struct "64"]), ("b.c", [struct n, "uint8_t f(const Priv *_Nonnull p) { return p->data[10]; }", "uint8_t g(void) { const uint8_t b[sizeof(Priv)] = {0}; return b[10]; }"])]
            files "8" `shouldReturn` ["index p->data[10]: has 8, 10..10", "index b[10]: has 8, 10..10"]
            files "64" `shouldReturn` []

        it "takes every definition of a function that returns an expression into account" $ do
            let code a b = branches ("static uint32_t at(uint32_t i) { return " <> a <> "; }") ("static uint32_t at(uint32_t i) { return " <> b <> "; }")
                    ++ ["uint8_t f(const uint8_t b[8]) { return b[at(1)]; }"]
            code "i" "i" `shouldBeShort` []
            sizeErrors (code "i + 8" "i") >>= (`shouldSatisfy` (not . null))
            sizeErrors (code "i" "i + 8") >>= (`shouldSatisfy` (not . null))

    describe "macros with a variable number of arguments" $
        it "checks what they do" $ do
            let code body use =
                    [ "void note(int n);"
                    , "#define TOUCH(b, i, ...) do { " <> body <> " note(__VA_ARGS__); } while (0)"
                    , "uint8_t f(uint32_t n) { uint8_t b[8] = {0}; if (n >= 8) { return 0; } " <> use <> " return b[n]; }"
                    ]
            code "b[i] = 1;" "TOUCH(b, 9, 1);" `shouldBeShort` ["index b[9]: has 8, 9..9"]
            code "b[i] = 1;" "TOUCH(b, 7, 1);" `shouldBeShort` []
            code "i = 100;" "TOUCH(b, n, 1);" `shouldBeShort` ["index b[n]: has 8, 100..100"]

    describe "unions" $ do
        let code store =
                [ "typedef struct Pair { uint32_t x; uint32_t y; } Pair;"
                , "typedef union Un { uint32_t n; uint8_t bytes[4]; Pair pair; } Un;"
                , "typedef struct Holder { Un u; uint32_t apart; } Holder;"
                , "static void set(Holder *_Nonnull h, uint32_t k) { h->u.pair.x = k; }"
                , "uint8_t f(Holder *_Nonnull h, uint8_t k) { uint8_t b[8] = {0}; if (h->u.n >= 8) { return 0; } " <> store <> " return b[h->u.n]; }"
                , "uint8_t g(uint8_t k) { uint8_t b[8] = {0}; Holder o = {{0}}; Holder *const h = &o; h->u.n = 3; " <> store <> " return b[h->u.n]; }"
                , "uint8_t l(Holder *_Nonnull h, uint8_t k) { uint8_t b[8] = {0}; Pair *const p = &h->u.pair; if (p->x >= 8) { return 0; } h->u.n = k; return b[p->x]; }"
                ]
            unknown = "index b[h->u.n]: has 8, 0..4294967295"
            always = "index b[p->x]: has 8, 0..4294967295"
        it "forgets the other members after a store to one" $
            mapM_ (\store -> code store `shouldBeShort` [unknown, unknown, always])
                ["h->u.bytes[0] = k;", "h->u.pair.x = k;", "set(h, k);", "memset(h->u.bytes, k, 4);", "Pair *const q = &h->u.pair; q->x = k;"]

        it "keeps them after a store next to them" $ do
            code "h->apart = k;" `shouldBeShort` [always]
            code "h->u.pair.y = k;" `shouldBeShort` [always]

        it "forgets a pointer to another member, but not other pointers" $ do
            let store use =
                    [ "typedef union Un { uint32_t n; uint32_t w[2]; uint8_t bytes[8]; } Un;"
                    , "uint8_t f(Un *_Nonnull u, uint32_t *_Nonnull length, uint32_t k) { const uint8_t b[8] = {0}; if (k > 4) { return 0; } *length = k; u->n = u->w[1]; return b[*length]; }"
                    , "uint8_t g(Un *_Nonnull u, uint32_t k) { const uint8_t b[8] = {0}; " <> use <> " if (p[0] >= 8) { return 0; } u->n = k; return b[p[0]]; }"
                    ]
            store "const uint8_t *const p = u->bytes;" `shouldBeShort` ["index b[p[0]]: has 8, 0..255"]
            store "const uint8_t p[1] = {3};" `shouldBeShort` []

        it "only changes what overlaps the member" $ do
            let change member use =
                    [ "typedef struct Client { uint32_t id; uint32_t more; } Client;"
                    , "typedef struct Addr { uint32_t kind; uint32_t ip; } Addr;"
                    , "typedef union Dest { Addr addr; Client client; uint8_t bytes[8]; } Dest;"
                    , "uint32_t get(const uint32_t *_Nonnull p) { return *p; }"
                    , "void put(uint8_t to[4], const Dest *_Nonnull d) { " <> use <> " }"
                    , "uint8_t f(Addr *_Nonnull a, uint32_t *_Nonnull length, uint32_t k) { const uint8_t b[8] = {0}; if (k > 4) { return 0; } *length = k; a->ip = 1; return b[*length]; }"
                    , "uint8_t g(Dest *_Nonnull d) { const uint8_t b[8] = {0}; if (d->client." <> member <> " >= 8) { return 0; } d->addr.ip = 100; return b[d->client." <> member <> "]; }"
                    ]
                field = "index b[d->client.more]: has 8, 0..4294967295"
            change "id" "get(&d->client.id);" `shouldBeShort` []
            change "more" "get(&d->client.more);" `shouldBeShort` ["index b[*length]: has 8, 0..4294967295", field]
            -- Nobody keeps the pointer.
            change "more" "memcpy(to, &d->client.more, sizeof(uint32_t));" `shouldBeShort` [field]

    describe "a byte count with a negative number of elements" $ do
        let code check count =
                [ "void f(int n, uint8_t k) {"
                , "    const uint32_t a[4] = {0};"
                , "    uint32_t b[4] = {0};"
                , "    if (n > 4 || k > 4" <> check <> ") { return; }"
                , "    memcpy(b, a, " <> count <> ");"
                , "}"
                ]
        it "reports a count that can be negative" $ do
            shouldBeReported (code "" "n * sizeof(uint32_t)")
            shouldBeReported (code "" "sizeof(uint32_t) * n")
            shouldBeReported (code "" "(k - 1) * sizeof(uint32_t)")

        it "accepts a count that a check keeps from being negative" $ do
            code " || n < 0" "n * sizeof(uint32_t)" `shouldBeShort` []
            code " || k == 0" "(k - 1) * sizeof(uint32_t)" `shouldBeShort` []
            code " || n < 0 || n >= k" "(k - 1 - n) * sizeof(uint32_t)" `shouldBeShort` []

    describe "an allocator that takes a narrower size" $ do
        let code size arg =
                [ "GNU_ALLOC_SIZE(1) void *_Nullable my_alloc(" <> size <> " size);"
                , "void *my_alloc(" <> size <> " size) { return malloc(size); }"
                , "void f(uint64_t n) {"
                , "    if (n > 1000) { return; }"
                , "    uint8_t *b = (uint8_t *)my_alloc(" <> arg <> ");"
                , "    if (b == nullptr) { return; }"
                , "    for (uint64_t i = 0; i < n; ++i) { b[i] = 1; }"
                , "    free(b);"
                , "}"
                ]
            strided size =
                [ "GNU_ALLOC_SIZE(1, 2) void *_Nullable my_calloc(uint32_t n, " <> size <> " size);"
                , "void *my_calloc(uint32_t n, " <> size <> " size) { return calloc(n, size); }"
                , "void f(uint32_t n, uint32_t stride) {"
                , "    uint8_t *b = (uint8_t *)my_calloc(n, stride);"
                , "    if (b == nullptr) { return; }"
                , "    for (uint32_t i = 0; i < n; ++i) { memset(b + i * stride, 0, stride); }"
                , "    free(b);"
                , "}"
                ]
        it "reports a buffer whose size is cut off" $ do
            shouldBeReported (code "uint8_t" "n")
            shouldBeReported (strided "uint8_t")

        it "accepts a size that fits" $ do
            code "uint16_t" "n" `shouldBeShort` []
            code "uint32_t" "n + 1" `shouldBeShort` []
            strided "uint32_t" `shouldBeShort` []

        it "doesn't need the size of a type to know the number of elements" $
            [ "GNU_ALLOC_SIZE(1, 2) void *_Nullable my_valloc(uint32_t count, uint32_t size);"
            , "void *my_valloc(uint32_t count, uint32_t size) { return calloc(count, size); }"
            , "void f(uint32_t n) {"
            , "    struct pollfd *p = (struct pollfd *)my_valloc(n, sizeof(struct pollfd));"
            , "    if (p == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < n; ++i) { p[i].fd = -1; }"
            , "    free(p);"
            , "}"
            ] `shouldBeShort` []

        it "doesn't ask for a length of 0 before it knows the callers" $
            filesSizeErrorsIn (ClosedExcept (Set.fromList ["f"])) [("test.c",
                [ "GNU_ALLOC_SIZE(1) void *_Nullable my_alloc(uint32_t size);"
                , "void *my_alloc(uint32_t size) { return malloc(size); }"
                , "static uint8_t *_Nullable dup(const uint8_t *_Nullable data, size_t data_size) {"
                , "    if (data == nullptr || data_size == 0) { return nullptr; }"
                , "    uint8_t *copy = (uint8_t *)my_alloc(data_size);"
                , "    if (copy != nullptr) { memcpy(copy, data, data_size); }"
                , "    return copy;"
                , "}"
                , "void f(const uint8_t data[_Nonnull], uint16_t length) { free(dup(data, length)); }"
                ])] `shouldReturn` []

    describe "a byte count with extra room that's kept in a variable" $ do
        let code size count =
                [ "typedef struct Pkt { uint32_t len; uint32_t data[1]; } Pkt;"
                , "void f(" <> count <> " n) {"
                , "    const " <> size <> " size = sizeof(Pkt) + n * sizeof(uint32_t);"
                , "    Pkt *p = (Pkt *)malloc(size);"
                , "    if (p == nullptr) { return; }"
                , "    for (uint32_t i = 0; i < n; ++i) { p->data[i] = 1; }"
                , "    free(p);"
                , "}"
                ]
        it "reports a variable that can't hold the count" $ do
            shouldBeReported (code "uint16_t" "uint16_t")
            shouldBeReported (code "uint32_t" "uint32_t")
            shouldBeReported (code "size_t" "uint64_t")

        it "accepts one that can" $ do
            code "uint32_t" "uint16_t" `shouldBeShort` []
            code "size_t" "uint32_t" `shouldBeShort` []

    describe "a struct with data behind it" $ do
        let code size limit =
                [ "typedef struct Msg { uint32_t len; uint32_t data_size; uint8_t data[]; } Msg;"
                , "Msg *_Nullable new_msg(uint32_t n) {"
                , "    const size_t size = " <> size <> ";"
                , "    Msg *msg = (Msg *)calloc(1, size);"
                , "    if (msg == nullptr) { return nullptr; }"
                , "    msg->data_size = n;"
                , "    return msg;"
                , "}"
                , "bool fill(Msg *_Nonnull msg, uint32_t offset, const uint8_t *_Nonnull data, uint16_t length) {"
                , "    if (" <> limit <> ") { return false; }"
                , "    memcpy(msg->data + offset, data, length);"
                , "    return true;"
                , "}"
                ]
            checked = "offset > msg->data_size || msg->data_size - offset < length"
        it "has as many bytes as were allocated for them" $ do
            code "sizeof(Msg) + n" checked `shouldBeShort` []
            code "sizeof(Msg) + n * sizeof(uint8_t)" checked `shouldBeShort` []

        it "doesn't have more" $ do
            shouldBeReported (code "sizeof(Msg)" checked)
            shouldBeReported (code "sizeof(Msg) + n - 1" checked)
            shouldBeReported (code "n" checked)

        it "reports writes past them" $ do
            shouldBeReported (code "sizeof(Msg) + n" "offset > msg->data_size")
            shouldBeReported (code "sizeof(Msg) + n" "offset > msg->data_size || msg->data_size < length")

        it "reports a count that a narrower type cuts off" $
            shouldBeReported
                [ "typedef struct Msg { uint32_t len; uint8_t data[]; } Msg;"
                , "void f(uint32_t n) { const uint32_t size = sizeof(Msg) + n; Msg *msg = (Msg *)malloc(size); if (msg == nullptr) { return; } memset(msg->data, 0, n); free(msg); }"
                ]

    describe "a conditional with a signed and an unsigned side" $ do
        let code a b = [ "uint8_t f(bool c) { const uint8_t b[4] = {0}; const uint32_t i = c ? " <> a <> " : " <> b <> "; return b[i]; }" ]
        it "converts both sides to the common type" $ do
            shouldBeReported (code "-1" "0U")
            shouldBeReported [ "uint8_t f(const uint8_t b[_Nonnull 4], bool c) { const int64_t i = (int64_t)(c ? -1 : 0U) + 1; return b[i]; }" ]

        it "accepts sides that fit in it" $
            code "3" "0U" `shouldBeShort` []

    describe "a comparison of a negative number with an unsigned one" $ do
        it "doesn't take the comparison of two constants as numbers" $ do
            shouldBeReported [ "uint8_t f(uint32_t n) { const uint8_t b[4] = {0}; if (-1 < 4U) { return 0; } return b[n]; }" ]
            shouldBeReported
                [ "typedef enum Kind { KIND_NONE = -1, KIND_A } Kind;"
                , "uint8_t f(uint32_t n) { const uint8_t b[4] = {0}; if (KIND_NONE >= sizeof(uint32_t)) { return b[n]; } return 0; }"
                ]

        it "still skips code behind a constant condition" $
            [ "uint8_t f(uint32_t n) { const uint8_t b[4] = {0}; if (-1 < 4) { return 0; } return b[n]; }" ] `shouldBeShort` []

        it "converts the numbers that a flag was made from" $ do
            let code check =
                    [ "void f(int n) {"
                    , "    uint8_t b[8] = {0};"
                    , "    if (n > 15" <> check <> ") { return; }"
                    , "    const bool low = n < 8U;"
                    , "    if (low) { return; }"
                    , "    b[n - 8] = 1;"
                    , "}"
                    ]
            shouldBeReported (code "")
            code " || n < 0" `shouldBeShort` []

    describe "a function whose return type cuts off its result" $ do
        let atLeast ret body =
                [ "static " <> ret <> " next(uint32_t x) { " <> body <> " }"
                , "void f(uint32_t n) { uint8_t b[8] = {0}; const " <> ret <> " k = next(n); if (k >= 8) { return; } b[n] = 1; }"
                ]
        it "doesn't return at least its argument" $ do
            shouldBeReported (atLeast "uint8_t" "return x;")
            shouldBeReported (atLeast "uint8_t" "const uint32_t y = x + 0; return y;")
            atLeast "uint32_t" "return x;" `shouldBeShort` []

        it "may return 0 without having succeeded" $ do
            let code k =
                    [ "static uint8_t init(uint32_t *_Nonnull o, uint32_t v) { if (v == " <> k <> ") { return v; } *o = 3; return 0; }"
                    , "uint8_t f(uint32_t v) { const uint8_t b[8] = {0}; uint32_t i = 100; if (init(&i, v)) { return 0; } return b[i]; }"
                    ]
            shouldBeReported (code "256")
            code "1" `shouldBeShort` []

        it "cuts off a sum with a constant of a wider type" $ do
            let code k =
                    [ "#define BIG_K " <> k
                    , "static uint32_t add(uint32_t x) { return x + BIG_K; }"
                    , "uint8_t f(uint32_t n) { const uint8_t b[8] = {0}; const uint32_t k = add(n); return b[k]; }"
                    ]
            shouldBeReported (code "0x100000000")
            shouldBeReported (code "4")

    describe "integer types on the way through a lookup table" $ do
        let table ids ret param =
                [ "typedef struct Table { uint32_t n; uint32_t keys[1024]; " <> ids <> " ids[1024]; } Table;"
                , "static " <> ret <> " table_find(const Table *_Nonnull t, uint32_t key) {"
                , "    for (uint32_t i = 0; i < t->n && i < 1024; ++i) { if (t->keys[i] == key) { return t->ids[i]; } }"
                , "    return -1;"
                , "}"
                , "static bool table_add(Table *_Nonnull t, uint32_t key, " <> param <> " id) {"
                , "    if (t->n >= 1024) { return false; }"
                , "    t->keys[t->n] = key; t->ids[t->n] = id; ++t->n;"
                , "    return true;"
                , "}"
                , "typedef struct Item { int x; } Item;"
                ]
            items ty =
                [ "typedef struct Items { Item *_Nullable items; " <> ty <> " items_capacity; Table lookup; } Items;"
                , "Items *_Nullable make(void) { return (Items *)calloc(1, sizeof(Items)); }"
                ]
            get local = [ "int get(const Items *_Nonnull s, uint32_t key) { const " <> local <> " i = table_find(&s->lookup, key); if (i == -1 || s->items == nullptr) { return 0; } return s->items[i].x; }" ]
            index ids ret param local = table ids ret param ++ items "uint32_t" ++ get local ++
                [ "static int grow(Items *_Nonnull s, uint32_t num) {"
                , "    if (num <= s->items_capacity) { return 0; }"
                , "    Item *tmp = (Item *)calloc(num, sizeof(Item));"
                , "    if (tmp == nullptr) { return -1; }"
                , "    free(s->items); s->items = tmp; s->items_capacity = num;"
                , "    return 0;"
                , "}"
                , "int add(Items *_Nonnull s, uint32_t key, uint32_t index) {"
                , "    if (index >= 1000 || grow(s, index + 1) == -1 || !table_add(&s->lookup, key, (int)index)) { return -1; }"
                , "    return 0;"
                , "}"
                ]
            capacity change = table "int" "int" "int" ++ items "uint8_t" ++ get "int" ++
                [ "bool add(Items *_Nonnull s, uint32_t key, uint8_t index) { if (index >= s->items_capacity) { return false; } return table_add(&s->lookup, key, index); }"
                , "void grow(Items *_Nonnull s) {"
                , "    " <> change
                , "    Item *tmp = (Item *)calloc(s->items_capacity, sizeof(Item));"
                , "    if (tmp == nullptr) { abort(); }"
                , "    free(s->items); s->items = tmp;"
                , "}"
                ]
        it "reports an index that one of them can't hold" $ do
            shouldBeReported (index "int8_t" "int" "int" "int")
            shouldBeReported (index "int" "int8_t" "int" "int")
            shouldBeReported (index "int" "int" "int8_t" "int")
            shouldBeReported (index "int" "int" "int" "int8_t")

        it "accepts types that can" $ do
            index "int" "int" "int" "int" `shouldBeShort` []
            index "int" "int64_t" "int" "int64_t" `shouldBeShort` []

        it "reports a length that wraps around to a smaller one" $ do
            shouldBeReported (capacity "s->items_capacity += 100;")
            shouldBeReported (capacity "s->items_capacity = s->items_capacity + 100;")
            shouldBeReported (capacity "++s->items_capacity;")

        it "accepts one that can't wrap around" $ do
            capacity "if (s->items_capacity > 100) { return; } s->items_capacity += 100;" `shouldBeShort` []
            capacity "if (s->items_capacity == 255) { return; } ++s->items_capacity;" `shouldBeShort` []

    describe "a VLA with a negative length" $ do
        let code check = [ "void f(uint16_t n) { " <> check <> "VLA(uint8_t, b, n - 4); for (uint32_t i = 0; i + 4 < n; ++i) { b[i] = 0; } }" ]
        it "reports a length that can be negative" $
            shouldBeReported (code "")

        it "accepts one that's checked before" $
            code "if (n <= 4) { return; } " `shouldBeShort` []

    describe "a bit-field" $
        it "only keeps the bits that fit" $ do
            let code index =
                    [ "typedef struct Header { uint32_t pos : 3; uint8_t b[16]; } Header;"
                    , "uint8_t f(Header *_Nonnull h, uint32_t n) { h->pos = n; if (h->pos < 8) { return h->b[" <> index <> "]; } return 0; }"
                    ]
            shouldBeReported (code "n")
            code "h->pos" `shouldBeShort` []

    describe "an array that gets values calculated from its own elements" $ do
        let code store =
                [ "void f(uint32_t n) {"
                , "    uint8_t b[4] = {0};"
                , "    uint32_t a[2] = {0};"
                , "    uint32_t x = 0;"
                , "    for (uint32_t i = 0; i < n; ++i) { x = a[0]; a[0] = " <> store <> "; }"
                , "    b[a[0]] = 1;"
                , "}"
                ]
        it "ends when another variable is in between" $
            shouldBeReported (code "x + 1")

        it "still knows elements that only move" $
            code "x" `shouldBeShort` []

    describe "a call that changes what the same statement reads" $ do
        let set = "static uint8_t set(uint32_t *_Nonnull i, uint32_t v) { *i = v; return 1; }"
            code v body = [ set, "static uint8_t two(uint8_t a, uint8_t b) { return a ^ b; }", "uint8_t f(void) { uint8_t b[8] = {0}; uint32_t i = 0; " <> T.replace "V" v body <> " }" ]
            field v body =
                [ "typedef struct Box { uint32_t n; uint8_t b[8]; } Box;"
                , "static uint8_t set(Box *_Nonnull x) { x->n = " <> v <> "; return 1; }"
                , "static uint8_t two(uint8_t a, uint8_t b) { return a ^ b; }"
                , "uint8_t f(Box *_Nonnull x) { if (x->n >= 8) { return 0; } " <> body <> " }"
                ]
        it "reports an operand that may be read after the call" $ do
            mapM_ (\body -> do shouldBeReported (code "100" body); code "7" body `shouldBeShort` [])
                [ "const uint8_t r = set(&i, V) ^ b[i]; return r;"
                , "return two(set(&i, V), b[i]);"
                , "return two(b[i], set(&i, V));"
                , "b[i] = set(&i, V); return b[0];"
                ]
            mapM_ (\body -> do shouldBeReported (field "9" body); field "7" body `shouldBeShort` [])
                [ "const uint8_t r = set(x) ^ x->b[x->n]; return r;"
                , "x->b[x->n] = set(x); return 0;"
                ]

        it "reports an operand that may be read before the call" $ do
            let sub' v = [ set, "uint8_t f(void) { uint8_t b[8] = {0}; uint32_t i = 100; const uint32_t k = i + set(&i, " <> v <> "); return b[k]; }" ]
            shouldBeReported (sub' "0")

        it "reports a value read after the call in the condition" $ do
            mapM_ (\body -> do shouldBeReported (code "100" body); code "7" body `shouldBeShort` [])
                [ "return b[set(&i, V) == 1 ? i : 0];" ]
            let get v =
                    [ set
                    , "static uint32_t get(void) { uint32_t i = 0; return set(&i, " <> v <> ") == 1 ? i : 0; }"
                    , "uint8_t f(void) { const uint8_t b[8] = {0}; return b[get()]; }"
                    ]
            shouldBeReported (get "100")
            get "7" `shouldBeShort` []

        it "keeps the order that && gives" $
            code "7" "return set(&i, V) == 1 && b[i] == 0;" `shouldBeShort` []

    describe "one-past-the-end pointers passed to callees" $ do
        let foo = [ "typedef struct Foo { int v; } Foo;", "static void put(Foo *_Nonnull p) { p->v = 1; }" ]
            bytes body = [ "static void put(uint8_t *_Nonnull p) { " <> body <> " }" ]
            array n = "Foo a[2]; for (uint32_t i = 0; i " <> n <> " 2; ++i) { put(&a[i]); }"
            heap size pass = "Foo *a = (Foo *)" <> size <> "; if (a == nullptr) { return; } " <> pass <> " free(a);"
            f args body = [ "void f(" <> args <> ") { " <> body <> " }" ]
        it "reports a pointer that may be at the end" $ do
            shouldBeReported (foo ++ f "void" (array "<="))
            shouldBeReported (foo ++ f "uint32_t n" (heap "calloc(n, sizeof(Foo))" "put(&a[n]);"))
            mapM_ (\body -> shouldBeReported (bytes body ++ f "void" "uint8_t a[8]; put(&a[8]);"))
                ["*p = 1;", "p[0] = 1;", "uint8_t *q = p; *q = 1;", "memset(p, 0, 1);"]

        it "reports too little memory" $ do
            shouldBeReported (foo ++ f "void" (heap "malloc(1)" "put(a);"))
            shouldBeReported (foo ++ f "uint32_t n" (heap "calloc(n, sizeof(Foo))" "put(a);"))

        it "finds the use in another function" $
            shouldBeReported (foo ++ [ "static void through(Foo *_Nonnull p) { put(p); }" ] ++ f "void" "Foo a[2]; through(a + 2);")

        it "reports it where the pointer is stored" $
            shouldBeReported ([ "static void setp(uint8_t *_Nonnull *_Nonnull pp, uint8_t *_Nonnull a) { *pp = a; }" ]
                ++ f "void" "uint8_t a[8]; uint8_t *_Nonnull q = a; setp(&q, a + 8); *q = 1;")

        it "accepts pointers to something" $ do
            (foo ++ f "void" (array "<")) `shouldBeShort` []
            (foo ++ f "uint32_t n" (heap "calloc(n, sizeof(Foo))" "for (uint32_t i = 0; i < n; ++i) { put(&a[i]); }")) `shouldBeShort` []
            (foo ++ f "void" (heap "malloc(sizeof(Foo))" "put(a);")) `shouldBeShort` []

        it "accepts the end where it isn't used" $
            [ "static bool same(const uint8_t *_Nonnull p, const uint8_t *_Nonnull q) { return p == q; }"
            , "bool f(void) { const uint8_t a[8] = {0}; return same(a, a + 8); }"
            ] `shouldBeShort` []

        it "assumes that a pointer of unknown size points to something" $
            (foo ++ [ "typedef struct Box { Foo *_Nonnull p; } Box;", "void f(const Box *_Nonnull x) { put(x->p); }" ]) `shouldBeShort` []

        it "accepts the end with a count that keeps the function from using it" $ do
            let code arg =
                    [ "static int up(const uint8_t *_Nonnull d, uint32_t n) { if (n < 2) { return -1; } return d[0] + d[1]; }"
                    , "int f(const uint8_t data[_Nonnull], uint16_t length) { return up(data, " <> arg <> "); }"
                    ]
            code "length" `shouldBeShort` []
            code "0" `shouldBeShort` []
            shouldBeReported (code "length + 1")

        it "doesn't take a length that may be 0 as the size of what's behind a pointer" $ do
            (bytes "*p = 1;" ++ f "uint8_t data[_Nonnull], uint16_t length" "put(data);") `shouldBeShort` []
            (foo ++ [ "static void fill(Foo *_Nonnull list, uint16_t max) { for (uint32_t i = 0; i < max; ++i) { put(&list[i]); } }" ]
                ++ f "void" "Foo a[4]; fill(a, 4);") `shouldBeShort` []
            [ "typedef struct Foo { int v; } Foo;"
              , "typedef struct List { Foo *_Nullable items; uint32_t num_items; Foo *_Nullable old; uint32_t num_old; } List;"
              , "static const Foo *_Nullable at(const List *_Nonnull l, uint32_t i, bool old) {"
              , "    if (l->items == nullptr || l->old == nullptr) { return nullptr; }"
              , "    if (old) { return i < l->num_old ? &l->old[i] : nullptr; }"
              , "    return i < l->num_items ? &l->items[i] : nullptr;"
              , "}"
              , "int f(const List *_Nonnull l, uint32_t i, bool old) { const Foo *p = at(l, i, old); return p == nullptr ? 0 : p->v; }"
              ] `shouldBeShort` []

        it "reports a pointer that was moved by the whole length" $ do
            let code ix =
                    [ "typedef struct Foo { int v; } Foo;"
                    , "typedef struct List { Foo *_Nullable items; uint32_t num_items; } List;"
                    , "static void put(Foo *_Nonnull p) { p->v = 1; }"
                    , "void f(const List *_Nonnull l) { if (l->items == nullptr || l->num_items == 0) { return; } put(&l->items[" <> ix <> "]); }"
                    ]
            shouldBeReported (code "l->num_items")
            code "l->num_items - 1" `shouldBeShort` []

        it "asks the callers for more where a parameter is moved by a fixed number" $ do
            let code n = [ "static void put(uint8_t *_Nonnull p) { *p = 1; }", "static void next(uint8_t *_Nonnull p) { put(p + 1); }", "void f(void) { uint8_t a[" <> n <> "]; next(a); }" ]
            shouldBeReported (code "1")
            code "2" `shouldBeShort` []

        it "reports the end in an array of pointers or as a result" $ do
            shouldBeReported (f "void" "uint8_t a[8]; uint8_t *_Nonnull q[2] = {a, a + 8}; *q[1] = 1;")
            f "void" "uint8_t a[8]; uint8_t *_Nonnull q[2] = {a, a + 7}; *q[1] = 1;" `shouldBeShort` []
            shouldBeReported
                [ "typedef struct Foo { int v; } Foo;"
                , "typedef struct List { Foo items[4]; uint32_t n; } List;"
                , "static Foo *_Nonnull at(List *_Nonnull l, uint32_t i) { return &l->items[i]; }"
                , "void f(void) { List l = {{{0}}}; at(&l, 4)->v = 1; }"
                ]

    describe "a count that goes up on one side of a check" $ do
        let code less =
                [ "typedef struct Info { uint32_t number; uint8_t id; } Info;"
                , "typedef struct Peer { Info last[8]; uint8_t num; } Peer;"
                , "static int find_slot(uint32_t number, const Peer *_Nonnull peer) {"
                , "    uint8_t i;"
                , "    for (i = 0; i < peer->num; ++i) {"
                , "        if (number > peer->last[i].number) { break; }"
                , "        if (number == peer->last[i].number) { return -1; }"
                , "    }"
                , "    return i;"
                , "}"
                , "void f(uint32_t number, Peer *_Nonnull peer) {"
                , "    if (peer->num > 8) { return; }"
                , "    const int slot = find_slot(number, peer);"
                , "    if (slot < 0 || slot >= 8) { return; }"
                , "    if (peer->num < 8) { ++peer->num; }"
                , "    memmove(&peer->last[slot + 1], &peer->last[slot], (peer->num - " <> less <> " - slot) * sizeof(Info));"
                , "}"
                ]
        it "stays above the index on both sides" $
            code "1" `shouldBeShort` []

        it "reports a length that may be negative" $
            shouldBeReported (code "2")

        it "knows that a counter ends at a limit read from memory" $
            [ "typedef struct Peer { uint32_t last[255]; uint8_t num; } Peer;"
            , "uint8_t f(const Peer *_Nonnull p, uint32_t v) {"
            , "    uint8_t i;"
            , "    for (i = 0; i < p->num; ++i) { if (p->last[i] == v) { break; } }"
            , "    assert(i <= p->num);"
            , "    return i;"
            , "}"
            ] `shouldBeShort` []

    describe "buffers set to null on one branch" $ do
        let code body =
                [ "typedef struct Lis { uint8_t *_Nullable e; uint32_t size; int k; } Lis;"
                , "void set(Lis *_Nonnull l, uint32_t n) { uint8_t *g = (uint8_t *)malloc(n); if (g == nullptr) { return; } free(l->e); l->e = g; l->size = n; }"
                , "void del(Lis *_Nonnull l) { " <> body <> " }"
                ]
        it "reports the length that is kept" $ do
            code "if (l->k == 0) { l->e = nullptr; }" `shouldBeShort` ["l->e vs l->size: has 0, up to 4294967295"]
            code "if (l->k == 0) { l->e = nullptr; l->size = 5; }" `shouldBeShort` ["l->e vs l->size: has 0, up to 4294967295"]
            code "for (int i = 0; i < l->k; ++i) { l->e = nullptr; }" `shouldBeShort` ["l->e vs l->size: has 0, up to 4294967295"]

        it "accepts a length set to 0 on that branch or after it" $
            mapM_ (\b -> code b `shouldBeShort` [])
                [ "if (l->k == 0) { free(l->e); l->e = nullptr; l->size = 0; } l->k = 2;"
                , "if (l->k == 0) { free(l->e); l->e = nullptr; } l->size = 0;" ]

    describe "callbacks and values that aren't always stored together" $ do
        let code more =
                [ "typedef uint8_t key_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Wty { key_cb *_Nullable cb; void *_Nullable obj; uint32_t key; } Wty;"
                , "static uint8_t h8(void *_Nullable obj, uint32_t key) { uint8_t b[8] = {0}; return b[key]; }"
                , "static uint8_t h99(void *_Nullable obj, uint32_t key) { uint8_t b[99] = {0}; return b[key]; }"
                , "static void reg(Wty *_Nonnull w, key_cb *_Nullable cb, void *_Nullable obj, uint32_t key) { w->cb = cb; w->obj = obj; w->key = key; }"
                , "uint8_t run(const Wty *_Nonnull w) { return w->cb == nullptr ? 0 : w->cb(w->obj, w->key); }"
                , "void one(Wty *_Nonnull w) { reg(w, h8, nullptr, 7); }"
                , "void two(Wty *_Nonnull w) { reg(w, h99, nullptr, 98); }"
                ] ++ more
            checked more = filesSizeErrorsIn (ClosedExcept (Set.fromList ["run", "one", "two", "three"])) [("test.c", code more)]
            reports more = checked more >>= (`shouldSatisfy` any ("index b[key]: has 8" `T.isPrefixOf`))
        it "reports a value stored on some paths only" $ do
            reports
                [ "static void some(Wty *_Nonnull w, key_cb *_Nullable cb, uint32_t key) { w->cb = cb; if (key == 5) { return; } w->key = key; }"
                , "void three(Wty *_Nonnull w) { some(w, h8, 5); }" ]
            reports
                [ "static void some(Wty *_Nonnull w, key_cb *_Nullable cb, uint32_t key) { if (w->key < key) { w->key = key; } w->cb = cb; }"
                , "void three(Wty *_Nonnull w) { some(w, h8, 2); }" ]

        it "reports a callback stored on some paths only" $
            reports
                [ "static void some(Wty *_Nonnull w, key_cb *_Nullable cb, uint32_t key, bool on) { w->key = key; if (on) { w->cb = cb; } }"
                , "void three(Wty *_Nonnull w) { some(w, h99, 50, false); }" ]

        it "reports a value stored in another object" $
            reports
                [ "static void both(Wty *_Nonnull w, Wty *_Nonnull o, key_cb *_Nullable cb, uint32_t key) { w->cb = cb; w->key = key; o->key = key; }"
                , "void three(Wty *_Nonnull w, Wty *_Nonnull o) { both(w, o, h99, 50); }" ]

        it "accepts them where they are" $
            checked
                [ "static void some(Wty *_Nonnull w, key_cb *_Nullable cb, uint32_t key, bool on) { if (key > 200) { return; } if (on) { w->cb = cb; w->key = key; } }"
                , "void three(Wty *_Nonnull w) { some(w, h8, 5, true); }" ] >>= (`shouldMatchList` [])

    describe "callbacks stored by calls through pointers" $ do
        let code more =
                [ "typedef uint8_t key_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Wty { key_cb *_Nullable cb; void *_Nullable obj; uint32_t key; } Wty;"
                , "static uint8_t h8(void *_Nullable obj, uint32_t key) { uint8_t b[8] = {0}; return b[key]; }"
                , "static uint8_t h99(void *_Nullable obj, uint32_t key) { uint8_t b[99] = {0}; return b[key]; }"
                , "static void reg(Wty *_Nonnull w, key_cb *_Nullable cb, void *_Nullable obj, uint32_t key) { w->cb = cb; w->obj = obj; w->key = key; }"
                , "uint8_t run(const Wty *_Nonnull w) { return w->cb == nullptr ? 0 : w->cb(w->obj, w->key); }"
                , "void one(Wty *_Nonnull w) { reg(w, h8, nullptr, 7); }"
                , "void two(Wty *_Nonnull w) { reg(w, h99, nullptr, 98); }"
                ] ++ more
            checked more = filesSizeErrorsIn (ClosedExcept (Set.fromList ["run", "one", "two", "three"])) [("test.c", code more)]
            table =
                [ "typedef void reg_cb(Wty *_Nonnull w, key_cb *_Nullable cb, void *_Nullable obj, uint32_t key);"
                , "typedef void mod_cb(Wty *_Nonnull w, uint32_t key);"
                , "typedef struct Oty { reg_cb *_Nonnull reg; mod_cb *_Nonnull mod; } Oty;"
                , "static void mod(Wty *_Nonnull w, uint32_t key) { w->key = key; }"
                , "static const Oty ops = {reg, mod};" ]
        it "reports values that are too big" $ do
            checked (table ++ [ "void three(Wty *_Nonnull w) { ops.reg(w, h8, nullptr, 12); }" ]) >>= (`shouldMatchList` ["index b[key]: has 8, 12..12"])
            checked (table ++ [ "void three(Wty *_Nonnull w) { ops.mod(w, 9); }" ]) >>= (`shouldMatchList` ["index b[key]: has 8, 9..9"])

        it "accepts the others" $
            checked (table ++ [ "void three(Wty *_Nonnull w) { ops.reg(w, h99, nullptr, 12); }" ]) >>= (`shouldMatchList` [])

    describe "a result that goes straight into another call" $ do
        it "is at most what the function was given" $
            [ "static int32_t done(int samples) { return samples < 0 ? -1 : samples * 1000; }"
            , "int32_t f(void *decoder, const uint8_t *data, int32_t length, int16_t pcm[_Nonnull 11520], int room) { if (room < 0) { return 0; } return done(opus_decode(decoder, data, length, pcm, 5760, 0)); }"
            ] `shouldBeShort` []

        it "may be too big if that is" $
            [ "static int32_t done(int samples) { return samples < 0 ? -1 : samples * 1000; }"
            , "int32_t f(void *decoder, const uint8_t *data, int32_t length, int16_t pcm[_Nonnull /*! room * 2 */], int room) { if (room < 0) { return 0; } return done(opus_decode(decoder, data, length, pcm, room, 0)); }"
            ] `shouldBeShort` ["overflow 0..2147483647000"]

    describe "a function that checks a struct" $ do
        it "tells the caller about each number if it returns true" $
            [ "typedef struct Msg { uint32_t len; uint32_t data_size; uint8_t data[]; } Msg;"
            , "static int sum(const uint8_t *_Nonnull p, uint32_t n) { int s = 0; for (uint32_t i = 0; i < n; ++i) { s = (s + p[i]) % 1000; } return s; }"
            , "static bool check(const Msg *_Nonnull m) { if (m->len <= 4 || m->len > m->data_size) { return false; } return true; }"
            , "int f(const Msg *_Nonnull m) { if (!check(m)) { return 0; } return sum(m->data + 4, m->len - 4); }"
            ] `shouldBeShort` []

        it "says nothing about it if it returns false" $
            [ "typedef struct Msg { uint32_t len; uint32_t data_size; uint8_t data[]; } Msg;"
            , "static int sum(const uint8_t *_Nonnull p, uint32_t n) { int s = 0; for (uint32_t i = 0; i < n; ++i) { s = (s + p[i]) % 1000; } return s; }"
            , "static bool check(const Msg *_Nonnull m) { if (m->len <= 4 || m->len > m->data_size) { return false; } return true; }"
            , "int f(const Msg *_Nonnull m) { if (check(m)) { return 0; } return sum(m->data + 4, m->len - 4); }"
            ] `shouldBeShort` ["sum#1 needs: has 0, up to 4294967295", "past m->data + 4: has 0, 4..4"]

        it "says nothing about it after a change" $
            [ "typedef struct Msg { uint32_t len; uint32_t data_size; uint8_t data[]; } Msg;"
            , "static int sum(const uint8_t *_Nonnull p, uint32_t n) { int s = 0; for (uint32_t i = 0; i < n; ++i) { s = (s + p[i]) % 1000; } return s; }"
            , "static bool check(const Msg *_Nonnull m) { if (m->len <= 4 || m->len > m->data_size) { return false; } return true; }"
            , "int f(Msg *_Nonnull m, uint32_t n) { if (!check(m)) { return 0; } m->len = n; return sum(m->data + 4, m->len - 4); }"
            ] `shouldBeShort` ["sum#1 needs: has 1, up to 4294967295"]

        it "doesn't say what only holds on one way" $
            [ "typedef struct Msg { uint32_t len; uint32_t data_size; uint8_t data[]; } Msg;"
            , "static int sum(const uint8_t *_Nonnull p, uint32_t n) { int s = 0; for (uint32_t i = 0; i < n; ++i) { s = (s + p[i]) % 1000; } return s; }"
            , "static bool check(const Msg *_Nonnull m) { if (m->data_size == 7) { return true; } if (m->len <= 4 || m->len > m->data_size) { return false; } return true; }"
            , "int f(const Msg *_Nonnull m) { if (!check(m)) { return 0; } return sum(m->data + 4, m->len - 4); }"
            ] `shouldBeShort` ["sum#1 needs: has 0, up to 4294967295", "past m->data + 4: has 0, 4..4"]

    describe "a buffer size in a comment" $ do
        let fill body =
                [ "static void fill(uint8_t p[_Nonnull /*! stride * rows */], size_t stride, uint16_t width, uint16_t rows)"
                , "{ " <> body <> " }"
                ]
            rowsOf = fill "for (uint16_t row = 0; row < rows; ++row) { memset(&p[(size_t)row * stride], 1, width); }"
            client body =
                [ "void client(uint8_t d[_Nonnull /*! w * h */], uint16_t w, uint16_t h);"
                , "void client(uint8_t *d, uint16_t w, uint16_t h) { " <> body <> " }"
                ]

        it "holds in the function and is checked in the calls" $ do
            (rowsOf ++ client "fill(d, w, w, h);") `shouldBeShort` []
            (rowsOf ++ client "uint8_t b[16] = {0}; fill(b, 4, 4, 4);") `shouldBeShort` []
            (rowsOf ++ client "uint8_t b[16] = {0}; fill(b, 4, 4, 5);") `shouldBeShort` ["fill#1 needs: has 16, up to 20"]
            (rowsOf ++ client "uint8_t b[16] = {0}; fill(b, w, w, h);") `shouldBeShort` ["fill#1 needs: has 16, up to 4294836225"]

        it "doesn't hold after a change of a number in it" $
            (fill "rows = rows + 1; for (uint16_t row = 0; row < rows; ++row) { memset(&p[(size_t)row * stride], 1, width); }" ++ client "fill(d, w, w, h);")
                `shouldBeShort` ["fill#1 needs: unknown, up to 4294836225"]

        it "is the same in an inner loop that doesn't change it" $
            (fill "for (uint16_t row = 0; row < rows; ++row) { uint8_t *line = &p[(size_t)row * stride]; for (uint16_t i = 0; i < width; ++i) { line[i] = 1; } }" ++ client "fill(d, w, w, h);")
                `shouldBeShort` []

        it "compares divisions" $ do
            let half size args =
                    rowsOf ++
                    [ "void client(uint8_t d[_Nonnull /*! " <> size <> " */], uint16_t w, uint16_t h);"
                    , "void client(uint8_t *d, uint16_t w, uint16_t h) { const uint16_t c = (uint16_t)((w + 1) / 2); fill(d, " <> args <> "); }"
                    ]
            half "((w + 1) / 2) * (h / 2)" "c, w / 2, h / 2" `shouldBeShort` []
            half "(w / 2) * (h / 2)" "c, w / 2, h / 2" `shouldBeShort` ["fill#1 needs: has 0, up to 1073709056"]

        it "is checked in calls through a function pointer" $ do
            let send n =
                    [ "typedef void frame_cb(void *_Nullable u, const int16_t pcm[_Nonnull /*! n * channels */], uint32_t n, uint8_t channels);"
                    , "void send(frame_cb *_Nonnull cb, void *_Nullable u, const int16_t pcm[_Nonnull /*! channels * n */], uint8_t channels, uint32_t n);"
                    , "void send(frame_cb *cb, void *u, const int16_t *pcm, uint8_t channels, uint32_t n) { cb(u, pcm, " <> n <> ", channels); }"
                    ]
            send "n" `shouldBeShort` []
            send "n + 1" `shouldBeShort` ["frame_cb#2 needs: has 0, up to 1095216660225"]

        it "can be larger than needed" $ do
            let more size =
                    [ "void use(uint8_t p[_Nonnull /*! w * h */], uint16_t w, uint16_t h);"
                    , "void client(uint8_t d[_Nonnull /*! " <> size <> " */], uint16_t w, uint16_t h);"
                    , "void client(uint8_t *d, uint16_t w, uint16_t h) { use(d, w, h); }"
                    ]
            more "w * h + h * (w / 2) + 1" `shouldBeShort` []
            -- The division can be negative.
            more "w * h + h * ((w - 3) / 2)" `shouldBeShort` ["use#1 needs: has 0, up to 4294836225"]

    describe "the planes of a picture" $ do
        let encode needsNew size plane =
                [ "static void copy(uint8_t dst[_Nonnull /*! stride * rows */], size_t stride, uint16_t width, uint16_t rows)"
                , "{ for (uint16_t row = 0; row < rows; ++row) { memset(&dst[row * stride], 1, width); } }"
                , "typedef struct Session { vpx_image_t frame; bool allocated; } Session;"
                , "bool encode(Session *_Nonnull vc, uint16_t width, uint16_t height)"
                , "{"
                , "    if (" <> needsNew <> ") {"
                , "        if (vc->allocated) { vpx_img_free(&vc->frame); vc->allocated = false; }"
                , "        if (vpx_img_alloc(&vc->frame, VPX_IMG_FMT_I420, " <> size <> ", 1) == nullptr) { return false; }"
                , "        vc->allocated = true;"
                , "    }"
                , "    vpx_image_t *img = &vc->frame;"
                , "    copy(" <> plane <> ");"
                , "    return true;"
                , "}"
                ]
            check = "!vc->allocated || vc->frame.d_w != width || vc->frame.d_h != height"
            luma = "img->planes[VPX_PLANE_Y], (size_t)img->stride[VPX_PLANE_Y], width, height"
            tooShort = ["copy#1 needs: unknown, up to 140735340806145"]
            tooWide = ["memset#1 vs #3: unknown, up to 65535"]

        it "have as many bytes as the stride and the rows say" $ do
            encode check "width, height" luma `shouldBeShort` []
            encode check "width, height" "img->planes[VPX_PLANE_U], (size_t)img->stride[VPX_PLANE_U], (uint16_t)((width + 1) / 2), (uint16_t)((height + 1) / 2)" `shouldBeShort` []

        it "have the size that we asked for" $ do
            encode check "height, width" luma `shouldBeShort` (tooShort ++ tooWide)
            encode "!vc->allocated || vc->frame.d_w != width" "width, height" luma `shouldBeShort` tooShort
            encode "!vc->allocated || vc->frame.d_h != height" "width, height" luma `shouldBeShort` tooWide

        it "are smaller for the colours" $ do
            encode check "width, height" "img->planes[VPX_PLANE_U], (size_t)img->stride[VPX_PLANE_U], (uint16_t)((width + 1) / 2), height" `shouldBeShort` tooShort
            encode check "width, height" "img->planes[VPX_PLANE_U], (size_t)img->stride[VPX_PLANE_U], width, (uint16_t)((height + 1) / 2)" `shouldBeShort` tooWide

        it "don't have the stride of another plane" $
            encode check "width, height" "img->planes[VPX_PLANE_U], (size_t)img->stride[VPX_PLANE_Y], (uint16_t)((width + 1) / 2), (uint16_t)((height + 1) / 2)"
                `shouldBeShort` ["copy#1 needs: unknown, up to 70368744144896"]

    describe "a field in the size of a buffer" $
        it "has the values that we store in it" $ do
            let send most =
                    [ "typedef struct Decoder { uint8_t channels; } Decoder;"
                    , "typedef void frame_cb(const int16_t pcm[_Nonnull /*! n * channels */], uint32_t n, uint8_t channels);"
                    , "static void setup(Decoder *_Nonnull d, uint8_t c) { if (c < 1 || c > " <> most <> ") { return; } d->channels = c; }"
                    , "static void decoded(const Decoder *_Nonnull d, frame_cb *_Nonnull cb, uint32_t n) { int16_t b[200] = {0}; if (n <= 100) { cb(b, n, d->channels); } }"
                    , "void f(frame_cb *_Nonnull cb, uint8_t c, uint32_t n) { Decoder d = {0}; setup(&d, c); decoded(&d, cb, n); }"
                    ]
            send "2" `shouldBeShort` []
            send "3" `shouldBeShort` ["frame_cb#1 needs: has 200, up to 300"]

    describe "two pointers to numbers" $ do
        let use =
                [ "static void use(uint16_t *_Nonnull len, uint16_t *_Nonnull count)"
                , "{ uint8_t buf[5] = {0}; *len = 4; *count = 9; buf[*len] = 1; }"
                ]
            client body = [ "void client(uint16_t n) { uint16_t a = n; uint16_t b = n; " <> body <> " }" ]
            same = ["index buf[*len]: has 5, 0..65535"]

        it "are different if all calls pass different variables" $ do
            (use ++ client "use(&a, &b);") `shouldBeShort` []
            (use ++ client "use(&a, &a);") `shouldBeShort` same
            (use ++ client "use(&a, &b); use(&b, &b);") `shouldBeShort` same
            (use ++ client "uint16_t *p = &a; use(p, &a);") `shouldBeShort` same

        it "may be the same in calls that we don't see" $ do
            (map (T.replace "static " "") use ++ client "use(&a, &b);") `shouldBeShort` same
            (use ++
             [ "typedef void use_cb(uint16_t *_Nonnull len, uint16_t *_Nonnull count);"
             , "static void through(use_cb *_Nonnull cb, uint16_t *_Nonnull x) { cb(x, x); }"
             ] ++ client "use(&a, &b); through(use, &a);") `shouldBeShort` same

    describe "a limit for a number behind a pointer" $ do
        let add =
                [ "static bool add(uint8_t item, uint16_t length, uint16_t *_Nonnull packed_len)"
                , "{"
                , "    if (item == 3) { return true; }"
                , "    if (*packed_len + item > length) { return false; }"
                , "    *packed_len += item;"
                , "    return true;"
                , "}"
                ]
            client start =
                [ "void client(const uint8_t *_Nonnull items, uint16_t n)"
                , "{"
                , "    uint8_t buf[50] = {0};"
                , "    uint16_t len = " <> start <> ";"
                , "    if (!add(items[0], 50, &len)) { return; }"
                , "    if (len > 0) { buf[len - 1] = 1; }"
                , "}"
                ]

        it "still holds after a call that keeps it" $
            (add ++ client "0") `shouldBeShort` []

        it "doesn't hold if it didn't before the call" $
            (add ++ client "60") `shouldBeShort` ["index buf[len - 1]: has 50, 59..314"]

        it "doesn't hold if the call can store something else" $
            (map (T.replace "{ return true; }" "{ *packed_len = 60; return true; }") add ++ client "0") `shouldBeShort` ["index buf[len - 1]: has 50, 0..59"]

    describe "a call that is only made sometimes" $ do
        let inc = "static bool inc(uint16_t *_Nonnull x) { if (*x > 100) { return false; } *x += 3; return true; }"
            client size body =
                [ inc
                , "void client(bool a) { uint8_t buf[" <> size <> "] = {0}; uint16_t x = 0; " <> body <> " buf[x] = 1; }"
                ]
            twice size body =
                inc :
                ("static bool twice(bool a, uint16_t *_Nonnull x) { *x = 0; if (!inc(x)) { return false; } " <> body <> " }") :
                drop 1 (client size "if (!twice(a, &x)) { return; }")

        it "leaves the number alone where it isn't made" $ do
            client "4" "if (a && !inc(&x)) { return; }" `shouldBeShort` []
            client "3" "if (a && !inc(&x)) { return; }" `shouldBeShort` ["index buf[x]: has 3, 0..103"]
            client "4" "if (!(a || inc(&x))) { return; }" `shouldBeShort` []
            client "3" "if (!(a || inc(&x))) { return; }" `shouldBeShort` ["index buf[x]: has 3, 0..103"]

        it "comes after the call on the left side" $ do
            client "7" "if ((a && !inc(&x)) || !inc(&x)) { return; }" `shouldBeShort` []
            client "6" "if ((a && !inc(&x)) || !inc(&x)) { return; }" `shouldBeShort` ["index buf[x]: has 6, 3..103"]

        it "is made before the function returns" $ do
            twice "7" "return inc(x);" `shouldBeShort` []
            twice "6" "return inc(x);" `shouldBeShort` ["index buf[x]: has 6, 3..6"]
            twice "7" "return a || inc(x);" `shouldBeShort` []
            twice "6" "return a || inc(x);" `shouldBeShort` ["index buf[x]: has 6, 3..6"]

    describe "bytes next to a number behind another pointer" $ do
        let put =
                [ "static void as_bytes(uint8_t *_Nonnull out) { uint16_t v = 7; memcpy(&v, out, sizeof(uint16_t)); memcpy(out, &v, sizeof(uint16_t)); }"
                , "static void put(uint8_t *_Nonnull data, uint16_t size, uint16_t *_Nonnull len)"
                , "{ uint8_t buf[5] = {0}; if (size < 2) { return; } *len = 4; memset(data, 9, 2); buf[*len] = 1; }"
                ]
            client body = [ "void client(uint8_t *_Nonnull bytes, uint16_t size) { uint16_t len = 0; uint8_t mem[8] = {0}; as_bytes(mem); if (size < 8) { return; } " <> body <> " }" ]
            same = ["index buf[*len]: has 5, 0..65535"]

        it "are different if they come from the caller and the number is a local variable" $ do
            (put ++ client "put(bytes, 8, &len);") `shouldBeShort` []
            (put ++ client "put(bytes + 2, 6, &len);") `shouldBeShort` []
            (put ++ client "put(mem, 8, &len);") `shouldBeShort` []

        it "may be the same memory otherwise" $ do
            (put ++ client "put((uint8_t *)&len, 2, &len);") `shouldBeShort` same
            (put ++ client "put(bytes, 8, &len); put((uint8_t *)&len, 2, &len);") `shouldBeShort` same
            (put ++ client "bytes = (uint8_t *)&len; put(bytes, 2, &len);") `shouldBeShort` same

    describe "packets for libopus" $ do
        let decode check =
                [ "typedef struct Session { OpusDecoder *_Nonnull decoder; int16_t pcm[11520]; } Session;"
                , "int decode(Session *_Nonnull s, const uint8_t *_Nonnull data, uint32_t length)"
                , "{"
                , "    if (" <> check <> " || length > 1000) { return -1; }"
                , "    if (opus_packet_get_nb_channels(data + 4) != 1) { return -1; }"
                , "    const int n = opus_decode(s->decoder, data + 4, length - 4, s->pcm, 5760, 0);"
                , "    if (n > 0) { s->pcm[n - 1] = 0; }"
                , "    return n;"
                , "}"
                ]

        it "have as many bytes as we say" $
            decode "length <= 4" `shouldBeShort` []

        it "aren't empty where it reads the first byte" $
            decode "length < 4" `shouldBeShort` ["opus_packet_get_nb_channels#1 needs 1, has 0"]

    describe "a struct in a header that a client can't see" $ do
        let queue check =
                [ ("queue.h",
                    [ "typedef struct Pack { uint8_t *_Nullable data; uint16_t length; } Pack;"
                    , "typedef struct Queue { Pack *_Nullable pack; int n; } Queue;"
                    , "void queue_put(Queue *_Nonnull q, Pack *_Nonnull p);"
                    , "int queue_play(Queue *_Nonnull q);"
                    ])
                , ("queue.c",
                    [ "void queue_put(Queue *q, Pack *p) { q->pack = p; }"
                    , "int queue_play(Queue *q) { Pack *p = q->pack; if (p == nullptr || p->data == nullptr) { return 0; } return opus_packet_get_nb_channels(p->data); }"
                    ])
                , ("client.c",
                    [ "typedef struct Client { Queue q; int k; } Client;"
                    , "Client *client_new(void) { return (Client *)calloc(1, sizeof(Client)); }"
                    , "int client_add(Client *_Nonnull c, uint16_t length)"
                    , "{"
                    , "    if (" <> check <> ") { return -1; }"
                    , "    uint8_t *data = (uint8_t *)malloc(length);"
                    , "    if (data == nullptr) { return -1; }"
                    , "    Pack *p = (Pack *)calloc(1, sizeof(Pack));"
                    , "    if (p == nullptr) { free(data); return -1; }"
                    , "    p->length = length;"
                    , "    p->data = data;"
                    , "    queue_put(&c->q, p);"
                    , "    return queue_play(&c->q);"
                    , "}"
                    ])
                ]
            errors = filesSizeErrorsIn (ClosedExcept (Set.fromList ["client_new", "client_add"])) . queue

        it "only has the values that we store" $ do
            errors "length < 1" `shouldReturn` []
            errors "length > 1000" `shouldReturn` ["opus_packet_get_nb_channels#1 needs 1, has 0"]

    describe "BufferSize edge cases" $ do
        it "does not crash with Negative exponent on empty shift-count ranges" $ do
            rangeArith C.BopRsh (Range (Just 1) (Just 1)) (Range (Just 0) (Just (-1))) `shouldBe` unknownRange
            rangeArith C.BopLsh (Range (Just 1) (Just 1)) (Range (Just 0) (Just (-1))) `shouldBe` unknownRange

        it "recognises standard C short, signed/unsigned char, and long unsigned int" $ do
            let expected =
                    [ "short", "short int", "signed short", "signed short int"
                    , "unsigned short", "unsigned short int"
                    , "signed char", "unsigned char", "long unsigned int"
                    ]
            filter (`Map.notMember` intTypes) expected `shouldBe` []

        it "tracks ConstDefn top-level initialised global structs in initialisedFields" $ do
            errs <- sizeErrors
                [ "typedef struct Holder { const char *buf; } Holder;"
                , "static const Holder g_holder = { \"a\" };"
                , "static void set_big(Holder *_Nonnull h, const char big[100]) { h->buf = big; }"
                , "char bug(void) { return g_holder.buf[50]; }"
                ]
            errs `shouldSatisfy` any ("g_holder.buf[50]" `T.isInfixOf`)

        it "uses fPointers before declared ctDims in exactSize after advancing an array parameter" $ do
            errs <- sizeErrors
                [ "static uint8_t read_first(const uint8_t *_Nonnull p) { return *p; }"
                , "uint8_t f(uint8_t a[10]) { a += 10; return read_first(a); }"
                ]
            errs `shouldSatisfy` any ("read_first#1" `T.isInfixOf`)

        it "treats unknownRange bool returns as potentially failing in keptOnFail" $ do
            errs <- sizeErrors
                [ "static bool maybe_shrink(const char **_Nonnull out, bool flag) {"
                , "    if (flag) { return false; }"
                , "    *out = \"a\";"
                , "    return ext_check(*out);"
                , "}"
                , "char caller(void) {"
                , "    char big[100] = { 0 };"
                , "    const char *p = big;"
                , "    if (maybe_shrink(&p, false)) { return 0; }"
                , "    return p[99];"
                , "}"
                ]
            errs `shouldSatisfy` any ("p[99]" `T.isInfixOf`)

        it "resolves array and pointer typedefs on parameters" $ do
            errs1 <- sizeErrors
                [ "typedef uint8_t Key[32];"
                , "void write_key(Key k) { k[31] = 1; }"
                , "void caller(void) { uint8_t small[4] = { 0 }; write_key(small); }"
                ]
            errs1 `shouldSatisfy` any ("write_key#1" `T.isInfixOf`)
            errs2 <- sizeErrors
                [ "typedef uint8_t *Ptr;"
                , "static uint8_t read_first(Ptr p) { return *p; }"
                , "uint8_t caller2(void) { uint8_t a[4] = { 0 }; return read_first(a + 4); }"
                ]
            errs2 `shouldSatisfy` any ("read_first#1" `T.isInfixOf`)

        it "decays array arithmetic in sizeof(arr + 1) to pointer size" $ do
            errs <- sizeErrors
                [ "uint8_t f(void) {"
                , "    uint8_t arr[32] = { 0 };"
                , "    uint8_t small[16] = { 0 };"
                , "    size_t n = sizeof(arr + 1);"
                , "    return small[n];"
                , "}"
                ]
            errs `shouldBe` []

        it "does not treat signed 1 << 31 as a positive 32-bit value" $ do
            errs <- sizeErrors
                [ "uint8_t f(void) {"
                , "    uint8_t buf[4] = { 0 };"
                , "    int32_t x = 1 << 31;"
                , "    if (x >= 0) { return buf[0]; }"
                , "    return buf[5];"
                , "}"
                ]
            errs `shouldSatisfy` any ("buf[5]" `T.isInfixOf`)

        it "accepts single-object sizeof(x) for opaque structs passed to byte buffers" $ do
            errsOk <- sizeErrors
                [ "typedef struct Opaque_State Opaque_State;"
                , "void clear_bytes(void *_Nonnull dst, size_t size) {"
                , "    memset(dst, 0, size);"
                , "}"
                , "void f(void) {"
                , "    Opaque_State state;"
                , "    clear_bytes(&state, sizeof(state));"
                , "}"
                ]
            errsOk `shouldBe` []
            errsBad <- sizeErrors
                [ "typedef struct Opaque_State Opaque_State;"
                , "typedef struct Other_State Other_State;"
                , "void clear_bytes(void *_Nonnull dst, size_t size) {"
                , "    memset(dst, 0, size);"
                , "}"
                , "void f(void) {"
                , "    Opaque_State state;"
                , "    clear_bytes(&state, sizeof(Other_State));"
                , "}"
                ]
            errsBad `shouldSatisfy` any ("clear_bytes#1" `T.isInfixOf`)

        it "tracks offset + size <= cap on sliding-window struct buffers" $ do
            errsOk <- sizeErrors
                [ "typedef struct Buf { uint8_t *_Nullable in; uint32_t in_size; uint32_t in_offset; uint32_t in_cap; } Buf;"
                , "void read_front(Buf *_Nonnull s, uint8_t *_Nonnull dst, uint32_t size) {"
                , "    uint32_t n = size < s->in_size ? size : s->in_size;"
                , "    if (n == 0) { return; }"
                , "    memcpy(dst, s->in + s->in_offset, n);"
                , "    s->in_offset += n;"
                , "    s->in_size -= n;"
                , "}"
                ]
            errsOk `shouldBe` []
            errsBad <- sizeErrors
                [ "typedef struct Buf { uint8_t *_Nullable in; uint32_t in_size; uint32_t in_offset; uint32_t in_cap; } Buf;"
                , "void bad_advance(Buf *_Nonnull s) {"
                , "    if (s->in_cap < 10) { return; }"
                , "    s->in_offset += 1;"
                , "}"
                ]
            errsBad `shouldSatisfy` (not . null)

        it "preserves integer field ranges when an initialiser list sets only pointer fields" $ do
            errs <- sizeErrors
                [ "typedef struct Box { const void *_Nonnull ctx; uint16_t count; } Box;"
                , "static void set_count(Box *_Nonnull b, uint16_t n) {"
                , "    if (n <= 10) { b->count = n; }"
                , "}"
                , "uint8_t use_box(const void *_Nonnull ctx, uint16_t n) {"
                , "    Box b = { ctx };"
                , "    set_count(&b, n);"
                , "    uint8_t arr[11] = { 0 };"
                , "    return arr[b.count];"
                , "}"
                ]
            errs `shouldBe` []

        it "accepts zero-count struct array initialisers for capacity/count pairs without an offset field" $ do
            errs <- sizeErrors
                [ "typedef struct Arr { uint8_t *_Nullable data; uint32_t capacity; uint32_t count; } Arr;"
                , "void make_arr(void) {"
                , "    uint8_t *p = (uint8_t *)malloc(8);"
                , "    if (p == nullptr) { return; }"
                , "    Arr a[1] = { { p, 8, 0 } };"
                , "    free(a[0].data);"
                , "}"
                ]
            errs `shouldBe` []

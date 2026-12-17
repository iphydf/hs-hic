{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.NullabilitySpec (spec) where

import           Data.Fix                         (Fix (..))
import qualified Data.Set                         as Set
import           Data.Text                        (Text)
import qualified Data.Text                        as T
import           GHC.Stack                        (HasCallStack)
import qualified Language.Cimple                  as C
import           Language.Hic.Core.AstUtils       (getParamName)
import           Language.Hic.Core.Errors         (ErrorInfo (..), NullUse (..),
                                                   TypeError (..))
import           Language.Hic.Refined.BufferSize  (World (..),
                                                   analyseBufferSizes,
                                                   analyseBufferSizesWith)
import           Language.Hic.Refined.Nullability (checkNullability)
import           Language.Hic.TestUtils           (mustParseNodes, wrapParamAt)
import           Test.Hspec

-- | Runs nullability checking on a single file and formats each error as
-- @"use what"@, prefixed with @"null "@ when the pointer is definitely null.
nullErrors :: HasCallStack => [Text] -> IO [Text]
nullErrors = nullErrorsOn id

describe' :: TypeError p -> Text
describe' (MayBeNull what use surely) = (if surely then "null " else "") <> useOf use <> " " <> what
  where
    useOf = \case
        Dereferenced   -> "deref"
        Offset         -> "offset"
        Called         -> "call"
        ArgumentOf f i -> f <> "#" <> T.pack (show i)
        StoredIn place -> "store " <> place
        ReturnedFrom f -> "return " <> f
        UsedBy f       -> "use " <> f
describe' e = T.pack (show e)

-- | Like 'nullErrors', assuming only the named functions can be called from
-- external code ('ClosedExcept').
nullErrorsIn :: HasCallStack => [Text] -> [Text] -> IO [Text]
nullErrorsIn outside code = do
    nodes <- mustParseNodes code
    let files = [("test.c", nodes)]
    return [ describe' (errType ei) | ei <- checkNullability (analyseBufferSizesWith (ClosedExcept (Set.fromList outside)) files) files ]

-- | Like 'nullErrors', transforming the parsed AST before analysis.
nullErrorsOn :: HasCallStack => ([C.Node (C.Lexeme Text)] -> [C.Node (C.Lexeme Text)]) -> [Text] -> IO [Text]
nullErrorsOn transform code = do
    nodes <- transform <$> mustParseNodes code
    let files = [("test.c", nodes)]
    return [ describe' (errType ei) | ei <- checkNullability (analyseBufferSizes files) files ]

shouldReport :: HasCallStack => [Text] -> [Text] -> Expectation
shouldReport code expected = nullErrors code >>= (`shouldMatchList` expected)

spec :: Spec
spec = describe "Nullability" $ do
    describe "what may be null" $ do
        it "reports dereferencing a nullable parameter" $
            [ "int f(const int *_Nullable p) { return *p; }"
            ] `shouldReport` ["deref p"]

        it "accepts dereferencing a nonnull parameter" $
            [ "int f(const int *_Nonnull p) { return *p; }"
            ] `shouldReport` []

        describe "pointer arithmetic" $ do
            it "reports pointer arithmetic on nullable or null pointers" $
                [ "const uint8_t *bad_plus(const uint8_t *_Nullable p) { return p + 1; }"
                , "const uint8_t *bad_minus(const uint8_t *_Nullable p) { return p - 1; }"
                , "void bad_inc(const uint8_t *_Nullable p) { ++p; }"
                , "void bad_dec(const uint8_t *_Nullable p) { --p; }"
                , "void bad_addeq(const uint8_t *_Nullable p) { p += 1; }"
                , "void bad_subeq(const uint8_t *_Nullable p) { p -= 1; }"
                , "const uint8_t *bad_null(void) { return (const uint8_t *)nullptr + 1; }"
                , "const uint8_t *ok_nonnull(const uint8_t *_Nonnull p) { return p + 1; }"
                ] `shouldReport`
                    [ "offset p", "offset p", "offset p", "offset p", "offset p", "offset p"
                    , "null offset (uint8_t const*)nullptr"
                    ]

        it "takes a pointer declared without either to be nullable" $
            [ "int f(const int *p) { return *p; }"
            ] `shouldReport` ["deref p"]

        it "reads fields declared in preprocessor branches" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Store {"
            , "#ifdef USE_FD"
            , "    int fd;"
            , "#else"
            , "    Watch *_Nonnull *_Nullable watches;"
            , "#endif /* USE_FD */"
            , "} Store;"
            , "void use(Watch *_Nonnull w);"
            , "void f(const Store *_Nonnull s) { if (s->watches != nullptr) { use(s->watches[0]); } }"
            ] `shouldReport` []

        it "reports a nullable field, but not a nonnull one" $
            [ "typedef struct Conn { int *_Nullable x; int *_Nonnull y; } Conn;"
            , "int f(const Conn *_Nonnull c) { return *c->y + *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "takes a function declared with a callback type to have that type's parameters" $
            [ "typedef struct Obj { int x; } Obj;"
            , "typedef int obj_cb(Obj *_Nonnull o, const int *_Nullable p);"
            , "static obj_cb handler;"
            , "static int handler(Obj *o, const int *p) { return o->x + *p; }"
            , "void reg(obj_cb *_Nullable *_Nonnull slot) { *slot = handler; }"
            ] `shouldReport` ["deref p"]

        it "takes a typedef said not to be null not to be" $
            [ "typedef uint8_t Key[32];"
            , "void use(const uint8_t key[_Nonnull 32]);"
            , "void f(const Key _Nonnull key) { use(key); }"
            , "void g(const Key _Nullable key) { use(key); }"
            ] `shouldReport` ["use#1 key"]

        it "takes a variable of a type named as an array to be an array" $
            [ "typedef uint8_t Key[32];"
            , "typedef Key Other_Key;"
            , "typedef struct Peer { Key key; } Peer;"
            , "void fill(uint8_t key[_Nonnull 32]);"
            , "void f(Peer *_Nonnull peer) { Key key; Other_Key other; fill(key); fill(other); fill(peer->key); }"
            ] `shouldReport` []

        it "takes a parameter of such a type to be a pointer that may be null" $
            [ "typedef uint8_t Key[32];"
            , "void fill(uint8_t key[_Nonnull 32]);"
            , "void f(Key key) { fill(key); }"
            ] `shouldReport` ["fill#1 key"]

        it "takes a local array of pointers that can't change, given only addresses, to hold none that are null" $
            [ "typedef struct Pair { int a; int b; } Pair;"
            , "int f(Pair *_Nonnull p, uint32_t j) { int *const fields[] = { &p->a, &p->b }; if (j >= 2) { return 0; } return *fields[j]; }"
            , "int g(int *_Nullable q) { int *const ptrs[] = { q }; return *ptrs[0]; }"
            ] `shouldReport` ["deref ptrs[0]"]

        it "takes what a function returns from its declaration" $
            [ "int *_Nullable get(void);"
            , "int *_Nonnull get_nonnull(void);"
            , "int f(void) { return *get_nonnull() + *get(); }"
            ] `shouldReport` ["deref get()"]

        it "knows addresses, arrays and strings aren't null" $
            [ "void use(const char *_Nonnull p);"
            , "void f(void) { char a[3]; char x; use(a); use(&x); use(\"\"); }"
            ] `shouldReport` []

        it "takes what an array is initialised with as its elements" $
            [ "void f(void) { uint8_t key[32] = {0}; key[0] = 1; }"
            ] `shouldReport` []

        it "knows the names C gives the file and function aren't null" $
            [ "void log_at(const char *_Nonnull file, const char *_Nonnull func);"
            , "void f(void) { log_at(__FILE__, __func__); }"
            ] `shouldReport` []

        it "follows locals from what they're given" $
            [ "int f(int *_Nonnull q, int *_Nullable r) { int *p = q; int *s = r; return *p + *s; }"
            ] `shouldReport` ["deref s"]

        it "reports calling a nullable function pointer" $
            [ "typedef void done_cb(void);"
            , "typedef struct Timer { done_cb *_Nullable done; } Timer;"
            , "void f(const Timer *_Nonnull t) { t->done(); }"
            ] `shouldReport` ["call t->done"]

        it "reports a pointer once, as it isn't null after it's dereferenced" $
            [ "void f(int *_Nullable p) { *p = 1; *p = 2; }"
            ] `shouldReport` ["deref p"]

        it "knows the strings in Windows' adapter list are arrays" $
            [ "int to_ip(const char *_Nonnull s);"
            , "int f(const IP_ADAPTER_INFO *_Nonnull adapter) { return to_ip(adapter->IpAddressList.IpAddress.String) + to_ip(adapter->IpAddressList.IpMask.String); }"
            ] `shouldReport` []

        it "knows what the cmp library says of its callbacks, which its header doesn't" $
            [ "typedef struct cmp_ctx_s cmp_ctx_t;"
            , "typedef bool cmp_reader(cmp_ctx_t *ctx, void *data, size_t limit);"
            , "typedef bool cmp_skipper(cmp_ctx_t *ctx, size_t count);"
            , "typedef size_t cmp_writer(cmp_ctx_t *ctx, const void *data, size_t count);"
            , "struct cmp_ctx_s { uint8_t error; void *buf; cmp_reader *read; cmp_skipper *skip; cmp_writer *write; };"
            , "void cmp_init(cmp_ctx_t *ctx, void *buf, cmp_reader *read, cmp_skipper *skip, cmp_writer *write);"
            , "size_t put(cmp_ctx_t *_Nonnull ctx, const uint8_t *_Nonnull b) { return ctx->write(ctx, b, 1); }"
            , "void init(cmp_ctx_t *_Nonnull ctx, cmp_reader *_Nonnull r, cmp_skipper *_Nonnull s) { cmp_init(ctx, nullptr, r, s, nullptr); }"
            ] `shouldReport` ["null cmp_init#5 nullptr"]

    describe "where it must not be" $ do
        it "reports a nullable argument to a nonnull parameter" $
            [ "void use(const int *_Nonnull p);"
            , "void f(const int *_Nullable p) { use(p); }"
            ] `shouldReport` ["use#1 p"]

        it "reports nullptr given to a nonnull parameter as null for sure" $
            [ "void use(const int *_Nonnull p);"
            , "void f(void) { use(nullptr); }"
            ] `shouldReport` ["null use#1 nullptr"]

        it "reports a nullable argument to a nonnull array parameter" $
            [ "void use(const uint8_t key[_Nonnull 32]);"
            , "void f(const uint8_t *_Nullable key) { use(key); }"
            ] `shouldReport` ["use#1 key"]

        it "accepts anything for a parameter declared without either" $
            [ "void use(const int *p);"
            , "void f(const int *_Nullable p) { use(p); }"
            ] `shouldReport` []

        it "reports storing nullptr in a nonnull field" $
            [ "typedef struct Conn { int *_Nonnull y; } Conn;"
            , "void f(Conn *_Nonnull c) { c->y = nullptr; }"
            ] `shouldReport` ["null store c->y nullptr"]

        it "reports returning a nullable pointer as nonnull" $
            [ "int *_Nonnull f(int *_Nullable p) { return p; }"
            ] `shouldReport` ["return f p"]

        it "reports a nullable argument for a callback's nonnull parameter" $
            [ "typedef void done_cb(int *_Nonnull p);"
            , "void f(done_cb *_Nonnull done, int *_Nullable p) { done(p); }"
            ] `shouldReport` ["done#1 p"]

    describe "what checks show" $ do
        it "accepts after an early return" $
            [ "int f(const int *_Nullable p) { if (p == nullptr) { return 0; } return *p; }"
            ] `shouldReport` []

        it "accepts inside a check" $
            [ "void use(const int *_Nonnull p);"
            , "void f(const int *_Nullable p) { if (p != nullptr) { use(p); } }"
            ] `shouldReport` []

        it "reports outside a check" $
            [ "void use(const int *_Nonnull p);"
            , "void f(const int *_Nullable p) { if (p != nullptr) { use(p); } use(p); }"
            ] `shouldReport` ["use#1 p"]

        it "reports where a check shows it's null" $
            [ "int f(const int *_Nullable p) { if (p == nullptr) { return *p; } return 0; }"
            ] `shouldReport` ["null deref p"]

        it "follows !, && and ||" $
            [ "int f(const int *_Nullable p, const int *_Nullable q) {"
            , "  if (!p || *p == 0) { return 0; }"
            , "  if (q != nullptr && *q == 0) { return *p; }"
            , "  return *p + *q;"
            , "}"
            ] `shouldReport` ["deref q"]

        it "follows a pointer as a condition" $
            [ "int f(const int *_Nullable p) { if (p) { return *p; } return 0; }"
            ] `shouldReport` []

        it "follows ?:" $
            [ "int f(const int *_Nullable p) { return p != nullptr ? *p : 0; }"
            ] `shouldReport` []

        it "follows an assert" $
            [ "int f(const int *_Nullable p) { assert(p != nullptr); return *p; }"
            ] `shouldReport` []

        it "knows a program that aborts goes no further" $
            [ "void abort(void);"
            , "int f(const int *_Nullable p) { if (p == nullptr) { abort(); } return *p; }"
            ] `shouldReport` []

        it "follows a loop down a list" $
            [ "typedef struct Node { struct Node *_Nullable next; int v; } Node;"
            , "int sum(const Node *_Nullable n) { int s = 0; while (n != nullptr) { s += n->v; n = n->next; } return s; }"
            ] `shouldReport` []

        it "accepts a checked field" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } return *c->x; }"
            ] `shouldReport` []

        it "accepts a checked element at an index read from memory, until what it's read from may change" $
            [ "typedef void handler_cb(const uint8_t *_Nonnull data);"
            , "typedef struct Table { handler_cb *_Nullable per_id[256]; int count; } Table;"
            , "void unlock(Table *_Nonnull t) { t->count = 0; }"
            , "void use(const uint8_t *_Nonnull data);"
            , "void f(Table *_Nonnull t, const uint8_t *_Nonnull data) { if (t->per_id[data[0]] == nullptr) { return; } t->per_id[data[0]](data); }"
            , "void g(Table *_Nonnull t, const uint8_t *_Nonnull data) { if (t->per_id[data[0]] == nullptr) { return; } unlock(t); t->per_id[data[0]](data); }"
            , "void h(Table *_Nonnull t, uint8_t *_Nonnull data) { if (t->per_id[data[0]] == nullptr) { return; } data[0] = 1; t->per_id[data[0]](data); }"
            , "void k(Table *_Nonnull t, const uint8_t *_Nonnull data) { if (t->per_id[data[0]] == nullptr) { return; } use(data); t->per_id[data[0]](data); }"
            ] `shouldReport` ["call t->per_id[data[0]]", "call t->per_id[data[0]]"]

    describe "what changes" $ do
        it "forgets a checked field after a call, which may change it" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "void touch(Conn *_Nonnull c);"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } touch(c); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "keeps a checked field across a call that only stores to another" $
            [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
            , "static void touch_y(Conn *_Nonnull c) { c->y = 1; }"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } touch_y(c); return *c->x; }"
            ] `shouldReport` []

        it "forgets a checked field across a call that stores to it, however deep" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "static void clear(Conn *_Nonnull c) { c->x = nullptr; }"
            , "static void outer(Conn *_Nonnull c) { clear(c); }"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } outer(c); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "keeps a checked callback across unlocking a mutex with the C library" $
            [ "typedef struct Mutex Mutex;"
            , "typedef void done_cb(int n);"
            , "typedef struct Timer { done_cb *_Nullable done; Mutex *_Nonnull mutex; } Timer;"
            , "static void timer_unlock(const Timer *_Nonnull t) { mutex_unlock(t->mutex); }"
            , "void fire(const Timer *_Nonnull t) { if (t->done == nullptr) { return; } timer_unlock(t); t->done(1); }"
            ] `shouldReport` []

        it "takes a store through a parameter to be to what the call gives it" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "static void set_ptr(int *_Nullable *_Nonnull out) { *out = nullptr; }"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } int *local = nullptr; set_ptr(&local); return *c->x; }"
            , "int g(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } set_ptr(&c->x); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "forgets an array's element across a call that writes through the array" $
            [ "typedef struct Conn { int *_Nullable ptrs[4]; } Conn;"
            , "static void clear_first(int *_Nullable *_Nonnull p) { *p = nullptr; }"
            , "int f(Conn *_Nonnull c) { if (c->ptrs[0] == nullptr) { return 0; } clear_first(c->ptrs); return *c->ptrs[0]; }"
            ] `shouldReport` ["deref c->ptrs[0]"]

        it "takes a function it can't see the body of to change anything" $
            [ "typedef struct Timer { int *_Nullable p; } Timer;"
            , "void elsewhere(int n);"
            , "int f(const Timer *_Nonnull t) { if (t->p == nullptr) { return 0; } elsewhere(1); return *t->p; }"
            ] `shouldReport` ["deref t->p"]

        it "takes a call through a pointer to be any of the program's functions it can be" $
            [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
            , "typedef void tick_cb(Conn *_Nonnull c);"
            , "void every(tick_cb *_Nonnull cb);"
            , "static void tick_y(Conn *_Nonnull c) { c->y = 1; }"
            , "static void tick_x(Conn *_Nonnull c) { c->x = nullptr; }"
            , "void start(void) { every(tick_y); every(tick_x); }"
            , "int f(Conn *_Nonnull c, tick_cb *_Nonnull cb) { if (c->x == nullptr) { return 0; } cb(c); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "takes allocating through the program's allocator to change nothing" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "typedef void *_Nullable memory_malloc_cb(void *_Nullable self, uint32_t size);"
            , "typedef struct Memory_Funcs { memory_malloc_cb *_Nonnull malloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "static void *_Nullable os_malloc(void *_Nonnull self, uint32_t size) { return malloc(size); }"
            , "static const Memory_Funcs os_memory_funcs = { os_malloc };"
            , "typedef void *_Nullable sort_alloc_cb(const void *_Nonnull object, uint32_t count);"
            , "void sort(sort_alloc_cb *_Nonnull alloc);"
            , "static void *_Nullable clearing_alloc(const void *_Nonnull object, uint32_t count) { const Conn *c = (const Conn *)object; ((Conn *)c)->x = nullptr; return nullptr; }"
            , "void g(void) { sort(clearing_alloc); }"
            , "void *_Nullable mem_balloc(const Memory *_Nonnull mem, uint32_t size) { return mem->funcs->malloc_callback(mem->user_data, size); }"
            , "int f(Conn *_Nonnull c, const Memory *_Nonnull mem) { if (c->x == nullptr) { return 0; } mem_balloc(mem, 1); return *c->x; }"
            ] `shouldReport` []

        it "takes a callback the program has none of to be the client's, which may change anything" $
            [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
            , "typedef void event_cb(int n);"
            , "int f(Conn *_Nonnull c, event_cb *_Nonnull cb) { if (c->x == nullptr) { return 0; } cb(1); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "takes a client's callback to change only what the functions the client may call change" $
            nullErrorsIn ["f", "set_y"]
                [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
                , "typedef void event_cb(int n);"
                , "void set_y(Conn *_Nonnull c) { c->y = 1; }"
                , "int f(Conn *_Nonnull c, event_cb *_Nonnull cb) { if (c->x == nullptr) { return 0; } cb(1); return *c->x; }"
                ] >>= (`shouldMatchList` [])

        it "takes a client's callback to change what a function the client may call changes" $
            nullErrorsIn ["f", "clear"]
                [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
                , "typedef void event_cb(int n);"
                , "void clear(Conn *_Nonnull c) { c->x = nullptr; }"
                , "int f(Conn *_Nonnull c, event_cb *_Nonnull cb) { if (c->x == nullptr) { return 0; } cb(1); return *c->x; }"
                ] >>= (`shouldMatchList` ["deref c->x"])

        it "takes a client's callback to call neither tox_iterate nor tox_kill" $
            nullErrorsIn ["f", "tox_iterate", "tox_kill"]
                [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
                , "typedef void event_cb(int n);"
                , "void tox_iterate(Conn *_Nonnull c) { c->x = nullptr; }"
                , "void tox_kill(Conn *_Nonnull c) { c->x = nullptr; }"
                , "int f(Conn *_Nonnull c, event_cb *_Nonnull cb) { if (c->x == nullptr) { return 0; } cb(1); return *c->x; }"
                ] >>= (`shouldMatchList` [])

        it "keeps a local across a call that may change anything" $
            [ "typedef void event_cb(int n);"
            , "int f(int *_Nullable p, event_cb *_Nonnull cb) { if (p == nullptr) { return 0; } cb(1); return *p; }"
            ] `shouldReport` []

        it "takes the log callback to change nothing of toxcore's" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "typedef void tox_log_cb(int level, const char *_Nonnull message);"
            , "int f(Conn *_Nonnull c, tox_log_cb *_Nonnull log) { if (c->x == nullptr) { return 0; } log(1, \"hi\"); return *c->x; }"
            ] `shouldReport` []

        it "takes the log callback by its 0.3.0 name too" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "typedef void tox_options_log_cb(int level, const char *_Nonnull message);"
            , "int f(Conn *_Nonnull c, tox_options_log_cb *_Nonnull log) { if (c->x == nullptr) { return 0; } log(1, \"hi\"); return *c->x; }"
            ] `shouldReport` []

        it "takes a function's name to be nonnull, also one the program doesn't declare" $
            [ "typedef int cmp_cb(const void *_Nonnull a, const void *_Nonnull b, unsigned long n);"
            , "void use(cmp_cb *_Nonnull cmp);"
            , "void f(void) { use(memcmp); }"
            ] `shouldReport` []

        it "takes a name stored to that the program doesn't declare to be no function" $
            [ "void f(void) { errno = 0; }"
            ] `shouldReport` []

        it "knows an object stored with a callback is there where the callback is" $
            [ "typedef int obj_cb(void *_Nonnull obj, int x);"
            , "typedef struct Conn { obj_cb *_Nullable cb; void *_Nullable cb_object; } Conn;"
            , "void conn_callback(Conn *_Nonnull c, obj_cb *_Nonnull cb, void *_Nonnull object) { c->cb = cb; c->cb_object = object; }"
            , "void conn_clear(Conn *_Nonnull c) { c->cb = nullptr; c->cb_object = nullptr; }"
            , "int f(Conn *_Nonnull c) { if (c->cb != nullptr) { return c->cb(c->cb_object, 1); } return 0; }"
            ] `shouldReport` []

        it "knows that for each struct of its own" $
            [ "typedef int obj_cb(void *_Nonnull obj, int x);"
            , "typedef struct Conn { obj_cb *_Nullable cb; void *_Nullable cb_object; } Conn;"
            , "typedef struct Other { obj_cb *_Nullable cb; } Other;"
            , "void conn_callback(Conn *_Nonnull c, obj_cb *_Nonnull cb, void *_Nonnull object) { c->cb = cb; c->cb_object = object; }"
            , "void other_callback(Other *_Nonnull o, obj_cb *_Nonnull cb) { o->cb = cb; }"
            , "int f(Conn *_Nonnull c) { if (c->cb != nullptr) { return c->cb(c->cb_object, 1); } return 0; }"
            ] `shouldReport` []

        let setter =
                [ "typedef int obj_cb(void *_Nonnull obj, int x);"
                , "typedef struct Conn { obj_cb *_Nullable cb; void *_Nullable cb_object; } Conn;"
                , "static void conn_callback(Conn *_Nonnull c, obj_cb *_Nullable cb, void *_Nullable object) { c->cb = cb; c->cb_object = object; }"
                , "int f(Conn *_Nonnull c) { if (c->cb != nullptr) { return c->cb(c->cb_object, 1); } return 0; }"
                , "int g(Conn *_Nonnull c) { obj_cb *const cb = c->cb; if (cb == nullptr) { return 0; } return cb(c->cb_object, 1); }"
                , "typedef struct Owner { Conn *_Nonnull c; int n; } Owner;"
                , "static int handler(void *_Nonnull obj, int x) { const Owner *o = (const Owner *)obj; return o->n + x; }"
                , "void start(Owner *_Nonnull o) { conn_callback(o->c, &handler, o); }"
                , "void stop(Owner *_Nonnull o) { conn_callback(o->c, nullptr, nullptr); }"
                ]
        it "knows that where every call stores an object that isn't null with a callback" $
            setter `shouldReport` []

        it "doesn't know that where a call may store an object that may be null with a callback" $
            (setter ++
            [ "void other(Owner *_Nonnull o, void *_Nullable obj) { conn_callback(o->c, &handler, obj); }"
            ]) `shouldReport` ["c->cb#1 c->cb_object", "cb#1 c->cb_object"]

        it "doesn't know that where the object is also stored on its own" $
            [ "typedef int obj_cb(void *_Nonnull obj, int x);"
            , "typedef struct Conn { obj_cb *_Nullable cb; void *_Nullable cb_object; } Conn;"
            , "void conn_callback(Conn *_Nonnull c, obj_cb *_Nonnull cb, void *_Nonnull object) { c->cb = cb; c->cb_object = object; }"
            , "void conn_drop(Conn *_Nonnull c) { c->cb_object = nullptr; }"
            , "int f(Conn *_Nonnull c) { if (c->cb != nullptr) { return c->cb(c->cb_object, 1); } return 0; }"
            ] `shouldReport` ["c->cb#1 c->cb_object"]

        it "knows what a call stores through an out-parameter where it returns what it returns then" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "static int get(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { if (p == nullptr) { return 0; } *out = p; return 1; }"
            , "int f(Pkt *_Nullable p) { Pkt *q = nullptr; const int ret = get(&q, p); if (ret == 1) { return q->x; } return 0; }"
            , "int g(Pkt *_Nullable p) { Pkt *q; if (get(&q, p) == 1) { return q->x; } return 0; }"
            , "int h(Pkt *_Nullable p) { Pkt *q; if (get(&q, p) != 0 && q->x == 1) { return 1; } return 0; }"
            , "int k(Pkt *_Nullable p) { Pkt *q = nullptr; const int ret = get(&q, p); if (ret == 0) { return q->x; } return 0; }"
            , "static int put(Pkt *_Nonnull *_Nonnull out, Pkt *_Nullable p) { if (p == nullptr) { return 0; } *out = p; return 1; }"
            , "int m(Pkt *_Nullable p) { Pkt *q = nullptr; if (put(&q, p) == 1 && q->x == 1) { return 1; } return 0; }"
            , "static int find(Pkt *_Nonnull *_Nonnull out, Pkt *_Nullable p, int n) { if (n < 0) { return -1; } if (p == nullptr) { return 0; } *out = p; return 1; }"
            , "int s(Pkt *_Nullable p, int n);"
            , "int s(Pkt *_Nullable p, int n) { Pkt *q; const int ret = find(&q, p, n); if (ret == -1) { return -1; } if (ret == 0) { return 0; } return q->x; }"
            , "static uint16_t take(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p, uint16_t n) { if (p == nullptr || n == 0) { return 0; } *out = p; return n; }"
            , "int t(Pkt *_Nullable p, uint16_t n);"
            , "int t(Pkt *_Nullable p, uint16_t n) { Pkt *q = nullptr; const uint16_t len = take(&q, p, n); if (len == 0) { return 0; } return q->x; }"
            ] `shouldReport` ["deref q"]

        it "knows what a call stores through an out-parameter it's given on" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "static int get(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { *out = nullptr; if (p == nullptr) { return -1; } *out = p; return 1; }"
            , "static int find(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { const int n = get(out, p); if (n < 1) { return -1; } return (*out)->x; }"
            , "int f(Pkt *_Nullable p) { Pkt *q; if (find(&q, p) == -1) { return 0; } return q->x; }"
            , "static int lose(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { const int n = get(out, p); *out = nullptr; if (n < 1) { return -1; } return 0; }"
            , "int g(Pkt *_Nullable p) { Pkt *q; if (lose(&q, p) == -1) { return 0; } return q->x; }"
            ] `shouldReport` ["deref q"]

        it "knows a store through an out-parameter on the way out doesn't change what a call stored before" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "static int get(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { if (p == nullptr) { return 0; } *out = p; return 1; }"
            , "void drop(Pkt *_Nullable q);"
            , "static int find(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p, int *_Nullable error) { const int n = get(out, p); Pkt *q = *out; if (n > 0) { q->x = 1; } if (n < 1) { drop(q); *out = nullptr; if (error != nullptr) { *error = 1; } return -1; } return n; }"
            , "int f(Pkt *_Nullable p) { Pkt *q; return find(&q, p, nullptr); }"
            ] `shouldReport` []

        it "knows a parameter a call found wasn't null where it returns what it returns then" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "static int check(const Pkt *_Nullable p) { if (p == nullptr) { return -1; } return 0; }"
            , "int f(const Pkt *_Nullable p) { if (check(p) == -1) { return 0; } return p->x; }"
            , "int g(const Pkt *_Nullable p) { const int r = check(p); if (r != 0) { return 0; } return p->x; }"
            , "int h(const Pkt *_Nullable p, const Pkt *_Nullable q) { const int r = check(p); p = q; if (r != 0) { return 0; } return p->x; }"
            , "int k(const Pkt *_Nullable p) { if (check(p) == 0) { return 0; } return p->x; }"
            ] `shouldReport` ["deref p", "deref p"]

        it "knows a local array only calls fill, with what they say isn't null, holds no nulls" $
            [ "typedef struct Watch { int x; } Watch;"
            , "typedef int wait_cb(void *_Nullable self, Watch *_Nonnull ready[_Nonnull], int max);"
            , "typedef struct Funcs { wait_cb *_Nonnull wait; } Funcs;"
            , "int run(const Funcs *_Nonnull funcs) { Watch *ready[4]; const int n = funcs->wait(nullptr, ready, 4); int t = 0; for (int i = 0; i < n; ++i) { t += ready[i]->x; } return t; }"
            , "int lost(const Funcs *_Nonnull funcs, Watch *_Nullable w) { Watch *ready[4]; const int n = funcs->wait(nullptr, ready, 4); ready[0] = w; int t = 0; for (int i = 0; i < n; ++i) { t += ready[i]->x; } return t; }"
            , "void fill(Watch *_Nullable ready[_Nonnull], int max);"
            , "int any(void) { Watch *ready[4]; fill(ready, 4); return ready[0]->x; }"
            ] `shouldReport` ["deref ready[i]", "deref ready[0]"]

        it "knows a getter's result is the field it gives each time it's called" $
            [ "typedef struct Opts { const uint8_t *_Nullable data; int type; } Opts;"
            , "const uint8_t *_Nullable opts_get_data(const Opts *_Nonnull o) { return o->data; }"
            , "int use(const uint8_t *_Nonnull d);"
            , "int f(const Opts *_Nonnull o) { if (opts_get_data(o) == nullptr) { return -1; } return use(opts_get_data(o)); }"
            ] `shouldReport` []

        it "knows a call compared in a condition as a variable it's kept in" $
            [ "typedef struct Ev { int x; } Ev;"
            , "typedef struct Evs { Ev *_Nullable events; uint32_t events_count; uint32_t events_capacity; } Evs;"
            , "uint32_t evs_size(const Evs *_Nullable evs) { return evs == nullptr ? 0 : evs->events_count; }"
            , "const Ev *_Nullable evs_get(const Evs *_Nullable evs, uint32_t index) { if (index >= evs_size(evs)) { return nullptr; } return &evs->events[index]; }"
            ] `shouldReport` []

        it "knows a copy of a place is null where the place is, and the other way round" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "typedef struct Box { Pkt *_Nullable p; } Box;"
            , "int f(Box *_Nonnull b) { Pkt *p = b->p; if (b->p == nullptr) { return 0; } return p->x; }"
            , "int g(Box *_Nonnull b) { Pkt *p = b->p; if (p == nullptr) { return 0; } return b->p->x; }"
            , "int h(Box *_Nonnull b, Pkt *_Nullable o) { Pkt *p = b->p; b->p = o; if (p == nullptr) { return 0; } return b->p->x; }"
            , "int k(Box *_Nonnull b, Box *_Nonnull c) { Pkt *p = b->p; b = c; if (p == nullptr) { return 0; } return b->p->x; }"
            ] `shouldReport` ["deref b->p", "deref b->p"]

        it "expands a macro to see what it calls" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "static void clear(Conn *_Nonnull c) { c->x = nullptr; }"
            , "#define CLEAR(c) clear(c)"
            , "int f(Conn *_Nonnull c) { if (c->x == nullptr) { return 0; } CLEAR(c); return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "expands a macro as it's defined where it's used" $
            [ "typedef struct Saved { int a; } Saved;"
            , "static int size(void) {"
            , "    int n = 0;"
            , "    const Saved *const s = nullptr;"
            , "#define MEMBER(n, x) do { n += sizeof(x); } while (0)"
            , "    MEMBER(n, s->a);"
            , "#undef MEMBER"
            , "    return n;"
            , "}"
            , "static int sum(const Saved *_Nonnull s) {"
            , "    int n = 0;"
            , "#define MEMBER(n, x) do { n += x; } while (0)"
            , "    MEMBER(n, s->a);"
            , "#undef MEMBER"
            , "    return n;"
            , "}"
            ] `shouldReport` []

        it "follows a check inside a macro" $
            [ "#define SET_ERROR(param, x) do { if (param != nullptr) { *param = x; } } while (0)"
            , "void f(int *_Nullable error) { SET_ERROR(error, 1); }"
            ] `shouldReport` []

        it "forgets a checked field after its object changes" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "int f(Conn *_Nonnull c, Conn *_Nonnull d) { if (c->x == nullptr) { return 0; } c = d; return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "forgets a checked field after a store to the same field elsewhere" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "int f(Conn *_Nonnull c, Conn *_Nonnull d) { if (c->x == nullptr) { return 0; } d->x = nullptr; return *c->x; }"
            ] `shouldReport` ["deref c->x"]

        it "keeps a checked field after a store to another" $
            [ "typedef struct Conn { int *_Nullable x; int *_Nullable y; } Conn;"
            , "int f(Conn *_Nonnull c, Conn *_Nonnull d) { if (c->x == nullptr) { return 0; } d->y = nullptr; return *c->x; }"
            ] `shouldReport` []

    describe "callbacks analysed once per place storing values with them" $ do
        let sockets cond =
                [ "typedef void handler_cb(void *_Nullable obj, uint32_t key);"
                , "typedef struct Watch { handler_cb *_Nullable handler; void *_Nullable obj; uint32_t key; } Watch;"
                , "typedef struct Server { int *_Nullable socks; uint16_t num_socks; int other[4]; } Server;"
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
                , "static void on_event(void *_Nullable obj, uint32_t key) {"
                , "  Server *s = (Server *)obj;"
                , "  if (s == nullptr) { return; }"
                , "  const uint32_t type = key >> 24;"
                , "  const uint32_t index = key & 16777215;"
                , "  if (type != 1) { return; }"
                , "  s->socks[index] = 1;"
                , "}"
                , "void server_listen(Server *_Nonnull s) {"
                , "  for (uint32_t i = 0; " <> cond <> "; ++i) { watch_add(on_event, s, ((uint32_t)1 << 24) | i); }"
                , "}"
                , "void server_other(Server *_Nonnull s, uint32_t i) { if (i < 4) { watch_add(on_event, s, ((uint32_t)2 << 24) | i); } }"
                ]
            checked = nullErrorsIn ["watch_run", "server_listen", "server_other"]
        it "knows what every copy of a callback reaching a statement knows" $
            checked (sockets "i < s->num_socks") >>= (`shouldMatchList` [])

        it "reports what a copy reaching it doesn't know" $
            checked (sockets "i < 8") >>= (`shouldMatchList` ["deref s->socks"])

    describe "buffers with lengths" $ do
        it "accepts a nullable buffer whose length is known to be at least 1" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            ] `shouldReport` []

        it "reports one whose length isn't" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { return data[0]; }"
            ] `shouldReport` ["deref data"]

        it "reports passing nullptr with a non-zero length to a nullable buffer parameter" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int bad(void) { return f(nullptr, 2); }"
            ] `shouldReport` ["null f#1 nullptr"]

        it "reports passing a nullable pointer with a non-zero length" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int bad(bool c, const uint8_t buf[_Nonnull 4]) { return f(c ? buf : nullptr, 2); }"
            ] `shouldReport` ["f#1 c ? buf : nullptr"]

        it "accepts passing nullptr when the length is 0" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int ok(void) { return f(nullptr, 0); }"
            ] `shouldReport` []

        it "accepts passing nullptr when a length variable is known to be 0" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int ok(uint16_t n) { if (n != 0) { return 0; } return f(nullptr, n); }"
            ] `shouldReport` []

        it "accepts forwarding a paired nullable buffer with its length or a shorter slice" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int ok1(const uint8_t *_Nullable data, uint16_t length) { return f(data, length); }"
            , "int ok2(const uint8_t *_Nullable data, uint16_t length, uint16_t off) { if (length == 0 || off > length) { return -1; } return f(data + off, length - off); }"
            ] `shouldReport` []

        it "reports offsetting a paired nullable buffer when its length may be 0" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int bad(const uint8_t *_Nullable data, uint16_t length, uint16_t off) { if (off > length) { return -1; } return f(data + off, length - off); }"
            ] `shouldReport` ["offset data"]

        it "reports forwarding a paired nullable buffer with an unrelated length" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int bad(const uint8_t *_Nullable data, uint16_t length, uint16_t other) { return f(data, other); }"
            ] `shouldReport` ["f#1 data"]

        it "accepts correlated ternary buffer and length arguments" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int ok1(bool c, const uint8_t buf[_Nonnull 4]) { return f(c ? buf : nullptr, c ? 2 : 0); }"
            , "int ok2(const uint8_t buf[_Nonnull 4], uint16_t n) { if (n > 4) { return -1; } return f(n > 0 ? buf : nullptr, n); }"
            , "int ok3(const uint8_t *_Nullable p, uint16_t n) { return f(p, p != nullptr ? n : 0); }"
            ] `shouldReport` []

        it "reports uncorrelated ternary buffer and length arguments" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length) { if (length < 2) { return -1; } return data[1]; }"
            , "int bad(bool c, bool d, const uint8_t buf[_Nonnull 4]) { return f(c ? buf : nullptr, d ? 2 : 0); }"
            ] `shouldReport` ["f#1 c ? buf : nullptr"]

        it "checks builtin buffer functions and function-pointer typedefs for null arguments" $
            [ "typedef int fn_cb(const uint8_t *_Nullable data, uint16_t length);"
            , "int bad_fn(fn_cb *_Nonnull cb) { return cb(nullptr, 2); }"
            , "int ok_fn(fn_cb *_Nonnull cb) { return cb(nullptr, 0); }"
            , "void bad_memcpy(const uint8_t buf[_Nonnull 4]) { memcpy(nullptr, buf, 4); }"
            , "void bad_memcpy_zero(const uint8_t buf[_Nonnull 4]) { memcpy(nullptr, buf, 0); }"
            , "void bad_memmove_zero(const uint8_t buf[_Nonnull 4]) { memmove(nullptr, buf, 0); }"
            , "void bad_memset_zero(void) { memset(nullptr, 0, 0); }"
            , "int bad_memcmp_zero(const uint8_t buf[_Nonnull 4]) { return memcmp(nullptr, buf, 0); }"
            ] `shouldReport`
            [ "null cb#1 nullptr"
            , "null memcpy#1 nullptr"
            , "null memcpy#1 nullptr"
            , "null memmove#1 nullptr"
            , "null memset#1 nullptr"
            , "null memcmp#1 nullptr"
            ]

        it "treats #define string literal macros as non-null" $
            [ "#define MAGIC ((const uint8_t *)\"abcd\")"
            , "int ok(const uint8_t buf[_Nonnull 4]) { return memcmp(buf, MAGIC, 4); }"
            ] `shouldReport` []

        it "follows casts on counted struct fields when paired with their length" $
            [ "typedef struct Ev { char *_Nullable ip; uint32_t ip_length; } Ev;"
            , "void use(const char *_Nullable ip, uint32_t len);"
            , "void ok(const Ev *_Nonnull ev) { use((const char *)ev->ip, ev->ip_length); }"
            ] `shouldReport` []

        it "tracks clamping a paired length downward, and rejects raising a zero length" $
            [ "void use(const uint8_t *_Nullable data, uint16_t length);"
            , "void ok(const uint8_t *_Nullable data, uint16_t length) { if (length > 10) { length = 10; } use(data, length); }"
            , "void bad(const uint8_t *_Nullable data, uint16_t length) { if (length == 0) { length = 5; } use(data, length); }"
            ] `shouldReport` ["use#1 data"]

        it "tracks null-and-length guards, conditional init, and ternary init" $
            [ "void use(const uint8_t *_Nullable data, uint16_t length);"
            , "uint8_t *_Nullable alloc(uint16_t length);"
            , "int ok_guard1(uint16_t len) { uint8_t *p = alloc(len); if (p == nullptr && len > 0) { return -1; } use(p, len); return 0; }"
            , "int ok_guard2(uint16_t len) { uint8_t *p = alloc(len); if (len > 0 && p == nullptr) { return -1; } use(p, len); return 0; }"
            , "void ok_if(const uint8_t buf[_Nonnull 4], uint16_t len) { if (len > 4) { return; } const uint8_t *p = nullptr; if (len > 0) { p = buf; } use(p, len); }"
            , "void ok_ternary(const uint8_t buf[_Nonnull 4], uint16_t len) { if (len > 4) { return; } const uint8_t *p = len == 0 ? nullptr : buf; use(p, len); }"
            , "int bad_guard(uint16_t len) { uint8_t *p = alloc(len); if (p != nullptr && len > 0) { return -1; } use(p, len); return 0; }"
            , "void bad_mutated(const uint8_t buf[_Nonnull 4], uint16_t len) { if (len > 3) { return; } const uint8_t *p = nullptr; if (len > 0) { p = buf; } ++len; use(p, len); }"
            , "void bad_unrelated(const uint8_t buf[_Nonnull 4], uint16_t len, uint16_t other) { if (len > 4) { return; } const uint8_t *p = len == 0 ? nullptr : buf; use(p, other); }"
            ] `shouldReport` ["use#1 p", "use#1 p", "use#1 p"]

        it "accepts pointers made from one whose length is known to be at least 1" $
            [ "void use(const uint8_t *_Nonnull p, uint16_t n);"
            , "int f(const uint8_t *_Nullable data, uint16_t length) {"
            , "  if (length < 100) { return -1; }"
            , "  use(data + 64, 4);"
            , "  const uint8_t *sig = data;"
            , "  const uint8_t *ss = data + 64;"
            , "  use(sig, 64);"
            , "  use(ss, 4);"
            , "  return 0;"
            , "}"
            ] `shouldReport` []

        it "accepts such a pointer past a branch that returns" $
            [ "void use(const uint8_t *_Nonnull p, uint16_t n);"
            , "int f(const uint8_t *_Nullable data, uint16_t length, bool stop) {"
            , "  if (length < 100) { return -1; }"
            , "  const uint8_t *ss = data + 64;"
            , "  if (stop) { return 1; }"
            , "  use(ss, 4);"
            , "  return 0;"
            , "}"
            ] `shouldReport` []

        it "accepts an element below the count of a local array that's only appended to" $
            [ "typedef struct Node { int x; } Node;"
            , "void use(const Node *_Nonnull n);"
            , "void f(Node *_Nonnull nodes, uint32_t count, uint32_t pick) {"
            , "  uint32_t num = 0;"
            , "  Node **list = (Node **)calloc(count, sizeof(Node *));"
            , "  if (list == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < count; ++i) {"
            , "    if (nodes[i].x > 0) {"
            , "      list[num] = &nodes[i];"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  if (num > 0) { const uint32_t k = pick % num; use(list[k]); }"
            , "  free(list);"
            , "}"
            ] `shouldReport` []

        it "reports an element of such an array at its count" $
            [ "typedef struct Node { int x; } Node;"
            , "void use(const Node *_Nonnull n);"
            , "void f(Node *_Nonnull nodes, uint32_t count, uint32_t pick) {"
            , "  uint32_t num = 0;"
            , "  Node **list = (Node **)calloc(count, sizeof(Node *));"
            , "  if (list == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < count; ++i) {"
            , "    if (nodes[i].x > 0) {"
            , "      list[num] = &nodes[i];"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  if (num > 0) { const uint32_t k = num; use(list[k]); }"
            , "  free(list);"
            , "}"
            ] `shouldReport` ["use#1 list[k]"]

        it "reports an element of an array the count grows without a store to" $
            [ "typedef struct Node { int x; } Node;"
            , "void use(const Node *_Nonnull n);"
            , "void f(Node *_Nonnull nodes, uint32_t count, uint32_t pick) {"
            , "  uint32_t num = 0;"
            , "  Node **list = (Node **)calloc(count, sizeof(Node *));"
            , "  if (list == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < count; ++i) {"
            , "    if (nodes[i].x > 0) {"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  if (num > 0) { const uint32_t k = pick % num; use(list[k]); }"
            , "  free(list);"
            , "}"
            ] `shouldReport` ["use#1 list[k]"]

        it "reports an element of such an array where the count also grows elsewhere" $
            [ "typedef struct Node { int x; } Node;"
            , "void use(const Node *_Nonnull n);"
            , "void f(Node *_Nonnull nodes, uint32_t count, uint32_t pick) {"
            , "  uint32_t num = 0;"
            , "  Node **list = (Node **)calloc(count, sizeof(Node *));"
            , "  if (list == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < count; ++i) {"
            , "    if (nodes[i].x > 0) {"
            , "      list[num] = &nodes[i];"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  if (pick == 7) { ++num; }"
            , "  if (num > 0) { const uint32_t k = pick % num; use(list[k]); }"
            , "  free(list);"
            , "}"
            ] `shouldReport` ["use#1 list[k]"]

        it "reports a null pointer stored in such an array" $
            [ "typedef struct Node { int x; } Node;"
            , "void use(const Node *_Nonnull n);"
            , "void f(Node *_Nonnull nodes, uint32_t count, uint32_t pick) {"
            , "  uint32_t num = 0;"
            , "  Node **list = (Node **)calloc(count, sizeof(Node *));"
            , "  if (list == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < count; ++i) {"
            , "    if (nodes[i].x > 0) {"
            , "      list[num] = nodes[i].x > 5 ? &nodes[i] : nullptr;"
            , "      ++num;"
            , "    }"
            , "  }"
            , "  if (num > 0) { const uint32_t k = pick % num; use(list[k]); }"
            , "  free(list);"
            , "}"
            ] `shouldReport` ["store list[num] nodes[i].x > 5 ? &nodes[i] : nullptr"]

        it "reports pointers made from one whose length isn't" $
            [ "void use(const uint8_t *_Nonnull p, uint16_t n);"
            , "void f(const uint8_t *_Nullable data, uint16_t length) { const uint8_t *ss = data; use(ss, 4); }"
            , "void g(const uint8_t *_Nullable data, uint16_t length) { const uint8_t *ss = data + 64; use(ss, 4); }"
            ] `shouldReport` ["use#1 ss", "offset data"]

        it "accepts a counted field below which an index read through an out-parameter is" $
            [ "typedef struct Srv { int *_Nullable conns; uint32_t conns_count; } Srv;"
            , "void unpack(const uint8_t *_Nonnull b, uint32_t *_Nonnull v);"
            , "int f(const Srv *_Nonnull s, const uint8_t *_Nonnull d) {"
            , "  uint32_t con_id;"
            , "  unpack(d, &con_id);"
            , "  if (con_id >= s->conns_count) { return -1; }"
            , "  return s->conns[con_id];"
            , "}"
            ] `shouldReport` []

        it "reports one the function changes" $
            [ "int f(const uint8_t *_Nullable data, uint16_t length, const uint8_t *_Nullable other) {"
            , "  if (length < 2) { return -1; }"
            , "  data = other;"
            , "  return data[0];"
            , "}"
            ] `shouldReport` ["deref data"]

        it "accepts a field whose length field is checked" $
            [ "typedef struct Buf { uint8_t *_Nullable data; uint32_t data_length; } Buf;"
            , "int f(const Buf *_Nonnull b) { if (b->data_length == 0) { return 0; } return b->data[0]; }"
            ] `shouldReport` []

        it "accepts an array indexed below its count" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "int f(const Group *_Nonnull g, uint32_t i) { if (i >= g->num_peers) { return -1; } return g->peers[i].x; }"
            ] `shouldReport` []

        it "knows a count checked earlier in the same expression" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "bool f(const Group *_Nonnull g, uint32_t i) { return i < g->num_peers && g->peers[i].x == 0; }"
            , "int h(const Group *_Nonnull g, uint32_t i) { return i < g->num_peers ? g->peers[i].x : 0; }"
            , "bool k(const Group *_Nonnull g, uint32_t i) { return i < g->num_peers || g->peers[i].x == 0; }"
            ] `shouldReport` ["deref g->peers"]

        it "trusts a field until the function stores to it" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "int f(Group *_Nonnull g, uint32_t n) {"
            , "  for (uint32_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].x == 0) { return 1; } }"
            , "  g->num_peers = n;"
            , "  return -1;"
            , "}"
            ] `shouldReport` []

        it "knows a counted array has what its count said where the function started" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "void set(Group *_Nonnull g, Peer *_Nonnull peers, uint32_t num_peers);"
            , "void set(Group *_Nonnull g, Peer *_Nonnull peers, uint32_t num_peers) { g->peers = peers; g->num_peers = num_peers; }"
            , "void f(Group *_Nonnull g, uint32_t i);"
            , "void f(Group *_Nonnull g, uint32_t i) {"
            , "  if (i >= g->num_peers) { return; }"
            , "  --g->num_peers;"
            , "  if (g->num_peers != i) { g->peers[i] = g->peers[g->num_peers]; }"
            , "}"
            ] `shouldReport` []

        it "reports what may be null stored to a counted array, but not nullptr" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "void f(Group *_Nonnull g, Peer *_Nullable p) { g->peers = p; }"
            , "void h(Group *_Nonnull g) { g->peers = nullptr; g->num_peers = 0; }"
            , "void k(Group *_Nonnull g, Peer *_Nullable peers, uint32_t num_peers) { g->peers = peers; g->num_peers = num_peers; }"
            ] `shouldReport` ["store g->peers p"]

        it "doesn't trust a field the function stores to in an earlier turn of a loop" $
            [ "typedef struct Peer { int x; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; } Group;"
            , "void f(Group *_Nonnull g, uint32_t n) {"
            , "  for (uint32_t i = 0; i < n; ++i) { if (g->num_peers > 0) { g->peers[0].x = 1; } g->num_peers = i; }"
            , "}"
            ] `shouldReport` ["deref g->peers"]

        it "doesn't trust a field the function stores to" $
            [ "typedef struct Buf { uint8_t *_Nullable data; uint32_t data_length; } Buf;"
            , "int f(Buf *_Nonnull b, uint8_t *_Nullable other) { if (b->data_length == 0) { return 0; } b->data = other; return b->data[0]; }"
            ] `shouldReport` ["store b->data other"]

        it "knows a VLA isn't null" $
            [ "void use(const uint8_t *_Nonnull p);"
            , "void f(uint16_t n) { VLA(uint8_t, buf, n); use(buf); }"
            ] `shouldReport` []

        describe "annotated parameter wrappers" $ do
            it "extracts parameter names through NonNullParam and NullableParam wrappers" $ do
                [Fix (C.FunctionDecl _ (Fix (C.FunctionPrototype _ _ [p])))] <- mustParseNodes ["void f(int *p);"]
                getParamName (Fix (C.NonNullParam p)) `shouldBe` Just "p"
                getParamName (Fix (C.NullableParam p)) `shouldBe` Just "p"

            let outParamCode =
                    [ "typedef struct Pkt { int x; } Pkt;"
                    , "static int init(Pkt *_Nullable *a, Pkt *_Nullable *_Nonnull b, Pkt *_Nullable p) { if (p == nullptr) { return 0; } *b = p; return 1; }"
                    ]

            it "reports dereferencing an unwritten out-parameter when an earlier parameter uses NonNullParam" $
                nullErrorsOn (wrapParamAt "init" 0 C.NonNullParam)
                    (outParamCode ++
                    [ "int bad(Pkt *_Nullable p) { Pkt *a = p; Pkt *b = nullptr; if (init(&a, &b, p) == 1) { return a->x; } return 0; }"
                    ]) >>= (`shouldMatchList` ["deref a"])

            it "accepts dereferencing the written out-parameter when an earlier parameter uses NullableParam" $
                nullErrorsOn (wrapParamAt "init" 0 C.NullableParam)
                    (outParamCode ++
                    [ "int ok(Pkt *_Nullable p) { Pkt *a = p; Pkt *b = nullptr; if (init(&a, &b, p) == 1) { return b->x; } return 0; }"
                    ]) >>= (`shouldMatchList` [])

            let setterCode =
                    [ "typedef int obj_cb(void *_Nonnull obj, int x);"
                    , "typedef struct Conn { obj_cb *_Nullable cb; void *_Nullable cb_object; } Conn;"
                    , "static void conn_set(Conn *_Nonnull c, obj_cb *_Nullable cb, void *_Nullable object) { c->cb = cb; c->cb_object = object; }"
                    , "int f(Conn *_Nonnull c) { if (c->cb != nullptr) { return c->cb(c->cb_object, 1); } return 0; }"
                    , "typedef struct Owner { Conn *_Nonnull c; int n; } Owner;"
                    , "static int handler(void *_Nonnull obj, int x) { const Owner *o = (const Owner *)obj; return o->n + x; }"
                    ]

            it "reports a null co-stored object when the setter's first parameter uses NonNullParam" $
                nullErrorsOn (wrapParamAt "conn_set" 0 C.NonNullParam)
                    (setterCode ++
                    [ "void start(Owner *_Nonnull o) { conn_set(o->c, &handler, nullptr); }"
                    ]) >>= (`shouldMatchList` ["c->cb#1 c->cb_object"])

            it "accepts a verified setter whose first parameter uses NonNullParam" $
                nullErrorsOn (wrapParamAt "conn_set" 0 C.NonNullParam)
                    (setterCode ++
                    [ "void start(Owner *_Nonnull o) { conn_set(o->c, &handler, o); }"
                    , "void stop(Owner *_Nonnull o) { conn_set(o->c, nullptr, nullptr); }"
                    ]) >>= (`shouldMatchList` [])

            let getterCode =
                    [ "typedef struct Opts { const uint8_t *_Nullable data; } Opts;"
                    , "const uint8_t *_Nullable opts_get_data(const Opts *o) { return o->data; }"
                    , "int use(const uint8_t *_Nonnull d);"
                    , "int f(const Opts *_Nonnull o) { if (opts_get_data(o) == nullptr) { return -1; } return use(opts_get_data(o)); }"
                    ]

            it "inlines a getter whose parameter uses NonNullParam" $
                nullErrorsOn (wrapParamAt "opts_get_data" 0 C.NonNullParam) getterCode >>= (`shouldMatchList` [])

            it "inlines a getter whose parameter uses NullableParam" $
                nullErrorsOn (wrapParamAt "opts_get_data" 0 C.NullableParam) getterCode >>= (`shouldMatchList` ["deref o"])

        describe "standard library nullability contracts" $ do
            it "reports null and nullable pointers passed to string functions" $
                [ "size_t bad_strlen_null(void) { return strlen(nullptr); }"
                , "size_t bad_strlen_nullable(const char *_Nullable s) { return strlen(s); }"
                , "const char *bad_strchr(void) { return strchr(nullptr, '/'); }"
                , "const char *bad_strrchr(const char *_Nullable s) { return strrchr(s, '/'); }"
                , "const char *bad_strstr1(const char *_Nonnull s) { return strstr(nullptr, s); }"
                , "const char *bad_strstr2(const char *_Nonnull s) { return strstr(s, nullptr); }"
                , "int bad_strcmp1(const char *_Nonnull s) { return strcmp(nullptr, s); }"
                , "int bad_strcmp2(const char *_Nonnull s) { return strcmp(s, nullptr); }"
                , "int bad_strncmp(const char *_Nonnull s) { return strncmp(nullptr, s, 4); }"
                , "char *bad_strcpy(const char *_Nonnull s) { return strcpy(nullptr, s); }"
                , "char *bad_strcat(char buf[_Nonnull 8]) { return strcat(buf, nullptr); }"
                , "const void *bad_memchr(void) { return memchr(nullptr, 0, 4); }"
                ] `shouldReport`
                [ "null strlen#1 nullptr"
                , "strlen#1 s"
                , "null strchr#1 nullptr"
                , "strrchr#1 s"
                , "null strstr#1 nullptr"
                , "null strstr#2 nullptr"
                , "null strcmp#1 nullptr"
                , "null strcmp#2 nullptr"
                , "null strncmp#1 nullptr"
                , "null strcpy#1 nullptr"
                , "null strcat#2 nullptr"
                , "null memchr#1 nullptr"
                ]

            it "reports null base or comparator passed to qsort" $
                [ "static int cmp(const void *a, const void *b) { return a == b ? 0 : 1; }"
                , "void bad_base(void) { qsort(nullptr, 4, sizeof(int), cmp); }"
                , "void bad_cmp(int arr[_Nonnull 4]) { qsort(arr, 4, sizeof(int), nullptr); }"
                , "void ok_qsort(int arr[_Nonnull 4]) { qsort(arr, 4, sizeof(int), cmp); }"
                ] `shouldReport` ["null qsort#1 nullptr", "null qsort#4 nullptr"]

            it "reports null format or non-zero-length null buffer in snprintf/vsnprintf, allowing null with length 0" $
                [ "int bad_buf(void) { return snprintf(nullptr, 10, \"hi\"); }"
                , "int bad_fmt(char buf[_Nonnull 10]) { return snprintf(buf, 10, nullptr); }"
                , "int ok_measure(void) { return snprintf(nullptr, 0, \"hi\"); }"
                , "int bad_vbuf(const char *_Nonnull fmt, va_list ap) { return vsnprintf(nullptr, 10, fmt, ap); }"
                , "int bad_vfmt(char buf[_Nonnull 10], va_list ap) { return vsnprintf(buf, 10, nullptr, ap); }"
                , "int ok_vmeasure(const char *_Nonnull fmt, va_list ap) { return vsnprintf(nullptr, 0, fmt, ap); }"
                ] `shouldReport`
                [ "null snprintf#1 nullptr"
                , "null snprintf#3 nullptr"
                , "null vsnprintf#1 nullptr"
                , "null vsnprintf#3 nullptr"
                ]

            it "checks atoi/strtol/fopen/fclose and keeps free/realloc/strtol-endptr nullable" $
                [ "int bad_atoi(void) { return atoi(nullptr); }"
                , "long bad_strtol(void) { return strtol(nullptr, nullptr, 10); }"
                , "long ok_strtol(const char *_Nonnull s) { return strtol(s, nullptr, 10); }"
                , "void *bad_fopen(void) { return fopen(nullptr, \"r\"); }"
                , "int bad_fclose(void) { return fclose(nullptr); }"
                , "void *ok_alloc(void) { free(nullptr); return realloc(nullptr, 16); }"
                ] `shouldReport`
                [ "null atoi#1 nullptr"
                , "null strtol#1 nullptr"
                , "null fopen#1 nullptr"
                , "null fclose#1 nullptr"
                ]

            it "accepts non-null arguments to string functions and tracks nullable search returns" $
                [ "size_t ok_str(const char *_Nonnull a, const char *_Nonnull b) { return strlen(a) + (size_t)strcmp(a, b); }"
                , "char bad_deref(const char *_Nonnull s) { const char *p = strchr(s, '/'); return *p; }"
                ] `shouldReport` ["deref p"]

            it "treats addrinfo.ai_addr as non-null per POSIX getaddrinfo" $
                [ "void ok_addr(const struct addrinfo *_Nonnull ai, uint8_t dst[_Nonnull 128]) {"
                , "    memcpy(dst, ai->ai_addr, ai->ai_addrlen);"
                , "}"
                ] `shouldReport` []

        describe "Step 5 soundness regressions" $ do
            it "checks explicit array dimension and lexical scoping in addressArrays" $
                [ "int bad_short(void) { int x = 1; int y = 2; int *const a[4] = {&x, &y}; return *a[2]; }"
                , "int bad_shadow(void) { int x = 1; { int *const a[] = {&x}; if (*a[0] == 0) { return 0; } } { int *a[1] = {nullptr}; return *a[0]; } }"
                , "int ok_sibling(void) { int x = 1; { int *const a[] = {&x, nullptr}; if (a[0] == nullptr) { return 0; } } { int *const a[] = {&x}; return *a[0]; } }"
                ] `shouldReport` ["deref a[2]", "deref a[0]"]

            it "requires dominating writable fill calls in filledArrays" $
                [ "void fill(int *_Nonnull a[_Nonnull]);"
                , "void fill_c(const int *_Nonnull a[_Nonnull]);"
                , "void peek_arr(int *_Nonnull const a[_Nonnull]);"
                , "int bad_before(void) { int *a[2]; int r = *a[0]; fill(a); return r; }"
                , "int bad_branch(bool c) { int *a[2]; if (c) { fill(a); } return *a[0]; }"
                , "int bad_ro(void) { int *a[2]; peek_arr(a); return *a[0]; }"
                , "int ok_fill(void) { int *a[2]; fill(a); return *a[0]; }"
                , "int ok_fill_c(void) { const int *a[2]; fill_c(a); return *a[0]; }"
                ] `shouldReport` ["deref a[0]", "deref a[0]", "deref a[0]"]

            it "does not leak verified NotNull across unrelated pairs in besideIn" $ do
                errs <- nullErrorsIn ["entry"]
                    [ "typedef struct St { int *_Nullable cb1; int *_Nullable obj1; int *_Nullable cb2; int *_Nullable obj2; } St;"
                    , "static void set(St *_Nonnull s, int *_Nullable cb1, int *_Nullable obj1, int *_Nullable cb2, int *_Nullable obj2) {"
                    , "    s->cb1 = cb1; s->obj1 = obj1; s->cb2 = cb2; s->obj2 = obj2;"
                    , "}"
                    , "int entry(St *_Nonnull s, int *_Nonnull x) {"
                    , "    set(s, x, x, nullptr, nullptr);"
                    , "    set(s, nullptr, nullptr, x, x);"
                    , "    if (s->cb2 != nullptr) { return *s->obj1; }"
                    , "    return 0;"
                    , "}"
                    ]
                errs `shouldMatchList` ["deref s->obj1"]

            it "rejects side-effecting bases and raw/whole-struct writes in besideIn" $ do
                errs <- nullErrors
                    [ "typedef struct St { int *_Nullable cb; int *_Nullable obj; } St;"
                    , "typedef struct StT { int *_Nullable cb; int *_Nullable obj; } StT;"
                    , "St *_Nonnull next_st(void);"
                    , "void set_s(int *_Nonnull x) { next_st()->cb = x; next_st()->obj = x; }"
                    , "void set_st_two(StT *_Nonnull t, int *_Nonnull x) { t->cb = x; t->obj = x; }"
                    , "void clobber_two(StT *_Nonnull t, const void *_Nonnull raw) { memcpy(t, raw, sizeof(StT)); }"
                    , "int bad_s(const St *_Nonnull s) { return s->cb != nullptr ? *s->obj : 0; }"
                    , "int bad_two(const StT *_Nonnull t) { return t->cb != nullptr ? *t->obj : 0; }"
                    ]
                errs `shouldMatchList` ["deref s->obj", "deref t->obj"]

            it "gates besideIn on header structs under OpenWorld and public structs under ClosedExcept" $ do
                let check world files = do
                        parsed <- traverse (traverse mustParseNodes) files
                        return [ describe' (errType ei) | ei <- checkNullability (analyseBufferSizesWith world parsed) parsed ]
                    pairDef = "typedef struct Pair { int *_Nullable cb; int *_Nullable obj; } Pair;"
                    pubHdr = [pairDef, "void set_pair(Pair *_Nonnull p, int *_Nonnull x);", "int use_pair(const Pair *_Nonnull p);"]
                    fwdHdr = ["typedef struct Pair Pair;", "void set_pair(Pair *_Nonnull p, int *_Nonnull x);", "int use_pair(const Pair *_Nonnull p);"]
                    impl =
                        [ "void set_pair(Pair *_Nonnull p, int *_Nonnull x) { p->cb = x; p->obj = x; }"
                        , "int use_pair(const Pair *_Nonnull p) { return p->cb != nullptr ? *p->obj : 0; }"
                        ]
                    out = ClosedExcept (Set.fromList ["set_pair", "use_pair"])
                check OpenWorld [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldMatchList` ["deref p->obj"])
                check out [("pub.h", pubHdr), ("impl.c", impl)] >>= (`shouldMatchList` ["deref p->obj"])
                check out [("pub.h", fwdHdr), ("priv.h", [pairDef]), ("impl.c", impl)] >>= (`shouldMatchList` [])

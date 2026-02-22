{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.NullabilitySpec (spec) where

import           Control.Exception                (evaluate)
import           Data.Fix                         (Fix (..))
import qualified Data.Set                         as Set
import           Data.Text                        (Text)
import qualified Data.Text                        as T
import qualified Language.Cimple                  as C
import           Language.Hic.Core.AstUtils       (getParamName)
import           Language.Hic.Core.Errors         (ErrorInfo (..), NullUse (..),
                                                   TypeError (..))
import           Language.Hic.Refined.BufferSize  (World (..),
                                                   analyseBufferSizes,
                                                   analyseBufferSizesWith)
import           Language.Hic.Refined.Nullability (checkNullability)
import           Language.Hic.TestUtils           (mustParseNodes, wrapParamAt)
import           System.Timeout                   (timeout)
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
describe' (MayBeUnset what) = "unset " <> what
describe' (AssertMayFail c) = "assert " <> c
describe' (PreconditionMayFail f c) = "call " <> f <> ": " <> c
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

        it "knows a program goes no further after a function that aborts" $ do
            let stop body =
                    [ "void abort(void);"
                    , "static void stop(bool now) { " <> body <> " }"
                    , "static void stop_twice(void) { stop(true); }"
                    , "int f(const int *_Nullable p) { if (p == nullptr) { stop(true); } return *p; }"
                    , "int g(const int *_Nullable p) { if (p == nullptr) { stop_twice(); } return *p; }"
                    ]
            stop "abort();" `shouldReport` []
            stop "if (now) { abort(); }" `shouldReport` ["deref p", "deref p"]
            stop "if (!now) { return; } abort();" `shouldReport` ["deref p", "deref p"]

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
            , "static void *_Nullable clearing_alloc(const void *_Nonnull object, uint32_t count) { const Conn *c = (const Conn *)object; Conn *m = (Conn *)c; m->x = nullptr; return nullptr; }"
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

        it "forgets what the left side of && and || tested where the right side changes it" $ do
            let conn body =
                    [ "typedef struct Conn { int *_Nullable x; int y; } Conn;"
                    , "static bool reset(Conn *_Nonnull c) { c->x = nullptr; return true; }"
                    , "static bool count(Conn *_Nonnull c) { ++c->y; return true; }"
                    , "int f(Conn *_Nonnull c) { " <> body <> " }"
                    ]
            conn "if (c->x != nullptr && reset(c)) { return *c->x; } return 0;" `shouldReport` ["deref c->x"]
            conn "if (c->x == nullptr || !reset(c)) { return 0; } return *c->x;" `shouldReport` ["deref c->x"]
            conn "if (c->x != nullptr && count(c)) { return *c->x; } return 0;" `shouldReport` []
            conn "if (c->x == nullptr || !count(c)) { return 0; } return *c->x;" `shouldReport` []

        it "knows nothing about a field if the call that sets it changes which object it's in" $ do
            let fetched stores =
                    [ "typedef struct List { int *_Nullable head; struct List *_Nullable next; } List;"
                    , "static bool fetch(List *_Nonnull l, List *_Nonnull o, int *_Nonnull it, int *_Nullable *_Nonnull out) { " <> stores <> " return true; }"
                    , "int f(List *_Nonnull l, List *_Nonnull o, int *_Nonnull it) { if (l->next == nullptr || !fetch(l, o, it, &l->next->head) || l->next == nullptr) { return 0; } return *l->next->head; }"
                    , "int g(List *_Nonnull l, List *_Nonnull o, int *_Nonnull it) { if (!fetch(l, o, it, &l->head)) { return 0; } return *l->head; }"
                    ]
            fetched "*out = it; l->next = o;" `shouldReport` ["deref l->next->head"]
            fetched "l->next = o; *out = it;" `shouldReport` ["deref l->next->head"]

        it "converts numbers before it compares them" $ do
            let given cond =
                    [ "typedef struct List { int *_Nullable head; } List;"
                    , "int f(const List *_Nonnull l, uint32_t n) { const int *p = l->head; if (" <> cond <> " || p != nullptr) { if (n > 0) { return *p; } } return 0; }"
                    ]
            given "n == -1" `shouldReport` ["deref p"]
            given "(uint8_t)n == 0" `shouldReport` ["deref p"]
            given "(uint64_t)n == 0" `shouldReport` []
            given "n == 0" `shouldReport` []
            let fetched ty =
                    [ "static int fetch(int *_Nullable it, int *_Nullable *_Nonnull out) { if (it == nullptr) { return -1; } *out = it; return 3; }"
                    , "int f(int *_Nullable it, " <> ty <> " n) { int *p = nullptr; if (n < 0 || fetch(it, &p) < n) { return 0; } return *p; }"
                    ]
            fetched "uint32_t" `shouldReport` ["deref p"]
            fetched "int" `shouldReport` []
            let stored ty =
                    [ "static uint32_t fetch(int *_Nullable it, int *_Nullable *_Nonnull out) { if (it == nullptr) { return 256; } *out = it; return 0; }"
                    , "int f(int *_Nullable it) { int *p = nullptr; const " <> ty <> " r = fetch(it, &p); if (r != 0) { return 0; } return *p; }"
                    ]
            stored "uint8_t" `shouldReport` ["deref p"]
            stored "uint64_t" `shouldReport` []

        it "learns nothing about a pointer from a number that the same condition changes" $ do
            let given cond =
                    [ "typedef struct List { int *_Nullable head; } List;"
                    , "static bool grow(uint32_t *_Nonnull n) { *n = 9; return true; }"
                    , "int f(const List *_Nonnull l, uint32_t n, uint32_t z) { const int *p = l->head; uint32_t m = n; uint32_t *q = &z; if (" <> cond <> ") { if (m > 0) { return *p; } } return *q; }"
                    ]
            given "!(m != 0 || !grow(&m))" `shouldReport` ["deref p"]
            given "m == 0 && grow(&m) && n < 10" `shouldReport` ["deref p"]
            given "m == 0 || p != nullptr" `shouldReport` []
            given "p != nullptr && grow(&m)" `shouldReport` []

        it "knows a field isn't null where a call that sets it through its address says so" $ do
            let conn body =
                    [ "typedef struct Conn { int *_Nullable x; } Conn;"
                    , "static bool ensure(int *_Nullable *_Nonnull p) { if (*p != nullptr) { return true; } int *_Nullable made = (int *)calloc(1, sizeof(int)); if (made == nullptr) { return false; } *p = made; return true; }"
                    , "static bool reset(Conn *_Nonnull c) { c->x = nullptr; return true; }"
                    , "int f(Conn *_Nonnull c) { " <> body <> " }"
                    ]
            conn "if (!ensure(&c->x)) { return 0; } return *c->x;" `shouldReport` []
            conn "ensure(&c->x); return *c->x;" `shouldReport` ["deref c->x"]
            conn "if (!ensure(&c->x)) { return 0; } reset(c); return *c->x;" `shouldReport` ["deref c->x"]
            conn "if (!ensure(&c->x) || !reset(c)) { return 0; } return *c->x;" `shouldReport` ["deref c->x"]
            conn "const bool made = ensure(&c->x); reset(c); if (!made) { return 0; } return *c->x;" `shouldReport` ["deref c->x"]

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

        it "takes the callbacks of a machine to change nothing of toxcore's" $
            [ "typedef struct Conn { int *_Nullable x; } Conn;"
            , "typedef void tox_machine_write_cb(uint32_t stream, void *_Nullable user_data);"
            , "int f(Conn *_Nonnull c, tox_machine_write_cb *_Nonnull write, void *_Nullable user_data) { if (c->x == nullptr) { return 0; } write(1, user_data); return *c->x; }"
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
            , "static int find(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { const int n = get(out, p); if (n < 1) { return -1; } Pkt *o = *out; return o->x; }"
            , "int f(Pkt *_Nullable p) { Pkt *q; if (find(&q, p) == -1) { return 0; } return q->x; }"
            , "static int lose(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { const int n = get(out, p); *out = nullptr; if (n < 1) { return -1; } return 0; }"
            , "int g(Pkt *_Nullable p) { Pkt *q; if (lose(&q, p) == -1) { return 0; } return q->x; }"
            ] `shouldReport` ["deref q"]

        it "knows a store through an out-parameter on the way out doesn't change what a call stored before" $
            [ "typedef struct Pkt { int x; } Pkt;"
            , "static int get(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p) { if (p == nullptr) { return 0; } *out = p; return 1; }"
            , "void drop(Pkt *_Nullable q);"
            , "static int find(Pkt *_Nullable *_Nonnull out, Pkt *_Nullable p, int *_Nullable error) { const int n = get(out, p); Pkt *q = *out; if (n > 0) { q->x = 1; } if (n < 1) { drop(q); *out = nullptr; if (error != nullptr) { *error = 1; } return -1; } return n; }"
            , "int f(Pkt *_Nullable p) { Pkt *q = nullptr; return find(&q, p, nullptr); }"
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

    describe "elements found by an index that changes" $ do
        let items body =
                [ "typedef struct Item { int x; } Item;"
                , "typedef struct List { Item *_Nullable ps[4]; uint32_t i; } List;"
                , "static uint32_t at = 0;"
                , "static void move(uint32_t *_Nonnull i) { *i = 2; }"
                , "static bool moved(uint32_t *_Nonnull i) { *i = 2; return true; }"
                , "static void move_at(void) { at = 2; }"
                , "int f(List *_Nonnull a, uint32_t i) { " <> body <> " }"
                ]
            other = ["deref a->ps[i]"]
        it "forgets a checked element where the index is counted up or down" $ do
            items "if (i >= 3 || a->ps[i] == nullptr) { return 0; } ++i; return a->ps[i]->x;" `shouldReport` other
            items "if (i == 0 || i >= 4 || a->ps[i] == nullptr) { return 0; } --i; return a->ps[i]->x;" `shouldReport` other
            items "if (a->i >= 3 || a->ps[a->i] == nullptr) { return 0; } ++a->i; return a->ps[a->i]->x;" `shouldReport` ["deref a->ps[a->i]"]

        it "forgets an element checked before a loop that counts the index up" $
            items "uint32_t k = 0; int r = 0; if (a->ps[k] == nullptr) { return 0; } while (k < 4) { r = a->ps[k]->x; ++k; } return r;" `shouldReport` ["deref a->ps[k]"]

        it "forgets a checked element across a call that changes the index" $ do
            items "uint32_t k = 0; if (a->ps[k] == nullptr) { return 0; } move(&k); return a->ps[k]->x;" `shouldReport` ["deref a->ps[k]"]
            items "uint32_t k = 0; if (a->ps[k] != nullptr && moved(&k)) { return a->ps[k]->x; } return 0;" `shouldReport` ["deref a->ps[k]"]
            items "at = 0; if (a->ps[at] == nullptr) { return 0; } move_at(); return a->ps[at]->x;" `shouldReport` ["deref a->ps[at]"]

        it "keeps a checked element where something else is counted or changed" $ do
            items "uint32_t n = 0; if (i >= 4 || a->ps[i] == nullptr) { return 0; } ++n; ++a->i; return a->ps[i]->x;" `shouldReport` []
            items "uint32_t k = 0; uint32_t n = 0; if (a->ps[k] == nullptr) { return 0; } move(&n); return a->ps[k]->x;" `shouldReport` []

        it "keeps what a loop checks for each index" $
            items "int r = 0; for (uint32_t k = 0; k < 4; ++k) { if (a->ps[k] == nullptr) { continue; } r = a->ps[k]->x; } return r;" `shouldReport` []

        it "forgets what a pointer's object holds where the pointer moves on" $
            [ "typedef struct Item { int *_Nullable p; } Item;"
            , "int f(const Item *_Nonnull items) { const Item *n = items; if (n->p == nullptr) { return 0; } ++n; return *n->p; }"
            ] `shouldReport` ["deref n->p"]

        it "knows a checked pointer that moves on still isn't null" $
            [ "int f(const int *_Nullable items) { const int *n = items; if (n == nullptr) { return 0; } ++n; return *n; }"
            ] `shouldReport` []

    describe "structs written as raw bytes" $ do
        let buffer body =
                [ "typedef struct Buf { uint8_t *_Nullable data; uint32_t data_length; } Buf;"
                , "uint8_t get(const Buf *_Nonnull b) { return b->data_length > 0 ? *b->data : 0; }"
                , "void f(Buf *_Nonnull b, const Buf *_Nonnull c, const uint8_t d[_Nonnull 16]) { " <> body <> " }"
                ]
        it "may have a length but no buffer" $
            buffer "memcpy(b, d, sizeof(Buf));" `shouldReport` ["deref b->data"]

        it "have a buffer if they have a length where another one is copied whole" $
            buffer "memcpy(b, c, sizeof(Buf));" `shouldReport` []

    describe "asserts about pointers" $ do
        let con body =
                [ "typedef struct Con { int x; } Con;"
                , "typedef struct Str { uint32_t n; Con *_Nullable con; } Str;"
                , "Con *_Nullable find(uint32_t i);"
                ] ++ body
        it "reports one that isn't known to hold, and only there" $ do
            con ["int f(uint32_t i) { Con *c = find(i); assert(c != nullptr); return c->x; }"] `shouldReport` ["assert c != nullptr"]
            con ["int f(uint32_t i) { Con *c = find(i); assert(nullptr != c); return c->x; }"] `shouldReport` ["assert nullptr != c"]
            con ["int f(uint32_t i) { Con *c = find(i); assert(c); return c->x; }"] `shouldReport` ["assert c"]
            con ["void f(uint32_t i) { Con *c = find(i); assert(c != nullptr); }"] `shouldReport` ["assert c != nullptr"]

        it "reports each part that isn't known to hold" $
            con ["int f(uint32_t i, Con *_Nonnull a) { Con *b = find(i); assert(a != nullptr && b != nullptr); return a->x + b->x; }"]
                `shouldReport` ["assert b != nullptr"]

        it "reports one that says a pointer is null" $
            con ["void f(uint32_t i) { Con *c = find(i); assert(c == nullptr); }"] `shouldReport` ["assert c == nullptr"]

        it "accepts what's known already" $ do
            con ["int f(uint32_t i) { Con *c = find(i); if (c == nullptr) { return 0; } assert(c != nullptr); return c->x; }"] `shouldReport` []
            con ["void f(void) { Con *c = nullptr; assert(c == nullptr); }"] `shouldReport` []
            con ["int f(const Str *_Nonnull s) { const Con *c = s->con; if (s->con != nullptr) { assert(c != nullptr); return c->x; } return 0; }"] `shouldReport` []

        it "accepts a buffer that's only null if its length is 0" $
            [ "uint8_t f(const uint8_t *_Nullable data, uint16_t length) { if (length > 10) { return 0; } if (length > 0) { assert(data != nullptr); return data[0]; } return 0; }"
            , "void g(uint32_t i, const uint8_t *_Nullable data, uint16_t length) { if (i > 3) { return; } assert(length == 0 || data != nullptr); }"
            , "void h(uint32_t i, const uint8_t *_Nullable data, uint16_t length) { if (i > 3) { return; } assert(data != nullptr || length == 0); }"
            ] `shouldReport` []

        it "reports a buffer and a length that don't belong together" $
            [ "void g(uint32_t i, const uint8_t *_Nullable data, uint16_t length, uint32_t n) { if (i > 3) { return; } assert(n == 0 || data != nullptr); }"
            ] `shouldReport` ["assert n == 0 || data != nullptr"]

        it "trusts code outside the program with the arguments of a leading one" $
            con ["int f(const Con *_Nullable c) { assert(c != nullptr); return c->x; }"] `shouldReport` []

        it "doesn't trust it with the memory behind them" $
            con ["int f(const Str *_Nonnull s) { assert(s->con != nullptr); return s->con->x; }"] `shouldReport` ["assert s->con != nullptr"]

        it "checks a leading one at every call in the program" $ do
            let inner = "static int inner(const Con *_Nullable c) { assert(c != nullptr); return c->x; }"
            con [inner, "int f(const Str *_Nonnull s) { return inner(s->con); }"] `shouldReport` ["call inner: s->con != nullptr"]
            con [inner, "int f(const Str *_Nonnull s) { return s->con == nullptr ? 0 : inner(s->con); }"] `shouldReport` []
            con [inner, "int f(void) { const Con c = {3}; return inner(&c); }"] `shouldReport` []

        it "checks a leading one about a length with what a call gives it" $ do
            let sent body =
                    [ "static bool send(const uint8_t *_Nullable data, uint16_t length) { assert(length == 0 || data != nullptr); return length > 0; }"
                    , "typedef struct Buf { uint8_t *_Nullable data; uint16_t data_length; } Buf;"
                    , "bool f(const uint8_t *_Nullable data, uint16_t length, const Buf *_Nonnull b, uint32_t n) { " <> body <> " }"
                    ]
            sent "return send(nullptr, 0);" `shouldReport` []
            sent "return send(data, length);" `shouldReport` []
            sent "return send(b->data, b->data_length);" `shouldReport` []

        it "checks a leading one of a function that's given to another one" $ do
            let given body =
                    con [ "typedef int use_cb(const Con *_Nullable c);", "typedef struct Ops { use_cb *_Nonnull use; } Ops;"
                        , "static int inner(const Con *_Nullable c) { assert(c != nullptr); return c->x; }"
                        , "static const Ops ops = { inner };"
                        , "static int run(use_cb *_Nonnull cb, const Con *_Nullable c) { return cb(c); }"
                        , "static int run_ops(const Ops *_Nonnull o, const Con *_Nullable c) { return o->use(c); }"
                        , "static int run_safe(use_cb *_Nonnull cb, const Con *_Nullable c) { return c == nullptr ? 0 : cb(c); }"
                        , "int f(const Str *_Nonnull s) { return " <> body <> "(s->con == nullptr ? 0 : 1); }" ]
            given "run(inner, s->con) + " `shouldReport` ["call inner: c != nullptr"]
            given "run_ops(&ops, s->con) + " `shouldReport` ["call inner: c != nullptr"]
            given "run_safe(inner, s->con) + " `shouldReport` []

        it "converts what a call gives a leading one" $ do
            let given ty body =
                    con [ "static int inner(const Con *_Nullable c, " <> ty <> " n) { " <> body <> " }", "int f(Con *_Nullable c, uint32_t n) { if (n == 0) { return 0; } return inner(c, n); }" ]
            given "uint8_t" "if (n == 0) { assert(c != nullptr); return c->x; } return 0;" `shouldReport` ["call inner: c != nullptr"]
            given "uint32_t" "if (n == 0) { assert(c != nullptr); return c->x; } return 0;" `shouldReport` []

        it "knows a converted argument where its value fits" $
            con [ "static int inner(const Con *_Nullable c, uint8_t n) { assert(n < 9 || c != nullptr); return n; }", "int f(Con *_Nullable c, uint32_t n) { return n > 8 ? 0 : inner(c, n); }" ] `shouldReport` []

        it "checks a leading one about a length that the call converts" $
            [ "static bool send(const uint8_t *_Nullable data, uint16_t length) { assert(length == 0 || data != nullptr); return length > 0; }"
            , "bool f(const uint8_t *_Nullable data, uint32_t length) { return send(data, length); }"
            ] `shouldReport` []

        it "checks a leading one behind a test only where the test holds" $ do
            let given body =
                    con [ "static int inner(const Con *_Nullable c, uint32_t n) { if (n > 0) { assert(c != nullptr); return c->x; } return 0; }", "int f(Con *_Nullable c, uint32_t n) { " <> body <> " }" ]
            given "return inner(nullptr, 0);" `shouldReport` []
            given "return inner(c, 1);" `shouldReport` ["call inner: c != nullptr"]

    describe "functions that return null only for some arguments" $ do
        let list body =
                [ "typedef struct Item { int x; } Item;"
                , "typedef struct List { Item *_Nullable items; uint32_t items_count; bool open; } List;"
                , "static bool valid(const List *_Nonnull l, int i) { return i >= 0 && i < (int)l->items_count; }"
                , "static Item *_Nullable get(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return nullptr; } return &l->items[i]; }"
                , "static Item *_Nullable get_int(const List *_Nonnull l, int i) { if (!valid(l, i)) { return nullptr; } return &l->items[i]; }"
                , "static int *_Nullable get_x(const List *_Nonnull l, int i) { Item *item = get_int(l, i); if (item == nullptr) { return nullptr; } return &item->x; }"
                , "static Item *_Nullable get_open(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count || !l->open) { return nullptr; } return &l->items[i]; }"
                , "static Item *_Nullable get_short(const List *_Nonnull l, uint8_t i) { if (i == 0 || i >= l->items_count) { return nullptr; } return &l->items[i]; }"
                , "static uint32_t size(const List *_Nullable l) { return l == nullptr ? 0 : l->items_count; }"
                , "static const Item *_Nullable get_size(const List *_Nullable l, uint32_t i) { if (i >= size(l)) { return nullptr; } return &l->items[i]; }"
                , "static Item *_Nullable first(Item *_Nullable a, Item *_Nullable b) { return a != nullptr ? a : b; }"
                , "void resize(List *_Nonnull l, uint32_t n) { l->items_count = n; }"
                ] ++ body
            only found = [ e | e <- found, e `elem` ["deref t", "null deref t", "assert t != nullptr"] ]
            reports body expected = (only <$> nullErrors (list body)) >>= (`shouldBe` expected)
        it "knows they don't in a loop over valid indices" $ do
            ["int f(const List *_Nonnull l) { int r = 0; for (uint32_t i = 0; i < l->items_count; ++i) { const Item *t = get(l, i); r = t->x; } return r; }"] `reports` []
            ["void f(const List *_Nonnull l) { for (uint32_t i = 0; i < l->items_count; ++i) { const Item *t = get(l, i); assert(t != nullptr); } }"] `reports` []

        it "looks through functions that call others" $
            ["int f(const List *_Nonnull l) { int r = 0; if (l->items_count > 1000) { return 0; } for (uint32_t i = 0; i < l->items_count; ++i) { const int *t = get_x(l, (int)i); r = *t; } return r; }"] `reports` []

        it "knows it from a test before the call" $ do
            ["int f(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } const Item *t = get(l, i); return t->x; }"] `reports` []
            ["int f(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } const Item *t = get_size(l, i); return t->x; }"] `reports` []

        it "knows a choice between pointers isn't null if neither is" $
            ["int f(Item *_Nonnull a, Item *_Nullable b) { const Item *t = first(a, b); return t->x; }"] `reports` []

        it "reports an index that may be too large" $ do
            ["int f(const List *_Nonnull l, uint32_t i) { const Item *t = get(l, i); return t->x; }"] `reports` ["deref t"]
            ["int f(const List *_Nonnull l, uint32_t i) { if (i > l->items_count) { return 0; } const Item *t = get(l, i); return t->x; }"] `reports` ["deref t"]

        it "reports a list that got shorter after the test" $
            ["int f(List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } --l->items_count; const Item *t = get(l, i); return t->x; }"] `reports` ["deref t"]

        it "reports a condition that isn't tested" $
            ["int f(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } const Item *t = get_open(l, i); return t->x; }"] `reports` ["deref t"]

        it "reports an argument that changes when it's converted" $
            ["int f(const List *_Nonnull l, uint32_t i) { if (i == 0 || i >= l->items_count) { return 0; } const Item *t = get_short(l, (uint8_t)i); return t->x; }"] `reports` ["deref t"]

        it "reports a number that changes when it's stored in a local" $ do
            let given local = ["static const Item *_Nullable pick(const Item *_Nonnull it, uint32_t i) { const " <> local <> "; if (j == 0) { return nullptr; } return it; }", "int f(const Item *_Nonnull it, uint32_t i) { if (i == 0) { return 0; } const Item *t = pick(it, i); return t->x; }"]
            given "uint8_t j = i" `reports` ["deref t"]
            given "uint32_t j = i" `reports` []
            ["static const Item *_Nullable pick(const Item *_Nonnull it, uint32_t i) { const bool j = i; if (j == 1) { return nullptr; } return it; }", "int f(const Item *_Nonnull it) { const Item *t = pick(it, 5); return t->x; }"] `reports` ["deref t"]

        it "knows a test that the function stores in a local first" $
            ["static const Item *_Nullable pick(const List *_Nonnull l, uint32_t i) { const bool ok = i < l->items_count; if (!ok) { return nullptr; } return &l->items[i]; }", "int f(const List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } const Item *t = pick(l, i); return t->x; }"] `reports` []

        it "reports a negative index that's converted to an unsigned one" $ do
            let given ty = ["static const Item *_Nullable pick(const Item *_Nonnull it, " <> ty <> " i, uint32_t n) { if (i >= n) { return nullptr; } return it; }", "int f(const Item *_Nonnull it, " <> ty <> " i) { if (i >= 5) { return 0; } const Item *t = pick(it, i, 5); return t->x; }"]
            given "int" `reports` ["deref t"]
            given "uint16_t" `reports` []

        it "reports a comparison with a negative number that's converted" $ do
            let given test = ["static const Item *_Nullable pick(const Item *_Nonnull it, uint32_t i) { if (i == " <> test <> ") { return nullptr; } return it; }", "int f(const Item *_Nonnull it, uint32_t i) { if (i == 0) { return 0; } const Item *t = pick(it, i); return t->x; }"]
            given "-1" `reports` ["deref t"]
            given "0" `reports` []

        it "learns nothing from a function that changes something" $
            [ "static Item *_Nullable get_last(List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return nullptr; } l->items_count = i; return l->items_count == 0 ? nullptr : &l->items[0]; }"
            , "int f(List *_Nonnull l, uint32_t i) { if (i >= l->items_count) { return 0; } const Item *t = get_last(l, i); return t->x; }"
            ] `reports` ["deref t"]

        it "reports a choice between pointers that may both be null" $
            ["int f(Item *_Nullable a, Item *_Nullable b) { const Item *t = first(a, b); return t->x; }"] `reports` ["deref t"]

        it "doesn't take a converted number for the number itself" $
            nullErrors
                [ "typedef struct Con { int x; } Con;"
                , "void f(Con *_Nullable c, uint32_t n) { if (n < 256) { return; } assert((uint8_t)n > 0 || c != nullptr); }"
                ] >>= (`shouldBe` ["assert (uint8_t)n > 0 || c != nullptr"])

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

            it "knows that vpx always has a VP8 codec, and that its pictures have 3 planes" $
                [ "vpx_codec_iface_t *_Nonnull codec(void) { return vpx_codec_vp8_dx(); }"
                , "void show(const uint8_t *_Nonnull y, const uint8_t *_Nonnull v);"
                , "void decode(vpx_codec_ctx_t *_Nonnull ctx, vpx_codec_iter_t *_Nonnull iter) {"
                , "  const vpx_image_t *img = vpx_codec_get_frame(ctx, iter);"
                , "  if (img != nullptr) { show(img->planes[0], img->planes[2]); }"
                , "}"
                ] `shouldReport` []

            it "reports a picture that vpx may not have" $
                [ "void show(const uint8_t *_Nonnull y);"
                , "void decode(vpx_codec_ctx_t *_Nonnull ctx, vpx_codec_iter_t *_Nonnull iter) {"
                , "  const vpx_image_t *img = vpx_codec_get_frame(ctx, iter);"
                , "  show(img->planes[0]);"
                , "}"
                ] `shouldReport` ["deref img"]

            it "reports an opus decoder that may not have been created" $
                [ "void keep(OpusDecoder *_Nonnull decoder);"
                , "void f(int *_Nonnull status) { keep(opus_decoder_create(48000, 1, status)); }"
                ] `shouldReport` ["keep#1 opus_decoder_create(48000, 1, status)"]

            it "treats addrinfo.ai_addr as non-null per POSIX getaddrinfo" $
                [ "void ok_addr(const struct addrinfo *_Nonnull ai, uint8_t dst[_Nonnull 128]) {"
                , "    memcpy(dst, ai->ai_addr, ai->ai_addrlen);"
                , "}"
                ] `shouldReport` []

        describe "array, fill, and callback-pair regressions" $ do
            it "checks explicit array dimensions and block scoping for local address arrays" $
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

    describe "a struct written whole while a pointer points into it" $ do
        let code between =
                [ "typedef struct In { int *_Nullable p; } In;"
                , "typedef struct Out { In in; int n; } Out;"
                , "typedef struct Other { int n; } Other;"
                , "static void put(Out *_Nonnull to, const Out *_Nonnull from) { *to = *from; }"
                , "static void other(Other *_Nonnull to, const Other *_Nonnull from) { *to = *from; }"
                , "int f(Out *_Nonnull o, const Out *_Nonnull from, Other *_Nonnull x, const Other *_Nonnull y) {"
                , "  const In *i = &o->in; if (i->p == nullptr) { return 0; } " <> between <> " return *i->p; }"
                ]
        it "reports a field of the inner struct" $
            mapM_ (\w -> code w `shouldReport` ["deref i->p"]) ["*o = *from;", "put(o, from);", "memset(o, 0, sizeof(Out));"]

        it "keeps the field when a struct without it is written" $
            mapM_ (\w -> code w `shouldReport` []) ["*x = *y;", "other(x, y);", "o->n = 1;"]

    describe "a field that differs between builds" $ do
        let code a b = ["typedef struct Bar {", "#ifdef HAVE_BIG", "  int *" <> a <> " p;", "#else", "  int *" <> b <> " p;", "#endif /* HAVE_BIG */", "  int n;", "} Bar;", "int f(const Bar *_Nonnull b) { return *b->p; }"]
        it "is null if one of them allows it" $ do
            code "_Nullable" "_Nonnull" `shouldReport` ["deref b->p"]
            code "_Nonnull" "_Nullable" `shouldReport` ["deref b->p"]
            code "_Nonnull" "_Nonnull" `shouldReport` []

    describe "a global defined elsewhere" $
        it "is null if its declaration allows it" $ do
            ["extern int *_Nullable g_p;", "int f(void) { return *g_p; }"] `shouldReport` ["deref g_p"]
            ["extern int *_Nonnull g_p;", "int f(void) { return *g_p; }"] `shouldReport` []
    describe "locals of the same name in separate blocks" $ do
        let checked first second =
                [ "static bool some(const int *_Nullable p) { return p != nullptr; }"
                , "static bool yes(int k) { return k > 0; }"
                , "int f(const int *_Nullable p, int k) {"
                , "  if (k > 5) { const bool r = " <> first <> "; if (r) { return *p; } }"
                , "  else { const bool r = " <> second <> "; if (r) { return *p; } }"
                , "  return 0;"
                , "}"
                ]
        it "reports a pointer that only the other one says isn't null" $ do
            checked "yes(k)" "some(p)" `shouldReport` ["deref p", "deref p"]
            checked "yes(k)" "yes(k)" `shouldReport` ["deref p", "deref p"]

        it "knows a pointer isn't null from the only one" $
            [ "static bool some(const int *_Nullable p) { return p != nullptr; }"
            , "int f(const int *_Nullable p) { const bool r = some(p); if (r) { return *p; } return 0; }"
            ] `shouldReport` []

    describe "what a call stored where a later call may change it" $ do
        let code keep between =
                [ "typedef struct Gg { int *_Nullable *_Nullable pp; } Gg;"
                , "static int get(Gg *_Nonnull g, int *_Nullable *_Nonnull pp, int *_Nonnull q) { " <> keep <> " *pp = q; return 1; }"
                , "static void clear(Gg *_Nonnull g) { if (g->pp != nullptr) { *g->pp = nullptr; } }"
                , "static void other(int *_Nonnull q) { *q = 2; }"
                , "int f(int *_Nonnull q) { Gg g = {nullptr}; int *x = nullptr; const int r = get(&g, &x, q); " <> between <> " if (r == 1) { return *x; } return 0; }"
                ]
        it "reports a variable that is cleared through the pointer kept to it" $
            code "g->pp = pp;" "clear(&g);" `shouldReport` ["deref x"]

        it "keeps it past other calls, and until the one that changes it" $ do
            code "g->pp = pp;" "other(q);" `shouldReport` []
            code "g->pp = pp;" "if (r == 1) { q = x; other(x); clear(&g); return 2; }" `shouldReport` []
            code "g->pp = pp;" "for (int i = 0; i < 3; ++i) { if (r == 1) { other(x); } clear(&g); }" `shouldReport` ["other#1 x", "deref x"]

        it "keeps what is behind a parameter if only the caller's local is there" $ do
            let slot more =
                    [ "typedef struct St { int *_Nullable slot; } St;"
                    , "void other(void);"
                    , "static int get(int *_Nonnull a, int *_Nullable *_Nonnull o, int k) { if (k > 3) { return -1; } *o = a; return 1; }"
                    , "static int find(int *_Nonnull a, int *_Nullable *_Nonnull o, int k) { const int c = get(a, o, k); other(); if (c < 1) { return -1; } return c; }"
                    , "int f(int *_Nonnull a, int k) { int *x = nullptr; if (find(a, &x, k) == -1) { return 0; } return *x; }"
                    ] ++ more
            nullErrorsIn ["f"] (slot []) >>= (`shouldMatchList` [])
            nullErrorsIn ["f", "h"] (slot ["int h(St *_Nonnull s, int *_Nonnull a, int k) { return find(a, &s->slot, k); }"]) >>= (`shouldMatchList` ["deref x"])

    describe "which out-parameters a function sets" $ do
        let get ty first =
                [ "static " <> ty <> " get(int *_Nonnull a, uint32_t k, int *_Nullable *_Nonnull o) { " <> first <> " *o = a; return 0; }"
                , "int f(int *_Nonnull a, uint32_t k) { int *o = nullptr; if (get(a, k, &o) == 0) { return *o; } return 0; }"
                ]
        it "reports one that isn't set where the number returned becomes 0" $
            mapM_ (\s -> get "uint8_t" s `shouldReport` ["deref o"])
                [ "if (k == 0) { const uint32_t r = 256; return (uint8_t)r; }"
                , "if (k == 0) { const uint32_t r = 256; return r; }"
                , "if (k == 0) { return 256; }" ]

        it "accepts one that isn't set where another number is returned" $
            mapM_ (\s -> get "uint8_t" s `shouldReport` [])
                [ "if (k == 0) { const uint32_t r = 7; return (uint8_t)r; }", "if (k == 0) { return 1; }" ]

        it "reports one the function points somewhere else first" $
            get "int" "int *t = nullptr; o = &t;" `shouldReport` ["deref o"]

        it "reports one that only one of the definitions sets" $
            [ "#ifdef USE_A"
            , "static bool get(int *_Nonnull a, int *_Nullable *_Nonnull o) { return true; }"
            , "#else"
            , "static bool get(int *_Nonnull a, int *_Nullable *_Nonnull o) { *o = a; return true; }"
            , "#endif /* USE_A */"
            , "int f(int *_Nonnull a) { int *o = nullptr; if (!get(a, &o)) { return 0; } return *o; }"
            ] `shouldReport` ["deref o"]

    describe "initialisers" $ do
        let types =
                [ "typedef struct In { int a; } In;"
                , "typedef struct Bar { int *_Nonnull f; int n; int *_Nullable g; } Bar;"
                , "typedef struct Two { int *_Nonnull f[2]; } Two;"
                , "typedef struct Nest { int *_Nonnull f; In n; } Nest;"
                ]
        it "reports null for a place that must not be null" $ do
            (types ++ [ "int f(int *_Nonnull p) { int *_Nonnull a[2] = {nullptr, p}; return *a[1]; }" ]) `shouldReport` ["null store a[0] nullptr"]
            (types ++ [ "int f(int *_Nonnull p) { Two b = {{p, nullptr}}; return *b.f[0]; }" ]) `shouldReport` ["null store b.f[1] nullptr"]
            (types ++ [ "int f(void) { Nest b = {nullptr, {4}}; return b.n.a; }" ]) `shouldReport` ["null store b.f nullptr"]
            (types ++ [ "int f(void) { Bar b; b = (Bar){nullptr}; return b.n; }" ]) `shouldReport` ["null store (Bar).f nullptr"]
            (types ++ [ "static const Bar table = {nullptr, 3};", "int f(void) { return table.n; }" ]) `shouldReport` ["null store table.f nullptr"]

        it "accepts the others, and a struct that starts as all zeros" $
            (types ++
                [ "static int num = 3;"
                , "static const Bar table = {&num, 3, nullptr};"
                , "int f(int *_Nonnull p) { Bar b = {p, 2, nullptr}; Bar z = {nullptr}; Bar y = {0}; int *_Nonnull a[2] = {p, p}; z.f = p; y.f = p; b = (Bar){p}; return *b.f == 1 ? *a[0] : *table.f; }"
                ]) `shouldReport` []

    describe "a pointer to one that must not be null" $ do
        let code body =
                [ "typedef struct Ho { int *_Nonnull f; } Ho;"
                , "static void clear(int *_Nullable *_Nonnull pp) { *pp = nullptr; }"
                , "static void swap(int *_Nullable *_Nonnull pp, int *_Nonnull q) { *pp = q; }"
                , "static int look(int *_Nullable *_Nonnull pp) { return *pp == nullptr ? 1 : 2; }"
                , "int f(int *_Nonnull q) { int *_Nonnull p = q; Ho h = {q}; " <> body <> " return *p + *h.f; }"
                ]
        it "reports a call that may store null through it" $ do
            code "clear(&p);" `shouldReport` ["store p what clear stores"]
            code "clear(&h.f);" `shouldReport` ["store h.f what clear stores"]

        it "accepts a call that stores another pointer or nothing" $
            mapM_ (\s -> code s `shouldReport` []) ["swap(&p, q);", "look(&p);"]

    describe "functions called through a type that says less" $ do
        let run param ret target body =
                [ "typedef " <> ret <> " run_cb(int *" <> param <> " p);"
                , target
                , "static int run(run_cb *_Nonnull cb, int *_Nonnull x, int *_Nullable y) { " <> body <> " }"
                , "int f(int *_Nonnull x) { return run(g, x, nullptr); }"
                ]
            needs = "static int g(int *_Nonnull p) { return *p; }"
        it "reports null for a parameter that must not be null for one of them" $ do
            run "_Nullable" "int" needs "return cb(nullptr);" `shouldReport` ["null cb#1 nullptr"]
            run "_Nullable" "int" needs "return cb(y);" `shouldReport` ["null g#1 nullptr"]
            run "_Nullable" "int" needs "return y != nullptr ? cb(y) : 0;" `shouldReport` []
            run "_Nullable" "int" needs "return cb(x);" `shouldReport` []

        it "reports a result that one of them returns null for" $ do
            run "_Nullable" "int *_Nonnull" "static int *_Nullable g(int *_Nullable p) { return p; }" "return *cb(x);" `shouldReport` ["deref cb(x)"]
            run "_Nonnull" "int *_Nonnull" "static int *_Nonnull g(int *_Nonnull p) { return p; }" "return *cb(x);" `shouldReport` []

    describe "a callback that needs the object stored with it" $ do
        let code store obj =
                [ "typedef int get_cb(void *_Nullable obj);"
                , "typedef struct Hty { get_cb *_Nullable cb; void *_Nullable obj; } Hty;"
                , "static int g(void *_Nonnull obj) { const int *x = (const int *)obj; return *x; }"
                , "static void set(Hty *_Nonnull h, get_cb *_Nullable cb, void *_Nullable obj) { h->cb = cb; h->obj = obj; }"
                , "void reg(Hty *_Nonnull h, int *_Nonnull x, int *_Nullable y) { " <> store <> obj <> " }"
                , "int f(const Hty *_Nonnull h) { if (h->cb == nullptr) { return 0; } return h->cb(h->obj); }"
                ]
        it "reports null stored with it" $ do
            code "h->cb = g; h->obj = " "nullptr;" `shouldReport` ["null g#1 nullptr"]
            code "h->cb = g; h->obj = " "y;" `shouldReport` ["g#1 y"]
            code "set(h, g, " "nullptr);" `shouldReport` ["null g#1 nullptr"]

        it "accepts an object that isn't null, and null without a callback" $ do
            code "h->cb = g; h->obj = " "x;" `shouldReport` []
            code "set(h, g, " "x);" `shouldReport` []
            code "set(h, nullptr, " "nullptr);" `shouldReport` []

    describe "a setter that is also in a table" $ do
        let code obj =
                [ "typedef int get_cb(int k);"
                , "typedef struct Hty { get_cb *_Nullable cb; int *_Nullable obj; } Hty;"
                , "typedef void set_cb(Hty *_Nonnull h, get_cb *_Nullable cb, int *_Nullable obj);"
                , "typedef struct Oty { set_cb *_Nonnull set; } Oty;"
                , "static int g(int k) { return k; }"
                , "static void set(Hty *_Nonnull h, get_cb *_Nullable cb, int *_Nullable obj) { h->cb = cb; h->obj = obj; }"
                ] ++ obj ++
                [ "void reg(Hty *_Nonnull h, int *_Nonnull a) { set(h, g, a); }"
                , "int f(const Hty *_Nonnull h) { if (h->cb == nullptr) { return 0; } return h->cb(*h->obj); }"
                ]
            checked = nullErrorsIn ["reg", "reg2", "f"]
        it "reports what a call through the table leaves null" $
            checked (code [ "static const Oty ops = {set};", "void reg2(Hty *_Nonnull h) { ops.set(h, g, nullptr); }" ]) >>= (`shouldMatchList` ["deref h->obj"])

        it "knows the object isn't null where all calls are by name" $
            checked (code []) >>= (`shouldMatchList` [])

    describe "a list of pointers with a count" $ do
        let code outer inner =
                [ "int f(int *_Nonnull x) {"
                , "  int s = 0; " <> outer
                , "  for (uint32_t i = 0; i < 5; ++i) {"
                , "    " <> inner <> " int **a = (int **)calloc(5, sizeof(int *));"
                , "    if (a == nullptr) { return 0; }"
                , "    if (n < 5) { a[n] = x; ++n; }"
                , "    for (uint32_t j = 0; j < n; ++j) { s = *a[j]; }"
                , "    free(a);"
                , "  }"
                , "  return s;"
                , "}"
                ]
        it "reports its elements where the count is from the list before" $
            code "uint32_t n = 0;" "" `shouldReport` ["deref a[j]"]

        it "accepts them where the count starts with the list" $
            code "" "uint32_t n = 0;" `shouldReport` []

    describe "pointers that were never set" $ do
        let types =
                [ "typedef struct Obj { int *_Nullable p; int *_Nullable q; int n; } Obj;"
                , "typedef union Uni { int *_Nullable a; char *_Nullable b; } Uni;"
                , "typedef struct Ev { int type; Uni data; } Ev;"
                , "static void init(Obj *_Nonnull o) { o->p = nullptr; o->q = nullptr; }"
                , "static void kill_obj(Obj *_Nullable o) { if (o == nullptr) { return; } free(o->p); free(o->q); free(o); }"
                , "static bool add(const Ev *_Nonnull e) { return e->type == 1 ? e->data.a != nullptr : e->data.b != nullptr; }"
                ]
            new size = "Obj *o = (Obj *)malloc(" <> size <> "); if (o == nullptr) { return; } "
        it "reports a local without a value" $ do
            (types ++ [ "int f(bool b) { int y = 2; int *p; if (b) { p = &y; } return p == nullptr ? 0 : *p; }" ]) `shouldReport` ["unset p"]
            (types ++ [ "void f(void) { Obj o; o.q = nullptr; free(o.p); }" ]) `shouldReport` ["unset o.p"]
            (types ++ [ "bool f(void) { Ev e; e.type = 1; return add(&e); }" ]) `shouldReport` ["unset e.data"]

        it "reports memory that isn't cleared" $ do
            (types ++ [ "void f(void) { " <> new "sizeof(Obj)" <> "free(o->p); free(o); }" ]) `shouldReport` ["unset o->p"]
            (types ++ [ "void f(void) { " <> new "sizeof(Obj)" <> "o->p = nullptr; kill_obj(o); }" ]) `shouldReport` ["unset o->q"]
            (types ++ [ "void f(void) { " <> new "sizeof(Obj)" <> "Obj *t = o; free(t->p); free(o); }" ]) `shouldReport` ["unset t->p"]
            (types ++ [ "Obj *_Nullable f(void) { Obj *o = (Obj *)malloc(sizeof(Obj)); if (o == nullptr) { return nullptr; } o->p = nullptr; return o; }" ]) `shouldReport` ["unset o->q"]
            (types ++ [ "void f(void) { " <> new "4 * sizeof(Obj)" <> "free(o[1].p); free(o); }" ]) `shouldReport` ["unset malloc(4 * sizeof(Obj))"]

        it "accepts pointers that are set first" $
            mapM_ (\c -> (types ++ [c]) `shouldReport` [])
                [ "int f(int *_Nonnull a, int *_Nonnull b, int k) { int *_Nonnull p; if (k > 1) { p = a; } else { p = b; } return *p; }"
                , "void f(void) { Obj o; init(&o); free(o.p); }"
                , "void f(void) { Obj o; memset(&o, 0, sizeof(o)); free(o.p); }"
                , "bool f(int *_Nonnull x) { Ev e; e.type = 1; e.data.a = x; return add(&e); }"
                , "void f(void) { " <> new "sizeof(Obj)" <> "o->p = nullptr; o->q = nullptr; kill_obj(o); }"
                , "void f(void) { " <> new "sizeof(Obj)" <> "o->n = 3; free(o); }"
                , "void f(void) { Obj *o = (Obj *)calloc(1, sizeof(Obj)); kill_obj(o); }"
                ]

    describe "locals that a call sets for some results only" $ do
        let get = "static int get(int *_Nonnull a, int *_Nonnull *_Nonnull o, uint32_t k) { if (k > 9) { return -1; } if (k == 3) { return 0; } *o = a; return 1; }"
            gets test = [ get, "int f(int *_Nonnull a, uint32_t n) { int *_Nonnull p; const int ret = get(a, &p, n); " <> test <> " return *p; }" ]
            unpack = "static int unpack(const uint8_t *_Nonnull d, uint16_t *_Nullable done) { if (d[0] == 0) { return -1; } if (done != nullptr) { *done = 3; } return 2; }"
            unpacks test = [ unpack, "int f(const uint8_t *_Nonnull d, uint8_t c) { uint16_t n; const int k = unpack(d, &n); " <> test <> " return n; }" ]
        it "reports one read where the call may not have set it" $ do
            gets "if (ret == -1) { return 0; }" `shouldReport` ["unset p"]
            gets "if (p == nullptr) { return 0; }" `shouldReport` ["unset p"]
            unpacks "if (k > c) { return -1; }" `shouldReport` ["unset n"]

        it "accepts one read where the result says it's set" $ do
            gets "if (ret == -1) { return 0; } if (ret == 0) { return 0; }" `shouldReport` []
            gets "if (ret <= 0) { return 0; }" `shouldReport` []
            unpacks "if (k != c) { return -1; }" `shouldReport` []

        it "follows functions that pass the address on" $ do
            let code test =
                    [ "static bool one(const uint8_t *_Nonnull b, uint32_t *_Nonnull v) { if (b[0] == 0) { return false; } memcpy(v, b, 1); return true; }"
                    , "static bool two(const uint8_t *_Nonnull b, uint32_t *_Nonnull v) { return b[0] != 2 && one(b, v); }"
                    , "uint32_t f(const uint8_t *_Nonnull b) { uint32_t v; " <> test <> " return v; }"
                    ]
            code "if (!two(b, &v) || v > 5) { return 0; }" `shouldReport` []
            code "two(b, &v);" `shouldReport` ["unset v"]

        it "knows it from a pointer that is returned, and at the end of a function without a result" $ do
            [ "static const uint8_t *_Nullable pick(const uint8_t *_Nonnull b, uint16_t *_Nonnull v) { if (b[0] == 0) { return nullptr; } *v = 3; return b; }"
              , "int f(const uint8_t *_Nonnull b) { uint16_t v; const uint8_t *p = pick(b, &v); if (p == nullptr) { return 0; } return v; }"
              ] `shouldReport` []
            [ "static void put(int k, int *_Nonnull v) { if (k > 3) { return; } *v = 3; }", "int f(int k) { int v; put(k, &v); return v; }" ] `shouldReport` ["unset v"]
            [ "static void put(int *_Nonnull v) { *v = 3; }", "int f(void) { int v; put(&v); return v; }" ] `shouldReport` []

        it "reports a number that an assignment only sets on one path" $
            [ "int f(int k) { int v; if (k > 2) { v = 1; } return v; }" ] `shouldReport` ["unset v"]

        it "reports a function that reads a place it's given before it's set" $ do
            let code first =
                    [ "static int get(int k, int *_Nullable *_Nonnull r) { " <> first <> " if (k > 3) { return -1; } *r = nullptr; return 1; }"
                    , "static int look(int k, int *_Nullable *_Nonnull r) { const int c = get(k, r); int *q = *r; if (c < 1) { free(q); return -1; } return c; }"
                    , "int f(int k) { int *root; if (look(k, &root) == -1) { return 0; } return root == nullptr ? 1 : 2; }"
                    ]
            code "" `shouldReport` ["unset *r"]
            code "*r = nullptr;" `shouldReport` []

        it "accepts it if the caller set the place first" $
            [ "static void more(uint32_t *_Nonnull n) { *n = *n < 5 ? 1 : 2; }", "uint32_t f(void) { uint32_t n; n = 5; more(&n); return n; }" ] `shouldReport` []

    describe "null tests that are kept in a variable" $ do
        it "knows the pointer if the variable is true" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p != nullptr && c; if (v) { return len(p); } return 0; }"
            ] `shouldReport` []

        it "knows it from a test for null that failed" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p == nullptr || c; if (!v) { return len(p); } return 0; }"
            ] `shouldReport` []

        it "knows it from a variable that uses another one" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p != nullptr; const bool w = v && c; if (w) { return len(p); } return 0; }"
            ] `shouldReport` []

        it "doesn't if something else can make it true" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p != nullptr || c; if (v) { return len(p); } return 0; }"
            ] `shouldReport` ["len#1 p"]

        it "doesn't on the other branch" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p != nullptr && c; if (v) { return 0; } return len(p); }"
            ] `shouldReport` ["len#1 p"]

        it "doesn't if the variable changes" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { bool v = p != nullptr; if (c) { v = true; } if (v) { return len(p); } return 0; }"
            ] `shouldReport` ["len#1 p"]

        it "doesn't if the pointer changes" $
            [ "static int len(const int *_Nonnull p) { return *p; }"
            , "int f(int *_Nullable p, bool c) { const bool v = p != nullptr; if (c) { p = nullptr; } if (v) { return len(p); } return 0; }"
            ] `shouldReport` ["len#1 p"]

    describe "regressions" $ do
        it "checks _Nonnull arguments on functions that never return" $
            [ "static void die(const char *_Nonnull msg) { puts(msg); abort(); }"
            , "void bad(void) { die(nullptr); }"
            ] `shouldReport` ["null die#1 nullptr"]

        it "terminates in keptTests on self-referential boolean locals" $ do
            res <- timeout 2000000 (nullErrors
                [ "void hang(void) { bool a = !a; if (a) { return; } }" ] >>= evaluate . length)
            res `shouldSatisfy` (/= Nothing)

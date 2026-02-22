{-# LANGUAGE FlexibleContexts  #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.InferenceSpec (spec) where

import           Control.Monad                                   (when)
import           Data.Either                                     (isLeft,
                                                                  isRight)
import qualified Data.Set                                        as Set
import           Data.Text                                       (Text)
import qualified Data.Text                                       as T
import qualified Language.Cimple                                 as C
import           Language.Cimple.Program                         (Program)
import qualified Language.Hic.Core.Errors                        as E
import           Language.Hic.Core.Pretty                        (ppErrorInfo,
                                                                  renderPlain)
import           Language.Hic.Inference.EngineSpec               (mustParse)
import           Language.Hic.Inference.Program                  (fromCimple)
import           Language.Hic.Refined.BufferSize                 (World (..))
import           Language.Hic.Refined.Inference                  (collectRefined,
                                                                  inferRefined,
                                                                  rrErrors,
                                                                  rrSolved,
                                                                  solveCollectedWith)
import           Language.Hic.TestUtils                          (mustParseFiles)
import           Language.Hic.TypeSystem.Ordered.HotspotAnalysis (garTypeSystem,
                                                                  runGlobalStructuralAnalysis)
import           Test.Hspec

shouldHaveRefinedError :: HasCallStack => [Text] -> [Text] -> Expectation
shouldHaveRefinedError input expectedErrorTexts = do
    prog <- mustParse input
    programShouldHaveRefinedError prog expectedErrorTexts

programShouldHaveRefinedError :: HasCallStack => Program Text -> [Text] -> Expectation
programShouldHaveRefinedError prog expectedErrorTexts = do
    let globalAnalysis = runGlobalStructuralAnalysis prog
    let hicProgram = fromCimple prog
    let refinedResult = inferRefined (garTypeSystem globalAnalysis) hicProgram
    let filteredErrors = filter (not . isNullability . E.errType) (rrErrors refinedResult)
    let actualErrorTexts = map errorToText filteredErrors
    -- Force pretty-printing of every reported error so Refined.Pretty is exercised.
    mapM_ (\ei -> renderPlain (ppErrorInfo "test.c" ei Nothing) `shouldSatisfy` (not . T.null)) filteredErrors
    when (null expectedErrorTexts) $
        rrSolved refinedResult `shouldSatisfy` isRight
    actualErrorTexts `shouldMatchList` expectedErrorTexts
  where
    -- Nullability, bounds, and integer-conversion diagnostics are tested
    -- separately in NullabilitySpec and BufferSizeSpec.
    isNullability = \case
        E.MayBeNull{}          -> True
        E.IndexOutOfBounds{}   -> True
        E.PointerPastEnd{}     -> True
        E.NegativeToUnsigned{} -> True
        E.TooBigForSigned{}    -> True
        _                      -> False
    errorToText ei = case E.errType ei of
        E.CustomError t -> t
        E.RefinedVariantMismatch -> "Refined type mismatch detected in fixpoint solver"
        E.RefinedNullabilityMismatch -> "Refined type mismatch detected in fixpoint solver"
        E.RefinedCastMismatch -> "Cast between incompatible types"
        E.ArgumentTooShort f i _ _ -> "Argument " <> T.pack (show i) <> " of " <> f <> " is too short"
        _ -> T.pack $ show (E.errType ei)

shouldHaveNoRefinedErrors :: HasCallStack => [Text] -> Expectation
shouldHaveNoRefinedErrors input = shouldHaveRefinedError input []

-- | Like 'shouldHaveRefinedError', but parses the input as a platform-layer
-- file (@toxcore/os_network.c@) that may use OS types and functions.
platformShouldHaveRefinedError :: HasCallStack => [Text] -> [Text] -> Expectation
platformShouldHaveRefinedError input expected = do
    prog <- mustParseFiles [("toxcore/os_network.c", input)]
    programShouldHaveRefinedError prog expected

spec :: Spec
spec = do
    describe "Basic type checking" $ do
        it "allows incrementing integers" $ do
            shouldHaveNoRefinedErrors
                [ "void f() {"
                , "    int32_t i = 0;"
                , "    ++i;"
                , "}"
                ]

        it "allows decrementing integers" $ do
            shouldHaveNoRefinedErrors
                [ "void f() {"
                , "    int32_t i = 10;"
                , "    --i;"
                , "}"
                ]

        it "handles pointer typedefs without crashing on TyPointer" $ do
            shouldHaveNoRefinedErrors
                [ "typedef int32_t *Int_Ptr;"
                , "int32_t f(Int_Ptr _Nonnull p) { return *p; }"
                ]

        it "takes the address of a function as the function pointer its name is" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct Conn { int32_t x; } Conn;"
                , "typedef int32_t status_cb(void *_Nonnull object, uint32_t n);"
                , "void status_handler(Conn *_Nonnull con, status_cb *_Nonnull cb, void *_Nonnull object);"
                , "static int32_t on_status(void *_Nonnull object, uint32_t n) { const Conn *c = (const Conn *)object; return c->x; }"
                , "void f(Conn *_Nonnull con) { status_handler(con, &on_status, con); }"
                ]

        it "doesn't take a struct's field for a function of the same name" $ do
            shouldHaveNoRefinedErrors
                [ "typedef int32_t data_cb(void *_Nonnull object, int32_t n);"
                , "typedef struct Conns { data_cb *_Nullable on_data; } Conns;"
                , "void set_handler(Conns *_Nonnull c, data_cb *_Nonnull handler);"
                , "static int32_t on_data(void *_Nonnull object, int32_t n) { return n; }"
                , "void f(Conns *_Nonnull c) { set_handler(c, &on_data); }"
                ]

        it "defines a function declared with an array of a struct with a void * as a pointer to it" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct Ev_Result { int32_t sock; void *_Nullable data; } Ev_Result;"
                , "int32_t ev_run(Ev_Result results[_Nonnull], uint32_t max_results);"
                , "int32_t ev_run(Ev_Result *results, uint32_t max_results) { return results[0].sock; }"
                ]

        it "takes the address of a function pointer variable as a pointer to it" $ do
            shouldHaveRefinedError
                [ "typedef int32_t status_cb(void *_Nonnull object, uint32_t n);"
                , "void take(status_cb *_Nonnull cb);"
                , "void g(status_cb *_Nonnull cb) { take(&cb); }"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "checks a function's parameters against what a callback type gives them" $ do
            shouldHaveRefinedError
                [ "typedef int32_t int_cb(int32_t x);"
                , "void reg_int(int_cb *_Nonnull cb);"
                , "int32_t takes_ptr(uint8_t *_Nonnull p);"
                , "void f(void) { reg_int(takes_ptr); }"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "lets a function take null where a callback type gives non-null" $ do
            shouldHaveNoRefinedErrors
                [ "typedef int32_t obj_cb(void *_Nonnull object);"
                , "void reg_obj(obj_cb *_Nonnull cb);"
                , "int32_t takes_null(void *_Nullable object);"
                , "void f(void) { reg_obj(takes_null); }"
                ]

        it "allows a cast between pointers to bytes of different types" $ do
            shouldHaveNoRefinedErrors
                [ "int32_t send_text(const char *_Nonnull buf, int32_t len);"
                , "void f(const uint8_t data[_Nonnull 4]) { send_text((const char *)data, 4); }"
                ]

        it "allows a cast of a pointer to a single byte" $ do
            shouldHaveNoRefinedErrors
                [ "int32_t read_text(char *_Nonnull buf, int32_t len);"
                , "int32_t f(void) { uint8_t byte; return read_text((char *)&byte, 1); }"
                ]

        it "allows two callbacks in a struct to have objects of different types" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct Call { int32_t n; } Call;"
                , "typedef struct Loss { int32_t m; } Loss;"
                , "typedef int32_t send_cb(void *_Nonnull user_data, uint16_t length);"
                , "typedef int32_t recv_cb(void *_Nonnull user_data, uint32_t bytes);"
                , "typedef struct Ses { send_cb *_Nonnull send; void *_Nonnull send_data; recv_cb *_Nonnull recv; void *_Nonnull recv_data; } Ses;"
                , "static int32_t on_send(void *_Nonnull user_data, uint16_t length) { const Call *call = (const Call *)user_data; return call->n; }"
                , "static int32_t on_recv(void *_Nonnull user_data, uint32_t bytes) { Loss *loss = (Loss *)user_data; return loss->m; }"
                , "static void init(Ses *_Nonnull s, send_cb *_Nonnull send, void *_Nonnull send_data, recv_cb *_Nonnull recv, void *_Nonnull recv_data) { s->send = send; s->send_data = send_data; s->recv = recv; s->recv_data = recv_data; }"
                , "void go(Ses *_Nonnull s, Call *_Nonnull c, Loss *_Nonnull l) { init(s, on_send, c, on_recv, l); }"
                ]

        it "still reports a number seen as bytes through a cast" $ do
            shouldHaveRefinedError
                [ "void fill(uint8_t *_Nonnull p, uint32_t n);"
                , "void g(void) { uint32_t x; fill((uint8_t *)&x, 4); }"
                ]
                ["Cast between incompatible types"]

        it "still reports a struct seen as bytes through a cast" $ do
            shouldHaveRefinedError
                [ "typedef struct Conn { int32_t *_Nullable p; } Conn;"
                , "void fill(uint8_t *_Nonnull p, uint32_t n);"
                , "void g(Conn *_Nonnull c) { fill((uint8_t *)c, sizeof(Conn)); }"
                ]
                ["Cast between incompatible types"]

        it "takes an array's size that is a sum as one dimension" $ do
            shouldHaveNoRefinedErrors
                [ "#define MAX_PACKET_SIZE 2048"
                , "#define CRYPTO_NONCE_SIZE 24"
                , "#define CRYPTO_PUBLIC_KEY_SIZE 32"
                , "typedef struct Random Random;"
                , "typedef struct TCP_Connection { const Random *rng; uint8_t last_packet[2 + MAX_PACKET_SIZE]; } TCP_Connection;"
                , "typedef struct TCP_Client_Connection { TCP_Connection con; } TCP_Client_Connection;"
                , "void random_nonce(const Random *rng, uint8_t nonce[CRYPTO_NONCE_SIZE]);"
                , "void f(TCP_Client_Connection *tcp_conn) { random_nonce(tcp_conn->con.rng, tcp_conn->con.last_packet + CRYPTO_PUBLIC_KEY_SIZE); }"
                ]

        it "allows assigning 0 to uint64_t" $ do
            shouldHaveNoRefinedErrors
                [ "void f() {"
                , "    uint64_t i = 0;"
                , "}"
                ]

        it "allows basic arithmetic on integers" $ do
            shouldHaveNoRefinedErrors
                [ "void f() {"
                , "    int32_t a = 10;"
                , "    int32_t b = 20;"
                , "    int32_t c = a + b;"
                , "    int32_t d = a - b;"
                , "}"
                ]

        it "allows passing an array element to a function taking void*" $ do
            shouldHaveNoRefinedErrors
                [ "void my_free(void *p);"
                , "void test(int32_t **ary, int32_t n) {"
                , "    for (int32_t i = 0; i < n; ++i) {"
                , "        my_free(ary[i]);"
                , "    }"
                , "}"
                ]

        it "allows packing a boolean into a byte array" $ do
            shouldHaveNoRefinedErrors
                [ "void net_pack_bool(uint8_t *bytes, bool v) {"
                , "    bytes[0] = v ? 1 : 0;"
                , "}"
                ]

        it "reports an error when assigning nullptr to a byte array" $ do
            shouldHaveRefinedError
                [ "void test(uint8_t *bytes) {"
                , "    bytes[0] = nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows returning a numeric literal from a function" $ do
            shouldHaveNoRefinedErrors
                [ "size_t get_one() {"
                , "    return 1;"
                , "}"
                ]

        it "allows assigning matching pointer types" $ do
            shouldHaveNoRefinedErrors
                [ "void f() {"
                , "    int32_t i = 0;"
                , "    int32_t *p;"
                , "    p = &i;"
                , "}"
                ]

        it "reports every conflict, not only the first" $ do
            shouldHaveRefinedError
                [ "void print_float(float *pf);"
                , "void print_int(int32_t *pi);"
                , "void f(int32_t *i, float *x) {"
                , "    print_float(i);"
                , "    print_int(x);"
                , "}"
                ]
                [ "Refined type mismatch detected in fixpoint solver"
                , "Refined type mismatch detected in fixpoint solver"
                ]

        it "reports a cast mismatch for incompatible pointers" $ do
            shouldHaveRefinedError
                [ "void f() {"
                , "    int32_t i = 0;"
                , "    float f = 0;"
                , "    int32_t *pi = &i;"
                , "    float *pf = &f;"
                , "    pf = (float *)pi;"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "rejects casting between structs of different sizes" $ do
            shouldHaveRefinedError
                [ "struct Small { int32_t a; };"
                , "struct Large { int32_t a; int32_t b; };"
                , "void test(struct Small *s) {"
                , "    struct Large *l = (struct Large *)s;"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "rejects casting between different structs with the same fields" $ do
            -- Hic enforces strict nominal identity. Even if two structs have the same
            -- fields, they are incompatible if their names differ.
            shouldHaveRefinedError
                [ "struct Alpha { int32_t x; };"
                , "struct Beta { int32_t x; };"
                , "void test(struct Alpha *a) {"
                , "    struct Beta *b = (struct Beta *)a;"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "rejects casting a larger struct to a smaller one" $ do
            -- C's "Base/Derived" struct-prefix cast pattern is forbidden in Hic.
            shouldHaveRefinedError
                [ "struct Base { int32_t type; };"
                , "struct Derived { int32_t type; float value; };"
                , "void test(struct Derived *d) {"
                , "    struct Base *b = (struct Base *)d; // Error: arity mismatch"
                , "}"
                ]
                ["Cast between incompatible types"]

    describe "Function calls" $ do
        it "rejects casting an argument to an incompatible pointer parameter" $ do
            shouldHaveRefinedError
                [ "void print_float(float *pf) { return; }"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    int32_t *pi = &i;"
                , "    print_float((float *)pi);"
                , "}"
                ]
                ["Cast between incompatible types"]

    describe "the operating system's interfaces" $ do
        it "lets only the os_ files use the operating system's types and functions" $ do
            prog <- mustParseFiles
                [ ("toxcore/os_network.c",
                    [ "int32_t os_probe(int32_t fd) { struct ifreq req; return ioctl(fd, 1, &req); }" ])
                , ("toxcore/LAN_discovery.c",
                    [ "int32_t probe(int32_t fd) { struct ifreq req; return ioctl(fd, 1, &req); }" ])
                ]
            programShouldHaveRefinedError prog
                [ "PlatformOutsideItsLayer \"struct ifreq\""
                , "PlatformOutsideItsLayer \"ioctl\""
                ]

        it "reports C library functions whose buffers it doesn't check" $ do
            prog <- mustParseFiles
                [ ("toxcore/a.c", [ "void f(char *_Nonnull to, const char *_Nonnull from) { strcpy(to, from); }" ]) ]
            programShouldHaveRefinedError prog
                [ "strcpy isn't supported: the size of its buffer isn't checked" ]

        it "lets a socket address be seen as each kind of socket address" $ do
            platformShouldHaveRefinedError
                [ "int32_t use_addr(const struct sockaddr *_Nonnull addr);"
                , "typedef struct Network_Addr { struct sockaddr_storage addr; } Network_Addr;"
                , "int32_t f(Network_Addr *_Nonnull a) {"
                , "    struct sockaddr_in *addr4 = (struct sockaddr_in *)&a->addr;"
                , "    return use_addr((const struct sockaddr *)addr4);"
                , "}"
                ]
                []

        it "doesn't let anything else be seen as a socket address" $ do
            platformShouldHaveRefinedError
                [ "typedef struct IP_Port { uint16_t port; } IP_Port;"
                , "int32_t use_addr(const struct sockaddr *_Nonnull addr);"
                , "int32_t f(IP_Port *_Nonnull ip_port) { return use_addr((const struct sockaddr *)ip_port); }"
                ]
                ["Cast between incompatible types"]

        it "lets a socket's number be a Windows handle" $ do
            platformShouldHaveRefinedError
                [ "void poll_handle(HANDLE handle);"
                , "void f(uintptr_t sock) { poll_handle((HANDLE)sock); }"
                ]
                []

        it "lets a string be given as LPSTR to a function that only reads it" $ do
            platformShouldHaveRefinedError
                [ "void f(const char *_Nonnull s, struct sockaddr_storage *_Nonnull addr) {"
                , "    int32_t len = sizeof(*addr);"
                , "    WSAStringToAddressA((LPSTR)s, 2, nullptr, (struct sockaddr *)addr, &len);"
                , "}"
                ]
                []

        it "doesn't let a string lose its const as LPSTR anywhere else" $ do
            platformShouldHaveRefinedError
                [ "void write_string(LPSTR s);"
                , "void f(const char *_Nonnull s) { write_string((LPSTR)s); }"
                ]
                ["Cast between incompatible types"]

    describe "void* handling" $ do
        it "reports an error when void* converts between incompatible pointer types" $ do
            shouldHaveRefinedError
                [ "void test() {"
                , "    int32_t i = 0;"
                , "    void *p = &i;"
                , "    float *pf = p;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver", "WrongObject \"p\" \"int32_t\" \"test\" \"float\""]

        it "rejects casting void** to float**" $ do
            shouldHaveRefinedError
                [ "void test() {"
                , "    int32_t i = 0;"
                , "    int32_t *pi = &i;"
                , "    void **pp = &pi;"
                , "    float **ppf = (float **)pp; // Error: T** cannot be unified with float**"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "allows casting malloc results to different pointer types" $ do
            shouldHaveNoRefinedErrors
                [ "void *malloc(size_t size);"
                , "void test() {"
                , "    int32_t *pi = (int32_t *)malloc(4);"
                , "    float *pf = (float *)malloc(4);"
                , "}"
                ]

        it "allows passing different pointer types to separate calls taking void*" $ do
            -- If void* uses a global T node, these two calls conflict.
            shouldHaveNoRefinedErrors
                [ "void f(void *p);"
                , "void test() {"
                , "    int32_t i;"
                , "    float f_val;"
                , "    f(&i);"
                , "    f(&f_val);"
                , "}"
                ]

        it "allows assigning sizeof(*p) to int32_t" $ do
            -- This verifies that VProperty (Algebraic Property) can decay to VBuiltin (Physical Integer).
            shouldHaveNoRefinedErrors
                [ "void test(void *p) {"
                , "    int32_t sz = sizeof(*p);"
                , "}"
                ]

    describe "Pointers and Qualifiers" $ do
        it "allows passing &i to a _Nonnull parameter" $ do
            -- &i is always non-null. It should be safe to pass to a non-null parameter.
            shouldHaveNoRefinedErrors
                [ "void take_nonnull(int32_t * _Nonnull p);"
                , "void test() {"
                , "    int32_t i;"
                , "    take_nonnull(&i);"
                , "}"
                ]

        it "allows casting away const from a mutable stack variable" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            -- Allowed because the underlying variable i is mutable.
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    int32_t i = 10;"
                , "    const int32_t *p = &i;"
                , "    int32_t *q = (int32_t *)p;"
                , "    *q = 20;"
                , "}"
                ]

        it "allows passing a mutable pointer to a const parameter" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "void f(const int32_t *p);"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    int32_t *p = &i;"
                , "    f(p);"
                , "}"
                ]

        it "passes a VLA where a sized array is required" $ do
            shouldHaveNoRefinedErrors
                [ "int32_t use(const uint8_t key[32]);"
                , "int32_t f(uint16_t size) {"
                , "    if (size < 32) { return -1; }"
                , "    VLA(uint8_t, buf, size);"
                , "    return use(buf);"
                , "}"
                ]

        it "doesn't let a function's local variable hide a function elsewhere" $ do
            shouldHaveNoRefinedErrors
                [ "bool in_list(const int32_t *p);"
                , "void a(void) { const bool in_list = true; }"
                , "bool b(void) { int32_t x = 1; return in_list(&x); }"
                ]

        it "takes a choice of a pointer or nullptr as a nullable pointer" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct IP_Port { uint32_t ip; } IP_Port;"
                , "uint32_t pick(bool set) {"
                , "    IP_Port x;"
                , "    x.ip = 1;"
                , "    const IP_Port *ip_port = set ? &x : nullptr;"
                , "    return ip_port == nullptr ? 0 : ip_port->ip;"
                , "}"
                ]

        it "checks an error return's assignment against what it assigns to" $ do
            -- `*out = val; return err;` is recognised as a Raise node that
            -- assigns val to *out and returns err.
            shouldHaveNoRefinedErrors
                [ "bool get(uint8_t **out, uint8_t *p) {"
                , "    if (p == nullptr) {"
                , "        *out = nullptr;"
                , "        return false;"
                , "    }"
                , "    *out = p;"
                , "    return true;"
                , "}"
                ]
            shouldHaveRefinedError
                [ "int get(uint8_t **out, float *f) {"
                , "    if (f == nullptr) {"
                , "        *out = f;"
                , "        return -1;"
                , "    }"
                , "    return 0;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows copying between enums and integers" $ do
            -- Checking whether the value fits in the target type is left to
            -- tokstyle.
            shouldHaveNoRefinedErrors
                [ "typedef enum Userstatus { USERSTATUS_NONE, USERSTATUS_AWAY } Userstatus;"
                , "typedef struct Friend { Userstatus userstatus; } Friend;"
                , "uint8_t get_status(const Friend *f) { return f->userstatus; }"
                , "void set_status(Friend *f, uint8_t status) { f->userstatus = status; }"
                ]

        it "allows casting between enums and integers" $ do
            shouldHaveNoRefinedErrors
                [ "typedef enum Connection_Status { CONNECTION_NONE, CONNECTION_TCP } Connection_Status;"
                , "Connection_Status to_status(int ret) { return (Connection_Status)ret; }"
                , "uint8_t from_status(Connection_Status s) { return (uint8_t)s; }"
                ]

        it "allows casting a size to an integer type" $ do
            shouldHaveNoRefinedErrors
                [ "int f(int len) {"
                , "    if (len < (int)sizeof(uint64_t)) {"
                , "        return 1;"
                , "    }"
                , "    return 0;"
                , "}"
                ]

        it "copies a constant struct's value into mutable storage" $ do
            -- Copying by value creates a new object without transferring the
            -- source's top-level const qualifier.
            shouldHaveNoRefinedErrors
                [ "typedef struct Family { uint8_t value; } Family;"
                , "static const Family family_ipv4 = {2};"
                , "Family net_family_ipv4(void) { return family_ipv4; }"
                , "void reset(Family *f) { *f = family_ipv4; }"
                ]

        it "knows the C, stdint and OS integer types" $ do
            platformShouldHaveRefinedError
                [ "void f(uint8_t b) {"
                , "    uint16_t x = (uint_fast16_t)b;"
                , "    uint64_t y = (unsigned long long)b;"
                , "    long int z = -1;"
                , "    nfds_t n = (nfds_t)x;"
                , "}"
                ]
                []

        it "binds an array parameter as an array in the function's body" $ do
            shouldHaveNoRefinedErrors
                [ "bool pk_equal(const uint8_t pk1[32], const uint8_t pk2[32]) {"
                , "    return pk1[0] == pk2[0];"
                , "}"
                ]

        it "checks what's assigned to a declared pointer against its declaration" $ do
            -- slot retains the declared type instead of binding to the initial
            -- nullptr. Assigning an address later does not conflict.
            shouldHaveNoRefinedErrors
                [ "struct Entry { int32_t x; };"
                , "void f(struct Entry *bucket) {"
                , "    struct Entry *slot = nullptr;"
                , "    slot = &bucket[1];"
                , "}"
                ]

        it "reports an error when dereferencing a pointer initialised to nullptr" $ do
            -- Previously this failed because dereferencing p met the nullptr
            -- initialiser bound to p. Declared variables now keep their
            -- declared type instead of being refined by assigned values, since
            -- refining them would also make (p = nullptr; ... p = &x;) conflict.
            pendingWith "assigned values don't refine a declared variable"
            shouldHaveRefinedError
                [ "void test() {"
                , "    int32_t *p = (int32_t *)nullptr;"
                , "    *p = 10;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Callback and userdata links" $ do
        it "rejects passing mismatched userdata to a struct's callback" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback {"
                , "    callback_cb *cb;"
                , "    void *userdata;"
                , "};"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test() {"
                , "    float f = 1.0f;"
                , "    struct My_Callback m;"
                , "    m.cb = (callback_cb *)handle_int;"
                , "    m.userdata = &f;"
                , "    m.cb(m.userdata); // Trigger discovery"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows matching callback and userdata types in a struct" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback {"
                , "    callback_cb *cb;"
                , "    void *userdata;"
                , "};"
                , "void handle_int(int32_t *pi) { *pi = 0; }"
                , "void test() {"
                , "    int32_t i = 10;"
                , "    struct My_Callback m;"
                , "    m.cb = (callback_cb *)handle_int;"
                , "    m.userdata = &i;"
                , "    m.cb(m.userdata);"
                , "}"
                ]

    describe "Pointer Arithmetic and Arrays" $ do
        it "lets an array stand in for a pointer to its elements" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct Peer { uint8_t pk[32]; } Peer;"
                , "void pk_copy(uint8_t *dest, const uint8_t *src);"
                , "void f(Peer *a, const Peer *b, const uint8_t *data) {"
                , "    pk_copy(a->pk, b->pk);"
                , "    pk_copy(a->pk, data);"
                , "    const uint8_t *p = b->pk;"
                , "    pk_copy(a->pk, p);"
                , "}"
                ]

        it "reports an array passed for a pointer to a different type" $ do
            shouldHaveRefinedError
                [ "typedef struct Peer { uint8_t pk[32]; } Peer;"
                , "void use(const float *f);"
                , "void f(const Peer *a) {"
                , "    use(a->pk);"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows a pointer where an array without a size is required" $ do
            shouldHaveNoRefinedErrors
                [ "void use(const uint8_t data[], uint32_t length);"
                , "void f(const uint8_t *p, uint32_t length) { use(p, length); }"
                ]

        it "reports a pointer passed where an array is required" $ do
            shouldHaveRefinedError
                [ "void use(const uint8_t key[32]);"
                , "void f(const uint8_t *data) {"
                , "    use(data);"
                , "}"
                ]
                ["Argument 1 of use is too short"]

        it "gives each function its own variables for a callback typedef's parameters" $ do
            shouldHaveNoRefinedErrors
                [ "typedef uint64_t time_cb(void *user_data);"
                , "typedef struct Mono_Time { time_cb *cb; void *user_data; } Mono_Time;"
                , "void set_callback(Mono_Time *mono_time, time_cb *cb) {"
                , "    mono_time->cb = cb;"
                , "    mono_time->user_data = mono_time;"
                , "}"
                , "typedef int handler_cb(void *object);"
                , "void register_handler(handler_cb *cb, void *object);"
                , "typedef struct Client { int x; } Client;"
                , "static int handle(void *object) {"
                , "    const Client *c = (const Client *)object;"
                , "    return c->x;"
                , "}"
                , "void init(Client *c) { register_handler(handle, c); }"
                ]

        it "allows nullptr for a nullable array parameter" $ do
            shouldHaveNoRefinedErrors
                [ "void use(const uint8_t key[_Nullable 32]);"
                , "void f(void) { use(nullptr); }"
                ]

        it "checks a call to a function declared in a file that comes later" $ do
            prog <- mustParseFiles
                [ ("a.c", ["void f(const uint8_t *data) { use(data); }"])
                , ("b.h", ["void use(const uint8_t key[32]);"])
                ]
            programShouldHaveRefinedError prog ["Argument 1 of use is too short"]

        it "keeps a local array an array after passing it as a pointer" $ do
            shouldHaveNoRefinedErrors
                [ "void fill(uint8_t *out);"
                , "void use(const uint8_t key[32]);"
                , "void f(void) {"
                , "    uint8_t key[32];"
                , "    fill(key);"
                , "    use(key);"
                , "}"
                ]

        it "reads the first element when dereferencing an array" $ do
            shouldHaveNoRefinedErrors
                [ "typedef struct Peer { uint8_t pk[32]; } Peer;"
                , "void f(const Peer *a, uint8_t *out) {"
                , "    *out = *a->pk;"
                , "}"
                ]

        it "allows advancing a pointer with += and -=" $ do
            shouldHaveNoRefinedErrors
                [ "void f(const uint8_t *data, uint8_t *out) {"
                , "    data += sizeof(uint16_t);"
                , "    data -= 1;"
                , "    *out = *data;"
                , "}"
                ]

        it "still checks the type of what an advanced pointer points to" $ do
            shouldHaveRefinedError
                [ "void f(const uint8_t *data, float *out) {"
                , "    data += 2;"
                , "    out = data;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "supports pointer increment (degrades to pointer)" $ do
            shouldHaveNoRefinedErrors
                [ "void test(int32_t *p) {"
                , "    ++p;"
                , "}"
                ]

        it "supports pointer subtraction (returns ptrdiff_t)" $ do
            shouldHaveNoRefinedErrors
                [ "void test(int32_t *p1, int32_t *p2) {"
                , "    int64_t d = p1 - p2;"
                , "}"
                ]

    describe "Per-instance void* fields" $ do
        it "allows different struct instances to store different types in a void* field" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "struct Box { void *data; };"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    float f = 0;"
                , "    struct Box b1;"
                , "    struct Box b2;"
                , "    b1.data = &i;"
                , "    b2.data = &f;"
                , "}"
                ]

        it "allows different types in separate void* fields of the same struct" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            -- Each void* field gets its own type parameter (Duo<T1, T2>).
            shouldHaveNoRefinedErrors
                [ "struct Duo { void *left; void *right; };"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    float f = 0;"
                , "    struct Duo d;"
                , "    d.left = &i;"
                , "    d.right = &f;"
                , "}"
                ]

        it "reports an error when a struct's callback is called with mismatched userdata" $ do
            -- Calling e.cb(e.userdata) links the two fields' types.
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct Entry { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test() {"
                , "    float f = 0;"
                , "    struct Entry e;"
                , "    e.cb = (callback_cb *)handle_int;"
                , "    e.userdata = &f;"
                , "    e.cb(e.userdata); // Trigger discovery"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Nested structs and pointers" $ do
        it "tracks callback and userdata types through a nested struct field" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "struct Wrapper { struct My_Callback inner; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    struct Wrapper w;"
                , "    w.inner.cb = (callback_cb *)handle_int;"
                , "    w.inner.userdata = &i;"
                , "    w.inner.cb(w.inner.userdata);"
                , "}"
                ]

        it "tracks callback and userdata types through a struct pointer" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test(struct My_Callback *p) {"
                , "    int32_t i = 0;"
                , "    p->cb = (callback_cb *)handle_int;"
                , "    p->userdata = &i;"
                , "    p->cb(p->userdata);"
                , "    p->userdata = nullptr;"
                , "}"
                ]

        it "reports a callback/userdata mismatch through a struct pointer" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test(struct My_Callback *p) {"
                , "    float f = 0;"
                , "    p->cb = (callback_cb *)handle_int;"
                , "    p->userdata = &f;"
                , "    p->cb(p->userdata); // Trigger discovery"
                , "    p->userdata = nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Struct Instances Through Pointers" $ do
        it "keeps pointer instances with different types apart" $ do
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void handle_float(float *pf);"
                , "void test(struct My_Callback *a, struct My_Callback *b) {"
                , "    int32_t i = 0;"
                , "    float x = 0;"
                , "    a->cb = (callback_cb *)handle_int;"
                , "    a->userdata = &i;"
                , "    a->cb(a->userdata);"
                , "    b->cb = (callback_cb *)handle_float;"
                , "    b->userdata = &x;"
                , "    b->cb(b->userdata);"
                , "    a->userdata = nullptr;"
                , "    b->userdata = nullptr;"
                , "}"
                ]

        it "checks a callback/userdata link in a callee for each instance passed to it" $ do
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void handle_float(float *pf);"
                , "void call(struct My_Callback *p) {"
                , "    p->cb(p->userdata);"
                , "}"
                , "void test(struct My_Callback *a, struct My_Callback *b) {"
                , "    int32_t i = 0;"
                , "    float x = 0;"
                , "    a->cb = (callback_cb *)handle_int;"
                , "    a->userdata = &i;"
                , "    call(a);"
                , "    b->cb = (callback_cb *)handle_float;"
                , "    b->userdata = &x;"
                , "    call(b);"
                , "    a->userdata = nullptr;"
                , "    b->userdata = nullptr;"
                , "}"
                ]

        it "reports a callback/userdata mismatch set in the caller and called in a callee" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void handle_float(float *pf);"
                , "void call(struct My_Callback *p) {"
                , "    p->cb(p->userdata);"
                , "}"
                , "void test(struct My_Callback *a) {"
                , "    float x = 0;"
                , "    a->cb = (callback_cb *)handle_int;"
                , "    a->userdata = &x;"
                , "    call(a);"
                , "    a->userdata = nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "keeps instances apart through a pointer field" $ do
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void handle_float(float *pf);"
                , "struct Outer { struct My_Callback *inner; };"
                , "void test(struct Outer *x, struct Outer *y) {"
                , "    int32_t i = 0;"
                , "    float v = 0;"
                , "    x->inner->cb = (callback_cb *)handle_int;"
                , "    x->inner->userdata = &i;"
                , "    x->inner->cb(x->inner->userdata);"
                , "    y->inner->cb = (callback_cb *)handle_float;"
                , "    y->inner->userdata = &v;"
                , "    y->inner->cb(y->inner->userdata);"
                , "    x->inner->userdata = nullptr;"
                , "    y->inner->userdata = nullptr;"
                , "}"
                ]

        it "checks each store to a pointer field against its declared type" $ do
            let socket nullness store =
                    [ "typedef struct Watch { int a; } Watch;"
                    , "typedef struct Other { uint8_t b[3]; } Other;"
                    , "typedef struct Sock { Watch *" <> nullness <> " watch; } Sock;"
                    , "void f(Sock *_Nonnull s, Watch *_Nonnull w, Watch *_Nullable n, Other *_Nonnull o) { " <> store <> " }"
                    ]
                mismatch = ["Refined type mismatch detected in fixpoint solver"]
            shouldHaveNoRefinedErrors (socket "_Nullable" "s->watch = w; s->watch = nullptr;")
            shouldHaveNoRefinedErrors (socket "_Nullable" "s->watch = nullptr; s->watch = w;")
            shouldHaveNoRefinedErrors (socket "_Nullable" "s->watch = w; s->watch = n;")
            shouldHaveNoRefinedErrors (socket "" "s->watch = w; s->watch = nullptr;")
            shouldHaveRefinedError (socket "_Nonnull" "s->watch = w; s->watch = nullptr;") mismatch
            shouldHaveRefinedError (socket "_Nullable" "s->watch = o;") mismatch
            shouldHaveRefinedError (socket "_Nullable" "s->watch = w; s->watch = o;") mismatch
            shouldHaveRefinedError (socket "_Nullable" "s->watch = nullptr; s->watch = o;") mismatch

        it "reports userdata from one instance passed to another's callback" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void handle_float(float *pf);"
                , "void test(struct My_Callback *a, struct My_Callback *b) {"
                , "    int32_t i = 0;"
                , "    float x = 0;"
                , "    a->cb = (callback_cb *)handle_int;"
                , "    a->userdata = &i;"
                , "    b->cb = (callback_cb *)handle_float;"
                , "    b->userdata = &x;"
                , "    a->cb(b->userdata);"
                , "    a->userdata = nullptr;"
                , "    b->userdata = nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "reports a pointer parameter stored in a field of the wrong type" $ do
            pendingWith "a pointer parameter stored in a void * field loses its type"
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi);"
                , "void test(struct My_Callback *a, float *f) {"
                , "    a->cb = (callback_cb *)handle_int;"
                , "    a->userdata = f;"
                , "    a->cb(a->userdata);"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Polymorphic Returns and Chains" $ do
        it "preserves a void* field's type when returning a struct" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "struct Box { void *data; };"
                , "struct Box make_int_box(int32_t *pi) {"
                , "    struct Box b;"
                , "    b.data = pi;"
                , "    return b;"
                , "}"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    struct Box b = make_int_box(&i);"
                , "    int32_t *p = b.data;"
                , "}"
                ]

        it "reports reading a returned struct's void* field as the wrong type" $ do
            -- pendingWith "not working yet"
            shouldHaveRefinedError
                [ "struct Box { void *data; };"
                , "struct Box make_int_box(int32_t *pi) {"
                , "    struct Box b;"
                , "    b.data = pi;"
                , "    return b;"
                , "}"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    struct Box b = make_int_box(&i);"
                , "    float *p = b.data;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver", "WrongObject \"b.data\" \"int32_t\" \"test\" \"float\""]

    describe "Tagged Unions" $ do
        it "reports accessing the wrong union variant in a switch case" $ do
            shouldHaveRefinedError
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t i; float f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "void test(Container *c) {"
                , "  switch (c->tag) {"
                , "    case TAG_I: {"
                , "      c->d.f = 1.0f; // Error: expected int in this branch"
                , "      break;"
                , "    }"
                , "  }"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "checks the same access in every branch it's in" $ do
            shouldHaveRefinedError
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t i; float f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "void test(Container *c) {"
                , "  switch (c->tag) {"
                , "    case TAG_I: {"
                , "      c->d.f = 1.0f;"
                , "      break;"
                , "    }"
                , "    case TAG_F: {"
                , "      c->d.f = 1.0f;"
                , "      break;"
                , "    }"
                , "  }"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "checks the same access in every branch it's in, the right one first" $ do
            shouldHaveRefinedError
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t i; float f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "void test(Container *c) {"
                , "  switch (c->tag) {"
                , "    case TAG_F: {"
                , "      c->d.f = 1.0f;"
                , "      break;"
                , "    }"
                , "    case TAG_I: {"
                , "      c->d.f = 1.0f;"
                , "      break;"
                , "    }"
                , "  }"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "checks a variant getter like a function definition" $ do
            shouldHaveNoRefinedErrors
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t *i; float *f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "int32_t *container_get_i(const Container *c) {"
                , "  return c->tag == TAG_I ? c->d.i : nullptr;"
                , "}"
                ]

        it "reports a variant getter returning the wrong type" $ do
            shouldHaveRefinedError
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t *i; float *f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "float *container_get_i(const Container *c) {"
                , "  return c->tag == TAG_I ? c->d.i : nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "checks a tag getter like a function definition" $ do
            shouldHaveNoRefinedErrors
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t *i; float *f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "Tag container_get_tag(const Container *c) {"
                , "  return c->tag;"
                , "}"
                ]

        describe "setting the tag and the member" $ do
            let code param =
                    [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                    , "typedef union Data { int32_t *_Nullable i; float *_Nullable f; } Data;"
                    , "typedef struct Container { Tag tag; Data d; } Container;"
                    , "void test(Container *_Nonnull c, " <> param <> " *_Nonnull p) {"
                    , "  c->tag = TAG_F;"
                    , "  c->d.f = p;"
                    , "}"
                    ]
            it "reports a value of another type" $
                shouldHaveRefinedError (code "int32_t") ["Refined type mismatch detected in fixpoint solver"]
            it "accepts a value of the member's type" $
                shouldHaveNoRefinedErrors (code "float")

        it "forbids changing a tagged union's tag after initialisation" $ do
            pendingWith "tagged union mutation check not implemented"
            shouldHaveRefinedError
                [ "typedef enum Tag { TAG_I, TAG_F } Tag;"
                , "typedef union Data { int32_t i; float f; } Data;"
                , "typedef struct Container { Tag tag; Data d; } Container;"
                , "void test(Container *c) {"
                , "  c->tag = TAG_F; // Error: variants are immutable after construction"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Regressions" $ do
        it "still checks a function's internal cast on its void* parameter" $ do
            -- pendingWith "fresh variable generation is currently causing incorrect structural links"
            -- Even though calls are isolated, the cast in f() fixes its parameter to int32_t*,
            -- so passing float* must fail.
            shouldHaveRefinedError
                [ "void f(void *p) {"
                , "    int32_t *pi = (int32_t *)p;"
                , "}"
                , "void test() {"
                , "    float f_val = 1.0f;"
                , "    f(&f_val);"
                , "}"
                ]
                ["WrongObject \"&f_val\" \"float\" \"f\" \"int32_t\""]

        it "allows assigning 0 to int64_t" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    int64_t x = 0;"
                , "}"
                ]

        it "isolates unrelated functions that take void*" $ do
            pendingWith "unrelated uses of global templates are not yet isolated"
            shouldHaveNoRefinedErrors
                [ "void f1(void *p1) {"
                , "    int32_t *pi = (int32_t *)p1;"
                , "}"
                , "void f2(void *p2) {"
                , "    float *pf = (float *)p2;"
                , "}"
                ]

        it "checks element size consistency in my_qsort" $ do
            -- Mocking a hardened qsort-like signature.
            shouldHaveRefinedError
                [ "void my_qsort(void *base, uint64_t nmemb, uint64_t size);"
                , "void test(int32_t *pi) {"
                , "    my_qsort(pi, 10, sizeof(float)); // Error: sizeof(float) != sizeof(int32_t)"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "rejects assigning integer 0 to a pointer" $ do
            shouldHaveRefinedError
                [ "void test() {"
                , "    int32_t *pi = 0;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows initialising different pointer types with nullptr" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    int32_t *pi = nullptr;"
                , "    float *pf = nullptr;"
                , "}"
                ]

        it "handles self-referential function pointer typedefs" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "typedef void loop_cb(loop_cb *f);"
                , "void test(loop_cb *f) {"
                , "    return;"
                , "}"
                ]

        it "keeps void* fields separate across nested struct instances" $ do
            -- pendingWith "Refined type mismatch detected in fixpoint solver"
            shouldHaveNoRefinedErrors
                [ "struct Inner {"
                , "    void *p;"
                , "};"
                , "struct Outer {"
                , "    struct Inner inner;"
                , "};"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    float f_val = 1.0f;"
                , "    struct Outer o1;"
                , "    struct Outer o2;"
                , "    o1.inner.p = &i;"
                , "    o2.inner.p = &f_val;"
                , "}"
                ]

        it "rejects casting the same void* field to two incompatible types" $ do
            shouldHaveRefinedError
                [ "struct Inner { void *p; };"
                , "void test(struct Inner i) {"
                , "    int32_t *pi = (int32_t *)i.p;"
                , "    float *pf = (float *)i.p;"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "freezes a void* field's type after its initialising block ends" $ do
            pendingWith "initialisation scope freezing not implemented"
            shouldHaveRefinedError
                [ "struct Box { void *data; };"
                , "void test() {"
                , "    struct Box b;"
                , "    { "
                , "        int32_t i = 0;"
                , "        b.data = &i;"
                , "    }"
                , "    // b.data escaped its initialization block. Its type is now frozen as int32_t*."
                , "    float *pf = (float *)b.data; // Error: frozen as int32_t*"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "keeps a struct's void* field type after passing it to an external function" $ do
            pendingWith "escape rule not implemented yet"
            shouldHaveRefinedError
                [ "struct Inner { void *p; };"
                , "void external_escape(void *i);"
                , "void test() {"
                , "    int32_t val;"
                , "    struct Inner i;"
                , "    i.p = &val; // Refined to int*"
                , "    external_escape(&i); // ESCAPE: link contaminated"
                , "    float *pf = (float *)i.p; // Error: still int* due to Single Structural Truth"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Arrays and size expressions" $ do
        it "allows array elements to hold callbacks with different userdata types" $ do
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void handle_float(float *pf) { return; }"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    float f = 0;"
                , "    struct My_Callback cbs[2];"
                , "    cbs[0].cb = (callback_cb *)handle_int;"
                , "    cbs[0].userdata = &i;"
                , "    cbs[1].cb = (callback_cb *)handle_float;"
                , "    cbs[1].userdata = &f;"
                , "    // Each index should preserve its own structural link"
                , "    cbs[0].cb(cbs[0].userdata);"
                , "    cbs[1].cb(cbs[1].userdata);"
                , "}"
                ]

        it "reports a callback/userdata mismatch inside an array element" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test() {"
                , "    float f = 1.0f;"
                , "    struct My_Callback cbs[1];"
                , "    cbs[0].cb = (callback_cb *)handle_int;"
                , "    cbs[0].userdata = &f;"
                , "    cbs[0].cb(cbs[0].userdata); // Trigger discovery"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows a callback/userdata link inside a nested struct" $ do
            shouldHaveNoRefinedErrors
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "struct Outer { struct My_Callback inner; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void test(struct Outer *o, int32_t *pi) {"
                , "    o->inner.cb = (callback_cb *)handle_int;"
                , "    o->inner.userdata = pi;"
                , "    o->inner.cb(o->inner.userdata);"
                , "}"
                ]

        it "reports error when passing userdata from one existential index to a callback from another (Section 12.B)" $ do
            shouldHaveRefinedError
                [ "typedef void callback_cb(void *userdata);"
                , "struct My_Callback { callback_cb *cb; void *userdata; };"
                , "void handle_int(int32_t *pi) { return; }"
                , "void handle_float(float *pf) { return; }"
                , "void test() {"
                , "    int32_t i = 0;"
                , "    float f = 1.0f;"
                , "    struct My_Callback cbs[2];"
                , "    cbs[0].cb = (callback_cb *)handle_int;"
                , "    cbs[0].userdata = &i;"
                , "    cbs[1].cb = (callback_cb *)handle_float;"
                , "    cbs[1].userdata = &f;"
                , "    // ERROR: cbs[0].userdata (int*) passed to cbs[1].cb (float*)"
                , "    cbs[1].cb(cbs[0].userdata); "
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "allows multiplying sizeof(int32_t) by a constant in an allocation size" $ do
            shouldHaveNoRefinedErrors
                [ "void *my_malloc(uint64_t size);"
                , "void test() {"
                , "    int32_t *p = (int32_t *)my_malloc(2 * sizeof(int32_t));"
                , "}"
                ]

        it "treats 'int' as 'int32_t'" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    int i = 0;"
                , "    int32_t *p = &i;"
                , "}"
                ]

        it "treats 'unsigned int' as 'uint32_t'" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    unsigned int i = 0;"
                , "    uint32_t *p = &i;"
                , "}"
                ]

        it "treats 'long' as 'int64_t'" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    long i = 0;"
                , "    int64_t *p = &i;"
                , "}"
                ]

        it "treats 'unsigned long' as 'uint64_t'" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    unsigned long i = 0;"
                , "    uint64_t *p = &i;"
                , "}"
                ]

    describe "Formal Safety and Invariants" $ do
        it "reports contradiction when non-null pointer is assigned nullptr (Section 12.C.1)" $ do
            shouldHaveRefinedError
                [ "void test() {"
                , "    int32_t * _Nonnull p = nullptr;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "forbids refining physically const globals to mutable (Section 12.C.5)" $ do
            shouldHaveRefinedError
                [ "const int32_t global_val = 10;"
                , "void test() {"
                , "    int32_t *p = (int32_t *)&global_val;"
                , "    *p = 20;"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "forbids refining string literals to mutable (Section 12.C.5)" $ do
            shouldHaveRefinedError
                [ "void test() {"
                , "    char *s = (char *)\"hello\";"
                , "    *s = 'H';"
                , "}"
                ]
                ["Cast between incompatible types"]

        it "preserves a struct's void* field type across qsort" $ do
            pendingWith "whitelist not implemented yet"
            shouldHaveNoRefinedErrors
                [ "typedef int compare_cb(const void *a, const void *b);"
                , "struct Inner { void *p; };"
                , "extern void qsort(void *base, uint64_t nmemb, uint64_t size, compare_cb *compar);"
                , "void test(struct Inner *i) {"
                , "    int32_t val;"
                , "    i->p = &val;"
                , "    qsort(i, 1, sizeof(struct Inner), nullptr);"
                , "    int32_t *pi = (int32_t *)i->p;"
                , "}"
                ]

        it "allows adding a constant to sizeof(int32_t)" $ do
            shouldHaveNoRefinedErrors
                [ "void test() {"
                , "    uint64_t sz = sizeof(int32_t) + 1;"
                , "}"
                ]

    describe "Numeric Coercion" $ do
        it "allows assigning between different integer types" $ do
            shouldHaveNoRefinedErrors
                [ "void test(uint8_t a, uint64_t b) {"
                , "    size_t c = a;"
                , "    uint32_t d = b;"
                , "}"
                ]

        it "allows assigning enum values to integers" $ do
            shouldHaveNoRefinedErrors
                [ "enum Mode { START, STOP };"
                , "void test() {"
                , "    int32_t i = START;"
                , "    uint8_t j = STOP;"
                , "}"
                ]

        it "allows assigning bool to integer types" $ do
            shouldHaveNoRefinedErrors
                [ "void test(bool b) {"
                , "    int32_t i = b ? 1 : 0;"
                , "    uint8_t j = b;"
                , "}"
                ]

        it "allows assigning between typedef'd integer types" $ do
            shouldHaveNoRefinedErrors
                [ "typedef uint32_t My_Int;"
                , "void test(My_Int a) {"
                , "    uint64_t b = a;"
                , "    My_Int c = 10;"
                , "}"
                ]

        it "reports an error when assigning a pointer to an integer" $ do
            shouldHaveRefinedError
                [ "void test(int32_t *p) {"
                , "    int32_t i = p;"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "Cimple Node Coverage" $ do
        it "handles TyStruct in function bodies" $ do
            shouldHaveNoRefinedErrors
                [ "struct My_Struct { int32_t x; };"
                , "void test(void *p) {"
                , "    struct My_Struct *s = (struct My_Struct *)p;"
                , "}"
                ]

        it "handles TyUnion in function bodies" $ do
            shouldHaveNoRefinedErrors
                [ "union My_Union { int32_t x; float f; };"
                , "void test(void *p) {"
                , "    union My_Union *u = (union My_Union *)p;"
                , "}"
                ]

        it "handles TyUserDefined (typedef) in function bodies" $ do
            shouldHaveNoRefinedErrors
                [ "typedef int32_t My_Int;"
                , "void test(void *p) {"
                , "    My_Int *pi = (My_Int *)p;"
                , "}"
                ]

        it "handles global struct typedef" $ do
            shouldHaveNoRefinedErrors
                [ "struct My_Struct { int32_t x; };"
                , "typedef struct My_Struct My_Alias;"
                ]

        it "handles TyNonnull with TyStruct" $ do
            shouldHaveNoRefinedErrors
                [ "struct My_Struct { int32_t x; };"
                , "void test(struct My_Struct *p) {"
                , "    struct My_Struct * _Nonnull s = p;"
                , "}"
                ]

    describe "Reproduction Cases" $ do
        it "terminates when a variable is assigned from itself before use" $ do
            shouldHaveNoRefinedErrors
                [ "void use(const uint8_t *p);"
                , "void f(const uint8_t *packet) {"
                , "    const uint8_t *payload = packet + 1;"
                , "    payload = payload + 1;"
                , "    use(payload);"
                , "}"
                ]

        it "keeps a pointer's type when variables are assigned from each other" $ do
            shouldHaveNoRefinedErrors
                [ "void f(const uint8_t *a, const uint8_t *b, uint8_t *out) {"
                , "    a = b;"
                , "    b = a;"
                , "    *out = *a;"
                , "}"
                ]

        it "terminates when two variables are assigned from each other" $ do
            shouldHaveNoRefinedErrors
                [ "void use(const uint8_t *p);"
                , "void f(const uint8_t *a, const uint8_t *b) {"
                , "    a = b;"
                , "    b = a;"
                , "    use(a);"
                , "}"
                ]

        it "allows packing a boolean and returning 1 (net_pack_bool)" $ do
            shouldHaveNoRefinedErrors
                [ "size_t net_pack_bool(uint8_t *bytes, bool v) {"
                , "    bytes[0] = v ? 1 : 0;"
                , "    return 1;"
                , "}"
                ]

        it "allows returning sizeof(int32_t) as size_t" $ do
            shouldHaveNoRefinedErrors
                [ "size_t test() {"
                , "    return sizeof(int32_t);"
                , "}"
                ]

    describe "Callback parameter calls" $ do
        it "allows calling a callback parameter with matching argument and return types" $ do
            shouldHaveNoRefinedErrors
                [ "typedef int32_t int_ptr_cb(int32_t *_Nonnull p);"
                , "int32_t invoke(int_ptr_cb *_Nonnull cb, int32_t *_Nonnull p) {"
                , "    return cb(p);"
                , "}"
                ]

        it "rejects an argument type mismatch when calling a callback parameter" $ do
            shouldHaveRefinedError
                [ "typedef void int_ptr_cb(int32_t *_Nonnull p);"
                , "void invoke(int_ptr_cb *_Nonnull cb, float *_Nonnull fp) {"
                , "    cb(fp);"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "rejects a return type mismatch when calling a callback parameter" $ do
            shouldHaveRefinedError
                [ "typedef int32_t int_cb(int32_t x);"
                , "void invoke(int_cb *_Nonnull cb) {"
                , "    int32_t *v = cb(1);"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

        it "rejects an argument type mismatch when calling a local function pointer variable" $ do
            shouldHaveRefinedError
                [ "typedef void int_ptr_cb(int32_t *_Nonnull p);"
                , "void invoke(int_ptr_cb *_Nonnull cb, float *_Nonnull fp) {"
                , "    int_ptr_cb *_Nonnull local_fn = cb;"
                , "    local_fn(fp);"
                , "}"
                ]
                ["Refined type mismatch detected in fixpoint solver"]

    describe "solveCollectedWith and diagnostics" $ do
        let runRaw world files = do
                prog <- mustParseFiles files
                let ts = garTypeSystem (runGlobalStructuralAnalysis prog)
                    hicProg = fromCimple prog
                return $ solveCollectedWith world hicProg (collectRefined ts hicProg)

            errLine ei = case E.errLoc ei of
                Just (C.L (C.AlexPn _ line _) _ _) -> Just line
                Nothing                            -> Nothing

        it "populates rrSolved = Left, exact file/line location, constructor, and rendered types on conflict" $ do
            res <- runRaw OpenWorld
                [ ( "a.c"
                  , [ "void use(int32_t *_Nonnull p);"
                    , "void f(void) {"
                    , "    use(nullptr);"
                    , "}"
                    ]
                  )
                ]
            rrSolved res `shouldSatisfy` isLeft
            let isNullMismatch ei = case E.errType ei of
                    E.RefinedNullabilityMismatch -> True
                    _                            -> False
                nullMismatches = filter isNullMismatch (rrErrors res)
            length nullMismatches `shouldBe` 1
            case nullMismatches of
                [ei] -> do
                    E.errContext ei `shouldBe` [E.InFile "a.c"]
                    errLine ei `shouldBe` Just 3
                    let rendered = renderPlain (ppErrorInfo "a.c" ei Nothing)
                    T.unpack rendered `shouldContain` "a.c:3:"
                    T.unpack rendered `shouldContain` "NodeL:"
                    T.unpack rendered `shouldContain` "NodeR:"
                    T.unpack rendered `shouldContain` "Nonnull"
                    T.unpack rendered `shouldContain` "Nullable"
                _ -> expectationFailure "expected exactly one RefinedNullabilityMismatch"

        it "reports RefinedCastMismatch with exact location" $ do
            res <- runRaw OpenWorld
                [ ( "cast.c"
                  , [ "void f(int32_t *p) {"
                    , "    float *fp = (float *)p;"
                    , "}"
                    ]
                  )
                ]
            rrSolved res `shouldSatisfy` isLeft
            let isCastMismatch ei = case E.errType ei of
                    E.RefinedCastMismatch -> True
                    _                     -> False
                castErrs = filter isCastMismatch (rrErrors res)
            length castErrs `shouldBe` 1
            case castErrs of
                [ei] -> do
                    E.errContext ei `shouldBe` [E.InFile "cast.c"]
                    errLine ei `shouldBe` Just 2
                _ -> expectationFailure "expected exactly one RefinedCastMismatch"

        it "uses ClosedExcept world assumption in solveCollectedWith" $ do
            let files =
                    [ ( "closed.c"
                      , [ "uint8_t read_first(const uint8_t *_Nonnull buf, uint32_t len) {"
                        , "    return buf[0];"
                        , "}"
                        , "uint8_t entry(void) {"
                        , "    uint8_t data[4] = {0};"
                        , "    return read_first(data, 4);"
                        , "}"
                        ]
                      )
                    ]
            resOpen <- runRaw OpenWorld files
            resClosed <- runRaw (ClosedExcept (Set.singleton "entry")) files
            -- In OpenWorld, `read_first` could be called externally with len=0,
            -- whereas ClosedExcept ["entry"] knows the only call passes 4 bytes.
            any (\ei -> case E.errType ei of E.IndexOutOfBounds{} -> True; _ -> False) (rrErrors resOpen) `shouldBe` True
            map (\ei -> renderPlain (ppErrorInfo "closed.c" ei Nothing)) (rrErrors resClosed) `shouldBe` []
            rrSolved resClosed `shouldSatisfy` isRight

        it "does not parse hex array indices as 0" $ do
            res <- runRaw OpenWorld
                [ ( "hex.c"
                  , [ "typedef void my_entry_cb(void *u);"
                    , "struct Entry { my_entry_cb *cb; void *u; };"
                    , "void h_int(int32_t *p) { return; }"
                    , "void h_flt(float *p) { return; }"
                    , "void test(void) {"
                    , "    int32_t i = 0; float f = 1.0f;"
                    , "    struct Entry cbs[2];"
                    , "    cbs[0x00].cb = (my_entry_cb *)h_int; cbs[0x00].u = &i;"
                    , "    cbs[0x01].cb = (my_entry_cb *)h_flt; cbs[0x01].u = &f;"
                    , "}"
                    ]
                  )
                ]
            rrSolved res `shouldSatisfy` isRight

        it "accepts const global initialised with sizeof and logical ! on pointer" $ do
            res <- runRaw OpenWorld
                [ ( "ops.c"
                  , [ "static const size_t sz = sizeof(int32_t);"
                    , "bool is_null(int32_t *p) { return !p; }"
                    ]
                  )
                ]
            rrSolved res `shouldSatisfy` isRight

        it "reports independent identical type conflicts across separate functions" $ do
            res <- runRaw OpenWorld
                [ ( "multi.c"
                  , [ "void f1(int32_t *a, float *b) { a = b; }"
                    , "void f2(int32_t *c, float *d) { c = d; }"
                    ]
                  )
                ]
            let typeErrs = map errLine (rrErrors res)
            typeErrs `shouldMatchList` [Just 1, Just 2]

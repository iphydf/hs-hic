{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.LifetimesSpec (spec) where

import           Data.Text                        (Text)
import qualified Data.Text                        as T
import           GHC.Stack                        (HasCallStack)
import           Language.Hic.Core.Errors         (ErrorInfo (..), NullUse (..),
                                                   TypeError (..))
import           Language.Hic.Refined.BufferSize  (analyseBufferSizes)
import           Language.Hic.Refined.Lifetimes   (checkLifetimes)
import           Language.Hic.Refined.Nullability (analyseNullability)
import           Language.Hic.TestUtils           (mustParseNodes)
import           Test.Hspec

-- | The pointers that may point to freed memory where they're used, as
-- "use what".
freedErrors :: HasCallStack => [Text] -> IO [Text]
freedErrors code = do
    nodes <- mustParseNodes code
    let files = [("test.c", nodes)]
        sizes = analyseBufferSizes files
    return [ describe' (errType ei) | ei <- checkLifetimes sizes (analyseNullability sizes files) files ]

describe' :: TypeError p -> Text
describe' (MayBeFreed what use) = useOf use <> " " <> what
  where
    useOf = \case
        Dereferenced   -> "deref"
        Called         -> "call"
        ArgumentOf f i -> f <> "#" <> T.pack (show i)
        StoredIn place -> "store " <> place
        ReturnedFrom f -> "return " <> f
        UsedBy f       -> "use " <> f
describe' (LeftFreed what f) = "left " <> f <> " " <> what
describe' e = T.pack (show e)

shouldReport :: HasCallStack => [Text] -> [Text] -> Expectation
shouldReport code expected = freedErrors code >>= (`shouldMatchList` expected)

spec :: Spec
spec = describe "Lifetimes" $ do
    describe "within a function" $ do
        it "reports a pointer used after it's freed" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p) { free(p); *p = 1; }"
            ] `shouldReport` ["deref p"]

        it "reports freeing it twice" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p) { free(p); free(p); }"
            ] `shouldReport` ["free#1 p"]

        it "reports a copy used after the original is freed" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull p) { int *q = p; free(p); return *q; }"
            ] `shouldReport` ["deref q"]

        it "reports a use after a branch that may have freed it" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull p, int c) { if (c) { free(p); } return *p; }"
            ] `shouldReport` ["deref p"]

        it "accepts a field given a new value after it's freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "int f(Store *_Nonnull s, int *_Nullable other) { free(s->buf); s->buf = other; return s->buf == nullptr ? 0 : *s->buf; }"
            ] `shouldReport` []

        it "takes different fields to point to different objects" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable a; int *_Nullable b; } Store;"
            , "void f(Store *_Nonnull s) { free(s->a); free(s->b); s->a = nullptr; s->b = nullptr; }"
            ] `shouldReport` []

    describe "reallocation" $ do
        let list use =
                [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
                , "typedef struct List { int *_Nullable items; uint32_t n; } List;"
                , "static int grow(List *_Nonnull l) {"
                , "  int *items = (int *)realloc(l->items, (l->n + 1) * sizeof(int));"
                , "  if (items == nullptr) { return -1; }"
                , "  l->items = items;"
                , "  ++l->n;"
                , "  return 0;"
                , "}"
                , "int f(List *_Nonnull l) {"
                , "  if (l->items == nullptr || l->n == 0) { return 0; }"
                , "  int *first = &l->items[0];"
                , "  if (grow(l) != 0) { return -1; }"
                , use
                , "}"
                ]
        it "reports a pointer into an array used after a call may have moved it" $
            list "  return *first;" `shouldReport` ["deref first"]

        it "accepts the array read again after the call" $
            list "  return l->items == nullptr ? 0 : l->items[0];" `shouldReport` []

        it "accepts the array reallocated in a loop and read after it" $
            list "  for (uint32_t i = 0; i < 4; ++i) { if (grow(l) != 0) { return -1; } }\n  return l->items == nullptr ? 0 : l->items[0];" `shouldReport` []

        it "reports a pointer into the array used after a loop that may move it" $
            list "  for (uint32_t i = 0; i < 4; ++i) { if (grow(l) != 0) { return -1; } }\n  return *first;" `shouldReport` ["deref first"]

        it "accepts memory made and freed in a loop" $
            [ "void *_Nullable malloc(size_t n);"
            , "void free(void *_Nullable p);"
            , "int f(void) { int sum = 0; for (int i = 0; i < 4; ++i) { int *q = (int *)malloc(sizeof(int)); if (q == nullptr) { return -1; } *q = i; sum += *q; free(q); } return sum; }"
            ] `shouldReport` []

        it "keeps the old memory where a reallocation through the memory callbacks fails" $
            [ "typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t new_size);"
            , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void *_Nullable mem_brealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t new_size) { void *const new_ptr = mem->funcs->realloc_callback(mem->user_data, ptr, new_size); return new_ptr; }"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size) { const uint32_t bytes = nmemb * size; if (size != 0 && bytes / size != nmemb) { return nullptr; } void *const new_ptr = mem_brealloc(mem, ptr, bytes); return new_ptr; }"
            , "void use(const int *_Nullable p);"
            , "typedef struct Mods { const Memory *_Nonnull mem; int *_Nullable mods; uint16_t num; } Mods;"
            , "void f(Mods *_Nonnull m) { int *tmp = (int *)mem_vrealloc(m->mem, m->mods, m->num, sizeof(int)); if (tmp != nullptr) { m->mods = tmp; } use(m->mods); }"
            ] `shouldReport` []

        it "keeps what a wrapper of the reallocation says, from each way it returns" $
            [ "typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t new_size);"
            , "typedef void memory_dealloc_cb(void *_Nullable self, void *_Nullable ptr);"
            , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; memory_dealloc_cb *_Nonnull dealloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size) { const uint32_t bytes = nmemb * size; if (size != 0 && bytes / size != nmemb) { return nullptr; } void *const new_ptr = mem->funcs->realloc_callback(mem->user_data, ptr, bytes); return new_ptr; }"
            , "void mem_delete(const Memory *_Nonnull mem, void *_Nullable ptr) { mem->funcs->dealloc_callback(mem->user_data, ptr); }"
            , "int g(const Memory *_Nonnull mem, int *_Nullable copy, uint32_t n) { int *list = (int *)mem_vrealloc(mem, copy, n, sizeof(int)); if (list == nullptr) { mem_delete(mem, copy); return -1; } mem_delete(mem, list); return 0; }"
            ] `shouldReport` []

        it "keeps the old memory where the reallocation fails" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "int f(int *_Nonnull p) { int *n = (int *)realloc(p, 8); if (n == nullptr) { return *p; } return *n; }"
            ] `shouldReport` []

    describe "joins" $ do
        it "keeps apart a field moved on one way and not on the other" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct List { int *_Nullable items; uint32_t n; } List;"
            , "int f(List *_Nonnull l, int c) {"
            , "  if (c) { int *items = (int *)realloc(l->items, 8); if (items == nullptr) { return -1; } l->items = items; }"
            , "  return l->items == nullptr ? 0 : l->items[0];"
            , "}"
            ] `shouldReport` []

        it "keeps an element freed and wiped on one way apart from the way that skips it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Peer { int *_Nullable recv; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "void f(Chat *_Nonnull chat) {"
            , "  if (chat->peers == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < chat->num_peers; ++i) {"
            , "    if (!chat->peers[i].pending) { continue; }"
            , "    free(chat->peers[i].recv);"
            , "    chat->peers[i] = (Peer) {0};"
            , "  }"
            , "}"
            ] `shouldReport` []

    describe "what functions make" $ do
        it "takes what a function making memory returns as new, not as what its arguments lead to" $
            [ "void *_Nullable malloc(size_t n);"
            , "void free(void *_Nullable p);"
            , "typedef struct Box { int x; } Box;"
            , "typedef struct Pool { int y; } Pool;"
            , "static Box *_Nullable box_new(Pool *_Nonnull pool) { Box *b = (Box *)malloc(sizeof(Box)); if (b == nullptr) { return nullptr; } b->x = pool->y; return b; }"
            , "int f(Pool *_Nonnull pool) { Box *a = box_new(pool); Box *b = box_new(pool); if (a == nullptr || b == nullptr) { return 0; } free(a); return b->x; }"
            ] `shouldReport` []

    describe "lists and lookups" $ do
        it "accepts freeing a list node by node" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int x; } Node;"
            , "typedef struct Holder { Node *_Nullable first; } Holder;"
            , "void f(Holder *_Nonnull h) { Node *n = h->first; while (n != nullptr) { Node *next = n->next; free(n); n = next; } h->first = nullptr; }"
            ] `shouldReport` []

        it "accepts freeing a list through a copy of the pointer moving on" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; uint8_t *_Nullable data; } Node;"
            , "void wipe(Node *_Nullable p) { while (p != nullptr) { Node *pp = p; p = p->next; free(pp->data); free(pp); } }"
            ] `shouldReport` []

        it "accepts freeing a list through a place moving on" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int x; } Node;"
            , "typedef struct Loop { Node *_Nullable deleted; } Loop;"
            , "void drain(Loop *_Nonnull ev) { while (ev->deleted != nullptr) { Node *next = ev->deleted->next; free(ev->deleted); ev->deleted = next; } }"
            ] `shouldReport` []

        it "reports a node kept from before the list is freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int x; } Node;"
            , "typedef struct Holder { Node *_Nullable first; } Holder;"
            , "int f(Holder *_Nonnull h) { Node *first = h->first; Node *n = h->first; while (n != nullptr) { Node *next = n->next; free(n); n = next; } h->first = nullptr; return first == nullptr ? 0 : first->x; }"
            ] `shouldReport` ["deref first"]

        it "reports the next node freed through another pointer" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int x; } Node;"
            , "void f(Node *_Nonnull n) { Node *next = n->next; free(next); free(n->next); n->next = nullptr; }"
            ] `shouldReport` ["free#1 n->next"]

        it "takes a node out of a list linked both ways before it's freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable prev; struct Node *_Nullable next; int dead; } Node;"
            , "typedef struct List { Node *_Nullable root; } List;"
            , "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->prev = nullptr; if (l->root != nullptr) { l->root->prev = n; } n->next = l->root; l->root = n; return n; }"
            , "static void take(List *_Nonnull l, Node *_Nonnull n)"
            , "{"
            , "    if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; }"
            , "    if (n->next != nullptr) { n->next->prev = n->prev; }"
            , "    free(n);"
            , "}"
            , "void sweep(List *_Nonnull l) { Node *n = l->root; while (n != nullptr) { if (n->dead != 0) { Node *gone = n; n = n->next; take(l, gone); continue; } n = n->next; } }"
            ] `shouldReport` []

        it "keeps the marks on a list linked both ways where a store doesn't keep it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable prev; struct Node *_Nullable next; int dead; } Node;"
            , "typedef struct List { Node *_Nullable root; } List;"
            , "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->prev = nullptr; if (l->root != nullptr) { l->root->prev = n; } n->next = l->root; l->root = n; return n; }"
            , "static void take(List *_Nonnull l, Node *_Nonnull n)"
            , "{"
            , "    if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; }"
            , "    if (n->next != nullptr) { n->next->prev = n->prev; }"
            , "    free(n);"
            , "}"
            , "void cut(List *_Nonnull l) { if (l->root != nullptr) { l->root->next = nullptr; } }"
            , "void sweep(List *_Nonnull l) { Node *n = l->root; while (n != nullptr) { if (n->dead != 0) { Node *gone = n; n = n->next; take(l, gone); continue; } n = n->next; } }"
            ] `shouldReport` ["use take (*l->root->next)->next", "use take l->root->next", "use take l->root->next->next", "left sweep l->root"]

        it "reports a node taken out of a list that a variable still points to" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable prev; struct Node *_Nullable next; int dead; } Node;"
            , "typedef struct List { Node *_Nullable root; } List;"
            , "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->prev = nullptr; if (l->root != nullptr) { l->root->prev = n; } n->next = l->root; l->root = n; return n; }"
            , "static void take(List *_Nonnull l, Node *_Nonnull n)"
            , "{"
            , "    if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; }"
            , "    if (n->next != nullptr) { n->next->prev = n->prev; }"
            , "    free(n);"
            , "}"
            , "int f(List *_Nonnull l) { Node *n = l->root; if (n == nullptr) { return 0; } take(l, n); return n->dead; }"
            ] `shouldReport` ["deref n"]

        it "knows what a lookup returns a pointer into" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int x; } Conn;"
            , "typedef struct Table { Conn *_Nullable conns; uint32_t n; int *_Nullable other; } Table;"
            , "static Conn *_Nullable get(Table *_Nonnull t, uint32_t i) { if (i >= t->n || t->conns == nullptr) { return nullptr; } return &t->conns[i]; }"
            , "static void drop_other(Table *_Nonnull t) { free(t->other); t->other = nullptr; }"
            , "int f(Table *_Nonnull t, uint32_t i) { Conn *c = get(t, i); if (c == nullptr) { return 0; } drop_other(t); return c->x; }"
            ] `shouldReport` []

        it "reports a pointer from a lookup used after what it points into is freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int x; } Conn;"
            , "typedef struct Table { Conn *_Nullable conns; uint32_t n; } Table;"
            , "static Conn *_Nullable get(Table *_Nonnull t, uint32_t i) { if (i >= t->n || t->conns == nullptr) { return nullptr; } return &t->conns[i]; }"
            , "static void drop(Table *_Nonnull t) { free(t->conns); t->conns = nullptr; t->n = 0; }"
            , "int f(Table *_Nonnull t, uint32_t i) { Conn *c = get(t, i); if (c == nullptr) { return 0; } drop(t); return c->x; }"
            ] `shouldReport` ["deref c"]

        it "keeps the element a lookup returns a pointer to" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int *_Nullable buf; } Conn;"
            , "typedef struct Table { Conn *_Nullable conns; uint32_t n; } Table;"
            , "static Conn *_Nullable get(Table *_Nonnull t, uint32_t i) { if (i >= t->n || t->conns == nullptr) { return nullptr; } return &t->conns[i]; }"
            , "int f(Table *_Nonnull t) { Conn *a = get(t, 0); Conn *b = get(t, 1); if (a == nullptr || b == nullptr) { return 0; } int *keep = b->buf; free(a->buf); a->buf = nullptr; return keep == nullptr ? 0 : *keep; }"
            ] `shouldReport` []

        it "takes an element at an index as another once the index changes" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Entry { int *_Nullable data; } Entry;"
            , "typedef struct Table { Entry entries[4]; } Table;"
            , "void f(Table *_Nonnull t) { for (uint32_t i = 0; i < 4; ++i) { free(t->entries[i].data); t->entries[i].data = nullptr; } }"
            ] `shouldReport` []

    describe "what calls hic knows nothing of return" $ do
        it "takes it to be in an object of the type it's returned as" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Loop { int fd; } Loop;"
            , "typedef Loop *_Nullable loop_new_cb(void *_Nullable data, const Log *_Nonnull log);"
            , "void loop_kill(Loop *_Nullable loop);"
            , "void log_kill(Log *_Nullable log);"
            , "void f(loop_new_cb *_Nonnull make, Log *_Nonnull log) { Loop *loop = make(nullptr, log); loop_kill(loop); log_kill(log); }"
            , "void loop_kill(Loop *_Nullable loop) { free(loop); }"
            ] `shouldReport` []

        it "knows the type of memory a function makes" $
            [ "void *_Nullable malloc(size_t n);"
            , "void free(void *_Nullable p);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Loop { int fd; } Loop;"
            , "typedef Loop *_Nullable loop_new_cb(void *_Nullable data, const Log *_Nonnull log);"
            , "static Log *_Nullable log_new(void) { return (Log *)malloc(sizeof(Log)); }"
            , "void f(loop_new_cb *_Nonnull make) { Log *log = log_new(); if (log == nullptr) { return; } Loop *loop = make(nullptr, log); free(loop); free(log); }"
            ] `shouldReport` []

        it "knows the type of a place a function it calls frees" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int x; } Conn;"
            , "typedef struct Bag { int *_Nullable items; } Bag;"
            , "typedef struct Table { Bag bag; Conn *_Nullable conns; } Table;"
            , "Conn *_Nullable lookup(Table *_Nonnull t, uint32_t i);"
            , "static void empty(Bag *_Nonnull bag) { free(bag->items); bag->items = nullptr; }"
            , "int f(Table *_Nonnull t, uint32_t i) { Conn *c = lookup(t, i); if (c == nullptr) { return 0; } empty(&t->bag); return c->x; }"
            ] `shouldReport` []

        it "takes it to be the object it's given where the types allow" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Log { int level; } Log;"
            , "typedef Log *_Nullable pass_cb(Log *_Nonnull log);"
            , "int f(pass_cb *_Nonnull pass, Log *_Nonnull log) { Log *same = pass(log); free(same); return log->level; }"
            ] `shouldReport` ["deref log"]

    describe "what functions free" $ do
        it "knows what a function frees through its parameter" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; int x; } Store;"
            , "static void kill(Store *_Nonnull s) { free(s->buf); free(s); }"
            , "void f(Store *_Nonnull s) { kill(s); s->x = 1; }"
            ] `shouldReport` ["deref s"]

        it "knows the type of an object a function frees as one it's given" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Peer { int x; } Peer;"
            , "typedef struct Chats { int n; } Chats;"
            , "void *_Nullable peer_object(const Chats *_Nonnull c, int i);"
            , "static void peer_kill(Peer *_Nullable peer) { free(peer); }"
            , "int f(Chats *_Nonnull c) { peer_kill(peer_object(c, 0)); return c->n; }"
            ] `shouldReport` []

        it "knows the type of an object a function frees through a void pointer" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Peer { int x; } Peer;"
            , "typedef struct Chats { int n; } Chats;"
            , "void *_Nullable peer_object(const Chats *_Nonnull c, int i);"
            , "static void peer_delete(void *_Nullable object) { Peer *peer = (Peer *)object; if (peer == nullptr) { return; } free(object); }"
            , "int f(Chats *_Nonnull c) { peer_delete(peer_object(c, 0)); return c->n; }"
            ] `shouldReport` []

        it "takes an object freed through a void pointer to be anything given" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Chats { int n; } Chats;"
            , "void *_Nullable peer_object(const Chats *_Nonnull c, int i);"
            , "static void drop(void *_Nullable object) { free(object); }"
            , "int f(Chats *_Nonnull c) { drop(peer_object(c, 0)); return c->n; }"
            ] `shouldReport` ["deref c"]

        it "knows a call through the memory callback frees its argument" $
            [ "typedef void memory_dealloc_cb(void *_Nullable self, void *_Nullable ptr);"
            , "typedef struct Memory_Funcs { memory_dealloc_cb *_Nonnull dealloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void mem_delete(const Memory *_Nonnull mem, void *_Nullable ptr) { mem->funcs->dealloc_callback(mem->user_data, ptr); }"
            , "void f(const Memory *_Nonnull mem, int *_Nonnull p) { mem_delete(mem, p); *p = 1; }"
            ] `shouldReport` ["deref p"]

        it "knows a function frees what it reaches from an array it's given" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Secrets { int k; } Secrets;"
            , "typedef struct Chat { Secrets *_Nullable secrets; } Chat;"
            , "typedef struct Session { Chat *_Nullable chats; uint32_t num_chats; } Session;"
            , "static void free_secrets(Session *_Nonnull c, uint32_t first) { for (uint32_t i = first; i < c->num_chats; ++i) { free(c->chats[i].secrets); } }"
            , "int f(Session *_Nonnull c) { free_secrets(c, 0); int k = c->chats[0].secrets->k; free(c->chats); c->chats = nullptr; return k; }"
            ] `shouldReport` ["deref c->chats[0].secrets"]

    describe "what functions leave" $ do
        it "reports a field left pointing to freed memory" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void drop(Store *_Nonnull s) { free(s->buf); }"
            ] `shouldReport` ["left drop s->buf"]

        it "accepts a field given a new value after it's freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void drop(Store *_Nonnull s) { free(s->buf); s->buf = nullptr; }"
            ] `shouldReport` []

        it "takes a field of a freed object to be gone with it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void kill(Store *_Nonnull s) { free(s->buf); free(s); }"
            ] `shouldReport` []

        it "keeps a reset on one way apart from another way that frees nothing" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Opts { int *_Nullable owned; int x; } Opts;"
            , "void reset(Opts *_Nullable o) { if (o != nullptr) { free(o->owned); const Opts empty = {nullptr}; *o = empty; } }"
            ] `shouldReport` []

        it "takes clearing all of an object as a new value for each place in it" $
            [ "void free(void *_Nullable p);"
            , "void crypto_memzero(void *_Nonnull data, size_t length);"
            , "typedef struct Con { int *_Nullable buf; int status; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void wipe_con(Con *_Nonnull con) { free(con->buf); crypto_memzero(con, sizeof(Con)); }"
            , "void kill_con(Server *_Nonnull s, uint32_t i) { if (i >= s->n || s->cons == nullptr) { return; } wipe_con(&s->cons[i]); }"
            ] `shouldReport` []

        it "doesn't take clearing a part of an object as clearing all of it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nonnull memset(void *_Nonnull s, int c, size_t n);"
            , "typedef struct Con { int status; int *_Nullable buf; } Con;"
            , "void wipe_con(Con *_Nonnull con) { free(con->buf); memset(con, 0, sizeof(int)); }"
            ] `shouldReport` ["left wipe_con con->buf"]

        it "takes a place a call changes as what the call gave it, not as freed" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Peer { int x; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t n; } Chat;"
            , "typedef struct Chats { Chat *_Nullable chats; uint32_t n; } Chats;"
            , "static int grow_chats(Chats *_Nonnull g) { Chat *c = (Chat *)realloc(g->chats, (g->n + 1) * sizeof(Chat)); if (c == nullptr) { return -1; } g->chats = c; ++g->n; return 0; }"
            , "static Chat *_Nullable get(Chats *_Nonnull g, uint32_t i) { if (i >= g->n || g->chats == nullptr) { return nullptr; } return &g->chats[i]; }"
            , "static int add_peer(Chats *_Nonnull g, uint32_t i) { Chat *chat = get(g, i); if (chat == nullptr) { return -1; } Peer *p = (Peer *)realloc(chat->peers, (chat->n + 1) * sizeof(Peer)); if (p == nullptr) { return -1; } chat->peers = p; ++chat->n; return 0; }"
            , "int add(Chats *_Nonnull g, uint32_t i) { if (grow_chats(g) != 0) { return -1; } return add_peer(g, i); }"
            ] `shouldReport` []

        it "reports a pointer freed in an array and read from the array it was reallocated to" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Item { int *_Nullable data; } Item;"
            , "int f(Item *_Nonnull items) {"
            , "    free(items[0].data);"
            , "    Item *bigger = (Item *)realloc(items, 4 * sizeof(Item));"
            , "    if (bigger == nullptr) { return 0; }"
            , "    int *d = bigger[0].data;"
            , "    if (d == nullptr) { return 0; }"
            , "    return *d;"
            , "}"
            ] `shouldReport` ["deref d", "left f items[0].data"]

        it "knows a function returns a copy of an array it reallocates" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Item { int *_Nullable data; } Item;"
            , "static Item *_Nullable grow(Item *_Nonnull items) { return (Item *)realloc(items, 4 * sizeof(Item)); }"
            , "int f(Item *_Nonnull items) {"
            , "    free(items[0].data);"
            , "    Item *bigger = grow(items);"
            , "    if (bigger == nullptr) { return 0; }"
            , "    int *d = bigger[0].data;"
            , "    if (d == nullptr) { return 0; }"
            , "    return *d;"
            , "}"
            ] `shouldReport` ["deref d", "left f items[0].data"]

        it "knows a function gives a place a copy of the array it held" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "void abort(void);"
            , "typedef struct Item { int *_Nullable data; } Item;"
            , "typedef struct Session { Item *_Nonnull items; } Session;"
            , "static void grow(Session *_Nonnull s) {"
            , "    Item *t = (Item *)realloc(s->items, 4 * sizeof(Item));"
            , "    if (t == nullptr) { abort(); }"
            , "    s->items = t;"
            , "}"
            , "int f(Session *_Nonnull s) {"
            , "    free(s->items[0].data);"
            , "    grow(s);"
            , "    int *d = s->items[0].data;"
            , "    if (d == nullptr) { return 0; }"
            , "    return *d;"
            , "}"
            ] `shouldReport` ["deref d", "left f a place in memory a call made"]

        it "takes a local pointer into an object as a place in it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int *_Nullable buf; } Conn;"
            , "typedef struct Table { Conn *_Nullable conns; } Table;"
            , "void drop(Table *_Nonnull t, uint32_t i) { Conn *c = &t->conns[i]; free(c->buf); }"
            ] `shouldReport` ["left drop t->conns[i].buf"]

        it "leaves what a function leaves to its caller" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "static void drop(Store *_Nonnull s) { free(s->buf); }"
            , "void reset(Store *_Nonnull s) { drop(s); s->buf = nullptr; }"
            , "void leave(Store *_Nonnull s) { drop(s); }"
            , "int read(Store *_Nonnull s) { drop(s); int x = *s->buf; s->buf = nullptr; return x; }"
            ] `shouldReport` ["left leave s->buf", "deref s->buf"]

        it "reports what a function leaves in the memory it returns" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable malloc(size_t n);"
            , "typedef struct Box { int *_Nullable buf; } Box;"
            , "static Box *_Nullable make(void) {"
            , "    Box *b = (Box *)malloc(sizeof(Box));"
            , "    if (b == nullptr) { return nullptr; }"
            , "    b->buf = (int *)malloc(sizeof(int));"
            , "    free(b->buf);"
            , "    return b;"
            , "}"
            , "int f(void) { Box *b = make(); if (b == nullptr || b->buf == nullptr) { return 0; } return *b->buf; }"
            ] `shouldReport` ["left make a place in memory a call made"]

        it "reports what a callback leaves" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "typedef void drop_cb(Store *_Nonnull s);"
            , "void set_drop(drop_cb *_Nonnull cb);"
            , "static void drop(Store *_Nonnull s) { free(s->buf); }"
            , "void f(void) { set_drop(drop); }"
            ] `shouldReport` ["left drop s->buf"]

        it "leaves the elements a walk of an array frees" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Secrets { int k; } Secrets;"
            , "typedef struct Chat { Secrets *_Nullable secrets; } Chat;"
            , "typedef struct Session { Chat *_Nullable chats; uint32_t num_chats; } Session;"
            , "void free_secrets(Session *_Nonnull c) { for (uint32_t i = 0; i < c->num_chats; ++i) { free(c->chats[i].secrets); } }"
            , "void kill(Session *_Nonnull c) { for (uint32_t i = 0; i < c->num_chats; ++i) { free(c->chats[i].secrets); } free(c->chats); free(c); }"
            ] `shouldReport` ["left free_secrets c->chats[*].secrets"]

        it "takes fields with the same name in different structs apart" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Events { int *_Nullable events; uint32_t size; } Events;"
            , "typedef struct State { Events *_Nullable events; } State;"
            , "static bool grow(Events *_Nonnull events) { int *more = (int *)realloc(events->events, (events->size + 1) * sizeof(int)); if (more == nullptr) { return false; } events->events = more; ++events->size; return true; }"
            , "static void add(State *_Nonnull state) { if (state->events == nullptr) { return; } if (!grow(state->events)) { return; } }"
            , "void handle(State *_Nonnull state) { add(state); }"
            ] `shouldReport` []

    describe "copies" $ do
        it "reports a field freed through a copy of the pointer" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "int f(Store *_Nonnull s) { Store *t = s; free(t->buf); return *s->buf; }"
            ] `shouldReport` ["deref s->buf", "left f s->buf"]

        it "reports a field freed before a struct is given its value" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void f(Store *_Nonnull a, Store *_Nonnull b) { free(b->buf); *a = *b; b->buf = nullptr; }"
            ] `shouldReport` ["left f a->buf"]

        it "reports a field freed after a struct is given its value" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void f(Store *_Nonnull a, Store *_Nonnull b) { *a = *b; free(b->buf); b->buf = nullptr; }"
            ] `shouldReport` ["left f a->buf"]

        it "accepts both structs given new values after the free" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "void f(Store *_Nonnull a, Store *_Nonnull b) { *a = *b; free(b->buf); b->buf = nullptr; a->buf = nullptr; }"
            ] `shouldReport` []

    describe "what calls use" $ do
        it "reports a field freed before a call that follows it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "static int get(const Store *_Nonnull s) { return s->buf == nullptr ? 0 : *s->buf; }"
            , "int f(Store *_Nonnull s) { free(s->buf); const int r = get(s); s->buf = nullptr; return r; }"
            ] `shouldReport` ["use get s->buf"]

        it "accepts a field given a new value before the call" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "static int get(const Store *_Nonnull s) { return s->buf == nullptr ? 0 : *s->buf; }"
            , "int f(Store *_Nonnull s) { free(s->buf); s->buf = nullptr; return get(s); }"
            ] `shouldReport` []

        it "passes on what a callee uses to its callers" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "static int get(const Store *_Nonnull s) { return s->buf == nullptr ? 0 : *s->buf; }"
            , "static int twice(const Store *_Nonnull s) { return get(s) * 2; }"
            , "int f(Store *_Nonnull s) { free(s->buf); const int r = twice(s); s->buf = nullptr; return r; }"
            ] `shouldReport` ["use twice s->buf"]

        it "reports a global freed before a call that follows it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable buf; } Store;"
            , "static Store g = {nullptr};"
            , "static int get(void) { return g.buf == nullptr ? 0 : *g.buf; }"
            , "int f(void) { free(g.buf); const int r = get(); g.buf = nullptr; return r; }"
            ] `shouldReport` ["use get g.buf"]

        it "reports a node's data freed before a call walks the list" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int *_Nonnull data; } Node;"
            , "static int sum(const Node *_Nullable n) { int t = 0; while (n != nullptr) { t += *n->data; n = n->next; } return t; }"
            , "int f(Node *_Nonnull head, int *_Nonnull other) { if (head->next == nullptr) { return 0; } free(head->next->data); const int r = sum(head); head->next->data = other; return r; }"
            ] `shouldReport` ["use sum head->next->data"]

    describe "what calls give" $ do
        it "takes what a callee gives a place from another" $
            [ "void free(void *_Nullable p);"
            , "void *memset(void *_Nonnull p, int c, size_t n);"
            , "typedef struct Conn { int *_Nullable buf; } Conn;"
            , "static void move(Conn *_Nonnull to, Conn *_Nonnull from) { *to = *from; memset(from, 0, sizeof(Conn)); }"
            , "int f(Conn *_Nonnull a, Conn *_Nonnull b) { free(a->buf); move(a, b); return a->buf == nullptr ? 0 : *a->buf; }"
            ] `shouldReport` []

        it "reports a place a callee may not give a value" $
            [ "void free(void *_Nullable p);"
            , "void *memset(void *_Nonnull p, int c, size_t n);"
            , "typedef struct Conn { int *_Nullable buf; } Conn;"
            , "static void move(Conn *_Nonnull to, Conn *_Nonnull from, bool c) { if (c) { *to = *from; } memset(from, 0, sizeof(Conn)); }"
            , "int f(Conn *_Nonnull a, Conn *_Nonnull b, bool c) { free(a->buf); move(a, b, c); const int r = a->buf == nullptr ? 0 : *a->buf; a->buf = nullptr; return r; }"
            ] `shouldReport` ["deref a->buf"]

        it "reports a pointer the caller knows into what a callee frees" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Store { int *_Nullable a; int *_Nullable b; } Store;"
            , "static void drop_a(Store *_Nonnull s) { free(s->a); s->a = nullptr; }"
            , "int f(Store *_Nonnull s) { s->b = s->a; drop_a(s); const int r = s->b == nullptr ? 0 : *s->b; s->b = nullptr; return r; }"
            ] `shouldReport` ["deref s->b"]

        it "passes on what a callee gives a place to the callers further up" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Chat { int *_Nullable buf; int state; } Chat;"
            , "typedef struct Session { Chat *_Nullable chats; uint32_t num; } Session;"
            , "static bool realloc_chats(Session *_Nonnull c, uint32_t n) { if (n == 0) { free(c->chats); c->chats = nullptr; return true; } Chat *t = (Chat *)realloc(c->chats, n * sizeof(Chat)); if (t == nullptr) { return false; } c->chats = t; return true; }"
            , "static void del(Session *_Nonnull c, Chat *_Nonnull chat) { chat->state = 0; uint32_t i; for (i = c->num; i > 0; --i) { if (c->chats[i - 1].state != 0) { break; } } if (c->num != i) { c->num = i; if (!realloc_chats(c, c->num)) { return; } } }"
            , "void loop(Session *_Nonnull c) { for (uint32_t i = 0; i < c->num; ++i) { Chat *chat = &c->chats[i]; if (chat->state == 2) { del(c, chat); } } }"
            ] `shouldReport` []

        it "knows what a callee gives a place through a pointer to it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Conn { int *_Nullable buf; int status; } Conn;"
            , "typedef struct Conns { Conn *_Nullable connections; uint32_t count; } Conns;"
            , "static int grow(Conn *_Nullable *_Nonnull array, size_t num) { if (num == 0) { free(*array); *array = nullptr; return 0; } Conn *t = (Conn *)realloc(*array, num * sizeof(Conn)); if (t == nullptr) { return -1; } *array = t; return 0; }"
            , "static int create(Conns *_Nonnull c) { int id = -1; if (grow(&c->connections, c->count + 1) == 0) { id = c->count; ++c->count; } return id; }"
            , "static void mark(Conn *_Nonnull x, Conns *_Nonnull c) { if (c->connections != nullptr) { c->connections[0].status = x->status; } }"
            , "int add(Conns *_Nonnull c, Conn *_Nonnull x) { for (int i = 0; i < 4; ++i) { if (create(c) == -1) { continue; } } mark(x, c); return 0; }"
            ] `shouldReport` []

        it "takes a place a callee frees through and sets to null on one way as the callee says" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Conn { int *_Nullable buf; int status; } Conn;"
            , "typedef struct Server { Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "static void free_all(Server *_Nonnull s) { free(s->conns); s->conns = nullptr; s->count = 0; }"
            , "static void del(Server *_Nonnull s, uint32_t i) { if (s->conns == nullptr) { return; } s->conns[i].status = 0; --s->num; if (s->num == 0) { free_all(s); } }"
            , "static void use(Server *_Nonnull s) { if (s->conns != nullptr) { s->conns[0].status = 1; } }"
            , "void run(Server *_Nonnull s) { del(s, 0); use(s); }"
            ] `shouldReport` []

        it "takes an element a callee frees and gives a value as the callee says" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable malloc(size_t n);"
            , "typedef struct Entry { uint8_t *_Nullable data; uint32_t length; uint64_t ping_time; } Entry;"
            , "typedef struct Ping_Array { Entry *_Nonnull entries; uint32_t last_deleted; uint32_t last_added; uint32_t entries_count; } Ping_Array;"
            , "typedef struct Dht { Ping_Array *_Nonnull arr; int x; } Dht;"
            , "static void clear_entry(Ping_Array *_Nonnull array, uint32_t index) { const Entry empty = {nullptr}; free(array->entries[index].data); array->entries[index] = empty; }"
            , "static void clear_old(Ping_Array *_Nonnull array, uint64_t now) { while (array->last_deleted != array->last_added) { const uint32_t index = array->last_deleted % array->entries_count; if (array->entries[index].ping_time > now) { break; } clear_entry(array, index); ++array->last_deleted; } }"
            , "uint64_t ping_array_add(Ping_Array *_Nonnull array, uint64_t now, uint32_t length) {"
            , "clear_old(array, now);"
            , "const uint32_t index = array->last_added % array->entries_count;"
            , "if (array->entries[index].data != nullptr) { array->last_deleted = array->last_added - array->entries_count; clear_entry(array, index); }"
            , "uint8_t *entry_data = (uint8_t *)malloc(length);"
            , "if (entry_data == nullptr) { return 0; }"
            , "array->entries[index].data = entry_data;"
            , "++array->last_added;"
            , "return index + 1;"
            , "}"
            , "static int send_req(Dht *_Nonnull dht) { return ping_array_add(dht->arr, 5, 3) == 0 ? -1 : 0; }"
            , "int bootstrap(Dht *_Nonnull dht) { if (send_req(dht) != 0) { return -1; } return send_req(dht); }"
            ] `shouldReport` []

    -- The C library's free is left undeclared, as the buffer size check
    -- knows it then.
    describe "ways out" $ do
        it "takes only the ways out a call can take" $
            [ "void *memset(void *_Nonnull p, int c, size_t n);"
            , "typedef struct Conn { int *_Nullable watch; uint8_t status; } Conn;"
            , "static void wipe(Conn *_Nonnull con) { if (con->status != 0) { memset(con, 0, sizeof(Conn)); } }"
            , "static void kill(Conn *_Nonnull con) { if (con->status == 0) { return; } free(con->watch); wipe(con); }"
            , "void drop(Conn *_Nonnull con) { kill(con); }"
            ] `shouldReport` []

        it "takes every way out a call may take" $
            [ "void *memset(void *_Nonnull p, int c, size_t n);"
            , "typedef struct Conn { int *_Nullable watch; uint8_t status; } Conn;"
            , "static void wipe(Conn *_Nonnull con) { if (con->status != 0) { memset(con, 0, sizeof(Conn)); } }"
            , "static void kill(Conn *_Nonnull con) { free(con->watch); wipe(con); }"
            , "void drop(Conn *_Nonnull con) { kill(con); }"
            ] `shouldReport` ["left drop con->watch"]

        it "doesn't take a comparison of a number changed before it" $
            [ "void *memset(void *_Nonnull p, int c, size_t n);"
            , "typedef struct Conn { int *_Nullable watch; uint8_t status; } Conn;"
            , "static void wipe(Conn *_Nonnull con) { con->status = 0; if (con->status != 0) { memset(con, 0, sizeof(Conn)); } }"
            , "static void kill(Conn *_Nonnull con) { if (con->status == 0) { return; } free(con->watch); wipe(con); }"
            , "void drop(Conn *_Nonnull con) { kill(con); }"
            ] `shouldReport` ["left drop con->watch"]

        it "takes each way a call may take on its own" $
            [ "typedef struct Watch { int x; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; } Ev;"
            , "static void put_or_free(Ev *_Nonnull ev, Watch *_Nullable w, bool keep) { if (keep) { ev->deleted = w; return; } free(w); }"
            , "void f(Ev *_Nonnull ev, bool keep) { Watch *w = ev->deleted; put_or_free(ev, w, keep); if (ev->deleted != nullptr) { ev->deleted->x = 1; } }"
            ] `shouldReport` ["deref ev->deleted", "left f ev->deleted"]

        it "doesn't take a way out where a pointer it's given is null, if it isn't" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "static const Chat empty_chat = {nullptr};"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "static void clear(Session *_Nullable c, Chat *_Nullable chat) { if (c == nullptr || chat == nullptr) { return; } *chat = empty_chat; }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    for (uint32_t i = 0; i < c->num_chats; ++i) {"
            , "        Chat *chat = &c->chats[i];"
            , "        do_conns(chat);"
            , "        if (chat->flag_exit != 0 && chat->tcp_conn != nullptr) { free(chat->tcp_conn->connection); free(chat->tcp_conn); clear(c, chat); }"
            , "    }"
            , "}"
            ] `shouldReport` []

        it "takes a way out where a pointer it's given is null, if it may be" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "static const Chat empty_chat = {nullptr};"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "static void clear(Session *_Nullable c, Chat *_Nullable chat) { if (c == nullptr || chat == nullptr) { return; } *chat = empty_chat; }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    for (uint32_t i = 0; i < c->num_chats; ++i) {"
            , "        Chat *chat = &c->chats[i];"
            , "        do_conns(chat);"
            , "        if (chat->flag_exit != 0 && chat->tcp_conn != nullptr) { free(chat->tcp_conn->connection); free(chat->tcp_conn); clear(nullptr, chat); }"
            , "    }"
            , "}"
            ] `shouldReport` ["left do_gc c->chats[*].tcp_conn"]

        it "takes the ways a call returns a value on where a branch tests it" $
            [ "typedef struct Box { int *_Nullable data; bool full; } Box;"
            , "static bool put(Box *_Nonnull b, int *_Nonnull d) { if (b->full) { return false; } b->data = d; return true; }"
            , "void f(Box *_Nonnull b, int *_Nonnull d) { if (!put(b, d)) { free(d); } }"
            ] `shouldReport` []

        it "takes each way where the test lets them through" $
            [ "typedef struct Box { int *_Nullable data; bool full; } Box;"
            , "static bool put(Box *_Nonnull b, int *_Nonnull d) { if (b->full) { return false; } b->data = d; return true; }"
            , "void f(Box *_Nonnull b, int *_Nonnull d) { if (put(b, d)) { free(d); } }"
            ] `shouldReport` ["left f b->data"]

        it "keeps the ways of a callee apart while the comparison they took holds" $
            [ "typedef struct Watch { struct Watch *_Nullable next_deleted; bool deleted; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; }"
            , "    free(watch);"
            , "}"
            , "static void kill_con(Server *_Nonnull s, Conn *_Nonnull con)"
            , "{"
            , "    if (con->status == 0) { return; }"
            , "    ev_del(s->ev, con->watch);"
            , "    con->watch = nullptr;"
            , "    con->status = 0;"
            , "}"
            , "static void free_accepted(Server *_Nonnull s)"
            , "{"
            , "    if (s->conns == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->count; ++i) { kill_con(s, &s->conns[i]); }"
            , "    free(s->conns);"
            , "    s->conns = nullptr;"
            , "    s->count = 0;"
            , "}"
            , "static int del_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    if (s->conns[index].status == 0) { return -1; }"
            , "    s->conns[index].watch = nullptr;"
            , "    s->conns[index].status = 0;"
            , "    --s->num;"
            , "    if (s->num == 0) { free_accepted(s); }"
            , "    return 0;"
            , "}"
            , "static int kill_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    Watch *watch = s->conns[index].watch;"
            , "    if (del_accepted(s, index) != 0) { return -1; }"
            , "    ev_del(s->ev, watch);"
            , "    return 0;"
            , "}"
            , "void loop(Server *_Nonnull s)"
            , "{"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        if (s->conns != nullptr && s->conns[i].status != 0) { kill_accepted(s, i); }"
            , "    }"
            , "}"
            ] `shouldReport` ["ev_del#2 watch"]

        it "keeps a number apart from a store into an array of the function's own" $
            [ "typedef struct Watch { struct Watch *_Nullable next_deleted; bool deleted; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; }"
            , "    free(watch);"
            , "}"
            , "static void kill_con(Server *_Nonnull s, Conn *_Nonnull con)"
            , "{"
            , "    if (con->status == 0) { return; }"
            , "    ev_del(s->ev, con->watch);"
            , "    con->watch = nullptr;"
            , "    con->status = 0;"
            , "}"
            , "static void free_accepted(Server *_Nonnull s)"
            , "{"
            , "    if (s->conns == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->count; ++i) { kill_con(s, &s->conns[i]); }"
            , "    free(s->conns);"
            , "    s->conns = nullptr;"
            , "    s->count = 0;"
            , "}"
            , "static int del_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    if (s->conns[index].status == 0) { return -1; }"
            , "    s->conns[index].watch = nullptr;"
            , "    s->conns[index].status = 0;"
            , "    --s->num;"
            , "    if (s->num == 0) { free_accepted(s); }"
            , "    return 0;"
            , "}"
            , "static int kill_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    Watch *watch = s->conns[index].watch;"
            , "    if (del_accepted(s, index) != 0) { return -1; }"
            , "    ev_del(s->ev, watch);"
            , "    return 0;"
            , "}"
            , "void loop(Server *_Nonnull s)"
            , "{"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        uint8_t ping[2];"
            , "        ping[0] = 1;"
            , "        if (s->conns != nullptr && s->conns[i].status != 0) { kill_accepted(s, i); }"
            , "    }"
            , "}"
            ] `shouldReport` ["ev_del#2 watch"]

        it "takes the field each connection keeps of its server's to be the server's" $
            [ "typedef struct Watch { struct Watch *_Nullable next_deleted; bool deleted; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Ev *_Nullable ev; Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; }"
            , "    free(watch);"
            , "}"
            , "Server *_Nullable new_server(Ev *_Nonnull ev)"
            , "{"
            , "    Server *s = (Server *)calloc(1, sizeof(Server));"
            , "    if (s == nullptr) { return nullptr; }"
            , "    s->ev = ev;"
            , "    return s;"
            , "}"
            , "void add_con(Server *_Nonnull s, uint32_t i)"
            , "{"
            , "    if (s->conns == nullptr || i >= s->count) { return; }"
            , "    s->conns[i].ev = s->ev;"
            , "}"
            , "static void kill_con(Server *_Nonnull s, Conn *_Nonnull con)"
            , "{"
            , "    if (con->status == 0 || con->ev == nullptr) { return; }"
            , "    ev_del(con->ev, con->watch);"
            , "    con->watch = nullptr;"
            , "    con->status = 0;"
            , "}"
            , "static void free_accepted(Server *_Nonnull s)"
            , "{"
            , "    if (s->conns == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->count; ++i) { kill_con(s, &s->conns[i]); }"
            , "    free(s->conns);"
            , "    s->conns = nullptr;"
            , "    s->count = 0;"
            , "}"
            , "static int del_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    if (s->conns[index].status == 0) { return -1; }"
            , "    s->conns[index].watch = nullptr;"
            , "    s->conns[index].status = 0;"
            , "    --s->num;"
            , "    if (s->num == 0) { free_accepted(s); }"
            , "    return 0;"
            , "}"
            , "static int kill_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    Watch *watch = s->conns[index].watch;"
            , "    if (del_accepted(s, index) != 0) { return -1; }"
            , "    ev_del(s->ev, watch);"
            , "    return 0;"
            , "}"
            , "void loop(Server *_Nonnull s)"
            , "{"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        if (s->conns != nullptr && s->conns[i].status != 0) { kill_accepted(s, i); }"
            , "    }"
            , "}"
            ] `shouldReport` ["ev_del#2 watch"]

        it "takes a wipe to change the field a constructor keeps" $
            [ "typedef struct Conn { int id; } Conn;"
            , "Conn *_Nullable new_conn(int id)"
            , "{"
            , "    Conn *c = (Conn *)calloc(1, sizeof(Conn));"
            , "    if (c == nullptr) { return nullptr; }"
            , "    c->id = id;"
            , "    return c;"
            , "}"
            , "void f(Conn *_Nonnull c, int *_Nonnull p)"
            , "{"
            , "    if (c->id != 0) { free(p); }"
            , "    memset(c, 0, sizeof(Conn));"
            , "    if (c->id == 0) { *p = 1; }"
            , "}"
            ] `shouldReport` ["deref p"]

        it "takes a variable declared in a loop to be the element it's given, while the index stays" $
            [ "typedef struct Watch { struct Watch *_Nullable next_deleted; bool deleted; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Ev *_Nullable ev; Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; }"
            , "    free(watch);"
            , "}"
            , "Server *_Nullable new_server(Ev *_Nonnull ev)"
            , "{"
            , "    Server *s = (Server *)calloc(1, sizeof(Server));"
            , "    if (s == nullptr) { return nullptr; }"
            , "    s->ev = ev;"
            , "    return s;"
            , "}"
            , "void add_con(Server *_Nonnull s, uint32_t i)"
            , "{"
            , "    if (s->conns == nullptr || i >= s->count) { return; }"
            , "    s->conns[i].ev = s->ev;"
            , "}"
            , "static void kill_con(Server *_Nonnull s, Conn *_Nonnull con)"
            , "{"
            , "    if (con->status == 0 || con->ev == nullptr) { return; }"
            , "    ev_del(con->ev, con->watch);"
            , "    con->watch = nullptr;"
            , "    con->status = 0;"
            , "}"
            , "static void free_accepted(Server *_Nonnull s)"
            , "{"
            , "    if (s->conns == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        Conn *con = &s->conns[i];"
            , "        kill_con(s, con);"
            , "    }"
            , "    free(s->conns);"
            , "    s->conns = nullptr;"
            , "    s->count = 0;"
            , "}"
            , "static int del_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    if (s->conns[index].status == 0) { return -1; }"
            , "    s->conns[index].watch = nullptr;"
            , "    s->conns[index].status = 0;"
            , "    --s->num;"
            , "    if (s->num == 0) { free_accepted(s); }"
            , "    return 0;"
            , "}"
            , "static int kill_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    Watch *watch = s->conns[index].watch;"
            , "    if (del_accepted(s, index) != 0) { return -1; }"
            , "    ev_del(s->ev, watch);"
            , "    return 0;"
            , "}"
            , "void loop(Server *_Nonnull s)"
            , "{"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        if (s->conns != nullptr && s->conns[i].status != 0) { kill_accepted(s, i); }"
            , "    }"
            , "}"
            ] `shouldReport` ["ev_del#2 watch"]

        it "joins the ways of a callee again once the number they compared changes" $
            [ "typedef struct Watch { struct Watch *_Nullable next_deleted; bool deleted; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; }"
            , "    free(watch);"
            , "}"
            , "static void kill_con(Server *_Nonnull s, Conn *_Nonnull con)"
            , "{"
            , "    if (con->status == 0) { return; }"
            , "    ev_del(s->ev, con->watch);"
            , "    con->watch = nullptr;"
            , "    con->status = 0;"
            , "}"
            , "static void free_accepted(Server *_Nonnull s)"
            , "{"
            , "    if (s->conns == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->count; ++i) { kill_con(s, &s->conns[i]); }"
            , "    free(s->conns);"
            , "    s->conns = nullptr;"
            , "    s->count = 0;"
            , "}"
            , "static int del_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    if (s->conns[index].status == 0) { return -1; }"
            , "    s->conns[index].watch = nullptr;"
            , "    s->conns[index].status = 0;"
            , "    --s->num;"
            , "    if (s->num == 0) { free_accepted(s); }"
            , "    return 0;"
            , "}"
            , "static int kill_accepted(Server *_Nonnull s, uint32_t index)"
            , "{"
            , "    if (s->conns == nullptr || index >= s->count) { return -1; }"
            , "    Watch *watch = s->conns[index].watch;"
            , "    if (del_accepted(s, index) != 0) { return -1; }"
            , "    ev_del(s->ev, watch);"
            , "    return 0;"
            , "}"
            , "void loop(Server *_Nonnull s)"
            , "{"
            , "    for (uint32_t i = 0; i < s->count; ++i) {"
            , "        if (s->conns != nullptr && s->conns[i].status != 0) { kill_accepted(s, i); }"
            , "        s->ev->running = !s->ev->running;"
            , "    }"
            , "}"
            ] `shouldReport` ["ev_del#2 watch", "use kill_accepted s->ev->deleted", "left loop s->ev->deleted", "left loop (*s->conns)->next_deleted"]

        it "takes the ways a call returns a value on where a variable keeping the result is tested" $
            [ "typedef struct Box { int *_Nullable data; bool full; } Box;"
            , "static bool put(Box *_Nonnull b, int *_Nonnull d) { if (b->full) { return false; } b->data = d; return true; }"
            , "void f(Box *_Nonnull b, int *_Nonnull d) { const bool ok = put(b, d); if (!ok) { free(d); } }"
            ] `shouldReport` []

        it "takes the comparisons a callee made where it calls the next" $
            [ "typedef struct Item { int *_Nullable data; } Item;"
            , "typedef struct List { Item items[8]; } List;"
            , "static Item *_Nullable get(List *_Nonnull l, int i) { if (i < 0 || i >= 8) { return nullptr; } return &l->items[i]; }"
            , "static int wipe(List *_Nonnull l, int i) { if (i < 0 || i >= 8) { return -1; } l->items[i].data = nullptr; return 0; }"
            , "int kill(List *_Nonnull l, int i) { Item *it = get(l, i); if (it == nullptr) { return -1; } free(it->data); return wipe(l, i); }"
            ] `shouldReport` []

    describe "objects nothing holds" $ do
        it "drops the places of an object a way freed and let go of" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "static const Chat empty_chat = {nullptr};"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    for (uint32_t i = 0; i < c->num_chats; ++i) {"
            , "        Chat *chat = &c->chats[i];"
            , "        do_conns(chat);"
            , "        if (chat->flag_exit != 0 && chat->tcp_conn != nullptr) { free(chat->tcp_conn->connection); free(chat->tcp_conn); *chat = empty_chat; }"
            , "    }"
            , "}"
            ] `shouldReport` []

        it "keeps the places of an object an element an index moved past holds" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    for (uint32_t i = 0; i < c->num_chats; ++i) {"
            , "        Chat *chat = &c->chats[i];"
            , "        do_conns(chat);"
            , "        if (chat->flag_exit != 0 && chat->tcp_conn != nullptr) { free(chat->tcp_conn->connection); free(chat->tcp_conn); }"
            , "    }"
            , "}"
            ] `shouldReport` ["use do_conns c->chats[i].tcp_conn->connection", "left do_gc c->chats[*].tcp_conn"]

        it "drops what an element no longer held once the index moved past it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "Chat *_Nonnull make_chats(void);"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    Chat *chats = make_chats();"
            , "    for (uint32_t i = 0; i < c->num_chats; ++i) {"
            , "        Chat *chat = &chats[i];"
            , "        do_conns(chat);"
            , "        if (chat->flag_exit != 0 && chat->tcp_conn != nullptr) { free(chat->tcp_conn->connection); }"
            , "        chat->tcp_conn = nullptr;"
            , "    }"
            , "}"
            ] `shouldReport` []

        it "keeps the places of an object a caller can name" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int *_Nullable buf; } Node;"
            , "void f(Node *_Nonnull p) { if (p->next != nullptr) { free(p->next->buf); p->next = nullptr; } }"
            ] `shouldReport` ["left f p->next->buf"]

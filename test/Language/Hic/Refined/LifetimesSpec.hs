{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.LifetimesSpec (spec) where

import qualified Data.Set                         as Set
import           Data.Text                        (Text)
import qualified Data.Text                        as T
import           GHC.Stack                        (HasCallStack)
import           Language.Hic.Core.Errors         (ErrorInfo (..), NullUse (..),
                                                   TypeError (..))
import           Language.Hic.Refined.BufferSize  (World (..),
                                                   analyseBufferSizes,
                                                   analyseBufferSizesWith)
import           Language.Hic.Refined.Lifetimes   (checkLifetimes)
import           Language.Hic.Refined.Nullability (analyseNullability)
import           Language.Hic.TestUtils           (mustParseNodes)
import           Test.Hspec

-- | Runs lifetime checking on a single file and returns the formatted error
-- descriptions (for example, @"use what"@ for use-after-free).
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
        Offset         -> "offset"
        Called         -> "call"
        ArgumentOf f i -> f <> "#" <> T.pack (show i)
        StoredIn place -> "store " <> place
        ReturnedFrom f -> "return " <> f
        UsedBy f       -> "use " <> f
describe' (LeftFreed what f) = "left " <> f <> " " <> what
describe' (FreedOnList what _) = "on list " <> what
describe' (BreaksList what _ _) = "breaks " <> what
describe' (BreaksCount what _ _ _ how) = "count " <> T.pack (show how) <> " " <> what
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

        it "reports a pointer into an element freed at an index that may be the same" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Peer { int *_Nullable keys; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "typedef struct Top { Chat *_Nonnull chats; uint32_t n; } Top;"
            , "void f(Top *_Nonnull t, uint32_t i, uint32_t j) {"
            , "  if (i >= t->n || j >= t->n || t->chats[i].peers == nullptr) { return; }"
            , "  Peer *p = t->chats[i].peers;"
            , "  free(t->chats[j].peers);"
            , "  t->chats[j].peers = nullptr;"
            , "  p->pending = true;"
            , "}"
            ] `shouldReport` ["deref p", "left f t->chats[i].peers"]

        it "takes elements at two constant indices to be two elements" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Peer { int *_Nullable keys; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "typedef struct Top { Chat *_Nonnull chats; uint32_t n; } Top;"
            , "void f(Top *_Nonnull t) {"
            , "  if (t->n < 2 || t->chats[0].peers == nullptr) { return; }"
            , "  Peer *p = t->chats[0].peers;"
            , "  free(t->chats[1].peers);"
            , "  t->chats[1].peers = nullptr;"
            , "  p->pending = true;"
            , "}"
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

        it "takes an array a reallocation moved to be the same array" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Peer { int *_Nullable keys; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "void f(Chat *_Nonnull chat) {"
            , "  if (chat->peers == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < chat->num_peers; ++i) {"
            , "    if (!chat->peers[i].pending) { continue; }"
            , "    free(chat->peers[i].keys);"
            , "    chat->peers[i] = (Peer) {0};"
            , "    Peer *tmp = (Peer *)realloc(chat->peers, chat->num_peers * sizeof(Peer));"
            , "    if (tmp != nullptr) { chat->peers = tmp; }"
            , "  }"
            , "}"
            ] `shouldReport` []

        it "takes an array a callee moved to be the same array" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "void use(const int *_Nullable p);"
            , "typedef struct Peer { int *_Nullable keys; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "static void del(Chat *_Nonnull chat, uint32_t k) {"
            , "  free(chat->peers[k].keys);"
            , "  chat->peers[k] = (Peer) {0};"
            , "  Peer *tmp = (Peer *)realloc(chat->peers, chat->num_peers * sizeof(Peer));"
            , "  if (tmp != nullptr) { chat->peers = tmp; }"
            , "}"
            , "static void del_all(Chat *_Nonnull chat) {"
            , "  if (chat->peers == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < chat->num_peers; ++i) { if (chat->peers[i].pending) { del(chat, i); } }"
            , "}"
            , "void f(Chat *_Nonnull chat) {"
            , "  del_all(chat);"
            , "  if (chat->peers == nullptr) { return; }"
            , "  for (uint32_t i = 0; i < chat->num_peers; ++i) { use(chat->peers[i].keys); }"
            , "}"
            ] `shouldReport` []

        it "reports a pointer into an array a callee moved at an index that may be the same" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Peer { int *_Nullable keys; bool pending; } Peer;"
            , "typedef struct Chat { Peer *_Nullable peers; uint32_t num_peers; } Chat;"
            , "typedef struct Top { Chat *_Nonnull chats; uint32_t n; } Top;"
            , "static void grow(Chat *_Nonnull chat) {"
            , "  Peer *tmp = (Peer *)realloc(chat->peers, 8);"
            , "  if (tmp != nullptr) { chat->peers = tmp; }"
            , "}"
            , "void f(Top *_Nonnull t, uint32_t i, uint32_t j) {"
            , "  if (i >= t->n || j >= t->n || t->chats[i].peers == nullptr) { return; }"
            , "  Peer *p = t->chats[i].peers;"
            , "  grow(&t->chats[j]);"
            , "  p->pending = true;"
            , "}"
            ] `shouldReport` ["deref p"]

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

        it "accepts freeing a list through a copy, by a function of the program" $
            [ "typedef struct Node { struct Node *_Nullable next; uint8_t *_Nullable data; } Node;"
            , "static void del(void *_Nullable ptr) { free(ptr); }"
            , "void wipe(Node *_Nullable p) { while (p != nullptr) { Node *pp = p; p = p->next; del(pp->data); del(pp); } }"
            ] `shouldReport` []

        it "reports data freed twice through a copy of the pointer moving on" $
            [ "typedef struct Node { struct Node *_Nullable next; uint8_t *_Nullable data; } Node;"
            , "void wipe(Node *_Nullable p) { while (p != nullptr) { Node *pp = p; p = p->next; free(pp->data); free(pp->data); free(pp); } }"
            ] `shouldReport` ["free#1 pp->data"]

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

        it "takes an object a callee took out of an array to be in none of its elements" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Pk { uint16_t seq; int *_Nullable data; } Pk;"
            , "typedef struct Buf { Pk *_Nullable *_Nonnull queue; uint32_t size; uint16_t bottom; uint16_t top; } Buf;"
            , "void pk_free(Pk *_Nullable pk) { if (pk == nullptr) { return; } free(pk->data); free(pk); }"
            , "Pk *_Nullable buf_read(Buf *_Nonnull q, int *_Nonnull success) { if (q->top == q->bottom) { *success = 0; return nullptr; } const unsigned int num = q->bottom % q->size; if (q->queue[num] != nullptr) { Pk *ret = q->queue[num]; q->queue[num] = nullptr; ++q->bottom; *success = 1; return ret; } *success = 0; return nullptr; }"
            , "int take(Buf *_Nonnull q) { int success; Pk *pk = buf_read(q, &success); if (success == 0) { return -1; } pk_free(pk); return 0; }"
            ] `shouldReport` []

        it "reports the elements of an array where the callee left the object in its element" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Pk { uint16_t seq; int *_Nullable data; } Pk;"
            , "typedef struct Buf { Pk *_Nullable *_Nonnull queue; uint32_t size; uint16_t bottom; uint16_t top; } Buf;"
            , "void pk_free(Pk *_Nullable pk) { if (pk == nullptr) { return; } free(pk->data); free(pk); }"
            , "Pk *_Nullable buf_read(Buf *_Nonnull q, int *_Nonnull success) { if (q->top == q->bottom) { *success = 0; return nullptr; } const unsigned int num = q->bottom % q->size; if (q->queue[num] != nullptr) { Pk *ret = q->queue[num]; ++q->bottom; *success = 1; return ret; } *success = 0; return nullptr; }"
            , "int take(Buf *_Nonnull q) { int success; Pk *pk = buf_read(q, &success); if (success == 0) { return -1; } pk_free(pk); return 0; }"
            ] `shouldReport` ["left take q->queue[*]"]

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
            ] `shouldReport`
                [ "deref n"
                , "deref n"
                , "use take (*l->root->next)->next"
                , "use take l->root->next"
                , "use take l->root->next->next"
                , "take#2 gone"
                , "deref n"
                , "left sweep l->root"
                , "left sweep l->root->next"
                , "left sweep l->root->next->next"
                , "left sweep l->root->prev->next"
                , "left sweep l->root->next->prev->next"
                , "left sweep (*l->root->next)->next"
                ]

        it "keeps the marks on a list linked both ways where a node has its bytes cleared" $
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
            , "void wipe(Node *_Nonnull n) { memset(n, 0, sizeof(Node)); }"
            ] `shouldReport`
                [ "deref n"
                , "deref n"
                , "use take (*l->root->next)->next"
                , "use take l->root->next"
                , "use take l->root->next->next"
                , "take#2 gone"
                , "deref n"
                , "left sweep l->root"
                , "left sweep l->root->next"
                , "left sweep l->root->next->next"
                , "left sweep l->root->prev->next"
                , "left sweep l->root->next->prev->next"
                , "left sweep (*l->root->next)->next"
                ]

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

        it "takes the last node of a queue to have no next" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
            ] `shouldReport` []

        it "takes no queue where a node may be added without becoming the last" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->next = nullptr; if (p != nullptr) { p->next = n; if (n->sent == 3) { return false; } } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
            ] `shouldReport` ["left handle sv->cons[i].last->next", "left handle (*sv->cons)->next"]

        it "takes no queue where the pointer to what holds the last node changes on the way" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull a, Conn *_Nonnull b) { Conn *c = a; Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; c = b; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c, Conn *_Nonnull d) { if (send(c) == -1) { return add(c, d) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i, uint32_t k) { touch(sv); if (sv->cons == nullptr || i >= sv->n || k >= sv->n) { return -1; } return write(&sv->cons[i], &sv->cons[k]); }"
            ] `shouldReport` ["left handle sv->cons[i].last->next", "left handle (*sv->cons)->next"]

        it "takes no queue where what holds the last node is copied" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
            , "void dup(Conn *_Nonnull a, const Conn *_Nonnull b) { *a = *b; }"
            ] `shouldReport` ["left handle sv->cons[i].last->next", "left handle (*sv->cons)->next"]

        it "takes a queue where what holds the last node is only moved" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
            , "void move(Conn *_Nonnull a, Conn *_Nonnull b) { *a = *b; memset(b, 0, sizeof(Conn)); }"
            ] `shouldReport` []

        it "takes nodes freed from the front of a queue to be in none of the queues" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Chat { Conn *_Nullable con; int state; } Chat;"
            , "typedef struct Top { Chat *_Nullable chats; uint32_t n; } Top;"
            , "void touch(Top *_Nonnull t);"
            , "void two(Top *_Nonnull t, uint32_t i, uint32_t j) { touch(t); if (t->chats == nullptr || i >= t->n || j >= t->n) { return; } if (t->chats[i].con != nullptr) { write(t->chats[i].con); } if (t->chats[j].con != nullptr) { write(t->chats[j].con); } }"
            ] `shouldReport` []

        it "takes no queue where a walk doesn't reset the last node" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
            ] `shouldReport` ["left handle sv->cons[i].last->next", "left handle (*sv->cons)->next"]

        it "takes no queue where another field holds a node" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Chat { Conn *_Nullable con; int state; } Chat;"
            , "typedef struct Top { Chat *_Nullable chats; uint32_t n; } Top;"
            , "void touch(Top *_Nonnull t);"
            , "typedef struct Keep { Node *_Nullable kept; } Keep;"
            , "void keep(Keep *_Nonnull k, const Conn *_Nonnull c) { k->kept = c->first; }"
            , "void two(Top *_Nonnull t, uint32_t i, uint32_t j) { touch(t); if (t->chats == nullptr || i >= t->n || j >= t->n) { return; } if (t->chats[i].con != nullptr) { write(t->chats[i].con); } if (t->chats[j].con != nullptr) { write(t->chats[j].con); } }"
            ] `shouldReport` ["left two t->chats[i].con->last->next", "left two (*t->chats)->next", "left two (*t->chats[i].con)->next", "left two t->chats[i].con->first", "left two t->chats[j].con->last->next", "left two (*t->chats)->first", "left two (*t->chats[j].con)->next"]

        it "reports what one element holds, kept in a variable across a call that frees it for every element" $
            [ "typedef struct Con { uint8_t *_Nullable buf; } Con;"
            , "typedef struct Slot { Con *_Nullable con; } Slot;"
            , "typedef struct Tc { Slot *_Nullable slots; uint32_t n; } Tc;"
            , "static void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } free(c->buf); c->buf = nullptr; free(c); }"
            , "static void tc_kill(Tc *_Nonnull t) { for (uint32_t j = 0; j < t->n; ++j) { con_kill(t->slots[j].con); } free(t->slots); free(t); }"
            , "int first(Tc *_Nonnull t) { if (t->n == 0 || t->slots[0].con == nullptr) { return 0; } const uint8_t *keep = t->slots[0].con->buf; tc_kill(t); return keep == nullptr ? 0 : *keep; }"
            , "int any(Tc *_Nonnull t, uint32_t k) { if (k >= t->n || t->slots[k].con == nullptr) { return 0; } const uint8_t *keep = t->slots[k].con->buf; tc_kill(t); return keep == nullptr ? 0 : *keep; }"
            ] `shouldReport` ["deref keep", "deref keep"]

        it "reports a node of a queue kept in a variable across a call that frees it" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "typedef struct Chat { Conn *_Nullable con; int state; } Chat;"
            , "typedef struct Top { Chat *_Nullable chats; uint32_t n; } Top;"
            , "void touch(Top *_Nonnull t);"
            , "int two(Top *_Nonnull t, uint32_t i) { touch(t); if (t->chats == nullptr || i >= t->n || t->chats[i].con == nullptr) { return 0; } const Node *n = t->chats[i].con->first; if (n == nullptr) { return 0; } write(t->chats[i].con); return n->sent; }"
            ] `shouldReport` ["deref n"]

        it "takes a node freed with its flag clear to be on no list with flags" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` []

        it "reports a node of a list with flags freed where its flag isn't known to be clear" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` ["on list watch"]

        it "takes a new node to be on no list with flags" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "Ev_Watch *_Nullable ev_add(Ev *_Nonnull ev, int sock) { Ev_Watch *watch = (Ev_Watch *)calloc(1, sizeof(Ev_Watch)); if (watch == nullptr) { return nullptr; } watch->sock = sock; if (sock < 0) { free(watch); return nullptr; } ++ev->watches_count; return watch; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` []

        it "reports a new node freed after a call that may have put it on the list" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "typedef bool ev_add_cb(void *_Nullable self, Ev_Watch *_Nonnull watch, int sock);"
            , "static bool os_add(void *_Nullable self, Ev_Watch *_Nonnull watch, int sock) { Ev *ev = (Ev *)self; if (ev != nullptr && sock == 7) { ev_del(ev, watch); return false; } return true; }"
            , "typedef struct Ev_Funcs { ev_add_cb *_Nonnull add_callback; } Ev_Funcs;"
            , "static const Ev_Funcs os_funcs = { os_add };"
            , "const Ev_Funcs *_Nonnull os_ev_funcs(void) { return &os_funcs; }"
            , "Ev_Watch *_Nullable ev_add(Ev *_Nonnull ev, const Ev_Funcs *_Nonnull funcs, int sock) { Ev_Watch *watch = (Ev_Watch *)calloc(1, sizeof(Ev_Watch)); if (watch == nullptr) { return nullptr; } watch->sock = sock; if (!funcs->add_callback(ev, watch, sock)) { free(watch); return nullptr; } ++ev->watches_count; return watch; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` ["free#1 watch", "on list watch"]

        it "reports a store that clears the flag of a list with flags" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void ev_reuse(Ev_Watch *_Nonnull watch) { watch->deleted = false; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` ["breaks watch->deleted"]

        it "reports the flag of a list with flags flipped in place" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void ev_flip(Ev_Watch *_Nonnull watch) { watch->deleted ^= true; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` ["breaks watch->deleted"]

        it "reports a store to a link of a list with flags that isn't a push" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void ev_put(Ev *_Nonnull ev, Ev_Watch *_Nonnull w) { ev->deleted = w; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            ] `shouldReport` ["breaks ev->deleted"]

        it "reports a node of a list with flags stored to whole, also with zeros" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            , "static const Ev_Watch empty_watch = {0};"
            , "void ev_reset(Ev_Watch *_Nonnull watch) { *watch = empty_watch; }"
            ] `shouldReport` ["breaks *watch"]

        it "reports a struct with a node of a list with flags in it cleared" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            , "typedef struct Box { int id; Ev_Watch w; } Box;"
            , "void box_wipe(Box *_Nonnull b) { memset(b, 0, sizeof(Box)); }"
            ] `shouldReport` ["breaks b"]

        it "reports the address of a field of a list with flags" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            , "void ev_peek(Ev_Watch *_Nonnull watch, bool *_Nonnull *_Nonnull out) { *out = &watch->deleted; }"
            ] `shouldReport` ["breaks &watch->deleted"]

        it "lets any function set the flag of a list with flags" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "void two(Server *_Nonnull sv, uint32_t i, uint32_t j) { grow(sv); if (sv->cons == nullptr || i >= sv->n || j >= sv->n) { return; } kill_con(&sv->cons[i]); kill_con(&sv->cons[j]); }"
            , "void ev_mark(Ev_Watch *_Nonnull watch) { watch->deleted = true; }"
            ] `shouldReport` []

        it "reports a node of a list with flags used after the call that frees it" $
            [ "typedef struct Ev_Watch Ev_Watch;"
            , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
            , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
            , "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            , "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
            , "typedef struct Con { Ev *_Nonnull ev; Ev_Watch *_Nullable watch; int id; } Con;"
            , "typedef struct Server { Con *_Nullable cons; uint32_t n; } Server;"
            , "static void grow(Server *_Nonnull sv) { Con *cons = (Con *)realloc(sv->cons, (sv->n + 1) * sizeof(Con)); if (cons == nullptr) { return; } sv->cons = cons; ++sv->n; }"
            , "static void kill_con(Con *_Nonnull con) { if (con->watch == nullptr) { return; } ev_del(con->ev, con->watch); con->watch = nullptr; }"
            , "int one(Server *_Nonnull sv, uint32_t i) { grow(sv); if (sv->cons == nullptr || i >= sv->n) { return 0; } Con *con = &sv->cons[i]; if (con->watch == nullptr) { return 0; } ev_del(con->ev, con->watch); return con->watch->sock; }"
            ] `shouldReport` ["deref con->watch", "left one sv->cons[i].watch"]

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

        it "knows a function returns the array it reallocates" $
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

        it "knows a function moves the array a place holds" $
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
            ] `shouldReport` ["deref d", "left f s->items[0].data"]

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
            ] `shouldReport` ["left make (memory from malloc, line 5)->buf"]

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
        it "takes a struct given a global of zeros to hold none of the global's pointers" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "void use(const int *_Nullable p);"
            , "typedef struct Item { int *_Nullable data; } Item;"
            , "static const Item empty_item = {nullptr};"
            , "void f(Item *_Nonnull a, Item *_Nonnull b)"
            , "{"
            , "    *a = empty_item;"
            , "    *b = empty_item;"
            , "    int *t = (int *)realloc(a->data, 8);"
            , "    if (t == nullptr) { return; }"
            , "    a->data = t;"
            , "    use(b->data);"
            , "}"
            ] `shouldReport` []

        it "reports a pointer stored through the address of a global that starts as zeros" $
            [ "void free(void *_Nullable p);"
            , "void use(const int *_Nullable p);"
            , "typedef struct Item { int *_Nullable data; } Item;"
            , "static Item spare = {nullptr};"
            , "static void fill(Item *_Nonnull it, int *_Nullable d) { it->data = d; }"
            , "void f(Item *_Nonnull a, int *_Nonnull d)"
            , "{"
            , "    fill(&spare, d);"
            , "    free(d);"
            , "    *a = spare;"
            , "    use(a->data);"
            , "}"
            ] `shouldReport` ["use#1 a->data", "left f spare.data", "left f a->data"]

        it "reports a pointer a struct got from its initialiser list" $
            [ "void free(void *_Nullable p);"
            , "void use(const int *_Nullable p);"
            , "typedef struct Item { int count; int *_Nullable data; } Item;"
            , "void f(Item *_Nonnull a, int *_Nonnull d)"
            , "{"
            , "    Item other = {1, d};"
            , "    free(d);"
            , "    *a = other;"
            , "    use(a->data);"
            , "}"
            ] `shouldReport` ["use#1 a->data", "left f a->data"]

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

        it "takes a free answered at an element to be answered at an element that may be it" $
            [ "typedef void *_Nullable memory_malloc_cb(void *_Nullable self, uint32_t size);"
            , "typedef void memory_dealloc_cb(void *_Nullable self, void *_Nullable ptr);"
            , "typedef struct Memory_Funcs { memory_malloc_cb *_Nonnull malloc_callback; memory_dealloc_cb *_Nonnull dealloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "static void *_Nullable os_malloc(void *_Nullable self, uint32_t size) { return malloc(size); }"
            , "static void os_dealloc(void *_Nullable self, void *_Nullable ptr) { free(ptr); }"
            , "static const Memory_Funcs os_memory_funcs = { os_malloc, os_dealloc };"
            , "const Memory os_memory_obj = {&os_memory_funcs};"
            , "void *_Nullable mem_alloc(const Memory *_Nonnull mem, uint32_t size) { return mem->funcs->malloc_callback(mem->user_data, size); }"
            , "void mem_delete(const Memory *_Nonnull mem, void *_Nullable ptr) { mem->funcs->dealloc_callback(mem->user_data, ptr); }"
            , "typedef struct TCP_Priority_List TCP_Priority_List;"
            , "struct TCP_Priority_List { TCP_Priority_List *_Nullable next; uint16_t size; uint16_t sent; uint8_t *_Nonnull data; };"
            , "typedef struct TCP_Connection { const Memory *_Nonnull mem; uint16_t last_packet_length; TCP_Priority_List *_Nullable priority_queue_start; TCP_Priority_List *_Nullable priority_queue_end; uint32_t priority_queue_length; } TCP_Connection;"
            , "static int send_pending_data_nonpriority(TCP_Connection *_Nonnull con) { if (con->last_packet_length == 0) { return 0; } return -1; }"
            , "int send_pending_data(TCP_Connection *_Nonnull con) { if (send_pending_data_nonpriority(con) == -1) { return -1; } TCP_Priority_List *p = con->priority_queue_start; while (p != nullptr) { TCP_Priority_List *pp = p; p = p->next; mem_delete(con->mem, pp->data); mem_delete(con->mem, pp); --con->priority_queue_length; } con->priority_queue_start = p; if (p == nullptr) { con->priority_queue_end = nullptr; return 0; } return -1; }"
            , "static bool add_priority(TCP_Connection *_Nonnull con, uint16_t size) { TCP_Priority_List *p = con->priority_queue_end; TCP_Priority_List *new_list = (TCP_Priority_List *)malloc(sizeof(TCP_Priority_List)); if (new_list == nullptr) { return false; } uint8_t *data = (uint8_t *)mem_alloc(con->mem, size); if (data == nullptr) { mem_delete(con->mem, new_list); return false; } new_list->data = data; new_list->next = nullptr; if (p != nullptr) { p->next = new_list; } else { con->priority_queue_start = new_list; } con->priority_queue_end = new_list; ++con->priority_queue_length; return true; }"
            , "int write_packet(TCP_Connection *_Nonnull con, uint16_t length, bool priority) { if (send_pending_data(con) == -1) { if (priority) { if (con->priority_queue_length >= 1024) { return 0; } } else { return 0; } } if (priority) { return add_priority(con, length) ? 1 : 0; } return 1; }"
            , "typedef struct Sec { TCP_Connection con; int status; } Sec;"
            , "typedef struct Server { Sec *_Nullable acc; uint32_t count; } Server;"
            , "static int notify(Server *_Nonnull s, uint32_t other) { if (other >= s->count || s->acc == nullptr) { return -1; } return write_packet(&s->acc[other].con, 4, true); }"
            , "int handle(Server *_Nonnull s, uint32_t con_id, uint32_t other) { if (con_id >= s->count || s->acc == nullptr) { return -1; } Sec *con = &s->acc[con_id]; write_packet(&con->con, 4, true); return notify(s, other); }"
            ] `shouldReport` []

        it "answers for frees in memory a call in a loop gave the turn before" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "typedef struct Item { Conn *_Nullable connection; } Item;"
            , "typedef struct Holder { Item *_Nullable items; uint32_t count; } Holder;"
            , "static void grow(Holder *_Nonnull h) { Item *items = (Item *)calloc(h->count + 1, sizeof(Item)); if (items == nullptr) { return; } if (h->items != nullptr) { memcpy(items, h->items, h->count * sizeof(Item)); } free(h->items); h->items = items; ++h->count; }"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
            , "static void drop(Holder *_Nonnull h, uint32_t k) { if (k >= h->count || h->items == nullptr) { return; } if (h->items[k].connection == nullptr) { return; } write(h->items[k].connection); }"
            , "static void step(Holder *_Nonnull h, uint32_t k) { if (k >= h->count) { grow(h); return; } drop(h, k); }"
            , "void loop(Holder *_Nonnull h) { for (uint32_t i = 0; i < 4; ++i) { step(h, i * 7); } }"
            ] `shouldReport` []

    -- Standard C `free` is left undeclared so the buffer size analysis
    -- recognizes it as a known library function.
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
            [ "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { ev->deleted = watch; return; }"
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
            [ "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { ev->deleted = watch; return; }"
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
            [ "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Ev *_Nullable ev; Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { ev->deleted = watch; return; }"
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

        it "reports a pointer read through one path where the object is freed through another path to it" $
            [ "typedef struct DHT { int *_Nullable friends; uint32_t num; } DHT;"
            , "typedef struct Onion { DHT *_Nonnull dht; } Onion;"
            , "typedef struct Mess { DHT *_Nullable dht; Onion *_Nullable onion; } Mess;"
            , "Onion *_Nullable new_onion(DHT *_Nonnull dht) { Onion *onion = (Onion *)calloc(1, sizeof(Onion)); if (onion == nullptr) { return nullptr; } onion->dht = dht; return onion; }"
            , "Mess *_Nullable new_mess(DHT *_Nonnull dht, DHT *_Nonnull dht2) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } m->dht = dht; m->onion = new_onion(m->dht); return m; }"
            , "static void shrink(DHT *_Nonnull dht) { int *temp = (int *)realloc(dht->friends, dht->num * sizeof(int)); if (temp != nullptr) { dht->friends = temp; } }"
            , "int first(Mess *_Nonnull m) { if (m->onion == nullptr || m->dht == nullptr) { return 0; } int *p = m->dht->friends; if (p == nullptr) { return 0; } shrink(m->onion->dht); return p[0]; }"
            ] `shouldReport` ["deref p"]

        it "takes a field stored twice while its object is made for two objects" $
            [ "typedef struct DHT { int *_Nullable friends; uint32_t num; } DHT;"
            , "typedef struct Onion { DHT *_Nonnull dht; } Onion;"
            , "typedef struct Mess { DHT *_Nullable dht; Onion *_Nullable onion; } Mess;"
            , "Onion *_Nullable new_onion(DHT *_Nonnull dht) { Onion *onion = (Onion *)calloc(1, sizeof(Onion)); if (onion == nullptr) { return nullptr; } onion->dht = dht; return onion; }"
            , "Mess *_Nullable new_mess(DHT *_Nonnull dht, DHT *_Nonnull dht2) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } m->dht = dht; m->onion = new_onion(m->dht); m->dht = dht2; return m; }"
            , "static void shrink(DHT *_Nonnull dht) { int *temp = (int *)realloc(dht->friends, dht->num * sizeof(int)); if (temp != nullptr) { dht->friends = temp; } }"
            , "int first(Mess *_Nonnull m) { if (m->onion == nullptr || m->dht == nullptr) { return 0; } int *p = m->dht->friends; if (p == nullptr) { return 0; } shrink(m->onion->dht); return p[0]; }"
            ] `shouldReport` []

        it "takes two fields of a new object for one object where every call of the constructor gives it one" $
            [ "typedef struct DHT { int *_Nullable friends; uint32_t num; } DHT;"
            , "typedef struct Onion { DHT *_Nonnull dht; } Onion;"
            , "typedef struct Conns { DHT *_Nonnull dht; Onion *_Nonnull onion; } Conns;"
            , "typedef struct Mess { DHT *_Nullable dht; Onion *_Nullable onion; Conns *_Nullable conns; } Mess;"
            , "Onion *_Nullable new_onion(DHT *_Nonnull dht) { Onion *onion = (Onion *)calloc(1, sizeof(Onion)); if (onion == nullptr) { return nullptr; } onion->dht = dht; return onion; }"
            , "Conns *_Nullable new_conns(Onion *_Nonnull onion, DHT *_Nonnull dht) { Conns *temp = (Conns *)calloc(1, sizeof(Conns)); if (temp == nullptr) { return nullptr; } temp->dht = dht; temp->onion = onion; return temp; }"
            , "Mess *_Nullable new_mess(DHT *_Nonnull dht) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } m->dht = dht; Onion *onion = new_onion(m->dht); Conns *conns = nullptr; if (onion != nullptr) { conns = new_conns(onion, m->dht); } m->onion = onion; m->conns = conns; return m; }"
            , "static void shrink(DHT *_Nonnull dht) { int *temp = (int *)realloc(dht->friends, dht->num * sizeof(int)); if (temp != nullptr) { dht->friends = temp; } }"
            , "int first(Conns *_Nonnull c) { int *p = c->dht->friends; if (p == nullptr) { return 0; } shrink(c->onion->dht); return p[0]; }"
            ] `shouldReport` ["deref p"]

        it "takes two fields of a new object for two objects where a call of the constructor gives it two" $
            [ "typedef struct DHT { int *_Nullable friends; uint32_t num; } DHT;"
            , "typedef struct Onion { DHT *_Nonnull dht; } Onion;"
            , "typedef struct Conns { DHT *_Nonnull dht; Onion *_Nonnull onion; } Conns;"
            , "typedef struct Mess { DHT *_Nullable dht; Onion *_Nullable onion; Conns *_Nullable conns; } Mess;"
            , "Onion *_Nullable new_onion(DHT *_Nonnull dht) { Onion *onion = (Onion *)calloc(1, sizeof(Onion)); if (onion == nullptr) { return nullptr; } onion->dht = dht; return onion; }"
            , "Conns *_Nullable new_conns(Onion *_Nonnull onion, DHT *_Nonnull dht) { Conns *temp = (Conns *)calloc(1, sizeof(Conns)); if (temp == nullptr) { return nullptr; } temp->dht = dht; temp->onion = onion; return temp; }"
            , "Mess *_Nullable new_mess(DHT *_Nonnull dht, DHT *_Nonnull dht2) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } m->dht = dht; Onion *onion = new_onion(m->dht); Conns *conns = nullptr; if (onion != nullptr) { conns = new_conns(onion, dht2); } m->onion = onion; m->conns = conns; return m; }"
            , "static void shrink(DHT *_Nonnull dht) { int *temp = (int *)realloc(dht->friends, dht->num * sizeof(int)); if (temp != nullptr) { dht->friends = temp; } }"
            , "int first(Conns *_Nonnull c) { int *p = c->dht->friends; if (p == nullptr) { return 0; } shrink(c->onion->dht); return p[0]; }"
            ] `shouldReport` []

        it "takes the branch of an #ifdef on a macro the file defines before it" $
            [ "#define CHECK_ANNOUNCE_NODE"
            , "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct DHT { Net *_Nonnull net; int *_Nullable keys; } DHT;"
            , "static int on_search(void *_Nullable object) { return 0; }"
            , "void kill_dht(DHT *_Nullable dht)"
            , "{"
            , "    if (dht == nullptr) {"
            , "        return;"
            , "    }"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, nullptr, nullptr);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    free(dht->keys);"
            , "    free(dht);"
            , "}"
            , "DHT *_Nullable new_dht(Net *_Nonnull net)"
            , "{"
            , "    DHT *dht = (DHT *)calloc(1, sizeof(DHT));"
            , "    if (dht == nullptr) {"
            , "        return nullptr;"
            , "    }"
            , "    dht->net = net;"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, &on_search, dht);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    int *keys = (int *)calloc(4, sizeof(int));"
            , "    if (keys == nullptr) {"
            , "        kill_dht(dht);"
            , "        return nullptr;"
            , "    }"
            , "    dht->keys = keys;"
            , "    return dht;"
            , "}"
            ] `shouldReport` []

        it "leaves out the code under #if 0" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p)"
            , "{"
            , "    free(p);"
            , "#if 0"
            , "    *p = 1;"
            , "#endif /* 0 */"
            , "}"
            ] `shouldReport` []

        it "keeps the code under #if 1" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p)"
            , "{"
            , "    free(p);"
            , "#if 1"
            , "    *p = 1;"
            , "#endif /* 1 */"
            , "}"
            ] `shouldReport` ["deref p"]

        it "keeps the code under the #else of #if 0" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p)"
            , "{"
            , "    free(p);"
            , "#if 0"
            , "    free(p);"
            , "#else"
            , "    *p = 1;"
            , "#endif /* 0 */"
            , "}"
            ] `shouldReport` ["deref p"]

        it "takes an #ifdef on a macro nothing defines either way" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct DHT { Net *_Nonnull net; int *_Nullable keys; } DHT;"
            , "static int on_search(void *_Nullable object) { return 0; }"
            , "void kill_dht(DHT *_Nullable dht)"
            , "{"
            , "    if (dht == nullptr) {"
            , "        return;"
            , "    }"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, nullptr, nullptr);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    free(dht->keys);"
            , "    free(dht);"
            , "}"
            , "DHT *_Nullable new_dht(Net *_Nonnull net)"
            , "{"
            , "    DHT *dht = (DHT *)calloc(1, sizeof(DHT));"
            , "    if (dht == nullptr) {"
            , "        return nullptr;"
            , "    }"
            , "    dht->net = net;"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, &on_search, dht);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    int *keys = (int *)calloc(4, sizeof(int));"
            , "    if (keys == nullptr) {"
            , "        kill_dht(dht);"
            , "        return nullptr;"
            , "    }"
            , "    dht->keys = keys;"
            , "    return dht;"
            , "}"
            ] `shouldReport` ["left new_dht net->handlers[2].object"]

        it "takes an #ifdef on a macro only defined after it either way" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct DHT { Net *_Nonnull net; int *_Nullable keys; } DHT;"
            , "static int on_search(void *_Nullable object) { return 0; }"
            , "void kill_dht(DHT *_Nullable dht)"
            , "{"
            , "    if (dht == nullptr) {"
            , "        return;"
            , "    }"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, nullptr, nullptr);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    free(dht->keys);"
            , "    free(dht);"
            , "}"
            , "DHT *_Nullable new_dht(Net *_Nonnull net)"
            , "{"
            , "    DHT *dht = (DHT *)calloc(1, sizeof(DHT));"
            , "    if (dht == nullptr) {"
            , "        return nullptr;"
            , "    }"
            , "    dht->net = net;"
            , "#ifdef CHECK_ANNOUNCE_NODE"
            , "    net_register(dht->net, 2, &on_search, dht);"
            , "#endif /* CHECK_ANNOUNCE_NODE */"
            , "    int *keys = (int *)calloc(4, sizeof(int));"
            , "    if (keys == nullptr) {"
            , "        kill_dht(dht);"
            , "        return nullptr;"
            , "    }"
            , "    dht->keys = keys;"
            , "    return dht;"
            , "}"
            , "#define CHECK_ANNOUNCE_NODE"
            ] `shouldReport` ["left new_dht net->handlers[2].object"]

        it "rules out the way a constructor registers its object on where it returned null" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct Ping { Net *_Nonnull net; int x; } Ping;"
            , "typedef struct DHT { Net *_Nonnull net; Ping *_Nullable ping; } DHT;"
            , "static int on_ping(void *_Nullable object) { return 0; }"
            , "Ping *_Nullable ping_new(DHT *_Nonnull dht, Net *_Nonnull net) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; net_register(ping->net, 1, &on_ping, dht); return ping; }"
            , "DHT *_Nullable new_dht(Net *_Nonnull net) { DHT *dht = (DHT *)calloc(1, sizeof(DHT)); if (dht == nullptr) { return nullptr; } dht->net = net; Ping *temp_ping = ping_new(dht, net); if (temp_ping == nullptr) { free(dht); return nullptr; } dht->ping = temp_ping; return dht; }"
            ] `shouldReport` []

        it "reports an object registered before the constructor may return null" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct Ping { Net *_Nonnull net; int x; } Ping;"
            , "typedef struct DHT { Net *_Nonnull net; Ping *_Nullable ping; } DHT;"
            , "static int on_ping(void *_Nullable object) { return 0; }"
            , "Ping *_Nullable ping_new(DHT *_Nonnull dht, Net *_Nonnull net) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); net_register(net, 1, &on_ping, dht); if (ping == nullptr) { return nullptr; } ping->net = net; return ping; }"
            , "DHT *_Nullable new_dht(Net *_Nonnull net) { DHT *dht = (DHT *)calloc(1, sizeof(DHT)); if (dht == nullptr) { return nullptr; } dht->net = net; Ping *temp_ping = ping_new(dht, net); if (temp_ping == nullptr) { free(dht); return nullptr; } dht->ping = temp_ping; return dht; }"
            ] `shouldReport` ["left new_dht net->handlers[1].object"]

        it "takes a new object to hold what its constructor was given for the fields it keeps" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct Ping { Net *_Nonnull net; int x; } Ping;"
            , "typedef struct DHT { Net *_Nonnull net; Ping *_Nullable ping; int *_Nullable keys; } DHT;"
            , "static int on_ping(void *_Nullable object) { return 0; }"
            , "static int on_search(void *_Nullable object) { return 0; }"
            , "Ping *_Nullable ping_new(DHT *_Nonnull dht, Net *_Nonnull net) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; net_register(ping->net, 1, &on_ping, dht); return ping; }"
            , "void ping_kill(Ping *_Nullable ping) { if (ping == nullptr) { return; } net_register(ping->net, 1, nullptr, nullptr); free(ping); }"
            , "void kill_dht(DHT *_Nullable dht) { if (dht == nullptr) { return; } ping_kill(dht->ping); free(dht->keys); free(dht); }"
            , "DHT *_Nullable new_dht(Net *_Nonnull net) { DHT *dht = (DHT *)calloc(1, sizeof(DHT)); if (dht == nullptr) { return nullptr; } dht->net = net; Ping *temp_ping = ping_new(dht, net); if (temp_ping == nullptr) { kill_dht(dht); return nullptr; } dht->ping = temp_ping; ping_kill(dht->ping); free(dht); return nullptr; }"
            ] `shouldReport` []

        it "reports an object left registered where its constructor keeps another object" $
            [ "typedef int handler_cb(void *_Nullable object);"
            , "typedef struct Handler { handler_cb *_Nullable function; void *_Nullable object; } Handler;"
            , "typedef struct Net { Handler handlers[8]; } Net;"
            , "void net_register(Net *_Nonnull net, uint8_t byte, handler_cb *_Nullable cb, void *_Nullable object) { if (byte >= 8) { return; } net->handlers[byte].function = cb; net->handlers[byte].object = object; }"
            , "typedef struct Ping { Net *_Nonnull net; int x; } Ping;"
            , "typedef struct DHT { Net *_Nonnull net; Ping *_Nullable ping; int *_Nullable keys; } DHT;"
            , "static int on_ping(void *_Nullable object) { return 0; }"
            , "static int on_search(void *_Nullable object) { return 0; }"
            , "Ping *_Nullable ping_new(DHT *_Nonnull dht, Net *_Nonnull net, Net *_Nonnull other) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = other; net_register(net, 1, &on_ping, dht); return ping; }"
            , "void ping_kill(Ping *_Nullable ping) { if (ping == nullptr) { return; } net_register(ping->net, 1, nullptr, nullptr); free(ping); }"
            , "void kill_dht(DHT *_Nullable dht) { if (dht == nullptr) { return; } ping_kill(dht->ping); free(dht->keys); free(dht); }"
            , "DHT *_Nullable new_dht(Net *_Nonnull net, Net *_Nonnull other) { DHT *dht = (DHT *)calloc(1, sizeof(DHT)); if (dht == nullptr) { return nullptr; } dht->net = net; Ping *temp_ping = ping_new(dht, net, other); if (temp_ping == nullptr) { kill_dht(dht); return nullptr; } dht->ping = temp_ping; int *keys = (int *)calloc(4, sizeof(int)); if (keys == nullptr) { kill_dht(dht); return nullptr; } dht->keys = keys; return dht; }"
            ] `shouldReport` ["left new_dht net->handlers[1].object"]

        it "takes a number a call returns to hold no pointer" $
            [ "typedef struct Info { uint32_t version; uint16_t checksum; uint16_t length; uint8_t topic[16]; } Info;"
            , "typedef struct Chat { Info info; int *_Nullable peers; uint32_t num; } Chat;"
            , "uint16_t info_sum(const Info *_Nonnull info);"
            , "void set_topic(Chat *_Nonnull chat) { chat->info.checksum = info_sum(&chat->info); free(chat->peers); chat->peers = nullptr; chat->num = 0; }"
            ] `shouldReport` []

        it "takes a place behind a pointer that was null from the start to have what the other way gave it" $
            [ "typedef int recv_cb(void *_Nullable object);"
            , "typedef struct Onion { recv_cb *_Nullable callback; void *_Nullable callback_object; } Onion;"
            , "void set_callback(Onion *_Nonnull onion, recv_cb *_Nullable function, void *_Nullable object) { onion->callback = function; onion->callback_object = object; }"
            , "typedef struct Server { Onion *_Nullable onion; int *_Nullable socks; } Server;"
            , "static int on_recv(void *_Nullable object) { return 0; }"
            , "void kill_server(Server *_Nullable s) { if (s == nullptr) { return; } if (s->onion != nullptr) { set_callback(s->onion, nullptr, nullptr); } free(s->socks); free(s); }"
            , "Server *_Nullable new_server(Onion *_Nullable onion) { Server *temp = (Server *)calloc(1, sizeof(Server)); if (temp == nullptr) { return nullptr; } if (onion != nullptr) { temp->onion = onion; set_callback(onion, &on_recv, temp); } int *socks = (int *)calloc(4, sizeof(int)); if (socks == nullptr) { kill_server(temp); return nullptr; } temp->socks = socks; return temp; }"
            ] `shouldReport` []

        it "reports the place where the pointer was set to null before it's tested" $
            [ "typedef int recv_cb(void *_Nullable object);"
            , "typedef struct Onion { recv_cb *_Nullable callback; void *_Nullable callback_object; } Onion;"
            , "void set_callback(Onion *_Nonnull onion, recv_cb *_Nullable function, void *_Nullable object) { onion->callback = function; onion->callback_object = object; }"
            , "typedef struct Server { Onion *_Nullable onion; int *_Nullable socks; } Server;"
            , "static int on_recv(void *_Nullable object) { return 0; }"
            , "void kill_server(Server *_Nullable s) { if (s == nullptr) { return; } s->onion = nullptr; if (s->onion != nullptr) { set_callback(s->onion, nullptr, nullptr); } free(s->socks); free(s); }"
            , "Server *_Nullable new_server(Onion *_Nullable onion) { Server *temp = (Server *)calloc(1, sizeof(Server)); if (temp == nullptr) { return nullptr; } if (onion != nullptr) { temp->onion = onion; set_callback(onion, &on_recv, temp); } int *socks = (int *)calloc(4, sizeof(int)); if (socks == nullptr) { kill_server(temp); return nullptr; } temp->socks = socks; return temp; }"
            ] `shouldReport` ["left new_server onion->callback_object"]

        it "reports the place where the pointer tested was never set" $
            [ "typedef int recv_cb(void *_Nullable object);"
            , "typedef struct Onion { recv_cb *_Nullable callback; void *_Nullable callback_object; } Onion;"
            , "void set_callback(Onion *_Nonnull onion, recv_cb *_Nullable function, void *_Nullable object) { onion->callback = function; onion->callback_object = object; }"
            , "typedef struct Server { Onion *_Nullable onion; int *_Nullable socks; } Server;"
            , "static int on_recv(void *_Nullable object) { return 0; }"
            , "void kill_server(Server *_Nullable s) { if (s == nullptr) { return; } if (s->onion != nullptr) { set_callback(s->onion, nullptr, nullptr); } free(s->socks); free(s); }"
            , "Server *_Nullable new_server(Onion *_Nullable onion) { Server *temp = (Server *)calloc(1, sizeof(Server)); if (temp == nullptr) { return nullptr; } if (onion != nullptr) { set_callback(onion, &on_recv, temp); } int *socks = (int *)calloc(4, sizeof(int)); if (socks == nullptr) { kill_server(temp); return nullptr; } temp->socks = socks; return temp; }"
            ] `shouldReport` ["left new_server onion->callback_object"]

        it "takes the entries leaving an array with a count to be out of it" $
            [ "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            ] `shouldReport` []

        it "reports what the entries own where the count gets another number than the call freed from" $
            [ "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i + 1; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            ] `shouldReport` ["left box_del b->items[*].data"]

        it "reports it where an entry comes in without a value as a whole" $
            [ "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            ] `shouldReport` ["left box_del b->items[*].data"]

        it "reports it where a struct with the holder in it is stored whole" $
            [ "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            , "typedef struct Pair { Box box; int tag; } Pair;"
            , "void pair_copy(Pair *_Nonnull p, const Pair *_Nonnull other) { *p = *other; }"
            , "void pair_del(Pair *_Nonnull p, uint32_t k) { box_del(&p->box, k); }"
            ] `shouldReport` ["left box_del b->items[*].data"]

        it "reports a pointer into the array from before the entries left" $
            [ "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } Item *it = &b->items[k]; it->used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } if (it->data != nullptr) { *it->data = 0; } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            ] `shouldReport` ["deref it", "deref it"]

        it "takes a node a function finds along a list to be reached from the list, not from its other arguments" $
            [ "typedef struct Node { struct Node *_Nullable next; int *_Nullable data; uint8_t id[4]; } Node;"
            , "typedef struct List { Node *_Nullable first; } List;"
            , "static Node *_Nullable find(const List *_Nonnull l, const uint8_t *_Nonnull id) { Node *n = l->first; while (n != nullptr) { if (memcmp(n->id, id, 4) == 0) { return n; } n = n->next; } return nullptr; }"
            , "void drop_data(List *_Nonnull l, const uint8_t *_Nonnull id) { Node *n = find(l, id); if (n != nullptr) { free(n->data); } }"
            ] `shouldReport` ["left drop_data l->first->data", "left drop_data l->first->next->data", "left drop_data (*l->first->next)->data"]

        it "takes the result to be reached from another argument where the function may return from it" $
            [ "typedef struct Node { struct Node *_Nullable next; int *_Nullable data; uint8_t id[4]; } Node;"
            , "typedef struct List { Node *_Nullable first; } List;"
            , "static Node *_Nullable find(const List *_Nonnull l, Node *_Nonnull other) { Node *n = l->first; while (n != nullptr) { if (n->data == other->data) { return n; } n = n->next; } return other->next; }"
            , "void drop_data(List *_Nonnull l, Node *_Nonnull other) { Node *n = find(l, other); if (n != nullptr) { free(n->data); } }"
            ] `shouldReport` ["left drop_data l->first->data", "left drop_data other->next->data", "left drop_data l->first->next->data", "left drop_data (*l->first->next)->data"]

        it "knows a lookup a callee repeats gives what it gave the caller" $
            [ "typedef struct Con { int status; int *_Nullable data; } Con;"
            , "typedef struct Box { Con *_Nullable cons; uint32_t num_cons; uint32_t hits; } Box;"
            , "static bool valid(const Box *_Nonnull b, uint32_t n) { return n < b->num_cons && b->cons != nullptr && b->cons[n].status != 0; }"
            , "static Con *_Nullable get(const Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return nullptr; } return &b->cons[n]; }"
            , "static int wipe(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return -1; } b->cons[n].data = nullptr; b->cons[n].status = 0; return 0; }"
            , "int box_kill(Box *_Nonnull b, uint32_t n) { Con *c = get(b, n); if (c == nullptr) { return -1; } free(c->data); return wipe(b, n); }"
            ] `shouldReport` []

        it "takes the lookup to give something else once a place it reads is stored to" $
            [ "typedef struct Con { int status; int *_Nullable data; } Con;"
            , "typedef struct Box { Con *_Nullable cons; uint32_t num_cons; uint32_t hits; } Box;"
            , "static bool valid(const Box *_Nonnull b, uint32_t n) { return n < b->num_cons && b->cons != nullptr && b->cons[n].status != 0; }"
            , "static Con *_Nullable get(const Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return nullptr; } return &b->cons[n]; }"
            , "static int wipe(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return -1; } b->cons[n].data = nullptr; b->cons[n].status = 0; return 0; }"
            , "int box_kill(Box *_Nonnull b, uint32_t n) { Con *c = get(b, n); if (c == nullptr) { return -1; } free(c->data); c->status = 0; return wipe(b, n); }"
            ] `shouldReport` ["left box_kill b->cons[n].data"]

        it "takes it so after a call that may store to one" $
            [ "typedef struct Con { int status; int *_Nullable data; } Con;"
            , "typedef struct Box { Con *_Nullable cons; uint32_t num_cons; uint32_t hits; } Box;"
            , "static void reset(Box *_Nonnull b) { b->num_cons = 0; }"
            , "static bool valid(const Box *_Nonnull b, uint32_t n) { return n < b->num_cons && b->cons != nullptr && b->cons[n].status != 0; }"
            , "static Con *_Nullable get(const Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return nullptr; } return &b->cons[n]; }"
            , "static int wipe(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return -1; } b->cons[n].data = nullptr; b->cons[n].status = 0; return 0; }"
            , "int box_kill(Box *_Nonnull b, uint32_t n) { Con *c = get(b, n); if (c == nullptr) { return -1; } free(c->data); reset(b); return wipe(b, n); }"
            ] `shouldReport` ["left box_kill b->cons[n].data"]

        it "keeps a function that stores something apart from the lookups" $
            [ "typedef struct Con { int status; int *_Nullable data; } Con;"
            , "typedef struct Box { Con *_Nullable cons; uint32_t num_cons; uint32_t hits; } Box;"
            , "static bool valid(Box *_Nonnull b, uint32_t n) { ++b->hits; return n < b->num_cons && b->cons != nullptr && b->cons[n].status != 0; }"
            , "static Con *_Nullable get(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return nullptr; } return &b->cons[n]; }"
            , "static int wipe(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return -1; } b->cons[n].data = nullptr; b->cons[n].status = 0; return 0; }"
            , "int box_kill(Box *_Nonnull b, uint32_t n) { Con *c = get(b, n); if (c == nullptr) { return -1; } free(c->data); return wipe(b, n); }"
            ] `shouldReport` ["left box_kill b->cons[n].data"]

        it "keeps a lookup for other arguments apart" $
            [ "typedef struct Con { int status; int *_Nullable data; } Con;"
            , "typedef struct Box { Con *_Nullable cons; uint32_t num_cons; uint32_t hits; } Box;"
            , "static bool valid(const Box *_Nonnull b, uint32_t n) { return n < b->num_cons && b->cons != nullptr && b->cons[n].status != 0; }"
            , "static Con *_Nullable get(const Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return nullptr; } return &b->cons[n]; }"
            , "static int wipe(Box *_Nonnull b, uint32_t n) { if (!valid(b, n)) { return -1; } b->cons[n].data = nullptr; b->cons[n].status = 0; return 0; }"
            , "int box_kill(Box *_Nonnull b, Box *_Nonnull other, uint32_t n) { Con *c = get(b, n); if (c == nullptr) { return -1; } free(c->data); return wipe(other, n); }"
            ] `shouldReport` ["left box_kill b->cons[n].data"]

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

        it "takes a store of zeros over a chat to change only the numbers in the chat" $
            [ "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef void memory_dealloc_cb(void *_Nullable self, void *_Nullable ptr);"
            , "typedef struct Memory_Funcs { memory_dealloc_cb *_Nonnull dealloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void mem_delete(const Memory *_Nonnull mem, void *_Nullable ptr) { mem->funcs->dealloc_callback(mem->user_data, ptr); }"
            , "static void sys_dealloc(void *_Nullable self, void *_Nullable ptr) { return; }"
            , "static const Memory_Funcs os_memory_funcs = {sys_dealloc};"
            , "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { const Memory *_Nonnull mem; Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Client { Ev *_Nonnull ev; Watch *_Nullable watch; } Client;"
            , "typedef struct Con { Client *_Nullable connection; } Con;"
            , "typedef struct Conns { Ev *_Nonnull ev; Con *_Nullable list; uint32_t count; } Conns;"
            , "typedef struct Messenger { Ev *_Nonnull ev; } Messenger;"
            , "typedef struct Chat { Conns *_Nullable conns; bool flag_exit; } Chat;"
            , "typedef struct Session { Messenger *_Nonnull m; Chat *_Nullable chats; uint32_t num_chats; } Session;"
            , "static const Chat empty_chat = {nullptr};"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (ev->running) { ev->deleted = watch; return; }"
            , "    mem_delete(ev->mem, watch);"
            , "}"
            , "Client *_Nullable new_client(Ev *_Nonnull ev)"
            , "{"
            , "    Client *cl = (Client *)calloc(1, sizeof(Client));"
            , "    if (cl == nullptr) { return nullptr; }"
            , "    cl->ev = ev;"
            , "    return cl;"
            , "}"
            , "void kill_client(Client *_Nonnull cl)"
            , "{"
            , "    ev_del(cl->ev, cl->watch);"
            , "    cl->watch = nullptr;"
            , "}"
            , "Conns *_Nullable new_conns(Ev *_Nonnull ev)"
            , "{"
            , "    Conns *c = (Conns *)calloc(1, sizeof(Conns));"
            , "    if (c == nullptr) { return nullptr; }"
            , "    c->ev = ev;"
            , "    return c;"
            , "}"
            , "void add_relay(Conns *_Nonnull c, uint32_t n)"
            , "{"
            , "    if (c->list == nullptr || n >= c->count) { return; }"
            , "    Con *con = &c->list[n];"
            , "    con->connection = new_client(c->ev);"
            , "}"
            , "void kill_conns(Conns *_Nullable c)"
            , "{"
            , "    if (c == nullptr || c->list == nullptr) { return; }"
            , "    for (uint32_t j = 0; j < c->count; ++j) { if (c->list[j].connection != nullptr) { kill_client(c->list[j].connection); } }"
            , "}"
            , "Session *_Nullable new_session(Messenger *_Nonnull m)"
            , "{"
            , "    Session *s = (Session *)calloc(1, sizeof(Session));"
            , "    if (s == nullptr) { return nullptr; }"
            , "    s->m = m;"
            , "    return s;"
            , "}"
            , "Messenger *_Nullable new_messenger(Ev *_Nonnull ev)"
            , "{"
            , "    Messenger *m = (Messenger *)calloc(1, sizeof(Messenger));"
            , "    if (m == nullptr) { return nullptr; }"
            , "    m->ev = ev;"
            , "    return m;"
            , "}"
            , "static bool init_chat_conns(Session *_Nonnull s, Chat *_Nonnull chat)"
            , "{"
            , "    Conns *conns = new_conns(s->m->ev);"
            , "    if (conns == nullptr) { return false; }"
            , "    chat->conns = conns;"
            , "    return true;"
            , "}"
            , "static void realloc_chats(Session *_Nonnull s, uint32_t n)"
            , "{"
            , "    if (n == 0) { s->chats = nullptr; }"
            , "}"
            , "static void group_delete(Session *_Nonnull s, Chat *_Nonnull chat, uint32_t i)"
            , "{"
            , "    kill_conns(chat->conns);"
            , "    *chat = empty_chat;"
            , "    if (s->num_chats != i) { s->num_chats = i; realloc_chats(s, s->num_chats); }"
            , "}"
            , "int load_chat(Session *_Nonnull s, uint32_t k)"
            , "{"
            , "    if (s->chats == nullptr || k >= s->num_chats) { return -1; }"
            , "    Chat *chat = &s->chats[k];"
            , "    if (!init_chat_conns(s, chat)) { return -1; }"
            , "    return 0;"
            , "}"
            , "void leave_chat(Session *_Nonnull s, Chat *_Nonnull chat)"
            , "{"
            , "    group_delete(s, chat, 0);"
            , "}"
            , "void do_gc(Session *_Nonnull s)"
            , "{"
            , "    if (s->chats == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->num_chats; ++i) {"
            , "        Chat *chat = &s->chats[i];"
            , "        if (chat->flag_exit) { group_delete(s, chat, i); }"
            , "    }"
            , "}"
            ] `shouldReport` []

        it "takes a constructor called again to leave the field it keeps in the objects made before" $
            [ "typedef void memory_dealloc_cb(void *_Nullable self, void *_Nullable ptr);"
            , "typedef struct Memory_Funcs { memory_dealloc_cb *_Nonnull dealloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void mem_delete(const Memory *_Nonnull mem, void *_Nullable ptr) { mem->funcs->dealloc_callback(mem->user_data, ptr); }"
            , "static void sys_dealloc(void *_Nullable self, void *_Nullable ptr) { return; }"
            , "static const Memory_Funcs os_memory_funcs = {sys_dealloc};"
            , "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { const Memory *_Nonnull mem; Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Client { Ev *_Nonnull ev; Watch *_Nullable watch; } Client;"
            , "typedef struct Con { Client *_Nullable connection; } Con;"
            , "typedef struct Conns { Ev *_Nonnull ev; Con *_Nullable list; uint32_t count; } Conns;"
            , "typedef struct Messenger { Ev *_Nonnull ev; } Messenger;"
            , "typedef struct Chat { Conns *_Nullable conns; bool flag_exit; int state; } Chat;"
            , "typedef struct Session { Messenger *_Nonnull m; Chat *_Nullable chats; uint32_t num_chats; } Session;"
            , "static const Chat empty_chat = {nullptr};"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (ev->running) { ev->deleted = watch; return; }"
            , "    mem_delete(ev->mem, watch);"
            , "}"
            , "Client *_Nullable new_client(Ev *_Nonnull ev)"
            , "{"
            , "    Client *cl = (Client *)calloc(1, sizeof(Client));"
            , "    if (cl == nullptr) { return nullptr; }"
            , "    cl->ev = ev;"
            , "    return cl;"
            , "}"
            , "void kill_client(Client *_Nonnull cl)"
            , "{"
            , "    ev_del(cl->ev, cl->watch);"
            , "    cl->watch = nullptr;"
            , "}"
            , "Conns *_Nullable new_conns(Ev *_Nonnull ev)"
            , "{"
            , "    Conns *c = (Conns *)calloc(1, sizeof(Conns));"
            , "    if (c == nullptr) { return nullptr; }"
            , "    c->ev = ev;"
            , "    return c;"
            , "}"
            , "void add_relay(Conns *_Nonnull c, uint32_t n)"
            , "{"
            , "    if (c->list == nullptr || n >= c->count) { return; }"
            , "    Con *con = &c->list[n];"
            , "    con->connection = new_client(c->ev);"
            , "}"
            , "void kill_conns(Conns *_Nullable c)"
            , "{"
            , "    if (c == nullptr || c->list == nullptr) { return; }"
            , "    for (uint32_t j = 0; j < c->count; ++j) { if (c->list[j].connection != nullptr) { kill_client(c->list[j].connection); } }"
            , "}"
            , "Session *_Nullable new_session(Messenger *_Nonnull m)"
            , "{"
            , "    Session *s = (Session *)calloc(1, sizeof(Session));"
            , "    if (s == nullptr) { return nullptr; }"
            , "    s->m = m;"
            , "    return s;"
            , "}"
            , "Messenger *_Nullable new_messenger(Ev *_Nonnull ev)"
            , "{"
            , "    Messenger *m = (Messenger *)calloc(1, sizeof(Messenger));"
            , "    if (m == nullptr) { return nullptr; }"
            , "    m->ev = ev;"
            , "    return m;"
            , "}"
            , "static bool init_chat_conns(Session *_Nonnull s, Chat *_Nonnull chat)"
            , "{"
            , "    Conns *conns = new_conns(s->m->ev);"
            , "    if (conns == nullptr) { return false; }"
            , "    chat->conns = conns;"
            , "    return true;"
            , "}"
            , "static void realloc_chats(Session *_Nonnull s, uint32_t n)"
            , "{"
            , "    if (n == 0) { s->chats = nullptr; }"
            , "}"
            , "static void group_delete(Session *_Nonnull s, Chat *_Nonnull chat, uint32_t i)"
            , "{"
            , "    kill_conns(chat->conns);"
            , "    *chat = empty_chat;"
            , "    if (s->num_chats != i) { s->num_chats = i; realloc_chats(s, s->num_chats); }"
            , "}"
            , "int load_chat(Session *_Nonnull s, uint32_t k)"
            , "{"
            , "    if (s->chats == nullptr || k >= s->num_chats) { return -1; }"
            , "    Chat *chat = &s->chats[k];"
            , "    if (!init_chat_conns(s, chat)) { return -1; }"
            , "    return 0;"
            , "}"
            , "void leave_chat(Session *_Nonnull s, Chat *_Nonnull chat)"
            , "{"
            , "    group_delete(s, chat, 0);"
            , "}"
            , "void do_gc(Session *_Nonnull s)"
            , "{"
            , "    if (s->chats == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < s->num_chats; ++i) {"
            , "        Chat *chat = &s->chats[i];"
            , "        Messenger *spare = new_messenger(s->m->ev);"
            , "        if (spare != nullptr) { chat->state = 1; }"
            , "        if (chat->flag_exit) { group_delete(s, chat, i); }"
            , "    }"
            , "}"
            ] `shouldReport` []

        it "takes a variable declared in a loop to be the element it's given, while the index stays" $
            [ "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Ev *_Nullable ev; Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { ev->deleted = watch; return; }"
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
            [ "typedef struct Watch { int fd; } Watch;"
            , "typedef struct Ev { Watch *_Nullable deleted; bool running; } Ev;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Ev *_Nonnull ev; Conn *_Nullable conns; uint32_t count; uint32_t num; } Server;"
            , "void ev_del(Ev *_Nonnull ev, Watch *_Nullable watch)"
            , "{"
            , "    if (watch == nullptr) { return; }"
            , "    if (ev->running) { ev->deleted = watch; return; }"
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
            ] `shouldReport` ["ev_del#2 watch", "left loop s->ev->deleted"]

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
            ] `shouldReport` ["left do_gc c->chats[*].tcp_conn"]

        it "drops what an element no longer held once the index moved past it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable peek(const void *_Nonnull chat);"
            , "typedef struct Client { int x; } Client;"
            , "typedef struct Conns { Client *_Nullable connection; } Conns;"
            , "typedef struct Chat { Conns *_Nullable tcp_conn; int flag_exit; } Chat;"
            , "typedef struct Session { Chat *_Nonnull chats; uint32_t num_chats; } Session;"
            , "static void do_conns(Chat *_Nonnull chat) { Client *cl = (Client *)peek(chat); if (cl != nullptr) { cl->x = 1; } }"
            , "void do_gc(Session *_Nonnull c) {"
            , "    Chat *chats = (Chat *)calloc(c->num_chats, sizeof(Chat));"
            , "    if (chats == nullptr) { return; }"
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

    describe "objects a count keeps track of" $ do
        it "takes an object let go from the holder it was made for" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` []

        it "reports an object let go from another holder" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n, Loop *_Nonnull other) { if (n == nullptr) { return; } loop_del(other, n->watch); free(n); }"
            ] `shouldReport` ["count NotCounted n->watch"]

        it "reports an object made for another holder than the one kept beside it" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, Loop *_Nonnull ev2, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev2, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` ["count OtherHolder n->watch"]

        it "takes objects kept in the arrays of the struct with the holder" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Loop *_Nonnull ev; Conn incoming[8]; Conn confirmed[8]; } Server;"
            , "Server *_Nullable server_new(Loop *_Nonnull ev) { Server *s = (Server *)calloc(1, sizeof(Server)); if (s == nullptr) { return nullptr; } s->ev = ev; return s; }"
            , "static void conn_kill(Server *_Nonnull s, Conn *_Nonnull c) { if (c->status == 0) { return; } loop_del(s->ev, c->watch); c->watch = nullptr; c->status = 0; }"
            , "static void conn_move(Conn *_Nonnull to, Conn *_Nonnull from) { *to = *from; from->watch = nullptr; from->status = 0; }"
            , "int server_accept(Server *_Nonnull s, uint32_t i, int sock) { if (i >= 8) { return -1; } Conn *c = &s->incoming[i]; conn_kill(s, c); c->watch = loop_add(s->ev, sock); if (c->watch == nullptr) { return -1; } c->status = 1; return 0; }"
            , "void server_confirm(Server *_Nonnull s, uint32_t i) { if (i >= 8) { return; } Conn *from = &s->incoming[i]; Conn *to = &s->confirmed[i]; conn_kill(s, to); conn_move(to, from); }"
            , "void server_kill(Server *_Nullable s) { if (s == nullptr) { return; } for (uint32_t i = 0; i < 8; ++i) { conn_kill(s, &s->incoming[i]); conn_kill(s, &s->confirmed[i]); } free(s); }"
            ] `shouldReport` []

        it "reports one let go through another struct's holder" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Loop *_Nonnull ev; Conn incoming[8]; Conn confirmed[8]; } Server;"
            , "Server *_Nullable server_new(Loop *_Nonnull ev) { Server *s = (Server *)calloc(1, sizeof(Server)); if (s == nullptr) { return nullptr; } s->ev = ev; return s; }"
            , "static void conn_kill(Server *_Nonnull s, Conn *_Nonnull c) { if (c->status == 0) { return; } loop_del(s->ev, c->watch); c->watch = nullptr; c->status = 0; }"
            , "static void conn_move(Conn *_Nonnull to, Conn *_Nonnull from) { *to = *from; from->watch = nullptr; from->status = 0; }"
            , "int server_accept(Server *_Nonnull s, uint32_t i, int sock) { if (i >= 8) { return -1; } Conn *c = &s->incoming[i]; conn_kill(s, c); c->watch = loop_add(s->ev, sock); if (c->watch == nullptr) { return -1; } c->status = 1; return 0; }"
            , "void server_confirm(Server *_Nonnull s, uint32_t i) { if (i >= 8) { return; } Conn *from = &s->incoming[i]; Conn *to = &s->confirmed[i]; conn_kill(s, to); conn_move(to, from); }"
            , "void server_kill(Server *_Nullable s) { if (s == nullptr) { return; } for (uint32_t i = 0; i < 8; ++i) { conn_kill(s, &s->incoming[i]); conn_kill(s, &s->confirmed[i]); } free(s); }"
            , "void server_steal(Server *_Nonnull a, Server *_Nonnull b) { conn_kill(b, &a->incoming[0]); }"
            ] `shouldReport` ["count NotCounted c->watch"]

        it "reports a struct with such an object moved to another struct's arrays" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Loop *_Nonnull ev; Conn incoming[8]; Conn confirmed[8]; } Server;"
            , "Server *_Nullable server_new(Loop *_Nonnull ev) { Server *s = (Server *)calloc(1, sizeof(Server)); if (s == nullptr) { return nullptr; } s->ev = ev; return s; }"
            , "static void conn_kill(Server *_Nonnull s, Conn *_Nonnull c) { if (c->status == 0) { return; } loop_del(s->ev, c->watch); c->watch = nullptr; c->status = 0; }"
            , "static void conn_move(Conn *_Nonnull to, Conn *_Nonnull from) { *to = *from; from->watch = nullptr; from->status = 0; }"
            , "int server_accept(Server *_Nonnull s, uint32_t i, int sock) { if (i >= 8) { return -1; } Conn *c = &s->incoming[i]; conn_kill(s, c); c->watch = loop_add(s->ev, sock); if (c->watch == nullptr) { return -1; } c->status = 1; return 0; }"
            , "void server_confirm(Server *_Nonnull s, uint32_t i) { if (i >= 8) { return; } Conn *from = &s->incoming[i]; Conn *to = &s->confirmed[i]; conn_kill(s, to); conn_move(to, from); }"
            , "void server_kill(Server *_Nullable s) { if (s == nullptr) { return; } for (uint32_t i = 0; i < 8; ++i) { conn_kill(s, &s->incoming[i]); conn_kill(s, &s->confirmed[i]); } free(s); }"
            , "void server_take(Server *_Nonnull a, Server *_Nonnull b) { conn_move(&a->confirmed[0], &b->confirmed[0]); }"
            ] `shouldReport` ["count MayMove *to"]

        it "reports a function letting objects go that doesn't free them" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void watch_log(const Watch *_Nonnull w) { if (w->sock > 100) { return; } }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } watch_log(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` ["count NotLetGo w"]

        it "reports a function letting objects go that frees them only sometimes" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void maybe_free(Watch *_Nonnull w) { if (w->sock > 100) { free(w); } }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } maybe_free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` ["count NotLetGo w", "on list w"]

        it "reports an object let go from two different holders" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Loop *_Nonnull ev2; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, Loop *_Nonnull ev2, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->ev2 = ev2; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill2(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev2, n->watch); free(n); }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` ["count OtherHolder n->watch"]

        it "reports it whichever of the two comes first" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Loop *_Nonnull ev2; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, Loop *_Nonnull ev2, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->ev2 = ev2; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            , "void net_kill2(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev2, n->watch); free(n); }"
            ] `shouldReport` ["count OtherHolder n->watch"]

        it "reports an object made where the holder kept beside it is set only on one way" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, Loop *_Nonnull ev2, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } if (sock > 0) { n->ev = ev; } else { n->ev = ev2; } n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            ] `shouldReport` ["count OtherHolder n->watch"]

        it "reports objects whose holder is also put in its field by an initialiser" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            , "void net_fake(Loop *_Nonnull ev, Watch *_Nullable w) { Net local = { ev, w, 0 }; loop_del(local.ev, local.watch); }"
            ] `shouldReport` ["count NotCounted n->watch", "count NotCounted local.watch"]

        it "reports objects whose holder is put in its field by a non-expanded initialiser" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
            , "Loop *_Nonnull get_loop(void);"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
            , "void net_fake(Watch *_Nullable w) { Net local = { get_loop(), w, 0 }; loop_del(local.ev, local.watch); }"
            ] `shouldReport` ["count NotCounted n->watch", "count NotCounted local.watch"]

        it "reports a counted object placed in an owned field by a non-expanded initialiser" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Net { Loop *_Nullable ev; Watch *_Nullable watch; int sock; } Net;"
            , "Watch *_Nullable get_watch(void);"
            , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
            , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } if (n->ev != nullptr) { loop_del(n->ev, n->watch); } free(n); }"
            , "void net_fake(void) { Net local = { nullptr, get_watch(), 0 }; }"
            ] `shouldReport` ["count NotCounted get_watch()"]

        it "reports a struct with such an object copied inside a struct holding it" $
            [ "#define MAX_WATCHES 65536"
            , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
            , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
            , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
            , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
            , "typedef struct Conn { Watch *_Nullable watch; int status; } Conn;"
            , "typedef struct Server { Loop *_Nonnull ev; Conn incoming[8]; Conn confirmed[8]; } Server;"
            , "typedef struct Wrap { Conn c; } Wrap;"
            , "Server *_Nullable server_new(Loop *_Nonnull ev) { Server *s = (Server *)calloc(1, sizeof(Server)); if (s == nullptr) { return nullptr; } s->ev = ev; return s; }"
            , "static void conn_kill(Server *_Nonnull s, Conn *_Nonnull c) { if (c->status == 0) { return; } loop_del(s->ev, c->watch); c->watch = nullptr; c->status = 0; }"
            , "int server_accept(Server *_Nonnull s, uint32_t i, int sock) { if (i >= 8) { return -1; } Conn *c = &s->incoming[i]; conn_kill(s, c); c->watch = loop_add(s->ev, sock); if (c->watch == nullptr) { return -1; } c->status = 1; return 0; }"
            , "void server_kill(Server *_Nullable s) { if (s == nullptr) { return; } for (uint32_t i = 0; i < 8; ++i) { conn_kill(s, &s->incoming[i]); conn_kill(s, &s->confirmed[i]); } free(s); }"
            , "void wrap_copy(Wrap *_Nonnull a, const Wrap *_Nonnull b) { *a = *b; }"
            ] `shouldReport` ["count MayMove *a"]

    describe "places that go with their object" $ do
        it "reports a place left on a way that keeps its object, where another way frees the object" $
            [ "typedef struct Inner { int *_Nullable q; } Inner;"
            , "typedef struct Outer { Inner *_Nullable p; int x; int y; } Outer;"
            , "void outer_trim(Outer *_Nonnull s, int n) { for (int i = 0; i < n; ++i) { Inner *p = s->p; if (p == nullptr) { return; } if (s->x == i) { free(p->q); return; } if (s->y == i) { free(p); s->p = nullptr; } } }"
            ] `shouldReport` ["left outer_trim s->p->q"]

        it "reports it where the two ways join before the function ends" $
            [ "typedef struct Inner { int *_Nullable q; } Inner;"
            , "typedef struct Outer { Inner *_Nullable p; int x; } Outer;"
            , "int outer_pick(const Outer *_Nonnull s);"
            , "void outer_trim(Outer *_Nonnull s) { if (s->p == nullptr) { return; } if (outer_pick(s) != 0) { free(s->p->q); } else { free(s->p); s->p = nullptr; } s->x = 1; }"
            ] `shouldReport` ["left outer_trim s->p->q"]

        it "reports the data of the nodes a walk frees it from but keeps" $
            [ "typedef struct Node { struct Node *_Nullable next; uint8_t *_Nullable data; int keep; } Node;"
            , "typedef struct Box { Node *_Nullable first; Node *_Nullable last; } Box;"
            , "void box_wipe(Box *_Nonnull b) { Node *p = b->first; while (p != nullptr) { Node *pp = p; p = p->next; free(pp->data); if (pp->keep == 0) { free(pp); } } }"
            ] `shouldReport`
                [ "left box_wipe b->first", "left box_wipe b->first->data", "left box_wipe b->first->next"
                , "left box_wipe b->first->next->data", "left box_wipe b->first->next->next"
                , "left box_wipe (*b->first->next)->data", "left box_wipe (*b->first->next)->next"
                ]

        it "accepts a walk that frees every node of a list no store has put a node into twice" $
            [ "typedef struct Rc { struct Rc *_Nullable next; int id; } Rc;"
            , "typedef struct Friend { Rc *_Nullable first; Rc *_Nullable last; int st; } Friend;"
            , "int rc_clear(Friend *_Nonnull f) { Rc *r = f->first; while (r != nullptr) { Rc *t = r->next; free(r); r = t; } f->first = nullptr; f->last = nullptr; return 0; }"
            ] `shouldReport` []

        it "reports the links of a list where a link gets a node from elsewhere" $
            [ "typedef struct Rc { struct Rc *_Nullable next; int id; } Rc;"
            , "typedef struct Friend { Rc *_Nullable first; Rc *_Nullable last; int st; } Friend;"
            , "void rc_cut(Friend *_Nonnull f, Rc *_Nonnull other) { if (f->first != nullptr) { f->first->next = other; } }"
            , "int rc_clear(Friend *_Nonnull f) { Rc *r = f->first; while (r != nullptr) { Rc *t = r->next; free(r); r = t; } f->first = nullptr; f->last = nullptr; return 0; }"
            ] `shouldReport`
                [ "deref r"
                , "free#1 r"
                , "left rc_clear f->first->next"
                , "left rc_clear f->first->next->next"
                , "left rc_clear (*f->first->next)->next"
                ]

        it "takes a queue held in an element of an array, with each node freed where the cursor is" $
            [ "typedef struct Rc { struct Rc *_Nullable next; int id; } Rc;"
            , "typedef struct Friend { Rc *_Nullable first; Rc *_Nullable last; int st; } Friend;"
            , "typedef struct Msgr { Friend *_Nonnull friends; uint32_t n; } Msgr;"
            , "int rc_add(Msgr *_Nonnull m, uint32_t f, int id) { if (f >= m->n) { return -1; } Rc *r = (Rc *)malloc(sizeof(Rc)); if (r == nullptr) { return -1; } r->id = id; r->next = nullptr; Rc *const last = m->friends[f].last; if (last == nullptr) { m->friends[f].first = r; } else { last->next = r; } m->friends[f].last = r; return 0; }"
            , "int rc_do(Msgr *_Nonnull m, uint32_t f, int upto) { if (f >= m->n) { return -1; } Rc *r = m->friends[f].first; while (r != nullptr) { if (r->id > upto) { break; } Rc *t = r->next; free(r); m->friends[f].first = t; r = t; } if (m->friends[f].first == nullptr) { m->friends[f].last = nullptr; } return 0; }"
            , "int rc_clear(Msgr *_Nonnull m, uint32_t f) { if (f >= m->n) { return -1; } Rc *r = m->friends[f].first; while (r != nullptr) { Rc *t = r->next; free(r); r = t; } m->friends[f].first = nullptr; m->friends[f].last = nullptr; return 0; }"
            ] `shouldReport` []

        it "takes no such queue where a link gets a node from elsewhere" $
            [ "typedef struct Rc { struct Rc *_Nullable next; int id; } Rc;"
            , "typedef struct Friend { Rc *_Nullable first; Rc *_Nullable last; int st; } Friend;"
            , "typedef struct Msgr { Friend *_Nonnull friends; uint32_t n; } Msgr;"
            , "int rc_add(Msgr *_Nonnull m, uint32_t f, int id) { if (f >= m->n) { return -1; } Rc *r = (Rc *)malloc(sizeof(Rc)); if (r == nullptr) { return -1; } r->id = id; r->next = nullptr; Rc *const last = m->friends[f].last; if (last == nullptr) { m->friends[f].first = r; } else { last->next = r; } m->friends[f].last = r; return 0; }"
            , "void rc_cut(Msgr *_Nonnull m, uint32_t f) { if (f < m->n && m->friends[f].first != nullptr) { m->friends[f].first->next = m->friends[f].first; } }"
            , "int rc_do(Msgr *_Nonnull m, uint32_t f, int upto) { if (f >= m->n) { return -1; } Rc *r = m->friends[f].first; while (r != nullptr) { if (r->id > upto) { break; } Rc *t = r->next; free(r); m->friends[f].first = t; r = t; } if (m->friends[f].first == nullptr) { m->friends[f].last = nullptr; } return 0; }"
            , "int rc_clear(Msgr *_Nonnull m, uint32_t f) { if (f >= m->n) { return -1; } Rc *r = m->friends[f].first; while (r != nullptr) { Rc *t = r->next; free(r); r = t; } m->friends[f].first = nullptr; m->friends[f].last = nullptr; return 0; }"
            ] `shouldReport`
                [ "deref r"
                , "deref r"
                , "free#1 r"
                , "store m->friends[f].first t"
                , "left rc_do m->friends[f].first"
                , "left rc_do m->friends[f].first->next"
                , "left rc_do m->friends[f].first->next->next"
                , "left rc_do (*m->friends[f].first->next)->next"
                , "deref r"
                , "free#1 r"
                , "left rc_clear m->friends[f].first->next"
                , "left rc_clear m->friends[f].first->next->next"
                , "left rc_clear (*m->friends[f].first->next)->next"
                ]

        it "spares a pointer into what its own entry holds where entries leave the array" $
            [ "typedef struct Item { int *_Nullable data; const int *_Nullable view; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            , "void box_drop(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].view = b->items[k].data; box_del(b, k); }"
            ] `shouldReport` []

        it "reports a pointer into what another entry holds where entries leave the array" $
            [ "typedef struct Item { int *_Nullable data; const int *_Nullable view; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
            , "void box_drop(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].view = b->items[0].data; box_del(b, k); }"
            ] `shouldReport` ["left box_drop b->items[k].view"]

        it "reports a pointer freed before a callee moved its array through a function that reallocates" $
            [ "typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t new_size);"
            , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void *_Nullable mem_brealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t new_size) { void *const new_ptr = mem->funcs->realloc_callback(mem->user_data, ptr, new_size); return new_ptr; }"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size) { const uint32_t bytes = nmemb * size; if (size != 0 && bytes / size != nmemb) { return nullptr; } void *const new_ptr = mem_brealloc(mem, ptr, bytes); return new_ptr; }"
            , "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; const Memory *_Nonnull mem; } Box;"
            , "static bool grow(Box *_Nonnull b) { Item *t = (Item *)mem_vrealloc(b->mem, b->items, b->num_items, sizeof(Item)); if (t == nullptr) { return false; } b->items = t; return true; }"
            , "int stale(Box *_Nonnull b) { if (b->items == nullptr || b->num_items == 0) { return 0; } free(b->items[0].data); int r = 0; if (grow(b)) { r = *b->items[0].data; } b->items[0].data = nullptr; return r; }"
            ] `shouldReport` ["deref b->items[0].data"]

        it "reports it as left behind too where the function stores nothing there after" $
            [ "typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t new_size);"
            , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void *_Nullable mem_brealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t new_size) { void *const new_ptr = mem->funcs->realloc_callback(mem->user_data, ptr, new_size); return new_ptr; }"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size) { const uint32_t bytes = nmemb * size; if (size != 0 && bytes / size != nmemb) { return nullptr; } void *const new_ptr = mem_brealloc(mem, ptr, bytes); return new_ptr; }"
            , "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; const Memory *_Nonnull mem; } Box;"
            , "static bool grow(Box *_Nonnull b) { Item *t = (Item *)mem_vrealloc(b->mem, b->items, b->num_items, sizeof(Item)); if (t == nullptr) { return false; } b->items = t; return true; }"
            , "int stale(Box *_Nonnull b) { if (b->items == nullptr || b->num_items == 0) { return 0; } free(b->items[0].data); if (!grow(b)) { return 0; } return *b->items[0].data; }"
            ] `shouldReport` ["deref b->items[0].data", "left stale b->items[0].data"]

        it "reports it where that function joins two ways before it returns the memory" $
            [ "typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t new_size);"
            , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; } Memory_Funcs;"
            , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
            , "void *_Nullable mem_brealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t new_size) { void *const new_ptr = mem->funcs->realloc_callback(mem->user_data, ptr, new_size); return new_ptr; }"
            , "void *_Nullable mem_vrealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t nmemb, uint32_t size) { const uint32_t bytes = nmemb * size; void *new_ptr = ptr; if (bytes != 0) { new_ptr = mem_brealloc(mem, ptr, bytes); } return new_ptr; }"
            , "typedef struct Item { int *_Nullable data; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; const Memory *_Nonnull mem; } Box;"
            , "static bool grow(Box *_Nonnull b) { Item *t = (Item *)mem_vrealloc(b->mem, b->items, b->num_items, sizeof(Item)); if (t == nullptr) { return false; } b->items = t; return true; }"
            , "int stale(Box *_Nonnull b) { if (b->items == nullptr || b->num_items == 0) { return 0; } free(b->items[0].data); int r = 0; if (grow(b)) { r = *b->items[0].data; } b->items[0].data = nullptr; return r; }"
            ] `shouldReport` ["deref b->items[0].data"]

        it "spares a pointer that only points into what its entry owns, under any name for that" $
            [ "typedef struct Keys { uint8_t enc[32]; uint8_t sig[32]; } Keys;"
            , "typedef struct Mod { const uint8_t *_Nullable sig_key; int n; } Mod;"
            , "typedef struct Chat { Keys *_Nullable keys; Mod mod; int used; } Chat;"
            , "typedef struct Sess { Chat *_Nullable chats; uint32_t num_chats; } Sess;"
            , "static const Chat empty_chat = {nullptr};"
            , "static const uint8_t *_Nonnull get_sig(const Keys *_Nonnull k) { return k->sig; }"
            , "static void free_keys(const Sess *_Nonnull c, uint32_t first) { for (uint32_t i = first; i < c->num_chats; ++i) { free(c->chats[i].keys); } }"
            , "static bool resize(Sess *_Nonnull c, uint32_t n) { if (n == 0) { free(c->chats); c->chats = nullptr; return true; } Chat *temp = (Chat *)realloc(c->chats, n * sizeof(Chat)); if (temp == nullptr) { return false; } c->chats = temp; return true; }"
            , "static int new_index(Sess *_Nonnull c) { for (uint32_t i = 0; i < c->num_chats; ++i) { if (c->chats[i].used == 0) { return (int)i; } } Keys *const keys = (Keys *)calloc(1, sizeof(Keys)); if (keys == nullptr) { return -1; } if (!resize(c, c->num_chats + 1)) { free(keys); return -1; } const uint32_t k = c->num_chats; c->chats[k] = empty_chat; c->chats[k].keys = keys; ++c->num_chats; return (int)k; }"
            , "static void chat_del(Sess *_Nonnull c, Chat *_Nonnull chat) { Keys *const keys = chat->keys; *chat = empty_chat; chat->keys = keys; uint32_t i; for (i = c->num_chats; i > 0; --i) { if (c->chats[i - 1].used != 0) { break; } } if (c->num_chats != i) { free_keys(c, i); c->num_chats = i; resize(c, c->num_chats); } }"
            , "int chat_new(Sess *_Nonnull c, int fail) { const int n = new_index(c); if (n < 0) { return -1; } Chat *chat = &c->chats[n]; if (chat->keys == nullptr) { return -1; } chat->used = 1; chat->mod.sig_key = get_sig(chat->keys); if (fail != 0) { chat_del(c, chat); return -1; } return n; }"
            ] `shouldReport` []

        it "reports such a pointer where a store gives it something else" $
            [ "typedef struct Keys { uint8_t enc[32]; uint8_t sig[32]; } Keys;"
            , "typedef struct Mod { const uint8_t *_Nullable sig_key; int n; } Mod;"
            , "typedef struct Chat { Keys *_Nullable keys; Mod mod; int used; } Chat;"
            , "typedef struct Sess { Chat *_Nullable chats; uint32_t num_chats; } Sess;"
            , "static const Chat empty_chat = {nullptr};"
            , "static const uint8_t *_Nonnull get_sig(const Keys *_Nonnull k) { return k->sig; }"
            , "static void free_keys(const Sess *_Nonnull c, uint32_t first) { for (uint32_t i = first; i < c->num_chats; ++i) { free(c->chats[i].keys); } }"
            , "static bool resize(Sess *_Nonnull c, uint32_t n) { if (n == 0) { free(c->chats); c->chats = nullptr; return true; } Chat *temp = (Chat *)realloc(c->chats, n * sizeof(Chat)); if (temp == nullptr) { return false; } c->chats = temp; return true; }"
            , "static int new_index(Sess *_Nonnull c) { for (uint32_t i = 0; i < c->num_chats; ++i) { if (c->chats[i].used == 0) { return (int)i; } } Keys *const keys = (Keys *)calloc(1, sizeof(Keys)); if (keys == nullptr) { return -1; } if (!resize(c, c->num_chats + 1)) { free(keys); return -1; } const uint32_t k = c->num_chats; c->chats[k] = empty_chat; c->chats[k].keys = keys; ++c->num_chats; return (int)k; }"
            , "static void chat_del(Sess *_Nonnull c, Chat *_Nonnull chat) { Keys *const keys = chat->keys; *chat = empty_chat; chat->keys = keys; uint32_t i; for (i = c->num_chats; i > 0; --i) { if (c->chats[i - 1].used != 0) { break; } } if (c->num_chats != i) { free_keys(c, i); c->num_chats = i; resize(c, c->num_chats); } }"
            , "void chat_lend(Sess *_Nonnull c, uint32_t a, uint32_t b) { if (a >= c->num_chats || b >= c->num_chats || c->chats[b].keys == nullptr) { return; } c->chats[a].mod.sig_key = c->chats[b].keys->sig; }"
            , "int chat_other(Sess *_Nonnull c, uint32_t a, uint32_t b) { if (a >= c->num_chats || b >= c->num_chats || c->chats[a].keys == nullptr) { return -1; } c->chats[a].mod.sig_key = get_sig(c->chats[a].keys); chat_del(c, &c->chats[b]); return 0; }"
            ] `shouldReport` ["left chat_other c->chats[a].mod.sig_key"]

        it "reports a use through a field that points to its own object, once that is freed" $
            [ "typedef struct Con { void *_Nullable obj; int x; } Con;"
            , "static void con_set(Con *_Nonnull c, void *_Nullable obj) { c->obj = obj; }"
            , "Con *_Nullable con_new(void) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } con_set(c, c); return c; }"
            , "int con_last(Con *_Nonnull c) { Con *o = (Con *)c->obj; free(c); return o == nullptr ? 0 : o->x; }"
            ] `shouldReport` ["deref o"]

        it "takes a field given another object to point away from its own" $
            [ "typedef struct Con { void *_Nullable obj; int x; } Con;"
            , "static void con_set(Con *_Nonnull c, void *_Nullable obj) { c->obj = obj; }"
            , "Con *_Nullable con_new(Con *_Nonnull other) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } con_set(c, other); return c; }"
            , "int con_last(Con *_Nonnull c) { Con *o = (Con *)c->obj; free(c); return o == nullptr ? 0 : o->x; }"
            ] `shouldReport` []

    describe "arrays a callee moves or frees" $ do
        let chats run =
                [ "typedef struct Con { uint8_t *_Nullable buf; } Con;"
                , "typedef struct Slot { Con *_Nullable con; } Slot;"
                , "typedef struct Tc { Slot *_Nullable slots; uint32_t n; } Tc;"
                , "typedef struct Chat { Tc *_Nullable tc; int state; } Chat;"
                , "typedef struct Sess { Chat *_Nullable chats; uint32_t n; } Sess;"
                , "static const Chat empty_chat = {nullptr};"
                , "static bool resize(Sess *_Nonnull s, uint32_t n) { if (n == 0) { free(s->chats); s->chats = nullptr; return true; } Chat *temp = (Chat *)realloc(s->chats, n * sizeof(Chat)); if (temp == nullptr) { return false; } s->chats = temp; return true; }"
                , "static void con_read(Con *_Nonnull c) { if (c->buf == nullptr) { c->buf = (uint8_t *)malloc(4); return; } free(c->buf); c->buf = nullptr; }"
                , "static void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } free(c->buf); c->buf = nullptr; free(c); }"
                , "static void tc_do(Tc *_Nonnull t) { for (uint32_t j = 0; j < t->n; ++j) { if (t->slots[j].con != nullptr) { con_read(t->slots[j].con); } } }"
                , "static void tc_kill(Tc *_Nullable t) { if (t == nullptr) { return; } for (uint32_t j = 0; j < t->n; ++j) { con_kill(t->slots[j].con); } free(t->slots); free(t); }"
                , "static void fill(Chat *_Nonnull c) { if (c->tc == nullptr) { return; } tc_do(c->tc); }"
                , "static void del(Sess *_Nonnull s, Chat *_Nonnull c) { if (c->tc != nullptr) { tc_kill(c->tc); } *c = empty_chat; uint32_t i; for (i = s->n; i > 0; --i) { if (s->chats[i - 1].state != 0) { break; } } if (s->n != i) { s->n = i; resize(s, i); } }"
                , "static void leave(Sess *_Nonnull s, Chat *_Nonnull c) { fill(c); if (c->state == 3) { del(s, c); } }"
                ] ++ run
        it "takes an array to be moved where a callee moves it on one way and frees it on another" $
            chats [ "void run(Sess *_Nonnull s) { for (uint32_t i = 0; i < s->n; ++i) { Chat *c = &s->chats[i]; if (c->state == 0) { continue; } leave(s, c); } }" ] `shouldReport` []

        it "takes what a call gave one element to be older once the index moves on" $
            chats [ "void run(Sess *_Nonnull s) { for (uint32_t i = 0; i < s->n; ++i) { Chat *c = &s->chats[i]; if (c->state == 0) { continue; } if (c->state != 1) { fill(c); } if (c->state == 4) { del(s, c); } } }" ] `shouldReport` []

        it "reports what a variable keeps of one element once a later round frees it" $
            chats [ "int run(Sess *_Nonnull s) { int r = 0; const uint8_t *keep = nullptr; for (uint32_t i = 0; i < s->n; ++i) { Chat *c = &s->chats[i]; if (c->state == 0) { continue; } if (keep != nullptr) { r += *keep; } if (c->state != 1) { fill(c); } if (c->tc != nullptr && c->tc->n != 0 && c->tc->slots[0].con != nullptr) { keep = c->tc->slots[0].con->buf; } if (c->state == 4) { del(s, c); } } return r; }" ] `shouldReport` ["deref keep"]

    describe "linked list, queue, flagged list, and trim invariants" $ do
        let dlist addFn takeFn extra =
                [ "void free(void *_Nullable p);"
                , "typedef struct Node { struct Node *_Nullable prev; struct Node *_Nullable next; int dead; } Node;"
                , "typedef struct List { Node *_Nullable root; } List;"
                , addFn
                , takeFn
                , "void sweep(List *_Nonnull l) { Node *n = l->root; while (n != nullptr) { if (n->dead != 0) { Node *gone = n; n = n->next; take(l, gone); continue; } n = n->next; } }"
                ] ++ extra
            dlistAdd = "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->prev = nullptr; if (l->root != nullptr) { l->root->prev = n; } n->next = l->root; l->root = n; return n; }"
            dlistTake = "static void take(List *_Nonnull l, Node *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
            dlistBroken =
                [ "deref n"
                , "deref n"
                , "use take (*l->root->next)->next"
                , "use take l->root->next"
                , "use take l->root->next->next"
                , "take#2 gone"
                , "deref n"
                , "left sweep l->root"
                , "left sweep l->root->next"
                , "left sweep l->root->next->next"
                , "left sweep l->root->prev->next"
                , "left sweep l->root->next->prev->next"
                , "left sweep (*l->root->next)->next"
                ]

        it "rejects a doubly linked list with an extra matching store elsewhere in the same function" $
            dlist dlistAdd
                "static void take(List *_Nonnull l, Node *_Nonnull n) { if (n->dead == 7) { l->root = n->next; return; } if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
                [] `shouldReport` dlistBroken

        it "rejects a doubly linked list unlink with a return between the two link updates" $
            dlist dlistAdd
                "static void take(List *_Nonnull l, Node *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->dead == 7) { return; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
                [] `shouldReport` dlistBroken

        it "rejects a doubly linked list prepend whose link store is conditional" $
            dlist
                "Node *_Nullable add(List *_Nonnull l, int c) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->prev = nullptr; if (l->root != nullptr) { l->root->prev = n; } if (c != 0) { n->next = l->root; } l->root = n; return n; }"
                dlistTake [] `shouldReport` dlistBroken

        it "rejects a doubly linked list prepend that omits setting prev to nullptr" $
            dlist
                "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return nullptr; } if (l->root != nullptr) { l->root->prev = n; } n->next = l->root; l->root = n; return n; }"
                dlistTake [] `shouldReport` dlistBroken

        it "rejects a doubly linked list when an enclosing struct array of nodes is copied" $
            dlist dlistAdd dlistTake
                [ "typedef struct Wrap { Node nodes[2]; } Wrap;"
                , "void copy_wrap(Wrap *_Nonnull a, const Wrap *_Nonnull b) { *a = *b; }"
                ] `shouldReport` dlistBroken

        it "rejects a doubly linked list when an enclosing struct holding the holder is copied" $
            dlist dlistAdd dlistTake
                [ "typedef struct Wrap { List list; } Wrap;"
                , "void copy_wrap(Wrap *_Nonnull a, const Wrap *_Nonnull b) { *a = *b; }"
                ] `shouldReport` dlistBroken

        it "rejects a doubly linked list when an enclosing struct array of nodes is wiped" $
            dlist dlistAdd dlistTake
                [ "typedef struct Wrap { Node nodes[2]; } Wrap;"
                , "void wipe_wrap(Wrap *_Nonnull w) { memset(w, 0, sizeof(Wrap)); }"
                ] `shouldReport` dlistBroken

        it "rejects a doubly linked list with a non-zero initialiser list containing a call" $
            dlist dlistAdd dlistTake
                [ "Node *_Nullable mk(void);"
                , "void sneaky(void) { List tmp = { mk() }; }"
                ] `shouldReport` dlistBroken

        let queueProg sendFn addFn extra =
                [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
                , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
                , sendFn
                , addFn
                , "static int write(Conn *_Nonnull c) { if (send(c) == -1) { return add(c) ? 1 : 0; } return 1; }"
                , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
                , "void touch(Server *_Nonnull sv);"
                , "int handle(Server *_Nonnull sv, uint32_t i) { touch(sv); if (sv->cons == nullptr || i >= sv->n) { return -1; } return write(&sv->cons[i]); }"
                ] ++ extra
            queueSend = "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            queueAdd = "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            queueBroken = ["left handle sv->cons[i].last->next", "left handle (*sv->cons)->next"]

        it "rejects a queue with an extra matching first-pointer store elsewhere in the same function" $
            queueProg queueSend
                "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; if (p != nullptr) { c->first = n; } return true; }"
                [] `shouldReport` queueBroken

        it "rejects a queue when a walk cursor has its address taken" $
            queueProg
                "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { Node **q = &p; if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
                queueAdd [] `shouldReport` queueBroken

        it "rejects a queue when an enclosing struct array of nodes is copied" $
            queueProg queueSend queueAdd
                [ "typedef struct Wrap { Node nodes[2]; } Wrap;"
                , "void copy_wrap(Wrap *_Nonnull a, const Wrap *_Nonnull b) { *a = *b; }"
                ] `shouldReport`
                    [ "deref p", "deref p", "free#1 pp", "store c->first p"
                    , "left send (*c->first->next)->next"
                    , "left handle sv->cons[i].first"
                    , "left handle sv->cons[i].first->next"
                    , "left handle sv->cons[i].last->next"
                    , "left handle sv->cons[i].first->next->next"
                    , "left handle (*sv->cons)->next"
                    , "left handle (*sv->cons[i].first)->next"
                    ]

        it "rejects a queue with a non-zero initialiser list containing a call" $
            queueProg queueSend queueAdd
                [ "Node *_Nullable mk(void);"
                , "void sneaky(void) { Conn tmp = { mk(), nullptr }; }"
                ] `shouldReport` queueBroken

        let flist delFn sweepFn extra =
                [ "typedef struct Ev_Watch Ev_Watch;"
                , "struct Ev_Watch { int sock; bool deleted; Ev_Watch *_Nullable next_deleted; };"
                , "typedef struct Ev { uint32_t watches_count; bool running; Ev_Watch *_Nullable deleted; } Ev;"
                , delFn
                , sweepFn
                ] ++ extra
            flistDel = "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
            flistSweep = "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"

        it "reports an extra matching flagged-list store elsewhere in the same function" $
            flist
                "void ev_del(Ev *_Nonnull ev, Ev_Watch *_Nonnull watch) { assert(!watch->deleted); --ev->watches_count; if (ev->watches_count == 9) { ev->deleted = watch; return; } if (ev->running) { watch->deleted = true; watch->next_deleted = ev->deleted; ev->deleted = watch; return; } free(watch); }"
                flistSweep [] `shouldReport` ["breaks ev->deleted"]

        it "reports taking the address of a flagged-list field at file scope" $
            flist flistDel flistSweep
                [ "static Ev_Watch g_watch = {0};"
                , "static void *g_ptr = &g_watch.deleted;"
                ] `shouldReport` ["breaks &g_watch.deleted"]

        it "reports wiping a struct containing an array of flagged-list nodes" $
            flist flistDel flistSweep
                [ "typedef struct Tray { Ev_Watch ws[2]; } Tray;"
                , "void tray_wipe(Tray *_Nonnull t) { memset(t, 0, sizeof(Tray)); }"
                ] `shouldReport` ["breaks t"]

        it "reports a flagged-list link initialised via a non-expanded initialiser list" $
            flist flistDel flistSweep
                [ "Ev_Watch *_Nullable mk(void);"
                , "void sneaky(void) { Ev_Watch w = { 0, true, mk() }; }"
                ] `shouldReport` ["breaks mk()"]

        it "reports a flagged-list sweep store matched by path outside the sweep loop" $
            flist flistDel
                "void ev_sweep(Ev *_Nonnull ev, Ev_Watch *_Nonnull other) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } Ev_Watch *next = other; ev->deleted = next; }"
                [] `shouldReport` ["breaks ev->deleted"]

        it "rejects a doubly linked list with a non-zero compound literal initialiser" $
            dlist dlistAdd dlistTake
                [ "void sneaky(Node *_Nonnull other) { List tmp = (List){ other }; }"
                ] `shouldReport` dlistBroken
        it "only exempts the head argument of a flagged-list sweep call" $
            flist flistDel
                "void ev_sweep(Ev *_Nonnull ev, Ev_Watch *_Nonnull other) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free_two(ev->deleted, other); ev->deleted = next; } }"
                [ "static void free_two(void *_Nonnull a, void *_Nonnull b) { free(a); free(b); }" ]
                `shouldReport` ["free_two#2 other", "on list other"]

        let countedBox addFn delFn extra =
                [ "typedef struct Item { int *_Nullable data; int used; } Item;"
                , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
                , "static const Item empty_item = {nullptr};"
                , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
                , "static bool resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return true; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return false; } b->items = temp; return true; }"
                , addFn
                , delFn
                , "int box_get(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].used == 0 || b->items[k].data == nullptr) { return 0; } return *b->items[k].data; }"
                ] ++ extra
            boxAdd = "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            boxDel = "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"

        it "rejects a counted array when the count is incremented twice after one store" $
            countedBox
                "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 2)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; ++b->num_items; return (int)k; }"
                boxDel [] `shouldReport` ["left box_del b->items[*].data"]

        it "rejects a counted array when an entry is initialised by self-assignment" $
            countedBox
                "int box_add(Box *_Nonnull b) { if (!resize(b, b->num_items + 1)) { return -1; } const uint32_t k = b->num_items; b->items[k] = b->items[k]; b->items[k].used = 1; ++b->num_items; return (int)k; }"
                boxDel [] `shouldReport` ["left box_del b->items[*].data"]

        it "rejects a counted array trim loop whose condition allows unsigned underflow" $
            countedBox boxAdd
                "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i >= 0; --i) { if (i == 0 || b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
                [] `shouldReport` ["left box_del b->items[*].data"]

        it "rejects a counted array when an enclosing struct array of holders is copied" $
            countedBox boxAdd boxDel
                [ "typedef struct Pair { Box boxes[2]; } Pair;"
                , "void pair_copy(Pair *_Nonnull p, const Pair *_Nonnull other) { *p = *other; }"
                ] `shouldReport` ["left box_del b->items[*].data"]

        it "accepts a counted array trim loop guarded by i != 0" $
            countedBox boxAdd
                "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i != 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
                [] `shouldReport` []

        it "does not exempt a reallocated flagged-list node as off-list" $
            flist flistDel
                "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
                [ "void bad(Ev_Watch *_Nonnull old) { Ev_Watch *w = (Ev_Watch *)realloc(old, sizeof(Ev_Watch)); if (w != nullptr) { free(w); } }" ]
                `shouldReport` ["on list old", "on list w"]

    describe "Step 4 soundness regressions" $ do
        it "does not wipe dangling sibling elements on memset(arr, 0, sizeof(Elem))" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "void bad(Elem *_Nonnull arr) { if (arr[1].buf != nullptr) { free(arr[1].buf); } memset(arr, 0, sizeof(Elem)); }"
            ] `shouldReport` ["left bad arr[1].buf"]

        it "does not wipe dangling elements on memset(arr + k, 0, sizeof(Elem))" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "void bad(Elem *_Nonnull arr, size_t k) { if (arr[0].buf != nullptr) { free(arr[0].buf); } memset(arr + k, 0, sizeof(Elem)); }"
            ] `shouldReport` ["left bad arr[0].buf"]

        it "does not wipe dangling sibling elements on *arr = empty" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "static const Elem empty = {nullptr};"
            , "void bad(Elem *_Nonnull arr) { if (arr[1].buf != nullptr) { free(arr[1].buf); } *arr = empty; }"
            ] `shouldReport` ["left bad arr[1].buf"]

        it "does not wipe dangling sibling elements via callee suWhole" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "static void clear_elem(Elem *_Nonnull e) { memset(e, 0, sizeof(Elem)); }"
            , "void bad(Elem *_Nonnull arr) { if (arr[1].buf != nullptr) { free(arr[1].buf); } clear_elem(arr); }"
            ] `shouldReport` ["left bad arr[1].buf"]

        it "still clears element 0 on memset(arr, 0, sizeof(Elem))" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "void ok(Elem *_Nonnull arr) { if (arr[0].buf != nullptr) { free(arr[0].buf); } memset(arr, 0, sizeof(Elem)); }"
            ] `shouldReport` []

        it "reports escaping pointers to stack locals" $
            [ "int *_Nonnull ret_local(void) { int x = 1; return &x; }"
            , "void out_local(int *_Nullable *_Nonnull out) { int x = 1; *out = &x; }"
            , "static int *_Nullable g_ptr = nullptr;"
            , "void glob_local(void) { int x = 1; g_ptr = &x; }"
            , "static const int g_const = 1;"
            , "const int *_Nonnull ok_glob(void) { return &g_const; }"
            , "void ok_rebind(int *_Nullable p) { int x = 1; p = &x; }"
            , "typedef struct KeyBox { const uint8_t *_Nullable k; } KeyBox;"
            , "void ok_arr_param(KeyBox *_Nonnull b, const uint8_t a[4]) { b->k = a; }"
            , "uint8_t *_Nonnull bad_arr_local(void) { uint8_t a[4] = {0}; return a; }"
            , "const uint8_t *_Nullable *_Nonnull bad_arr_param_addr(const uint8_t a[4]) { return &a; }"
            ] `shouldReport` ["left ret_local &x", "left out_local &x", "left glob_local &x", "left bad_arr_local &a", "left bad_arr_param_addr &a"]

        it "propagates global frees through function summaries" $
            [ "static int *_Nullable g_val = nullptr;"
            , "static void drop_g(void) { free(g_val); g_val = nullptr; }"
            , "int bad_g(void) { int *p = g_val; if (p == nullptr) { return 0; } drop_g(); return *p; }"
            ] `shouldReport` ["deref p"]

        it "does not treat an unknown 0-arg call as returning disjoint fresh memory" $
            [ "int *_Nonnull ext_get(void);"
            , "int bad_ext(void) { int *a = ext_get(); int *b = ext_get(); free(a); return *b; }"
            ] `shouldReport` ["deref b"]

        it "tracks dangling pointers stored through a 1-element compound literal" $
            [ "typedef struct Item { int *_Nullable p; } Item;"
            , "void bad(Item *_Nonnull out, int *_Nonnull d) { *out = (Item){ d }; free(d); }"
            ] `shouldReport` ["left bad out->p"]

        it "tracks dangling pointers stored through a nested initialiser list" $
            [ "typedef struct Inner { int *_Nullable p; } Inner;"
            , "typedef struct Outer { Inner inner; } Outer;"
            , "int bad(int *_Nonnull d) { Outer o = { { d } }; free(d); return o.inner.p != nullptr ? *o.inner.p : 0; }"
            ] `shouldReport` ["deref o.inner.p"]

        it "tracks dangling pointers stored through a local pointer array" $
            [ "int bad(int *_Nonnull d) { int *arr[1] = { d }; free(d); return *arr[0]; }"
            ] `shouldReport` ["deref arr[0]"]

        it "tracks dangling pointers copied via memcpy of structs" $
            [ "typedef struct Item { int *_Nullable p; } Item;"
            , "int bad(int *_Nonnull d) { Item a = { d }; Item b = { nullptr }; memcpy(&b, &a, sizeof(Item)); free(d); return b.p != nullptr ? *b.p : 0; }"
            ] `shouldReport` ["deref b.p"]

        it "tracks dangling pointers stored via unparseable struct LHS" $
            [ "typedef struct Item { int *_Nullable p; } Item;"
            , "void bad(Item *_Nonnull arr, int *_Nonnull d) { Item src = { d }; *(arr + 1) = src; free(d); }"
            ] `shouldReport` ["left bad arr[1].p"]

    describe "Step 9 soundness regressions" $ do
        it "does not suppress dangling marks across aliased variable-index slots in answered" $ do
            errs <- freedErrors
                [ "typedef struct Item { int *_Nullable data; } Item;"
                , "typedef struct Box { Item *_Nonnull items; } Box;"
                , "static void drop_item(Box *_Nonnull b, size_t j) { free(b->items[j].data); b->items[j].data = nullptr; }"
                , "int bad_copy(Box *_Nonnull b, size_t i, size_t j) {"
                , "    b->items[i].data = b->items[j].data;"
                , "    drop_item(b, j);"
                , "    return b->items[i].data != nullptr ? *b->items[i].data : 0;"
                , "}"
                ]
            errs `shouldSatisfy` any ("b->items[i].data" `T.isInfixOf`)

        it "does not suppress relocation marks across aliased variable-index slots" $ do
            errs <- freedErrors
                [ "typedef struct Item { int *_Nullable data; } Item;"
                , "typedef struct Box { Item *_Nonnull items; } Box;"
                , "static bool grow_item(Box *_Nonnull b, size_t j) {"
                , "    int *n = (int *)realloc(b->items[j].data, 16);"
                , "    if (n == nullptr) { return false; }"
                , "    b->items[j].data = n;"
                , "    return true;"
                , "}"
                , "int bad_grow(Box *_Nonnull b, size_t i, size_t j) {"
                , "    b->items[i].data = b->items[j].data;"
                , "    grow_item(b, j);"
                , "    return b->items[i].data != nullptr ? *b->items[i].data : 0;"
                , "}"
                ]
            errs `shouldSatisfy` any ("b->items[i].data" `T.isInfixOf`)

        it "tracks variable-index aliasing stores across stored and valueBeside" $ do
            errs <- freedErrors
                [ "typedef struct Peer { int x; } Peer;"
                , "typedef struct Chat { Peer *_Nullable peers; } Chat;"
                , "typedef struct Table { Chat *_Nonnull chats; } Table;"
                , "int bad_var(Table *_Nonnull t, Peer *_Nonnull p, uint32_t i, uint32_t j) {"
                , "    t->chats[j].peers = p;"
                , "    free(p);"
                , "    t->chats[j].peers = nullptr;"
                , "    return 0;"
                , "}"
                , "int bad_alias(Table *_Nonnull t, Peer *_Nonnull p, uint32_t i, uint32_t j) {"
                , "    t->chats[j].peers = p;"
                , "    free(p);"
                , "    return t->chats[i].peers != nullptr ? t->chats[i].peers->x : 0;"
                , "}"
                ]
            errs `shouldSatisfy` any ("deref t->chats[i].peers" `T.isInfixOf`)
            errs `shouldSatisfy` (not . any ("bad_var" `T.isInfixOf`))

        it "tracks frees, uses, leftovers, and returns across indirect calls" $ do
            errsFree <- freedErrors
                [ "typedef void drop_cb(int *_Nonnull p);"
                , "static void do_drop(int *_Nonnull p) { free(p); }"
                , "void reg_drop(drop_cb *_Nullable *_Nonnull s) { *s = do_drop; }"
                , "int bad_free(drop_cb *_Nonnull cb, int *_Nonnull p) { cb(p); return *p; }"
                ]
            errsFree `shouldSatisfy` any ("deref p" `T.isInfixOf`)
            errsUse <- freedErrors
                [ "typedef struct Box { int *_Nullable p; } Box;"
                , "typedef int read_cb(const Box *_Nonnull b);"
                , "static int do_read(const Box *_Nonnull b) { return *b->p; }"
                , "void reg_read(read_cb *_Nullable *_Nonnull s) { *s = do_read; }"
                , "int bad_use(read_cb *_Nonnull cb, Box *_Nonnull b, int *_Nonnull p) { b->p = p; free(p); int r = cb(b); b->p = nullptr; return r; }"
                ]
            errsUse `shouldSatisfy` any ("b->p" `T.isInfixOf`)
            errsLeave <- freedErrors
                [ "typedef struct Box { int *_Nullable p; } Box;"
                , "typedef void leave_cb(Box *_Nonnull b);"
                , "static void do_leave(Box *_Nonnull b) { free(b->p); }"
                , "void reg_leave(leave_cb *_Nullable *_Nonnull s) { *s = do_leave; }"
                , "int bad_leave(leave_cb *_Nonnull cb, Box *_Nonnull b) { cb(b); return b->p != nullptr ? *b->p : 0; }"
                ]
            errsLeave `shouldSatisfy` any ("deref b->p" `T.isInfixOf`)
            errsRet <- freedErrors
                [ "typedef int *_Nonnull id_cb(int *_Nonnull p);"
                , "static int *_Nonnull do_id(int *_Nonnull p) { return p; }"
                , "void reg_id(id_cb *_Nullable *_Nonnull s) { *s = do_id; }"
                , "int bad_ret(id_cb *_Nonnull cb, int *_Nonnull p) { int *q = cb(p); free(p); return *q; }"
                ]
            errsRet `shouldSatisfy` any ("deref q" `T.isInfixOf`)

        it "treats client callbacks conservatively for public structs while sparing opaque structs" $ do
            let check world files = do
                    parsed <- traverse (traverse mustParseNodes) files
                    let sizes = analyseBufferSizesWith world parsed
                    return [ describe' (errType ei) | ei <- checkLifetimes sizes (analyseNullability sizes parsed) parsed ]
                pubFiles =
                    [ ("pub.h",
                        [ "typedef struct Pub { int x; } Pub;"
                        , "typedef struct Wrap { Pub inner; } Wrap;"
                        , "typedef void pub_cb(Pub *_Nonnull p);"
                        , "typedef void cpub_cb(const Pub *_Nonnull p);"
                        , "int call_pub(pub_cb *_Nonnull cb, Pub *_Nonnull p);"
                        , "int call_cpub(cpub_cb *_Nonnull cb, const Pub *_Nonnull p);"
                        , "int call_sub(pub_cb *_Nonnull cb, Wrap *_Nonnull w);"
                        ])
                    , ("impl.c",
                        [ "int call_pub(pub_cb *_Nonnull cb, Pub *_Nonnull p) { cb(p); return p->x; }"
                        , "int call_cpub(cpub_cb *_Nonnull cb, const Pub *_Nonnull p) { cb(p); return p->x; }"
                        , "int call_sub(pub_cb *_Nonnull cb, Wrap *_Nonnull w) { cb(&w->inner); return w->inner.x; }"
                        ])
                    ]
                opqFiles =
                    [ ("pub.h",
                        [ "typedef struct Opaque Opaque;"
                        , "typedef void opq_cb(Opaque *_Nonnull o);"
                        , "int call_opq(opq_cb *_Nonnull cb, Opaque *_Nonnull o);"
                        ])
                    , ("impl.c",
                        [ "struct Opaque { int x; };"
                        , "int call_opq(opq_cb *_Nonnull cb, Opaque *_Nonnull o) { cb(o); return o->x; }"
                        ])
                    ]
            check (ClosedExcept (Set.fromList ["call_pub", "call_cpub", "call_sub"])) pubFiles >>= (`shouldMatchList` ["deref p"])
            check (ClosedExcept (Set.fromList ["call_opq"])) opqFiles >>= (`shouldMatchList` [])

        it "does not drop frees deeper than maxSummaryFields across callers" $ do
            errs <- freedErrors
                [ "typedef struct L13 { int x; } L13;"
                , "typedef struct L12 { L13 *_Nullable m; } L12;"
                , "typedef struct L11 { L12 *_Nonnull l; } L11;"
                , "typedef struct L10 { L11 *_Nonnull k; } L10;"
                , "typedef struct L9 { L10 *_Nonnull j; } L9;"
                , "typedef struct L8 { L9 *_Nonnull i; } L8;"
                , "typedef struct L7 { L8 *_Nonnull h; } L7;"
                , "typedef struct L6 { L7 *_Nonnull g; } L6;"
                , "typedef struct L5 { L6 *_Nonnull f; } L5;"
                , "typedef struct L4 { L5 *_Nonnull e; } L4;"
                , "typedef struct L3 { L4 *_Nonnull d; } L3;"
                , "typedef struct L2 { L3 *_Nonnull c; } L2;"
                , "typedef struct L1 { L2 *_Nonnull b; } L1;"
                , "typedef struct L0 { L1 *_Nonnull a; } L0;"
                , "static void drop_deep(L0 *_Nonnull r) { free(r->a->b->c->d->e->f->g->h->i->j->k->l->m); r->a->b->c->d->e->f->g->h->i->j->k->l->m = nullptr; }"
                , "static void drop_wrap(L0 *_Nonnull r) { drop_deep(r); }"
                , "int bad_deep(L0 *_Nonnull r) {"
                , "    L13 *alias = r->a->b->c->d->e->f->g->h->i->j->k->l->m;"
                , "    drop_wrap(r);"
                , "    return alias != nullptr ? alias->x : 0;"
                , "}"
                ]
            errs `shouldSatisfy` any ("deref alias" `T.isInfixOf`)

        it "propagates truncated leftover pointers through wrappers to direct, local, and callee uses" $ do
            let structs =
                    [ "typedef struct L13 { int x; } L13;"
                    , "typedef struct L12 { L13 *_Nullable m; } L12;"
                    , "typedef struct L11 { L12 *_Nonnull l; } L11;"
                    , "typedef struct L10 { L11 *_Nonnull k; } L10;"
                    , "typedef struct L9 { L10 *_Nonnull j; } L9;"
                    , "typedef struct L8 { L9 *_Nonnull i; } L8;"
                    , "typedef struct L7 { L8 *_Nonnull h; } L7;"
                    , "typedef struct L6 { L7 *_Nonnull g; } L6;"
                    , "typedef struct L5 { L6 *_Nonnull f; } L5;"
                    , "typedef struct L4 { L5 *_Nonnull e; } L4;"
                    , "typedef struct L3 { L4 *_Nonnull d; } L3;"
                    , "typedef struct L2 { L3 *_Nonnull c; } L2;"
                    , "typedef struct L1 { L2 *_Nonnull b; int y; } L1;"
                    , "typedef struct L0 { L1 *_Nonnull a; } L0;"
                    ]
                badWrap =
                    [ "static void bad_leave(L0 *_Nonnull r) { free(r->a->b->c->d->e->f->g->h->i->j->k->l->m); }"
                    , "static void leave_wrap(L0 *_Nonnull r) { bad_leave(r); }"
                    ]
            directErrs <- freedErrors $ structs ++ badWrap ++
                [ "int use_direct(L0 *_Nonnull r) {"
                , "    leave_wrap(r);"
                , "    return r->a->b->c->d->e->f->g->h->i->j->k->l->m != nullptr ? r->a->b->c->d->e->f->g->h->i->j->k->l->m->x : 0;"
                , "}"
                ]
            localErrs <- freedErrors $ structs ++ badWrap ++
                [ "int use_via_local(L0 *_Nonnull r) {"
                , "    leave_wrap(r);"
                , "    L6 *p = r->a->b->c->d->e->f;"
                , "    return p->g->h->i->j->k->l->m != nullptr ? p->g->h->i->j->k->l->m->x : 0;"
                , "}"
                ]
            calleeErrs <- freedErrors $ structs ++ badWrap ++
                [ "static int read_deep(const L0 *_Nonnull r) {"
                , "    return r->a->b->c->d->e->f->g->h->i->j->k->l->m != nullptr ? r->a->b->c->d->e->f->g->h->i->j->k->l->m->x : 0;"
                , "}"
                , "int use_via_callee(L0 *_Nonnull r) {"
                , "    leave_wrap(r);"
                , "    return read_deep(r);"
                , "}"
                ]
            shallowErrs <- freedErrors $ structs ++ badWrap ++
                [ "static int read_shallow(const L0 *_Nonnull r) { return r->a->y; }"
                , "int use_shallow(L0 *_Nonnull r) {"
                , "    leave_wrap(r);"
                , "    return read_shallow(r);"
                , "}"
                ]
            cleanErrs <- freedErrors $ structs ++
                [ "static void clean_drop(L0 *_Nonnull r) { free(r->a->b->c->d->e->f->g->h->i->j->k->l->m); r->a->b->c->d->e->f->g->h->i->j->k->l->m = nullptr; }"
                , "static void clean_wrap(L0 *_Nonnull r) { clean_drop(r); }"
                , "int ok_after_clean(L0 *_Nonnull r) {"
                , "    clean_wrap(r);"
                , "    return r->a->b->c->d->e->f->g->h->i->j->k->l->m != nullptr ? r->a->b->c->d->e->f->g->h->i->j->k->l->m->x : 0;"
                , "}"
                ]
            directErrs `shouldSatisfy` any ("deref " `T.isInfixOf`)
            localErrs `shouldSatisfy` any ("deref " `T.isInfixOf`)
            calleeErrs `shouldSatisfy` any ("use read_deep " `T.isInfixOf`)
            shallowErrs `shouldSatisfy` (not . any ("use read_shallow " `T.isInfixOf`))
            cleanErrs `shouldBe` []

        it "treats swap-and-pop of the last counted array element as removed before freeing via callback" $ do
            let header =
                    [ "typedef void peer_leave_cb(void *_Nullable obj);"
                    , "typedef struct Peer { void *_Nullable object; } Peer;"
                    , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; peer_leave_cb *_Nullable peer_on_leave; } Group;"
                    , "static void free_peer_obj(void *_Nullable obj) { free(obj); }"
                    , "void reg_leave(Group *_Nonnull g) { g->peer_on_leave = free_peer_obj; }"
                    , "typedef struct Conn { int id; } Conn;"
                    , "typedef struct Fr { Conn *_Nullable conns; uint32_t n; } Fr;"
                    , "static int find_conn(const Fr *_Nonnull f, int x) {"
                    , "    if (f->conns == nullptr || f->n == 0) { return -1; }"
                    , "    if (f->conns[0].id == x) { return 0; }"
                    , "    return -1;"
                    , "}"
                    ]
            okErrs <- freedErrors $ header ++
                [ "void delpeer(const Fr *_Nonnull fr, Group *_Nonnull g, uint32_t peer_index, int x) {"
                , "    if (peer_index >= g->num_peers || g->peers == nullptr) { return; }"
                , "    const int friendcon_id = find_conn(fr, x);"
                , "    if (friendcon_id >= 0) { g->peer_on_leave = free_peer_obj; }"
                , "    --g->num_peers;"
                , "    void *peer_object = g->peers[peer_index].object;"
                , "    if (g->num_peers == 0) {"
                , "        free(g->peers);"
                , "        g->peers = nullptr;"
                , "    } else {"
                , "        if (g->num_peers != peer_index) {"
                , "            g->peers[peer_index] = g->peers[g->num_peers];"
                , "        }"
                , "        Peer *temp = (Peer *)realloc(g->peers, g->num_peers * sizeof(Peer));"
                , "        if (temp != nullptr) { g->peers = temp; }"
                , "    }"
                , "    if (g->peer_on_leave != nullptr) { g->peer_on_leave(peer_object); }"
                , "}"
                ]
            okErrs `shouldBe` []
            badErrs <- freedErrors $ header ++
                [ "void bad_delpeer(Group *_Nonnull g, uint32_t peer_index) {"
                , "    if (peer_index >= g->num_peers || g->peers == nullptr) { return; }"
                , "    void *peer_object = g->peers[peer_index].object;"
                , "    if (g->peer_on_leave != nullptr) { g->peer_on_leave(peer_object); }"
                , "}"
                ]
            badErrs `shouldSatisfy` any ("object" `T.isInfixOf`)

        it "rules out a callee's bounds-check failure path when the caller proved idx < count" $ do
            let header =
                    [ "typedef void chat_del_cb(void *_Nullable obj);"
                    , "typedef struct Peer { void *_Nullable object; } Peer;"
                    , "typedef struct Chat { int status; Peer *_Nullable peers; uint32_t num_peers; void *_Nullable object; chat_del_cb *_Nullable peer_on_leave; chat_del_cb *_Nullable group_on_delete; } Chat;"
                    , "typedef struct Chats { Chat *_Nullable chats; uint32_t num_chats; } Chats;"
                    , "static void drop_obj(void *_Nullable obj) { free(obj); }"
                    , "void reg_chat(Chat *_Nonnull c) { c->peer_on_leave = drop_obj; c->group_on_delete = drop_obj; }"
                    , "static bool is_valid(const Chats *_Nonnull cs, uint32_t idx) { return idx < cs->num_chats && cs->chats != nullptr && cs->chats[idx].status != 0; }"
                    , "static Chat *_Nullable get_c(const Chats *_Nonnull cs, uint32_t idx) { if (!is_valid(cs, idx)) { return nullptr; } return &cs->chats[idx]; }"
                    , "static void wipe_c(Chat *_Nonnull c) { free(c->peers); memset(c, 0, sizeof(Chat)); }"
                    , "static bool wipe_chat(Chats *_Nonnull cs, uint32_t idx) {"
                    , "    if (idx >= cs->num_chats || cs->chats == nullptr) { return false; }"
                    , "    wipe_c(&cs->chats[idx]);"
                    , "    return true;"
                    , "}"
                    ]
            okErrs <- freedErrors $ header ++
                [ "bool del_chat(Chats *_Nonnull cs, uint32_t idx) {"
                , "    Chat *g = get_c(cs, idx);"
                , "    if (g == nullptr) { return false; }"
                , "    for (uint32_t i = 0; i < g->num_peers; ++i) {"
                , "        if (g->peer_on_leave != nullptr) { g->peer_on_leave(g->peers[i].object); }"
                , "    }"
                , "    if (g->group_on_delete != nullptr) { g->group_on_delete(g->object); }"
                , "    return wipe_chat(cs, idx);"
                , "}"
                ]
            okErrs `shouldBe` []
            badErrs <- freedErrors $ header ++
                [ "bool bad_del_chat(Chats *_Nonnull cs, uint32_t idx, uint32_t other) {"
                , "    if (idx >= cs->num_chats || cs->chats == nullptr) { return false; }"
                , "    Chat *g = &cs->chats[idx];"
                , "    if (g->group_on_delete != nullptr) { g->group_on_delete(g->object); }"
                , "    return wipe_chat(cs, other);"
                , "}"
                ]
            badErrs `shouldSatisfy` any ("object" `T.isInfixOf`)

        it "specializes a callback-taking loop on a concrete function argument to avoid spurious recursion" $ do
            let header =
                    [ "typedef int load_cb(void *_Nonnull outer, int kind);"
                    , "typedef struct Node { int x; } Node;"
                    , "typedef struct Dht { Node *_Nullable nodes; } Dht;"
                    , "typedef struct App { Dht *_Nonnull dht; } App;"
                    , "typedef struct Top { App *_Nonnull m; } Top;"
                    , "int load_loop(load_cb *_Nullable cb, void *_Nonnull outer, int n) {"
                    , "    if (cb == nullptr) { return -1; }"
                    , "    for (int i = 0; i < n; ++i) {"
                    , "        if (cb(outer, i) != 0) { return -1; }"
                    , "    }"
                    , "    return 0;"
                    , "}"
                    , "static int dht_handler(void *_Nonnull outer, int kind) {"
                    , "    Dht *d = (Dht *)outer;"
                    , "    if (kind == 1) {"
                    , "        Node *fresh = (Node *)malloc(sizeof(Node));"
                    , "        if (fresh != nullptr) { free(d->nodes); d->nodes = fresh; }"
                    , "    }"
                    , "    return 0;"
                    , "}"
                    , "int dht_load(Dht *_Nonnull d, int n) { return load_loop(dht_handler, d, n); }"
                    , "static int m_dht_load(App *_Nonnull m, int n) { dht_load(m->dht, n); return 0; }"
                    , "static int app_section(App *_Nonnull m, int kind) { if (kind == 2) { return m_dht_load(m, 1); } return 0; }"
                    , "static int app_handler(void *_Nonnull outer, int kind) {"
                    , "    Top *t = (Top *)outer;"
                    , "    return app_section(t->m, kind);"
                    , "}"
                    , "int app_load(Top *_Nonnull t, int n) { return load_loop(app_handler, t, n); }"
                    , "void kill_dht(Dht *_Nonnull d) { free(d->nodes); free(d); }"
                    , "static int noop_handler(void *_Nonnull outer, int kind) { return outer != nullptr && kind == 0 ? 0 : 0; }"
                    ]
            okErrs <- freedErrors $ header ++
                [ "int run_ok(Top *_Nonnull t, int n) {"
                , "    Dht *d = (Dht *)calloc(1, sizeof(Dht));"
                , "    if (d == nullptr) { return -1; }"
                , "    Node *init = (Node *)malloc(sizeof(Node));"
                , "    d->nodes = init;"
                , "    t->m->dht = d;"
                , "    if (app_load(t, n) == -1) { kill_dht(t->m->dht); t->m->dht = nullptr; return -1; }"
                , "    kill_dht(t->m->dht); t->m->dht = nullptr;"
                , "    return 0;"
                , "}"
                , "int run_only_noop(Dht *_Nonnull d, int n) {"
                , "    Node *p = (Node *)malloc(sizeof(Node));"
                , "    if (p == nullptr) { return 0; }"
                , "    d->nodes = p;"
                , "    load_loop(noop_handler, d, n);"
                , "    int v = p->x;"
                , "    free(p); d->nodes = nullptr;"
                , "    return v;"
                , "}"
                ]
            okErrs `shouldBe` []
            badErrs <- freedErrors $ header ++
                [ "static int bad_handler(void *_Nonnull outer, int kind) { Dht *d = (Dht *)outer; if (kind == 1) { free(d->nodes); d->nodes = nullptr; } return 0; }"
                , "int run_bad(Dht *_Nonnull d, int n) {"
                , "    Node *p = (Node *)malloc(sizeof(Node));"
                , "    if (p == nullptr) { return 0; }"
                , "    d->nodes = p;"
                , "    load_loop(bad_handler, d, n);"
                , "    int v = p->x;"
                , "    d->nodes = nullptr;"
                , "    return v;"
                , "}"
                ]
            badErrs `shouldSatisfy` any ("deref p" `T.isInfixOf`)

        it "accepts guarded shrinks past early-return branches and lockstep zeroed load loops in safePopPairs" $ do
            let run extra = freedErrors $
                    [ "typedef struct Peer { void *_Nullable object; int id; } Peer;"
                    , "typedef struct Group { Peer *_Nullable frozen; uint32_t num_frozen; uint32_t maxfrozen; } Group;"
                    , "typedef void sort_set_cb(void *_Nonnull arr, const void *_Nonnull val);"
                    , "typedef struct Sort_Funcs { sort_set_cb *_Nonnull set_callback; } Sort_Funcs;"
                    , "static void peer_set(void *_Nonnull arr, const void *_Nonnull val) { Peer *p = (Peer *)arr; const Peer *v = (const Peer *)val; p[0] = *v; }"
                    , "static const Sort_Funcs peer_funcs = { peer_set };"
                    , "void sort_peers(void *_Nonnull arr, const Sort_Funcs *_Nonnull funcs) { funcs->set_callback(arr, arr); }"
                    , "static const Peer empty_peer = {nullptr, 0};"
                    , "static const Group empty_group = {nullptr, 0, 0};"
                    , "static void setup_group(Group *_Nonnull g) { *g = empty_group; g->maxfrozen = 4; }"
                    , "void shrink_frozen(Group *_Nonnull g) {"
                    , "    if (g->num_frozen <= g->maxfrozen) { return; }"
                    , "    if (g->maxfrozen == 0) { free(g->frozen); g->frozen = nullptr; g->num_frozen = 0; return; }"
                    , "    sort_peers(g->frozen, &peer_funcs);"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, g->maxfrozen * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->num_frozen = g->maxfrozen;"
                    , "}"
                    , "void del_frozen(Group *_Nonnull g, uint32_t idx) {"
                    , "    if (idx >= g->num_frozen || g->frozen == nullptr) { return; }"
                    , "    --g->num_frozen;"
                    , "    void *obj = g->frozen[idx].object;"
                    , "    if (g->num_frozen == 0) { free(g->frozen); g->frozen = nullptr; }"
                    , "    else {"
                    , "        if (g->num_frozen != idx) { g->frozen[idx] = g->frozen[g->num_frozen]; }"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, g->num_frozen * sizeof(Peer));"
                    , "        if (tmp != nullptr) { g->frozen = tmp; }"
                    , "    }"
                    , "    free(obj);"
                    , "}"
                    ] ++ extra
                okLoad =
                    [ "void load_ok(Group *_Nonnull g, uint32_t n) {"
                    , "    setup_group(g);"
                    , "    for (uint32_t j = 0; j < n; ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        Peer *peer = &g->frozen[j];"
                    , "        *peer = empty_peer;"
                    , "        peer->id = (int)j;"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
                badContinue =
                    [ "void load_cont(Group *_Nonnull g, uint32_t n, bool skip) {"
                    , "    setup_group(g);"
                    , "    for (uint32_t j = 0; j < n; ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        Peer *peer = &g->frozen[j];"
                    , "        *peer = empty_peer;"
                    , "        if (skip) { continue; }"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
                badNoZero =
                    [ "void load_nozero(Group *_Nonnull g, uint32_t n) {"
                    , "    for (uint32_t j = 0; j < n; ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        Peer *peer = &g->frozen[j];"
                    , "        *peer = empty_peer;"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
                badWidth =
                    [ "void load_narrow(Group *_Nonnull g, uint8_t n) {"
                    , "    setup_group(g);"
                    , "    for (uint8_t j = 0; j < n; ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        Peer *peer = &g->frozen[j];"
                    , "        *peer = empty_peer;"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
            okErrs <- run okLoad
            okErrs `shouldBe` []
            contErrs <- run badContinue
            contErrs `shouldSatisfy` (not . null)
            noZeroErrs <- run badNoZero
            noZeroErrs `shouldSatisfy` (not . null)
            widthErrs <- run badWidth
            widthErrs `shouldSatisfy` (not . null)

        it "rejects nested loop/switch break or continue and helper early returns in Counted" $ do
            let base shrinkBody extra = freedErrors $
                    [ "typedef struct Peer { void *_Nullable object; int id; } Peer;"
                    , "typedef struct Group { Peer *_Nullable frozen; uint32_t num_frozen; uint32_t maxfrozen; } Group;"
                    , "static const Peer empty_peer = {nullptr, 0};"
                    , "static const Group empty_group = {nullptr, 0, 0};"
                    , "static void push_frozen(Group *_Nonnull g) {"
                    , "    const uint32_t idx = g->num_frozen;"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, (idx + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->frozen[idx] = empty_peer;"
                    , "    ++g->num_frozen;"
                    , "}"
                    , "static void clear_frozen(Group *_Nonnull g) {"
                    , "    free(g->frozen);"
                    , "    g->frozen = nullptr;"
                    , "    g->num_frozen = 0;"
                    , "}"
                    , "void shrink_frozen(Group *_Nonnull g, bool c, int x) {"
                    , "    if (g->num_frozen <= g->maxfrozen) { return; }"
                    ] ++ shrinkBody ++
                    [ "    Peer *tmp = (Peer *)realloc(g->frozen, g->maxfrozen * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->num_frozen = g->maxfrozen;"
                    , "}"
                    , "void del_frozen(Group *_Nonnull g, uint32_t idx) {"
                    , "    if (idx >= g->num_frozen || g->frozen == nullptr) { return; }"
                    , "    --g->num_frozen;"
                    , "    void *obj = g->frozen[idx].object;"
                    , "    if (g->num_frozen == 0) { free(g->frozen); g->frozen = nullptr; }"
                    , "    else {"
                    , "        if (g->num_frozen != idx) { g->frozen[idx] = g->frozen[g->num_frozen]; }"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, g->num_frozen * sizeof(Peer));"
                    , "        if (tmp != nullptr) { g->frozen = tmp; }"
                    , "    }"
                    , "    free(obj);"
                    , "}"
                    ] ++ extra
                okNestedReturn =
                    [ "    for (int i = 0; i < 1; ++i) { if (c) { g->maxfrozen = 100; return; } }"
                    ]
                badLoopBreakRp =
                    [ "    for (int i = 0; i < 1; ++i) { if (c) { g->maxfrozen = 100; break; } }"
                    ]
                badLoopBreakCnt =
                    [ "    for (int i = 0; i < 1; ++i) { if (c) { clear_frozen(g); break; } }"
                    ]
                badLoopContinue =
                    [ "    for (int i = 0; i < 1; ++i) { if (c) { g->maxfrozen = 100; continue; } }"
                    ]
                badSwitchBreak =
                    [ "    switch (x) { case 1: { if (c) { g->maxfrozen = 100; break; } break; } default: { break; } }"
                    ]
                badHelperReturn =
                    [ "static void setup_bad(Group *_Nonnull g, bool flag) {"
                    , "    *g = empty_group;"
                    , "    g->maxfrozen = 4;"
                    , "    if (flag) { push_frozen(g); return; }"
                    , "}"
                    , "void load_bad(Group *_Nonnull g, uint32_t n, bool flag) {"
                    , "    setup_bad(g, flag);"
                    , "    for (uint32_t j = 0; j < n; ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        g->frozen[j] = empty_peer;"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
                badLoopCond =
                    [ "static uint32_t bump_limit(Group *_Nonnull g, uint32_t n) { push_frozen(g); return n; }"
                    , "void load_cond(Group *_Nonnull g, uint32_t n) {"
                    , "    *g = empty_group;"
                    , "    for (uint32_t j = 0; j < bump_limit(g, n); ++j) {"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, (j + 1) * sizeof(Peer));"
                    , "        if (tmp == nullptr) { return; }"
                    , "        g->frozen = tmp;"
                    , "        g->frozen[j] = empty_peer;"
                    , "        ++g->num_frozen;"
                    , "    }"
                    , "}"
                    ]
                badGuardCond =
                    [ "static bool bump_max(Group *_Nonnull g) { g->maxfrozen = 100; return false; }"
                    , "void shrink_cond(Group *_Nonnull g) {"
                    , "    if (g->num_frozen <= g->maxfrozen || bump_max(g)) { return; }"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, g->maxfrozen * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->num_frozen = g->maxfrozen;"
                    , "}"
                    ]
                badGotoLabel =
                    [ "void shrink_goto(Group *_Nonnull g) {"
                    , "    if (g->num_frozen <= g->maxfrozen) { goto DONE; DONE: g->maxfrozen = 100; }"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, g->maxfrozen * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->num_frozen = g->maxfrozen;"
                    , "}"
                    ]
            okErrs <- base okNestedReturn []
            okErrs `shouldBe` []
            loopBreakRpErrs <- base badLoopBreakRp []
            loopBreakRpErrs `shouldSatisfy` (not . null)
            loopBreakCntErrs <- base badLoopBreakCnt []
            loopBreakCntErrs `shouldSatisfy` (not . null)
            loopContErrs <- base badLoopContinue []
            loopContErrs `shouldSatisfy` (not . null)
            switchBreakErrs <- base badSwitchBreak []
            switchBreakErrs `shouldSatisfy` (not . null)
            helperRetErrs <- base [] badHelperReturn
            helperRetErrs `shouldSatisfy` (not . null)
            loopCondErrs <- base [] badLoopCond
            loopCondErrs `shouldSatisfy` (not . null)
            guardCondErrs <- base [] badGuardCond
            guardCondErrs `shouldSatisfy` (not . null)
            gotoLabelErrs <- base [] badGotoLabel
            gotoLabelErrs `shouldSatisfy` (not . null)

        it "tracks popped swap-and-pop transfers and sentinel return bounds across callers" $ do
            let base =
                    [ "typedef struct Peer { void *_Nullable object; int id; } Peer;"
                    , "typedef struct Group { Peer *_Nullable frozen; uint32_t num_frozen; Peer *_Nullable peers; uint32_t num_peers; } Group;"
                    , "static const Peer empty_peer = {nullptr, 0};"
                    , "void push_frozen(Group *_Nonnull g, int id) {"
                    , "    if (g->num_frozen >= 1000) { return; }"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, (g->num_frozen + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    g->frozen[g->num_frozen] = empty_peer;"
                    , "    g->frozen[g->num_frozen].id = id;"
                    , "    ++g->num_frozen;"
                    , "}"
                    , "void push_peer(Group *_Nonnull g, int id, void *_Nullable obj) {"
                    , "    if (g->num_peers >= 1000) { return; }"
                    , "    Peer *tmp = (Peer *)realloc(g->peers, (g->num_peers + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->peers = tmp;"
                    , "    g->peers[g->num_peers] = empty_peer;"
                    , "    g->peers[g->num_peers].id = id;"
                    , "    g->peers[g->num_peers].object = obj;"
                    , "    ++g->num_peers;"
                    , "}"
                    , "static int find_frozen(const Group *_Nonnull g, int id) {"
                    , "    for (uint32_t i = 0; i < g->num_frozen; ++i) { if (g->frozen[i].id == id) { return (int)i; } }"
                    , "    return -1;"
                    , "}"
                    , "static int find_peer(const Group *_Nonnull g, int id) {"
                    , "    for (uint32_t i = 0; i < g->num_peers; ++i) { if (g->peers[i].id == id) { return (int)i; } }"
                    , "    return -1;"
                    , "}"
                    , "static bool delete_frozen(Group *_Nonnull g, uint32_t idx) {"
                    , "    if (idx >= g->num_frozen || g->frozen == nullptr) { return false; }"
                    , "    --g->num_frozen;"
                    , "    if (g->num_frozen == 0) { free(g->frozen); g->frozen = nullptr; }"
                    , "    else {"
                    , "        if (g->num_frozen != idx) { g->frozen[idx] = g->frozen[g->num_frozen]; }"
                    , "        Peer *tmp = (Peer *)realloc(g->frozen, g->num_frozen * sizeof(Peer));"
                    , "        if (tmp != nullptr) { g->frozen = tmp; }"
                    , "    }"
                    , "    return true;"
                    , "}"
                    , "static bool delpeer(Group *_Nonnull g, int idx) {"
                    , "    if (idx < 0 || (uint32_t)idx >= g->num_peers || g->peers == nullptr) { return false; }"
                    , "    --g->num_peers;"
                    , "    void *obj = g->peers[idx].object;"
                    , "    if (g->num_peers == 0) { free(g->peers); g->peers = nullptr; }"
                    , "    else {"
                    , "        if (g->num_peers != (uint32_t)idx) { g->peers[idx] = g->peers[g->num_peers]; }"
                    , "        Peer *tmp = (Peer *)realloc(g->peers, g->num_peers * sizeof(Peer));"
                    , "        if (tmp != nullptr) { g->peers = tmp; }"
                    , "    }"
                    , "    free(obj);"
                    , "    return true;"
                    , "}"
                    , "static int note_active(Group *_Nonnull g, int id) {"
                    , "    const int pi = find_peer(g, id);"
                    , "    if (pi != -1) { return pi; }"
                    , "    const int fi = find_frozen(g, id);"
                    , "    if (fi == -1 || g->frozen == nullptr) { return -1; }"
                    , "    if (g->num_peers >= 2147483647) { return -1; }"
                    , "    Peer *tmp = (Peer *)realloc(g->peers, (g->num_peers + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return -1; }"
                    , "    const uint32_t thawed = g->num_peers;"
                    , "    g->peers = tmp;"
                    , "    g->peers[thawed] = g->frozen[fi];"
                    , "    ++g->num_peers;"
                    , "    delete_frozen(g, (uint32_t)fi);"
                    , "    return (int)thawed;"
                    , "}"
                    , "static int addpeer_ok(Group *_Nonnull g, int id, int other, bool fresh) {"
                    , "    const int pi = fresh ? note_active(g, id) : find_peer(g, id);"
                    , "    if (pi != -1) { return pi; }"
                    , "    const int oi = find_peer(g, other);"
                    , "    if (oi >= 0) { delpeer(g, oi); }"
                    , "    return -1;"
                    , "}"
                    ]
                okProg = base ++
                    [ "int pub_add(Group *_Nonnull g, int id, int other, bool fresh) {"
                    , "    return addpeer_ok(g, id, other, fresh);"
                    , "}"
                    , "void pub_kill(Group *_Nonnull g, int id, bool ignore) {"
                    , "    const int idx = ignore ? find_peer(g, id) : note_active(g, id);"
                    , "    if (idx == -1) { return; }"
                    , "    delpeer(g, idx);"
                    , "}"
                    , "void pub_new_peer(Group *_Nonnull g, int id, int id2, int other, bool ignore) {"
                    , "    const int idx = ignore ? find_peer(g, id) : note_active(g, id);"
                    , "    if (idx == -1) { return; }"
                    , "    addpeer_ok(g, id2, other, true);"
                    , "}"
                    , "void pub_loop_add(Group *_Nonnull g, int n, int id, int other) {"
                    , "    for (int i = 0; i < n; ++i) {"
                    , "        const int pi = addpeer_ok(g, id, other, false);"
                    , "        if (pi == -1) { return; }"
                    , "    }"
                    , "}"
                    , "void pub_loop_thaw_kill(Group *_Nonnull g, int n, int id) {"
                    , "    for (int i = 0; i < n; ++i) {"
                    , "        const int pi = note_active(g, id);"
                    , "        if (pi != -1) { delpeer(g, pi); }"
                    , "    }"
                    , "}"
                    , "void pub_loop_add_fresh(Group *_Nonnull g, int n, int id, int other) {"
                    , "    for (int i = 0; i < n; ++i) {"
                    , "        addpeer_ok(g, id, other, true);"
                    , "    }"
                    , "}"
                    ]
                badNoPop = base ++
                    [ "static int copy_without_pop(Group *_Nonnull g, int id) {"
                    , "    const int fi = find_frozen(g, id);"
                    , "    if (fi == -1 || g->frozen == nullptr || g->num_peers >= 2147483647) { return -1; }"
                    , "    Peer *tmp = (Peer *)realloc(g->peers, (g->num_peers + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return -1; }"
                    , "    const uint32_t k = g->num_peers;"
                    , "    g->peers = tmp;"
                    , "    g->peers[k] = g->frozen[fi];"
                    , "    ++g->num_peers;"
                    , "    return (int)k;"
                    , "}"
                    , "void bad_kill(Group *_Nonnull g, int id) {"
                    , "    const int idx = copy_without_pop(g, id);"
                    , "    if (idx == -1) { return; }"
                    , "    delpeer(g, idx);"
                    , "}"
                    ]
                badSaved = base ++
                    [ "void sink(void *_Nullable p) { if (p != nullptr) { free(p); } }"
                    , "void bad_saved(Group *_Nonnull g, int id) {"
                    , "    if (g->frozen == nullptr || g->num_frozen == 0) { return; }"
                    , "    void *saved = g->frozen[0].object;"
                    , "    const int idx = note_active(g, id);"
                    , "    if (idx == -1) { return; }"
                    , "    delpeer(g, idx);"
                    , "    sink(saved);"
                    , "}"
                    , "void bad_loop_saved(Group *_Nonnull g, int n, int id) {"
                    , "    void *leaked = nullptr;"
                    , "    for (int i = 0; i < n; ++i) {"
                    , "        const int idx = note_active(g, id);"
                    , "        if (idx != -1 && g->peers != nullptr) {"
                    , "            leaked = g->peers[idx].object;"
                    , "            delpeer(g, idx);"
                    , "        }"
                    , "    }"
                    , "    sink(leaked);"
                    , "}"
                    ]
                badDupSlot = base ++
                    [ "void bad_dup(Group *_Nonnull g, int id, void *_Nonnull q) {"
                    , "    if (g->frozen == nullptr || g->num_frozen < 2) { return; }"
                    , "    g->frozen[0].object = q;"
                    , "    g->frozen[1].object = q;"
                    , "    const int idx = note_active(g, id);"
                    , "    if (idx == -1) { return; }"
                    , "    delpeer(g, idx);"
                    , "}"
                    ]
                badWrap = base ++
                    [ "static int copy_unbounded(Group *_Nonnull g, int id) {"
                    , "    const int fi = find_frozen(g, id);"
                    , "    if (fi == -1 || g->frozen == nullptr) { return -1; }"
                    , "    Peer *tmp = (Peer *)realloc(g->peers, (g->num_peers + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return -1; }"
                    , "    const uint32_t k = g->num_peers;"
                    , "    g->peers = tmp;"
                    , "    g->peers[k] = g->frozen[fi];"
                    , "    ++g->num_peers;"
                    , "    return (int)k;"
                    , "}"
                    , "int bad_wrap_add(Group *_Nonnull g, int id, int other, bool fresh) {"
                    , "    const int pi = fresh ? copy_unbounded(g, id) : find_peer(g, id);"
                    , "    if (pi != -1) { return pi; }"
                    , "    const int oi = find_peer(g, other);"
                    , "    if (oi >= 0) { delpeer(g, oi); }"
                    , "    return -1;"
                    , "}"
                    ]
            okErrs <- freedErrors okProg
            okErrs `shouldBe` []
            noPopErrs <- freedErrors badNoPop
            noPopErrs `shouldSatisfy` any ("frozen[*].object" `T.isInfixOf`)
            savedErrs <- freedErrors badSaved
            savedErrs `shouldSatisfy` any ("saved" `T.isInfixOf`)
            savedErrs `shouldSatisfy` any ("leaked" `T.isInfixOf`)
            dupErrs <- freedErrors badDupSlot
            dupErrs `shouldSatisfy` any ("frozen[1].object" `T.isInfixOf`)
            wrapErrs <- freedErrors badWrap
            wrapErrs `shouldSatisfy` any ("frozen[*].object" `T.isInfixOf`)

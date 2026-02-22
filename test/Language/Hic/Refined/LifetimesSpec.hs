{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.LifetimesSpec (spec) where

import           Control.Exception                        (evaluate)
import qualified Data.Set                                 as Set
import           Data.Text                                (Text)
import qualified Data.Text                                as T
import           Language.Hic.Core.Errors                 (ErrorInfo (..),
                                                           NullUse (..),
                                                           TypeError (..))
import           Language.Hic.Refined.BufferSize          (World (..),
                                                           analyseBufferSizes,
                                                           analyseBufferSizesWith)
import           Language.Hic.Refined.BufferSize.Paths    (Step (..))
import           Language.Hic.Refined.Lifetimes           (checkLifetimes)
import           Language.Hic.Refined.Lifetimes.Summaries (collapseLeaves)
import           Language.Hic.Refined.Lifetimes.Types     (Leaves (..),
                                                           Pointer (..),
                                                           Root (..))
import           Language.Hic.Refined.Nullability         (analyseNullability)
import           Language.Hic.TestUtils                   (mustParseNodes)
import           System.Timeout                           (timeout)
import           Test.Hspec

-- | Runs lifetime checking on a single file and returns the formatted error
-- descriptions (for example, @"deref p"@ for dereferencing a freed pointer).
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
describe' (FreedInside what) = "inside " <> what
describe' (FreesAsValue f) = "as value " <> f
describe' (LeftFreed what f) = "left " <> f <> " " <> what
describe' (FreedOnList what _) = "on list " <> what
describe' (BreaksList what _ _) = "breaks " <> what
describe' (BreaksCount what _ _ _ how) = "count " <> T.pack (show how) <> " " <> what
describe' e = T.pack (show e)

-- | Like 'freedErrors', for several files and a known set of outside callers.
freedErrorsWith :: HasCallStack => World -> [(FilePath, [Text])] -> IO [Text]
freedErrorsWith world files = do
    parsed <- traverse (traverse mustParseNodes) files
    let sizes = analyseBufferSizesWith world parsed
    return [ describe' (errType ei) | ei <- checkLifetimes sizes (analyseNullability sizes parsed) parsed ]

shouldReport :: HasCallStack => [Text] -> [Text] -> Expectation
shouldReport code expected = freedErrors code >>= (`shouldMatchList` expected)

spec :: Spec
spec = describe "Lifetimes" $ do
    describe "within a function" $ do
        it "reports a pointer used after it's freed" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p) { free(p); *p = 1; }"
            ] `shouldReport` ["deref p"]

        it "reports it where another block has a number of that name" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull q, int k) { if (k > 3) { int *p = q; free(p); return *p; } int p = 1; return p; }"
            ] `shouldReport` ["deref p"]

        it "reports a use-after-free when a parameter shadows its enclosing function" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Box { int v; } Box;"
            , "typedef struct Mem { Box *_Nullable buf; int n; } Mem;"
            , "typedef Box *_Nullable get_cb(const Mem *_Nonnull m);"
            , "static Box *_Nullable mine(const Mem *_Nonnull m) { return m->buf; }"
            , "static void drop(Mem *_Nonnull m, get_cb *_Nonnull g) { Box *b = g(m); free(b); m->buf = nullptr; }"
            , "static int go(Mem *_Nonnull m, get_cb *_Nonnull g) { const Box *k = m->buf; if (k == nullptr) { return 0; } drop(m, g); return k->v; }"
            , "int f(Mem *_Nonnull m) { return go(m, mine); }"
            , "int g(Mem *_Nonnull m, get_cb *_Nonnull g) { return go(m, g); }"
            ] `shouldReport` ["deref k"]

        it "reports it where a macro frees it" $
            [ "void free(void *_Nullable p);"
            , "#define DROP(x) do { free(x); } while (0)"
            , "void f(int *_Nonnull p) { DROP(p); *p = 1; }"
            ] `shouldReport` ["deref p"]

        it "reports it where a macro with more arguments frees it" $
            [ "void free(void *_Nullable p);"
            , "void note(int n);"
            , "#define DROP(x, ...) do { free(x); note(__VA_ARGS__); } while (0)"
            , "void f(int *_Nonnull p) { DROP(p, 1); *p = 1; }"
            ] `shouldReport` ["deref p"]

        it "reports it where the argument has a comment" $ do
            [ "void free(void *_Nullable p);"
                , "void f(int *_Nonnull p) { free(/* list */ p); *p = 1; }"
                ] `shouldReport` ["deref p"]
            [ "void free(void *_Nullable p);"
                , "static void drop(int *_Nullable p) { free(p); }"
                , "void f(int *_Nonnull p) { drop(/* list */ p); *p = 1; }"
                ] `shouldReport` ["deref p"]

        it "reports a freed pointer that a return in a macro leaves" $
            [ "void free(void *_Nullable p);"
            , "#define BAIL(c) do { if (c) { return -1; } } while (0)"
            , "typedef struct Foo { int *_Nullable d; } Foo;"
            , "int f(Foo *_Nonnull b, int k) { free(b->d); BAIL(k > 3); b->d = nullptr; return 0; }"
            ] `shouldReport` ["left f b->d"]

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
        it "knows that opus frees the decoder it destroys" $
            [ "typedef struct Session { OpusDecoder *_Nonnull decoder; } Session;"
            , "void replace(Session *_Nonnull s, OpusDecoder *_Nonnull decoder) { opus_decoder_destroy(s->decoder); s->decoder = decoder; }"
            , "void forget(Session *_Nonnull s) { opus_decoder_destroy(s->decoder); }"
            ] `shouldReport` ["left forget s->decoder"]

        it "accepts freeing a list node by node" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Node { struct Node *_Nullable next; int x; } Node;"
            , "typedef struct Holder { Node *_Nullable first; } Holder;"
            , "void f(Holder *_Nonnull h) { Node *n = h->first; while (n != nullptr) { Node *next = n->next; free(n); n = next; } h->first = nullptr; }"
            ] `shouldReport` []

        it "tells objects of a list's nodes apart by the fields they're reached through" $
            [ "struct Rtp { char *part; };"
            , "struct Call { struct Rtp *audio; struct Rtp *video; int id; struct Call *next; };"
            , "struct Av { struct Call *calls; };"
            , "void stop(struct Call *call) {"
            , "  free(call->audio->part);"
            , "  free(call->audio);"
            , "  call->audio = nullptr;"
            , "  free(call->video->part);"
            , "  free(call->video);"
            , "  call->video = nullptr;"
            , "}"
            , "void end(struct Av *av, int id) {"
            , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
            , "    if (it->id == id) { stop(it); return; }"
            , "  }"
            , "}"
            ] `shouldReport` []

        it "reports the part of a node that a call frees and leaves there" $
            [ "struct Rtp { char *part; };"
            , "struct Call { struct Rtp *audio; struct Rtp *video; int id; struct Call *next; };"
            , "struct Av { struct Call *calls; };"
            , "void stop(struct Call *call) {"
            , "  free(call->audio->part);"
            , "  free(call->video->part);"
            , "  free(call->video);"
            , "  call->video = nullptr;"
            , "}"
            , "void end(struct Av *av, int id) {"
            , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
            , "    if (it->id == id) { stop(it); return; }"
            , "  }"
            , "}"
            ] `shouldReport` ["left stop call->audio->part"]

        it "reports the part of a node that a call frees through another field" $
            [ "struct Rtp { char *part; };"
            , "struct Call { struct Rtp *audio; struct Rtp *video; int id; struct Call *next; };"
            , "struct Av { struct Call *calls; };"
            , "void stop(struct Call *call) {"
            , "  free(call->video->part);"
            , "  free(call->video);"
            , "  call->video = nullptr;"
            , "}"
            , "void end(struct Av *av, int id) {"
            , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
            , "    if (it->id == id) { it->video = it->audio; stop(it); return; }"
            , "  }"
            , "}"
            ] `shouldReport` ["left end av->calls->next->audio", "left end av->calls->audio", "left end (*av->calls->next)->audio"]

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

        it "takes a node out of a list linked both ways if a callee of the callee does" $
            [ "void *calloc(size_t n, size_t size);"
            , "struct Call { int id; struct Call *next; struct Call *prev; };"
            , "struct Av { struct Call *calls; };"
            , "void add(struct Av *av) {"
            , "  struct Call *call = (struct Call *)calloc(1, sizeof(struct Call));"
            , "  if (call == nullptr) { return; }"
            , "  call->prev = nullptr;"
            , "  call->next = av->calls;"
            , "  if (av->calls != nullptr) { av->calls->prev = call; }"
            , "  av->calls = call;"
            , "}"
            , "static void take_out(struct Av *av, struct Call *call) {"
            , "  if (call->prev != nullptr) { call->prev->next = call->next; } else { av->calls = call->next; }"
            , "  if (call->next != nullptr) { call->next->prev = call->prev; }"
            , "  free(call);"
            , "}"
            , "static void drop(struct Av *av, struct Call *call) { take_out(av, call); }"
            , "void end(struct Av *av, int id) {"
            , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
            , "    if (it->id == id) { drop(av, it); return; }"
            , "  }"
            , "}"
            ] `shouldReport` []

        it "reports a list whose node a callee may also free without taking it out" $ do
            errs <- freedErrors $
                [ "void *calloc(size_t n, size_t size);"
                , "struct Call { int id; struct Call *next; struct Call *prev; };"
                , "struct Av { struct Call *calls; };"
                , "void add(struct Av *av) {"
                , "  struct Call *call = (struct Call *)calloc(1, sizeof(struct Call));"
                , "  if (call == nullptr) { return; }"
                , "  call->prev = nullptr;"
                , "  call->next = av->calls;"
                , "  if (av->calls != nullptr) { av->calls->prev = call; }"
                , "  av->calls = call;"
                , "}"
                , "static void take_out(struct Av *av, struct Call *call) {"
                , "  if (call->prev != nullptr) { call->prev->next = call->next; } else { av->calls = call->next; }"
                , "  if (call->next != nullptr) { call->next->prev = call->prev; }"
                , "  free(call);"
                , "}"
                , "static void drop(struct Av *av, struct Call *call) { if (call->id == 1) { free(call); } else { take_out(av, call); } }"
                , "void end(struct Av *av, int id) {"
                , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
                , "    if (it->id == id) { drop(av, it); return; }"
                , "  }"
                , "}"
                ]
            errs `shouldContain` ["left end av->calls"]

        it "reports a list whose node a callee takes out of another list" $ do
            errs <- freedErrors $
                [ "void *calloc(size_t n, size_t size);"
                , "struct Call { int id; struct Call *next; struct Call *prev; };"
                , "struct Av { struct Call *calls; };"
                , "void add(struct Av *av) {"
                , "  struct Call *call = (struct Call *)calloc(1, sizeof(struct Call));"
                , "  if (call == nullptr) { return; }"
                , "  call->prev = nullptr;"
                , "  call->next = av->calls;"
                , "  if (av->calls != nullptr) { av->calls->prev = call; }"
                , "  av->calls = call;"
                , "}"
                , "static void take_out(struct Av *av, struct Call *call) {"
                , "  if (call->prev != nullptr) { call->prev->next = call->next; } else { av->calls = call->next; }"
                , "  if (call->next != nullptr) { call->next->prev = call->prev; }"
                , "  free(call);"
                , "}"
                , "static void drop(struct Av *av, struct Av *other, struct Call *call) { if (av->calls == nullptr) { return; } take_out(other, call); }"
                , "void end(struct Av *av, struct Av *other, int id) {"
                , "  for (struct Call *it = av->calls; it != nullptr; it = it->next) {"
                , "    if (it->id == id) { drop(av, other, it); return; }"
                , "  }"
                , "}"
                ]
            errs `shouldContain` ["left end av->calls"]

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
            ] `shouldReport` ["left handle sv->cons[i].last->next"]

        it "takes no queue where the pointer to what holds the last node changes on the way" $
            [ "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull a, Conn *_Nonnull b) { Conn *c = a; Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; c = b; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static int write(Conn *_Nonnull c, Conn *_Nonnull d) { if (send(c) == -1) { return add(c, d) ? 1 : 0; } return 1; }"
            , "typedef struct Server { Conn *_Nullable cons; uint32_t n; } Server;"
            , "void touch(Server *_Nonnull sv);"
            , "int handle(Server *_Nonnull sv, uint32_t i, uint32_t k) { touch(sv); if (sv->cons == nullptr || i >= sv->n || k >= sv->n) { return -1; } return write(&sv->cons[i], &sv->cons[k]); }"
            ] `shouldReport` ["left handle sv->cons[i].last->next"]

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
            ] `shouldReport` ["use add c->last", "left handle sv->cons[i].last"]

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
            ] `shouldReport` ["breaks c->last"]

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
            ] `shouldReport` ["breaks k->kept"]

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
            ] `shouldReport` ["deref d", "left f items->data"]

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
            ] `shouldReport` ["deref d", "left f items->data"]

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
            ] `shouldReport` ["deref d", "left f s->items->data"]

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

        let owned kill =
                [ "void free(void *_Nullable p);"
                , "typedef struct DHT { int x; } DHT;"
                , "typedef struct Onion { DHT *_Nonnull dht; int y; } Onion;"
                , "typedef struct Mess { DHT *_Nullable dht; Onion *_Nullable onion; } Mess;"
                , "static Onion *_Nullable new_onion(DHT *_Nonnull dht) { Onion *onion = (Onion *)calloc(1, sizeof(Onion)); if (onion == nullptr) { return nullptr; } onion->dht = dht; return onion; }"
                , "static void kill_onion(Onion *_Nonnull onion) { onion->dht->x = 0; free(onion); }"
                , "static void use_onion(Onion *_Nonnull onion) { onion->y = 0; }"
                , "Mess *_Nullable new_mess(DHT *_Nonnull dht) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } m->dht = dht; m->onion = new_onion(m->dht); return m; }"
                , "void kill_mess(Mess *_Nonnull m) { if (m->onion == nullptr) { return; } " <> kill <> " free(m); }"
                ]
        it "reports an object freed before a call that uses it through another object" $
            owned "free(m->dht); kill_onion(m->onion);" `shouldReport` ["use kill_onion m->onion->dht"]

        it "accepts an object freed after the calls that use it through another object" $
            owned "kill_onion(m->onion); free(m->dht);" `shouldReport` []

        it "accepts a call that doesn't use the freed object it can reach" $
            owned "free(m->dht); use_onion(m->onion); free(m->onion);" `shouldReport` []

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
    -- recognises it as a known library function.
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

        it "reports a pointer used after its backing array is reallocated through an alias" $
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
            ] `shouldReport` ["left kill_dht dht->net->handlers[2].object"]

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
            ] `shouldReport` ["left kill_dht dht->net->handlers[2].object"]

        it "excludes the registration path when a constructor returns null" $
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
            ] `shouldReport` ["left kill_dht dht->net->handlers[1].object"]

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
            ] `shouldReport` ["left kill_server s->onion->callback_object"]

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

        it "knows zeroing a chat struct with empty_chat clears its own fields, including conns" $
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
            ] `shouldReport` ["count NotCounted get_watch()", "count Lost n->watch"]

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
            ] `shouldReport` ["breaks m->friends[f].first->..->next"]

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
            ] `shouldReport` ["deref b->items[0].data", "left stale b->items->data"]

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

    describe "singly linked lists" $ do
        let slist takeOut gone extra =
                [ "void free(void *_Nullable p);"
                , "typedef struct Node { struct Node *_Nullable next; int id; int *_Nullable in; } Node;"
                , "typedef struct List { Node *_Nullable first; int count; } List;"
                , "Node *_Nullable add(List *_Nonnull l) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->next = l->first; l->first = n; return n; }"
                , "static Node *_Nullable find(const List *_Nonnull l, int id) { Node *n = l->first; while (n != nullptr && n->id != id) { n = n->next; } return n; }"
                , "int close_node(List *_Nonnull l, int id) { Node *n = find(l, id); if (n == nullptr) { return -1; } " <> takeOut <> " --l->count; " <> gone <> " return 0; }"
                , "void kill_list(List *_Nonnull l) { while (l->first != nullptr) { close_node(l, l->first->id); } }"
                ] ++ extra
            takeN = "if (n == l->first) { l->first = n->next; } else { Node *previous = l->first; while (previous->next != n) { previous = previous->next; } previous->next = n->next; }"
            slistBroken =
                [ "left close_node l->first"
                , "left close_node l->first->next"
                , "left close_node l->first->next->next"
                , "left close_node (*l->first->next)->next"
                , "use close_node l->first"
                , "use close_node l->first->next"
                , "use close_node l->first->next->next"
                , "use close_node (*l->first)->next"
                , "deref l->first"
                , "left kill_list (*l->first)->next"
                , "left kill_list l->first->next->next"
                ]

        it "takes a node out of the list before it's freed" $
            slist takeN "free(n->in); free(n);" [] `shouldReport` []

        it "reports a node used after it was taken out and freed" $
            slist takeN "free(n->in); free(n); l->count = n->id;" [] `shouldReport` ["deref n"]

        it "reports another pointer to a node that was taken out and freed" $
            slist ("Node *other = n; " <> takeN) "free(n->in); free(n); l->count = other->id;" [] `shouldReport` ["deref other"]

        it "reports a node the caller still has after a call that may have freed it" $ do
            let holds kept = slist takeN "free(n->in); free(n);"
                    [ "int hold(List *_Nonnull l) { if (l->first == nullptr) { return 0; } Node *kept = " <> kept <> "; if (kept == nullptr) { return 0; } close_node(l, 1); return kept->id; }" ]
            holds "l->first" `shouldReport` ["deref kept"]
            holds "l->first->next" `shouldReport` ["deref kept"]
            holds "find(l, 1)" `shouldReport` ["deref kept"]

        it "reports the third node and later ones too" $ do
            let holds n = slist takeN "free(n->in); free(n);"
                    [ "int hold(List *_Nonnull l) { Node *kept = l->first; " <> T.replicate n "if (kept == nullptr) { return 0; } kept = kept->next; " <> "if (kept == nullptr) { return 0; } close_node(l, 1); return kept->id; }" ]
            holds 2 `shouldReport` ["deref kept"]
            holds 3 `shouldReport` ["deref kept"]

        it "reports a node the caller still has where the call reaches it through many structs" $ do
            let levels = ["Net", "Conn", "Lv1", "Lv2", "Lv3", "Lv4", "Lv5"]
                down n = T.replicate n "->down"
                deep body = slist takeN "free(n->in); free(n);" $
                    "typedef struct Net { void *_Nonnull obj; } Net;"
                    : [ "typedef struct " <> x <> " { " <> y <> " *_Nonnull down; int *_Nullable item; } " <> x <> ";" | (y, x) <- zip levels (drop 1 levels) ]
                    ++ "void close0(const Net *_Nonnull x) { close_node((List *)x->obj, 1); }"
                    : [ "void close" <> T.pack (show k) <> "(" <> x <> " *_Nonnull x) { close" <> T.pack (show (k - 1)) <> "(x->down); }" | (k, x) <- zip [1 :: Int ..] (drop 1 levels) ]
                    ++ [ "int top(Lv5 *_Nonnull e) { " <> body <> " }" ]
                list = "const List *l = (const List *)e" <> down 6 <> "->obj; "
            deep (list <> "Node *kept = l->first; if (kept == nullptr) { return 0; } close6(e); return kept->id;") `shouldReport` ["deref kept"]
            deep (list <> "if (l->first == nullptr) { return 0; } const int *kept = l->first->in; if (kept == nullptr) { return 0; } close6(e); return *kept;") `shouldReport` ["deref kept"]
            deep ("close6(e); if (e->down->item == nullptr || e" <> down 5 <> "->item == nullptr) { return 0; } return *e->down->item + *e" <> down 5 <> "->item;") `shouldReport` []

        it "reports the data of a node freed twice" $
            slist takeN "free(n->in); free(n->in); free(n);" [] `shouldReport` ["free#1 n->in"]

        it "keeps the marks where the node isn't taken out" $
            slist "" "free(n->in); free(n);" [] `shouldReport`
                ["left close_node l->first", "left close_node l->first->next", "use close_node l->first", "use close_node l->first->next", "deref l->first"]

        it "keeps the marks where the next node is freed instead of the data" $
            slist takeN "free(n->next); free(n);" [] `shouldReport` ["free#1 n", "breaks l->first", "breaks l->first->..->next"]

        it "takes another change of the list before the free" $
            slist takeN "free(n->in); add(l); free(n);" [] `shouldReport` []

        it "keeps the marks where another function links a node again" $
            slist takeN "free(n->in); free(n);"
                ["void again(List *_Nonnull l, Node *_Nonnull n) { n->next = l->first; l->first = n; }"] `shouldReport` slistBroken

    describe "callbacks that may fail before they keep an object" $ do
        let backends result =
                [ "typedef struct Watch { int id; int events; } Watch;"
                , "typedef bool add_cb(void *_Nonnull self, Watch *_Nonnull w, int id);"
                , "typedef struct Funcs { add_cb *_Nonnull add; } Funcs;"
                , "typedef struct Ev { const Funcs *_Nonnull funcs; void *_Nonnull self; } Ev;"
                , "typedef struct Sock { struct Sock *_Nullable next; int id; Watch *_Nullable watch; } Sock;"
                , "typedef struct Mach { Sock *_Nullable socks; } Mach;"
                , "typedef struct Fds { int n; } Fds;"
                , "static Sock *_Nullable find(const Mach *_Nonnull m, int id) { Sock *s = m->socks; while (s != nullptr && s->id != id) { s = s->next; } return s; }"
                , "static bool mach_add(void *_Nonnull self, Watch *_Nonnull w, int id) { Mach *m = (Mach *)self; Sock *s = find(m, id); if (s == nullptr) { return false; } s->watch = w; return " <> result <> "; }"
                , "static bool fd_add(void *_Nonnull self, Watch *_Nonnull w, int id) { Fds *f = (Fds *)self; if (f->n > 5) { return false; } ++f->n; return true; }"
                , "static const Funcs mach_funcs = {mach_add};"
                , "static const Funcs fd_funcs = {fd_add};"
                , "Ev *_Nullable ev_mach(Mach *_Nonnull m) { Ev *e = (Ev *)calloc(1, sizeof(Ev)); if (e == nullptr) { return nullptr; } e->funcs = &mach_funcs; e->self = m; return e; }"
                , "Ev *_Nullable ev_fds(Fds *_Nonnull f) { Ev *e = (Ev *)calloc(1, sizeof(Ev)); if (e == nullptr) { return nullptr; } e->funcs = &fd_funcs; e->self = f; return e; }"
                , "Watch *_Nullable watch_new(Ev *_Nonnull e, int id) { Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->id = id; if (!e->funcs->add(e->self, w, id)) { free(w); return nullptr; } return w; }"
                ]
        it "lets the caller free the object when one of several backends fails" $
            backends "true" `shouldReport` []

        it "reports an object that a backend keeps although it fails" $
            freedErrors (backends "w->id > 3") >>= (`shouldSatisfy` any ("e->self->socks->watch" `T.isInfixOf`))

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
            queueBroken = ["use add c->last", "left handle sv->cons[i].last"]

        it "takes a queue that lets go of all other nodes" $
            queueProg queueSend
                "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; if (p != nullptr) { c->first = n; } return true; }"
                [] `shouldReport` []

        it "reports a queue where the last node isn't the last any more" $
            queueProg queueSend
                "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; if (p != nullptr) { c->last = p; } return true; }"
                [] `shouldReport` ["left handle sv->cons[i].last->next"]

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
                    , "use add c->last"
                    , "left write (*c->first->next)->next"
                    , "left handle sv->cons[i].last"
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

        let countedBox = countedBoxWith "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            countedBoxWith freeFn addFn delFn extra =
                [ "typedef struct Item { int *_Nullable data; int used; } Item;"
                , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
                , "static const Item empty_item = {nullptr};"
                , freeFn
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

        it "rejects a counted array trim loop with a counter that wraps before the count" $
            countedBoxWith "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint8_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
                boxAdd boxDel [] `shouldReport` ["left box_del b->items[*].data"]

        it "rejects a counted array incremented twice by a macro after one store" $ do
            errs <- freedErrors (countedBox
                "#define GROW_TWO(b) do { const uint32_t k = b->num_items; b->items[k] = empty_item; ++b->num_items; ++b->num_items; } while (0)\nint box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 2)) { free(data); return -1; } const uint32_t at = b->num_items; GROW_TWO(b); b->items[at].data = data; b->items[at].used = 1; return (int)at; }"
                boxDel [])
            errs `shouldSatisfy` elem "left box_del b->items[*].data"

        it "accepts a counted array trim loop guarded by i != 0" $
            countedBox boxAdd
                "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i != 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
                [] `shouldReport` []

        it "does not exempt a reallocated flagged-list node as off-list" $
            flist flistDel
                "void ev_sweep(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Ev_Watch *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
                [ "void bad(Ev_Watch *_Nonnull old) { Ev_Watch *w = (Ev_Watch *)realloc(old, sizeof(Ev_Watch)); if (w != nullptr) { free(w); } }" ]
                `shouldReport` ["on list old", "on list w"]

    describe "zeroing, escaping locals, and struct copies" $ do
        it "does not wipe dangling sibling elements on memset(arr, 0, sizeof(Elem))" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "void bad(Elem *_Nonnull arr) { if (arr[1].buf != nullptr) { free(arr[1].buf); } memset(arr, 0, sizeof(Elem)); }"
            ] `shouldReport` ["left bad arr[1].buf"]

        it "does not wipe dangling elements on memset(arr + k, 0, sizeof(Elem))" $
            [ "typedef struct Elem { int *_Nullable buf; } Elem;"
            , "void bad(Elem *_Nonnull arr, size_t k) { if (arr[0].buf != nullptr) { free(arr[0].buf); } memset(arr + k, 0, sizeof(Elem)); }"
            ] `shouldReport` ["left bad arr->buf"]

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

        describe "a local variable after its block" $ do
            it "reports a use where the block ends" $ do
                [ "int f(bool b) { int *p = nullptr; if (b) { int x = 1; p = &x; } return p == nullptr ? 0 : *p; }" ] `shouldReport` ["deref p"]
                [ "uint8_t f(bool b) { uint8_t *p = nullptr; if (b) { uint8_t x[4] = {0}; p = x; } return p == nullptr ? 0 : p[0]; }" ] `shouldReport` ["deref p"]
                [ "typedef struct Ho { int *_Nullable p; } Ho;", "int f(bool b) { Ho h = {nullptr}; if (b) { int x = 1; h.p = &x; } return h.p == nullptr ? 0 : *h.p; }" ] `shouldReport` ["deref h.p"]

            it "reports a use in the next round of a loop" $
                [ "int f(int n) { int *p = nullptr; int r = 0; for (int i = 0; i < n; ++i) { if (p != nullptr) { r = *p; } int x = 1; p = &x; } return r; }" ] `shouldReport` ["deref p"]

            it "reports a use after leaving the block early" $ do
                [ "int f(int n) { int *p = nullptr; for (int i = 0; i < n; ++i) { int x = 1; p = &x; if (n > 3) { break; } p = nullptr; } return p == nullptr ? 0 : *p; }" ] `shouldReport` ["deref p"]
                [ "int f(int n) { int *p = nullptr; int r = 0; for (int i = 0; i < n; ++i) { if (p != nullptr) { r = *p; } int x = 1; p = &x; if (n > 3) { continue; } p = nullptr; } return r; }" ] `shouldReport` ["deref p"]
                [ "int f(bool b) { int *p = nullptr; if (b) { int x = 1; p = &x; goto END_IT; } p = nullptr; END_IT: return p == nullptr ? 0 : *p; }" ] `shouldReport` ["deref p"]

            it "accepts a use inside the block" $ do
                [ "int f(bool b) { int r = 0; if (b) { int x = 1; int *p = &x; r = *p; } return r; }" ] `shouldReport` []
                [ "int f(int n) { int r = 0; for (int i = 0; i < n; ++i) { int x[2] = {1, 2}; int *p = x; if (n > 3) { continue; } r = *p; } return r; }" ] `shouldReport` []

            it "accepts a pointer that's set again after the block" $
                [ "int f(bool b) { int y = 2; int *p = &y; if (b) { int x = 1; p = &x; *p = 3; p = &y; } return *p; }" ] `shouldReport` []

            it "accepts a variable of the function's own block" $
                [ "int f(bool b) { int x = 1; int *p = nullptr; if (b) { p = &x; } return p == nullptr ? 0 : *p; }" ] `shouldReport` []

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

        it "tracks dangling pointers stored in a struct next to a parameter" $
            [ "typedef struct Item { int *_Nullable p; } Item;"
            , "void bad(Item *_Nonnull arr, int *_Nonnull d) { Item src = { d }; arr[1] = src; free(d); }"
            ] `shouldReport` ["left bad arr[1].p"]

    describe "variable-index aliasing, indirect calls, and callbacks" $ do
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
            let check = freedErrorsWith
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
                besideFiles more =
                    [ ("pub.h",
                        [ "typedef struct Pub { int x; } Pub;"
                        , "typedef void pub_cb(Pub *_Nonnull p);"
                        , "int call_own(Pub *_Nonnull p);"
                        , "int call_any(pub_cb *_Nullable cb, Pub *_Nonnull p);"
                        ])
                    , ("impl.c",
                        [ "static void keep(Pub *_Nonnull p) { p->x = 1; }"
                        , "static int call(pub_cb *_Nonnull cb, Pub *_Nonnull p) { cb(p); return p->x; }"
                        , "int call_own(Pub *_Nonnull p) { return call(keep, p); }"
                        ] ++ more)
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
            -- Here the client and the program both have a callback.
            check (ClosedExcept (Set.fromList ["call_own"])) (besideFiles []) >>= (`shouldMatchList` [])
            check (ClosedExcept (Set.fromList ["call_own", "call_any"]))
                (besideFiles [ "int call_any(pub_cb *_Nullable cb, Pub *_Nonnull p) { return call(cb == nullptr ? keep : cb, p); }" ]) >>= (`shouldMatchList` ["deref p"])

        it "knows the ways a client can supply a callback" $ do
            let check outside header code = freedErrorsWith (ClosedExcept (Set.fromList ("call_own" : "call_any" : outside)))
                    [ ("pub.h",
                        [ "typedef struct Pub { int x; } Pub;"
                        , "typedef void pub_cb(Pub *_Nonnull p);"
                        , "int call_own(Pub *_Nonnull p);"
                        ] ++ header)
                    , ("impl.c",
                        [ "static void keep(Pub *_Nonnull p) { p->x = 1; }"
                        , "static int call(pub_cb *_Nonnull cb, Pub *_Nonnull p) { cb(p); return p->x; }"
                        , "int call_own(Pub *_Nonnull p) { return call(keep, p); }"
                        ] ++ code)
                    ]
                funcs = "typedef struct Funcs { pub_cb *_Nullable cb; int y; } Funcs;"
            -- In a struct inside one that it names.
            check ["Outer"]
                [ funcs, "typedef struct Outer { Funcs funcs; int z; } Outer;", "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p);" ]
                [ "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p) { return o->funcs.cb == nullptr ? 0 : call(o->funcs.cb, p); }" ]
                >>= (`shouldMatchList` ["deref p"])
            -- Nested in a struct that a function returns.
            check ["get", "funcs", "cb"]
                [ funcs, "typedef struct Outer { Funcs funcs; int z; } Outer;", "Outer *_Nonnull get(Outer *_Nonnull o);", "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p);" ]
                [ "Outer *get(Outer *o) { return o; }", "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p) { return o->funcs.cb == nullptr ? 0 : call(o->funcs.cb, p); }" ]
                >>= (`shouldMatchList` ["deref p"])
            -- As another type that's cast.
            check []
                [ "typedef void any_cb(void *_Nonnull p);", "int call_any(any_cb *_Nonnull cb, Pub *_Nonnull p);" ]
                [ "int call_any(any_cb *_Nonnull cb, Pub *_Nonnull p) { return call((pub_cb *)cb, p); }" ]
                >>= (`shouldMatchList` ["deref p"])
            -- As the result of another callback.
            check []
                [ "typedef pub_cb *_Nonnull give_cb(void *_Nullable u);", "int call_any(give_cb *_Nonnull g, Pub *_Nonnull p);" ]
                [ "int call_any(give_cb *_Nonnull g, Pub *_Nonnull p) { return call(g(nullptr), p); }" ]
                >>= (`shouldMatchList` ["deref p"])
            -- A field it can't name.
            check ["get", "funcs"]
                [ funcs, "typedef struct Outer { Funcs funcs; int z; } Outer;", "Outer *_Nonnull get(Outer *_Nonnull o);", "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p);" ]
                [ "Outer *get(Outer *o) { return o; }", "int call_any(const Outer *_Nonnull o, Pub *_Nonnull p) { return o->funcs.cb == nullptr ? 0 : call(o->funcs.cb, p); }" ]
                >>= (`shouldMatchList` [])

        it "follows what the program's callback returns where a client may supply one too" $ do
            let dropped more =
                    [ "void free(void *_Nullable p);"
                    , "typedef struct Bx { int v; } Bx;"
                    , "typedef struct Mm { Bx *_Nullable buf; int n; } Mm;"
                    , "typedef Bx *_Nullable get_cb(const Mm *_Nonnull m);"
                    , "static Bx *mine(const Mm *_Nonnull m) { return m->buf; }"
                    , "static void drop(Mm *_Nonnull m, get_cb *_Nonnull g) { Bx *b = g(m); free(b); m->buf = nullptr; }"
                    , "static int go(Mm *_Nonnull m, get_cb *_Nonnull g) { const Bx *k = m->buf; if (k == nullptr) { return 0; } drop(m, g); return k->v; }"
                    , "int f(Mm *_Nonnull m) { return go(m, mine); }"
                    ] ++ more
                check outside code = freedErrorsWith (ClosedExcept (Set.fromList outside)) [("test.c", code)]
            check ["f"] (dropped []) >>= (`shouldMatchList` ["deref k"])
            check ["f", "h"] (dropped ["int h(Mm *_Nonnull m, get_cb *_Nonnull g) { return go(m, g); }"]) >>= (`shouldMatchList` ["deref k"])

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

        it "specialises a callback-taking loop on a concrete function argument to avoid spurious recursion" $ do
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
                copied value =
                    [ "void copy_dead(Group *_Nonnull g) {"
                    , "    Peer *tmp = (Peer *)realloc(g->frozen, (g->num_frozen + 1) * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    g->frozen = tmp;"
                    , "    " <> value
                    , "    g->frozen[g->num_frozen] = peer;"
                    , "    ++g->num_frozen;"
                    , "}"
                    ]
                badTaken =
                    [ "void take(Group *_Nonnull g, Group *_Nonnull from) {"
                    , "    Peer *tmp = (Peer *)realloc(from->frozen, 100 * sizeof(Peer));"
                    , "    if (tmp == nullptr) { return; }"
                    , "    from->frozen = nullptr;"
                    , "    from->num_frozen = 0;"
                    , "    if (g->num_frozen > 100 || g->frozen == nullptr) { free(tmp); return; }"
                    , "    for (uint32_t i = 0; i < g->num_frozen; ++i) { free(g->frozen[i].object); }"
                    , "    free(g->frozen);"
                    , "    g->frozen = tmp;"
                    , "}"
                    ]
            okErrs <- run okLoad
            okErrs `shouldBe` []
            newErrs <- run (copied "const Peer peer = {nullptr, 1};")
            newErrs `shouldBe` []
            deadErrs <- run (copied "const Peer peer = g->frozen[g->num_frozen];")
            deadErrs `shouldSatisfy` (not . null)
            throughErrs <- run (copied "const Peer *last = &tmp[g->num_frozen]; const Peer peer = *last;")
            throughErrs `shouldSatisfy` (not . null)
            partErrs <- run (copied "const Peer peer = {tmp[g->num_frozen].object, 1};")
            partErrs `shouldSatisfy` (not . null)
            takenErrs <- run badTaken
            takenErrs `shouldSatisfy` (not . null)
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

    describe "places without a name" $ do
        it "reports an element freed at an index with a constant added" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a, uint32_t i) { if (i >= 3) { return 0; } free(a->ps[i + 1]); const int r = a->ps[i + 1] == nullptr ? 0 : a->ps[i + 1]->x; a->ps[i + 1] = nullptr; return r; }"
            ] `shouldReport` ["deref a->ps[i + 1]"]

        it "accepts it given a new value after the free" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "void f(Aty *_Nonnull a, uint32_t i) { if (i >= 3) { return; } free(a->ps[i + 1]); a->ps[i + 1] = nullptr; }"
            ] `shouldReport` []

        it "takes elements at different constants from an index to be two elements" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a, uint32_t i) { if (i >= 3) { return 0; } free(a->ps[i + 1]); a->ps[i + 1] = nullptr; return a->ps[i] == nullptr ? 0 : a->ps[i]->x; }"
            ] `shouldReport` []

        it "forgets the element once the index changes" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a, uint32_t i) { if (i >= 2) { return 0; } free(a->ps[i + 1]); ++i; a->ps[i + 1] = nullptr; return 0; }"
            ] `shouldReport` ["left f a->ps[*]"]

        it "reports a pointer read through a cast" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(void *_Nonnull v) { Aty *a = (Aty *)v; Nty *q = a->n; if (q == nullptr) { return 0; } free(q); a->n = nullptr; return q->x; }"
            ] `shouldReport` ["deref q"]

        it "accepts a pointer read through a cast and cleared" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "void f(void *_Nonnull v) { Aty *a = (Aty *)v; free(a->n); a->n = nullptr; }"
            ] `shouldReport` []

        it "reports what a callee frees through a cast" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static void kill(void *_Nonnull v) { Aty *a = (Aty *)v; free(a->n); }"
            , "int f(Aty *_Nonnull a) { kill(a); const int r = a->n == nullptr ? 0 : a->n->x; a->n = nullptr; return r; }"
            ] `shouldReport` ["deref a->n"]

        it "reports a pointer read through what a call returns" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static Aty *_Nonnull same(Aty *_Nonnull a) { return a; }"
            , "int f(Aty *_Nonnull a) { Nty *q = same(a)->n; if (q == nullptr) { return 0; } free(q); a->n = nullptr; return q->x; }"
            ] `shouldReport` ["deref q"]

        it "reports a pointer read from one of two structs" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a, Aty *_Nonnull b, bool c) { Aty *s = c ? a : b; Nty *q = s->n; if (q == nullptr) { return 0; } free(q); a->n = nullptr; b->n = nullptr; return q->x; }"
            ] `shouldReport` ["deref q"]

        it "reports the element at a constant written another way" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a) { free(a->ps[1]); const int r = a->ps[0x1] == nullptr ? 0 : a->ps[0x1]->x; a->ps[1] = nullptr; return r; }"
            ] `shouldReport` ["deref a->ps[0x1]"]

        it "reports an element read through a pointer to it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "int f(Aty *_Nonnull a) { Nty **pp = &a->ps[1]; free(pp[0]); const int r = a->ps[1] == nullptr ? 0 : a->ps[1]->x; a->ps[1] = nullptr; return r; }"
            ] `shouldReport` ["deref a->ps[1]"]

    describe "comparisons of converted numbers" $ do
        it "doesn't take a cut off number to be the whole" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } if ((uint8_t)x == 0) { free(p); } if (x == 0) { return 0; } return *p; }"
            ] `shouldReport` ["deref p"]

        it "takes a number cast to a wider type to be the same" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } if ((uint64_t)x == 0) { free(p); return 0; } if (x == 0) { return *p; } free(p); return 0; }"
            ] `shouldReport` []

        it "takes a comparison of an unsigned number with a negative one to convert it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } if (x == -1) { free(p); } if (x > 10) { return *p; } return 0; }"
            ] `shouldReport` ["deref p"]

        it "finds a floating-point number between two integers" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(float x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } if (x > 0) { free(p); } if (x < 1) { return *p; } return 0; }"
            ] `shouldReport` ["deref p"]

        it "converts an argument to the type of the parameter" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static void del(int *_Nonnull p, uint8_t k) { if (k == 0) { free(p); } }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } del(p, 256); return *p; }"
            ] `shouldReport` ["deref p"]

        it "doesn't take what a parameter cuts off to be the caller's number" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static void del(int *_Nonnull p, uint8_t k) { if (k == 0) { free(p); } }"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } del(p, x); if (x == 0) { return 0; } return *p; }"
            ] `shouldReport` ["deref p"]

        it "takes a parameter that holds the number to have it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static void del(int *_Nonnull p, uint32_t k) { if (k == 0) { free(p); } }"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } del(p, x); if (x == 0) { return 0; } const int r = *p; free(p); return r; }"
            ] `shouldReport` []

        it "doesn't take a result that its variable cuts off to be the one returned" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static int del(int *_Nonnull p, uint32_t k) { if (k == 0) { free(p); return 256; } return 1; }"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } const uint8_t r = del(p, x); if (r == 0) { return *p; } return 0; }"
            ] `shouldReport` ["deref p"]

        it "takes a result kept as it is to be the one returned" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static int del(int *_Nonnull p, uint32_t k) { if (k == 0) { free(p); return 0; } return 1; }"
            , "int f(uint32_t x) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } const int r = del(p, x); if (r == 0) { return 0; } const int y = *p; free(p); return y; }"
            ] `shouldReport` []

    describe "objects taken out of their place" $ do
        it "reports an object used after a function took it out and it's freed" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static Nty *_Nullable take(Aty *_Nonnull a) { Nty *n = a->n; a->n = nullptr; return n; }"
            , "int f(Aty *_Nonnull a) { Nty *n = take(a); if (n == nullptr) { return 0; } free(n); return n->x; }"
            ] `shouldReport` ["deref n"]

        it "accepts an object that is freed once after a function took it out" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static Nty *_Nullable take(Aty *_Nonnull a) { Nty *n = a->n; a->n = nullptr; return n; }"
            , "void f(Aty *_Nonnull a) { Nty *n = take(a); free(n); }"
            ] `shouldReport` []

        it "reports a copy from before a function took the object out of an array" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static Nty *_Nullable take(Aty *_Nonnull a, uint32_t i) { Nty *n = a->ps[i]; a->ps[i] = nullptr; return n; }"
            , "int f(Aty *_Nonnull a, uint32_t i) { if (i >= 4) { return 0; } const Nty *k = a->ps[i]; Nty *n = take(a, i); free(n); return k == nullptr ? 0 : k->x; }"
            ] `shouldReport` ["deref k"]

        it "takes the other elements to hold other objects" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static Nty *_Nullable take(Aty *_Nonnull a, uint32_t i) { Nty *n = a->ps[i]; a->ps[i] = nullptr; return n; }"
            , "int f(Aty *_Nonnull a, uint32_t i) { if (i >= 4) { return 0; } Nty *n = take(a, i); free(n); return a->ps[0] == nullptr ? 0 : a->ps[0]->x; }"
            ] `shouldReport` []

    describe "faults that take many steps" $ do
        it "reports what the last of many functions that call each other frees" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static void g0(int *_Nonnull p, uint32_t n);"
            , "static void g1(int *_Nonnull p, uint32_t n) { if (n > 0) { g0(p, n - 1); } else { free(p); } }"
            , "static void g2(int *_Nonnull p, uint32_t n) { g1(p, n); }"
            , "static void g3(int *_Nonnull p, uint32_t n) { g2(p, n); }"
            , "static void g4(int *_Nonnull p, uint32_t n) { g3(p, n); }"
            , "static void g5(int *_Nonnull p, uint32_t n) { g4(p, n); }"
            , "static void g6(int *_Nonnull p, uint32_t n) { g5(p, n); }"
            , "static void g7(int *_Nonnull p, uint32_t n) { g6(p, n); }"
            , "static void g8(int *_Nonnull p, uint32_t n) { g7(p, n); }"
            , "static void g9(int *_Nonnull p, uint32_t n) { g8(p, n); }"
            , "static void g0(int *_Nonnull p, uint32_t n) { g9(p, n); }"
            , "int f(uint32_t n) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } g9(p, n); return *p; }"
            ] `shouldReport` ["deref p"]

    describe "results that say what a call did" $ do
        it "reports memory that moved where its new pointer is null for another reason" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "int f(uint32_t k) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } int *n = (int *)realloc(p, 64); ++k; if (k == 7) { free(n); n = nullptr; } if (n == nullptr) { return *p; } free(n); return 0; }"
            ] `shouldReport` ["deref p"]

        it "keeps the memory where the result is null" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } int *n = (int *)realloc(p, 64); if (n == nullptr) { const int r = *p; free(p); return r; } free(n); return 0; }"
            ] `shouldReport` []

        it "takes a lookup of a global to give something else once it's stored to" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "static bool g_ok = true;"
            , "static bool is_ok(const Aty *_Nonnull a) { return g_ok; }"
            , "int f(Aty *_Nonnull a) { if (!is_ok(a)) { return 0; } free(a->n); g_ok = false; if (is_ok(a)) { a->n = nullptr; } const int r = a->n == nullptr ? 0 : a->n->x; a->n = nullptr; return r; }"
            ] `shouldReport` ["deref a->n"]

    describe "copies of structs and bytes" $ do
        it "reports a pointer in a struct that a call returned" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static Bty mk(int *_Nonnull p) { Bty b = {p, 0}; return b; }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } const Bty b = mk(p); free(p); return b.p == nullptr ? 0 : *b.p; }"
            ] `shouldReport` ["deref b.p"]

        it "accepts it used before the free" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static Bty mk(int *_Nonnull p) { Bty b = {p, 0}; return b; }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } const Bty b = mk(p); const int r = b.p == nullptr ? 0 : *b.p; free(p); return r; }"
            ] `shouldReport` []

        it "reports a struct returned with a freed pointer" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "Bty mk(void) { Bty b = {nullptr, 0}; b.p = (int *)calloc(1, sizeof(int)); free(b.p); return b; }"
            ] `shouldReport` ["return mk b.p"]

        it "reports a pointer copied by its bytes" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "void *memcpy(void *_Nonnull dst, const void *_Nonnull src, size_t n);"
            , "int f(Aty *_Nonnull a) { Nty *q = nullptr; memcpy(&q, &a->n, sizeof(q)); free(a->n); a->n = nullptr; return q == nullptr ? 0 : q->x; }"
            ] `shouldReport` ["deref q"]

        it "reports an element of an array of pointers copied by its bytes" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { int x; struct Nty *_Nullable next; } Nty;"
            , "typedef struct Aty { Nty *_Nullable ps[4]; Nty *_Nullable n; } Aty;"
            , "void *memcpy(void *_Nonnull dst, const void *_Nonnull src, size_t n);"
            , "int f(Aty *_Nonnull a) { Nty *q[4] = {nullptr}; memcpy(q, a->ps, sizeof(a->ps)); free(a->ps[1]); a->ps[1] = nullptr; return q[1] == nullptr ? 0 : q[1]->x; }"
            ] `shouldReport` ["deref q[1]"]

        it "reports a struct copied by a function around memcpy" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "void *memcpy(void *_Nonnull dst, const void *_Nonnull src, size_t n);"
            , "static void cp(void *_Nonnull a, const void *_Nonnull b, size_t n) { memcpy(a, b, n); }"
            , "int f(Bty *_Nonnull l, Bty *_Nonnull k) { cp(k, l, sizeof(Bty)); free(l->p); l->p = nullptr; const int r = k->p == nullptr ? 0 : *k->p; k->p = nullptr; return r; }"
            ] `shouldReport` ["deref k->p"]

        it "reports a pointer copied many structs deep" $
            [ "void free(void *_Nullable p);"
            , "typedef struct S1 { int *_Nullable p; } S1;"
            , "typedef struct S2 { S1 s; } S2;"
            , "typedef struct S3 { S2 s; } S3;"
            , "typedef struct S4 { S3 s; } S4;"
            , "typedef struct S5 { S4 s; } S5;"
            , "typedef struct S6 { S5 s; } S6;"
            , "typedef struct S7 { S6 s; } S7;"
            , "typedef struct S8 { S7 s; } S8;"
            , "typedef struct S9 { S8 s; } S9;"
            , "int f(S9 *_Nonnull a) { const S9 b = *a; free(a->s.s.s.s.s.s.s.s.p); a->s.s.s.s.s.s.s.s.p = nullptr; return b.s.s.s.s.s.s.s.s.p == nullptr ? 0 : *b.s.s.s.s.s.s.s.s.p; }"
            ] `shouldReport` ["deref b.s.s.s.s.s.s.s.s.p"]

    describe "what a call does to its caller" $ do
        it "reports what a callee frees through a struct given by value" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static void drop(Bty b) { free(b.p); b.p = nullptr; }"
            , "int f(Bty *_Nonnull b) { drop(*b); const int r = b->p == nullptr ? 0 : *b->p; b->p = nullptr; return r; }"
            , "void g(Bty *_Nonnull b) { drop(*b); }"
            ] `shouldReport` ["deref b->p", "left g b->p"]

        it "accepts the caller's struct cleared after the call" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static void drop(Bty b) { free(b.p); }"
            , "void f(Bty *_Nonnull b) { drop(*b); b->p = nullptr; }"
            ] `shouldReport` []

        it "reports the caller's pointer where a callee moves the memory and doesn't return it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "static bool grow(int *_Nonnull p, int *_Nullable *_Nonnull o) { int *q = (int *)realloc(p, 64); if (q == nullptr) { return false; } *o = q; return true; }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } int *n = nullptr; if (!grow(p, &n)) { free(p); return 0; } const int r = *p; free(n); return r; }"
            ] `shouldReport` ["deref p"]

        it "accepts the caller's pointer where the callee failed to move the memory" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "static bool grow(int *_Nonnull p, int *_Nullable *_Nonnull o) { int *q = (int *)realloc(p, 64); if (q == nullptr) { return false; } *o = q; return true; }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } int *n = nullptr; if (!grow(p, &n)) { const int r = *p; free(p); return r; } free(n); return 0; }"
            ] `shouldReport` []

        it "reports the caller's pointer where the callee's result says nothing about the move" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "static int *_Nullable grow(int *_Nonnull p) { int *q = (int *)realloc(p, 64); if (q == nullptr) { return nullptr; } return (int *)calloc(1, sizeof(int)); }"
            , "int f(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return 0; } int *q = grow(p); if (q == nullptr) { return *p; } return 0; }"
            ] `shouldReport` ["deref p"]

        it "reports a global that a callee leaves freed, where the caller doesn't name it" $
            [ "void free(void *_Nullable p);"
            , "static int *gp = nullptr;"
            , "static void drop(void) { free(gp); }"
            , "void f(void) { drop(); }"
            ] `shouldReport` ["left f gp"]

        it "reports a local variable stored into a global by a callee" $
            [ "static const int *gp = nullptr;"
            , "static void set(const int *_Nonnull p) { gp = p; }"
            , "void f(void) { int x = 0; set(&x); }"
            ] `shouldReport` ["left f &x"]

        it "accepts a global that a callee clears after it frees it" $
            [ "void free(void *_Nullable p);"
            , "static int *gp = nullptr;"
            , "static void drop(void) { free(gp); gp = nullptr; }"
            , "void f(void) { drop(); }"
            ] `shouldReport` []

        it "reports new memory that a callee stores and returns, freed through one and used through the other" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static int *_Nullable mk(Bty *_Nonnull b) { int *n = (int *)calloc(1, sizeof(int)); if (n == nullptr) { return nullptr; } b->p = n; return n; }"
            , "int f(Bty *_Nonnull b) { const int *n = mk(b); if (n == nullptr) { return 0; } free(b->p); b->p = nullptr; return *n; }"
            , "void g(Bty *_Nonnull b) { int *n = mk(b); if (n == nullptr) { return; } free(n); }"
            ] `shouldReport` ["deref n", "left g b->p"]

        it "reports new memory that a callee stores in two places" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "static void mk(int *_Nullable *_Nonnull a, int *_Nullable *_Nonnull b) { int *n = (int *)calloc(1, sizeof(int)); *a = n; *b = n; }"
            , "int f(void) { int *a = nullptr; int *b = nullptr; mk(&a, &b); free(a); return b == nullptr ? 0 : *b; }"
            ] `shouldReport` ["deref b"]

        it "reports new memory that a constructor stores twice in its object" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int *_Nullable q; } Bty;"
            , "static Bty *_Nullable mk(void) { Bty *b = (Bty *)calloc(1, sizeof(Bty)); if (b == nullptr) { return nullptr; } int *n = (int *)calloc(1, sizeof(int)); if (n == nullptr) { free(b); return nullptr; } b->p = n; b->q = n; return b; }"
            , "int f(void) { Bty *b = mk(); if (b == nullptr) { return 0; } free(b->p); const int r = b->q == nullptr ? 0 : *b->q; free(b); return r; }"
            ] `shouldReport` ["deref b->q"]

        it "takes two allocations of a callee to be two objects" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int *_Nullable q; } Bty;"
            , "static int *_Nullable mk(Bty *_Nonnull b) { int *n = (int *)calloc(1, sizeof(int)); int *m = (int *)calloc(1, sizeof(int)); int *k = (int *)calloc(1, sizeof(int)); b->p = n; b->q = m; return k; }"
            , "int f(Bty *_Nonnull b) { int *k = mk(b); free(k); free(b->p); b->p = nullptr; return b->q == nullptr ? 0 : *b->q; }"
            ] `shouldReport` []

        it "takes places that a callee gives one object on different ways to hold different ones" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int *_Nullable q; } Bty;"
            , "static void mk(Bty *_Nonnull b, int k) { int *n = (int *)calloc(1, sizeof(int)); if (k > 3) { b->p = n; } else { b->q = n; } }"
            , "int f(Bty *_Nonnull b, int k) { mk(b, k); free(b->p); b->p = nullptr; return b->q == nullptr ? 0 : *b->q; }"
            ] `shouldReport` []

        it "reports an element that a callee returned used after the next call moves the array" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "static int *_Nullable grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 4 * sizeof(int)); if (t == nullptr) { return nullptr; } a->xs = t; return &t[1]; }"
            , "int f(Ar *_Nonnull a) { const int *p = grow(a); if (p == nullptr) { return 0; } if (grow(a) == nullptr) { return 0; } return *p; }"
            , "int g(Ar *_Nonnull a) { int *p = grow(a); if (p == nullptr) { return 0; } free(a->xs); a->xs = nullptr; return *p; }"
            ] `shouldReport` ["deref p", "deref p"]

        it "accepts the element used before the next call and the array read after it" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "static int *_Nullable grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 4 * sizeof(int)); if (t == nullptr) { return nullptr; } a->xs = t; return &t[1]; }"
            , "int f(Ar *_Nonnull a) { const int *p = grow(a); if (p == nullptr) { return 0; } const int r = *p; if (grow(a) == nullptr) { return r; } return a->xs == nullptr ? 0 : a->xs[0] + r; }"
            ] `shouldReport` []

        it "reports memory that a callee made by reallocating a null field" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "static bool grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 64); if (t == nullptr) { return false; } a->xs = t; return true; }"
            , "int f(void) { Ar a = {nullptr}; if (!grow(&a) || a.xs == nullptr) { return 0; } const int *p = a.xs; if (!grow(&a)) { return 0; } return *p; }"
            , "void g(Ar *_Nonnull a) { a->xs = nullptr; if (!grow(a)) { return; } free(a->xs); }"
            ] `shouldReport` ["deref p", "left g a->xs"]

        it "accepts it freed once" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "static bool grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 64); if (t == nullptr) { return false; } a->xs = t; return true; }"
            , "int f(void) { Ar a = {nullptr}; if (!grow(&a) || !grow(&a) || a.xs == nullptr) { return 0; } const int r = a.xs[0]; free(a.xs); return r; }"
            ] `shouldReport` []

        it "reports what a returned struct shares with the caller's memory and with globals" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static Bty gb = {nullptr, 0};"
            , "static Bty get(void) { return gb; }"
            , "static Bty mk(Bty *_Nonnull b) { int *n = (int *)calloc(1, sizeof(int)); b->p = n; const Bty r = {n, 0}; return r; }"
            , "void set(void) { gb.p = (int *)calloc(1, sizeof(int)); }"
            , "int f(void) { const Bty b = get(); free(gb.p); gb.p = nullptr; return b.p == nullptr ? 0 : *b.p; }"
            , "int g(void) { Bty a = {nullptr, 0}; const Bty c = mk(&a); free(a.p); return c.p == nullptr ? 0 : *c.p; }"
            ] `shouldReport` ["deref b.p", "deref c.p"]

        it "reports a returned struct pointing to a local variable" $
            [ "typedef struct Bty { const int *_Nullable p; int x; } Bty;"
            , "static Bty mk(int k) { const int y[2] = {4, k}; const Bty b = {y, 0}; return b; }"
            , "int f(void) { const Bty b = mk(2); return b.p == nullptr ? 0 : *b.p; }"
            ] `shouldReport` ["left mk &y"]

        it "reports a member read straight from a returned struct" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static Bty mk(const Bty *_Nonnull b) { return *b; }"
            , "int f(Bty *_Nonnull b) { const int *k = mk(b).p; free(b->p); b->p = nullptr; return k == nullptr ? 0 : *k; }"
            ] `shouldReport` ["deref k"]

        it "takes the pointers in a returned struct to be the ones that the callee put there" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int *_Nullable q; } Bty;"
            , "static Bty mk(int *_Nonnull p, int *_Nonnull q) { const Bty b = {p, nullptr}; return b; }"
            , "int f(int *_Nonnull p, int *_Nonnull q) { const Bty b = mk(p, q); free(q); return b.p == nullptr ? 0 : *b.p; }"
            ] `shouldReport` []

        it "reports a node that a callee found on a list and stored" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nd { struct Nd *_Nullable next; int id; } Nd;"
            , "typedef struct Li { Nd *_Nullable first; Nd *_Nullable sel; } Li;"
            , "static void pick(Li *_Nonnull l, int id) { Nd *n = l->first; while (n != nullptr && n->id != id) { n = n->next; } l->sel = n; }"
            , "int f(Li *_Nonnull l) { pick(l, 3); Nd *n = l->first; if (n == nullptr) { return 0; } l->first = n->next; free(n); const int r = l->sel == nullptr ? 0 : l->sel->id; l->sel = nullptr; return r; }"
            ] `shouldReport` ["deref l->sel"]

        it "accepts the node used before the free" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nd { struct Nd *_Nullable next; int id; } Nd;"
            , "typedef struct Li { Nd *_Nullable first; Nd *_Nullable sel; } Li;"
            , "static void pick(Li *_Nonnull l, int id) { Nd *n = l->first; while (n != nullptr && n->id != id) { n = n->next; } l->sel = n; }"
            , "int f(Li *_Nonnull l) { pick(l, 3); const int r = l->sel == nullptr ? 0 : l->sel->id; l->sel = nullptr; Nd *n = l->first; if (n == nullptr) { return r; } l->first = n->next; free(n); return r; }"
            ] `shouldReport` []

        it "reports an argument that the callee frees through another before it uses it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static int drop(Bty *_Nonnull b, const int *_Nonnull d) { free(b->p); b->p = nullptr; return *d; }"
            , "static int pass(Bty *_Nonnull b, const int *_Nonnull d) { return drop(b, d); }"
            , "static void both(int *_Nonnull p, int *_Nonnull q) { free(p); free(q); }"
            , "int f(Bty *_Nonnull b) { return b->p == nullptr ? 0 : pass(b, b->p); }"
            , "void g(void) { int *p = (int *)calloc(1, sizeof(int)); if (p == nullptr) { return; } both(p, p); }"
            ] `shouldReport` ["use pass b->p", "use both p"]

        it "reports an element given to a function that moves its array first" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Ent { int id; } Ent;"
            , "typedef struct Li { Ent *_Nullable e; } Li;"
            , "static bool add(Li *_Nonnull l, const Ent *_Nonnull x) { Ent *t = (Ent *)realloc(l->e, 4 * sizeof(Ent)); if (t == nullptr) { return false; } l->e = t; t[1] = *x; return true; }"
            , "bool f(Li *_Nonnull l) { return l->e != nullptr && add(l, &l->e[0]); }"
            , "bool g(Li *_Nonnull l) { const Ent x = {1}; return add(l, &x); }"
            ] `shouldReport` ["use add &l->e[0]"]

        it "reports what a callee kept from one argument where the other is the same" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static int mv(Bty *_Nonnull a, const Bty *_Nonnull b) { const int *n = b->p; if (n == nullptr) { return 0; } free(a->p); a->p = nullptr; return *n; }"
            , "int f(Bty *_Nonnull b) { return mv(b, b); }"
            , "int g(Bty *_Nonnull a, Bty *_Nonnull b) { return mv(a, b); }"
            ] `shouldReport` ["use mv b->p"]

        it "accepts an argument that the callee uses before it frees the same object" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Bty { int *_Nullable p; int x; } Bty;"
            , "static int drop(Bty *_Nonnull b, const int *_Nonnull d) { const int r = *d; free(b->p); b->p = nullptr; return r; }"
            , "int f(Bty *_Nonnull b) { return b->p == nullptr ? 0 : drop(b, b->p); }"
            ] `shouldReport` []

        it "reports a pointer into an array that a callback moves through the object it's given" $
            [ "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef void status_cb(void *_Nonnull object);"
            , "typedef struct Fc { int *_Nullable conns; status_cb *_Nullable cb; void *_Nullable object; } Fc;"
            , "typedef struct Gr { Fc *_Nonnull fc; int n; } Gr;"
            , "static void on_status(void *_Nonnull object) { Gr *g = (Gr *)object; int *t = (int *)realloc(g->fc->conns, 64); if (t == nullptr) { return; } g->fc->conns = t; }"
            , "void start(Fc *_Nonnull f, Gr *_Nonnull g) { f->cb = &on_status; f->object = g; }"
            , "static void status(Fc *_Nonnull f) { if (f->cb != nullptr) { f->cb(f->object); } }"
            , "int f(Fc *_Nonnull f) { const int *c = f->conns; if (c == nullptr) { return 0; } status(f); return *c; }"
            , "int g(Fc *_Nonnull f) { status(f); const int *c = f->conns; return c == nullptr ? 0 : *c; }"
            ] `shouldReport` ["deref c"]

        it "takes the element that a callee found to be one element" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ent { int *_Nullable data; int id; } Ent;"
            , "typedef struct Tab { Ent ents[8]; } Tab;"
            , "static Ent *_Nullable find(Tab *_Nonnull t, int id) { for (uint32_t i = 0; i < 8; ++i) { if (t->ents[i].id == id) { return &t->ents[i]; } } return nullptr; }"
            , "void f(Tab *_Nonnull t, int id) { Ent *e = find(t, id); if (e == nullptr) { return; } free(e->data); e->data = nullptr; }"
            , "void g(Tab *_Nonnull t, int id) { Ent *e = find(t, id); if (e == nullptr) { return; } free(e->data); }"
            ] `shouldReport` ["left g t->ents[*].data"]

        it "reports another element found in between" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ent { int *_Nullable data; int id; } Ent;"
            , "typedef struct Tab { Ent ents[8]; } Tab;"
            , "static Ent *_Nullable find(Tab *_Nonnull t, int id) { for (uint32_t i = 0; i < 8; ++i) { if (t->ents[i].id == id) { return &t->ents[i]; } } return nullptr; }"
            , "void f(Tab *_Nonnull t) { for (int k = 0; k < 2; ++k) { Ent *e = find(t, k); if (e == nullptr) { return; } if (k == 1) { e->data = nullptr; } else { free(e->data); } } }"
            ] `shouldReport` ["left f t->ents[*].data"]

        it "keeps a callee's queue apart from its earlier nodes where the way to it is untyped" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable malloc(size_t size);"
            , "typedef struct Node { struct Node *_Nullable next; int sent; } Node;"
            , "typedef struct Conn { Node *_Nullable first; Node *_Nullable last; } Conn;"
            , "static int send(Conn *_Nonnull c) { Node *p = c->first; while (p != nullptr) { if (p->sent == 0) { break; } Node *pp = p; p = p->next; free(pp); } c->first = p; if (p == nullptr) { c->last = nullptr; return 0; } return -1; }"
            , "static bool add(Conn *_Nonnull c) { Node *p = c->last; Node *n = (Node *)malloc(sizeof(Node)); if (n == nullptr) { return false; } n->sent = 0; n->next = nullptr; if (p != nullptr) { p->next = n; } else { c->first = n; } c->last = n; return true; }"
            , "static bool write(Conn *_Nonnull c) { send(c); return add(c); }"
            , "typedef void data_cb(void *_Nonnull object);"
            , "typedef struct Cr { data_cb *_Nullable cb; void *_Nullable object; } Cr;"
            , "typedef struct Fr { Conn *_Nonnull con; } Fr;"
            , "static void on_data(void *_Nonnull object) { Fr *f = (Fr *)object; write(f->con); }"
            , "void start(Cr *_Nonnull c, Fr *_Nonnull f) { c->cb = &on_data; c->object = f; }"
            , "static void go(Cr *_Nonnull c) { if (c->cb != nullptr) { c->cb(c->object); } }"
            , "void f(Cr *_Nonnull c) { go(c); go(c); }"
            ] `shouldReport` []

        it "doesn't link what a callee only may have stored in another place" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ent { int *_Nullable a; int *_Nullable b; } Ent;"
            , "typedef struct Tab { Ent ents[8]; } Tab;"
            , "static void fill(Tab *_Nonnull t, int id) { for (uint32_t i = 0; i < 8; ++i) { if (id == (int)i) { int *n = (int *)calloc(1, sizeof(int)); t->ents[i].a = n; t->ents[i].b = n; } } }"
            , "int f(Tab *_Nonnull t, int id) { fill(t, id); free(t->ents[2].a); t->ents[2].a = nullptr; return t->ents[3].b == nullptr ? 0 : *t->ents[3].b; }"
            ] `shouldReport` []

        it "knows a callee returned the address of a global" $
            [ "void free(void *_Nullable p);"
            , "static int gx = 0;"
            , "static int *_Nonnull get(void) { return &gx; }"
            , "void f(void) { free(get()); }"
            ] `shouldReport` ["inside get()"]

        it "reports a link to a node that a callee freed through the node before it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nd { struct Nd *_Nullable next; int v; } Nd;"
            , "typedef struct Li { Nd *_Nullable first; } Li;"
            , "static void kill_rest(Nd *_Nonnull n) { Nd *p = n->next; while (p != nullptr) { Nd *pp = p; p = p->next; free(pp); } n->next = nullptr; }"
            , "int f(Li *_Nonnull l) { Nd *a = l->first; if (a == nullptr) { return 0; } Nd *b = a->next; if (b == nullptr) { return 0; } Nd *c = b->next; if (c == nullptr) { return 0; } b->next = c->next; kill_rest(c); return b->next == nullptr ? 0 : b->next->v; }"
            ] `shouldReport` ["deref p", "free#1 pp", "left kill_rest (*n->next)->next", "deref b->next", "left f l->first->next->next"]

    describe "free as a function pointer" $ do
        it "reports free stored in a variable" $
            [ "typedef void free_cb(void *_Nullable p);"
            , "void f(int *_Nonnull p) { free_cb *g = free; g(p); }"
            ] `shouldReport` ["as value free"]

        it "reports free in a table of functions" $
            [ "typedef void free_cb(void *_Nullable p);"
            , "typedef struct Funcs { free_cb *_Nonnull del; } Funcs;"
            , "static const Funcs funcs = {free};"
            , "void f(int *_Nonnull p) { const Funcs *g = &funcs; g->del(p); }"
            ] `shouldReport` ["as value free"]

        it "accepts a function of the program around free" $
            [ "typedef void free_cb(void *_Nullable p);"
            , "static void del(void *_Nullable p) { free(p); }"
            , "void f(int *_Nonnull p) { free_cb *g = del; g(p); }"
            ] `shouldReport` []

    describe "arrays that two objects share" $ do
        it "reports the array of another object that a callee moved" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "static void grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 1000); if (t == nullptr) { return; } a->xs = t; }"
            , "int f(Ar *_Nonnull a, Ar *_Nonnull b) { a->xs = b->xs; grow(a); const int r = b->xs == nullptr ? 0 : *b->xs; b->xs = nullptr; return r; }"
            ] `shouldReport` ["deref b->xs"]

        it "accepts the array of the object that the callee moved" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ar { int *_Nullable xs; } Ar;"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "static void grow(Ar *_Nonnull a) { int *t = (int *)realloc(a->xs, 1000); if (t == nullptr) { return; } a->xs = t; }"
            , "int f(Ar *_Nonnull a, Ar *_Nonnull b) { a->xs = b->xs; b->xs = nullptr; grow(a); return a->xs == nullptr ? 0 : *a->xs; }"
            ] `shouldReport` []

    describe "a holder with two names" $ do
        it "sees that it was emptied by its other name" $
            [ "typedef struct Conns { void *_Nullable object; int n; } Conns;"
            , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
            , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
            , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
            , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
            , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; } set_object(c->mess->conns, nullptr); free(c); }"
            , "static Chats *_Nullable chats_new(Mess *_Nonnull mess) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = mess->conns; set_object(mess->conns, c); return c; }"
            , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
            , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
            , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats); mess_kill(t->mess); free(t); }"
            , "Tx *_Nullable tx_new(void) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess); if (t->chats == nullptr) { mess_kill(t->mess); free(t); return nullptr; } return t; }"
            , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
            , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
            ] `shouldReport` []

        it "reports it if it got the struct again by its first name" $ do
            errs <- freedErrors
                [ "typedef struct Conns { void *_Nullable object; int n; } Conns;"
                , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
                , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
                , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
                , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
                , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; } set_object(c->mess->conns, nullptr); set_object(c->conns, c); free(c); }"
                , "static Chats *_Nullable chats_new(Mess *_Nonnull mess) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = mess->conns; set_object(mess->conns, c); return c; }"
                , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
                , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
                , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats); mess_kill(t->mess); free(t); }"
                , "Tx *_Nullable tx_new(void) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess); if (t->chats == nullptr) { mess_kill(t->mess); free(t); return nullptr; } return t; }"
                , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
                , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
                ]
            errs `shouldContain` ["left tx_stop t->chats->conns->object"]

        it "reports it if it was only emptied on one way" $ do
            errs <- freedErrors
                [ "typedef struct Conns { void *_Nullable object; int n; } Conns;"
                , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
                , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
                , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
                , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
                , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; } if (c->x == 3) { set_object(c->mess->conns, nullptr); } free(c); }"
                , "static Chats *_Nullable chats_new(Mess *_Nonnull mess) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = mess->conns; set_object(mess->conns, c); return c; }"
                , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
                , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
                , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats); mess_kill(t->mess); free(t); }"
                , "Tx *_Nullable tx_new(void) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess); if (t->chats == nullptr) { mess_kill(t->mess); free(t); return nullptr; } return t; }"
                , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
                , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
                ]
            errs `shouldContain` ["left tx_stop t->mess->conns->object"]

        it "reports it if the messenger may be another one by then" $ do
            errs <- freedErrors
                [ "typedef struct Conns { void *_Nullable object; int n; } Conns;"
                , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
                , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
                , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
                , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
                , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; } set_object(c->mess->conns, nullptr); free(c); }"
                , "static Chats *_Nullable chats_new(Mess *_Nonnull mess) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = mess->conns; set_object(mess->conns, c); return c; }"
                , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
                , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
                , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats); mess_kill(t->mess); free(t); }"
                , "Tx *_Nullable tx_new(void) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess); if (t->chats == nullptr) { mess_kill(t->mess); free(t); return nullptr; } return t; }"
                , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
                , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
                , "void chats_move(Chats *_Nonnull c, Mess *_Nonnull m) { c->mess = m; }"
                ]
            errs `shouldContain` ["left tx_stop t->mess->conns->object"]

    describe "objects that may not be there" $ do
        it "knows that a struct is gone if it was freed or never there" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Mes { Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } if (s->fwd != nullptr) { set_reply(s->fwd, nullptr, nullptr); } free(s); }"
            , "static void ann_kill(Ann *_Nullable a) { if (a == nullptr) { return; } set_request(a->fwd, nullptr, nullptr); free(a); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "static Mes *_Nullable mes_new(bool server, bool ann) { Mes *m = (Mes *)calloc(1, sizeof(Mes)); if (m == nullptr) { return nullptr; } if (ann) { m->fwd = fwd_new(); if (m->fwd != nullptr) { m->ann = ann_new(m->fwd); } } if (server) { m->srv = srv_new(m->fwd); if (m->srv == nullptr) { if (m->ann != nullptr) { ann_kill(m->ann); } fwd_kill(m->fwd); free(m); return nullptr; } } return m; }"
            , "static void mes_kill(Mes *_Nullable m) { if (m == nullptr) { return; } srv_kill(m->srv); if (m->ann != nullptr) { ann_kill(m->ann); } if (m->fwd != nullptr) { fwd_run(m->fwd, 1); } fwd_kill(m->fwd); free(m); }"
            , "Tox *_Nullable tox_new(bool server, bool ann) { Tox *t = (Tox *)calloc(1, sizeof(Tox)); if (t == nullptr) { return nullptr; } Mes *m = mes_new(server, ann); if (m == nullptr) { free(t); return nullptr; } t->m = m; return t; }"
            , "void tox_kill(Tox *_Nullable t) { if (t == nullptr) { return; } mes_kill(t->m); free(t); }"
            ] `shouldReport` []

        it "knows it where several callees may get a null pointer" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Extra { int e; } Extra;"
            , "typedef struct Mes { Extra *_Nullable x0; Extra *_Nullable x1;  Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } if (s->fwd != nullptr) { set_reply(s->fwd, nullptr, nullptr); } free(s); }"
            , "static void ann_kill(Ann *_Nullable a) { if (a == nullptr) { return; } set_request(a->fwd, nullptr, nullptr); free(a); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "static Mes *_Nullable mes_new(bool server, bool ann) { Mes *m = (Mes *)calloc(1, sizeof(Mes)); if (m == nullptr) { return nullptr; } if (ann) { m->fwd = fwd_new(); if (m->fwd != nullptr) { m->ann = ann_new(m->fwd); } } if (server) { m->srv = srv_new(m->fwd); if (m->srv == nullptr) { if (m->ann != nullptr) { ann_kill(m->ann); } fwd_kill(m->fwd); free(m); return nullptr; } } return m; }"
            , "static void extra_kill(Extra *_Nullable x) { if (x == nullptr) { return; } free(x); }"
            , "static void mes_kill(Mes *_Nullable m) { if (m == nullptr) { return; } srv_kill(m->srv); if (m->ann != nullptr) { ann_kill(m->ann); } if (m->fwd != nullptr) { fwd_run(m->fwd, 1); } extra_kill(m->x0); extra_kill(m->x1); fwd_kill(m->fwd); free(m); }"
            , "Tox *_Nullable tox_new(bool server, bool ann) { Tox *t = (Tox *)calloc(1, sizeof(Tox)); if (t == nullptr) { return nullptr; } Mes *m = mes_new(server, ann); if (m == nullptr) { free(t); return nullptr; } t->m = m; return t; }"
            , "void tox_kill(Tox *_Nullable t) { if (t == nullptr) { return; } mes_kill(t->m); free(t); }"
            , "void tox_more(Tox *_Nonnull t) { if (t->m->x0 == nullptr) { t->m->x0 = (Extra *)calloc(1, sizeof(Extra)); } if (t->m->x1 == nullptr) { t->m->x1 = (Extra *)calloc(1, sizeof(Extra)); } }"
            ] `shouldReport` []

        it "still reports a callback called after its target struct was freed" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Mes { Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } free(s); }"
            , "static void ann_kill(Ann *_Nullable a) { if (a == nullptr) { return; } set_request(a->fwd, nullptr, nullptr); free(a); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "static Mes *_Nullable mes_new(bool server, bool ann) { Mes *m = (Mes *)calloc(1, sizeof(Mes)); if (m == nullptr) { return nullptr; } if (ann) { m->fwd = fwd_new(); if (m->fwd != nullptr) { m->ann = ann_new(m->fwd); } } if (server) { m->srv = srv_new(m->fwd); if (m->srv == nullptr) { if (m->ann != nullptr) { ann_kill(m->ann); } fwd_kill(m->fwd); free(m); return nullptr; } } return m; }"
            , "static void mes_kill(Mes *_Nullable m) { if (m == nullptr) { return; } srv_kill(m->srv); if (m->ann != nullptr) { ann_kill(m->ann); } if (m->fwd != nullptr) { fwd_run(m->fwd, 1); } fwd_kill(m->fwd); free(m); }"
            , "Tox *_Nullable tox_new(bool server, bool ann) { Tox *t = (Tox *)calloc(1, sizeof(Tox)); if (t == nullptr) { return nullptr; } Mes *m = mes_new(server, ann); if (m == nullptr) { free(t); return nullptr; } t->m = m; return t; }"
            , "void tox_kill(Tox *_Nullable t) { if (t == nullptr) { return; } mes_kill(t->m); free(t); }"
            ] `shouldReport` ["use fwd_run m->fwd->reply_object"]

        it "still reports a struct that got another handler after the child was made" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Mes { Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } if (s->fwd != nullptr) { set_reply(s->fwd, nullptr, nullptr); } free(s); }"
            , "static void ann_kill(Ann *_Nullable a) { if (a == nullptr) { return; } set_request(a->fwd, nullptr, nullptr); free(a); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "static Mes *_Nullable mes_new(bool server, bool ann) { Mes *m = (Mes *)calloc(1, sizeof(Mes)); if (m == nullptr) { return nullptr; } if (server) { m->srv = srv_new(m->fwd); if (m->srv == nullptr) { if (m->ann != nullptr) { ann_kill(m->ann); } fwd_kill(m->fwd); free(m); return nullptr; } } if (ann) { m->fwd = fwd_new(); if (m->fwd != nullptr) { m->ann = ann_new(m->fwd); } } if (m->fwd != nullptr && m->srv != nullptr) { set_reply(m->fwd, on_reply, m->srv); } return m; }"
            , "static void mes_kill(Mes *_Nullable m) { if (m == nullptr) { return; } srv_kill(m->srv); if (m->ann != nullptr) { ann_kill(m->ann); } if (m->fwd != nullptr) { fwd_run(m->fwd, 1); } fwd_kill(m->fwd); free(m); }"
            , "Tox *_Nullable tox_new(bool server, bool ann) { Tox *t = (Tox *)calloc(1, sizeof(Tox)); if (t == nullptr) { return nullptr; } Mes *m = mes_new(server, ann); if (m == nullptr) { free(t); return nullptr; } t->m = m; return t; }"
            , "void tox_kill(Tox *_Nullable t) { if (t == nullptr) { return; } mes_kill(t->m); free(t); }"
            ] `shouldReport` ["use fwd_run m->fwd->reply_object", "left tox_kill t->m->srv->fwd->reply_object"]

        it "does not take an object for freed if the pointer to it may be null" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Mes { Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } free(s); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "typedef struct Box { Fwd *_Nullable a; Fwd *_Nullable b; } Box;"
            , "static void box_a(Box *_Nonnull b) { fwd_kill(b->a); }"
            , "int go(bool c) { Fwd *x = fwd_new(); if (x == nullptr) { return 0; } Srv *s = srv_new(x); if (s == nullptr) { free(x); return 0; } int n = 0; Box b = {nullptr}; b.b = x; if (c) { b.a = x; } srv_kill(s); box_a(&b); if (!c) { n = fwd_run(b.b, 1); } return n; }"
            ] `shouldReport` ["use fwd_run (memory from fwd_new, line 22)->reply_object", "left go (memory from fwd_new, line 22)->reply_object"]

        it "does not take a new object for the freed one" $
            [ "typedef int reply_cb(void *_Nullable object, int v);"
            , "typedef struct Fwd { reply_cb *_Nullable reply; void *_Nullable reply_object; reply_cb *_Nullable request; void *_Nullable request_object; } Fwd;"
            , "typedef struct Srv { Fwd *_Nullable fwd; int hits; } Srv;"
            , "typedef struct Ann { Fwd *_Nonnull fwd; int hits; } Ann;"
            , "typedef struct Conf Conf;"
            , "typedef struct Mes { Fwd *_Nullable fwd; Srv *_Nullable srv; Ann *_Nullable ann; Conf *_Nullable conf; } Mes;"
            , "struct Conf { Mes *_Nonnull m; int hits; };"
            , "typedef struct Tox { Mes *_Nonnull m; int id; } Tox;"
            , "static void set_reply(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->reply = cb; f->reply_object = object; }"
            , "static void set_request(Fwd *_Nonnull f, reply_cb *_Nullable cb, void *_Nullable object) { f->request = cb; f->request_object = object; }"
            , "static int on_reply(void *_Nullable object, int v) { Srv *s = (Srv *)object; if (s == nullptr) { return 0; } s->hits += v; return s->hits; }"
            , "static int on_request(void *_Nullable object, int v) { Ann *a = (Ann *)object; if (a == nullptr) { return 0; } a->hits += v; return a->hits; }"
            , "static int on_conf(void *_Nullable object, int v) { Conf *c = (Conf *)object; if (c == nullptr) { return 0; } c->hits += v; return c->hits; }"
            , "static int fwd_run(Fwd *_Nonnull f, int v) { int n = 0; if (f->reply != nullptr) { n += f->reply(f->reply_object, v); } if (f->request != nullptr) { n += f->request(f->request_object, v); } return n; }"
            , "static Fwd *_Nullable fwd_new(void) { Fwd *f = (Fwd *)calloc(1, sizeof(Fwd)); return f; }"
            , "static Srv *_Nullable srv_new(Fwd *_Nullable fwd) { Srv *s = (Srv *)calloc(1, sizeof(Srv)); if (s == nullptr) { return nullptr; } if (fwd != nullptr) { s->fwd = fwd; set_reply(fwd, on_reply, s); } return s; }"
            , "static Ann *_Nullable ann_new(Fwd *_Nonnull fwd) { Ann *a = (Ann *)calloc(1, sizeof(Ann)); if (a == nullptr) { return nullptr; } a->fwd = fwd; set_request(fwd, on_request, a); return a; }"
            , "static void srv_kill(Srv *_Nullable s) { if (s == nullptr) { return; } free(s); }"
            , "static void fwd_kill(Fwd *_Nullable f) { if (f == nullptr) { return; } free(f); }"
            , "typedef struct Box { Fwd *_Nullable a; Fwd *_Nullable b; } Box;"
            , "static void box_a(Box *_Nonnull b) { fwd_kill(b->a); }"
            , "int box_new(Box *_Nonnull b) { Srv *s = srv_new(nullptr); if (s == nullptr) { return 0; } box_a(b); b->a = fwd_new(); if (b->a == nullptr) { srv_kill(s); return 0; } set_reply(b->a, on_reply, s); srv_kill(s); return fwd_run(b->a, 1); }"
            ] `shouldReport` ["use fwd_run (memory from fwd_new, line 22)->reply_object", "left box_new (memory from fwd_new, line 22)->reply_object"]

    describe "types of freed objects" $ do
        it "knows the type of an object behind a void * from the callee that frees it" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } invoke(m); msi_kill(s, m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            ] `shouldReport` []

        it "knows it from an earlier call as well" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } invoke(m); msi_kill(s, m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            , "static void handle_pop0(Sess *_Nonnull s, Msi *_Nonnull m) { s->sent = invoke(m); }"
            , "void timeout(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop0(s, m); m = msi_get(s, id); if (m != nullptr) { msi_kill(s, m); } }"
            , "void av_status(Av *_Nonnull av, uint32_t id) { timeout(av->msi, id); }"
            ] `shouldReport` []

        it "still reports a node that is freed without taking it out" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } invoke(m); free(m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            ] `shouldReport` ["left packet s->calls", "left packet s->calls->next"]

        it "still reports a node that the callback frees" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); free(m); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } invoke(m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            ] `shouldReport` ["left packet s->calls", "left packet s->calls->next"]

        it "still reports the second node that is freed behind the void *" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } invoke(m); Av *av = (Av *)s->user_data; if (av != nullptr && av->calls != nullptr) { free(av->calls); } msi_kill(s, m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            ] `shouldReport` ["left packet s->user_data->calls"]

        it "uses its own type for an object that the callee takes for another struct" $
            [ "typedef struct Base { int kind; } Base;"
            , "typedef struct Item Item;"
            , "struct Item { int kind; int more; Item *_Nullable next; };"
            , "typedef struct Box { Item *_Nullable first; Item *_Nullable last; int n; } Box;"
            , "static void base_free(Base *_Nonnull b) { b->kind = 0; free(b); }"
            , "bool box_add(Box *_Nonnull x, int k) { Item *i = (Item *)calloc(1, sizeof(Item)); if (i == nullptr) { return false; } i->more = k; i->next = x->first; x->first = i; return true; }"
            , "static Item *_Nullable box_find(Box *_Nonnull x, int k) { for (Item *it = x->first; it != nullptr; it = it->next) { if (it->more == k) { return it; } } return nullptr; }"
            , "void box_pop(Box *_Nonnull x) { Item *i = x->first; if (i == nullptr) { return; } x->last = i; x->first = i->next; base_free((Base *)i); }"
            , "int box_top(Box *_Nonnull x) { return x->last != nullptr ? x->last->more : 0; }"
            ] `shouldReport` ["left box_pop x->last"]

        it "does so if the callee only knows the first field of the struct" $
            [ "typedef struct Base { int kind; } Base;"
            , "typedef struct Item Item;"
            , "struct Item { Base base; int more; Item *_Nullable next; };"
            , "typedef struct Box { Item *_Nullable first; Item *_Nullable last; int n; } Box;"
            , "static void base_free(Base *_Nonnull b) { b->kind = 0; free(b); }"
            , "bool box_add(Box *_Nonnull x, int k) { Item *i = (Item *)calloc(1, sizeof(Item)); if (i == nullptr) { return false; } i->more = k; i->next = x->first; x->first = i; return true; }"
            , "static Item *_Nullable box_find(Box *_Nonnull x, int k) { for (Item *it = x->first; it != nullptr; it = it->next) { if (it->more == k) { return it; } } return nullptr; }"
            , "void box_pop(Box *_Nonnull x) { Item *i = x->first; if (i == nullptr) { return; } x->first = i->next; base_free((Base *)i); x->n = i->more; }"
            ] `shouldReport` ["deref i"]

        it "reports what a callback frees through the node of a list if the caller uses it after that" $
            [ "typedef struct Sess Sess;"
            , "typedef struct Msi Msi;"
            , "typedef struct Call Call;"
            , "typedef struct Av Av;"
            , "typedef int end_cb(void *_Nullable object, Msi *_Nonnull m);"
            , "struct Msi { Sess *_Nonnull sess; uint32_t id; int state; Msi *_Nullable next; Msi *_Nullable prev; };"
            , "struct Sess { Msi *_Nullable calls; int sent; void *_Nullable user_data; end_cb *_Nullable end; };"
            , "struct Call { Av *_Nonnull av; uint32_t id; int bits; Call *_Nullable next; Call *_Nullable prev; Msi *_Nullable msi; };"
            , "struct Av { Sess *_Nonnull msi; Call *_Nullable calls; int seen; };"
            , "static Msi *_Nullable msi_get(Sess *_Nonnull s, uint32_t id) { for (Msi *it = s->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Msi *_Nullable msi_add(Sess *_Nonnull s, uint32_t id) { Msi *rc = (Msi *)calloc(1, sizeof(Msi)); if (rc == nullptr) { return nullptr; } rc->sess = s; rc->id = id; rc->prev = nullptr; rc->next = s->calls; if (s->calls != nullptr) { s->calls->prev = rc; } s->calls = rc; return rc; }"
            , "static Call *_Nullable call_get(Av *_Nonnull av, uint32_t id) { for (Call *it = av->calls; it != nullptr; it = it->next) { if (it->id == id) { return it; } } return nullptr; }"
            , "static Call *_Nullable call_add(Av *_Nonnull av, uint32_t id) { Call *rc = (Call *)calloc(1, sizeof(Call)); if (rc == nullptr) { return nullptr; } rc->av = av; rc->id = id; rc->prev = nullptr; rc->next = av->calls; if (av->calls != nullptr) { av->calls->prev = rc; } av->calls = rc; return rc; }"
            , "static void msi_kill(Sess *_Nonnull s, Msi *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static void call_kill(Av *_Nonnull s, Call *_Nonnull call) { if (call->prev != nullptr) { call->prev->next = call->next; } else { s->calls = call->next; } if (call->next != nullptr) { call->next->prev = call->prev; } free(call); }"
            , "static int invoke(Msi *_Nonnull m) { Sess *s = m->sess; if (s->end == nullptr) { return 0; } return s->end(s->user_data, m); }"
            , "static int on_end(void *_Nullable object, Msi *_Nonnull m) { Av *av = (Av *)object; if (av == nullptr) { return 0; } Call *c = call_get(av, m->id); if (c != nullptr) { call_kill(av, c); } return 1; }"
            , "Av *_Nullable av_new(void) { Av *av = (Av *)calloc(1, sizeof(Av)); if (av == nullptr) { return nullptr; } Sess *s = (Sess *)calloc(1, sizeof(Sess)); if (s == nullptr) { free(av); return nullptr; } s->user_data = av; s->end = on_end; av->msi = s; return av; }"
            , "bool av_add(Av *_Nonnull av, uint32_t id) { Msi *m = msi_add(av->msi, id); if (m == nullptr) { return false; } return call_add(av, id) != nullptr; }"
            , "int av_sum(Av *_Nonnull av) { int n = 0; for (Call *it = av->calls; it != nullptr; it = it->next) { n += it->bits; } for (Msi *it = av->msi->calls; it != nullptr; it = it->next) { n += it->state; } return n; }"
            , "static void handle_pop(Sess *_Nonnull s, Msi *_Nonnull m) { if (s->end == nullptr) { return; } Av *av = (Av *)s->user_data; if (av == nullptr) { return; } Call *c = call_get(av, m->id); invoke(m); if (c != nullptr) { m->state = c->bits; } msi_kill(s, m); }"
            , "void packet(Sess *_Nonnull s, uint32_t id) { Msi *m = msi_get(s, id); if (m == nullptr) { return; } handle_pop(s, m); }"
            , "void av_recv(Av *_Nonnull av, uint32_t id) { packet(av->msi, id); }"
            ] `shouldReport` ["use handle_pop s->user_data->calls", "use handle_pop s->user_data->calls->next"]

        it "keeps two encoders from Opus apart" $
            [ "int f(int *_Nonnull st) { OpusEncoder *a = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (a == nullptr) { return 0; } OpusEncoder *b = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (b == nullptr) { opus_encoder_destroy(a); return 0; } opus_encoder_destroy(a); const int r = opus_encoder_ctl(b, OPUS_SET_COMPLEXITY(1)); opus_encoder_destroy(b); return r; }"
            ] `shouldReport` []

        it "reports an encoder that is used after it was destroyed" $
            [ "int f(int *_Nonnull st) { OpusEncoder *a = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (a == nullptr) { return 0; } OpusEncoder *b = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (b == nullptr) { opus_encoder_destroy(a); return 0; } opus_encoder_destroy(a); const int r = opus_encoder_ctl(a, OPUS_SET_COMPLEXITY(1)); opus_encoder_destroy(b); return r; }"
            ] `shouldReport` ["opus_encoder_ctl#1 a"]

        it "reports the second name of an encoder that was destroyed" $
            [ "int f(int *_Nonnull st) { OpusEncoder *a = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (a == nullptr) { return 0; } OpusEncoder *b = opus_encoder_create(8000, 1, OPUS_APPLICATION_VOIP, st); if (b == nullptr) { opus_encoder_destroy(a); return 0; } a = b; opus_encoder_destroy(a); return opus_encoder_ctl(b, OPUS_SET_COMPLEXITY(1)); }"
            ] `shouldReport` ["opus_encoder_ctl#1 b"]

    describe "elements of an array that move" $ do
        it "takes the elements of an array that move up to have different objects" $
            [ "typedef struct Msg { int n; } Msg;"
            , "typedef struct Slot { int key; Msg *_Nullable buf; } Slot;"
            , "typedef struct List { int used; Slot slot[3]; Msg *_Nullable last; } List;"
            , "static Msg *_Nullable msg_new(int n) { Msg *m = (Msg *)calloc(1, sizeof(Msg)); if (m == nullptr) { return nullptr; } m->n = n; return m; }"
            , "static int fill(List *_Nonnull l, uint8_t i) { if (i >= 3) { return 0; } Slot *const s = &l->slot[i]; if (s->buf == nullptr) { Msg *m = msg_new(i); if (m == nullptr) { return 0; } s->buf = m; } return 1; }"
            , "static void deliver(List *_Nonnull l, uint8_t i) { if (i >= 3) { return; } Msg *m = l->slot[i].buf; l->slot[i].buf = nullptr; free(m); for (uint8_t k = i; k + 1 < 3; ++k) { l->slot[k] = l->slot[k + 1]; } const Slot empty = {0}; l->slot[2] = empty; }"
            , "void run(List *_Nonnull l) { if (fill(l, 1) == 0) { return; } deliver(l, 0); deliver(l, 0); }"
            ] `shouldReport` []

        it "doesn't if the last element isn't emptied after that" $
            [ "typedef struct Msg { int n; } Msg;"
            , "typedef struct Slot { int key; Msg *_Nullable buf; } Slot;"
            , "typedef struct List { int used; Slot slot[3]; Msg *_Nullable last; } List;"
            , "static Msg *_Nullable msg_new(int n) { Msg *m = (Msg *)calloc(1, sizeof(Msg)); if (m == nullptr) { return nullptr; } m->n = n; return m; }"
            , "static int fill(List *_Nonnull l, uint8_t i) { if (i >= 3) { return 0; } Slot *const s = &l->slot[i]; if (s->buf == nullptr) { Msg *m = msg_new(i); if (m == nullptr) { return 0; } s->buf = m; } return 1; }"
            , "static void deliver(List *_Nonnull l, uint8_t i) { if (i >= 3) { return; } Msg *m = l->slot[i].buf; l->slot[i].buf = nullptr; free(m); for (uint8_t k = i; k + 1 < 3; ++k) { l->slot[k] = l->slot[k + 1]; } }"
            , "void run(List *_Nonnull l) { if (fill(l, 1) == 0) { return; } deliver(l, 0); deliver(l, 0); }"
            ] `shouldReport` ["left run l->slot[1].buf"]

        it "doesn't if another element is emptied" $
            [ "typedef struct Msg { int n; } Msg;"
            , "typedef struct Slot { int key; Msg *_Nullable buf; } Slot;"
            , "typedef struct List { int used; Slot slot[3]; Msg *_Nullable last; } List;"
            , "static Msg *_Nullable msg_new(int n) { Msg *m = (Msg *)calloc(1, sizeof(Msg)); if (m == nullptr) { return nullptr; } m->n = n; return m; }"
            , "static int fill(List *_Nonnull l, uint8_t i) { if (i >= 3) { return 0; } Slot *const s = &l->slot[i]; if (s->buf == nullptr) { Msg *m = msg_new(i); if (m == nullptr) { return 0; } s->buf = m; } return 1; }"
            , "static void deliver(List *_Nonnull l, uint8_t i) { if (i >= 3) { return; } Msg *m = l->slot[i].buf; l->slot[i].buf = nullptr; free(m); for (uint8_t k = i; k + 1 < 3; ++k) { l->slot[k] = l->slot[k + 1]; } const Slot empty = {0}; l->slot[0] = empty; }"
            , "void run(List *_Nonnull l) { if (fill(l, 1) == 0) { return; } deliver(l, 0); deliver(l, 0); }"
            ] `shouldReport` ["left run l->slot[1].buf"]

        it "doesn't if the loop stops before the last element" $
            [ "typedef struct Msg { int n; } Msg;"
            , "typedef struct Slot { int key; Msg *_Nullable buf; } Slot;"
            , "typedef struct List { int used; Slot slot[3]; Msg *_Nullable last; } List;"
            , "static Msg *_Nullable msg_new(int n) { Msg *m = (Msg *)calloc(1, sizeof(Msg)); if (m == nullptr) { return nullptr; } m->n = n; return m; }"
            , "static int fill(List *_Nonnull l, uint8_t i) { if (i >= 3) { return 0; } Slot *const s = &l->slot[i]; if (s->buf == nullptr) { Msg *m = msg_new(i); if (m == nullptr) { return 0; } s->buf = m; } return 1; }"
            , "static void deliver(List *_Nonnull l, uint8_t i) { if (i >= 3) { return; } Msg *m = l->slot[i].buf; l->slot[i].buf = nullptr; free(m); for (uint8_t k = i; k + 1 < 2; ++k) { l->slot[k] = l->slot[k + 1]; } const Slot empty = {0}; l->slot[2] = empty; }"
            , "void run(List *_Nonnull l) { if (fill(l, 1) == 0) { return; } deliver(l, 0); deliver(l, 0); }"
            ] `shouldReport` ["left run l->slot[1].buf"]

        it "doesn't if the new object is stored somewhere else as well" $
            [ "typedef struct Msg { int n; } Msg;"
            , "typedef struct Slot { int key; Msg *_Nullable buf; } Slot;"
            , "typedef struct List { int used; Slot slot[3]; Msg *_Nullable last; } List;"
            , "static Msg *_Nullable msg_new(List *_Nonnull l, int n) { Msg *m = (Msg *)calloc(1, sizeof(Msg)); if (m == nullptr) { return nullptr; } m->n = n; l->last = m; return m; }"
            , "static int fill(List *_Nonnull l, uint8_t i) { if (i >= 3) { return 0; } Slot *const s = &l->slot[i]; if (s->buf == nullptr) { Msg *m = msg_new(l, i); if (m == nullptr) { return 0; } s->buf = m; } return 1; }"
            , "static void deliver(List *_Nonnull l, uint8_t i) { if (i >= 3) { return; } Msg *m = l->slot[i].buf; l->slot[i].buf = nullptr; free(m); for (uint8_t k = i; k + 1 < 3; ++k) { l->slot[k] = l->slot[k + 1]; } const Slot empty = {0}; l->slot[2] = empty; }"
            , "void run(List *_Nonnull l) { if (fill(l, 1) == 0) { return; } deliver(l, 0); deliver(l, 0); }"
            ] `shouldReport` ["left run l->slot[1].buf", "left run l->last"]

    describe "counted objects that a struct has" $ do
        it "reports a struct that's freed with an object that nobody released" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } free(c); }"
            ] `shouldReport` ["count Lost c->watch"]

        it "accepts it if the object is released first" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } ev_del(c->ev, c->watch); free(c); }"
            ] `shouldReport` []

        it "reports it if the struct is zeroed before the free" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } memset(c, 0, sizeof(Con)); free(c); }"
            ] `shouldReport` ["count Lost c->watch"]

        it "reports it if the object is only released on one path" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } if (c->id == 3) { ev_del(c->ev, c->watch); } free(c); }"
            ] `shouldReport` ["count Lost c->watch"]

        it "accepts it if the object is released on each path" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } if (c->id == 3) { ev_del(c->ev, c->watch); } else { ev_del(c->ev, c->watch); } free(c); }"
            ] `shouldReport` []

        it "accepts it if the object is only released where there is one" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } if (c->watch != nullptr) { ev_del(c->ev, c->watch); } free(c); }"
            ] `shouldReport` []

        it "accepts it if a helper releases the object" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "static void con_stop(Con *_Nonnull c) { ev_del(c->ev, c->watch); c->watch = nullptr; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } con_stop(c); free(c); }"
            ] `shouldReport` []

        it "reports a field that gets another object while it still has one" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } ev_del(c->ev, c->watch); free(c); }"
            , "void con_again(Con *_Nonnull c) { c->watch = ev_add(c->ev, handle, c); }"
            ] `shouldReport` ["count Lost c->watch"]

        it "accepts a field that gets another object after the release" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } ev_del(c->ev, c->watch); free(c); }"
            , "void con_again(Con *_Nonnull c) { ev_del(c->ev, c->watch); c->watch = ev_add(c->ev, handle, c); }"
            ] `shouldReport` []

        it "reports new memory that's freed with its object" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "Con *_Nullable con_two(Ev *_Nonnull ev, int id) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr || id < 0) { free(c); return nullptr; } return c; }"
            ] `shouldReport` ["count Lost (memory from calloc, line 16)->watch"]

        it "reports what a constructor made if only the struct is freed" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void con_kill(Con *_Nullable c) { if (c == nullptr) { return; } ev_del(c->ev, c->watch); free(c); }"
            , "Con *_Nullable con_two(Ev *_Nonnull ev, int id) { Con *c = con_new(ev); if (c == nullptr) { return nullptr; } if (id < 0) { free(c); return nullptr; } c->id = id; return c; }"
            ] `shouldReport` ["count Lost (memory from con_new, line 17)->watch"]

        it "reports an array of objects that's freed without releasing any" $
            [ "typedef struct Watch Watch;"
            , "typedef struct Ev Ev;"
            , "typedef struct Con Con;"
            , "typedef void handler_cb(void *_Nonnull obj);"
            , "struct Watch { handler_cb *_Nonnull handler; void *_Nullable obj; bool deleted; Watch *_Nullable next_deleted; };"
            , "struct Ev { Watch *_Nullable slots[8]; uint32_t used; uint32_t count; bool running; Watch *_Nullable deleted; };"
            , "struct Con { Ev *_Nonnull ev; Watch *_Nullable watch; int id; };"
            , "typedef struct Tab { Ev *_Nonnull ev; Watch *_Nullable *_Nullable many; int id; } Tab;"
            , "typedef struct Old { Ev *_Nonnull ev; Watch *_Nullable watch; int id; } Old;"
            , "static Watch *_Nullable ev_add(Ev *_Nonnull ev, handler_cb *_Nonnull handler, void *_Nonnull obj) { if (ev->count >= 8) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->handler = handler; w->obj = obj; if (ev->used >= 8) { free(w); return nullptr; } ev->slots[ev->used] = w; ++ev->used; ++ev->count; return w; }"
            , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } for (uint32_t i = 0; i < ev->used && i < 8; ++i) { if (ev->slots[i] == w) { --ev->used; ev->slots[i] = ev->slots[ev->used & 7]; break; } } --ev->count; if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
            , "static void handle(void *_Nonnull obj) { Con *c = (Con *)obj; ++c->id; }"
            , "static void handle_tab(void *_Nonnull obj) { Tab *t = (Tab *)obj; ++t->id; }"
            , "static void handle_old(void *_Nonnull obj) { Old *o = (Old *)obj; ++o->id; }"
            , "Old *_Nullable old_new(Ev *_Nonnull ev) { Old *o = (Old *)calloc(1, sizeof(Old)); if (o == nullptr) { return nullptr; } o->ev = ev; o->watch = ev_add(ev, handle_old, o); return o; }"
            , "void old_kill(Old *_Nullable o) { if (o == nullptr) { return; } ev_del(o->ev, o->watch); free(o); }"
            , "Con *_Nullable con_new(Ev *_Nonnull ev) { Con *c = (Con *)calloc(1, sizeof(Con)); if (c == nullptr) { return nullptr; } c->ev = ev; c->watch = ev_add(ev, handle, c); if (c->watch == nullptr) { free(c); return nullptr; } return c; }"
            , "void tab_kill(Tab *_Nonnull t) { free(t->many); free(t); }"
            , "Tab *_Nullable tab_new(Ev *_Nonnull ev) { Tab *t = (Tab *)calloc(1, sizeof(Tab)); if (t == nullptr) { return nullptr; } t->ev = ev; t->many = (Watch **)calloc(2, sizeof(Watch *)); if (t->many == nullptr) { free(t); return nullptr; } for (uint32_t i = 0; i < 2; ++i) { t->many[i] = ev_add(ev, handle_tab, t); } return t; }"
            ] `shouldReport` ["count Lost t->many"]

        it "reports an array of structs with objects that nobody released" $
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
            , "void server_kill(Server *_Nullable s) { if (s == nullptr) { return; } for (uint32_t i = 0; i < 8; ++i) { conn_kill(s, &s->incoming[i]); } free(s); }"
            ] `shouldReport` ["count Lost s->confirmed[*].watch"]

    describe "objects that two structs hold" $ do
        it "reports the pointer in another struct" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; }"
            , "void drop(Root *_Nonnull r) { free(r->main); r->main = nullptr; }"
            ] `shouldReport` ["left drop r->in.conn"]

        it "accepts a pointer that's cleared before the free" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; }"
            , "void drop(Root *_Nonnull r) { r->in.conn = nullptr; free(r->main); r->main = nullptr; }"
            ] `shouldReport` []

        it "accepts a pointer that's cleared after the free" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; }"
            , "void drop(Root *_Nonnull r) { free(r->main); r->main = nullptr; r->in.conn = nullptr; }"
            ] `shouldReport` []

        it "reports the pointer if the one in another struct is cleared" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; }"
            , "void drop(Root *_Nonnull r) { r->other.conn = nullptr; free(r->main); r->main = nullptr; }"
            ] `shouldReport` ["left drop r->in.conn"]

        it "reports a pointer that's cleared on one way only" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; }"
            , "void drop(Root *_Nonnull r, int flag) { if (flag == 1) { r->in.conn = nullptr; } free(r->main); r->main = nullptr; }"
            ] `shouldReport` ["left drop r->in.conn"]

        it "reports a copy of the other pointer" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void attach(Root *_Nonnull r) { r->in.conn = r->main; r->other.conn = r->main; }"
            , "void drop(Root *_Nonnull r) { r->in.conn = r->other.conn; r->other.conn = nullptr; free(r->main); r->main = nullptr; }"
            ] `shouldReport` ["left drop r->in.conn"]

        it "accepts an object that moved to another place" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Conn *_Nullable main; Peer in; Peer other; } Root;"
            , "void open_conn(Root *_Nonnull r) { if (r->main == nullptr) { r->main = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void take(Root *_Nonnull r) { if (r->in.conn != nullptr) { return; } r->in.conn = r->main; r->main = nullptr; }"
            , "void drop(Root *_Nonnull r) { free(r->main); r->main = nullptr; }"
            ] `shouldReport` []

        it "reports a handler that still has the object" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; } Net;"
            , "typedef struct Dev { Net *_Nonnull net; int x; } Dev;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "Dev *_Nullable dev_new(Net *_Nonnull net) { Dev *d = (Dev *)calloc(1, sizeof(Dev)); if (d == nullptr) { return nullptr; } d->net = net; reg(net, 1, d); reg(net, 2, d); return d; }"
            , "void dev_kill(Dev *_Nullable d) { if (d == nullptr) { return; } reg(d->net, 1, nullptr); free(d); }"
            ] `shouldReport` ["left dev_kill d->net->slots[2].object"]

        it "accepts an object that removes all of its handlers" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; } Net;"
            , "typedef struct Dev { Net *_Nonnull net; int x; } Dev;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "Dev *_Nullable dev_new(Net *_Nonnull net) { Dev *d = (Dev *)calloc(1, sizeof(Dev)); if (d == nullptr) { return nullptr; } d->net = net; reg(net, 1, d); reg(net, 2, d); return d; }"
            , "void dev_kill(Dev *_Nullable d) { if (d == nullptr) { return; } reg(d->net, 1, nullptr); reg(d->net, 2, nullptr); free(d); }"
            ] `shouldReport` []

        it "accepts handlers that go away after the object" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; } Net;"
            , "typedef struct Dev { Net *_Nonnull net; int x; } Dev;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "typedef struct Top { Net *_Nullable net; Dev *_Nullable dev; } Top;"
            , "static void dev_kill(Dev *_Nullable d) { if (d == nullptr) { return; } free(d); }"
            , "static Dev *_Nullable dev_new(Net *_Nonnull net) { Dev *d = (Dev *)calloc(1, sizeof(Dev)); if (d == nullptr) { return nullptr; } d->net = net; reg(net, 1, d); reg(net, 2, d); return d; }"
            , "void top_kill(Top *_Nullable t) { if (t == nullptr) { return; } dev_kill(t->dev); free(t->net); free(t); }"
            , "Top *_Nullable top_new(void) { Top *t = (Top *)calloc(1, sizeof(Top)); if (t == nullptr) { return nullptr; } t->net = (Net *)calloc(1, sizeof(Net)); if (t->net == nullptr) { free(t); return nullptr; } t->dev = dev_new(t->net); return t; }"
            ] `shouldReport` []

        it "accepts an object that leads back to its only holder" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rtp { void *_Nullable call; int n; } Rtp;"
            , "typedef struct Call { Rtp *_Nullable rtp; Rtp *_Nullable vid; } Call;"
            , "static Rtp *_Nullable rtp_new(void *_Nullable call) { Rtp *s = (Rtp *)calloc(1, sizeof(Rtp)); if (s == nullptr) { return nullptr; } s->call = call; return s; }"
            , "static void rtp_kill(Rtp *_Nullable s) { if (s == nullptr) { return; } free(s); }"
            , "void call_start(Call *_Nonnull c) { if (c->rtp != nullptr || c->vid != nullptr) { return; } c->rtp = rtp_new(c); c->vid = rtp_new(c); }"
            , "void call_end(Call *_Nonnull c) { rtp_kill(c->rtp); c->rtp = nullptr; rtp_kill(c->vid); c->vid = nullptr; }"
            ] `shouldReport` []

        it "accepts an object that points to itself" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Clock { void *_Nullable data; int n; } Clock;"
            , "typedef struct Top { Clock *_Nullable clock; } Top;"
            , "static Clock *_Nullable clock_new(void) { Clock *c = (Clock *)calloc(1, sizeof(Clock)); if (c == nullptr) { return nullptr; } c->data = c; return c; }"
            , "static void clock_free(Clock *_Nullable c) { free(c); }"
            , "void top_open(Top *_Nonnull t) { if (t->clock == nullptr) { t->clock = clock_new(); } }"
            , "void top_close(Top *_Nonnull t) { clock_free(t->clock); t->clock = nullptr; }"
            ] `shouldReport` []

        it "accepts an object that another object leads back to" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Clock { void *_Nullable data; struct Keys *_Nullable keys; } Clock;"
            , "typedef struct Keys { Clock *_Nonnull clock; int n; } Keys;"
            , "typedef struct Top { Clock *_Nullable clock; } Top;"
            , "static Clock *_Nullable clock_new(void) { Clock *c = (Clock *)calloc(1, sizeof(Clock)); if (c == nullptr) { return nullptr; } c->data = c; c->keys = (Keys *)calloc(1, sizeof(Keys)); if (c->keys != nullptr) { c->keys->clock = c; } return c; }"
            , "static void clock_free(Clock *_Nullable c) { if (c != nullptr) { free(c->keys); } free(c); }"
            , "void top_open(Top *_Nonnull t) { if (t->clock == nullptr) { t->clock = clock_new(); } }"
            , "void top_close(Top *_Nonnull t) { clock_free(t->clock); t->clock = nullptr; }"
            ] `shouldReport` []

        it "accepts a handler that's removed through another pointer to the same struct" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; int up; } Net;"
            , "typedef struct Ping { Net *_Nullable net; int n; } Ping;"
            , "typedef struct Dht { Net *_Nullable net; Ping *_Nullable ping; int x; } Dht;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "static Ping *_Nullable ping_new(Net *_Nonnull net, void *_Nullable object) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; reg(net, 1, object); return ping; }"
            , "void dht_kill(Dht *_Nullable d) { if (d == nullptr) { return; } if (d->net != nullptr) { reg(d->net, 1, nullptr); } free(d->ping); free(d); }"
            , "Dht *_Nullable dht_new(Net *_Nonnull net) { Dht *d = (Dht *)calloc(1, sizeof(Dht)); if (d == nullptr) { return nullptr; } d->net = net; d->ping = ping_new(net, d); if (d->ping == nullptr) { dht_kill(d); return nullptr; } return d; }"
            ] `shouldReport` []

        it "doesn't take two pointers for the same if one constructor gives them different structs" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; int up; } Net;"
            , "typedef struct Ping { Net *_Nullable net; int n; } Ping;"
            , "typedef struct Dht { Net *_Nullable net; Ping *_Nullable ping; int x; } Dht;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "static Ping *_Nullable ping_new(Net *_Nonnull net, void *_Nullable object) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; reg(net, 1, object); return ping; }"
            , "void dht_kill(Dht *_Nullable d) { if (d == nullptr) { return; } if (d->net != nullptr) { reg(d->net, 1, nullptr); } free(d->ping); free(d); }"
            , "Dht *_Nullable dht_new(Net *_Nonnull net) { Dht *d = (Dht *)calloc(1, sizeof(Dht)); if (d == nullptr) { return nullptr; } d->net = net; d->ping = ping_new(net, d); return d; }"
            , "Dht *_Nullable dht_new2(Net *_Nonnull net, Net *_Nonnull other) { Dht *d = (Dht *)calloc(1, sizeof(Dht)); if (d == nullptr) { return nullptr; } d->net = net; d->ping = ping_new(other, d); return d; }"
            ] `shouldReport` ["left dht_kill d->ping->net->slots[1].object"]

        it "doesn't take two pointers for the same if they only may be" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; int up; } Net;"
            , "typedef struct Ping { Net *_Nullable net; int n; } Ping;"
            , "typedef struct Dht { Net *_Nullable net; Ping *_Nullable ping; int x; } Dht;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "static Ping *_Nullable ping_new(Net *_Nonnull net, void *_Nullable object) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; reg(net, 1, object); return ping; }"
            , "void dht_kill(Dht *_Nullable d) { if (d == nullptr) { return; } if (d->net != nullptr) { reg(d->net, 1, nullptr); } free(d->ping); free(d); }"
            , "Dht *_Nullable dht_new(Net *_Nonnull net, Net *_Nonnull other, int flag) { Dht *d = (Dht *)calloc(1, sizeof(Dht)); if (d == nullptr) { return nullptr; } d->net = net; Net *use = net; if (flag == 1) { use = other; } d->ping = ping_new(use, d); return d; }"
            ] `shouldReport` ["left dht_kill d->ping->net->slots[1].object"]

        it "doesn't take two pointers for the same if one of them is null later" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Slot { void *_Nullable object; } Slot;"
            , "typedef struct Net { Slot slots[4]; int up; } Net;"
            , "typedef struct Ping { Net *_Nullable net; int n; } Ping;"
            , "typedef struct Dht { Net *_Nullable net; Ping *_Nullable ping; int x; } Dht;"
            , "static void reg(Net *_Nonnull net, int i, void *_Nullable object) { net->slots[i].object = object; }"
            , "static Ping *_Nullable ping_new(Net *_Nonnull net, void *_Nullable object) { Ping *ping = (Ping *)calloc(1, sizeof(Ping)); if (ping == nullptr) { return nullptr; } ping->net = net; reg(net, 1, object); return ping; }"
            , "void dht_kill(Dht *_Nullable d) { if (d == nullptr) { return; } if (d->net != nullptr) { reg(d->net, 1, nullptr); } free(d->ping); free(d); }"
            , "Dht *_Nullable dht_new(Net *_Nonnull net) { Dht *d = (Dht *)calloc(1, sizeof(Dht)); if (d == nullptr) { return nullptr; } d->net = net; d->ping = ping_new(net, d); if (d->ping == nullptr) { dht_kill(d); return nullptr; } return d; }"
            , "void dht_stop(Dht *_Nonnull d) { d->net = nullptr; }"
            ] `shouldReport` ["left dht_kill d->ping->net->slots[1].object"]

        it "reports a struct that's freed before its last user" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Fr { Log *_Nonnull log; int n; } Fr;"
            , "typedef struct Top { Log *_Nullable log; Fr *_Nullable fr; } Top;"
            , "static Log *_Nullable log_new(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Fr *_Nullable fr_new(Log *_Nonnull log) { Fr *fr = (Fr *)calloc(1, sizeof(Fr)); if (fr == nullptr) { return nullptr; } fr->log = log; return fr; }"
            , "static int fr_kill(Fr *_Nullable fr) { if (fr == nullptr) { return 0; } const int n = fr->log->level; free(fr); return n; }"
            , "Top *_Nullable top_new(void) { Top *t = (Top *)calloc(1, sizeof(Top)); if (t == nullptr) { return nullptr; } t->log = log_new(); if (t->log == nullptr) { free(t); return nullptr; } Fr *fr = nullptr; fr = fr_new(t->log); if (fr == nullptr) { free(t->log); free(t); return nullptr; } t->fr = fr; return t; }"
            , "int top_kill(Top *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = fr_kill(t->fr); free(t); return n; }"
            ] `shouldReport` ["use fr_kill t->fr->log"]

        it "accepts a struct that's freed after its last user" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Fr { Log *_Nonnull log; int n; } Fr;"
            , "typedef struct Top { Log *_Nullable log; Fr *_Nullable fr; } Top;"
            , "static Log *_Nullable log_new(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Fr *_Nullable fr_new(Log *_Nonnull log) { Fr *fr = (Fr *)calloc(1, sizeof(Fr)); if (fr == nullptr) { return nullptr; } fr->log = log; return fr; }"
            , "static int fr_kill(Fr *_Nullable fr) { if (fr == nullptr) { return 0; } const int n = fr->log->level; free(fr); return n; }"
            , "Top *_Nullable top_new(void) { Top *t = (Top *)calloc(1, sizeof(Top)); if (t == nullptr) { return nullptr; } t->log = log_new(); if (t->log == nullptr) { free(t); return nullptr; } Fr *fr = nullptr; fr = fr_new(t->log); if (fr == nullptr) { free(t->log); free(t); return nullptr; } t->fr = fr; return t; }"
            , "int top_kill(Top *_Nullable t) { if (t == nullptr) { return 0; } const int n = fr_kill(t->fr); free(t->log); free(t); return n; }"
            ] `shouldReport` []

        it "reports a callback object that isn't cleared on kill" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conns { void *_Nullable object; int n; } Conns;"
            , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
            , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
            , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
            , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
            , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; }  free(c); }"
            , "static Chats *_Nullable chats_new(Mess *_Nonnull mess) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = mess->conns; set_object(mess->conns, c); return c; }"
            , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
            , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
            , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats);  mess_kill(t->mess); free(t); }"
            , "Tx *_Nullable tx_new(void) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess); if (t->chats == nullptr) { mess_kill(t->mess); free(t); return nullptr; } return t; }"
            , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
            , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
            ] `shouldReport` ["left tx_kill t->chats->conns->object", "left tx_stop t->mess->conns->object", "left tx_stop t->chats->conns->object"]

        it "doesn't take the holder for the one of the messenger if the constructor gets another one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conns { void *_Nullable object; int n; } Conns;"
            , "typedef struct Mess { Conns *_Nonnull conns; int n; } Mess;"
            , "typedef struct Chats { Mess *_Nonnull mess; Conns *_Nonnull conns; int x; } Chats;"
            , "typedef struct Tx { Mess *_Nullable mess; Chats *_Nullable chats; } Tx;"
            , "static void set_object(Conns *_Nonnull conns, void *_Nullable object) { conns->object = object; }"
            , "static void chats_kill(Chats *_Nullable c) { if (c == nullptr) { return; } set_object(c->mess->conns, nullptr); free(c); }"
            , "static Chats *_Nullable chats_new(Mess *_Nonnull mess, Conns *_Nonnull conns) { Chats *c = (Chats *)calloc(1, sizeof(Chats)); if (c == nullptr) { return nullptr; } c->mess = mess; c->conns = conns; set_object(conns, c); return c; }"
            , "static void mess_kill(Mess *_Nullable m) { if (m == nullptr) { return; } free(m->conns); free(m); }"
            , "static Mess *_Nullable mess_new(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Conns *conns = (Conns *)calloc(1, sizeof(Conns)); if (conns == nullptr) { free(m); return nullptr; } m->conns = conns; return m; }"
            , "void tx_kill(Tx *_Nullable t) { if (t == nullptr) { return; } chats_kill(t->chats);  mess_kill(t->mess); free(t); }"
            , "Tx *_Nullable tx_new(Conns *_Nonnull other) { Tx *t = (Tx *)calloc(1, sizeof(Tx)); if (t == nullptr) { return nullptr; } t->mess = mess_new(); if (t->mess == nullptr) { free(t); return nullptr; } t->chats = chats_new(t->mess, other); return t; }"
            , "void tx_stop(Tx *_Nonnull t) { chats_kill(t->chats); t->chats = nullptr; }"
            , "int tx_use(const Tx *_Nonnull t) { const Chats *c = t->mess == nullptr ? nullptr : (const Chats *)t->mess->conns->object; return c == nullptr ? 0 : c->x; }"
            ] `shouldReport` ["left tx_kill t->chats->conns->object", "left tx_stop t->chats->conns->object"]

        it "reports a log that's freed before its last user, which got it in a struct with options" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(Log *_Nullable other) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = (Log *)calloc(1, sizeof(Log)); if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = log; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = mg_kill(t->mg); free(t); return n; }"
            ] `shouldReport` ["use mg_kill t->mg->log"]

        it "accepts a log that's freed after its last user, which got it in a struct with options" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(Log *_Nullable other) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = (Log *)calloc(1, sizeof(Log)); if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = log; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } const int n = mg_kill(t->mg); free(t->log); free(t); return n; }"
            ] `shouldReport` []

        it "reports it if the constructor has many ways to fail" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; int k; int j; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o, int *_Nullable err) { if (err != nullptr) { *err = 1; } if (o->n == 1) { return nullptr; } if (o->k == 2) { return nullptr; } if (o->j == 3) { return nullptr; } Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; if (err != nullptr) { *err = 0; } return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(int n) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = (Log *)calloc(1, sizeof(Log)); if (log == nullptr) { free(t); return nullptr; } t->log = log; int err = 0; Opts opts = {nullptr}; opts.n = n; opts.k = n; opts.j = n; opts.log = log; Mg *mg = mg_new(&opts, &err); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = mg_kill(t->mg); free(t); return n; }"
            ] `shouldReport` ["use mg_kill t->mg->log"]

        it "accepts it if the constructor has many ways to fail and the log is freed last" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; int k; int j; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o, int *_Nullable err) { if (err != nullptr) { *err = 1; } if (o->n == 1) { return nullptr; } if (o->k == 2) { return nullptr; } if (o->j == 3) { return nullptr; } Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; if (err != nullptr) { *err = 0; } return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(int n) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = (Log *)calloc(1, sizeof(Log)); if (log == nullptr) { free(t); return nullptr; } t->log = log; int err = 0; Opts opts = {nullptr}; opts.n = n; opts.k = n; opts.j = n; opts.log = log; Mg *mg = mg_new(&opts, &err); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } const int n = mg_kill(t->mg); free(t->log); free(t); return n; }"
            ] `shouldReport` []

        it "reports it if the log is one of two new ones" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Log *_Nullable log_a(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Log *_Nullable log_b(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(int n) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = n == 1 ? log_a() : log_b(); if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = log; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = mg_kill(t->mg); free(t); return n; }"
            ] `shouldReport` ["use mg_kill t->mg->log"]

        it "accepts it if the log is one of two new ones and it's freed last" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Log *_Nullable log_a(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Log *_Nullable log_b(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(int n) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = n == 1 ? log_a() : log_b(); if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = log; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } const int n = mg_kill(t->mg); free(t->log); free(t); return n; }"
            ] `shouldReport` []

        it "accepts a freed log if the options had the other one of the two" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Log *_Nullable log_a(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Log *_Nullable log_b(void) { return (Log *)calloc(1, sizeof(Log)); }"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(int n) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *a = log_a(); Log *b = log_b(); Log *log = n == 1 ? a : b; Log *spare = n == 1 ? b : a; if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = spare; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = mg_kill(t->mg); free(t); return n; }"
            ] `shouldReport` []

        it "reports a freed object in the condition of a choice if the left side frees it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct It { int v; } It;"
            , "typedef struct Bx { It *_Nullable spare; It *_Nullable got; } Bx;"
            , "static Bx *_Nonnull bx_drop(Bx *_Nonnull b) { free(b->spare); b->spare = nullptr; return b; }"
            , "int bx_run(Bx *_Nonnull b, It *_Nonnull x, It *_Nonnull y) { It *s = b->spare; if (s == nullptr) { return 0; } bx_drop(b)->got = s->v == 1 ? x : y; return 1; }"
            ] `shouldReport` ["deref s"]

        it "reports a pointer to the last node of a list if a walk doesn't clear it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rec { struct Rec *_Nullable next; int id; } Rec;"
            , "typedef struct Friend { Rec *_Nullable start; Rec *_Nullable end; int st; } Friend;"
            , "int rec_add(Friend *_Nonnull f) { Rec *r = (Rec *)calloc(1, sizeof(Rec)); if (r == nullptr) { return -1; } r->next = nullptr; Rec *const last = f->end; if (last == nullptr) { f->start = r; } else { last->next = r; } f->end = r; return 0; }"
            , "int rec_use(const Friend *_Nonnull f) { return f->end == nullptr ? 0 : f->end->id; }"
            , "void rec_do(Friend *_Nonnull f, int k) { Rec *r = f->start; while (r != nullptr) { if (r->id == k) { break; } Rec *t = r->next; free(r); f->start = t; r = t; } }"
            ] `shouldReport` ["breaks f->end"]

        it "accepts a pointer to the last node if the walk clears it with the last one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rec { struct Rec *_Nullable next; int id; } Rec;"
            , "typedef struct Friend { Rec *_Nullable start; Rec *_Nullable end; int st; } Friend;"
            , "int rec_add(Friend *_Nonnull f) { Rec *r = (Rec *)calloc(1, sizeof(Rec)); if (r == nullptr) { return -1; } r->next = nullptr; Rec *const last = f->end; if (last == nullptr) { f->start = r; } else { last->next = r; } f->end = r; return 0; }"
            , "int rec_use(const Friend *_Nonnull f) { return f->end == nullptr ? 0 : f->end->id; }"
            , "void rec_do(Friend *_Nonnull f, int k) { Rec *r = f->start; while (r != nullptr) { if (r->id == k) { break; } Rec *t = r->next; free(r); f->start = t; r = t; } if (f->start == nullptr) { f->end = nullptr; } }"
            ] `shouldReport` []

        it "reports a pointer to the last node if a callee frees the list" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rec { struct Rec *_Nullable next; int id; } Rec;"
            , "typedef struct Friend { Rec *_Nullable start; Rec *_Nullable end; int st; } Friend;"
            , "int rec_add(Friend *_Nonnull f) { Rec *r = (Rec *)calloc(1, sizeof(Rec)); if (r == nullptr) { return -1; } r->next = nullptr; Rec *const last = f->end; if (last == nullptr) { f->start = r; } else { last->next = r; } f->end = r; return 0; }"
            , "int rec_use(const Friend *_Nonnull f) { return f->end == nullptr ? 0 : f->end->id; }"
            , "static void rec_free(Rec *_Nullable r) { while (r != nullptr) { Rec *t = r->next; free(r); r = t; } }"
            , "void rec_all(Friend *_Nonnull f) { rec_free(f->start); f->start = nullptr; }"
            ] `shouldReport` ["left rec_all f->end"]

        it "accepts a pointer to the last node if it's cleared after a callee freed the list" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rec { struct Rec *_Nullable next; int id; } Rec;"
            , "typedef struct Friend { Rec *_Nullable start; Rec *_Nullable end; int st; } Friend;"
            , "int rec_add(Friend *_Nonnull f) { Rec *r = (Rec *)calloc(1, sizeof(Rec)); if (r == nullptr) { return -1; } r->next = nullptr; Rec *const last = f->end; if (last == nullptr) { f->start = r; } else { last->next = r; } f->end = r; return 0; }"
            , "int rec_use(const Friend *_Nonnull f) { return f->end == nullptr ? 0 : f->end->id; }"
            , "static void rec_free(Rec *_Nullable r) { while (r != nullptr) { Rec *t = r->next; free(r); r = t; } }"
            , "void rec_all(Friend *_Nonnull f) { rec_free(f->start); f->start = nullptr; f->end = nullptr; }"
            ] `shouldReport` []

        it "reports a field that remembers a freed list node" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Item { struct Item *_Nullable next; int v; } Item;"
            , "typedef struct List { Item *_Nullable first; Item *_Nullable seen; } List;"
            , "void add(List *_Nonnull l) { Item *n = (Item *)calloc(1, sizeof(Item)); if (n == nullptr) { return; } n->next = l->first; l->first = n; }"
            , "void see(List *_Nonnull l) { l->seen = l->first; }"
            , "int use(const List *_Nonnull l) { return l->seen == nullptr ? 0 : l->seen->v; }"
            , "void pop(List *_Nonnull l) { Item *n = l->first; if (n == nullptr) { return; } l->first = n->next; if (l->seen != n) { l->seen = nullptr; } free(n); }"
            ] `shouldReport` ["left pop l->seen"]

        it "accepts a field that remembers a list node if it's cleared before the free" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Item { struct Item *_Nullable next; int v; } Item;"
            , "typedef struct List { Item *_Nullable first; Item *_Nullable seen; } List;"
            , "void add(List *_Nonnull l) { Item *n = (Item *)calloc(1, sizeof(Item)); if (n == nullptr) { return; } n->next = l->first; l->first = n; }"
            , "void see(List *_Nonnull l) { l->seen = l->first; }"
            , "int use(const List *_Nonnull l) { return l->seen == nullptr ? 0 : l->seen->v; }"
            , "void pop(List *_Nonnull l) { Item *n = l->first; if (n == nullptr) { return; } l->first = n->next; l->seen = nullptr; free(n); }"
            ] `shouldReport` []

        it "reports a field that remembers a node that's no longer the first one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Item { struct Item *_Nullable next; int v; } Item;"
            , "typedef struct List { Item *_Nullable first; Item *_Nullable seen; } List;"
            , "void add(List *_Nonnull l) { Item *n = (Item *)calloc(1, sizeof(Item)); if (n == nullptr) { return; } n->next = l->first; l->first = n; }"
            , "void see(List *_Nonnull l) { l->seen = l->first; }"
            , "int use(const List *_Nonnull l) { return l->seen == nullptr ? 0 : l->seen->v; }"
            , "void pop2(List *_Nonnull l) { Item *n = l->first; if (n == nullptr || n->next == nullptr) { return; } Item *m = n->next; n->next = m->next; free(m); }"
            ] `shouldReport` ["left pop2 l->seen"]

        it "reports a pointer in the same field of another member" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Peer in; Peer other; } Root;"
            , "int use_o(const Root *_Nonnull r) { return r->other.conn == nullptr ? 0 : r->other.conn->id; }"
            , "void attach(Root *_Nonnull r) { if (r->in.conn != nullptr || r->other.conn != nullptr) { return; } Conn *c = (Conn *)calloc(1, sizeof(Conn)); r->in.conn = c; r->other.conn = c; }"
            , "void drop(Root *_Nonnull r) { free(r->in.conn); r->in.conn = nullptr; }"
            ] `shouldReport` ["left drop r->other.conn"]

        it "accepts it if both members are cleared" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Peer in; Peer other; } Root;"
            , "int use_o(const Root *_Nonnull r) { return r->other.conn == nullptr ? 0 : r->other.conn->id; }"
            , "void attach(Root *_Nonnull r) { if (r->in.conn != nullptr || r->other.conn != nullptr) { return; } Conn *c = (Conn *)calloc(1, sizeof(Conn)); r->in.conn = c; r->other.conn = c; }"
            , "void drop(Root *_Nonnull r) { free(r->in.conn); r->in.conn = nullptr; r->other.conn = nullptr; }"
            ] `shouldReport` []

        it "accepts it if the pointer moves to the other member" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Peer in; Peer other; } Root;"
            , "int use_o(const Root *_Nonnull r) { return r->other.conn == nullptr ? 0 : r->other.conn->id; }"
            , "void open_in(Root *_Nonnull r) { if (r->in.conn == nullptr) { r->in.conn = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void move(Root *_Nonnull r) { if (r->other.conn != nullptr) { return; } r->other.conn = r->in.conn; r->in.conn = nullptr; }"
            , "void drop(Root *_Nonnull r) { free(r->in.conn); r->in.conn = nullptr; }"
            ] `shouldReport` []

        it "accepts two members that swap their objects" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Conn { int id; } Conn;"
            , "typedef struct Peer { Conn *_Nullable conn; } Peer;"
            , "typedef struct Root { Peer in; Peer other; } Root;"
            , "int use_o(const Root *_Nonnull r) { return r->other.conn == nullptr ? 0 : r->other.conn->id; }"
            , "void open2(Root *_Nonnull r) { if (r->in.conn == nullptr) { r->in.conn = (Conn *)calloc(1, sizeof(Conn)); } if (r->other.conn == nullptr) { r->other.conn = (Conn *)calloc(1, sizeof(Conn)); } }"
            , "void swap(Root *_Nonnull r) { Conn *c = r->in.conn; r->in.conn = r->other.conn; r->other.conn = c; }"
            , "void drop(Root *_Nonnull r) { free(r->in.conn); r->in.conn = nullptr; }"
            ] `shouldReport` []

        it "accepts a pointer into an entry's own data if the entry leaves the array" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Item { int *_Nullable data; const int *_Nullable view; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static void item_init(Item *_Nonnull item) { item->used = 1; }"
            , "static int resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return 1; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return 0; } b->items = temp; return 1; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; item_init(&b->items[k]); ++b->num_items; return (int)k; }"
            , "static void item_look(Item *_Nonnull item) { item->view = item->data; }"
            , "void box_look(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } item_look(&b->items[k]); }"
            , "int box_see(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].view == nullptr) { return 0; } return *b->items[k].view; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            ] `shouldReport` []

        it "reports a pointer into an entry's own data if the entry stays" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void *_Nullable realloc(void *_Nullable p, size_t n);"
            , "typedef struct Item { int *_Nullable data; const int *_Nullable view; int used; } Item;"
            , "typedef struct Box { Item *_Nullable items; uint32_t num_items; } Box;"
            , "static const Item empty_item = {nullptr};"
            , "static void free_items(const Box *_Nonnull b, uint32_t first) { for (uint32_t i = first; i < b->num_items; ++i) { free(b->items[i].data); } }"
            , "static int resize(Box *_Nonnull b, uint32_t n) { if (n == 0) { free(b->items); b->items = nullptr; return 1; } Item *temp = (Item *)realloc(b->items, n * sizeof(Item)); if (temp == nullptr) { return 0; } b->items = temp; return 1; }"
            , "int box_add(Box *_Nonnull b) { int *data = (int *)calloc(1, sizeof(int)); if (data == nullptr) { return -1; } if (!resize(b, b->num_items + 1)) { free(data); return -1; } const uint32_t k = b->num_items; b->items[k] = empty_item; b->items[k].data = data; b->items[k].used = 1; ++b->num_items; return (int)k; }"
            , "void box_look(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].view = b->items[k].data; }"
            , "int box_see(const Box *_Nonnull b, uint32_t k) { if (k >= b->num_items || b->items[k].view == nullptr) { return 0; } return *b->items[k].view; }"
            , "void box_del(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } b->items[k].used = 0; uint32_t i; for (i = b->num_items; i > 0; --i) { if (b->items[i - 1].used != 0) { break; } } if (b->num_items != i) { free_items(b, i); b->num_items = i; resize(b, b->num_items); } }"
            , "void box_wipe(Box *_Nonnull b, uint32_t k) { if (k >= b->num_items) { return; } free(b->items[k].data); b->items[k].data = nullptr; }"
            ] `shouldReport` ["left box_wipe b->items[k].view"]

        it "reports dereferencing the LHS of = when the ternary condition frees it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct It { int v; } It;"
            , "typedef struct Bx { It *_Nullable got; } Bx;"
            , "typedef struct Tp { Bx *_Nonnull b; } Tp;"
            , "static int tp_new(Tp *_Nonnull t) { Bx *n = (Bx *)calloc(1, sizeof(Bx)); if (n == nullptr) { return 0; } free(t->b); t->b = n; return 1; }"
            , "void tp_run(Tp *_Nonnull t, It *_Nonnull x, It *_Nonnull y) { t->b->got = tp_new(t) == 1 ? x : y; }"
            ] `shouldReport` ["deref t->b"]

        it "accepts a freed log if the options had another one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Log { int level; } Log;"
            , "typedef struct Opts { Log *_Nullable log; int n; } Opts;"
            , "typedef struct Mg { Log *_Nullable log; int n; } Mg;"
            , "typedef struct Tk { Log *_Nullable log; Mg *_Nullable mg; } Tk;"
            , "static Mg *_Nullable mg_new(const Opts *_Nonnull o) { Mg *m = (Mg *)calloc(1, sizeof(Mg)); if (m == nullptr) { return nullptr; } m->log = o->log; m->n = o->n; return m; }"
            , "static int mg_kill(Mg *_Nullable m) { if (m == nullptr) { return 0; } const int n = m->log == nullptr ? 0 : m->log->level; free(m); return n; }"
            , "Tk *_Nullable tk_new(Log *_Nullable other) { Tk *t = (Tk *)calloc(1, sizeof(Tk)); if (t == nullptr) { return nullptr; } Log *log = (Log *)calloc(1, sizeof(Log)); if (log == nullptr) { free(t); return nullptr; } t->log = log; Opts opts = {nullptr}; opts.log = other; Mg *mg = mg_new(&opts); if (mg == nullptr) { free(log); free(t); return nullptr; } t->mg = mg; return t; }"
            , "int tk_kill(Tk *_Nullable t) { if (t == nullptr) { return 0; } free(t->log); const int n = mg_kill(t->mg); free(t); return n; }"
            ] `shouldReport` []

    describe "pointers that can't be freed" $ do
        it "reports a free of a field's address" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Aty { int x; int y; } Aty;"
            , "void f(Aty *_Nonnull a) { free(&a->y); }"
            ] `shouldReport` ["inside &a->y"]

        it "reports a free of a variable" $
            [ "void free(void *_Nullable p);"
            , "void f(void) { int x = 0; free(&x); }"
            ] `shouldReport` ["inside &x"]

        it "reports a free of a pointer that moved on" $
            [ "void free(void *_Nullable p);"
            , "void f(uint8_t *_Nonnull p) { ++p; free(p); }"
            ] `shouldReport` ["inside p"]

        it "reports it where a callee frees it" $
            [ "void free(void *_Nullable p);"
            , "static void del(void *_Nullable p) { free(p); }"
            , "void f(uint8_t *_Nonnull p) { del(p + 1); }"
            ] `shouldReport` ["inside p + 1"]

        it "accepts a callee that doesn't free it for the arguments given" $
            [ "void free(void *_Nullable p);"
            , "static void done(int *_Nonnull p, bool made) { if (made) { free(p); } }"
            , "void f(void) { int x = 0; done(&x, false); }"
            ] `shouldReport` []

        it "accepts the first element of an array" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull p) { free(&p[0]); }"
            ] `shouldReport` []

    describe "places within a function" $ do
        it "follows a pointer that is counted up" $
            [ "void free(void *_Nullable p);"
            , "uint8_t f(uint8_t *_Nonnull p) { uint8_t *q = p; ++q; const uint8_t *e = q; free(p); return *e; }"
            ] `shouldReport` ["deref e"]

        it "accepts a pointer that is counted up before the free" $
            [ "void free(void *_Nullable p);"
            , "uint8_t f(uint8_t *_Nonnull p) { uint8_t *q = p; ++q; const uint8_t *e = q; const uint8_t r = *e; free(p); return r; }"
            ] `shouldReport` []

        it "reports the old memory after reallocarray" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable reallocarray(void *_Nullable p, size_t n, size_t size);"
            , "int f(int *_Nonnull p) { int *q = (int *)reallocarray(p, 10, sizeof(int)); if (q == nullptr) { return 0; } const int r = *p; free(q); return r; }"
            ] `shouldReport` ["deref p"]

        it "accepts the old memory where reallocarray failed" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable reallocarray(void *_Nullable p, size_t n, size_t size);"
            , "void f(int *_Nonnull p) { int *q = (int *)reallocarray(p, 10, sizeof(int)); if (q == nullptr) { *p = 1; free(p); return; } free(q); }"
            ] `shouldReport` []

        it "reports a pointer to its own object after the object moved" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Item { struct Item *_Nullable self; int v; } Item;"
            , "void init(Item *_Nonnull a) { a->self = a; }"
            , "int f(Item *_Nonnull a) { a->self = a; Item *b = (Item *)realloc(a, 4 * sizeof(Item)); if (b == nullptr) { free(a); return 0; } const int r = b->self == nullptr ? 0 : b->self->v; free(b); return r; }"
            ] `shouldReport` ["deref b->self", "left f a->self"]

        it "accepts a pointer to its own object where only other objects move" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Item { struct Item *_Nullable self; int v; } Item;"
            , "static void *_Nullable grow(void *_Nullable p, size_t size) { return realloc(p, size); }"
            , "void init(Item *_Nonnull a) { a->self = a; }"
            , "bool more(int *_Nullable *_Nonnull p) { int *q = (int *)grow(*p, 100); if (q == nullptr) { return false; } *p = q; return true; }"
            , "void f(Item *_Nonnull a) { free(a->self); }"
            ] `shouldReport` []

        it "reports a saved value stored in another object" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Obj { int *_Nullable f; } Obj;"
            , "typedef struct Reg { Obj *_Nonnull cur; } Reg;"
            , "void set(Obj *_Nonnull a) { if (a->f == nullptr) { int *n = (int *)calloc(1, 4); a->f = n; } }"
            , "int f(Reg *_Nonnull r, Obj *_Nonnull a, Obj *_Nonnull b) { r->cur = a; int *v = r->cur->f; r->cur = b; r->cur->f = v; free(a->f); a->f = nullptr; return b->f == nullptr ? 0 : *b->f; }"
            ] `shouldReport` ["deref b->f", "left f b->f"]

        it "accepts a saved value stored back in the same object" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { struct Nty *_Nullable next; } Nty;"
            , "typedef struct Lty { Nty *_Nullable first; } Lty;"
            , "void add(Nty *_Nonnull a) { if (a->next == nullptr) { Nty *n = (Nty *)calloc(1, sizeof(Nty)); a->next = n; } }"
            , "void keep(Nty *_Nonnull a) { Nty *n = a->next; a->next = nullptr; a->next = n; }"
            , "void kill(Lty *_Nonnull l) { Nty *n = l->first; while (n != nullptr) { Nty *k = n->next; free(n); n = k; } l->first = nullptr; }"
            ] `shouldReport` []

        it "reports two new nodes that point to each other" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { struct Nty *_Nullable next; } Nty;"
            , "typedef struct Lty { Nty *_Nullable first; } Lty;"
            , "void make(Lty *_Nonnull l) { if (l->first != nullptr) { return; } Nty *a = (Nty *)calloc(1, sizeof(Nty)); Nty *b = (Nty *)calloc(1, sizeof(Nty)); if (a == nullptr || b == nullptr) { free(a); free(b); return; } a->next = b; b->next = a; l->first = a; }"
            , "void kill(Lty *_Nonnull l) { Nty *n = l->first; l->first = nullptr; while (n != nullptr) { Nty *k = n->next; free(n); n = k; } }"
            ] `shouldReport` ["deref n", "free#1 n", "left kill (*l->first->next)->next", "left kill l->first->next", "left kill l->first->next->next"]

        it "accepts a new node after the last one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Nty { struct Nty *_Nullable next; } Nty;"
            , "typedef struct Lty { Nty *_Nullable first; Nty *_Nullable last; } Lty;"
            , "void add(Lty *_Nonnull l) { Nty *a = (Nty *)calloc(1, sizeof(Nty)); if (a == nullptr) { return; } a->next = nullptr; if (l->last == nullptr) { l->first = a; } else { l->last->next = a; } l->last = a; }"
            , "void kill(Lty *_Nonnull l) { Nty *n = l->first; while (n != nullptr) { Nty *k = n->next; free(n); n = k; } l->first = nullptr; l->last = nullptr; }"
            ] `shouldReport` []

        it "reports the links of a node that was taken out of a list and kept" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { struct Nty *_Nullable prev; struct Nty *_Nullable next; int v; } Nty;"
            , "typedef struct Lty { Nty *_Nullable root; Nty *_Nullable kept; } Lty;"
            , "static void park(Lty *_Nonnull l, Nty *_Nonnull n) { l->kept = n; }"
            , "static void unlink(Lty *_Nonnull l, Nty *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } park(l, n); }"
            , "static void take(Lty *_Nonnull l, Nty *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
            , "int f(Lty *_Nonnull l) { Nty *a = l->root; if (a == nullptr) { return 0; } Nty *b = a->next; if (b == nullptr) { return 0; } unlink(l, a); take(l, b); return a->next == nullptr ? 0 : a->next->v; }"
            ] `shouldReport` ["deref a->next", "left f l->root", "left f l->root->next"]

        it "accepts a list whose nodes are only freed once they were taken out" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { struct Nty *_Nullable prev; struct Nty *_Nullable next; int v; } Nty;"
            , "typedef struct Lty { Nty *_Nullable root; } Lty;"
            , "static void take(Lty *_Nonnull l, Nty *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->root = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
            , "int f(Lty *_Nonnull l) { Nty *a = l->root; if (a == nullptr) { return 0; } take(l, a); return l->root == nullptr ? 0 : l->root->v; }"
            ] `shouldReport` []

        it "reports what a loop stored in each element and freed since" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull s) { int *ps[4] = {nullptr}; for (uint32_t i = 0; i < 4; ++i) { ps[i] = s; } free(s); int r = 0; for (uint32_t i = 0; i < 4; ++i) { r |= ps[i] == nullptr ? 0 : *ps[i]; } return r; }"
            ] `shouldReport` ["deref ps[i]"]

        it "reports an object freed through an element that a loop stored it in" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull s) { int *ps[4] = {nullptr}; for (uint32_t i = 0; i < 4; ++i) { ps[i] = s; } uint32_t j = 0; free(ps[j]); return *s; }"
            ] `shouldReport` ["deref s"]

        it "reports an object freed again through the next element" $
            [ "void free(void *_Nullable p);"
            , "void f(int *_Nonnull s) { int *ps[4] = {nullptr}; for (uint32_t i = 0; i < 4; ++i) { ps[i] = s; } for (uint32_t i = 0; i < 4; ++i) { free(ps[i]); ps[i] = nullptr; } }"
            ] `shouldReport` ["free#1 ps[i]"]

        it "reports an object that a callee frees in all elements" $
            [ "void free(void *_Nullable p);"
            , "static void clear(int *_Nullable *_Nonnull a, uint32_t n) { for (uint32_t i = 0; i < n; ++i) { free(a[i]); a[i] = nullptr; } }"
            , "int f(int *_Nonnull s) { int *ps[4] = {nullptr}; for (uint32_t i = 0; i < 4; ++i) { ps[i] = s; } clear(ps, 4); return *s; }"
            ] `shouldReport` ["deref s"]

        it "accepts elements that each got their own memory" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(void) { int *ps[4] = {nullptr}; for (uint32_t i = 0; i < 4; ++i) { ps[i] = (int *)calloc(1, 4); } int r = 0; for (uint32_t i = 0; i < 4; ++i) { r |= ps[i] == nullptr ? 0 : *ps[i]; free(ps[i]); ps[i] = nullptr; } return r; }"
            ] `shouldReport` []

        it "accepts memory made in one loop and freed in the next" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void f(uint32_t n) { int **ps = (int **)calloc(n, sizeof(int *)); if (ps == nullptr) { return; } for (uint32_t i = 0; i < n; ++i) { ps[i] = (int *)calloc(1, 4); } for (uint32_t i = 0; i < n; ++i) { free(ps[i]); } free(ps); }"
            ] `shouldReport` []

        it "accepts elements that each round frees and replaces" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Rty { int *_Nullable items[8]; } Rty;"
            , "void f(Rty *_Nonnull r) { for (uint32_t i = 0; i < 8; ++i) { free(r->items[i]); r->items[i] = (int *)calloc(1, 4); } }"
            ] `shouldReport` []

        it "reports elements used in a loop after another loop freed them" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(void) { int *ps[8] = {nullptr}; for (uint32_t i = 0; i < 8; ++i) { ps[i] = (int *)calloc(1, 4); } for (uint32_t i = 0; i < 8; ++i) { free(ps[i]); } int r = 0; for (uint32_t i = 0; i < 8; ++i) { r += ps[i] == nullptr ? 0 : *ps[i]; } return r; }"
            ] `shouldReport` ["deref ps[i]"]

        it "accepts elements of an array of null pointers made in one loop and freed in the next" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "void f(void) { int *ps[8] = {nullptr}; for (uint32_t i = 0; i < 8; ++i) { ps[i] = (int *)calloc(1, 4); } for (uint32_t i = 0; i < 8; ++i) { free(ps[i]); } }"
            ] `shouldReport` []

        it "accepts elements read before they're freed one by one" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "int f(void) { int *ps[8] = {nullptr}; for (uint32_t i = 0; i < 8; ++i) { ps[i] = (int *)calloc(1, 4); } const int *s = ps[1]; const int r = s == nullptr ? 0 : *s; for (uint32_t j = 0; j < 8; ++j) { free(ps[j]); ps[j] = nullptr; } return r; }"
            ] `shouldReport` []

        it "accepts an object that moves from one array to another before its element is used again" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Wa { int v; } Wa;"
            , "typedef struct Con { Wa *_Nullable watch; int status; } Con;"
            , "typedef struct Srv { Con in[8]; Con un[8]; Wa *_Nullable last; uint32_t in_idx; } Srv;"
            , "static int acc(Srv *_Nonnull s) { const uint32_t n = s->in_idx % 8; if (s->in[n].watch != nullptr) { free(s->in[n].watch); s->in[n].watch = nullptr; } Wa *w = (Wa *)calloc(1, sizeof(Wa)); if (w == nullptr) { return -1; } s->in[n].watch = w; ++s->in_idx; return n; }"
            , "static void rd(Srv *_Nonnull s, uint32_t n, int r) { Wa *w = s->in[n].watch; s->in[n].watch = nullptr; if (r == 1) { free(w); return; } free(s->un[n].watch); s->un[n].watch = w; }"
            , "void out_ev(Srv *_Nonnull s, int r) { for (uint32_t i = 0; i < 9; ++i) { const int n = acc(s); if (n >= 0 && n < 8) { rd(s, n, r); } } }"
            ] `shouldReport` []

        it "accepts elements that a callee replaces by the last one and frees in a loop" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef void peer_leave_cb(void *_Nullable obj);"
            , "typedef struct Peer { void *_Nullable object; int id; } Peer;"
            , "typedef struct Group { Peer *_Nullable peers; uint32_t num_peers; Peer *_Nullable frozen; uint32_t num_frozen; peer_leave_cb *_Nullable peer_on_leave; } Group;"
            , "typedef struct Chats { Group *_Nullable chats; uint32_t num_chats; } Chats;"
            , "static const Peer empty_peer = {nullptr, 0};"
            , "static void free_peer_obj(void *_Nullable obj) { free(obj); }"
            , "void out_reg(Group *_Nonnull g) { g->peer_on_leave = free_peer_obj; }"
            , "static Group *_Nullable get_group(const Chats *_Nonnull c, uint32_t k) { if (k >= c->num_chats) { return nullptr; } return &c->chats[k]; }"
            , "bool out_add(Chats *_Nonnull c, uint32_t k, int id) {"
            , "    Group *g = get_group(c, k); if (g == nullptr) { return false; }"
            , "    if (g->num_peers >= 1000) { return false; }"
            , "    Peer *tmp = (Peer *)realloc(g->peers, (g->num_peers + 1) * sizeof(Peer));"
            , "    if (tmp == nullptr) { return false; }"
            , "    g->peers = tmp;"
            , "    g->peers[g->num_peers] = empty_peer;"
            , "    g->peers[g->num_peers].id = id;"
            , "    ++g->num_peers;"
            , "    return true;"
            , "}"
            , "static bool delpeer(Chats *_Nonnull c, uint32_t k, int peer_index) {"
            , "    Group *g = get_group(c, k); if (g == nullptr) { return false; }"
            , "    --g->num_peers;"
            , "    void *peer_object = g->peers[peer_index].object;"
            , "    if (g->num_peers == 0) {"
            , "        free(g->peers);"
            , "        g->peers = nullptr;"
            , "    } else {"
            , "        if (g->num_peers != (uint32_t)peer_index) {"
            , "            g->peers[peer_index] = g->peers[g->num_peers];"
            , "        }"
            , "        Peer *temp = (Peer *)realloc(g->peers, g->num_peers * sizeof(Peer));"
            , "        if (temp != nullptr) { g->peers = temp; }"
            , "    }"
            , "    if (g->peer_on_leave != nullptr) { g->peer_on_leave(peer_object); }"
            , "    return true;"
            , "}"
            , "static bool freeze_peer(Chats *_Nonnull c, uint32_t k, int peer_index) {"
            , "    Group *g = get_group(c, k); if (g == nullptr) { return false; }"
            , "    if (g->num_frozen >= 1000) { return false; }"
            , "    Peer *temp = (Peer *)realloc(g->frozen, (g->num_frozen + 1) * sizeof(Peer));"
            , "    if (temp == nullptr) { return false; }"
            , "    g->frozen = temp;"
            , "    g->frozen[g->num_frozen] = g->peers[peer_index];"
            , "    g->frozen[g->num_frozen].object = nullptr;"
            , "    if (!delpeer(c, k, peer_index)) { return false; }"
            , "    ++g->num_frozen;"
            , "    return true;"
            , "}"
            , "static void check(Chats *_Nonnull c, uint32_t k, int id) {"
            , "    const Group *g = get_group(c, k); if (g == nullptr) { return; }"
            , "    for (uint32_t i = 0; i < g->num_peers; ++i) {"
            , "        while (i < g->num_peers && g->peers[i].id != id) {"
            , "            freeze_peer(c, k, i);"
            , "        }"
            , "    }"
            , "}"
            , "void out_all(Chats *_Nonnull c, int id) { for (uint16_t i = 0; i < c->num_chats; ++i) { check(c, i, id); } }"
            ] `shouldReport` []

        it "accepts elements freed one by one when an allocation fails" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ety { int *_Nullable d; } Ety;"
            , "Ety *_Nullable make(uint32_t n) { Ety *es = (Ety *)calloc(n, sizeof(Ety)); if (es == nullptr) { return nullptr; } for (uint32_t i = 0; i < n; ++i) { int *d = (int *)calloc(1, 4); if (d == nullptr) { for (uint32_t j = 0; j < i; ++j) { free(es[j].d); } free(es); return nullptr; } es[i].d = d; } return es; }"
            ] `shouldReport` []

        it "reports a pointer stored at an index that may be that of a known element" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull p, uint32_t i) { int *a[2] = {nullptr}; a[0] = nullptr; a[i] = p; free(a[0]); return *p; }"
            , "int g(int *_Nonnull p, uint32_t i, uint32_t j) { int *a[2] = {nullptr}; a[i] = nullptr; a[j] = p; free(a[i]); return *p; }"
            ] `shouldReport` ["deref p", "deref p"]

        it "accepts a pointer stored at an index that differs" $
            [ "void free(void *_Nullable p);"
            , "int f(int *_Nonnull p, uint32_t i) { int *a[3] = {nullptr}; if (i == 0) { return 0; } a[0] = nullptr; a[i] = p; free(a[0]); return *p; }"
            ] `shouldReport` []

        it "reports a pointer copied by its bytes over a known element" $
            [ "void free(void *_Nullable p);"
            , "void *_Nonnull memcpy(void *_Nonnull d, const void *_Nonnull s, size_t n);"
            , "int f(int *_Nonnull p) { int *a[2] = {nullptr, nullptr}; int *b[2] = {nullptr, nullptr}; b[0] = p; memcpy(a, b, sizeof(a)); free(a[0]); return *p; }"
            ] `shouldReport` ["deref p"]

        it "reports using an element loaded at a variable index after freeing another index" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int v; } Ity;"
            , "typedef struct Rty { Ity *_Nullable items[4]; } Rty;"
            , "int f(Rty *_Nonnull r, uint32_t k) { uint32_t i = k; Ity *s = r->items[i]; i = 0; Ity *d = r->items[1]; free(d); free(r); return s == nullptr ? 0 : s->v; }"
            ] `shouldReport` ["deref s"]

        it "reports an element found in a loop and deleted in another loop with the same variable" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; int v; } Ity;"
            , "typedef struct Rty { Ity items[4]; } Rty;"
            , "int f(Rty *_Nonnull r, int v) { int *s = nullptr; for (uint32_t i = 0; i < 4; ++i) { if (r->items[i].v == v) { s = r->items[i].d; } } for (uint32_t i = 0; i < 4; ++i) { free(r->items[i].d); r->items[i].d = nullptr; } return s == nullptr ? 0 : *s; }"
            ] `shouldReport` ["deref s"]

        it "accepts reading an element before freeing another index, and freeing in a loop" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int v; } Ity;"
            , "typedef struct Rty { Ity *_Nullable items[4]; } Rty;"
            , "int f(Rty *_Nonnull r, uint32_t k) { uint32_t i = k; Ity *s = r->items[i]; i = 0; const int v = s == nullptr ? 0 : s->v; Ity *d = r->items[1]; free(d); free(r); return v; }"
            , "void g(Rty *_Nonnull r) { for (uint32_t i = 0; i < 4; ++i) { Ity *s = r->items[i]; if (s == nullptr) { continue; } s->v = 1; free(s); r->items[i] = nullptr; } }"
            ] `shouldReport` []

        it "accepts elements freed with what they hold" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; } Ity;"
            , "typedef struct Rty { Ity *_Nullable items[4]; } Rty;"
            , "void f(Rty *_Nonnull r) { for (uint32_t i = 0; i < 4; ++i) { Ity *n = r->items[i]; r->items[i] = nullptr; if (n != nullptr) { free(n->d); free(n); } } }"
            ] `shouldReport` []

        it "accepts what elements hold freed in one loop and the elements in the next" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; int v; } Ity;"
            , "typedef struct Rty { Ity *_Nullable items[8]; } Rty;"
            , "void f(Rty *_Nonnull r) { for (uint32_t i = 0; i < 8; ++i) { Ity *n = r->items[i]; if (n != nullptr) { free(n->d); n->d = nullptr; } } for (uint32_t i = 0; i < 8; ++i) { Ity *n = r->items[i]; if (n != nullptr && n->v == 1) { free(n->d); free(n); r->items[i] = nullptr; } } }"
            ] `shouldReport` []

        it "reports reading an element's field loaded at a variable index after another index frees it" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; int v; } Ity;"
            , "typedef struct Rty { Ity *_Nonnull items[8]; } Rty;"
            , "int f(Rty *_Nonnull r, uint32_t k) { uint32_t i = k; Ity *s = r->items[i]; i = 0; int *d = r->items[1]->d; free(d); r->items[1]->d = nullptr; return s->d == nullptr ? 0 : *s->d; }"
            ] `shouldReport` ["deref s->d"]

        it "takes a callee to answer for the list that an element seen before may hold" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { struct Nty *_Nullable next; int v; } Nty;"
            , "typedef struct Cty { Nty *_Nullable start; } Cty;"
            , "typedef struct Sty { Cty *_Nullable cs[16]; uint32_t ids[8]; } Sty;"
            , "static void send(Cty *_Nonnull c) { Nty *p = c->start; while (p != nullptr) { if (p->v == 0) { break; } Nty *pp = p; p = p->next; free(pp); } c->start = p; }"
            , "void f(Sty *_Nonnull s) { for (uint32_t i = 0; i < 8; ++i) { const uint32_t k = s->ids[i]; if (k >= 16) { continue; } Cty *c = s->cs[k]; if (c == nullptr) { continue; } send(c); } }"
            ] `shouldReport` []

        it "reports a list left in an element that the loop moved on from" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { struct Nty *_Nullable next; int v; } Nty;"
            , "typedef struct Cty { Nty *_Nullable start; } Cty;"
            , "typedef struct Sty { Cty *_Nullable cs[16]; } Sty;"
            , "static void wipe(Cty *_Nonnull c) { Nty *p = c->start; while (p != nullptr) { Nty *pp = p; p = p->next; free(pp); } }"
            , "void f(Sty *_Nonnull s) { for (uint32_t i = 0; i < 16; ++i) { Cty *c = s->cs[i]; if (c != nullptr) { wipe(c); } } }"
            , "void g(Sty *_Nonnull s) { for (uint32_t i = 0; i < 16; ++i) { Cty *c = s->cs[i]; if (c != nullptr) { Nty *p = c->start; while (p != nullptr) { Nty *pp = p; p = p->next; free(pp); } } } }"
            ] `shouldReport` ["left f s->cs[i]->start", "left g s->cs[i]->start"]

        it "takes the element before to be another one in a loop that only moves on" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int v; } Ity;"
            , "typedef struct Rty { Ity *_Nullable items[4]; } Rty;"
            , "int f(Rty *_Nonnull r) { int sum = 0; Ity *last = nullptr; for (uint32_t i = 0; i < 4; ++i) { Ity *s = r->items[i]; if (s != nullptr && s->v == 0) { free(s); r->items[i] = nullptr; continue; } if (last != nullptr) { sum += last->v; } last = s; } return sum; }"
            ] `shouldReport` []

        it "takes what a pointer points to as the first element" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; } Ity;"
            , "int f(int *_Nonnull s) { int *ps[4] = {nullptr}; int **p = ps; *p = s; free(ps[0]); return *s; }"
            , "int g(Ity *_Nonnull a) { int *k = a->d; free(a[0].d); a->d = nullptr; return k == nullptr ? 0 : *k; }"
            , "int h(Ity *_Nonnull a, uint32_t i) { int *k = a->d; free(a[i].d); a[i].d = nullptr; return k == nullptr ? 0 : *k; }"
            ] `shouldReport` ["deref s", "deref k", "deref k", "left h a->d"]

        it "accepts the other elements after the first one was freed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; } Ity;"
            , "int f(Ity *_Nonnull a) { int *k = a[1].d; free(a->d); a[0].d = nullptr; return k == nullptr ? 0 : *k; }"
            ] `shouldReport` []

        it "reports the first element that a callee frees or stores through its pointer" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ity { int *_Nullable d; } Ity;"
            , "static void clear(Ity *_Nonnull a) { free(a->d); }"
            , "static void put(int **_Nonnull o, int *_Nonnull s) { *o = s; }"
            , "int f(Ity *_Nonnull a) { clear(a); const int r = a[0].d == nullptr ? 0 : *a[0].d; a->d = nullptr; return r; }"
            , "int g(int *_Nonnull s) { int *ps[4] = {nullptr}; put(ps, s); free(ps[0]); return *s; }"
            ] `shouldReport` ["deref a[0].d", "deref s"]

        it "reports what an entry holds once it's freed after the count changed" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Ety { int *_Nullable m; } Ety;"
            , "typedef struct Aty { Ety e[16]; uint32_t n; } Aty;"
            , "void f(Aty *_Nonnull a, int *_Nonnull m) { if (a->n >= 16) { return; } a->e[a->n].m = m; ++a->n; free(m); }"
            , "void g(Aty *_Nonnull a, int *_Nonnull m, uint32_t k) { if (k >= 15) { return; } uint32_t i = k; a->e[i].m = m; ++i; free(m); }"
            ] `shouldReport` ["left f a->e[*].m", "left g a->e[*].m"]

        it "reports what an entry holds where a callee stored it and changed the count" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ety { int *_Nullable m; } Ety;"
            , "typedef struct Aty { Ety e[16]; uint32_t n; } Aty;"
            , "static bool add(Aty *_Nonnull a, int *_Nonnull m) { if (a->n >= 16) { return false; } a->e[a->n].m = m; ++a->n; return true; }"
            , "void f(Aty *_Nonnull a) { int *m = (int *)calloc(1, 4); if (m == nullptr) { return; } add(a, m); free(m); }"
            , "void g(Aty *_Nonnull a) { int *m = (int *)calloc(1, 4); if (m == nullptr) { return; } if (!add(a, m)) { free(m); } }"
            ] `shouldReport` ["left f a->e[*].m"]

        it "accepts an entry that keeps its memory after the count changed" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable calloc(size_t n, size_t size);"
            , "typedef struct Ety { int *_Nullable m; } Ety;"
            , "typedef struct Aty { Ety e[16]; uint32_t n; } Aty;"
            , "void f(Aty *_Nonnull a) { int *m = (int *)calloc(1, 4); if (a->n >= 16) { free(m); return; } a->e[a->n].m = m; ++a->n; }"
            ] `shouldReport` []

        it "reports a pointer that sorting moved to another element" $
            [ "void free(void *_Nullable p);"
            , "typedef int cmp_cb(const void *_Nonnull a, const void *_Nonnull b);"
            , "void qsort(void *_Nonnull base, size_t n, size_t size, cmp_cb *_Nonnull cmp);"
            , "typedef struct Ity { int *_Nullable d; } Ity;"
            , "static int cmp_it(const void *_Nonnull a, const void *_Nonnull b) { return 0; }"
            , "int f(int *_Nonnull p) { Ity a[2] = {{nullptr}}; a[0].d = nullptr; a[1].d = p; qsort(a, 2, sizeof(Ity), cmp_it); free(a[0].d); return *p; }"
            ] `shouldReport` ["deref p"]

        it "accepts sorting elements without pointers" $
            [ "void free(void *_Nullable p);"
            , "typedef int cmp_cb(const void *_Nonnull a, const void *_Nonnull b);"
            , "void qsort(void *_Nonnull base, size_t n, size_t size, cmp_cb *_Nonnull cmp);"
            , "typedef struct Ity { int v; } Ity;"
            , "static int cmp_it(const void *_Nonnull a, const void *_Nonnull b) { return 0; }"
            , "void f(Ity *_Nonnull p) { qsort(p, 2, sizeof(Ity), cmp_it); p->v = 1; free(p); }"
            ] `shouldReport` []

        it "reports an operand that uses what a later one frees" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { int v; } Nty;"
            , "static int eat(Nty *_Nonnull n) { const int v = n->v; free(n); return v; }"
            , "static int add(int a, int b) { return a + b; }"
            , "int f(Nty *_Nonnull n) { return n->v ^ eat(n); }"
            , "int g(Nty *_Nonnull m) { return add(m->v, eat(m)); }"
            , "void h(Nty *_Nonnull k) { k->v = eat(k); }"
            ] `shouldReport` ["deref n", "deref m", "deref k"]

        it "reports an array that an operand moves while another one uses it" $
            [ "void free(void *_Nullable p);"
            , "void *_Nullable realloc(void *_Nullable p, size_t size);"
            , "typedef struct Lty { int *_Nonnull items; } Lty;"
            , "static int grow(Lty *_Nonnull l) { int *t = (int *)realloc(l->items, 100 * sizeof(int)); if (t == nullptr) { return 0; } l->items = t; return 1; }"
            , "static int use(const int *_Nonnull p, int k) { return *p + k; }"
            , "void f(Lty *_Nonnull l) { l->items[0] = grow(l); }"
            , "int g(Lty *_Nonnull l) { return use(l->items, grow(l)); }"
            ] `shouldReport` ["deref l->items", "use#1 l->items"]

        it "accepts operands that free different objects, or only one after the other" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Nty { int v; } Nty;"
            , "static int eat(Nty *_Nonnull n) { const int v = n->v; free(n); return v; }"
            , "int f(Nty *_Nonnull n, Nty *_Nonnull m) { return m->v + eat(n); }"
            , "bool g(Nty *_Nonnull n) { return n->v == 1 && eat(n) == 1; }"
            , "int h(Nty *_Nonnull n) { int r = eat(n); return r; }"
            ] `shouldReport` []

        it "settles where more ways reach a loop than it keeps apart" $ do
            errs <- freedErrors
                [ "void free(void *_Nullable p);"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "void *_Nonnull memset(void *_Nonnull p, int c, size_t n);"
                , "typedef struct Wa { int v; bool deleted; struct Wa *_Nullable next_deleted; } Wa;"
                , "typedef struct Ev { bool running; Wa *_Nullable deleted; } Ev;"
                , "typedef struct Con { Wa *_Nullable watch; int status; uint8_t *_Nullable buf; } Con;"
                , "typedef struct Srv { Ev *_Nonnull ev; Con in[8]; Con un[8]; uint32_t in_idx; uint32_t un_idx; } Srv;"
                , "static const Con empty_con = {nullptr};"
                , "static Wa *_Nullable ev_add(Ev *_Nonnull ev, int v) { Wa *w = (Wa *)calloc(1, sizeof(Wa)); if (w == nullptr) { return nullptr; } w->v = v; return w; }"
                , "static void ev_del(Ev *_Nonnull ev, Wa *_Nullable w) { if (w == nullptr || w->deleted) { return; } if (ev->running) { w->deleted = true; w->next_deleted = ev->deleted; ev->deleted = w; return; } free(w); }"
                , "static void kill(Srv *_Nonnull s, Con *_Nonnull c) { if (c->status == 0) { return; } ev_del(s->ev, c->watch); memset(c, 0, sizeof(Con)); }"
                , "static void move(Con *_Nonnull a, Con *_Nonnull b) { *a = *b; memset(b, 0, sizeof(Con)); }"
                , "void out_run(Ev *_Nonnull ev) { ev->running = false; while (ev->deleted != nullptr) { Wa *next = ev->deleted->next_deleted; free(ev->deleted); ev->deleted = next; } }"
                , "static int inc(Srv *_Nonnull s, uint32_t i, int r) { Con *const c = &s->in[i]; if (c->status != 1) { return -1; } if (r == -1) { kill(s, c); return -1; } const int n = s->un_idx % 8; Con *o = c; Con *w = &s->un[n]; if (w->status != 0) { kill(s, w); } move(w, o); ++s->un_idx; return n; }"
                , "static int acc(Srv *_Nonnull s, int v) { const int n = s->in_idx % 8; Con *c = &s->in[n]; if (c->status != 0) { kill(s, c); } Wa *w = ev_add(s->ev, v); if (w == nullptr) { return -1; } c->status = 1; c->watch = w; ++s->in_idx; return n; }"
                , "void out_ev(Srv *_Nonnull s, int v, int r) { for (uint32_t i = 0; i < 8; ++i) { const int n = acc(s, v); if (n != -1) { inc(s, n, r); } } }"
                ]
            errs `shouldContain` ["left out_ev s->ev->deleted"]

    describe "objects that a client callback frees" $ do
        let program outside code = freedErrorsWith (ClosedExcept (Set.fromList (["listen", "hangup"] ++ outside))) [("test.c", code)]
            library callback =
                [ "void free(void *_Nullable p);"
                , "typedef struct Call { int number; int caps; } Call;"
                , "typedef struct Ses Ses;"
                , "typedef " <> callback <> ";"
                , "struct Ses { Call *_Nullable call; int count; state_cb *_Nullable cb; void *_Nullable ud; };"
                , "void listen(Ses *_Nonnull s, state_cb *_Nullable cb, void *_Nullable ud) { s->cb = cb; s->ud = ud; }"
                ]
            getsSession = library "void state_cb(Ses *_Nonnull s, int number, void *_Nullable ud)"
            hangup = "void hangup(Ses *_Nonnull s) { free(s->call); s->call = nullptr; }"
            tell = "static void tell(Ses *_Nonnull s, int number) { if (s->cb != nullptr) { s->cb(s, number, s->ud); } }"

        it "reports a use after the callback" $
            program ["again"] (getsSession ++
                [ hangup
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr || s->cb == nullptr) { return 0; } s->cb(s, c->number, s->ud); return c->caps; }"
                ]) >>= (`shouldMatchList` ["deref c"])

        it "reports a use after a function that calls the callback" $
            program ["again"] (getsSession ++
                [ hangup, tell
                , "static void change(Ses *_Nonnull s, Call *_Nonnull c) { c->caps = 1; tell(s, c->number); }"
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr) { return 0; } change(s, c); return c->caps; }"
                ]) >>= (`shouldMatchList` ["deref c"])

        it "accepts uses before the callback and of an object that was looked up again" $
            program ["again"] (getsSession ++
                [ hangup, tell
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr) { return 0; } const int caps = c->caps; tell(s, c->number); c = s->call; return c == nullptr ? caps : c->caps; }"
                ]) >>= (`shouldMatchList` [])

        it "accepts the use if clients only mark the object" $
            program ["again", "tox_iterate"] (getsSession ++
                [ "void hangup(Ses *_Nonnull s) { if (s->call != nullptr) { s->call->caps = 0; } }", tell
                , "void tox_iterate(Ses *_Nonnull s) { if (s->call != nullptr && s->call->caps == 0) { free(s->call); s->call = nullptr; } }"
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr) { return 0; } tell(s, c->number); return c->caps; }"
                ]) >>= (`shouldMatchList` [])

        it "accepts the use if no public function frees the object" $
            freedErrorsWith (ClosedExcept (Set.fromList ["listen", "again"])) [("test.c", getsSession ++
                [ hangup, tell
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr) { return 0; } tell(s, c->number); return c->caps; }"
                , "static void done(Ses *_Nonnull s) { hangup(s); }"
                ])] >>= (`shouldMatchList` [])

        it "accepts the use of a new object that the client can't get to" $
            program ["again"] (getsSession ++
                [ hangup, tell
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "int again(Ses *_Nonnull s) { Call *c = (Call *)calloc(1, sizeof(Call)); if (c == nullptr) { return 0; } tell(s, c->number); const int caps = c->caps; free(c); return caps; }"
                ]) >>= (`shouldMatchList` [])

        it "accepts use after a callback that only takes a const struct pointer" $
            program ["again"] (library "void state_cb(const Ses *_Nonnull s, int number, void *_Nullable ud)" ++
                [ hangup, tell
                , "int again(Ses *_Nonnull s) { Call *c = s->call; if (c == nullptr) { return 0; } tell(s, c->number); return c->caps; }"
                ]) >>= (`shouldMatchList` [])

    describe "a node that a callee finds in a doubly linked list" $ do
        let list =
                [ "void free(void *_Nullable p);"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "typedef struct Node { int number; struct Node *_Nullable next; struct Node *_Nullable prev; } Node;"
                , "typedef struct List { Node *_Nullable first; } List;"
                , "static Node *_Nullable get(const List *_Nonnull l, int number) { for (Node *n = l->first; n != nullptr; n = n->next) { if (n->number == number) { return n; } } return nullptr; }"
                , "static Node *_Nullable add(List *_Nonnull l, int number) { Node *n = (Node *)calloc(1, sizeof(Node)); if (n == nullptr) { return nullptr; } n->number = number; n->prev = nullptr; n->next = l->first; if (l->first != nullptr) { l->first->prev = n; } l->first = n; return n; }"
                , "static void cut(List *_Nonnull l, Node *_Nonnull n) { if (n->prev != nullptr) { n->prev->next = n->next; } else { l->first = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } free(n); }"
                , "static void drop(List *_Nonnull l, int number) { Node *n = get(l, number); if (n != nullptr) { cut(l, n); } }"
                , "void out_all(List *_Nonnull l) { while (l->first != nullptr) { cut(l, l->first); } }"
                ]

        it "accepts it if it's taken out right after it was put in" $
            (list ++ [ "void out(List *_Nonnull l) { if (add(l, 1) != nullptr) { drop(l, 1); } }" ]) `shouldReport` []

        it "reports a variable that still points to it" $
            (list ++ [ "int out(List *_Nonnull l) { Node *n = add(l, 1); if (n == nullptr) { return 0; } drop(l, 1); return n->number; }" ]) `shouldReport` ["deref n"]

        it "reports it if another struct still points to it" $
            (list ++
                [ "typedef struct Box { Node *_Nullable node; } Box;"
                , "void out(List *_Nonnull l, Box *_Nonnull b) { b->node = add(l, 1); drop(l, 1); }"
                ]) `shouldReport` ["left out b->node"]

        it "reports it if the callee frees it without taking it out" $ do
            errs <- freedErrors (list ++
                [ "static void lose(List *_Nonnull l, int number) { Node *n = get(l, number); if (n != nullptr) { free(n); } }"
                , "void out(List *_Nonnull l) { if (add(l, 1) != nullptr) { lose(l, 1); } }"
                ])
            errs `shouldNotBe` []

    describe "a counted object that a local variable has first" $ do
        let replace body =
                [ "#define MAX_WATCHES 65536"
                , "typedef struct Watch { int sock; bool deleted; struct Watch *_Nullable next_deleted; } Watch;"
                , "typedef struct Loop { uint32_t count; bool running; Watch *_Nullable deleted; } Loop;"
                , "static Watch *_Nullable loop_add(Loop *_Nonnull l, int sock) { if (l->count >= MAX_WATCHES) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } w->sock = sock; ++l->count; return w; }"
                , "static void loop_del(Loop *_Nonnull l, Watch *_Nullable w) { if (w == nullptr || w->deleted) { return; } --l->count; if (l->running) { w->deleted = true; w->next_deleted = l->deleted; l->deleted = w; return; } free(w); }"
                , "typedef struct Net { Loop *_Nonnull ev; Watch *_Nullable watch; int sock; } Net;"
                , "Net *_Nullable net_new(Loop *_Nonnull ev, int sock) { Net *n = (Net *)calloc(1, sizeof(Net)); if (n == nullptr) { return nullptr; } n->ev = ev; n->sock = sock; n->watch = loop_add(ev, sock); return n; }"
                , "void net_kill(Net *_Nullable n) { if (n == nullptr) { return; } loop_del(n->ev, n->watch); free(n); }"
                , "void replace(Net *_Nonnull n, Net *_Nonnull o, int sock) { " <> body <> " }"
                ]

        it "accepts it if the variable is only tested and stored once" $
            replace "Watch *const w = loop_add(n->ev, sock); if (w == nullptr) { return; } loop_del(n->ev, n->watch); n->watch = w;" `shouldReport` []

        it "reports it if it's stored for another holder" $
            replace "Watch *const w = loop_add(o->ev, sock); if (w == nullptr) { return; } loop_del(n->ev, n->watch); n->watch = w;"
                `shouldReport` ["count OtherHolder n->watch"]

        it "reports it if a way out of the function loses it" $
            replace "Watch *const w = loop_add(n->ev, sock); if (w == nullptr || n->sock == sock) { return; } loop_del(n->ev, n->watch); n->watch = w;"
                `shouldReport` ["count Lost w"]

        it "reports it if two structs get it" $
            replace "Watch *const w = loop_add(n->ev, sock); if (w == nullptr) { return; } loop_del(n->ev, n->watch); n->watch = w; loop_del(o->ev, o->watch); o->watch = w;"
                `shouldReport` ["count NotCounted loop_add(n->ev, sock)", "count NotCounted n->watch", "count NotCounted o->watch"]

    describe "a byte pointer that moves in a loop" $
        it "still points into the same memory" $
            [ "void f(uint16_t n)"
            , "{"
            , "    uint8_t *m = (uint8_t *)calloc(n, 1);"
            , "    if (m == nullptr) { return; }"
            , "    uint8_t *x = m;"
            , "    for (uint16_t i = 0; i < n; ++i) { x = &x[1]; }"
            , "    free(m);"
            , "    x[0] = 1;"
            , "}"
            ] `shouldReport` ["deref x"]

    describe "a handler in a struct behind another struct" $ do
        let program kill =
                [ "typedef void onion_cb(void *_Nullable object, int x);"
                , "typedef struct Tcp { onion_cb *_Nullable handler; void *_Nullable object; int n; } Tcp;"
                , "typedef struct Crypto { Tcp *_Nonnull tcp; int k; } Crypto;"
                , "typedef struct Onion { Crypto *_Nonnull c; int got; } Onion;"
                , "typedef struct Mess { Crypto *_Nonnull crypto; Onion *_Nonnull onion; int z; } Mess;"
                , "void set_handler(Tcp *_Nonnull tcp, onion_cb *_Nullable handler, void *_Nullable object) { tcp->handler = handler; tcp->object = object; }"
                , "static void handle(void *_Nullable object, int x) { Onion *o = (Onion *)object; if (o != nullptr) { o->got = x; } }"
                , "void tcp_do(Tcp *_Nonnull tcp) { if (tcp->handler != nullptr) { tcp->handler(tcp->object, tcp->n); } }"
                , "Crypto *_Nullable new_crypto(void) { Crypto *c = (Crypto *)calloc(1, sizeof(Crypto)); if (c == nullptr) { return nullptr; } Tcp *t = (Tcp *)calloc(1, sizeof(Tcp)); if (t == nullptr) { free(c); return nullptr; } c->tcp = t; return c; }"
                , "void kill_crypto(Crypto *_Nullable c) { if (c == nullptr) { return; } free(c->tcp); free(c); }"
                , "Onion *_Nullable new_onion(Crypto *_Nonnull c) { Onion *o = (Onion *)calloc(1, sizeof(Onion)); if (o == nullptr) { return nullptr; } o->c = c; set_handler(o->c->tcp, &handle, o); return o; }"
                , "void kill_onion(Onion *_Nullable o) { if (o == nullptr) { return; } " <> kill <> " free(o); }"
                , "Mess *_Nullable new_mess(void) { Mess *m = (Mess *)calloc(1, sizeof(Mess)); if (m == nullptr) { return nullptr; } Crypto *c = new_crypto(); if (c == nullptr) { free(m); return nullptr; } m->crypto = c; Onion *o = new_onion(c); if (o == nullptr) { kill_crypto(c); free(m); return nullptr; } m->onion = o; return m; }"
                , "void kill_mess(Mess *_Nullable m) { if (m == nullptr) { return; } kill_onion(m->onion); tcp_do(m->crypto->tcp); kill_crypto(m->crypto); free(m); }"
                ]

        it "has to go before the object" $
            program "set_handler(o->c->tcp, nullptr, nullptr);" `shouldReport` []

        it "may still be called if it doesn't" $
            program "" `shouldReport` ["left kill_onion o->c->tcp->object", "use tcp_do m->crypto->tcp->object"]

    describe "Lifetimes and Owners regressions" $ do
        it "does not mutually annihilate lvAlong=True Leaves differing only in lvHeld" $
            collapseLeaves
                [ Leaves (Param 0) [Deref, Field "a"] False False True True
                , Leaves (Param 0) [Deref, Field "a"] False False True False
                ] `shouldBe` [Leaves (Param 0) [Deref, Field "a"] False False True True]

        it "preserves Pointer right-identity when ptTargets is empty and ptAhead is non-empty" $ do
            let p = Pointer Set.empty Set.empty (Set.singleton "cur") True
            p <> mempty `shouldBe` p

        it "does not strip integer casts in returnedValue" $
            [ "void free(void *_Nullable p);"
            , "static int f(int *_Nonnull p) { free(p); return (uint8_t)-1; }"
            , "int bad(int *_Nonnull p) { if (f(p) >= 0) { return *p; } return 0; }"
            ] `shouldReport` ["deref p"]

        it "does not mark a possibly-null freed pointer as surely gone" $
            [ "void free(void *_Nullable p);"
            , "typedef struct Box { int *_Nullable child; } Box;"
            , "void bad(Box *_Nonnull obj, int flag) {"
            , "    free(obj->child);"
            , "    Box *p = nullptr;"
            , "    if (flag != 0) { p = obj; }"
            , "    flag = 0;"
            , "    free(p);"
            , "}"
            ] `shouldReport` ["left bad obj->child"]

        it "terminates in Owners on self-referential local declarations" $ do
            res <- timeout 2000000 (freedErrors
                [ "void free(void *_Nullable p);"
                , "void *_Nullable calloc(size_t n, size_t size);"
                , "typedef struct Ev { uint32_t count; } Ev;"
                , "typedef struct Watch { bool deleted; } Watch;"
                , "typedef struct Box { Ev *_Nonnull ev; Watch *_Nullable w; } Box;"
                , "static Watch *_Nullable ev_add(Ev *_Nonnull ev) { if (ev->count >= 100) { return nullptr; } Watch *w = (Watch *)calloc(1, sizeof(Watch)); if (w == nullptr) { return nullptr; } ++ev->count; return w; }"
                , "static void ev_del(Ev *_Nonnull ev, Watch *_Nullable w) { if (w == nullptr) { return; } --ev->count; free(w); }"
                , "void hang(Box *_Nonnull s) { Watch *x = x; ev_del(s->ev, x); }"
                ] >>= evaluate . length)
            res `shouldSatisfy` (/= Nothing)

        it "allows detaching a doubly linked list node before callback and free" $ do
            let base detachBody =
                    [ "void *_Nullable calloc(size_t n, size_t size);"
                    , "void free(void *_Nullable p);"
                    , "typedef struct Node Node;"
                    , "typedef struct List List;"
                    , "typedef void notify_cb(const Node *_Nonnull n);"
                    , "struct Node { Node *_Nullable prev; Node *_Nullable next; int id; };"
                    , "struct List { Node *_Nullable head; notify_cb *_Nullable cb; };"
                    , "static Node *_Nullable add_node(List *_Nonnull list, int id) {"
                    , "    Node *n = (Node *)calloc(1, sizeof(Node));"
                    , "    if (n == nullptr) { return nullptr; }"
                    , "    n->id = id;"
                    , "    n->prev = nullptr;"
                    , "    if (list->head != nullptr) { list->head->prev = n; }"
                    , "    n->next = list->head;"
                    , "    list->head = n;"
                    , "    return n;"
                    , "}"
                    , "static void detach_node(List *_Nonnull list, Node *_Nonnull n) {"
                    , detachBody
                    , "}"
                    , "static void kill_node(List *_Nonnull list, Node *_Nonnull n) {"
                    , "    detach_node(list, n);"
                    , "    free(n);"
                    , "}"
                    , "static void end_node(List *_Nonnull list, int id) {"
                    , "    Node *n = list->head;"
                    , "    while (n != nullptr && n->id != id) { n = n->next; }"
                    , "    if (n == nullptr) { return; }"
                    , "    detach_node(list, n);"
                    , "    if (list->cb != nullptr) { list->cb(n); }"
                    , "    free(n);"
                    , "}"
                    , "void run(List *_Nonnull list, int id) {"
                    , "    Node *n = add_node(list, id);"
                    , "    if (n != nullptr) { kill_node(list, n); }"
                    , "    end_node(list, id);"
                    , "}"
                    ]
            base "if (n->prev != nullptr) { n->prev->next = n->next; } else { list->head = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } n->prev = nullptr; n->next = nullptr;"
                `shouldReport` []
            -- Fault injection: omitting the successor's prev update must still
            -- be caught.
            errs <- freedErrors (base "if (n->prev != nullptr) { n->prev->next = n->next; } else { list->head = n->next; } n->prev = nullptr; n->next = nullptr;")
            errs `shouldSatisfy` (not . null)
            -- Fault injection: an early return before unlinking must not count
            -- as an unconditional detach.
            errsEarly <- freedErrors (base "if (n->id == 0) { return; } if (n->prev != nullptr) { n->prev->next = n->next; } else { list->head = n->next; } if (n->next != nullptr) { n->next->prev = n->prev; } n->prev = nullptr; n->next = nullptr;")
            errsEarly `shouldSatisfy` (not . null)

        it "keeps chData fields valid on in-place realloc across chain nodes while catching local aliases" $ do
            let header =
                    [ "void *_Nullable calloc(size_t n, size_t size);"
                    , "void *_Nullable realloc(void *_Nullable p, size_t size);"
                    , "void free(void *_Nullable p);"
                    , "typedef struct Node Node;"
                    , "struct Node { Node *_Nullable next; uint8_t *_Nullable buf; };"
                    , "typedef struct List { Node *_Nullable head; } List;"
                    , "static Node *_Nullable add(List *_Nonnull list) {"
                    , "    Node *n = (Node *)calloc(1, sizeof(Node));"
                    , "    if (n == nullptr) { return nullptr; }"
                    , "    n->next = list->head;"
                    , "    list->head = n;"
                    , "    return n;"
                    , "}"
                    , "static void grow(Node *_Nonnull n, size_t sz) {"
                    , "    uint8_t *p = (uint8_t *)realloc(n->buf, sz);"
                    , "    if (p != nullptr) { n->buf = p; }"
                    , "}"
                    , "static void drop_first(List *_Nonnull list) {"
                    , "    Node *n = list->head;"
                    , "    if (n == nullptr) { return; }"
                    , "    list->head = n->next;"
                    , "    free(n->buf);"
                    , "    n->buf = nullptr;"
                    , "    free(n);"
                    , "}"
                    ]
            (header ++
                [ "void ok(List *_Nonnull list, size_t sz) {"
                , "    Node *n = add(list);"
                , "    if (n != nullptr) { grow(n, sz); }"
                , "    drop_first(list);"
                , "}"
                ]) `shouldReport` []
            -- A local alias to n->buf before grow() must still be caught as
            -- dangling.
            (header ++
                [ "uint8_t bad(List *_Nonnull list, size_t sz) {"
                , "    Node *n = list->head;"
                , "    if (n == nullptr || n->buf == nullptr) { return 0; }"
                , "    uint8_t *old = n->buf;"
                , "    grow(n, sz);"
                , "    return *old;"
                , "}"
                ]) `shouldReport` ["deref old"]

        it "invalidates detached-place tracking on reassignment" $ do
            errs <- freedErrors
                [ "void *_Nullable calloc(size_t n, size_t size);"
                , "void free(void *_Nullable p);"
                , "typedef struct Node Node;"
                , "struct Node { Node *_Nullable prev; Node *_Nullable next; int id; };"
                , "typedef struct List { Node *_Nullable head; } List;"
                , "static Node *_Nullable add_node(List *_Nonnull list, int id) {"
                , "    Node *n = (Node *)calloc(1, sizeof(Node));"
                , "    if (n == nullptr) { return nullptr; }"
                , "    n->id = id; n->prev = nullptr; n->next = list->head;"
                , "    if (list->head != nullptr) { list->head->prev = n; }"
                , "    list->head = n;"
                , "    return n;"
                , "}"
                , "static void detach_node(List *_Nonnull list, Node *_Nonnull n) {"
                , "    if (n->prev != nullptr) { n->prev->next = n->next; } else { list->head = n->next; }"
                , "    if (n->next != nullptr) { n->next->prev = n->prev; }"
                , "    n->prev = nullptr; n->next = nullptr;"
                , "}"
                , "void bad_reassign(List *_Nonnull list, int id) {"
                , "    Node *n = list->head;"
                , "    while (n != nullptr && n->id != id) { n = n->next; }"
                , "    if (n == nullptr) { return; }"
                , "    detach_node(list, n);"
                , "    Node *other = list->head;"
                , "    if (other == nullptr) { free(n); return; }"
                , "    n = other;"
                , "    free(n);"
                , "}"
                , "void run(List *_Nonnull list, int id) {"
                , "    Node *n = add_node(list, id);"
                , "    if (n != nullptr) { bad_reassign(list, id); }"
                , "}"
                ]
            errs `shouldSatisfy` (not . null)

        it "accepts freeing a saved pointer when a field now points elsewhere, while still catching UAFs" $ do
            -- Re-entrant callback / external poll may replace h->box while old
            -- is held in a local; freeing old only when h->box != old must not
            -- mark h->box as dangling.
            [ "void free(void *_Nullable p);"
                , "typedef struct Box { int v; } Box;"
                , "typedef struct Holder { Box *_Nullable box; Box *_Nullable polling; } Holder;"
                , "void poll_box(Box *_Nonnull b);"
                , "int f(Holder *_Nonnull h) {"
                , "    if (h->box == nullptr) { return 0; }"
                , "    Box *const old = h->box;"
                , "    h->polling = old;"
                , "    poll_box(old);"
                , "    h->polling = nullptr;"
                , "    if (h->box != old) {"
                , "        free(old);"
                , "    }"
                , "    return h->box == nullptr ? 0 : h->box->v;"
                , "}"
                ] `shouldReport` []
            -- Same pattern when a callee explicitly replaces h->box on one path
            -- (multi-target join on h->box).
            [ "void *_Nullable calloc(size_t n, size_t size);"
                , "void free(void *_Nullable p);"
                , "typedef struct Box { int v; } Box;"
                , "typedef struct Holder { Box *_Nullable box; } Holder;"
                , "static void maybe_replace(Holder *_Nonnull h, bool flag) {"
                , "    if (flag) {"
                , "        Box *b = (Box *)calloc(1, sizeof(Box));"
                , "        if (b != nullptr) { h->box = b; }"
                , "    }"
                , "}"
                , "int f(Holder *_Nonnull h, bool flag) {"
                , "    if (h->box == nullptr) { return 0; }"
                , "    Box *const old = h->box;"
                , "    maybe_replace(h, flag);"
                , "    if (h->box != old) {"
                , "        free(old);"
                , "    }"
                , "    return h->box == nullptr ? 0 : h->box->v;"
                , "}"
                ] `shouldReport` []
            -- Negative: using old after freeing it inside the != branch must
            -- still be caught.
            [ "void free(void *_Nullable p);"
                , "typedef struct Box { int v; } Box;"
                , "typedef struct Holder { Box *_Nullable box; } Holder;"
                , "void poll_box(Box *_Nonnull b);"
                , "int bad_use_old(Holder *_Nonnull h) {"
                , "    if (h->box == nullptr) { return 0; }"
                , "    Box *const old = h->box;"
                , "    poll_box(old);"
                , "    if (h->box != old) {"
                , "        free(old);"
                , "        return old->v;"
                , "    }"
                , "    return h->box->v;"
                , "}"
                ] `shouldReport` ["deref old"]
            -- Negative: freeing old when h->box == old must still be caught.
            errsEq <- freedErrors
                [ "void free(void *_Nullable p);"
                , "typedef struct Box { int v; } Box;"
                , "typedef struct Holder { Box *_Nullable box; } Holder;"
                , "void poll_box(Box *_Nonnull b);"
                , "int bad_eq(Holder *_Nonnull h) {"
                , "    if (h->box == nullptr) { return 0; }"
                , "    Box *const old = h->box;"
                , "    poll_box(old);"
                , "    if (h->box == old) {"
                , "        free(old);"
                , "    }"
                , "    return h->box == nullptr ? 0 : h->box->v;"
                , "}"
                ]
            errsEq `shouldSatisfy` (not . null)
            -- Negative: interior pointer != base pointer still aliases the
            -- same freed allocation.
            [ "void *_Nullable malloc(size_t n);"
                , "void free(void *_Nullable p);"
                , "int bad_interior(void) {"
                , "    int *b = (int *)malloc(2 * sizeof(int));"
                , "    if (b == nullptr) { return 0; }"
                , "    int *a = &b[1];"
                , "    if (a != b) {"
                , "        free(b);"
                , "        return *a;"
                , "    }"
                , "    free(b);"
                , "    return 0;"
                , "}"
                ] `shouldReport` ["deref a"]

        it "preserves field precision when a callee only clears a pointer to nullptr" $ do
            -- A callee that may clear o->inner = nullptr (leaving it unchanged
            -- otherwise) must not invent an unknown target in the caller that
            -- collapses disjoint sub-fields of o->inner into one Within target.
            [ "void free(void *_Nullable p);"
                , "typedef struct Watch { int id; } Watch;"
                , "typedef struct Conn { Watch *_Nullable watch; } Conn;"
                , "typedef struct Sock Sock;"
                , "struct Sock { Sock *_Nullable next; Watch *_Nullable watch; };"
                , "typedef struct Inner { Conn *_Nullable conn; Sock *_Nullable socks; } Inner;"
                , "typedef struct Outer { Inner *_Nullable inner; int flag; } Outer;"
                , "static void touch(Outer *_Nonnull o, int cond) { o->flag = cond; }"
                , "static void maybe_clear(Outer *_Nonnull o, int cond) {"
                , "    touch(o, cond);"
                , "    if (o->flag != 0 && o->inner != nullptr) {"
                , "        o->inner = nullptr;"
                , "    }"
                , "}"
                , "static void drop_conn_watch(Outer *_Nonnull o) {"
                , "    if (o->inner == nullptr || o->inner->conn == nullptr) { return; }"
                , "    free(o->inner->conn->watch);"
                , "    free(o->inner->conn);"
                , "    o->inner->conn = nullptr;"
                , "}"
                , "int f(Outer *_Nonnull o, int cond) {"
                , "    maybe_clear(o, cond);"
                , "    drop_conn_watch(o);"
                , "    if (o->inner == nullptr || o->inner->socks == nullptr || o->inner->socks->next == nullptr || o->inner->socks->next->watch == nullptr) { return 0; }"
                , "    return o->inner->socks->next->watch->id;"
                , "}"
                ] `shouldReport` []
            -- Soundness: because maybe_clear may have set o->inner = nullptr,
            -- freeing o->inner afterward does not unconditionally free a fresh
            -- object that a saved local still aliases.
            errs <- freedErrors
                [ "void *_Nullable calloc(size_t n, size_t size);"
                , "void free(void *_Nullable p);"
                , "typedef struct Inner { int *_Nullable child; } Inner;"
                , "typedef struct Outer { Inner *_Nullable inner; int flag; } Outer;"
                , "void touch(Outer *_Nonnull o);"
                , "static void maybe_clear(Outer *_Nonnull o) {"
                , "    touch(o);"
                , "    if (o->flag != 0) { o->inner = nullptr; }"
                , "}"
                , "int bad_after_null(Outer *_Nonnull o) {"
                , "    Inner *in = (Inner *)calloc(1, sizeof(Inner));"
                , "    if (in == nullptr) { return 0; }"
                , "    in->child = (int *)calloc(1, sizeof(int));"
                , "    if (in->child == nullptr) { free(in); return 0; }"
                , "    o->inner = in;"
                , "    free(in->child);"
                , "    maybe_clear(o);"
                , "    free(o->inner);"
                , "    o->inner = nullptr;"
                , "    return *in->child;"
                , "}"
                ]
            errs `shouldSatisfy` (not . null)

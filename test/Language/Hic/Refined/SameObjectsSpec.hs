{-# LANGUAGE OverloadedStrings #-}
module Language.Hic.Refined.SameObjectsSpec (spec) where

import           Control.Exception                     (evaluate)
import           Data.Fix                              (Fix (..))
import qualified Data.Map.Strict                       as Map
import qualified Data.Set                              as Set
import           Data.Text                             (Text)
import           Language.Cimple                       (Lexeme (..), NodeF (..))
import qualified Language.Cimple                       as C
import           Language.Hic.Refined.BufferSize       (analyseBufferSizes,
                                                        returnedPlaces)
import           Language.Hic.Refined.BufferSize.Env      (CType (..), Env (..),
                                                           collectEnv, subnodes,
                                                           typesIn)
import           Language.Hic.Refined.BufferSize.Integers (Range (..))
import           Language.Hic.Refined.BufferSize.Paths    (Path (..), Step (..))
import           Language.Hic.Refined.Lifetimes           (checkLifetimes)
import           Language.Hic.Refined.Nullability         (analyseNullability)
import           Language.Hic.Refined.SameObjects         (Same (..),
                                                           SameFacts (..),
                                                           canonicalFor,
                                                           pathStep, sameFacts)
import           Language.Hic.TestUtils                (mustParseNodes)
import           System.Timeout                        (timeout)
import           Test.Hspec

factsOf :: [Text] -> IO SameFacts
factsOf code = do
    nodes <- mustParseNodes code
    return (sameFacts (collectEnv nodes) (returnedPlaces nodes) nodes)

backs :: [Text] -> IO [Same]
backs code = sfBacks <$> factsOf code

samesFor :: Text -> [Text] -> IO [Same]
samesFor st code = Map.findWithDefault [] st . sfSames <$> factsOf code

fnParts :: Text -> [C.Node (Lexeme Text)] -> IO ([C.Node (Lexeme Text)], C.Node (Lexeme Text))
fnParts name nodes = case [ (ps, b) | Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ n) ps)) b) <- concatMap subnodes nodes, n == name ] of
    (pair : _) -> return pair
    []         -> fail ("missing function " ++ show name)

-- | Fixture with @Conns@ holding an array of connection slots and @new_con@
-- storing its @parent@ argument on the allocated @Con@.
slots :: [Text] -> [Text]
slots rest =
    [ "typedef struct Con { void *_Nullable parent; int id; } Con;"
    , "typedef struct Slot { Con *_Nullable con; } Slot;"
    , "typedef struct Conns { Slot *_Nullable slots; int n; } Conns;"
    , "Con *_Nullable new_con(void *_Nullable parent) { Con *temp = (Con *)calloc(1, sizeof(Con)); if (temp == nullptr) { return nullptr; } temp->parent = parent; return temp; }"
    ] ++ rest

-- | Fixture with fixed inline slots array.
inlineSlots :: [Text] -> [Text]
inlineSlots rest =
    [ "typedef struct Con { void *_Nullable parent; int id; } Con;"
    , "typedef struct Slot { Con *_Nullable con; } Slot;"
    , "typedef struct Conns { Slot slots[4]; int n; } Conns;"
    , "Con *_Nullable new_con(void *_Nullable parent) { Con *temp = (Con *)calloc(1, sizeof(Con)); if (temp == nullptr) { return nullptr; } temp->parent = parent; return temp; }"
    ] ++ rest

spec :: Spec
spec = describe "SameObjects" $ do
    it "knows an object made with the one holding it to point back to that" $
        backs (inlineSlots ["bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"])
            `shouldReturn` [Same "Conns" [Field "slots", Index "*" True, Field "con", Deref, Field "parent"] []]

    it "knows nothing of it where one store gives it another object" $
        backs (inlineSlots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "bool lend(Conns *_Nonnull c, Conns *_Nonnull other) { c->slots[0].con = new_con(other); return c->slots[0].con != nullptr; }"
            ]) `shouldReturn` []

    it "knows an object made in a retry loop with a nullable local to point back to its owner" $
        backs (inlineSlots
            [ "bool add(Conns *_Nonnull c, uint32_t i) {"
            , "  if (i >= 4) { return false; }"
            , "  Slot *slot = &c->slots[i];"
            , "  Con *new_c = nullptr;"
            , "  for (uint16_t attempt = 0; attempt < 2; ++attempt) {"
            , "    new_c = new_con(c);"
            , "    if (new_c != nullptr) { break; }"
            , "  }"
            , "  if (new_c == nullptr) { return false; }"
            , "  slot->con = new_c;"
            , "  return true;"
            , "}"
            ]) `shouldReturn` [Same "Conns" [Field "slots", Index "*" True, Field "con", Deref, Field "parent"] []]

    it "rejects a multi-assignment local when any non-null branch uses another owner" $
        backs (inlineSlots
            [ "bool add(Conns *_Nonnull c, Conns *_Nonnull other, uint32_t i, bool flag) {"
            , "  if (i >= 4) { return false; }"
            , "  Slot *slot = &c->slots[i];"
            , "  Con *new_c = nullptr;"
            , "  if (flag) { new_c = new_con(c); } else { new_c = new_con(other); }"
            , "  slot->con = new_c;"
            , "  return slot->con != nullptr;"
            , "}"
            ]) `shouldReturn` []

    it "rejects a multi-assignment local when the owner variable is reassigned" $
        backs (inlineSlots
            [ "bool add(Conns *_Nonnull c, Conns *_Nonnull other, uint32_t i) {"
            , "  if (i >= 4) { return false; }"
            , "  Conns *p = c;"
            , "  Con *new_c = nullptr;"
            , "  for (uint16_t attempt = 0; attempt < 2; ++attempt) {"
            , "    new_c = new_con(p);"
            , "    p = other;"
            , "  }"
            , "  p->slots[i].con = new_c;"
            , "  return new_c != nullptr;"
            , "}"
            ]) `shouldReturn` []

    it "terminates when canonicalising symmetric Same pairs" $ do
        nodes <- mustParseNodes
            [ "typedef struct Rec { int *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable f1(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->a = s->b; return s; }"
            , "Rec *_Nullable f2(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->b = s->a; return s; }"
            , "int use(Rec *_Nonnull s) { return s->a == nullptr ? 0 : *s->a; }"
            ]
        (params, body) <- fnParts "use" nodes
        let env = collectEnv nodes
            sf = sameFacts env (returnedPlaces nodes) nodes
            types = typesIn env params body
        res <- timeout 1000000 (evaluate (length (show (canonicalFor env sf "use" types body (Path "s" [Deref, Field "a"])))))
        res `shouldNotBe` Nothing

    it "gives both sides of a symmetric pair one name" $ do
        nodes <- mustParseNodes
            [ "typedef struct Rec { int *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable f1(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->a = s->b; return s; }"
            , "Rec *_Nullable f2(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->b = s->a; return s; }"
            , "int use(Rec *_Nonnull s) { return s->a == nullptr ? 0 : *s->a; }"
            ]
        (params, body) <- fnParts "use" nodes
        let env = collectEnv nodes
            sf = sameFacts env (returnedPlaces nodes) nodes
            types = typesIn env params body
            canonical steps = canonicalFor env sf "use" types body (Path "s" steps)
        map canonical [[Deref, Field "a"], [Deref, Field "b"]] `shouldBe` replicate 2 (Path "s" [Deref, Field "a"])

    it "terminates when canonicalising strictly growing Same pairs" $ do
        nodes <- mustParseNodes
            [ "typedef struct Rec Rec;"
            , "struct Rec { Rec *_Nullable a; Rec *_Nullable b; Rec *_Nullable c; Rec *_Nullable d; };"
            , "Rec *_Nullable f0(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->c = nullptr; s->d = nullptr; return s; }"
            , "Rec *_Nullable f1(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->a = s->b->c; return s; }"
            , "Rec *_Nullable f2(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->b = s->a->d; return s; }"
            , "int use(Rec *_Nonnull s) { return s->a == nullptr ? 0 : 1; }"
            ]
        (params, body) <- fnParts "use" nodes
        let env = collectEnv nodes
            sf = sameFacts env (returnedPlaces nodes) nodes
            types = typesIn env params body
        res <- timeout 1000000 (evaluate (length (show (canonicalFor env sf "use" types body (Path "s" [Deref, Field "a"])))))
        res `shouldNotBe` Nothing

    it "terminates in Lifetimes on symmetric Same pairs with dereferences" $ do
        nodes <- mustParseNodes
            [ "typedef struct Child { int *_Nullable x; } Child;"
            , "Child *_Nullable make_c(int *_Nullable x) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->x = x; return c; }"
            , "typedef struct Rec { Child *_Nullable p; Child *_Nullable q; } Rec;"
            , "Rec *_Nullable f1(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->p = make_c(s->q->x); return s; }"
            , "Rec *_Nullable f2(void) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->q = make_c(s->p->x); return s; }"
            , "int use(Rec *_Nonnull s) { if (s->p == nullptr || s->p->x == nullptr) { return 0; } return *s->p->x; }"
            ]
        let files = [("test.c", nodes)]
            sizes = analyseBufferSizes files
            nulls = analyseNullability sizes files
        res <- timeout 1000000 (evaluate (length (show (checkLifetimes sizes nulls files))))
        res `shouldNotBe` Nothing

    it "rejects cross-function settled when the fresh object escapes before the field write" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "void helper(Rec *_Nonnull s) { s->a = new_child(s->b); }"
            , "Rec *_Nullable make_s(int *_Nullable p) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } helper(s); s->b = p; return s; }"
            ] `shouldReturn` []

    it "accepts cross-function settled when the fresh object is written before escaping" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "void helper(Rec *_Nonnull s) { s->a = new_child(s->b); }"
            , "Rec *_Nullable make_s(int *_Nullable p) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->b = p; return s; }"
            ] `shouldReturn` [Same "Rec" [Field "a", Deref, Field "parent_b"] [Field "b"]]

    it "rejects cross-function settled when the fresh object escapes through an initialiser" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "void helper(Rec *_Nonnull s) { s->a = new_child(s->b); }"
            , "void helper_arr(Rec *_Nonnull arr[_Nonnull 1]) { helper(arr[0]); }"
            , "Rec *_Nullable make_s(int *_Nullable p) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } Rec *arr[1] = { s }; helper_arr(arr); s->b = p; return s; }"
            ] `shouldReturn` []

    it "accepts cross-function settled when the fresh object is only measured, tested and read before the write" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "void helper(Rec *_Nonnull s) { s->a = new_child(s->b); }"
            , "Rec *_Nullable make_s(int *_Nullable p) { Rec *s = (Rec *)calloc(1, sizeof(*s)); if (s == nullptr || s->a != nullptr) { return nullptr; } s->b = p; return s; }"
            ] `shouldReturn` [Same "Rec" [Field "a", Deref, Field "parent_b"] [Field "b"]]

    it "does not crash on static variadic functions in paramAliases" $
        backs
            [ "typedef struct Rec { int x; } Rec;"
            , "static void vf(int *_Nonnull p, ...) { return; }"
            , "void caller(Rec *_Nonnull s) { vf(&s->x, s); }"
            ] `shouldReturn` []

    it "rejects realloc from a void * variable" $
        backs (slots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "void bad(Conns *_Nonnull c, void *_Nullable v) { c->slots = (Slot *)realloc(v, 4 * sizeof(Slot)); }"
            ]) `shouldReturn` []

    it "rejects realloc of an untyped cast argument" $
        backs (slots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "void bad(Conns *_Nonnull c) { c->slots = (Slot *)realloc((Slot *)mystery(), 4 * sizeof(Slot)); }"
            ]) `shouldReturn` []

    it "rejects realloc when both lhs and argument have no readable path" $
        backs (slots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "Conns *_Nonnull get_c(void);"
            , "void bad(void) { get_c()->slots = (Slot *)realloc(mystery(), 4 * sizeof(Slot)); }"
            ]) `shouldReturn` []

    it "still accepts in-place realloc of the same slot field" $
        backs (slots
            [ "bool add(Conns *_Nonnull c, uint32_t i) { if (i >= 4) { return false; } Slot *slot = &c->slots[i]; slot->con = new_con(c); return slot->con != nullptr; }"
            , "void grow(Conns *_Nonnull c, uint32_t n) { c->slots = (Slot *)realloc(c->slots, (n + 1) * sizeof(Slot)); }"
            ]) `shouldReturn` [Same "Conns" [Field "slots", Index "*" True, Field "con", Deref, Field "parent"] []]

    it "rejects a store ordered before the use in source only via backward goto" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable make_s(int *_Nullable p) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } goto SECOND; FIRST: s->b = p; return s; SECOND: s->a = new_child(s->b); goto FIRST; }"
            ] `shouldReturn` []

    it "accepts a store that only happens on one branch before the use, as both are null otherwise" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable make_s(int *_Nullable p, int c) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } if (c != 0) { s->b = p; } s->a = new_child(s->b); return s; }"
            ] `shouldReturn` [Same "Rec" [Field "a", Deref, Field "parent_b"] [Field "b"]]

    it "rejects a store that may happen after the use" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable make_s(int *_Nullable p, int c) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } s->a = new_child(s->b); if (c != 0) { s->b = p; } return s; }"
            ] `shouldReturn` []

    it "rejects a store on another branch in the same loop" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable make_s(int *_Nullable p, int c) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } for (int i = 0; i < 2; ++i) { if (i == c) { s->b = p; } else { s->a = new_child(s->b); } } return s; }"
            ] `shouldReturn` []

    it "rejects a field written inside a backward-goto loop" $
        samesFor "Rec"
            [ "typedef struct Child { int *_Nullable parent_b; } Child;"
            , "Child *_Nullable new_child(int *_Nullable b) { Child *c = (Child *)calloc(1, sizeof(Child)); if (c == nullptr) { return nullptr; } c->parent_b = b; return c; }"
            , "typedef struct Rec { Child *_Nullable a; int *_Nullable b; } Rec;"
            , "Rec *_Nullable make_s(int *_Nullable p, int c) { Rec *s = (Rec *)calloc(1, sizeof(Rec)); if (s == nullptr) { return nullptr; } AGAIN: s->b = p; s->a = new_child(s->b); if (c != 0) { --c; goto AGAIN; } return s; }"
            ] `shouldReturn` []

    describe "realloc vs fresh allocators" $ do
        it "does not treat realloc or GNU_ALLOC_SIZE reallocators as fresh constructors in sfKept" $ do
            sf <- factsOf
                [ "typedef struct Con { void *_Nullable parent; } Con;"
                , "Con *_Nullable fake_new(void *_Nullable old, void *_Nullable parent) { Con *c = (Con *)realloc(old, sizeof(Con)); if (c == nullptr) { return nullptr; } c->parent = parent; return c; }"
                ]
            Set.member ("Con", "parent") (sfKept sf) `shouldBe` False

        it "infers a wrapper calling memory_realloc_cb as a reallocator, not fresh" $ do
            sf <- factsOf
                [ "GNU_ALLOC_SIZE(3) typedef void *_Nullable memory_realloc_cb(void *_Nullable self, void *_Nullable ptr, uint32_t size);"
                , "typedef struct Memory_Funcs { memory_realloc_cb *_Nonnull realloc_callback; } Memory_Funcs;"
                , "typedef struct Memory { const Memory_Funcs *_Nonnull funcs; void *_Nullable user_data; } Memory;"
                , "GNU_ALLOC_SIZE(3) void *_Nullable mem_brealloc(const Memory *_Nonnull mem, void *_Nullable ptr, uint32_t size) { return mem->funcs->realloc_callback(mem->user_data, ptr, size); }"
                , "typedef struct Con { void *_Nullable parent; } Con;"
                , "Con *_Nullable fake_new(const Memory *_Nonnull mem, void *_Nullable old, void *_Nullable parent) { Con *c = (Con *)mem_brealloc(mem, old, (uint32_t)sizeof(Con)); if (c == nullptr) { return nullptr; } c->parent = parent; return c; }"
                ]
            Set.member ("Con", "parent") (sfKept sf) `shouldBe` False

        it "infers a transitive wrapper calling realloc as a reallocator regardless of name" $ do
            sf <- factsOf
                [ "GNU_ALLOC_SIZE(2) void *_Nullable grow_slot(void *_Nullable ptr, uint32_t size) { return realloc(ptr, size); }"
                , "GNU_ALLOC_SIZE(2) void *_Nullable resize_buf(void *_Nullable ptr, uint32_t size) { return grow_slot(ptr, size); }"
                , "typedef struct Con { void *_Nullable parent; } Con;"
                , "Con *_Nullable fake_new(void *_Nullable old, void *_Nullable parent) { Con *c = (Con *)resize_buf(old, (uint32_t)sizeof(Con)); if (c == nullptr) { return nullptr; } c->parent = parent; return c; }"
                ]
            Set.member ("Con", "parent") (sfKept sf) `shouldBe` False

        it "still treats realloc(nullptr, ...) as fresh" $ do
            sf <- factsOf
                [ "typedef struct Con { void *_Nullable parent; } Con;"
                , "Con *_Nullable ok_new(void *_Nullable parent) { Con *c = (Con *)realloc(nullptr, sizeof(Con)); if (c == nullptr) { return nullptr; } c->parent = parent; return c; }"
                ]
            Set.member ("Con", "parent") (sfKept sf) `shouldBe` True

        it "spoils envOwnedFields on realloc of another pointer but keeps in-place realloc" $ do
            badNodes <- mustParseNodes
                [ "typedef struct Buf { uint8_t *_Nullable data; } Buf;"
                , "void bad(Buf *_Nonnull b, void *_Nullable other, size_t n) { uint8_t *t = (uint8_t *)realloc(other, n); if (t != nullptr) { b->data = t; } }"
                ]
            Set.member ("Buf", "data") (envOwnedFields (collectEnv badNodes)) `shouldBe` False
            okNodes <- mustParseNodes
                [ "typedef struct Buf { uint8_t *_Nullable data; } Buf;"
                , "void ok(Buf *_Nonnull b, size_t n) { uint8_t *t = (uint8_t *)realloc(b->data, n); if (t != nullptr) { b->data = t; } }"
                ]
            Set.member ("Buf", "data") (envOwnedFields (collectEnv okNodes)) `shouldBe` True

    describe "pathStep on decayed arrays" $
        it "allows Deref on array types by dropping the outermost dimension" $ do
            let env = collectEnv []
            pathStep env (CType "Node" 0 [Range (Just 1) (Just 1)]) Deref `shouldBe` Just (CType "Node" 0 [])


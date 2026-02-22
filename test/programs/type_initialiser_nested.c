struct Foo {
    int32_t xx;
};

struct Bar {
    uint32_t yy[10];
};

typedef enum Item_Type {
    ITEM_FOO,
    ITEM_BAR,
} Item_Type;

union Item_Data {
    struct Foo *_Nonnull foo;
    struct Bar *_Nonnull bar;
};

struct Item {
    Item_Type type;
    union Item_Data data;
};

struct Inner {
    struct Bar *_Nonnull bar;
};

struct Outer {
    struct Inner inner;
};

uint32_t test_it(struct Foo *_Nonnull foo)
{
    struct Outer outer = {{foo}}; // error: Refined type mismatch detected in fixpoint solver
    return outer.inner.bar->yy[9];
}

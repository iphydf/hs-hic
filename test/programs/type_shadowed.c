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

int32_t test_it(struct Foo *_Nonnull foo, struct Bar *_Nonnull bar)
{
    struct Foo *_Nonnull ptr = foo;
    if (foo->xx == 0) {
        struct Bar *_Nonnull ptr = bar;
        ptr->yy[0] = 1;
    }
    struct Bar *_Nonnull res = ptr; // error: Refined type mismatch detected in fixpoint solver
    res->yy[9] = 1;
    return 0;
}

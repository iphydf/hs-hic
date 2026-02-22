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

uint32_t test_it(struct Foo *_Nonnull foo, struct Bar *_Nonnull bar)
{
    struct Bar *_Nonnull ptr = bar;
    if (foo->xx == 0) {
        struct Foo *_Nonnull ptr = foo;
        ptr->xx = 1;
    }
    struct Bar *_Nonnull res = ptr;
    return res->yy[9];
}

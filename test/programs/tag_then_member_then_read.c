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

uint32_t change(struct Item *_Nonnull item, struct Bar *_Nonnull bar)
{
    item->type = ITEM_BAR;
    item->data.bar = bar;
    return item->data.bar->yy[9];
}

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

static uint32_t handle(void *_Nonnull *_Nonnull objects)
{
    const struct Bar *_Nonnull bar = (const struct Bar *_Nonnull)objects[0];
    return bar->yy[9];
}

int main(void)
{
    struct Foo foo = {0};
    void *_Nonnull objects[1] = {&foo};
    handle(objects); // error: Refined type mismatch detected in fixpoint solver
    return 0;
}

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

static uint32_t handle(void *_Nonnull userdata)
{
    struct Inner inner = {userdata};
    return inner.bar->yy[9];
}

int main(void)
{
    struct Foo foo = {0};
    return handle(&foo) == 7 ? 1 : 0; // error: Refined type mismatch detected in fixpoint solver
}

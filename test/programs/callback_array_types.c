struct Foo {
    int32_t xx;
};

struct Bar {
    uint8_t *_Nullable pp;
    uint32_t yy[10];
};

typedef void my_cb(void *_Nonnull userdata);

struct Reg {
    my_cb *_Nonnull cb;
    void *_Nonnull userdata;
};

static void bar_handle(void *_Nonnull userdata)
{
    struct Bar *_Nonnull bar = (struct Bar *_Nonnull)userdata;
    bar->yy[9] = 1;
}

static void foo_handle(void *_Nonnull userdata)
{
    struct Foo *_Nonnull foo = (struct Foo *_Nonnull)userdata;
    foo->xx = 1;
}

int main(void)
{
    struct Foo foo = {0};
    struct Bar bar = {nullptr};
    my_cb *_Nonnull cbs[2] = {bar_handle, foo_handle};
    cbs[0](&bar);
    cbs[1](&foo);
    return 0;
}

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

int main(void)
{
    struct Foo foo = {0};
    my_cb *_Nonnull cbs[1];
    cbs[0] = bar_handle;
    cbs[0](&foo); // error: &foo is a Foo, but bar_handle takes it for a Bar
    return 0;
}

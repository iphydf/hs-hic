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
    struct Bar bar = {nullptr};
    struct Reg reg;
    reg.cb = bar_handle;
    reg.userdata = &bar;
    struct Reg *pr = &reg;
    pr->userdata = &foo; // error: &foo is a Foo, but bar_handle takes it for a Bar
    reg.cb(reg.userdata);
    return 0;
}

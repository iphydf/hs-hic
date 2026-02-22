void free(void *_Nullable p);
void *_Nullable calloc(size_t n, size_t size);
void *_Nullable realloc(void *_Nullable p, size_t size);

struct Foo {
    int val;
    struct Foo *_Nullable next;
    uint8_t *_Nullable buf;
};

struct Box {
    int *_Nullable p;
};

static void show(const struct Box *_Nonnull b)
{
    if (b->p != nullptr) {
        *b->p = 1;
    }
}

void f(int n);

void f(int n)
{
    struct Box b = {nullptr};
    if (n > 2) {
        int x = 3;
        b.p = &x;
        goto CLEANUP;
    }
    if (n < -4) {
        b.p = nullptr;
    }
CLEANUP:
    show(&b); // error: b.p may point to freed memory where show uses it
}

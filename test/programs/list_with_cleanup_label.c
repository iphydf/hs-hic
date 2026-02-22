void free(void *_Nullable p);
void *_Nullable calloc(size_t n, size_t size);
void *_Nullable realloc(void *_Nullable p, size_t size);

struct Foo {
    int val;
    struct Foo *_Nullable next;
    uint8_t *_Nullable buf;
};

struct Node {
    int number;
    struct Node *_Nullable next;
    struct Node *_Nullable prev;
};

struct List {
    struct Node *_Nullable first;
};

void add(struct List *_Nonnull l, int number);

void add(struct List *_Nonnull l, int number)
{
    struct Node *n = (struct Node *)calloc(1, sizeof(struct Node));
    if (n == nullptr) {
        return;
    }
    if (number < 0) {
        goto FAIL;
    }
    n->number = number;
    n->prev = nullptr;
    n->next = l->first;
    if (l->first != nullptr) {
        l->first->prev = n;
    }
    l->first = n;
    return;
FAIL:
    free(n);
}

static void cut(struct List *_Nonnull l, struct Node *_Nonnull n)
{
    if (n->prev != nullptr) {
        n->prev->next = n->next;
    } else {
        l->first = n->next;
    }
    if (n->next != nullptr) {
        n->next->prev = n->prev;
    }
    free(n);
}

void out_all(struct List *_Nonnull l);

void out_all(struct List *_Nonnull l)
{
    while (l->first != nullptr) {
        cut(l, l->first);
    }
}

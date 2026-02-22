typedef enum Kind {
    KIND_NUM,
    KIND_BIG,
} Kind;

union Data {
    int32_t *num;
    int64_t *big;
};

struct Val {
    Kind kind;
    union Data data;
};

static int64_t val_get(const struct Val *_Nonnull val)
{
    if (val->kind == KIND_BIG && val->data.big != nullptr) {
        return *val->data.big;
    }

    return 0;
}

int64_t run_it(int32_t *_Nonnull num);

int64_t run_it(int32_t *_Nonnull num)
{
    struct Val val;
    val.kind = KIND_NUM;
    val.data.num = num;
    Kind *kind = &val.kind; // error: the tag of a union is set without the member that belongs to it
    *kind = KIND_BIG;
    return val_get(&val);
}

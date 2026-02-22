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

int64_t run_it(struct Val val, int32_t *_Nonnull num, int64_t *_Nonnull big);

int64_t run_it(struct Val val, int32_t *_Nonnull num, int64_t *_Nonnull big)
{
    struct Val *ref = &val;

    if (val.kind == KIND_BIG) {
        ref->kind = KIND_NUM;
        ref->data.num = num;
        return val.data.big == nullptr ? 0 : *val.data.big; // error: union member big is used where the tag of the union isn't known
    }

    return 0;
}

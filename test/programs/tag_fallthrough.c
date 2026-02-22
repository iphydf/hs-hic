typedef enum Kind {
    KIND_NUM,
    KIND_BIG,
    KIND_OLD,
} Kind;

union Data {
    int32_t *num;
    int64_t *big;
};

struct Val {
    Kind kind;
    union Data data;
};

static void val_set(struct Val *_Nonnull val, int32_t *_Nonnull num)
{
    val->kind = KIND_NUM;
    val->data.num = num;
}

int64_t run_it(struct Val *_Nonnull val, int32_t *_Nonnull num);

int64_t run_it(struct Val *_Nonnull val, int32_t *_Nonnull num)
{
    switch (val->kind) {
        case KIND_OLD: {
            val_set(val, num);
        }

        case KIND_BIG: {
            return val->data.big == nullptr ? 0 : *val->data.big; // error: union member big is used where the tag of the union isn't known
        }

        case KIND_NUM: {
            return 0;
        }
    }

    return 0;
}

typedef enum Kind {
    KIND_NUM,
    KIND_BIG,
} Kind;

struct Item {
    int32_t num;
    Kind kind;
    int32_t *_Nonnull ptr;
};

int32_t get_num(void);

int32_t get_num(void)
{
    const struct Item item = {1}; // error: nullptr is null, but item.ptr must not be
    return *item.ptr;
}

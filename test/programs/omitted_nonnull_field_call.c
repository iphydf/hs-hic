int32_t next_num(void);

struct Item {
    int32_t num;
    int32_t *_Nonnull ptr;
};

int32_t get_num(void);

int32_t get_num(void)
{
    const struct Item item = {next_num()}; // error: nullptr is null, but item.ptr must not be
    return *item.ptr;
}

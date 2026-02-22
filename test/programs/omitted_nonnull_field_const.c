struct Item {
    int32_t num;
    int32_t *_Nonnull ptr;
};

static const struct Item kItem = {1}; // error: nullptr is null, but kItem.ptr must not be

int32_t get_num(void);

int32_t get_num(void)
{
    return *kItem.ptr;
}

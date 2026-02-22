static int32_t get_num(int32_t *_Nonnull *_Nonnull items)
{
    int32_t **alias = items; // error: *alias may be null, but *items must not be
    *alias = nullptr;
    return **items;
}

int32_t run_it(void);

int32_t run_it(void)
{
    int32_t num = 3;
    int32_t *_Nonnull ptr = &num;
    return get_num(&ptr);
}

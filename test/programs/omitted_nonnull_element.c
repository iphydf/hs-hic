int32_t get_num(int32_t *_Nonnull val);

int32_t get_num(int32_t *_Nonnull val)
{
    int32_t *_Nonnull items[2] = {val}; // error: nullptr is null, but items[1] must not be
    return *items[1];
}

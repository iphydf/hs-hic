int32_t *_Nullable find_num(int32_t key);

static bool init_ptr(int32_t *_Nullable *_Nonnull out, int32_t *_Nonnull val)
{
    *out = val;
    return *val > 3;
}

int32_t get_num(int32_t key, int32_t *_Nonnull val);

int32_t get_num(int32_t key, int32_t *_Nonnull val)
{
    int32_t *ptr = find_num(key);
    int32_t *_Nonnull res = ptr == nullptr ? (init_ptr(&ptr, val) ? find_num(key) : find_num(key)) : ptr; // error: ptr == nullptr ? (init_ptr(&ptr, val) ? find_num(key) : find_num(key)) : ptr may be null, but res must not be
    return *res;
}

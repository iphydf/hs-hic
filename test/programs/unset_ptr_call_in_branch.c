static bool init_ptr(int32_t *_Nullable *_Nonnull out, int32_t *_Nonnull val)
{
    *out = val;
    return true;
}

int32_t get_num(bool cond, int32_t *_Nonnull val);

int32_t get_num(bool cond, int32_t *_Nonnull val)
{
    int32_t *ptr;

    if (cond) {
        const bool ok = init_ptr(&ptr, val);

        if (!ok) {
            return 0;
        }
    }

    return ptr == nullptr ? 0 : *ptr; // error: ptr may be used before it's set
}

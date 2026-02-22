static int32_t *_Nullable *_Nonnull as_nullable(int32_t *_Nonnull *_Nonnull items)
{
    return items; // error: *as_nullable() may be null, but *items must not be
}

int32_t run_it(int32_t *_Nonnull val);

int32_t run_it(int32_t *_Nonnull val)
{
    int32_t *_Nonnull ptr = val;
    int32_t **ref = as_nullable(&ptr);
    *ref = nullptr;
    return *ptr;
}

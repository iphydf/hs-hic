static bool init_num(int32_t *_Nonnull out)
{
    *out = 3;
    return true;
}

int32_t get_num(void);

int32_t get_num(void)
{
    int32_t num;
    const int32_t first = num; // error: num may be used before it's set
    const bool ok = init_num(&num);
    return ok ? first : 0;
}

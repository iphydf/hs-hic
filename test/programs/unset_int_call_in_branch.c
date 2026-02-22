static bool init_num(int32_t *_Nonnull out)
{
    *out = 3;
    return true;
}

int32_t get_num(bool cond);

int32_t get_num(bool cond)
{
    int32_t num;

    if (cond) {
        const bool ok = init_num(&num);

        if (!ok) {
            return 0;
        }
    }

    return num; // error: num may be used before it's set
}

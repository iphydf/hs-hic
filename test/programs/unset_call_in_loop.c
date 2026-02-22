static bool read_num(int32_t *_Nonnull out, uint32_t key)
{
    *out = 1;
    return key > 3;
}

int32_t run_it(uint32_t len);

int32_t run_it(uint32_t len)
{
    int32_t num;

    for (uint32_t i = 0; i < len; ++i) {
        const bool okay = read_num(&num, i);

        if (okay) {
            break;
        }
    }

    return num; // error: num may be used before it's set
}

int f(bool b);

int f(bool b)
{
    uint32_t z = 0;
    const uint32_t *p = &z;
    for (uint32_t i = 0; i < 9; ++i) {
        if (b) {
            p = &i;
            break;
        }
    }
    return *p == 3 ? 1 : 0; // error: p may point to freed memory where it's dereferenced
}

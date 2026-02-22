int f(bool b);

int f(bool b)
{
    int z = 0;
    int *p = &z;
    for (uint32_t i = 0; i < 3; ++i) {
        p = &z;
        if (b) {
            int x = 3;
            p = &x;
            goto NEXT_IT;
        }
        z = 1;
NEXT_IT:
        z = *p; // error: p may point to freed memory where it's dereferenced
    }
    return z;
}

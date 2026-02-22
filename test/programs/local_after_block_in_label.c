int f(bool b);

int f(bool b)
{
    int z = 0;
    int *p = &z;
    if (b) {
        goto SKIP_IT;
    }
    z = 2;
SKIP_IT:
    for (uint32_t i = 0; i < 3; ++i) {
        int x = 3;
        p = &x;
    }
    z = 4;
    return *p; // error: p may point to freed memory where it's dereferenced
}

int32_t after_return(int32_t n)
{
    if (n == 0) {
        return 0;
    }
    return 100 / n;
}

int32_t small(int16_t n)
{
    if (n != 0) {
        return 100 % n;
    }
    return 0;
}

int32_t choice(int32_t n)
{
    return n == 0 ? 0 : 100 / n;
}

int32_t either(int32_t a, int32_t n)
{
    if (n == 0 || n == -1) {
        return 0;
    }
    return a / n;
}

int32_t copied(int32_t n)
{
    const int32_t m = n;
    if (n == 0) {
        return 0;
    }
    return 100 / m;
}

int32_t moved(int32_t n)
{
    if (n < 0 || n == 5) {
        return 0;
    }
    n -= 5;
    return 100 / n;
}

int32_t replaced(int32_t n)
{
    if (n == 0) {
        n = 3;
    }
    return 100 / n;
}

int32_t next(void);

int32_t changed(int32_t n)
{
    if (n == 0) {
        return 0;
    }
    n += 5; // error: signed arithmetic may overflow: value ranges from -2147483643 to 2147483652, outside type range -2147483648 to 2147483647
    return 100 / n; // error: divisor n may be zero
}

int32_t assigned(int32_t n)
{
    if (n == 0) {
        return 0;
    }
    n = next();
    return 100 / n; // error: divisor n may be zero
}

int32_t in_loop(int32_t n)
{
    int32_t sum = 0;
    if (n == 0) {
        return 0;
    }
    for (uint32_t i = 0; i < 3; ++i) {
        sum = 100 / n; // error: divisor n may be zero
        n = next();
    }
    return sum;
}

int32_t one_branch(int32_t n, bool check)
{
    if (check && n == 0) {
        return 0;
    }
    return 100 / n; // error: divisor n may be zero
}

int32_t other_overflow(int32_t a, int32_t n)
{
    if (n == 0) {
        return 0;
    }
    return a / n; // error: signed division a / n may overflow (minimum value divided by -1)
}

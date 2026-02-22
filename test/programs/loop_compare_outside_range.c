uint32_t count_down(uint32_t start)
{
    uint32_t n = start < 100 ? start : 100;
    uint32_t steps = 0;
    while (n > 0) {
        if (n == UINT32_MAX) {
            break;
        }
        --n;
        steps ^= n;
    }
    return steps;
}

int until_end(void)
{
    uint8_t buf[8] = {0};
    const uint8_t *_Nonnull it = buf;
    const uint8_t *_Nonnull end = buf + 8;
    int sum = 0;
    while (it < end) {
        sum ^= *it;
        ++it;
    }
    return sum;
}

int until_equal(const uint8_t *_Nonnull p, uint32_t length)
{
    const uint8_t *_Nonnull end = p + length;
    const uint8_t *_Nonnull it = p;
    int sum = 0;
    while (it != end) {
        sum ^= *it;
        ++it;
    }
    return sum;
}

int with_for(const uint8_t *_Nonnull p, uint32_t length)
{
    const uint8_t *_Nonnull end = p + length;
    int sum = 0;
    for (const uint8_t *_Nonnull it = p; it < end; ++it) {
        sum ^= *it;
    }
    return sum;
}

int wide(void)
{
    const uint32_t buf[8] = {0};
    const uint32_t *_Nonnull end = buf + 8;
    uint32_t sum = 0;
    for (const uint32_t *_Nonnull it = buf; it < end; ++it) {
        sum ^= *it;
    }
    return (int)(sum & 1);
}

int downwards(void)
{
    const uint8_t buf[8] = {0};
    const uint8_t *_Nonnull it = buf + 8;
    int sum = 0;
    while (it > buf) {
        --it;
        sum ^= *it;
    }
    return sum;
}

int once(uint32_t n)
{
    const uint8_t buf[8] = {0};
    if (n > 8) {
        return 0;
    }
    const uint8_t *_Nonnull it = buf + n;
    const uint8_t *_Nonnull end = buf + 8;
    if (it < end) {
        return *it;
    }
    return 0;
}

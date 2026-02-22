int including_end(void)
{
    uint8_t buf[8] = {0};
    const uint8_t *_Nonnull it = buf;
    const uint8_t *_Nonnull end = buf + 8;
    int sum = 0;
    while (it <= end) {
        sum ^= *it; // error: 0 may be out of bounds of it: it can be from 0 to 0, and buffer size is 0
        ++it; // error: it + 1 may be past the end of it: 1 can be from 1 to 1, and buffer size is 0
    }
    return sum;
}

int including_end_of_param(const uint8_t *_Nonnull p, uint32_t length)
{
    const uint8_t *_Nonnull end = p + length;
    int sum = 0;
    for (const uint8_t *_Nonnull it = p; it <= end; ++it) { // error: it + 1 may be past the end of it: 1 can be from 1 to 1, and buffer size is 0
        sum ^= *it; // error: 0 may be out of bounds of it: it can be from 0 to 0, and buffer size is 0
    }
    return sum;
}

int next_one(const uint8_t *_Nonnull p, uint32_t length)
{
    const uint8_t *_Nonnull end = p + length;
    int sum = 0;
    for (const uint8_t *_Nonnull it = p; it < end; ++it) {
        sum ^= it[1]; // error: 1 may be out of bounds of it: it can be from 1 to 1, and buffer size is 1
    }
    return sum;
}

int two_steps(const uint8_t *_Nonnull p, uint32_t length)
{
    const uint8_t *_Nonnull end = p + length;
    const uint8_t *_Nonnull it = p;
    int sum = 0;
    while (it != end) {
        sum ^= *it; // error: 0 may be out of bounds of it: it can be from 0 to 0, and buffer size is unknown
        it += 2; // error: it + 2 may be past the end of it: 2 can be from 2 to 2, and buffer size is unknown
    }
    return sum;
}

int other_buffer(void)
{
    const uint8_t a[8] = {0};
    const uint8_t b[4] = {0};
    const uint8_t *_Nonnull end = a + 8;
    int sum = 0;
    for (const uint8_t *_Nonnull it = b; it < end; ++it) { // error: it + 1 may be past the end of it: 1 can be from 1 to 1, and buffer size is unknown
        sum ^= *it; // error: 0 may be out of bounds of it: it can be from 0 to 0, and buffer size is unknown
    }
    return sum;
}

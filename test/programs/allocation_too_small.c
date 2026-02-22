struct Ring {
    uint32_t head;
    uint32_t count;
};

struct Ring *_Nullable ring_new(void)
{
    return (struct Ring *)calloc(1, sizeof(uint32_t)); // error: calloc(1, sizeof(uint32_t)) is too small for a Ring
}

void ring_use(void)
{
    struct Ring *ring = ring_new();

    if (ring == nullptr) {
        return;
    }

    ring->count = 1;
    free(ring);
}

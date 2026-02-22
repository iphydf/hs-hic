struct Buf {
    uint8_t *_Nullable mem;
};

bool run_it(uint32_t len);

bool run_it(uint32_t len)
{
    if (len == 0) {
        goto CLEANUP;
    }

    uint8_t *mem = (uint8_t *)calloc(len, 1);

    if (mem == nullptr) {
        return false;
    }

    free(mem);
    return true;

CLEANUP:
    free(mem); // error: mem may be used before it's set
    return false;
}

static bool get(uint8_t *_Nonnull byte)
{
    *byte = 1;
    return true;
}

void fill(uint8_t *_Nonnull data, uint32_t length)
{
    for (uint32_t i = 0; i <= length; ++i) {
        get(&data[i]); // error: argument 1 of get may have fewer elements than it needs: it's known to have 0, and it may need 1
    }
}

typedef struct Msg {
    const uint8_t *_Nonnull data;
    uint32_t data_size;
    uint32_t len;
} Msg;

typedef struct Session {
    vpx_codec_ctx_t decoder[1];
} Session;

int decode(Session *_Nonnull s, const Msg *_Nonnull msg)
{
    const uint32_t len = msg->len;
    if (len > msg->data_size + 1) {
        return -1;
    }
    return vpx_codec_decode(s->decoder, msg->data, len, nullptr, 0) == VPX_CODEC_OK ? 0 : -1; // error: argument 2 of vpx_codec_decode may have fewer elements than argument 3 says: it's known to have 0, and length can reach 4294967295
}

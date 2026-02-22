typedef struct Session {
    vpx_codec_ctx_t encoder[1];
    vpx_codec_iter_t iter;
    uint32_t total;
} Session;

static int next_frame(Session *_Nonnull s, uint8_t *_Nonnull *_Nonnull data, uint32_t *_Nonnull size)
{
    for (const vpx_codec_cx_pkt_t *pkt = vpx_codec_get_cx_data(s->encoder, &s->iter);
            pkt != nullptr;
            pkt = vpx_codec_get_cx_data(s->encoder, &s->iter)) {
        if (pkt->kind == VPX_CODEC_STATS_PKT && pkt->data.frame.buf != nullptr) { // error: union member frame is used where the tag of the union belongs to another member
            *data = (uint8_t *)pkt->data.frame.buf; // error: union member frame is used where the tag of the union belongs to another member
            *size = (uint32_t)pkt->data.frame.sz; // error: union member frame is used where the tag of the union belongs to another member
            return 1;
        }
    }
    return 0;
}

static uint32_t sum(const uint8_t *_Nonnull data, uint32_t length)
{
    uint32_t total = 0;
    for (uint32_t i = 0; i < length; ++i) {
        total += data[i];
    }
    return total;
}

void send(Session *_Nonnull s)
{
    uint8_t *data;
    uint32_t size;
    while (next_frame(s, &data, &size) != 0) {
        s->total += sum(data, size);
    }
}

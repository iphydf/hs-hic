typedef void frame_cb(uint16_t width, uint16_t height,
    const uint8_t y[_Nonnull /*! max(width, abs(ystride)) * height */],
    const uint8_t u[_Nonnull /*! max((width + 1) / 2, abs(ustride)) * ((height + 1) / 2) */],
    const uint8_t v[_Nonnull /*! max((width + 1) / 2, abs(vstride)) * ((height + 1) / 2) */],
    int32_t ystride, int32_t ustride, int32_t vstride,
    void *_Nullable user_data);

typedef void client_cb(uint16_t width, uint16_t height,
    const uint8_t y[_Nonnull /*! max(width, abs(ystride)) * height */],
    const uint8_t u[_Nonnull /*! max((width + 1) / 2, abs(ustride)) * ((height + 1) / 2) */],
    const uint8_t v[_Nonnull /*! max((width + 1) / 2, abs(vstride)) * ((height + 1) / 2) */],
    int32_t ystride, int32_t ustride, int32_t vstride,
    void *_Nullable user_data);

typedef struct Call {
    client_cb *_Nullable cb;
    void *_Nullable cb_data;
} Call;

typedef struct Session {
    vpx_codec_ctx_t decoder[1];
    frame_cb *_Nullable vcb;
    void *_Nullable user_data;
} Session;

static void handle_frame(uint16_t width, uint16_t height,
    const uint8_t y[_Nonnull /*! max(width, abs(ystride)) * height */],
    const uint8_t u[_Nonnull /*! max((width + 1) / 2, abs(ustride)) * ((height + 1) / 2) */],
    const uint8_t v[_Nonnull /*! max((width + 1) / 2, abs(vstride)) * ((height + 1) / 2) */],
    int32_t ystride, int32_t ustride, int32_t vstride,
    void *_Nullable user_data)
{
    const Call *call = (const Call *)user_data;
    if (call != nullptr && call->cb != nullptr) {
        call->cb(width, height, y, u, v, ystride, ustride, ystride, call->cb_data); // error: argument 5 of client_cb may have fewer elements than it needs: it's known to have 0, and it may need 70368744177664
    }
}

static void iterate(Session *_Nonnull s)
{
    vpx_codec_iter_t iter = nullptr;
    for (vpx_image_t *dest = vpx_codec_get_frame(s->decoder, &iter);
            dest != nullptr;
            dest = vpx_codec_get_frame(s->decoder, &iter)) {
        if (s->vcb != nullptr) {
            s->vcb(dest->d_w, dest->d_h + 1, // error: argument 3 of frame_cb may have fewer elements than it needs: its size isn't known, and it may need 140735340806145 // error: argument 4 of frame_cb may have fewer elements than it needs: its size isn't known, and it may need 70368744144896 // error: argument 5 of frame_cb may have fewer elements than it needs: its size isn't known, and it may need 70368744144896
                dest->planes[0], dest->planes[1], dest->planes[2],
                dest->stride[0], dest->stride[1], dest->stride[2], s->user_data);
        }
    }
}

void receive(Session *_Nonnull s, Call *_Nonnull call)
{
    s->vcb = handle_frame;
    s->user_data = call;
    iterate(s);
}

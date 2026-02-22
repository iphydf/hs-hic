typedef struct Session {
    OpusEncoder *_Nullable encoder;
    uint32_t rate;
    uint8_t channels;
} Session;

static OpusEncoder *_Nullable make_encoder(uint32_t rate, uint8_t channel_count)
{
    int status = 0;
    OpusEncoder *rc = opus_encoder_create((int32_t)rate, 2, 2048, &status);
    if (status != 0) {
        return nullptr;
    }
    return rc;
}

static bool session_prepare(Session *_Nonnull s, uint32_t rate, uint8_t channels)
{
    if (s->encoder != nullptr && s->rate == rate && s->channels == channels) {
        return true;
    }
    OpusEncoder *encoder = make_encoder(rate, channels);
    if (encoder == nullptr) {
        return false;
    }
    if (s->encoder != nullptr) {
        opus_encoder_destroy(s->encoder);
    }
    s->encoder = encoder;
    s->rate = rate;
    s->channels = channels;
    return true;
}

int session_send(Session *_Nonnull s, const int16_t pcm[_Nonnull /*! samples * channels */], uint16_t samples, uint8_t channels, uint32_t rate)
{
    if (rate > 48000 || !session_prepare(s, rate, channels)) {
        return -1;
    }
    if (s->encoder == nullptr || s->channels != channels) {
        return -1;
    }
    uint8_t encoded[1024];
    return opus_encode(s->encoder, pcm, samples, encoded, sizeof(encoded)); // error: argument 2 of opus_encode may have fewer elements than it needs: it's known to have 0, and it may need 131070
}

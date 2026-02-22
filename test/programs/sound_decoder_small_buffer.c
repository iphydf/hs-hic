typedef void sound_cb(const int16_t pcm[_Nonnull /*! samples * channels */], uint32_t samples, uint8_t channels, void *_Nullable user_data);

typedef struct Peer {
    OpusDecoder *_Nullable decoder;
    int decoder_channels;
    uint32_t last_samples;
    sound_cb *_Nullable cb;
    void *_Nullable user_data;
} Peer;

static bool peer_prepare(Peer *_Nonnull peer, int channels)
{
    if (channels == peer->decoder_channels) {
        return peer->decoder != nullptr;
    }
    int rc = 0;
    OpusDecoder *decoder = opus_decoder_create(48000, channels, &rc);
    if (decoder == nullptr) {
        return false;
    }
    if (peer->decoder != nullptr) {
        opus_decoder_destroy(peer->decoder);
    }
    peer->decoder = decoder;
    peer->decoder_channels = channels;
    return true;
}

void peer_receive(Peer *_Nonnull peer, const uint8_t *_Nonnull data, uint16_t length)
{
    if (length == 0) {
        return;
    }
    const int channels = opus_packet_get_nb_channels(data);
    if (channels != 1 && channels != 2) {
        return;
    }
    if (!peer_prepare(peer, channels)) {
        return;
    }
    if (peer->decoder == nullptr) {
        return;
    }
    const int num_samples = opus_decoder_get_nb_samples(peer->decoder, data, length);
    if (num_samples <= 0) {
        return;
    }
    int16_t *out = (int16_t *)malloc(num_samples * sizeof(int16_t));
    if (out == nullptr) {
        return;
    }
    const int samples = opus_decode(peer->decoder, data, length, out, num_samples, 0); // error: argument 4 of opus_decode may have fewer elements than it needs: it's known to have 1, and it may need 11520
    if (samples > 0 && peer->cb != nullptr) {
        peer->cb(out, (uint32_t)samples, (uint8_t)channels, peer->user_data); // error: argument 1 of sound_cb may have fewer elements than it needs: it's known to have 1, and it may need 11520
    }
    free(out);
}

{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Specifications for external library and OS headers that are either not
-- parsed by hic or omit nullability and buffer-length annotations.
module Language.Hic.Refined.Inference.Libraries
    ( libraryDecls
    , callbackLengths
    , inOutLengths
    , fieldLengths
    , fieldAtMost
    , typeSizeAtMost
    , outFieldAtLeast
    , nonNullSets
    , Planes (..)
    , planesIn
    , unionTags
    , objectMakers
    , objectMost
    , soundBuffers
    ) where

import           Data.Bifunctor     (first)
import           Data.Fix           (Fix (..), foldFix)
import           Data.Map.Strict    (Map)
import qualified Data.Map.Strict    as Map
import           Data.Text          (Text)
import qualified Data.Text          as T
import           Language.Cimple    (Lexeme)
import qualified Language.Cimple    as C
import           Language.Cimple.IO (parseText)

-- | C declarations for external library and OS headers that hic doesn't read
-- or that lack nullability annotations. @cmp@ always calls its callbacks, so
-- they are @_Nonnull@.
libraryDecls :: [C.Node (Lexeme Text)]
libraryDecls = map (foldFix (Fix . first (fmap realName))) $ either (error . ("libraryDecls: " <>)) id $ parseText $ T.unlines
    [ "struct cmp_ctx_s {"
    , "    uint8_t error;"
    , "    void *buf;"
    , "    cmp_reader *_Nonnull read;"
    , "    cmp_skipper *_Nonnull skip;"
    , "    cmp_writer *_Nonnull write;"
    , "};"
    , "void cmp_init(cmp_ctx_t *_Nonnull ctx, void *buf, cmp_reader *_Nonnull read, cmp_skipper *_Nonnull skip, cmp_writer *_Nonnull write);"
    -- C standard library (<string.h>, <stdlib.h>, <stdio.h>):
    -- C99/C11 requires valid (non-null) pointers for mem*/str* functions even
    -- when the byte count is 0 (7.24.1p2).
    , "void *_Nonnull memcpy(void *_Nonnull dst, const void *_Nonnull src, size_t n);"
    , "void *_Nonnull memmove(void *_Nonnull dst, const void *_Nonnull src, size_t n);"
    , "void *_Nonnull memset(void *_Nonnull dst, int c, size_t n);"
    , "int memcmp(const void *_Nonnull s1, const void *_Nonnull s2, size_t n);"
    , "void *_Nullable memchr(const void *_Nonnull s, int c, size_t n);"
    , "size_t strlen(const char *_Nonnull s);"
    , "size_t strnlen(const char *_Nonnull s, size_t maxlen);"
    , "char *_Nullable strchr(const char *_Nonnull s, int c);"
    , "char *_Nullable strrchr(const char *_Nonnull s, int c);"
    , "char *_Nullable strstr(const char *_Nonnull haystack, const char *_Nonnull needle);"
    , "char *_Nullable strpbrk(const char *_Nonnull s, const char *_Nonnull accept);"
    , "size_t strspn(const char *_Nonnull s, const char *_Nonnull accept);"
    , "size_t strcspn(const char *_Nonnull s, const char *_Nonnull reject);"
    , "int strcmp(const char *_Nonnull s1, const char *_Nonnull s2);"
    , "int strncmp(const char *_Nonnull s1, const char *_Nonnull s2, size_t n);"
    , "char *_Nonnull strcpy(char *_Nonnull dst, const char *_Nonnull src);"
    , "char *_Nonnull strncpy(char *_Nonnull dst, const char *_Nonnull src, size_t n);"
    , "char *_Nonnull strcat(char *_Nonnull dst, const char *_Nonnull src);"
    , "char *_Nonnull strncat(char *_Nonnull dst, const char *_Nonnull src, size_t n);"
    , "char *_Nullable strdup(const char *_Nonnull s);"
    , "typedef int qsort_cmp_cb(const void *a, const void *b);"
    , "void qsort(void *_Nonnull base, size_t nmemb, size_t size, qsort_cmp_cb *_Nonnull compar);"
    , "void *_Nullable bsearch(const void *_Nonnull key, const void *_Nonnull base, size_t nmemb, size_t size, qsort_cmp_cb *_Nonnull compar);"
    , "int atoi(const char *_Nonnull nptr);"
    , "long atol(const char *_Nonnull nptr);"
    , "long strtol(const char *_Nonnull nptr, char *_Nullable *_Nullable endptr, int base);"
    , "unsigned long strtoul(const char *_Nonnull nptr, char *_Nullable *_Nullable endptr, int base);"
    , "long long strtoll(const char *_Nonnull nptr, char *_Nullable *_Nullable endptr, int base);"
    , "unsigned long long strtoull(const char *_Nonnull nptr, char *_Nullable *_Nullable endptr, int base);"
    , "double strtod(const char *_Nonnull nptr, char *_Nullable *_Nullable endptr);"
    , "char *_Nullable getenv(const char *_Nonnull name);"
    , "void *_Nullable malloc(size_t size);"
    , "void *_Nullable calloc(size_t nmemb, size_t size);"
    , "void *_Nullable realloc(void *_Nullable ptr, size_t size);"
    , "void free(void *_Nullable ptr);"
    -- <stdio.h>: snprintf/vsnprintf allow dst == nullptr when n == 0 (C99 7.19.6.5p2),
    -- so dst nullability is enforced via paired length in Env.builtinFunctions.
    , "int snprintf(char *_Nullable s, size_t n, const char *_Nonnull format, ...);"
    , "int vsnprintf(char *_Nullable s, size_t n, const char *_Nonnull format, va_list ap);"
    , "int sprintf(char *_Nonnull s, const char *_Nonnull format, ...);"
    , "int printf(const char *_Nonnull format, ...);"
    , "int fprintf(void *_Nonnull stream, const char *_Nonnull format, ...);"
    , "int sscanf(const char *_Nonnull s, const char *_Nonnull format, ...);"
    , "int puts(const char *_Nonnull s);"
    , "int fputs(const char *_Nonnull s, void *_Nonnull stream);"
    , "void *_Nullable fopen(const char *_Nonnull pathname, const char *_Nonnull mode);"
    , "int fclose(void *_Nonnull stream);"
    , "size_t fread(void *_Nullable ptr, size_t size, size_t nmemb, void *_Nonnull stream);"
    , "size_t fwrite(const void *_Nullable ptr, size_t size, size_t nmemb, void *_Nonnull stream);"
    , "int fseek(void *_Nonnull stream, long offset, int whence);"
    , "long ftell(void *_Nonnull stream);"
    , "int feof(void *_Nonnull stream);"
    , "int ferror(void *_Nonnull stream);"
    -- POSIX: an IPv6 address is 16 bytes (also used for multicast group
    -- membership in @ipv6_mreq@).
    , "struct in6_addr {"
    , "    uint8_t s6_addr[16];"
    , "};"
    , "struct ipv6_mreq {"
    , "    struct in6_addr ipv6mr_multiaddr;"
    , "    unsigned int ipv6mr_interface;"
    , "};"
    -- POSIX: storage large enough for any socket address family (128 bytes on
    -- Linux, macOS, and Windows).
    , "struct sockaddr_storage {"
    , "    uint16_t ss_family;"
    , "    char ss_data[126];"
    , "};"
    -- POSIX: address returned by @getaddrinfo@. Headers declare @ai_addr@ as
    -- @struct sockaddr *@, but @ai_addrlen@ is a byte count covering all
    -- address families, and POSIX guarantees every returned entry has a
    -- non-null @ai_addr@, so it is typed as @uint8_t *_Nonnull@ here.
    , "struct addrinfo {"
    , "    int ai_flags;"
    , "    int ai_family;"
    , "    int ai_socktype;"
    , "    int ai_protocol;"
    , "    uint32_t ai_addrlen;"
    , "    uint8_t *_Nonnull ai_addr;"
    , "    char *ai_canonname;"
    , "    struct addrinfo *ai_next;"
    , "};"
    -- POSIX socket address (16 bytes) and network interface request structs
    -- (@ifreq@ is 32 to 40 bytes depending on platform). Union members use the
    -- names referenced by platform macros.
    , "struct sockaddr {"
    , "    uint16_t sa_family;"
    , "    char sa_data[14];"
    , "};"
    , "struct Ifreq_Map {"
    , "    size_t mem_start;"
    , "    size_t mem_end;"
    , "    uint16_t base_addr;"
    , "    uint8_t irq;"
    , "    uint8_t dma;"
    , "    uint8_t port;"
    , "};"
    , "union Ifreq_Data {"
    , "    struct sockaddr ifru_addr;"
    , "    struct Ifreq_Map ifru_map;"
    , "    char *ifru_data;"
    , "};"
    , "struct ifreq {"
    , "    char ifr_name[16];"
    , "    union Ifreq_Data ifr_ifru;"
    , "};"
    , "struct ifconf {"
    , "    int ifc_len;"
    , "    struct ifreq *ifc_req;"
    , "};"
    -- Windows (@iphlpapi.h@): adapter addresses are inline 16-byte strings.
    -- Because cimple parses @IP_ADAPTER_INFO@ as a built-in type name, the
    -- struct is declared as @Win_Ip_Adapter_Info@ and renamed by
    -- 'realName'.
    , "typedef struct Win_Ip_Address_String {"
    , "    char String[16];"
    , "} Win_Ip_Address_String;"
    , "typedef struct Win_Ip_Addr_String {"
    , "    struct Win_Ip_Addr_String *Next;"
    , "    Win_Ip_Address_String IpAddress;"
    , "    Win_Ip_Address_String IpMask;"
    , "    uint32_t context;"
    , "} Win_Ip_Addr_String;"
    , "typedef struct Win_Ip_Adapter_Info {"
    , "    struct Win_Ip_Adapter_Info *Next;"
    , "    uint32_t combo_index;"
    , "    char adapter_name[260];"
    , "    char description[132];"
    , "    uint32_t address_length;"
    , "    uint8_t address[8];"
    , "    uint32_t index;"
    , "    uint32_t type;"
    , "    uint32_t dhcp_enabled;"
    , "    Win_Ip_Addr_String *current_ip_address;"
    , "    Win_Ip_Addr_String IpAddressList;"
    , "    Win_Ip_Addr_String gateway_list;"
    , "    Win_Ip_Addr_String dhcp_server;"
    , "    int have_wins;"
    , "    Win_Ip_Addr_String primary_wins_server;"
    , "    Win_Ip_Addr_String secondary_wins_server;"
    , "    int64_t lease_obtained;"
    , "    int64_t lease_expires;"
    , "} Win_Ip_Adapter_Info;"
    , "typedef union Win_Large_Integer {"
    , "    int64_t QuadPart;"
    , "} Win_Large_Integer;"
    -- libvpx: the VP8 codec is always built in. A picture has a fourth plane
    -- for alpha, which is null in the formats that VP8 uses, so we don't
    -- declare it. We also leave out the numbers in a packet with the PSNR.
    , "const vpx_codec_iface_t *_Nonnull vpx_codec_vp8_dx(void);"
    , "const vpx_codec_iface_t *_Nonnull vpx_codec_vp8_cx(void);"
    , "const char *_Nonnull vpx_codec_err_to_string(vpx_codec_err_t err);"
    , "typedef enum Vpx_Plane {"
    , "    VPX_PLANE_Y = 0,"
    , "    VPX_PLANE_U = 1,"
    , "    VPX_PLANE_V = 2,"
    , "} Vpx_Plane;"
    , "typedef struct Vpx_Image {"
    , "    uint32_t d_w;"
    , "    uint32_t d_h;"
    , "    uint8_t *_Nonnull planes[3];"
    , "    int stride[3];"
    , "} Vpx_Image;"
    , "Vpx_Image *_Nullable vpx_img_alloc(Vpx_Image *_Nullable img, vpx_img_fmt_t fmt, uint32_t d_w, uint32_t d_h, uint32_t align);"
    , "void vpx_img_free(Vpx_Image *_Nullable img);"
    , "vpx_codec_err_t vpx_codec_encode(vpx_codec_ctx_t *_Nonnull ctx, const Vpx_Image *_Nullable img, vpx_codec_pts_t pts, unsigned long duration, vpx_enc_frame_flags_t flags, vpx_enc_deadline_t deadline);"
    , "vpx_codec_err_t vpx_codec_decode(vpx_codec_ctx_t *_Nonnull ctx, const uint8_t *_Nullable data, unsigned int data_sz, void *_Nullable user_priv, long deadline);"
    , "Vpx_Image *_Nullable vpx_codec_get_frame(vpx_codec_ctx_t *_Nonnull ctx, vpx_codec_iter_t *_Nonnull iter);"
    , "struct Vpx_Frame {"
    , "    void *_Nullable buf;"
    , "    size_t sz;"
    , "    uint32_t flags;"
    , "};"
    , "struct Vpx_Fixed_Buf {"
    , "    void *_Nullable buf;"
    , "    size_t sz;"
    , "};"
    , "struct Vpx_Psnr {"
    , "    int spatial_layer_id;"
    , "};"
    , "typedef enum Vpx_Packet_Kind {"
    , "    VPX_CODEC_CX_FRAME_PKT = 0,"
    , "    VPX_CODEC_STATS_PKT = 1,"
    , "    VPX_CODEC_FPMB_STATS_PKT = 2,"
    , "    VPX_CODEC_PSNR_PKT = 3,"
    , "} Vpx_Packet_Kind;"
    , "union Vpx_Packet_Data {"
    , "    struct Vpx_Frame frame;"
    , "    struct Vpx_Fixed_Buf twopass_stats;"
    , "    struct Vpx_Fixed_Buf firstpass_mb_stats;"
    , "    struct Vpx_Psnr psnr;"
    , "};"
    , "typedef struct Vpx_Packet {"
    , "    Vpx_Packet_Kind kind;"
    , "    union Vpx_Packet_Data data;"
    , "} Vpx_Packet;"
    , "const Vpx_Packet *_Nullable vpx_codec_get_cx_data(vpx_codec_ctx_t *_Nonnull ctx, vpx_codec_iter_t *_Nonnull iter);"
    -- libopus:
    , "OpusDecoder *_Nullable opus_decoder_create(int32_t fs, int channels, int *_Nullable error);"
    , "OpusEncoder *_Nullable opus_encoder_create(int32_t fs, int channels, int application, int *_Nullable error);"
    , "const char *_Nonnull opus_strerror(int error);"
    , "int opus_packet_get_nb_channels(const uint8_t *_Nonnull data);"
    , "int opus_decoder_get_nb_samples(const OpusDecoder *_Nonnull dec, const uint8_t *_Nonnull packet, int32_t len);"
    , "int opus_decode(OpusDecoder *_Nonnull st, const uint8_t *_Nullable data, int32_t len, int16_t *_Nonnull pcm, int frame_size, int decode_fec);"
    , "int32_t opus_encode(OpusEncoder *_Nonnull st, const int16_t *_Nonnull pcm, int frame_size, uint8_t *_Nonnull data, int32_t max_data_bytes);"
    ]

-- | Maps placeholder struct names used in 'libraryDecls' back to the real
-- Windows and libvpx type names that cimple parses as built-in types.
realName :: Text -> Text
realName = \case
    "Win_Ip_Adapter_Info" -> "IP_ADAPTER_INFO"
    "Win_Large_Integer"   -> "LARGE_INTEGER"
    "Vpx_Image"           -> "vpx_image_t"
    "Vpx_Packet"          -> "vpx_codec_cx_pkt_t"
    t                     -> t

-- | Maps callback typedef names to @(bufferParamIndex, lengthParamIndex)@
-- pairs (0-based). The @cmp@ reader and writer callbacks receive buffers of
-- the byte length passed in their length parameter.
callbackLengths :: Map Text [(Int, Int)]
callbackLengths = Map.fromList
    [ ("cmp_reader", [(1, 2)])
    , ("cmp_writer", [(1, 2)])
    ]

-- | External struct @(bufferField, lengthField)@ pairs that automatic pairing
-- misses (e.g. @ai_addr@/@ai_addrlen@ in @getaddrinfo@ and @Vpx_Frame@).
fieldLengths :: Map Text [(Text, Text)]
fieldLengths = Map.fromList
    [ ("addrinfo", [("ai_addr", "ai_addrlen")])
    , ("Vpx_Frame", [("buf", "sz")])
    , ("Vpx_Fixed_Buf", [("buf", "sz")])
    ]

-- | Constant upper bounds on integer fields in OS structs. POSIX guarantees
-- that @sockaddr_storage@ (128 bytes) fits any socket address, bounding
-- @addrinfo.ai_addrlen@.
fieldAtMost :: Map (Text, Text) Integer
fieldAtMost = Map.fromList
    [ (("addrinfo", "ai_addrlen"), 128)
    ]

-- | Maps OS struct names to their in/out length field (supplied with the input
-- buffer capacity and updated on return with the bytes written), which a call
-- leaves in @[0, oldValue]@.
inOutLengths :: Map Text Text
inOutLengths = Map.fromList
    [ ("ifconf", "ifc_len")
    ]

-- | Upper bounds on @sizeof@ for opaque OS types with platform-dependent sizes.
-- POSIX guarantees @sockaddr_storage@ (128 bytes) holds every socket address
-- family.
typeSizeAtMost :: Map Text Integer
typeSizeAtMost = Map.fromList
    [ ("sockaddr_in", 128)
    , ("sockaddr_in6", 128)
    ]

-- | Lower bounds written to struct fields of out-parameters by undeclared OS
-- functions, as @(paramIndex, fieldName, lowerBound)@. On Windows XP and later,
-- @QueryPerformanceFrequency@ always succeeds and writes a strictly positive
-- frequency (counts per second) to @lpFrequency->QuadPart@.
outFieldAtLeast :: Map Text [(Int, Text, Integer)]
outFieldAtLeast = Map.fromList
    [ ("QueryPerformanceFrequency", [(0, "QuadPart", 1)])
    ]

-- | Library functions that store an argument in a struct field if the result
-- isn't null: @(structIndex, fieldName, numberIndex)@.
nonNullSets :: Map Text [(Int, Text, Int)]
nonNullSets = Map.fromList
    [ ("vpx_img_alloc", [(0, "d_w", 2), (0, "d_h", 3)])
    ]

-- | The names of the fields in the struct of a picture with several planes.
data Planes = Planes
    { plBuffers :: Text
      -- ^ The array of plane buffers. The size is the stride times the number of
      -- rows.
    , plStrides :: Text
      -- ^ The array of strides. A stride is at least the width of the plane.
    , plWidth   :: Text
    , plHeight  :: Text
    , plParts   :: [Integer]
      -- ^ The divisors for the width and height of the planes. We round up.
    , plMost    :: Integer
      -- ^ The greatest width and height.
    }

-- | The structs of pictures. libvpx only has I420 pictures for VP8, with 14 bits
-- for the width and height. Our own ones have a @uint16_t@ for each.
planesIn :: Map Text Planes
planesIn = Map.fromList
    [ ("vpx_image_t", Planes "planes" "stride" "d_w" "d_h" [1, 2, 2] 65535)
    ]

-- | The members of unions in library structs, by the struct and the value of the
-- tag next to the union.
unionTags :: Map (Text, Integer) Text
unionTags = Map.fromList
    [ (("vpx_codec_cx_pkt_t", 0), "frame")
    , (("vpx_codec_cx_pkt_t", 1), "twopass_stats")
    , (("vpx_codec_cx_pkt_t", 2), "firstpass_mb_stats")
    , (("vpx_codec_cx_pkt_t", 3), "psnr")
    ]

-- | Maps functions that make an object for a number of channels to the parameter
-- with that number.
objectMakers :: Map Text Int
objectMakers = Map.fromList [("opus_decoder_create", 1), ("opus_encoder_create", 1)]

-- | The greatest number that an object can be made for. With more channels, Opus
-- returns null.
objectMost :: Integer
objectMost = 2

-- | The functions with a buffer for a number of samples in all channels of the
-- object: the parameters with the object, the buffer, and the number of samples.
soundBuffers :: Map Text (Int, Int, Int)
soundBuffers = Map.fromList [("opus_decode", (0, 3, 4)), ("opus_encode", (0, 1, 2))]

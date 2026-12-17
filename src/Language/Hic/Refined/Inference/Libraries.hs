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

-- | Synthetic C declarations supplementing external library and OS headers
-- that hic does not read or that lack nullability annotations. In particular,
-- @cmp@ unconditionally invokes its callbacks, so they are @_Nonnull@.
libraryDecls :: [C.Node (Lexeme Text)]
libraryDecls = map (foldFix (Fix . first (fmap windowsName))) $ either (error . ("libraryDecls: " <>)) id $ parseText $ T.unlines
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
    -- 'windowsName'.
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
    ]

-- | Maps placeholder struct names used in 'libraryDecls' back to the real
-- Windows type names that cimple parses as built-in types.
windowsName :: Text -> Text
windowsName = \case
    "Win_Ip_Adapter_Info" -> "IP_ADAPTER_INFO"
    "Win_Large_Integer"   -> "LARGE_INTEGER"
    t                     -> t

-- | Maps callback typedef names to @(bufferParamIndex, lengthParamIndex)@
-- pairs (0-based). The @cmp@ reader and writer callbacks receive buffers of
-- the byte length passed in their length parameter.
callbackLengths :: Map Text [(Int, Int)]
callbackLengths = Map.fromList
    [ ("cmp_reader", [(1, 2)])
    , ("cmp_writer", [(1, 2)])
    ]

-- | Map OS struct names to @(bufferField, lengthField)@ pairs that miss
-- automatic pairing heuristics (e.g. @ai_addr@/@ai_addrlen@ in @getaddrinfo@).
fieldLengths :: Map Text [(Text, Text)]
fieldLengths = Map.fromList
    [ ("addrinfo", [("ai_addr", "ai_addrlen")])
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

-- | Upper bounds on @sizeof@ for opaque OS types whose exact size varies by
-- platform. POSIX guarantees @sockaddr_storage@ (128 bytes) holds every socket
-- address family.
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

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
    -- address families, so it is typed as @uint8_t *@ here.
    , "struct addrinfo {"
    , "    int ai_flags;"
    , "    int ai_family;"
    , "    int ai_socktype;"
    , "    int ai_protocol;"
    , "    uint32_t ai_addrlen;"
    , "    uint8_t *ai_addr;"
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
    ]

-- | Maps placeholder struct names used in 'libraryDecls' back to the real
-- Windows type names that cimple parses as built-in types.
windowsName :: Text -> Text
windowsName = \case
    "Win_Ip_Adapter_Info" -> "IP_ADAPTER_INFO"
    t                     -> t

-- | Maps callback typedef names to @(bufferParamIndex, lengthParamIndex)@
-- pairs (0-based). The @cmp@ reader and writer callbacks receive buffers of
-- the byte length passed in their length parameter.
callbackLengths :: Map Text [(Int, Int)]
callbackLengths = Map.fromList
    [ ("cmp_reader", [(1, 2)])
    , ("cmp_writer", [(1, 2)])
    ]

-- | Maps OS struct names to @(bufferField, lengthField)@ pairs whose names do
-- not match hic's automatic pairing heuristics (e.g. @getaddrinfo@'s
-- @ai_addr@/@ai_addrlen@).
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

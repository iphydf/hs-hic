{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}

-- | Facts about the libraries the program uses that their headers don't
-- state.
module Language.Hic.Refined.Inference.Libraries
    ( libraryDecls
    , callbackLengths
    , inOutLengths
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

-- | Declarations as the library headers would have them with nullability
-- annotations. They fill in anything the headers leave unspecified. cmp
-- calls the callbacks it's given, so they can't be null. The operating
-- system's structs are as its headers declare them, which hic doesn't read.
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
    -- POSIX: an IPv6 address is 16 bytes, also where it's a multicast
    -- group to join.
    , "struct in6_addr {"
    , "    uint8_t s6_addr[16];"
    , "};"
    , "struct ipv6_mreq {"
    , "    struct in6_addr ipv6mr_multiaddr;"
    , "    unsigned int ipv6mr_interface;"
    , "};"
    -- An address, and the request for an interface. The code names fields
    -- of the union by macros, so the fields here have those names. The
    -- address is 16 bytes, and the request is 32 to 40 bytes, by platform.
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
    -- Windows (iphlpapi.h): an adapter's addresses are strings of 16
    -- characters in the struct. The struct's name is a type to cimple, so
    -- it's declared under another ('windowsName').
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

-- | The names cimple reads as types of their own, which a declaration
-- above can't give: what they're declared as instead.
windowsName :: Text -> Text
windowsName = \case
    "Win_Ip_Adapter_Info" -> "IP_ADAPTER_INFO"
    t                     -> t

-- | For callback types, which buffer parameter (by position) has as many
-- bytes as which other parameter says. The reader and writer of cmp get
-- buffers of the length they're told.
callbackLengths :: Map Text [(Int, Int)]
callbackLengths = Map.fromList
    [ ("cmp_reader", [(1, 2)])
    , ("cmp_writer", [(1, 2)])
    ]

-- | The fields of the operating system's structs that say how much room
-- there is going in and how much of it was used coming out: a call never
-- makes one more than it was, or less than 0.
inOutLengths :: Map Text Text
inOutLengths = Map.fromList
    [ ("ifconf", "ifc_len")
    ]

{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE StrictData        #-}
-- | Trusted specifications for OS, C standard library, libsodium, and libopus
-- interfaces used by toxcore (including platform-layer casts that C types
-- alone cannot justify, mutability/lifetime behaviour, and return-value
-- bounds). Because these rules are trusted rather than verified, this module
-- keeps them minimal and never includes toxcore's own types.
module Language.Hic.Refined.Inference.Platform
    ( sameObject
    , isHandle
    , isStringPointer
    , readOnlyStrings
    , checkPlatformUse
    , checkUnsupported
    , storesNothing
    , bytesWrittenThrough
    , fillsStructs
    , copiesBytes
    , sizedByProduct
    , keepsNothing
    , returnsZeros
    , writesOnlyZeros
    , onlyReleases
    , neverReturns
    , returnsAtMost
    , returnsBelow
    , returnsUpTo
    , findsCharacter
    ) where

import           Data.Fix                 (Fix (..))
import           Data.Foldable            (toList)
import           Data.List                (isPrefixOf, nubBy)
import           Data.Map.Strict          (Map)
import qualified Data.Map.Strict          as Map
import qualified Data.Set                 as Set
import           Data.Text                (Text)
import qualified Data.Text                as T
import           Language.Cimple          (Lexeme (..), NodeF (..))
import qualified Language.Cimple          as C
import           Language.Hic.Core.Errors (Context (..), ErrorInfo (..),
                                           TypeError (..))

-- | Returns 'True' if pointers between the two types may be cast to each
-- other. Allows POSIX socket address types (@sockaddr@, @sockaddr_storage@,
-- @sockaddr_in@, @sockaddr_in6@): @sockaddr_storage@ has sufficient size and
-- alignment for every variant, and each starts with the address family tag.
sameObject :: Text -> Text -> Bool
sameObject a b = Set.member a addresses && Set.member b addresses
  where
    addresses = Set.fromList ["sockaddr", "sockaddr_storage", "sockaddr_in", "sockaddr_in6"]

-- | Returns 'True' for Windows @HANDLE@. On Windows, @SOCKET@ is a @UINT_PTR@
-- that AFD polling accepts cast to a @HANDLE@.
isHandle :: Text -> Bool
isHandle = (== "HANDLE")

-- | Returns 'True' for a mutable Windows string pointer type (@LPSTR@).
isStringPointer :: Text -> Bool
isStringPointer = (== "LPSTR")

-- | Windows functions that take an 'isStringPointer' parameter (0-based) but
-- only read from it, allowing a @const@ string to be passed.
readOnlyStrings :: Map Text [Int]
readOnlyStrings = Map.fromList [("WSAStringToAddressA", [0])]

-- | Report uses of OS-specific structs, types, or functions outside the
-- platform layer (files named @os_*@).
checkPlatformUse :: [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkPlatformUse files =
    [ ErrorInfo (Just l) [InFile path] (PlatformOutsideItsLayer what) []
    | (path, nodes) <- files
    , not ("os_" `isPrefixOf` reverse (takeWhile (/= '/') (reverse path)))
    , (l, what) <- nubBy sameLine (concatMap uses nodes)
    ]
  where
    sameLine (L (C.AlexPn _ a _) _ x, w) (L (C.AlexPn _ b _) _ y, v) = a == b && w == v && x == y
    uses (Fix node) = here node ++ concatMap uses (toList node)
    here = \case
        TyStruct l@(L _ _ t) | Set.member t structs   -> [(l, "struct " <> t)]
        TyStd l@(L _ _ t) | Set.member t names        -> [(l, t)]
        TyUserDefined l@(L _ _ t) | Set.member t names -> [(l, t)]
        FunctionCall (Fix (VarExpr l@(L _ _ f))) _ | Set.member f functions -> [(l, f)]
        _ -> []
    structs = Set.fromList
        [ "sockaddr", "sockaddr_storage", "sockaddr_in", "sockaddr_in6", "in_addr", "in6_addr"
        , "addrinfo", "ifreq", "ifconf", "ifaddrs", "epoll_event", "pollfd" ]
    names = Set.fromList
        [ "socklen_t", "sa_family_t", "in_addr_t", "in_port_t", "nfds_t"
        , "SOCKET", "HANDLE", "DWORD", "LPDWORD", "WORD", "BYTE", "INT", "LPINT", "u_long"
        , "LPSTR", "LPCSTR", "LPSOCKADDR", "IP_ADAPTER_INFO", "WSADATA" ]
    functions = Set.fromList
        [ "socket", "bind", "listen", "accept", "connect", "send", "sendto", "recv", "recvfrom"
        , "setsockopt", "getsockopt", "getaddrinfo", "freeaddrinfo", "inet_pton", "inet_ntop"
        , "ioctl", "ioctlsocket", "fcntl", "poll", "select", "getifaddrs", "freeifaddrs"
        , "epoll_create", "epoll_create1", "epoll_ctl", "epoll_wait"
        , "closesocket", "GetAdaptersInfo", "DeviceIoControl", "WSAStartup", "WSACleanup"
        , "WSAGetLastError", "WSAPoll", "WSAAddressToStringA", "WSAStringToAddressA" ]

-- | Report calls of C library functions that write or read a buffer in a way
-- that we don't check. The program should use one with a length in bytes.
checkUnsupported :: [(FilePath, [C.Node (Lexeme Text)])] -> [ErrorInfo p]
checkUnsupported files =
    [ ErrorInfo (Just l) [InFile path] (CustomError (f <> " isn't supported: the size of its buffer isn't checked")) []
    | (path, nodes) <- files
    , Fix (FunctionCall (Fix (VarExpr l@(L _ _ f))) _) <- concatMap below nodes
    , f `elem` ["strcpy", "strncpy", "strcat", "strncat", "sprintf", "vsprintf", "gets", "fread", "fwrite", "bsearch"]
    , Set.notMember f defined
    ]
  where
    below n@(Fix node) = n : concatMap below (toList node)
    defined = Set.fromList [ f | (_, nodes) <- files, Fix (FunctionDefn _ (Fix (FunctionPrototype _ (L _ _ f) _)) _) <- concatMap below nodes ]

-- | Returns 'True' for C library memory functions and libsodium functions that
-- do not retain any pointer argument past the call.
keepsNothing :: Text -> Bool
keepsNothing f = f `elem` ["memcpy", "memmove", "memset", "memcmp"]
    || any (`T.isPrefixOf` f) ["crypto_", "randombytes_", "sodium_"]

-- | Returns 'True' for C library allocators that return zero-initialised
-- memory (@calloc@).
returnsZeros :: Text -> Bool
returnsZeros = (== "calloc")

-- | Returns 'True' for C library memory allocation and deallocation functions
-- (@malloc@, @calloc@, @realloc@, @free@), which do not mutate program-owned
-- state.
storesNothing :: Text -> Bool
storesNothing = (`Set.member` Set.fromList ["malloc", "calloc", "realloc", "free"])

-- | 0-based parameter indices through which known C library, libsodium, and
-- POSIX functions write raw bytes (leaving the pointed-to memory arbitrary
-- afterwards). Returns @Just []@ for known functions that do not overwrite live
-- memory (including @free@/@sodium_free@), and 'Nothing' for unrecognised
-- functions.
bytesWrittenThrough :: Text -> Maybe [Int]
bytesWrittenThrough = (`Map.lookup` Map.fromList
    [ ("memcpy", [0]), ("memmove", [0]), ("memset", [0])
    , ("memcmp", []), ("strlen", []), ("strnlen", []), ("strcmp", []), ("strncmp", [])
    , ("strchr", []), ("strrchr", []), ("strstr", [])
    , ("va_start", [0]), ("va_end", [0]), ("va_copy", [0])
    , ("malloc", []), ("calloc", []), ("realloc", []), ("free", [])
    , ("sodium_malloc", []), ("sodium_free", []), ("sodium_init", []), ("sodium_memzero", [0])
    , ("randombytes_uniform", []), ("crypto_verify_64", [])
    , ("crypto_auth", [0]), ("crypto_auth_verify", [])
    , ("crypto_box_beforenm", [0]), ("crypto_box_easy_afternm", [0]), ("crypto_box_open_easy_afternm", [0])
    , ("crypto_hash_sha256", [0]), ("crypto_hash_sha512", [0]), ("crypto_pwhash_scryptsalsa208sha256", [0])
    , ("crypto_scalarmult_curve25519_base", [0])
    , ("crypto_sign_detached", [0, 1]), ("crypto_sign_verify_detached", []), ("crypto_sign_seed_keypair", [0, 1])
    , ("crypto_sign_ed25519_pk_to_curve25519", [0]), ("crypto_sign_ed25519_sk_to_curve25519", [0])
    , ("snprintf", [0]), ("vsnprintf", [0]), ("strerror_r", [1])
    , ("time", [0]), ("clock_gettime", [1])
    , ("inet_pton", [2]), ("inet_ntop", [2]), ("setsockopt", []), ("getsockopt", [3, 4]) ])

-- | Check for a function that only makes or frees structs of its own type.
-- Their fields belong together, as in the header (@fieldLengths@ in "Language.Hic.Refined.Inference.Libraries").
fillsStructs :: Text -> Bool
fillsStructs = (`Set.member` Set.fromList ["getaddrinfo", "freeaddrinfo"])

-- | Get the buffer of a C library function if the size is the product of two
-- other parameters: @(buffer, count, elementSize)@ (0-based).
sizedByProduct :: Text -> Maybe (Int, Int, Int)
sizedByProduct = (`Map.lookup` Map.fromList [("qsort", (0, 1, 2))])

-- | Returns @Just (dstIndex, srcIndex)@ (0-based) for C library byte-copying
-- functions (@memcpy@, @memmove@).
copiesBytes :: Text -> Maybe (Int, Int)
copiesBytes = (`Map.lookup` Map.fromList [("memcpy", (0, 1)), ("memmove", (0, 1))])

-- | Upper bounds on the return value of OS socket-polling/I/O functions,
-- @opus_encode@ and @opus_decode@ (when non-negative; negative values indicate
-- failure). Each entry @(paramIndex, offset)@ states that the return value is
-- at most @arg[paramIndex] + offset@ (e.g. max events/sockets, send length, or output
-- buffer capacity).
returnsAtMost :: Text -> Map Int Integer
returnsAtMost f = Map.findWithDefault Map.empty f $ Map.fromList
    [ ("epoll_wait", Map.singleton 2 0), ("poll", Map.singleton 1 0), ("WSAPoll", Map.singleton 1 0)
    , ("send", Map.singleton 2 0), ("sendto", Map.singleton 2 0), ("recv", Map.singleton 2 0), ("recvfrom", Map.singleton 2 0)
    , ("opus_encode", Map.singleton 4 0), ("opus_decode", Map.singleton 4 0) ]

-- | Constant upper bound on the non-negative return value of known library
-- functions (negative values indicate failure). An Opus packet holds at most
-- 120 ms of audio, or 5760 samples at the maximum 48 kHz decoder rate
-- (@opus_decoder_get_nb_samples@).
returnsUpTo :: Text -> Maybe Integer
returnsUpTo = (`Map.lookup` Map.fromList [("opus_decoder_get_nb_samples", 5760)])

-- | 0-based parameter index giving a strict upper bound on the return value
-- when that argument is at least 1, or @0@ when it is @0@
-- (@randombytes_uniform@).
returnsBelow :: Text -> Maybe Int
returnsBelow = (`Map.lookup` Map.fromList [("randombytes_uniform", 0)])

-- | Returns the 0-based index of the searched character parameter for C
-- string-search functions (@strchr@, @strrchr@). Any non-@nullptr@ return
-- value points to that character within the string, before the NUL terminator
-- unless the searched character is itself NUL.
findsCharacter :: Text -> Maybe Int
findsCharacter = (`Map.lookup` Map.fromList [("strchr", 1), ("strrchr", 1)])

-- | Returns 'True' for C library functions that terminate the process and
-- never return (@abort@, @exit@).
neverReturns :: Text -> Bool
neverReturns = (`elem` ["abort", "exit"])

-- | Returns 'True' if a C library or libsodium function only releases the
-- pointer at the given 0-based parameter index without reading or writing its
-- contents (@free@, @sodium_free@).
onlyReleases :: Text -> Int -> Bool
onlyReleases f k = k == 0 && f `elem` ["free", "sodium_free"]

-- | Return 'True' if a call zeroes memory (@sodium_memzero@ or @memset@ with
-- byte @0@).
writesOnlyZeros :: Text -> [C.Node (Lexeme Text)] -> Bool
writesOnlyZeros "sodium_memzero" _                                     = True
writesOnlyZeros "memset" (_ : Fix (LiteralExpr C.Int (L _ _ "0")) : _) = True
writesOnlyZeros _ _                                                    = False

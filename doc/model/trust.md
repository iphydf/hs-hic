# What the Checks Trust

Our refined checks (type and cast inference, buffer sizes, integer checks, nullability, effects, lifetimes, unions, callback object types, platform isolation, and macro desugaring) prove safety where they can and report everything else. They still rely on assumptions about unseen code, external callers, platform ABIs, and limits of the analyses. We record every assumption here so we can audit them.

## Code Hic does not see

### Undeclared and body-less functions (`Effects`)

If a function is neither defined nor declared in the analysed files, we assume it writes only through its pointer arguments and invokes any function-pointer arguments. If a function is declared in analysed headers without a visible body (`smUnseen`), we assume it can mutate arbitrary state (`Anything`). The only exception is `Platform.storesNothing` (`malloc`, `calloc`, `realloc`, `free`), which we check first.

### `Platform` effect and behaviour tables

We hardcode summaries for common libc, libsodium, POSIX, socket, and codec functions in `Refined/Inference/Platform.hs`:

- `bytesWrittenThrough` lists the 0-based pointer parameter indices written by known libc, libsodium, POSIX, socket, time, and variadic (`va_*`) functions (with `[]` for read-only, allocation, and free functions).
- `keepsNothing` trusts `memcpy`, `memmove`, `memset`, `memcmp`, and any function prefixed with `crypto_`, `randombytes_`, or `sodium_` not to retain a pointer argument past the call.
- `returnsZeros` (`calloc`), `copiesBytes` (`memcpy`, `memmove`), `fillsStructs` (`getaddrinfo`, `freeaddrinfo`), `onlyReleases` (`free`, `sodium_free` arg 0), `neverReturns` (`abort`, `exit`), and `writesOnlyZeros` (`sodium_memzero`, `memset` with byte `0`) record fixed behaviours. We also hardcode `"crypto_memzero"` in `BufferSize/Env.hs`, `Linked.hs`, and `Lifetimes/Walk.hs`. We treat `memcpy` and `memmove` as whole-struct-preserving when the byte count contains a `sizeof(T)` factor.
- `returnsBelow` bounds `randombytes_uniform(n)` strictly below `n` when `n >= 1` (and to `0` when `n == 0`).
- `returnsAtMost` bounds the non-negative return value by an argument for `epoll_wait`, `poll`, `WSAPoll`, `send`, `sendto`, `recv`, `recvfrom`, `opus_encode`, and `opus_decode`. We assume undeclared functions in `returnsAtMost` and `returnsUpTo` return `int`.
- `returnsUpTo` bounds `opus_decoder_get_nb_samples` to at most 5760 samples (120 ms at 48 kHz).
- `findsCharacter` assumes a non-null return from `strchr` or `strrchr` points into a NUL-terminated string with at least 2 bytes left (for a non-NUL character) or 1 byte.

### Allocators, reallocators, and frees

We treat `Env.builtinFreshAllocs` (`malloc`, `calloc`, `HeapAlloc`), `Env.builtinReallocs` (`realloc`, `reallocarray`, `memory_realloc_cb`), and their transitive wrappers (`reallocsOf`) as allocators and reallocators. We also assume any other declaration annotated with `GNU_ALLOC_SIZE` returns fresh memory (`envFreshAllocs`), whether or not its body is visible.

`Lifetimes/Types.builtinCreates` trusts `opus_decoder_create` and `opus_encoder_create` to return fresh memory (or null) and retain no arguments. `Lifetimes/Types.builtinFrees` treats `free`, `sodium_free`, `opus_encoder_destroy`, `opus_decoder_destroy`, `realloc`, `reallocarray`, `memory_dealloc_cb` (param 1), and `memory_realloc_cb` (param 1) as freeing their target.

If `realloc` returns null, we assume the old memory is still live. With size 0, glibc frees it, and we do not check that the size is non-zero.

### `Libraries.libraryDecls` and external contracts

`Refined/Inference/Libraries.hs` supplies hand-written `_Nonnull` and `_Nullable` signatures for about 48 libc functions (e.g. `memcpy`, `memmove`, `memset`, `strcpy`, `strncpy`, `strcat`, and `strncat` returning `_Nonnull`, and `snprintf`/`vsnprintf` taking a `_Nullable` destination). It also supplies signatures for `opus_strerror`, `vpx_codec_err_to_string`, and libopus and libvpx calls.

For `cmp`, we assume callbacks in `cmp_ctx_s` are non-null, and `callbackLengths` assumes `cmp_reader` and `cmp_writer` receive the exact byte count passed to them.

For OS structs, `Libraries.hs` uses simplified, partly Linux-specific layouts (`sockaddr_storage` as `ss_family` and `ss_data[126]`, Linux `ifreq`, `LARGE_INTEGER` with only `QuadPart`, and `addrinfo` with `uint8_t *_Nonnull ai_addr`). `inOutLengths` assumes any undeclared function taking `struct ifconf *` leaves `ifc_len` non-negative and no larger than on entry. `fieldLengths`, `fieldAtMost`, and `typeSizeAtMost` apply globally to `struct addrinfo` (`ai_addr` has `ai_addrlen <= 128` bytes) and `sockaddr_in`/`sockaddr_in6` (`<= 128` bytes).

On Windows XP and later, `outFieldAtLeast` assumes `QueryPerformanceFrequency` always succeeds and writes a positive `QuadPart`, even without checking its return value.

For libvpx, we assume VP8 codecs (`vpx_codec_vp8_dx`, `vpx_codec_vp8_cx`) return non-null and the first 3 planes of `vpx_image_t` are non-null. We assume all pictures are I420 and our code does not mutate picture geometry (`planesIn`: `stride >= 0`, `part * stride >= d_w`, chroma planes half-size rounded up), and that they are at most 65535 wide and high (VP8 has 14 bits for each). We assume a non-null `vpx_img_alloc` result has the requested dimensions (`nonNullSets`, assuming arg 0 is non-null), and that the frame of a packet holds `sz` bytes at `buf` (`fieldLengths`). `Unions` checks the packet kind (`Libraries.unionTags`). We don't check that code only uses a packet or its data until the next call of a `vpx_codec_*` function, or a picture until the decoder gets more data.

### Unchecked external buffer sizes (`Env.builtinFunctions`)

`Env.builtinFunctions` hardcodes fixed-size contracts for 13 libsodium `crypto_*` functions (`bytes 32` or `64`), `randombytes`, `opus_packet_get_nb_channels`, `memchr`, `snprintf`/`vsnprintf`, and the packet buffers of `opus_encode` and `opus_decode`.

The `pcm` buffers of `opus_encode` and `opus_decode` need the given number of samples for all channels of the encoder or decoder (`Libraries.soundBuffers`). We assume that `opus_encoder_create` and `opus_decoder_create` return null for more than 2 channels (`Libraries.objectMost`). `BufferSize/Objects.hs` finds the struct field with the number of channels, and `BufferSize` checks that the object was made for at most that many. If we don't find a field, we take 2 channels.

For libvpx, we only check the data for `vpx_codec_decode`, and the planes of pictures. We also do not check libsodium calls outside `builtinFunctions`, including `crypto_box_easy_afternm`, `crypto_box_open_easy_afternm`, `crypto_pwhash_scryptsalsa208sha256`, `crypto_aead_{chacha20,xchacha20}poly1305_ietf_{encrypt,decrypt}`, `crypto_generichash_blake2b_{init,update,final}`, `crypto_scalarmult_curve25519`, and `sodium_is_zero`. The same applies to OS and libc calls outside `builtinFunctions` and `Platform.checkUnsupported` (`send`, `sendto`, `recv`, `recvfrom`, `inet_ntop`, `inet_pton`, `strerror_r`, `getsockopt`, `setsockopt`, `GetAdaptersInfo`, `WSAAddressToStringA`, `WSAStringToAddressA`, `epoll_wait`, `poll`, `ioctl`, `getenv`).

### Trusted casts and suppressions

`Platform.sameObject` allows casts among `sockaddr`, `sockaddr_storage`, `sockaddr_in`, and `sockaddr_in6`. `Platform.isHandle` allows integer-to-`HANDLE` casts, and `Platform.readOnlyStrings` allows `(LPSTR)` to drop `const` on argument 0 of `WSAStringToAddressA`.

`Refined/Inference.hs` also allows explicit numeric casts and `const`-preserving casts among `char *`, `uint8_t *`, and `int8_t *`. In `tools/hic-check.hs`, `--allow-casts FILE` suppresses `RefinedCastMismatch` in specific files, and `c-toxcore/testing/hic_known.txt` tracks any remaining accepted reports for CI.

### Skipped syntax and macros

The Cimple lexer drops code between `//!TOKSTYLE-` and `//!TOKSTYLE+`. In `c-toxcore`, that covers 0.2 compatibility shims, compiler attribute and nullability shims, and `TOX_VERSION_IS_API_COMPATIBLE`.

`Desugar.logMacros` does not expand macros that only pass arguments to an `AttrPrintf` function with read-only non-variadic parameters. At call sites, we assume those macros have no side effects and only read within bounds. We do not check variadic arguments against the format string or for null `%s` or `%n`.

### Body-less initialisation, unseen lists, and integer smuggling

`Nullability.setsAlways` assumes functions without a visible body initialise memory behind their pointer arguments. `Nullability.returnsUnset` assumes declared-in-program allocators without a body (`dUnseen`) and zeroing allocators (`envZeroed`, e.g. `calloc`) return cleared memory, while undeclared builtins (`malloc`, `HeapAlloc`) return unset memory.

We assume unseen code does not modify internal intrusive list links, queue links, or list flags (`Chains`, `Linked`). None of our checks tracks pointers smuggled through integer types.

## Callers outside the program

### Exported preconditions (`preconditionsOf`)

External callers can call any exported function (all non-`static` functions in `OpenWorld`, or the `--called-outside` list in `ClosedExcept`). We assume declared parameter contracts (`_Nonnull`, buffer sizes, and heuristic buffer/length pairs) and leading `assert` checks on entry, and we check visible call sites against them.

Heuristic buffer/length pairing uses `Env.isLengthName`, `isCountOf`, and `mostParam`, with `isContextParam` excluding `self`, `obj`, `object`, `user_data`, `userdata`, and `*_ptr`. `Nullability` also promotes a paired nullable buffer parameter to non-null when its length or count parameter is proven `>= 1`.

`Nullability` does not assume a leading `assert` that reads memory behind a parameter (`assert(sys->mem != nullptr)`), because callers may not control that memory. `BufferSize` does not apply that `readsMemory` filter to leading integer `assert`s yet.

### Size comments (`BufferSize/Declared`)

A size in a parameter comment (`uint8_t y[_Nonnull /*! width * height */]`) is part of the contract. We check it at visible calls (including indirect calls) and assume it inside the function and from outside. We treat arithmetic inside size comments as non-overflowing.

`Declared` parses sums, differences, products, positive constant divisions (rounded down), `max`, and `abs`. We ignore sizes with anything else in them. We check a call through a function type against the size in the type and the sizes of all functions that it may reach. Inside a body, `declaredSize` only assumes linear comments and 2-variable unsigned products on byte buffers, so an index into a buffer of another size (e.g. `max(width, abs(stride)) * height`) is reported.

### External callbacks (`Effects`)

Indirect calls with no matching internal target are treated as client callbacks. Under `ClosedExcept`, we also treat calls through any function-pointer type a client can supply (`typesFromOutside`) as client callbacks. A client can supply a function-pointer type through a parameter, global, callback return, public struct, or by-value nested struct. We do not follow pointers inside public structs, so `Tox_System->mem` does not turn every allocator into a client callback.

We exempt two groups of callbacks: `storesOnlyThrough` (log callback, clock callback, `Tox_Machine` callbacks `open`, `write`, `close`, `random`, and `send`, where `random` writes arg 0, and `Tox_Av` send callbacks) and `callbackSpares` (`tox_dispatch_*_cb`, which do not mutate dispatched `Tox_Events` or `Tox_Event`).

### Client callback effects and lifetimes

Under `ClosedExcept`, we assume client callbacks only cause the side effects of externally callable functions, excluding `notFromCallbacks` (18 functions that run the event loop, dispatch events, handle packets, change connection status, or destroy the instance). `Effects` excludes transitive callers of `notFromCallbacks`, while `Lifetimes` checks direct membership. We also assume a client callback gets its own `void *` userdata (not an internal handler object) and never writes directly (including raw byte writes) through pointers to opaque structs absent from public headers.

In `Lifetimes`, we assume a client callback can free non-const pointer arguments pointing to external structs (excluding opaque structs, byte and `void *` buffers, `&x` subobjects, and `callbackSpares`) as well as objects freeable by public functions. We only check stack variables (parameters and locals) by struct type, because we check public functions separately not to leave dangling pointers elsewhere. We assume a client callback:

- only calls public functions taking a struct type that some client callback receives or a public function returns for one (callbacks without such an argument, or with only `const` pointers, free nothing);
- does not destroy the struct passed to it;
- does not call `notFromCallbacks`;
- deletes nothing in conference audio callbacks (`keepsObjects`: `audio_data_cb`, `toxav_audio_data_cb`, `toxav_group_audio_cb`).

We do not follow byte buffers freed by public functions.

### Private object setters and `ObjectTypes`

We assume clients do not call internal library setters (`ObjectTypes.ownSetters`: `tox_set_av_object`). We also assume client `void *` objects are returned only to client callbacks. `ObjectTypes` reports internal functions that cast them to non-byte or non-`void *` structs, exempting 1-byte types (`char`, `uint8_t`, `int8_t`) and equal-rank integer casts. It does not follow objects copied as raw struct bytes, a callback and its object copied with their struct (`other = reg`), or callbacks in a local array read at a variable index.

### `qsort` and unreachable code

`Platform.sizedByProduct` assumes `qsort` passes elements of the requested element size to its comparator. Under `ClosedExcept`, we skip functions that are neither listed in `--called-outside` nor called or addressed internally (`neverRun`), so bugs in test-only functions are not reported when tests are omitted.

## Program memory and platform ABI

### Platform integer and ABI model (`BufferSize/Integers.hs`, `Env.layoutR`)

We assume 8-bit `char`, 16-bit `short`, 32-bit `int`, 32-or-64-bit `long`, `size_t`, and pointers, 64-bit `long long`, 4-byte `float`, 8-byte `double`, and 4-byte `enum`. If an enum value exceeds 32-bit `int` or `unsigned int`, we leave its size unknown. `sizeRange` assumes unknown type sizes are below 4 GiB.

### Lifetimes and shared-object holders (`Lifetimes`, `Holders`, `Lost`)

Buffer-size and nullability checks assume every pointer they follow points to a live object. `Lifetimes` checks frees, reallocations, and pointers to local variables after their block or function ends, treating distinct names as distinct objects unless aliasing is known.

If freeing through one struct leaves a pointer in another struct, we only report it when `Holders` finds a constructor-set path of at most 4 pointer hops where indices are constant or lead to one element containing both places. Other shared holders (such as the watch array in `OS_Ev`) are not tracked generally.

For `Counted` handles and watches, `Lost` checks that a struct is not freed, its field is not overwritten, and a local handle is not dropped on return before release. For an array of watches, releasing any element satisfies the check. In `Lifetimes/Changes.hs` and `Summaries.hs`, `maxSummaryFields = 8` caps field-chain depth. That widens frees and uses soundly, but drops deeper paths in `placeFromRoot` and `frInside`.

### Aliasing and distinct types (`Lifetimes`)

We treat objects of different struct types as distinct unless one contains the other. `void *` pointers take their type from the freeing callee or from a single cast type. We recognise two names as one object only when a call receives both, when one leads back to the other through the same type, or when constructors always store the same pointer in both places (`SameObjects` and `Holders.equalsIn`).

### Pointers stored inside new memory (`Lifetimes/Summaries.hs`)

Callers learn about a pointer stored inside returned newly-allocated memory only in two cases: it is a newly-allocated object also stored or returned elsewhere (`frShared`), or it is a single-field `cxKept` constructor field copied from a parameter. Callers learn that two places hold the same new object only if the function stores it in both places on every path and not at an array index the caller cannot name.

### Loops filling arrays and whole-struct byte ops

In `Lifetimes`, we assume each loop iteration stores a separate object. If a function frees all elements or stores distinct objects per element, we do not track pointers from other struct fields into those elements.

In `ownedFieldsOf`, we assume whole-struct `memcpy` and `memset` do not redirect pointer fields that only ever hold freshly allocated memory.

### Uninitialised reads and arrays

- Lookup-table buffers (`Held.putsOf`) are assumed populated before reading.
- Local pointer arrays passed to helpers expecting `_Nonnull` elements are assumed populated at every read element when a fill call dominates every read (`Nullability.filledArrays`).
- Local arrays of pointers are assumed set before reading, even where the elements are `_Nonnull` (`filledArrays` only covers those passed to helpers).
- Uninitialised local numeric arrays and VLAs (`BufferSize.elementsIn`) are assumed written before reading, so read values come from stores into the array.
- Uninitialised struct integer fields (`boundFields`) are assumed to start at 0 or be written before reading (reading uninitialised memory is UB, not checked here).
- A `_Nonnull` field of a zeroed object (`calloc`, `{0}`, `memset`) is assumed set before reading. We check direct stores to it, and we check passing `&s->field` against declared nullable out-parameters (`loosened`), but we do not check it again after an undeclared call or a `_Nonnull *` out-parameter.
- Unset-variable checking (`Nullability`) covers local pointers, scalars, and freshly-allocated structs or pointer arrays held in locals (`unsetRoots`, `unsetArrays`). `realloc` memory, struct array fields, and struct fields after calls that may store to them count as set.

### Callbacks requiring non-null objects (`Nullability.demanded`)

We check this when a call passes `nullptr`, passes a named callback directly, or forwards a parameter. We do not check it when a call through a callback variable passes a nullable struct field.

### Pointer sizes, structs, strings, and unions

- `BufferSize/Functions.hs` assumes non-array pointers of unknown size point to at least one element. Known sizes are checked at calls, returns, and array stores.
- A pointer read from a local array of pointers (`eachSizesIn`) is assumed to be one of the pointers stored in it, with at least the minimum stored length.
- `roomFor` accepts a struct ending in a 1-element array allocated with `sizeof(T) + (n - 1) * sizeof(E)` as holding `n` elements.
- Strings in arrays, arrays returned directly (`stringArray`), and unknown-size pointers passed to `strlen` (`strung`) are assumed NUL-terminated within their buffer.
- Paired buffer/length invariants are checked at returns, calls, and pointer reassignment, not if mutated via an alias and read through another name before those points.
- `Unions` skips unions with no pointer fields. It assumes a function taking `&s->tag` sets the tag to match the next stored union member.

### Counted arrays (`Refined/Counted`)

We assume entries at or past the array count are unread. Because `BufferSize` reports out-of-bounds reads, `Lifetimes` ignores pointers in trimmed entries.

### Arithmetic

We report signed arithmetic that may overflow where it occurs, and assume it did not overflow afterwards. `modularDifference` exempts `(uintN_t)(a - b)` on two `uintN_t` operands from sign-conversion errors. We do not check that float-to-integer conversions fit in the target integer type (UB if out of range). Instead, we treat the result as an arbitrary value of the target integer type so later indices and sizes computed from it are still checked. We also do not report `abs(INT_MIN)`.

## Fault-injection sanity check

A drop in reports can mean an analysis got smarter or stopped catching real bugs. To check recall during `c-toxcore` development, we ran an external fault-injection script (not committed in this repo) injecting one fault at a time into a copy of `c-toxcore`. The script weakened a length check by one, ran a loop one past its bound, dropped a null check after allocation, or shrank a buffer by one, excluding non-bugs (e.g. buffers already sized by `sizeof` or bounds-checked in a getter). That run of 60 seeds caught all 46 genuine faults, including an off-by-one length check in `gca_unpack_public_announce` caught upstream at its indirect caller `handle_announce_request_common` via precondition propagation.

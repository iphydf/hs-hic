# What the Checks Trust

The refined checks (buffer sizes, nullability, effects) prove safety where
possible and report everything else. We assume a few facts about unseen code
and program interfaces. Any suppressed warning depends on these assumptions.
This list records every assumption so we can audit them and never add one
undocumented.

## Code hic doesn't see

- Undeclared library and OS functions only store through their pointer
  arguments (`Effects`). For libc and libsodium we narrow this further:
  `Platform.bytesWrittenThrough` lists writable pointer arguments,
  `storesNothing` lists allocators, and `returnsBelow` bounds
  `randombytes_uniform(n)` below `n`.
- libopus finds at most 120 ms of audio in a packet, which is 5760 samples
  (`returnsUpTo`).
- `Libraries.libraryDecls` supplies contracts missing from library headers:
  `cmp` callbacks are non-null, and `cmp` reader/writer callbacks receive the
  exact byte count passed to them (`callbackLengths`).
- hic takes the structs of the operating system as the headers declare them
  (`libraryDecls`). A length field giving the room in a buffer comes back no
  larger than it went in, and not below 0 (`inOutLengths`: the interface list
  `SIOCGIFCONF` fills).
- `getaddrinfo` returns non-null `ai_addr` buffers with `ai_addrlen` bytes
  (`fieldLengths`). hic types `ai_addr` as `uint8_t *_Nonnull` instead of
  `struct sockaddr *`. No address exceeds `sockaddr_storage` (128 bytes),
  because POSIX sizes `sockaddr_storage` for every address family
  (`fieldAtMost` for `ai_addrlen`, `typeSizeAtMost` for `sockaddr_in` and
  `sockaddr_in6`).
- On Windows XP and later, `QueryPerformanceFrequency` always succeeds and
  writes a strictly positive frequency (counts per second) to
  `lpFrequency->QuadPart` (`outFieldAtLeast`).
- Reallocators are seeded from `Env.builtinReallocs` (`realloc`,
  `reallocarray`, and `memory_realloc_cb`, which has no body) and inferred
  transitively from wrapper function bodies (`reallocsOf`). Any other
  declaration carrying `GNU_ALLOC_SIZE` without a visible body is assumed to
  return fresh memory (`envFreshAllocs`).
- We trust casts required by OS interfaces (`Platform`) according to each
  interface contract.
- Code between `//!TOKSTYLE-` and `//!TOKSTYLE+` isn't looked at: it's the
  0.2 compatibility code and compiler shims.
- Unseen code does not modify internal list links, queue links, or list
  flags (`Linked`). hic checks every visible store to those fields.
- An integer holds no pointer. The lifetimes check follows no pointer
  through a value of an integer type.

## Callers outside the program

- External code can call exported functions. We assume declared parameter
  contracts (`_Nonnull`, buffer sizes) and leading `assert` checks
  (`preconditionsOf`) hold on entry. Visible call sites are checked against
  both.
- Indirect calls with no matching internal target are treated as client
  callbacks that can mutate arbitrary state. Exceptions are non-reentrant
  API callbacks (`callsNothingBack`, e.g. the log callback) and dispatch
  callbacks that must not mutate dispatched events (`callbackSpares`).
- Given a list of externally callable functions, client callbacks can only
  cause the side effects of those functions. We exclude running the event
  loop and freeing the instance because the API forbids both inside
  callbacks (`notFromCallbacks`). A client callback with no internal targets
  never writes through pointers to opaque structs (including raw bytes) whose
  definitions are absent from public headers and their includes; it must use
  public functions.
- `qsort` passes elements matching the requested element size to the
  comparator.
- With that list, a function that nothing in the program calls or takes
  as a value never runs, and neither does one that only such functions
  call. hic checks none of them (`neverRun`). Tests call some of them, and
  hic isn't given the tests.
  A fault in one goes unreported until something calls the function.

## The program's own memory

- Every pointer the checks follow points to an object that still exists.
  hic checks frees and reallocations (`doc/project/lifetimes.md`). It takes
  objects with different names to be different objects, and doesn't check
  yet that shared objects outlive their holders, or pointers to locals. A pointer to freed memory, or to a local of
  a function that has returned, makes the proofs of sizes and nullness
  wrong where it's used.
- Raw byte writes over a whole struct (`memcpy`, `memset`) do not redirect
  pointer fields that only ever store freshly allocated memory
  (`ownedFieldsOf`).
- Lookup table buffers populated by a function are assumed initialised
  before reading (`Held.putsOf`). A local array populated exclusively by
  helper calls contains the values written by those calls (`filledArrays`).
- An element read of a local array of numbers without an initialiser, or of
  a variable length one, was given something first, so it's one of what the
  array was given (`elementsIn`). Reading one that wasn't is undefined, and
  isn't what these checks look for.
- A pointer read from a local array of pointers is one of the pointers
  stored there. The array behind such a pointer has at least as many
  elements as the shortest array stored (`eachSizesIn`).
- A struct that ends in an array of one element may be allocated with
  room for more. `sizeof(T) + (n - 1) * sizeof(E)` bytes hold `n` elements
  of the array (`roomFor`). C compilers accept this, though the standard
  only has it for an array with no size.
- An enum is 4 bytes long (`layoutR`). GCC, Clang and MSVC make it so
  unless the build asks for short enums. hic gives no size to an enum
  with a value too big for an `int` and an `unsigned int`.
- Strings terminate within their containing array. Calling `strlen` on an
  array returns less than the array size. The same bound applies when a
  function returns that array pointer directly (`stringArray`).
- An entry of an array from the count on isn't read: the size check
  reports a read past the count. The lifetimes check doesn't follow the
  pointers of an entry that left the array that way (`Counted`).
- Signed arithmetic that can overflow is reported where it's done, and taken
  not to happen past there.

## How we check that it still finds faults

Fewer reports can mean a check got better or that it stopped seeing
something. So we put known faults into a copy of c-toxcore, one file at a
time: a length check weakened by one, a loop that goes one past its bound, the
null check after an allocation dropped, and a buffer one element too small.
Each measurement also says how many hic finds, and one it stops finding is a
fault in hic to fix before anything else. A seed that makes no fault where
it's made (the buffer is passed on with `sizeof`, a getter checks the index)
is marked so, with why, and doesn't count.

The first run of 60 seeds found all 46 genuine faults. One fault, a length
check off by one in `gca_unpack_public_announce`, is reported at the call
to `handle_announce_request_common`. Preconditions propagate up the call
chain, so hic reports the error at the first caller that cannot satisfy the
requirement.

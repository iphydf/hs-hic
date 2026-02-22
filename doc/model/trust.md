# What the Checks Trust

The refined checks (buffer sizes, nullability, effects) prove what they can of
the program they're given and report the rest. A few things they can't see,
or that the program's own interfaces say, they take as given. A report that
goes away because of one of these is only as safe as what's taken: this is the
list, so that each can be looked at, and none is added without being written
here.

## Code hic doesn't see

- Library and operating system functions the program doesn't declare store
  only through the pointers they're given (`Effects`). The C library's and
  libsodium's are narrower still: `Platform.bytesWrittenThrough` names the
  pointers each writes through, `storesNothing` the allocators, and
  `returnsBelow` says `randombytes_uniform(n)` is below `n`.
- libopus finds at most 120 ms of audio in a packet, which is 5760 samples
  (`returnsUpTo`).
- What a library's header leaves unsaid, `Libraries.libraryDecls` says: cmp's
  callbacks aren't null, and its reader and writer are given the bytes they're
  told (`callbackLengths`).
- hic takes the structs of the operating system as the headers declare them
  (`libraryDecls`). A length field giving the room in a buffer comes back no
  larger than it went in, and not below 0 (`inOutLengths`: the interface list
  `SIOCGIFCONF` fills).
- `getaddrinfo` gives each address with the number of bytes it has:
  `ai_addr` has `ai_addrlen` bytes (`fieldLengths`). hic has `ai_addr` as
  bytes for that, where the header has a `struct sockaddr *`. No address
  is longer than a `sockaddr_storage`, which POSIX makes large enough for
  every family (`fieldAtMost`).
- Casts the operating system's interfaces need are taken as right
  (`Platform`), each one the interface's own rule.
- Code between `//!TOKSTYLE-` and `//!TOKSTYLE+` isn't looked at: it's the
  0.2 compatibility code and compiler shims.
- Code hic doesn't see stores nothing to the links of the program's lists
  and queues (`Linked`), nor to the flag of a list with flags. hic checks
  every store it sees to them.
- An integer holds no pointer. The lifetimes check follows no pointer
  through a value of an integer type.

## Callers outside the program

- A function the program exports may be called by code hic doesn't see. What
  its parameters are declared to be (`_Nonnull`, a size) is taken to hold, and
  so are the asserts it starts with (`preconditionsOf`). Calls hic sees are
  checked against both.
- A call through a pointer with none of the program's functions given as its
  type is the client's, which may change anything, but for the callbacks the
  API says may not call back (`callsNothingBack`: the log callback) and the
  dispatch callbacks, which may not change the events being dispatched
  (`callbackSpares`).
- With a list of the functions outside code may call, a callback changes no
  more than they do. Running the event loop and freeing the instance aren't
  among them: the API forbids both in callbacks (`notFromCallbacks`).
- `qsort` gives its comparator elements of the size it's given.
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
- Bytes written over a whole struct (a `memcpy` into it, a `memset`) don't
  make a pointer field that only ever has what's allocated for it point
  anywhere else (`ownedFieldsOf`).
- What's in a new buffer is taken to be written before it's read, for the
  lookup tables a function fills (`Held.putsOf`), and a local array that only
  calls fill holds what those calls say they put there (`filledArrays`).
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
- A string ends in the array it's in. `strlen` of an array is less than
  the array's size, and so is `strlen` of the pointer a call gives back
  where the function returns the array it was given (`stringArray`).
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

The first run, of 60 seeds, found all 46 that are faults. One of them, a
length check one short in `gca_unpack_public_announce`, is reported not where
it is but where `handle_announce_request_common` is called: what a function
needs of its callers is passed up to theirs, and taken to hold where it's
passed from, so the report is where the chain meets a call that can't show it.

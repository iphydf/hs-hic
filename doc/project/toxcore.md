---
title: Checking all of c-toxcore
authors: iphydf
first_proposed: 2026-11-28
last_revision: 2026-12-01
state: DRAFT
---

A plan to take hic's reports on c-toxcore from 603 to 0, with every report
assigned to a cause and every cause to one fix.

# Objective

We want hic to check all of c-toxcore with no reports left, because every
report is then either a fixed fault or something hic proves. This document
assigns each of today's reports to a root cause and orders the fixes.

Goals:

- Every report has a cause, read from the C, not guessed.
- Every cause has one fix: a hic feature, a hic bug fix, a C fault fix with a
  test that fails first, or a C change that is clearer C in its own right.
- An order of work, with what each step is worth and what it waits for.

Non-goals:

- Loosening hic to make reports go away. Safe over loose: a shortcut that
  drops a report without proving it is never a fix.
- Reshaping C around hic's imprecision. Where nicely written C is safe, hic
  learns to see it.
- The cmp library's own reports. Those get their own survey (one cause is
  already known, see below).

# Background

hic checks the whole program at once: buffer sizes and indices, nullness,
integer conversions and overflow, asserts. The numbers below are from
hs-hic 50d2d5c on c-toxcore `array-params` 75d9d06cf, checking toxcore,
toxav's conference audio and the jitter buffer: 603 reports.

By kind:

| Kind                                   | Reports |
| -------------------------------------- | ------: |
| Index out of bounds                    |     204 |
| Buffer shorter than its length         |      93 |
| Null                                   |      92 |
| Conversions                            |      79 |
| Callee needs more elements             |      38 |
| Asserts                                |      33 |
| Past the end                           |      25 |
| Signed overflow                        |      19 |
| OS types outside `os_*.c`              |       9 |
| Argument bounds, field pairs, capacity |      11 |

The kind says little about the fix. A single cause often shows up as an
index, a null and a conversion at once, so we grouped by cause instead: about
150 causes in 22 groups.

Each report was checked one of four ways:

| How                                                     | Reports |
| ------------------------------------------------------- | ------: |
| Probed: a small edit to the tree made the report go     |      67 |
| Reproduced: a cut-down C file shows the same mechanism  |      46 |
| Read: the C at the report and hic's code agree with it  |     458 |
| Guess: the shape fits, the mechanism isn't shown        |      32 |

A probe is a change that keeps behaviour and line numbers, such as copying a
value into a local or writing a check that already holds. A probe only proves
a cause when the edit really removes the mechanism, so probes that left a
report reworded rather than gone count as nothing.

# Requirements

- Each step must be sound on its own. A step that removes a report must
  prove it.
- Each hic bug fix comes with a spec that fails first.
- Each C fault fix comes with a test that fails first.
- C changes for clarity must be better C without hic: consistent with the
  code around them, not shaped to hic.
- Cost stays in check. Each step reports allocation, maximum residency and
  time against the one before; a step costing more than a few percent needs
  a reason.

# Design Ideas

The work splits into a hic track and a C track. The hic track runs in
order; the C track can go alongside it, one agreed change at a time. The
counts are what each cause covers today. Fixes overlap, and some reports
will tighten or move rather than go, so the counts are a guide, not a
promise.

| Step                                    | Track | Reports | Cost |
| --------------------------------------- | ----- | ------: | ---- |
| 1. Certain and small                    | both  |      76 | S    |
| 2. Small features and Platform.hs       | hic   |      34 | S    |
| 3. Through function pointers            | hic   |      41 | M    |
| 4. Facts about fields                   | hic   |      98 | M-L  |
| 5. Loops, local arrays and the rest     | hic   |      92 | M-L  |
| 6. Stored indices and strides           | hic   |      59 | L    |
| 7. Clearer C                            | C     |     141 | S-L  |
| Waiting on other work or decisions      | -     |      62 | -    |

## 1. Certain and small (76)

The `pack_nodes` size check (40, C). `pack_nodes` works out its size with
`bin_pack_obj_array_b_size`, packs separately, and returns the size without
comparing it to `length`. `pack_ip_port` right next to it does the check.
Adding the same check, plus checking `pack_nodes`' -1 in announce.c before
it moves `p`, removes 36 reports on the tree (3 of them also need the
`sizeof` fix below). The other 4 need
`packed_node_size(net_family_tcp_ipv6())` as the constant it is.

hic bugs (23, each probed or reproduced):

- Function uses matched by name without scope: a local `in_list` in DHT.c
  hides ping.c's static function of that name (3).
- `sizeof` of a struct whose size depends on the platform (`IP_Port`,
  `Node_format`) is a range. A bare `sizeof(T)` on both sides is fine, but
  the link is lost once it's scaled (`sizeof(Node_format) * 4`) or when
  bytes are divided back into elements (`mem_alloc(sizeof(IP_Port))` has 0
  elements) (6).
- "Non-null because its length is at least 1" holds for a parameter itself
  but for no pointer made from it, `data + K` or a copy (3).
- A local filled through an out-parameter (`unpack(d, &con_id)`) knows
  nothing afterwards, not even its type's range, so `con_id < count` says
  nothing about `count` (2).
- A ternary's range ignores its condition (2).
- Bit operators on constants give the full range, even `GF_A | GF_B` (2).
- `abort()` doesn't end the path for nulls (1).
- Enum fields get no field range (1).
- `void *` allocations have no element size; void elements are bytes (1).
- `data + a - b` loses the buffer size that `data + (a - b)` keeps (1).
- An unsigned sum assigned before the check that proves it doesn't wrap
  (`s = a + b; if (s < a)`) never gets its exact value back (1).

C faults (13 reports, plus three faults hic reports nothing for yet):

- os_event.c, Windows: `regs_capacity` is raised before the `h_events`
  realloc. Every later add writes past `h_events` when that realloc fails.
  11 reports sit on this; fixing it won't clear them, because they also
  need `regs_count` below `h_events`' capacity (step 4).
- net_crypto.c: `new_connection_callback` is called without a null check.
  Product code always sets it; the fuzz and onion_client tests don't (1).
- `tox_events_load` uses `sys->mem` without the check `tox_new` makes (1).
- list.c `resize`: on a shrink, `data` shrinks first. `capacity` keeps the
  old value when the `ids` realloc then fails, and later adds write past
  `data`. This blocks the BS_List work in step 6.
- DHT.c `dht_addfriend`: when the key is already in the DHT, it takes a lock
  but never writes `*lock_token`. friend_connection keeps 0, so that lock is
  never given back. Master has the same code. We haven't shown yet that a
  peer can make it happen; the test comes first.
- net_log.c reads `buffer[0]` for a failed send even when the length is 0.
  No caller sends 0 bytes today; checking `res > 0` in `net_send_packet`,
  as `net_send` does, settles both.

## 2. Small features and Platform.hs (34)

- OS struct layouts and contracts in Platform.hs: `in6_addr`,
  `sockaddr_storage`, `getaddrinfo`'s `ai_addrlen` (10).
- opus result ranges (2), `qsort`/`bsearch` passing elements of their size
  argument (4), `strrchr` (2), `recv`/`send` at most their length (2),
  `strlen(s)` below the size of `s` (1).
- `pthread_mutex_*` touch only the mutex, so `tox_unlock` stops forgetting
  the Tox struct (2).
- A buffer's length is at most `PTRDIFF_MAX` divided by its element size, so
  `n * 2 + 1` can't wrap for a real length (3).
- Narrowing an unsigned value keeps "at most the original" (3).
- Casts that keep the value keep the operand's linear form in conditions
  (1).
- Index paths that are themselves paths, `a[b[0]]` (1).
- Pairing `x` with `num_x` anywhere in the parameter list (2), and a
  closed function's buffer and length by how every caller uses them (1).

## 3. Through function pointers (41)

hic already resolves calls through function pointers to the functions used
as values of that type (`smTargets`). It carries only some summaries that
way today. The rest stop at the pointer:

- Needs and requirements of functions used as values, checked at every call
  through the pointer type. This covers the `void *` array callbacks in
  sort.c and bin_pack (20). Checking them is done (above), but these
  callbacks index a `void *` in the element type they cast it to, and a
  `void *` has no size in those elements, so they get no needs. For sort.c
  we now check what's given a table of functions (a static constant
  struct of them, like each `Sort_Funcs`) once for each table, as if it
  were written for it: the functions given the table are copied for it,
  their calls through it call what's in it, and each `void *` is the type
  the table's functions cast it to. This took the 12 sort.c reports. The
  bin_pack callbacks are left.
- A function given by name to a call is now a table of one. `pack_nodes`
  gives `bin_pack_node_handler` to `bin_pack_obj_array_b`, so we check a
  copy of `bin_pack_obj_array_b` that calls the handler and takes the
  nodes as `Node_format`. We drop a copied static function once nothing
  calls it. This took the 3 index reports in the bin_pack callbacks. Now
  `dht_save` owes the count given to `pack_nodes`.
- Facts a callback's parameters get from every indirect call of its type,
  such as a packet handler's `length >= 1` and `packet[0]` (8). Partly done:
  in a closed world, a function used as a value only where C keeps its type
  is called only through pointers of types nothing else may call through.
  A call through one gives each function what it gives and is checked for
  what each needs. A function is given as the types of the places its
  value is put in, joined where a value of one type is put where another
  goes, and as every type of its prototype where it's put anywhere else. A
  field holding one counts as named elsewhere only where other files see
  its struct. This took 9 reports. Left: `pack_group_announces` needs
  `offset <= response_size` from its caller, and `tox_events.c:117`.
- "Returns at most" and made sizes through the Network vtable (9). Done:
  "returns at most" now crosses calls through pointers, and a buffer a
  function gives back through an out-parameter has as many elements as it
  returns, also through calls that pass on where to put it. An address given
  to a call through a pointer escapes only if a function given as its type
  keeps it. With `sys_getaddrinfo`'s second loop bounded (a fault: it wrote
  past its array for more addresses than the first loop counted), this took
  22 reports, among them `net_getipport`'s array and `reassemble_packet`'s
  payload from the guesses below.
- The rest is object-sensitive: which cmp context holds which reader (3) and
  BS_List's comparator size (1). These come last.

This is sound only while the set of targets is closed, which hic already
requires for `smTargets`.

## 4. Facts about fields (98)

- Postconditions on fields relative to their entry value: `s->count` grows
  by 4 when `alloc_new_connections(s, 4)` succeeds. A non-null return from
  `get_tcp_connection(n)` means `n < count`. An out-array's length is the
  returned count (31). Done: hic keeps how a function changes the fields it
  is given where it says it succeeded, and what a pointer it returns that
  isn't null says of its arguments and of those fields. A function that
  returns a call's result returns it as it is once the call has returned. A
  field's range is tightened once where every store keeps within it, which
  found that `shared_key_cache_new` never stored `timeout` (a fault: every
  key was evicted within a second). This took 37 reports, and `os_event.c`'s
  `os_ev_commit_add` (3) with them.
- Relations between fields of one struct beyond count and capacity:
  `sent < length <= sizeof last_packet`, Packets_Array's
  `end - start <= size`, the jitter buffer's `queue` paired with `size`, and
  sound field ranges for structs defined in headers (35). Done: a buffer
  is paired with a count by how its struct is made (the jitter buffer, 3),
  a field called `sent` like its length is at most it (TCP_common, 6), and
  `resize` in list.c keeps `capacity` itself (4). A made pair needs every
  function that stores its count to store its buffer too, so
  `tox_options`' `savedata_length` pairs with nothing. Left: Packets_Array
  goes with the loop counters in step 5, as both its reports need those
  too. Field ranges for header structs reach `group_connection.c`'s asserts
  only through `group_packet_unwrap` and the network layer, which is still
  a guess.
- Nullness that holds after construction: `tox->sys.*` is checked in
  `tox_new` and never stored as null; a callback's object is non-null
  whenever the callback is (16). Not started. Tox is defined in a header
  that toxav.c includes, and toxav.c reads `tox->sys.mem`. Outside code the
  check doesn't see may store there too, so this needs toxav in the program
  or a rule for what outside code may store.
- Requirements relative to a field, in the cases hic doesn't cover yet
  (16). hic already gives a static function a requirement such as
  `k < p->num` and checks it at its callers. Done: a call names the counts
  its callee names in what it gives it, so `addpeer`'s index below
  `g_c->chats[n].num_peers` reaches `setnick`'s callers (5), and the index
  `m_addfriend_norequest` returns (4). `v = c ? a : b` is each side where
  its condition says, so a capacity grown as `cap == 0 ? 8 : cap * 2` stays
  above the count (`os_event.c`, `group.c`). Left: TCP_server's loop (2)
  needs a callee's stores to count as its caller's changes. We tried that
  (10% more allocation), but its epoll caller gives an index hic can't
  bound until #2979, so it took nothing yet. `node_in_dht_lists` (2) loses
  `num_saved_friends <= dht->num_friends` in the loaded nodes loop. None of
  the calls in it is the cause, and loop heads keep entry facts only for
  variables.

So far this step took the tree from 475 to 410.

## 5. Loops, local arrays and the rest (92)

- Counters bounded by their loop: `count <= i` in filter loops, counters
  accumulated against a symbolic bound, and inequality chains that survive
  each step alone but not three at once (44). `tcp_copy_connected_relays`'
  `copied <= i` alone accounts for 5 reports in three files.
- Ranges and nullness of values stored in local arrays (14).
- The rest (34): getters seen as expressions on their argument's fields
  (`tox_events_get_size`, and `tox_options_get_savedata_data` called again
  after it was checked), pointer differences, parameters known to be
  distinct objects at every call (a byte write through `data` forgets
  `topic_info->length` today; a local copy removes all 3 reports),
  pointer-iteration loops, `switch` cases that return narrowing the value
  after the switch, small pure helpers like `max_s32`, asserts on parameters
  as caller requirements, and two items we park (string termination for one
  assert, lock-token bit sets).

Done so far:
- sums of a loop's counters that no way round it makes bigger
  (`k = left_start + li + ri` in sort.c's merge), and what they came in as;
- variables given a multiple of themselves (`size = 2 * size`);
- values kept in local arrays;
- small pure helpers like `min_u32`, taken as the expression they return;
- needs a static function passes to its callers as sums of its parameters,
  found from all the facts together (Fourier and Motzkin's elimination), and
  lengths shown the same way where one fact and the bounds don't;
- static functions no call to which is reached aren't checked.

With this step's work so far the tree is at 380.

## 6. Stored indices and strides (59)

- Indices stored in one structure are valid in another: the ids in a
  BS_List are below `num_friends`, and `connections[].index` is valid. This
  is a relational invariant across structs (31).
- Sizes that are products: BS_List's `data` holds
  `capacity * element_size` bytes, and shared_key_cache indexes
  `bucket * keys_per_slot + i` into `256 * keys_per_slot` keys (28).

These are the hardest and come last in the hic track. The list.c fault in
step 1 has to be fixed first, or the invariant is false.

Done so far: list.c's own reports, but for one.

- C: `find` is the textbook lower-bound search. It says whether it found
  the data and gives the index through a pointer, so the `~i` encoding and
  its int conversion are gone. `bs_list_free` leaves an empty list, and
  `resize` is never asked for 0, which an assert says.
- hic: a division's facts after a loop's join, and wherever facts are
  checked, not only in the fixpoint. Fourier and Motzkin's elimination
  with a variable more than once in a sum (at most twice, or a loop never
  settles).
- hic: what a function leaves wherever it ends, of the places it stores
  to, and how far those are from its other places (`*index < list->n`
  where `find` returns true). Also through a local's address, and for a
  call in a condition.

- hic: strides. A byte buffer allocated as so many elements of a size
  that a field of the same struct says
  (`mem_vrealloc(mem, p, n, list->element_size)`) has that many strides.
  Moving it by `s * n` bytes and lengths of `s * n` bytes are checked
  against them, and everything else takes its size as unknown. A pair is
  checked where its stride changes too. Pairs sharing a length (`data` and
  `ids` with `capacity`) are now all trusted after a call, not only the
  last.

- hic: lookup tables. A struct's field that holds numbers in an integer
  array (BS_List's `ids`) is a lookup table. From list.c's code, hic
  works out which functions put which of their arguments there
  (`bs_list_add`), which only keep or copy what's there, and which give
  back one of those numbers or a number below 0 (`bs_list_find`, and
  wrappers like `onion_friend_num`). Where what a table gives back
  indexes a buffer of the same struct (`onion_c->friends[friend_num]`),
  the table holds indices into it. Then every number put there must be in
  bounds of the buffer, the buffer's length must never get smaller, and
  the table may only be given to functions known to put nothing else
  there. What a table gives back is then in bounds. We take an element of
  a table's array to be written before it's read.

The tree is at 258. onion_client's `handle_dhtpk_announce` is clean.
TCP_server has one new report in place of 3: when the last connection
goes, `free_accepted_connection_array` sets the count to 0, and hic can't
show the key list is empty by then. That needs the list's count tied to
`num_accepted_connections`, and waits on #2979.

list.c has one left: `bs_list_add` copies `list->element_size` bytes from
`data`, a parameter nothing says has that many. onion_client.c:177 is the
same kind: `onion_get_friend` indexes with `friend_num` and nothing says
it's below `onion_c->num_friends`. Both need what callers give measured
against a field of another parameter. `find` doesn't yet leave its index
at most `list->n` where it doesn't find the data, which the tree doesn't
need.

## 7. Clearer C (141)

Each of these is a C change that reads better on its own, and none is
shaped to hic.

- Wrong contracts (28): `_Nonnull` where null really arrives (an empty
  filename from a peer, `tox_hash(NULL, 0)`, functions that check for null
  themselves), `_Nullable` where it can't be null, fixed-size arrays such as
  `net_pack_u16`'s `[_Nonnull 2]`, and annotations for cmp's context fields.
  The cmp ones would also clear most of cmp's own reports.
- One type per number (31): -1 sentinels stored in `uint32_t`, friend
  numbers as `int` in one place and `uint32_t` in the next, error codes
  converted before they're checked, and implicit `uint16_t` wraps written
  as casts.
- Missing or misplaced checks (28): a write before the length check, a
  null check the siblings have, `i < result` on the second getaddrinfo
  walk, capping BS_List's `n` and TCP_server's accepted connections count
  (the cap removes 6 reports on the tree), AFD's `handles[1]` as a flexible
  array.
- Writers sized by a separate `*_size` function (54): the save chain
  (Messenger, conferences, DHT, groups), `create_forward_chain_packet` and
  the like. Passing the length down, or writing through bin_pack, makes the
  bound part of the code. This is the biggest C item and touches the save
  format code, so it needs its own design.

Done so far: the contracts, the checks and the numbers that were each a
line or two (16 changes), which took the tree from 380 to 358. Declaring
`net_pack_u16` and the like as writing `sizeof(T)` bytes adds 5 reports at
callers hic can't follow yet: they're checks it couldn't make before. Some
items turned out to be hic's: asserts that hold by construction (the fake
DHT friends, group_connection's ring buffer), SIOCGIFCONF's length (a
Platform.hs rule), a store guarded by `n < K` in a loop, and a condition on
`data[1]` that doesn't narrow it. Left as their own steps: onion friend
numbers and TCP connection numbers each in one type, the writers, cmp's
annotations, and `Ev`'s `user_data` with #2979.

Since then, TCP connection numbers are `int` throughout (354). The save
chain's writers are given the room they have: a state plugin's saver gets
its buffer's length and returns how many bytes it wrote, `messenger_save`,
`dht_save` and `conferences_save` take a length, and the DHT gather has a
capacity. The savedata bytes are the same as before, section for section.
With hic now knowing that a function returns where it moved its parameter
to (`state_write_section_header`), the tree is at 328. What's left of the
writers is hic's: a pointer kept from before a loop that moves
the cursor (`save_conf`'s count), a struct initialiser pairing an array
with its capacity, and the public `tox_get_savedata`, which waits on the
API decision. Onion friend numbers turned out to be hic's too: they need
`num_friends` known to stay below `INT32_MAX` after `onion_addfriend`.

hic now sees a small function returning an integer expression of its
parameters, fields through them included (`saved_peer_size`,
`forward_chain_packet_size`), as that expression wherever it's called, and
still as all its summary says. With that, `create_forward_chain_packet`
takes the packet's length too, and the tree is at 325.

The public getters that wrote into a buffer the client sized with a `_size`
call now take the buffer's size, under the same names, and fail with
`TOO_SMALL` instead of writing past it: `array-params` is 0.3.0. The
internal functions behind them take sizes too. Code written for 0.2 still
compiles: a section at the start of `tox.h` that tokstyle, apigen and hic
don't read picks the 0.2 form when a function is called with its 0.2
arguments, and the old names stay as aliases. Constants say `_SIZE` for a
fixed size and `MAX_..._LENGTH` for the most a varying length can be, and
lists are counted (`friend_list_count`). The tree is at 308. hic knew the
log callback only by its 0.2 name, which made every function that logs look
as if it might change anything: it now knows both.

A Tox instance keeps the interfaces it uses (`mem`, `rng` and `ns`) as
fields of its own that can't be null. Before, it kept the `Tox_System` it
was given, whose fields may be null since a client may leave them out, so
every use read a field that may be null after `tox_new` had checked it.
`tox_new` and `tox_new_testing` check what they have and pass the
interfaces on; `tox_get_system` still gives the system. On the hic side, a
pointer a struct initialiser keeps in a `void *` field is now kept, as an
assignment to one is, rather than one bytes may be written through, which
made every `void *` conversion in the program raw. The tree is at 248.

Smaller hic changes since, each with its own specs:

- A small function's choice of two (`max_s32(0, n)`) is what it's given
  where it's called: arguments of an integer type holding the same
  numbers (an `int` for an `int32_t`) and calls of other such functions
  count, and a side that is one side of the condition is bounded by the
  other.
- A switch says which case it's in: its label where it's reached from the
  switch, and none of them past it without a default. Numbers left out
  one after another (`!= -1 && != -2`) come off the ends of a range in
  any order.
- `strchr` and `strrchr` find at least the terminator after a character
  that isn't it.
- A pointer moved along a buffer in a loop with a count is followed as
  one of the loop's counters, so their sum stays what it was coming in.
- A truth value given a comparison (`const bool is_new = n <= 5;`) says
  what the comparison does where it's checked, for as long as what it
  compares is what it was. Constants count as arguments where their value
  fits the parameter's type.
- A string has at least its characters and its terminator, also as a
  `#define` of one cast to a pointer to bytes.

With `array-params` on #2979, the tree is at 230. Since then:

- An array allocated with as many elements as one that's paired with a
  count has that count too (TCP_server's listening watches), and a buffer
  allocated with as many elements as one field says has that many, where
  its name pairs it with another field that then counts what it holds
  (`recv_partial_wanted`, `recv_partial_length`).
- A local copy of a place (`IP_Port *ips = *root;`) is null where the place
  is, and the other way round, until either changes. A call's out-parameter
  can be one the caller was given, and a parameter a callee compared with
  nullptr is known not to be null where its result says so.
- A local array of pointers that only calls fill, through parameters whose
  elements can't be null, holds none.
- Bytes written stay where they're written: a pointer moved along a
  parameter is still the parameter, no call writes a string written in the
  program, the C library's and libsodium's functions write only their
  outputs, and a field that only ever has what's allocated for it points to
  memory nothing else has. Before, any of these was a byte written anywhere,
  which every struct whose bytes are ever copied had to assume.
- A callback and its object stored together by a setter: where every call
  of the setter gives an object that isn't null with a callback that isn't,
  the object isn't null where the callback isn't.
- A call compared with a variable in a condition is known as a variable it
  would be kept in, and a result is compared with what's known of the
  variable.
- A pointer difference compared with a limit of another type keeps its
  value: on the platforms where they meet as unsigned, the type is as wide
  as the signed one.

- A function only given to `qsort` to compare with gets elements of the
  size `qsort` is given.
- A count a loop only adds 1 to where it's below a number stays at most
  that number, which widening keeps.
- A function that only gives back a field of what its parameter points to
  is that field where it's called, the same each time.

One new report is a real one: `load_unpack_topic_info` stores the saved
length before reading the topic, so a failed read leaves `length` up to
65535 with 512 bytes of topic. The tree is at 193.

The type system's lattice had two faults that random properties found:
`nullptr_t` was a subtype of a pointer where the types must be the same,
and a join with it there didn't fail as the meet did, so joins depended on
their order. Both now follow the meet.

On the C side, #2979 declares the TCP server's event handler's object and
Tox's event loop `_Nonnull`, as nothing else in toxcore that can't be null
is declared otherwise. A TCP connection is given its object and number when
it's made rather than when it connects, so they're never missing. A
friend's connection status is one type, `Connection_Status`, from where
it's worked out to where it's given to the client. The dispatch table's
callbacks may not change the events being dispatched, which `tox_dispatch.h`
now says and hic takes as the API's word. The tree is at 172.

`load_unpack_topic_info` now keeps the length only once the topic is read.
On the hic side:

- An assert at the start of a function on its parameters is now a
  precondition. The function may rely on the assert. Every call in the
  program is checked against the condition with the arguments in place of
  the parameters (also under a leading if on the parameters), and calls from
  outside are assumed to meet it. Some reports move to the calls rather than
  going away: `dht_friend_unlock`, `os_ev_remove`, `tox_event_pack`, and the
  dispatch tables, where each handler asserts the packet type of the slot it
  was registered for.
- A comparison of constants is decided, so a choice on one picks its side.
  That shows lossless group packets must be at most 500 bytes where
  `gcc_encrypt_and_send_lossless_packet` is called with a send array
  entry's length (3). The send and receive arrays share one struct and one
  function that fills it, so hic has one range for both.
- hic knows what the cmp header doesn't say. cmp calls the callbacks it's
  given, so they can't be null, and the reader and writer get as many bytes
  as cmp says. A function passed as a callback of one type takes the buffer
  lengths of that type.

The tree is at 163. Since then:

- A call that gives back a pointer it's given, moved on, is that pointer
  moved on, so `next_data - cur_data` is what `friend_save` wrote.
- A number times a constant is a linear sum when the relations between
  variables show it can't wrap (`cap * 2` where `cap <= count < 4096`). The
  same goes for any sum where the ranges alone allow a wrap but the
  relations rule it out.
- Nullability now sees the annotations on struct fields declared inside an
  `#ifdef`.
- `count += f(..., max_num - count)` keeps `count <= max_num`. When a
  variable is assigned a value computed from itself, hic keeps the bounds of
  that value that don't mention the variable.
- Loop counters may step by a variable that has the same value everywhere in
  one pass through the loop (`data += n; length -= n;`). If the size of a
  buffer on entry to a loop is written in terms of variables the loop
  changes, hic gives the size a fixed symbol, so it stays the same as they
  change.
- A loop over a few steps, as many as written, is written out, and a
  count may move twice as far as the loop around it: `num_nodes` in
  `do_ping_and_sendnode_requests` is at most twice the clients.

The tree is at 142.

`tox_options_set_savedata_length` is gone from the API. It let a client set
a length that doesn't match the savedata, and
`tox_options_set_savedata_data` already sets both. It stays for the 0.2
clients that still call it, in code neither tokstyle nor hic checks. hic now
pairs a field named `x_data` with `x_length`. An owned copy that some
function sets to nullptr while setting a non-zero length doesn't count as
having that length. The tree is at 139. Since then:

- A variable moved on by a sum stays related to the variable it came from,
  and an integer parameter that a function changes keeps a copy of the value
  on entry, so hic can relate the return value to the parameter.
- A choice of two numbers on a bool is a sum of them: `c ? a : b` is
  `b + (a - b) * c`.
- hic knows the structs from the operating system that toxcore uses, as the
  headers declare them: the IPv6 address and multicast request, and the
  Windows adapter list.
- The length of an interface list comes back from `ioctl` no more than it
  was given, and a number of bytes divided by the size of what's in them is
  at most as many as there's room for. That clears the broadcast address
  loop on Linux.
- A parameter declared `_Nonnull` isn't null where an assert only holds for
  null, so `pack_nodes` meets what `bin_pack_obj_array_b` asks of it.
- A null check of an element at an index read from memory
  (`handlers[plain[0]]`) holds until that memory or the table may change.

The tree is at 118. Since then:

- The event code generator reads the callback before it unlocks, so the
  callback can't change in between (`toxcore/events`, 2).
- A field a function adds to, then compares with a constant before the
  next store, is at most that constant (`comparedBounds`).
- hic takes a local table to be written before it's read, as toxcore does
  with its node lists. The elements keep the values stored in them.
- `group_delete` resets the chat to an empty constant, which tokstyle now
  counts as resetting it.
- Benchmarks no longer count as code that calls toxcore from outside.
- A callback gets the values stored with the callback, kept apart per
  place of the store. The callees given those values get a copy per call
  (`doc/project/callbacks.md`). A table of callbacks calls each callback
  only at the slots it was put in.
- A small function with a comment, or with asserts before it returns, is
  put in where it's called.
- Values stored with a callback can be below a count in the stored object.
  This holds later if the count only grows (`TCP_server.c` 1316).

The tree is at 98.

An assert on a flag (`assert(!watch->deleted)`, `assert(ret)`) is now
checked like a comparison of integers. A field used as a condition is
known to be set or clear past it, which only variables were. Before, hic
neither checked such an assert nor learnt from it. Five reports are
new, each a flag hic can't show: the watch a caller gives `ev_mod` or
`ev_del` isn't known to be one that wasn't deleted yet, `ev_run` isn't
known not to be running already, and a result in `group.c` isn't known
to be true.

A function may append pointers to a local array and count them. The count
starts at 0 and only grows by one right after a store to the element at it.
An element read below the count is then one of the pointers stored, so it
isn't null (`appendedLists`). The array has to be the function's own: a
local array or new memory, only indexed, compared with nullptr and given
back. hic also knows the most samples libopus finds in a packet.
`decode_audio_packet` now checks that number before it allocates.

The size check didn't look at the statements of a macro. A call of
`VALUE_MEMBER(data, temp->status)` was a call of something unknown, so the
`memcpy` in it went unchecked, and `friend_save` seemed to move `data` by
the 5 bytes of padding it skips outside the macros. hic now writes such a
call out as the statements of the macro, where the macro stores, moves a
pointer or reads through one (`writeOutMacros`). A macro that only calls
functions with its arguments, like the logging macros, stays a call. One
report is new: `friends_list_save` gives `friend_save` a buffer hic can't
show has room for each friend.

A cursor a loop moves by one record for each record it counts is so many
records on. hic kept counters apart that step by 1 or 2 each way round,
and now keeps any two where one moves a fixed number of times as far as
the other. A pointer given the result of a writer counts as moved by the
bytes the writer returns it past. `friends_list_save` stops at the number of
friends it made room for, and returns nothing where that many don't fit a
`uint32_t`.

A local declared with a call and tested right after is at most as much
more than an argument as the function returns, where the test leaves it at
least 0. `decrypt_data_symmetric` returns its length less the MAC, or -1.
The length of a copy is held against the callers as a sum of the
parameters where one bounds it, so the buffer `group_packet_unwrap` is
given has to hold the packet less its nonce, MAC and header.
`group_packet_unwrap` works its header length out once. The same goes for
the least a function returns, and for a function that passes the result
on as it is, so the length `handle_request` asserts holds.

## Where the tree stands (0)

The lifetimes check came after the steps above, and has its own document
(`lifetimes.md`). With it the tree had 248 reports, and it is at 0 now.
Each line was read with the C around it. The last column says how
far the cause is shown: read only, probed on the tree, or in a small file.
The counts are by cause, so a line that fits two causes is under the one
that has to go first.

| Cause                                               | Lines | Whose | Shown |
| --------------------------------------------------- | ----: | ----- | ----- |

"Whose" says who moves next. Lines marked hic need work in hic. No line
waits on a decision now.

The last line needed work in hic: the TCP connections of a chat after the
chats array moved (`tox.c` 1274). It went with five changes to hic, none
to the C:

- A call through the callback field of an object only reaches the
  handlers registered for its owner (`callbacks-by-object.md`). The TCP
  data of a group chat no longer reaches the handler of net_crypto.
- A caller keeps the name of an array a callee moved. The summary of the
  callee says the place still holds that array.
- An array a callee moves on one way and frees on another counts as moved.
- Memory a call gave one element is older once the index moves on. The
  next element may get its own from the same call.
- `create_new_group` returns the index of the chat it filled. The summary
  now names that element on the ways returning the index, so
  `gc_group_add` knows it deletes the chat just made.

Writing the cases for these found a fault hic missed. A variable kept a
pointer to the buffer of one element across a call freeing the buffers of
all elements. Two objects with the same last step and parents at different
indices counted as different. That's fixed, with a spec.

The last eight lines went with changes to the C on `array-params`. We
try the changes hic needs there before any of them goes to review:

- `gc_get_self_nick` no longer asserts that the nick has a length. It
  copies as many bytes as there are.
- `dht_addfriend` takes the lock before it counts the new friend, and
  fails where it gets none.
- `send_requested_packets` returns whether it worked and gives the count
  through a pointer, as a `uint32_t` like the numbers around it.
- `bs_list_add` takes the size of the data and refuses data shorter than
  an element.
- `ev_mod` fails when the watch is null. `ev_del` already returned then.
- The epoll backend skips a null pointer that `epoll_wait` gives back.
- `free_accepted_connections` frees the key list too: the keys go with
  the connections they index. hic lets the count of a buffer drop where
  the lookup table into it counts nothing. It now knows what a call
  leaves in a struct given by the address of a field. `bs_list_free`
  returns early on a null pointer, and hic leaves that return out here:
  an address is never null.

The ones about a watch, epoll and the lock can't fail as the code is. We
keep them on the branch to see what no reports looks like.

- Offsets and lengths: the element size in `bs_list_add`. The two lines
  in `create_forward_chain_packet` went. Nothing in toxcore sends a
  forward request yet, so no code hic is given runs that function or the
  three that call it. hic no longer checks a function that nothing calls
  or takes as a value, nor one that only such functions call
  (`trust.md`). hic took `chain_keys` to have `chain_length` bytes, as the
  names say, where it has that many keys of 32 bytes each. That comes
  back with the first caller. A copy from a buffer that a loop moves along
  (`keys + j * 32`, with `j` below a parameter) is now held against the
  callers as a sum of the parameters, as a copy outside a loop already
  was.
- Kept indices: the key list of the TCP server keeps indices of accepted
  connections (`kept-indices.md`). The backend of the event loop keeps
  each watch at the index the watch holds. `os_ev_mod` tests that index
  against the count, and gives it to `os_ev_set`, which writes `handles`
  or `pfds` at it. Those arrays have room for the capacity, and the count
  is at most that. hic now gives a static function a sum its callers show
  through a third number: the index is below the count, the count at most
  the capacity. The two lines in `os_event.c` went.
- Bounds of a field: the first peer of a group has a nick. The packets
  array of a connection holds at most its buffer. Each key in the list
  `key_list_contains` is given has 32 bytes. hic now holds the callers
  to the size the function needs behind each pointer in an array. A
  caller knows the size of every array stored in a local array of
  pointers. That line went. The total `ev_run` returns
  stays in an `int`: each batch adds at most 64, and the batches are at
  most the watches over 64, plus 1. hic now keeps a total at most so many
  times the counter of its loop, also through a loop inside, and knows a
  field divided by a number from the range the field is ever given. `ev_del`
  counts `watches_count` down without a test. hic now shows the count is
  at least 1 there: it's the number of watches `ev_add` made for that
  `Ev`, and every watch let go is one of them (`lifetimes.md`, idea 5).
  The line went.
- `foreach_ip_port` gave its callback a pointer to the count it returned.
  `route_to_friend` and `routeone_to_friend` are two plain loops now, and
  have no reports.
- The operating system: `epoll_wait` gives back the pointer a watch was
  added with. hic can't take that yet. With `struct epoll_event` declared,
  hic can't account for a watch read back out of it, and gives up on the
  fields of everything a watch leads to. The string `net_strerror_r` gives
  back is in the array it was given, so hic knows its length now.
- A flag for an earlier test: `load_savedata_tox` in `tox_new`. Checking
  such a function once for each value of the flag took 2 lines away and
  added 11, so it's not in hic. `tox_new` keeps the savedata as two
  pointers now, one for each kind, and the three lines went.
- Peers of a conference: `groupchat_disable_av` deletes the object of a
  peer only where clearing it in the conference worked. The line went.
- Places in freed objects: hic dropped a place left dangling where the
  object holding it was freed on another way (`lifetimes.md`, idea 2).
  With that put right, 17 lines came that the old rule hid. The pointer
  `moderation.self_secret_sig_key` of a chat points into the secrets of
  the same chat. `group_delete` frees the secrets of the entries leaving
  the array. A free keeps that with it now, also for callers, and a
  pointer into the memory of its own entry is spared: 11 lines went. The
  arrays of a chat's TCP connections were 5 lines, 3 of them where
  callers of `do_gc` saw the same places. The array of chats had several
  names in `do_gc`, and a free through one name marked the same field
  under another. Most of the names came from `mem_vrealloc`: hic took
  the result for new memory, not for the array moved (`lifetimes.md`,
  "Arrays that move"). That also hid a pointer freed before such a call
  and read after it. With it put right, the 5 lines went. One line is
  left, about `recv_partial` of those connections at
  `tox_iterate_internal`. A call hic can't see may change `c->chats`, and
  the array gets a new name at each such call. One line was in
  `send_pending_data`: the data of one node was taken for the data of
  the next. A field that only gets new memory, once for each, holds
  memory no other place of that field holds, and the line went.
- Asserts: 21 of the 58 lines before this step were asserts. hic reports
  an assert it can't show once and takes it as true after that, and a
  release build drops the assert. Eleven lines went when the asserts
  guarding an index, a length or a pointer became checks with an error
  return. Ten asserts were left, and each stood for an invariant hic would
  have to show. We came back to them at 29 lines. hic uses no assert
  of the ten for anything else: with one taken out, only the line of that
  assert goes.
  Keeping every assert in release builds costs nothing the benchmarks
  show, but makes a crash of each one. Three guard memory: no watch is
  left when an event loop is freed (`ev_kill`, `os_ev_kill`), and
  `ipport_cmp_handler` is given elements of the size of an `IP_Port`.
  Those stop the program in every build now, the way `LOGGER_FATAL`
  stops it. The
  asserts of `null_reader`, `null_writer`, `null_skipper` and
  `tox_event_pack` are gone, as those functions fail anyway. The
  fragments of a packet are sent with `GP_FRAGMENT`, not with the type of
  the entry and an assert that it's the same. A count of events other
  than the one read fails the load. Nine lines went. Two asserts are
  left: the nick of the first peer, and the lock token of a new friend.
- Platform code: `os_ev_reserve` grows `handles` under `#ifdef _WIN32`
  and `pfds` under `#else`, and hic took both as branches of one build.
  A function like that is now checked once for each build, with the
  fields that build has (`Desugar.splitBuilds`, `envBuilds`). The two
  lines went. A caller still sees both builds of what it calls as one.
- Windows: the four lines in `os_ev_wait` were not about AFD's answer.
  `AFD_Poll_Info` ends in `handles[1]` and is allocated with
  `sizeof(AFD_Poll_Info) + (n - 1) * sizeof(AFD_Poll_Handle_Info)` bytes.
  hic now gives the array `n` elements (`roomFor`), and knows `HeapAlloc`
  as an allocator. The lines went.
- Checks the code already made elsewhere. `rm_connection_index` tests the
  index of a link, `os_ev_remove` the index of a watch, and ten functions
  of the onion client the friend number. `handle_tcp_packet`, `os_ev_mod`
  and `onion_get_friend` make the same tests now, and `ev_run` returns -1
  where the loop is already running. Six lines went.
- `getaddrinfo`: hic knows `struct addrinfo` and `sockaddr_storage` now,
  and takes two things POSIX says (`trust.md`). The two lines at the copy
  in `sys_getaddrinfo` went.
- Asserts of the functions given to cmp: `null_reader`, `null_writer` and
  `null_skipper` start with an assert that the length is 0. hic took
  those asserts as given and checked them nowhere, as other code may call
  through cmp's function types too. A call through such a type now checks
  the asserts of every function the program gives as it. Three lines came:
  hic can't tell the writer of a packer from the writer of an unpacker.
  The three asserts are gone since (see Asserts above).
- Taken out of an array: `group_jbuf_read` reads a packet from an
  element, stores null there and returns the packet. hic now takes such a
  result as new to the caller, since no element holds it any more. Both
  lines in `groupav.c` went. `kill_accepted` kept copies of the watch and
  the socket of an entry over a call that wiped the entry. It kills the
  connection in place now, with the function every other path uses, and
  `del_accepted` is gone. That line went too.
- The IP type: `IP` got an enum for its type, and the tree went from 32
  to 101. hic had no size for an enum, so `sizeof(IP_Port)` had no upper
  bound, and 42 lines came where a buffer is sized with it. An enum is 4
  bytes now (`trust.md`), and those lines went. Another 21 lines were in
  `TCP_connection.c`. The functions there take an index as an `int` and
  got a `uint32_t`. The number of a connection turns into an `int`
  index in one place now, and `kill_tcp_relay_connection` is a static
  function that takes the index. Six lines were log lines that printed
  the type with `(int)ip->type`. Every store in the tree puts an
  enumerator there, but hic gives up on the fields of `IP`: structs
  holding one are copied as bytes, and others start as a list or a copy.
  The log lines print the type as an `unsigned int` now, and the six
  lines went.
- Arrays behind a typedef: the events now keep keys, and `tox.c` fills
  locals declared as `Tox_Public_Key key;`. The null check took such a
  local for a pointer, as the brackets are in the typedef: 54 lines. A
  variable or a field of a type named as an array is an array now. A
  parameter of one is still a pointer.
- `create_new_group`: `peer_add` made the TCP connection of a peer first,
  and killed it again where an allocation after it failed. hic took that
  kill as possible in `create_new_group` too, where the first peer has no
  connection. `peer_add` makes the connection after the allocations now
  and has nothing to undo. The three lines went.

## Waiting (62)

- #2979's TCP server indexes its queues with what it decodes from a watch's
  key, which only the server makes. hic now keeps the socket types apart.
  One report is left: the index of a confirmed connection, below a count
  that only grows while the watch exists (`TCP_server.c` 1182).
- Public getters that write into a buffer the client sized with a `_size`
  call (16). hic can treat the callee's need as the client's precondition,
  or the API gets sized variants. This is an API decision.
- Extern functions get no requirements (9): `onion_get_friend`,
  `onion_friend_get_gc_public_key_num`, `dht_friend_client`, `bs_list_add` and two test-only accessors index with a parameter their callers check. The same body as a
  static function is fine. hic would need to know it sees every caller,
  which is the closed-world question below.
- Windows `os_ev_run` indexes `regs` by the handle count AFD writes back
  (2). It's a fault if AFD packs its output; we need the AFD rules first.
- Platform code (4). hic sees the Windows, epoll and poll code of the same
  functions at once, so a field that only one of them has looks missing in
  the others. Checking the code of each platform as a separate build in one
  run, using the defines the `#if`s test, would remove 4. The other reports
  in `os_event.c` and `os_network.c` each belong to one platform. That needs
  a preprocessor over the parsed code, a copy of each such file per platform
  with the local names kept apart, and messages that name them as written.
  Later.

## Still guesses

These 21 reports have a cause that fits their shape, but the mechanism isn't
shown: `node_in_dht_lists` losing the friends pair (2), `onion_backup_nodes`
(1), the conference peer requirements through `get_group_c` (5), a parameter
assert (1), field ranges of header structs in group chats (5),
`bin_unpack_bin_max` (1), and division by a constant in util.c (4, the repro
and its rewrite both report). Each gets its own repro before its step
starts.

## Order

We start with step 1. Every hic bug in it is probed or reproduced, the
`pack_nodes` check is measured, it clears about an eighth of the reports,
and the hic bugs in it distort later measurements (the `sizeof` ranges show
up in three files). Then steps 2 to 6 in order, each measured on the tree and
the snapshot. The C track goes alongside, starting with the wrong contracts.

# Alternatives Considered

## Doing nothing

603 reports stay, with real faults among them (the os_event and list.c
ones were found this way). Nobody reads 603 reports, so new faults would
hide among them.

## Suppressing by pattern

Marking known patterns as fine would get to 0 quickly. It is unsound: the
os_event fault looks exactly like the safe count and capacity code next to
it.

## Changing the C wherever hic can't see

Faster for some groups, such as the BS_List invariants. It makes C worse to
suit a tool, and the next tool would want something else. We change C only
where the change is better C.

# Open Questions

- Modular `uint16_t` differences for sequence numbers (8): should an
  explicit cast back to the operands' type count as modular arithmetic?
- Closed world for internal headers: may hic assume it sees every caller of
  a function declared in an internal header? The 10 extern reports above
  depend on it.
- The public callback annotations (`conference_invite` cookie,
  `dht_nodes_response` ip) are part of the API: `_Nullable` or a non-null
  empty buffer?

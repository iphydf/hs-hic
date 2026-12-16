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

- Assign every report to a cause read from the C code, not guessed.
- Assign every cause to one fix: a hic feature, a hic bug fix, a C fault fix
  (with a failing test first) or a cleaner C change.
- Order the work by impact and dependencies.

Non-goals:

- Loosening hic to make reports go away. Safe over loose: a shortcut that
  drops a report without proving it is never a fix.
- Reshaping C around hic imprecision. If clean C is safe, hic must learn to
  prove it.
- Reports inside the cmp library. We will survey cmp separately (see below for
  a known cause).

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

- Every step must be sound on its own and prove any report removal.
- Add a failing spec before every hic bug fix.
- Add a failing test before every C fault fix.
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

The `pack_nodes` size check (40, C). `pack_nodes` computes its size with
`bin_pack_obj_array_b_size`, packs separately and returns the size without
checking against `length`. The adjacent `pack_ip_port` performs this check.
Adding the same check and handling `-1` from `pack_nodes` in `announce.c`
before advancing `p` removes 36 reports (3 also need the `sizeof` fix below).
The remaining 4 need `packed_node_size(net_family_tcp_ipv6())` evaluated as a
constant.

23 hic bugs (all probed or reproduced):

- Unscoped function matching: a local `in_list` in `DHT.c` shadows the static
  `in_list` in `ping.c` (3).
- Platform-dependent struct `sizeof` (`IP_Port`, `Node_format`) produces a
  range. Bare `sizeof(T)` matches on both sides, but scaling
  (`sizeof(Node_format) * 4`) or dividing bytes back into elements
  (`mem_alloc(sizeof(IP_Port))` yields 0 elements) breaks the relation (6).
- Non-null inference from `length >= 1` applies only to the parameter itself,
  not to derived pointers like `data + K` or copies (3).
- Locals written through out-parameters (`unpack(d, &con_id)`) lose even the
  declared type range. Consequently `con_id < count` implies no bound on
  `count` (2).
- Ternary range analysis must use the branch condition (2).
- Bitwise operators on constants return the full integer range instead of
  evaluating `GF_A | GF_B` (2).
- `abort()` doesn't end the path for nulls (1).
- Struct fields with enum types lack enum range bounds (1).
- `void *` allocations have no element size; void elements are bytes (1).
- Pointer arithmetic `data + a - b` should preserve buffer size like
  `data + (a - b)` (1).
- Retain the exact sum value when assigning an unsigned sum before an
  overflow check (`s = a + b; if (s < a)`) (1).

C faults (13 reports, plus three faults hic reports nothing for yet):

- `os_event.c` (Windows): `regs_capacity` increases before reallocating
  `h_events`. If realloc fails, subsequent adds write past `h_events`. This
  causes 11 reports; fixing the realloc alone will not clear all 11, because
  hic also needs `regs_count` bounded by `h_events` capacity (step 4).
- net_crypto.c: `new_connection_callback` is called without a null check.
  Product code always sets it; the fuzz and onion_client tests don't (1).
- `tox_events_load` should check `sys->mem` for null like `tox_new` (1).
- list.c `resize`: on a shrink, `data` shrinks first. `capacity` keeps the
  old value when the `ids` realloc then fails, and later adds write past
  `data`. This blocks the BS_List work in step 6.
- DHT.c `dht_addfriend`: when the key is already in the DHT, it takes a lock
  but never writes `*lock_token`. friend_connection keeps 0, so that lock is
  never given back. Master has the same code. We haven't shown yet that a
  peer can make it happen; the test comes first.
- `net_log.c` reads `buffer[0]` on a failed send even when length is 0. No
  caller sends 0 bytes today. Checking `res > 0` in `net_send_packet` (like
  `net_send`) resolves both issues.

## 2. Small features and Platform.hs (34)

- OS struct layouts and contracts in Platform.hs: `in6_addr`,
  `sockaddr_storage`, `getaddrinfo`'s `ai_addrlen` (10).
- Add contracts for opus result ranges (2), `qsort`/`bsearch` element sizes
  (4), `strrchr` (2), `recv`/`send` upper bounds (2) and `strlen(s)` bounds
  (1).
- Restrict `pthread_mutex_*` side effects to the mutex argument. Then
  `tox_unlock` preserves facts about the `Tox` struct (2).
- Bound buffer lengths by `PTRDIFF_MAX` divided by element size. Real lengths
  then prevent `n * 2 + 1` from wrapping (3).
- Preserve the upper bound when narrowing an unsigned integer (3).
- Preserve linear forms in conditions across value-preserving casts (1).
- Index paths that are themselves paths, `a[b[0]]` (1).
- Pair `x` with `num_x` anywhere in a parameter list (2). Infer closed
  function buffer/length pairs from call sites (1).

## 3. Through function pointers (41)

hic already resolves calls through function pointers to the functions used
as values of that type (`smTargets`). It carries only some summaries that
way today. The rest stop at the pointer:

- Check preconditions of function-pointer targets at every indirect call.
  This covers the `void *` array callbacks in `sort.c` and `bin_pack` (20).
  Direct checking is done, but these callbacks cast `void *` to a concrete
  element type before indexing. Because `void *` carries no element size, no
  preconditions are inferred. For `sort.c`, we now specialise functions
  receiving a static constant function table (such as `Sort_Funcs`) per
  table: we clone the function, devirtualise calls through the table and type
  `void *` according to the casts in the table. This cleared 12 reports in
  `sort.c`. The `bin_pack` callbacks remain.
- A function given by name to a call is now a table of one. `pack_nodes`
  gives `bin_pack_node_handler` to `bin_pack_obj_array_b`, so we check a
  copy of `bin_pack_obj_array_b` that calls the handler and takes the
  nodes as `Node_format`. We drop a copied static function once nothing
  calls it. This took the 3 index reports in the bin_pack callbacks. Now
  `dht_save` owes the count given to `pack_nodes`.
- Propagate parameter facts from indirect call sites to matching callbacks,
  such as `length >= 1` and `packet[0]` for packet handlers (8). Partly done:
  under a closed world, if a function address stays within typed
  function-pointer slots, only compatible pointer types can invoke it.
  Indirect calls then propagate argument facts to every target and verify
  every target precondition. We track target sets by the destination pointer
  types (merging across assignments between types, or falling back to all
  matching prototypes on untyped escapes). Struct fields count as externally
  visible only when the struct is visible to other translation units. This
  cleared 9 reports. Remaining: `pack_group_announces` needs
  `offset <= response_size` from the caller, plus `tox_events.c:117`.
- Propagate return upper bounds and allocated buffer sizes through the
  Network vtable (9). Done: return upper bounds now cross indirect calls.
  Out-parameter buffers now inherit the returned element count, including
  through forwarding wrappers. Passing an address to an indirect call only
  marks an escape if a possible target retains that address. Bounding the
  second loop in `sys_getaddrinfo` (a bug that wrote past the array when more
  addresses arrived than the first loop counted) cleared 22 reports,
  including the `net_getipport` array and `reassemble_packet` payload.
- Remaining items need object sensitivity: pairing cmp contexts with readers
  (3) and tracking `BS_List` comparator sizes (1). These come last.

This requires a closed set of call targets, matching the existing assumption
for `smTargets`.

## 4. Facts about fields (98)

- Track field postconditions relative to entry values: `s->count` increases
  by 4 after a successful `alloc_new_connections(s, 4)`, a non-null return
  from `get_tcp_connection(n)` implies `n < count` and out-array length
  equals the returned count (31). Done: hic now records field updates on
  success paths and argument/field implications of non-null pointer returns.
  Wrapper functions returning a callee result directly now forward that
  result unchanged. Field ranges tighten when all stores stay within bounds,
  which caught that `shared_key_cache_new` never stored `timeout` (evicting
  every key within a second). This cleared 37 reports plus 3 in
  `os_ev_commit_add` (`os_event.c`).
- Relate struct fields beyond count and capacity:
  `sent < length <= sizeof last_packet`, `end - start <= size` in
  `Packets_Array`, `queue`/`size` in the jitter buffer and sound field ranges
  for header-defined structs (35). Done: hic pairs buffers with counts from
  struct constructors (jitter buffer, 3), bounds `sent` by the matching
  length field (`TCP_common`, 6) and tracks `capacity` in `list.c` `resize`
  (4). Constructed pairs require every count update to update the buffer too,
  so `savedata_length` in `tox_options` stays unpaired. Remaining:
  `Packets_Array` belongs with step 5 loop counters, because both reports
  need loop bounds. Header-struct field ranges only reach the
  `group_connection.c` asserts through `group_packet_unwrap` and the network
  layer (still unverified).
- Post-construction non-null invariants: `tox_new` checks `tox->sys.*` and
  nothing stores null there later; callback userdata is non-null whenever the
  callback is set (16). Not started. `toxav.c` includes the `Tox` header and
  reads `tox->sys.mem`. External code unseen by hic could also mutate `Tox`,
  so this requires either including `toxav` in the analysis unit or defining
  rules for external writes.
- Field-relative preconditions in remaining cases (16). hic already infers
  static-function preconditions like `k < p->num` and checks callers. Done:
  calls now propagate callee count references back to callers, carrying
  `g_c->chats[n].num_peers` bounds from `addpeer` to `setnick` callers (5)
  and propagating the index returned by `m_addfriend_norequest` (4). Ternary
  assignments (`v = c ? a : b`) now preserve branch conditions, so
  `cap == 0 ? 8 : cap * 2` stays above the count (`os_event.c`, `group.c`).
  Remaining: the `TCP_server` loop (2) needs callee stores treated as caller
  modifications. A prototype added 10% allocation without clearing reports
  because the epoll caller passes an unbounded index until #2979.
  `node_in_dht_lists` (2) loses `num_saved_friends <= dht->num_friends` in
  the loaded-nodes loop because loop heads currently preserve entry facts
  only for scalar variables.

So far this step took the tree from 475 to 410.

## 5. Loops, local arrays and the rest (92)

- Counters bounded by their loop: `count <= i` in filter loops, counters
  accumulated against a symbolic bound, and inequality chains that survive
  each step alone but not three at once (44). `tcp_copy_connected_relays`'
  `copied <= i` alone accounts for 5 reports in three files.
- Ranges and nullness of values stored in local arrays (14).
- Remaining items (34): inline getters as field expressions
  (`tox_events_get_size`, repeated `tox_options_get_savedata_data` calls),
  pointer differences, non-aliasing parameters across call sites (currently
  writing through `data` invalidates `topic_info->length`; a local copy
  clears all 3 reports), pointer-iteration loops, `switch` value narrowing
  after returning cases, small pure helpers like `max_s32`, parameter asserts
  as caller preconditions and two parked items (string termination for one
  assert, lock-token bit sets).

Completed in step 5:
- Track sums of loop counters that never grow across iterations
  (`k = left_start + li + ri` in `sort.c` merge), plus initial values.
- Track multiplicative updates (`size = 2 * size`).
- Track values stored in local arrays.
- Inline small pure helpers like `min_u32` as return expressions.
- Infer linear parameter-sum preconditions for static functions via
  Fourier-Motzkin elimination and prove buffer lengths the same way.
- Skip unreachable static functions.

These changes brought the tree down to 380 reports.

## 6. Stored indices and strides (59)

- Indices stored in one structure are valid in another: the ids in a
  BS_List are below `num_friends`, and `connections[].index` is valid. This
  is a relational invariant across structs (31).
- Product sizes: `data` in `BS_List` contains `capacity * element_size`
  bytes, and `shared_key_cache` indexes `bucket * keys_per_slot + i` into
  `256 * keys_per_slot` keys (28).

These are the hardest and come last in the hic track. The list.c fault in
step 1 has to be fixed first, or the invariant is false.

Completed in step 6: all but 1 report in `list.c`.

- C: `find` now uses standard lower-bound search, returning a boolean and
  writing the index through an out-pointer instead of using `~i` and `int`
  conversions. `bs_list_free` leaves an empty list and `resize` asserts a
  non-zero size.
- hic: propagate division facts after loop joins and at all check sites
  rather than only inside the fixpoint. Extend Fourier-Motzkin elimination to
  allow a variable up to twice per sum so loops still converge.
- hic: record exit postconditions on written memory locations relative to
  other fields (`*index < list->n` when `find` returns true), including calls
  through local addresses or inside conditions.
- hic: strides. Byte buffers allocated with a struct field as element size
  (`mem_vrealloc(mem, p, n, list->element_size)`) carry that stride count.
  Pointer offsets and lengths of `s * n` bytes verify against the stride
  count; other accesses treat the size as unknown. Stride changes recheck
  paired fields, and all pairs sharing a length (`data` and `ids` with
  `capacity`) remain valid after calls.
- hic: lookup tables. Integer array fields storing indices (like `ids` in
  `BS_List`) form lookup tables. By analysing `list.c`, hic identifies
  inserters (`bs_list_add`), pure copiers and lookups returning stored values
  or negative sentinels (`bs_list_find`, `onion_friend_num`). If a lookup
  result indexes a buffer in the same struct (`onion_c->friends[friend_num]`),
  hic requires every inserted value to be in bounds, forbids shrinking that
  buffer and restricts table aliasing to known-safe functions. Lookup results
  are then proven in bounds, assuming table elements are written before being
  read.

The tree is at 258. onion_client's `handle_dhtpk_announce` is clean.
TCP_server has one new report in place of 3: when the last connection
goes, `free_accepted_connection_array` sets the count to 0, and hic can't
show the key list is empty by then. That needs the list's count tied to
`num_accepted_connections`, and waits on #2979.

list.c has one left: `bs_list_add` copies `list->element_size` bytes from
`data`, a parameter nothing says has that many. onion_client.c:177 is the
same kind: `onion_get_friend` indexes with `friend_num` and nothing says
it's below `onion_c->num_friends`. Both require checking one argument against a field of another parameter. `find` doesn't yet leave its index
at most `list->n` where it doesn't find the data, which the tree doesn't
need.

## 7. Clearer C (141)

Each of these is a C change that reads better on its own, and none is
shaped to hic.

- Wrong contracts (28): `_Nonnull` where null actually arrives (empty peer
  filenames, `tox_hash(NULL, 0)`, functions checking null internally),
  `_Nullable` where null is impossible, fixed-size arrays like `[_Nonnull 2]`
  in `net_pack_u16` and annotations for cmp context fields (which would also
  clear most cmp reports).
- One type per number (31): -1 sentinels stored in `uint32_t`, friend
  numbers as `int` in one place and `uint32_t` in the next, error codes
  converted before they're checked, and implicit `uint16_t` wraps written
  as casts.
- Missing or misplaced checks (28): a write before the length check, a
  missing null check present in sibling functions, `i < result` on the second
  `getaddrinfo` walk, capping `n` in `BS_List` and accepted connections in
  `TCP_server` (removing 6 reports) and converting AFD `handles[1]` to a
  flexible array.
- Writers sized by a separate `*_size` function (54): the save chain
  (Messenger, conferences, DHT, groups), `create_forward_chain_packet` and
  the like. Passing the length down, or writing through bin_pack, makes the
  bound part of the code. This is the biggest C item and touches the save
  format code, so it needs its own design.

Completed first: the small contract, check and integer-type changes (16
edits), reducing the tree from 380 to 358. Declaring `net_pack_u16` and
similar helpers as writing `sizeof(T)` bytes added 5 caller reports that hic
could not previously check. Several items belong in hic instead: asserts true
by construction (fake DHT friends, the `group_connection` ring buffer),
`SIOCGIFCONF` length (a `Platform.hs` rule), a loop store guarded by `n < K`
and a condition on `data[1]` that fails to narrow. Deferred to separate
steps: unified types for onion friend numbers and TCP connection numbers, the
save writers, cmp annotations and `Ev` `user_data` with #2979.

Since then, TCP connection numbers use `int` everywhere (354). Save-chain
writers now accept explicit buffer lengths: state-plugin savers take buffer
length and return bytes written, `messenger_save`, `dht_save` and
`conferences_save` accept lengths and DHT gather tracks capacity. The
serialised savedata format is byte-for-byte unchanged. Teaching hic that
`state_write_section_header` returns the advanced parameter pointer brought
the tree to 328. Remaining writer issues are in hic: tracking a pointer saved
before a cursor-advancing loop (`save_conf` count), pairing arrays with
capacities in struct initialisers and public `tox_get_savedata` (pending API
design). Onion friend numbers also need a hic change to prove
`num_friends < INT32_MAX` after `onion_addfriend`.

hic now inlines small functions returning integer expressions over parameters
and fields (`saved_peer_size`, `forward_chain_packet_size`) at call sites
while retaining the function summary. With this, `create_forward_chain_packet`
accepts a packet length parameter, bringing the tree to 325.

The public getters that wrote into a buffer the client sized with a `_size`
call now take the buffer's size, under the same names, and fail with
`TOO_SMALL` instead of writing past it: `array-params` is 0.3.0. The
internal functions behind them take sizes too. Code written for 0.2 still
compiles: a section at the start of `tox.h` that tokstyle, apigen and hic
don't read picks the 0.2 form when a function is called with its 0.2
arguments, and the old names stay as aliases. Constants say `_SIZE` for a
fixed size and `MAX_..._LENGTH` for the most a varying length can be, and
lists are counted (`friend_list_count`). The tree is at 308. Previously hic recognised only the 0.2 log callback name, treating logging
functions as arbitrary mutators; now hic recognises both names.

A `Tox` instance now stores non-null `mem`, `rng` and `ns` interface fields
directly. Previously `Tox` stored the caller-supplied `Tox_System`, where
optional fields can be null, causing nullable-field warnings even after
`tox_new` validated them. Both `tox_new` and `tox_new_testing` validate and
forward the interfaces while `tox_get_system` still returns the system struct.
In hic, storing a pointer in a `void *` struct initialiser field now behaves
like an assignment rather than a raw byte-write alias, preventing spurious raw
`void *` conversions. The tree is at 248.

Smaller hic changes since (all with specs):

- A small function's choice of two (`max_s32(0, n)`) is what it's given
  where it's called: arguments of an integer type holding the same
  numbers (an `int` for an `int32_t`) and calls of other such functions
  count, and a side that is one side of the condition is bounded by the
  other.
- Narrow switched values to case labels inside each branch and exclude all
  case labels after a switch lacking a default. Subtract chained exclusions
  (`!= -1 && != -2`) from range endpoints in any order.
- `strchr` and `strrchr` find at least the terminator after a character
  that isn't it.
- Track pointers advancing alongside a loop counter so the combined offset
  preserves the loop-entry sum.
- Propagate boolean variables holding comparisons (`const bool is_new = n <= 5;`)
  at branch sites while the compared operands remain unchanged. Accept
  constants as arguments when the value fits the parameter type.
- Give string literals a minimum size of characters plus NUL terminator,
  including `#define` strings cast to byte pointers.

After rebasing `array-params` onto #2979, 230 reports remained. Subsequent
changes:

- Pair arrays allocated with the same count as another counted array
  (`TCP_server` listening watches). Pair buffers allocated from a capacity
  field with the matching length field (`recv_partial_wanted`,
  `recv_partial_length`).
- Alias nullability between local copies and source locations
  (`IP_Port *ips = *root;`) until either mutates. Allow forwarding caller
  out-parameters and propagate non-null postconditions from callee null
  checks.
- Mark local pointer arrays as non-null when filled exclusively by calls
  writing non-null elements.
- Confine byte-write effects to target buffers: advancing a parameter pointer
  stays within that parameter, calls never mutate string literals, libc and
  libsodium functions mutate only output parameters and fields holding fresh
  allocations never alias other memory. Previously any of these invalidated
  every copied struct.
- Couple callback and userdata nullability when every setter call supplies a
  non-null userdata alongside a non-null callback.
- Treat a function call compared against a variable in a condition like a
  stored local, comparing the return value against known bounds of that
  variable.
- Preserve signed values when comparing pointer differences against unsigned
  limits on platforms where both types have equal width.

- A function only given to `qsort` to compare with gets elements of the
  size `qsort` is given.
- Preserve upper bounds through widening when a loop increments a counter by
  1 only while below a limit.
- Inline pure field-getter functions as the underlying parameter field
  expression at call sites.

One new report is a real one: `load_unpack_topic_info` stores the saved
length before reading the topic, so a failed read leaves `length` up to
65535 with 512 bytes of topic. The tree is at 193.

Property testing uncovered two lattice bugs in the type system: `nullptr_t`
acted as a subtype where exact pointer equality was required, and joining
with `nullptr_t` succeeded where meet failed, making joins order-dependent.
Both operations now agree with meet.

On the C side, #2979 annotates the TCP server event-handler userdata and the
`Tox` event loop as `_Nonnull`, matching the rest of toxcore. TCP connections
now initialise userdata and connection numbers at creation time rather than on
connect. Friend connection status uses `Connection_Status` consistently end to
end. `tox_dispatch.h` now marks dispatched events read-only for callbacks,
which hic trusts as an API contract. Reports dropped to 172.

`load_unpack_topic_info` now keeps the length only once the topic is read.
On the hic side:

- Leading parameter asserts now act as function preconditions. The function
  may rely on the assert. Every call in the program is checked against the
  condition with the arguments in place of the parameters (also under a
  leading if on the parameters), and calls from outside are assumed to meet
  it. Some reports move to the calls rather than going away:
  `dht_friend_unlock`, `os_ev_remove`, `tox_event_pack`, and the dispatch
  tables, where each handler asserts the packet type of the slot it was
  registered for.
- A comparison of constants is decided, so a choice on one picks its side.
  That shows lossless group packets must be at most 500 bytes where
  `gcc_encrypt_and_send_lossless_packet` is called with a send array entry's
  length (3). Send and receive arrays share a struct and filler function,
  giving both a single combined range in hic.
- hic knows what the cmp header doesn't say. cmp invokes the supplied
  callbacks (so they cannot be null) and passes the requested byte counts to
  the reader and writer. A function passed as a callback of one type takes
  the buffer lengths of that type.

The tree is at 163. Since then:

- Track functions returning an advanced input pointer so `next_data - cur_data`
  reflects the bytes `friend_save` wrote.
- A number times a constant is a linear sum when the relations between
  variables show it can't wrap (`cap * 2` where `cap <= count < 4096`). This
  applies to any sum where relational facts rule out wraparound despite wide
  individual ranges.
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
- Unroll small fixed-count loops and allow counters advancing at up to twice
  the outer loop index (`num_nodes` in `do_ping_and_sendnode_requests` stays
  within twice the client count).

Reports dropped to 142.

We removed `tox_options_set_savedata_length` from the API because clients
could set mismatched lengths while `tox_options_set_savedata_data` already
sets both. Legacy 0.2 compatibility code still exposes it outside tokstyle and
hic checks. hic now pairs `x_data` fields with `x_length`, rejecting pairs
where any function sets the pointer to null alongside a non-zero length.
Reports dropped to 139. Since then:

- Preserve relations when advancing a variable by a sum, and snapshot mutated
  integer parameters on entry to relate return values to initial inputs.
- Represent boolean ternary selection as a linear expression: `c ? a : b`
  becomes `b + (a - b) * c`.
- Model OS structs used by toxcore directly from headers: IPv6 address,
  multicast request and the Windows adapter list.
- Bound `ioctl` interface-list output lengths by the input size, and bound
  byte counts divided by element size by buffer capacity. This clears the
  Linux broadcast address loop.
- Treat `_Nonnull` parameters as non-null when ruling out null-only assert
  paths, satisfying `bin_pack_obj_array_b` preconditions in `pack_nodes`.
- Preserve null checks on indexed memory loads (`handlers[plain[0]]`) until
  either the index memory or the table changes.

The tree is at 118. Since then:

- Read the callback before unlocking in the event code generator to prevent
  races (`toxcore/events`, 2).
- Bound incremented fields by any constant comparison performed before the
  next store (`comparedBounds`).
- Assume local tables are written before being read (matching toxcore node
  lists) and preserve stored element values.
- Reset chats to an empty constant in `group_delete`; tokstyle now recognises
  this reset.
- Exclude benchmarks from external toxcore callers.
- Track callback userdata per registration site and specialise callees
  receiving those values (`doc/project/callbacks.md`). Dispatch callback
  tables only to slots where each callback was registered.
- Inline small functions even if they contain comments or leading asserts.
- Preserve bounds between callback userdata values and monotonic counts in
  the stored object (`TCP_server.c` 1316).

Reports dropped to 98.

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

Previously the size check skipped macro bodies. Calls like
`VALUE_MEMBER(data, temp->status)` looked opaque: the internal `memcpy` went
unchecked, and `friend_save` appeared to advance `data` only by the 5 padding
bytes outside macros. hic now expands macros that store, read through or
advance pointers (`writeOutMacros`). Pure call-forwarding macros such as
logging macros remain unexpanded. This added 1 report: `friends_list_save`
passes `friend_save` a buffer that hic cannot yet prove has room per friend.

Track loop cursors advancing by a fixed record stride per counted item
(generalising 1:1 and 1:2 step ratios to any constant multiple). Treat
pointers assigned from writer return values as advanced by the returned
offset. `friends_list_save` now stops at the allocated friend capacity and
returns early if the count exceeds `uint32_t`.

For a local initialised from a call and immediately checked for
non-negativity, propagate the callee upper bound relative to the arguments
(`decrypt_data_symmetric` returns length minus MAC, or `-1`). Propagate
bounded copy lengths to callers as linear parameter sums, requiring the
`group_packet_unwrap` buffer to fit the packet minus nonce, MAC and header.
`group_packet_unwrap` now computes header length once. The same propagation
handles lower bounds and direct return forwarding, proving the length assert
in `handle_request`.

## Where the tree stands (0)

The lifetimes check came after the steps above, and has its own document
(`lifetimes.md`). That check started at 248 reports and is now at 0.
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
- Preserve caller array identities across relocating callees via callee
  summaries indicating the location still references the same array.
- An array a callee moves on one way and frees on another counts as moved.
- Memory a call gave one element is older once the index moves on. The
  next element may get its own from the same call.
- Record the initialised chat index in `create_new_group` return summaries so
  `gc_group_add` knows it deletes the newly created chat.

Writing the cases for these found a fault hic missed. A variable kept a
pointer to the buffer of one element across a call freeing the buffers of
all elements. Two objects with the same last step and parents at different
indices counted as different. That's fixed, with a spec.

The last eight lines went with changes to the C on `array-params`. We
try the changes hic needs there before any of them goes to review:

- `gc_get_self_nick` no longer asserts that the nick has a length. It
  copies as many bytes as there are.
- `dht_addfriend` acquires the lock before incrementing the friend count and
  fails if locking fails.
- `send_requested_packets` returns a success boolean and writes the
  `uint32_t` count through an out-pointer.
- `bs_list_add` takes the size of the data and refuses data shorter than
  an element.
- `ev_mod` fails when the watch is null. `ev_del` already returned then.
- The epoll backend skips a null pointer that `epoll_wait` gives back.
- `free_accepted_connections` frees the key list too: the keys go with
  the connections they index. hic allows shrinking a buffer count when the
  associated lookup table is empty. It now knows what a call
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
  each watch at the index the watch holds. `os_ev_mod` checks the index
  against the count before calling `os_ev_set`, which indexes `handles` or
  `pfds`. Those arrays are sized to capacity, and the count never exceeds
  capacity. hic now infers transitive caller bounds for static functions
  (index below count and count at most capacity). The two lines in
  `os_event.c` went.
- Bounds of a field: the first peer of a group has a nick. A connection
  packets array never exceeds the buffer capacity. Each key in the list
  `key_list_contains` is given has 32 bytes. hic now holds the callers
  to the size the function needs behind each pointer in an array. A
  caller knows the size of every array stored in a local array of
  pointers. That line went. The total `ev_run` returns
  stays in an `int`: each batch adds at most 64, and the batches are at
  most the watches over 64, plus 1. hic now keeps a total at most so many
  times the counter of its loop, also through a loop inside, and knows a
  field divided by a number from the range the field is ever given. `ev_del`
  counts `watches_count` down without a test. hic now proves
  `watches_count >= 1` because `ev_add` tracks watches allocated for that
  `Ev` and `ev_del` removes one of them (`lifetimes.md`, idea 5). The line
  went.
- `foreach_ip_port` gave its callback a pointer to the count it returned.
  `route_to_friend` and `routeone_to_friend` are two plain loops now, and
  have no reports.
- The operating system: `epoll_wait` gives back the pointer a watch was
  added with. hic can't take that yet. With `struct epoll_event` declared,
  hic can't account for a watch read back out of it, and gives up on the
  fields of everything a watch leads to. Because `net_strerror_r` returns a
  pointer into the supplied buffer, hic now knows the string length.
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
  pointer into the memory of its own entry is spared: 11 lines went. Chat TCP
  connection arrays accounted for 5 lines, including 3 where `do_gc` callers
  saw aliased locations. The array of chats had several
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
- Asserts: 21 of the 58 lines before this step were asserts. hic reports an
  unproven assert once and assumes it afterwards, whereas release builds omit
  asserts. Eleven lines went when the asserts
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
- `getaddrinfo`: hic now models `struct addrinfo`, `sockaddr_storage` and two
  POSIX guarantees (`trust.md`), clearing the 2 copy reports in
  `sys_getaddrinfo`.
- Asserts of the functions given to cmp: `null_reader`, `null_writer` and
  `null_skipper` start with an assert that the length is 0. hic took
  those asserts as given and checked them nowhere, as other code may call
  through cmp's function types too. A call through such a type now checks
  the asserts of every function the program gives as it. Three lines came:
  hic can't tell the writer of a packer from the writer of an unpacker.
  The three asserts are gone since (see Asserts above).
- Taken out of an array: `group_jbuf_read` reads a packet from an
  element, stores null there and returns the packet. hic now treats that
  return value as fresh because no array element retains it. Both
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

- In #2979, the TCP server indexes queues using values decoded from
  server-created watch keys. hic now distinguishes the socket types. One
  report remains for confirmed-connection indices bounded by a count that
  never shrinks while the watch lives (`TCP_server.c` 1182).
- Public getters writing into buffers sized via `_size` calls (16). Either
  hic treats the callee bound as a caller precondition or the API adds sized
  variants (pending API decision).
- Extern functions get no requirements (9): `onion_get_friend`,
  `onion_friend_get_gc_public_key_num`, `dht_friend_client`, `bs_list_add` and two test-only accessors index with a parameter their callers check. The same body as a
  static function is fine. hic would need to know it sees every caller,
  which is the closed-world question below.
- Windows `os_ev_run` indexes `regs` by the handle count AFD writes back (2).
  If AFD packs output handles, this is a bug; we need to verify AFD semantics
  first.
- Platform code (4). hic sees the Windows, epoll and poll code of the same
  functions at once, so a field that only one of them has looks missing in
  the others. Checking the code of each platform as a separate build in one
  run, using the defines the `#if`s test, would remove 4. The other reports
  in `os_event.c` and `os_network.c` each belong to one platform. That needs
  a preprocessor over the parsed code, a copy of each such file per platform
  with the local names kept apart, and messages that name them as written.
  Later.

## Still guesses

For 21 reports the cause matches the pattern, but we have not verified the
mechanism yet: `node_in_dht_lists` losing the friends pair (2),
`onion_backup_nodes` (1), conference peer preconditions through `get_group_c`
(5), a parameter assert (1), header-struct field ranges in group chats (5),
`bin_unpack_bin_max` (1) and constant division in `util.c` (4, where both the
repro and rewrite report). We will write a repro for every item before
starting that step.

## Order

We start with step 1. Every hic bug there is probed or reproduced, the
`pack_nodes` check is measured, step 1 clears about an eighth of all reports
and those bugs distort later measurements (`sizeof` ranges affect three
files). Steps 2 to 6 follow in order, measured on both the tree and the
snapshot. The C track runs in parallel, starting with wrong contracts.

# Alternatives Considered

## Doing nothing

All 603 reports remain, hiding real faults (including the `os_event` and
`list.c` bugs). Because nobody reads 603 reports, new faults go unnoticed.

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
  depend on this decision.
- The public callback annotations (`conference_invite` cookie,
  `dht_nodes_response` ip) are part of the API: `_Nullable` or a non-null
  empty buffer?

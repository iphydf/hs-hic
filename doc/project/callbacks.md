---
title: Values stored with callbacks
authors: iphydf
first_proposed: 2026-12-02
last_revision: 2026-12-02
state: DRAFT
---

Propagates stored callback arguments and dispatch table slots as facts in hic.

# Objective

C code often hands a function to some other code that calls it later,
together with data and a key. The event loop calls a socket's handler with
the key the socket was added with. A packet table calls the handler in slot
`b` for packets starting with `b`. The callback depends on this: it indexes
an array with the key, or asserts the first byte of the packet. hic only sees
a call through a field of some object, knows nothing of the arguments, and
reports every use.

## Goals

-   Propagate stored values to callbacks when hic sees every store to those
    fields. Trust nothing else.
-   Separate values from distinct registrations when merging loses precision
    (for example, a socket type paired with its index).
-   Restrict table-dispatched callbacks to the slots where they were
    registered.

## Non-goals

-   Facts about the life of an object across calls, such as a watch that
    was added and not yet deleted (`os_event.c` 286, 296 and 338). That is a
    protocol, not a value stored with a callback. It gets its own design.
-   Callbacks registered by clients through the public API. hic doesn't see
    those stores and keeps treating these calls as before.

# Background

For indirect calls, hic only propagates values passed by every call through
that pointer type (`envThrough`, `envGiven`). Because the event loop invokes
`watch->handler(watch->obj, watch->key, events)`, `key` can be any
`uint32_t`. `handle_tcp_server_event` in `TCP_server.c` therefore cannot
prove queue indices safe.

The TCP server packs the socket type and a queue index into the key
(`tcp_socket_key`), and the handler decodes both. This leads to the following
reports in the tree:

-   `TCP_server.c` 1091, 1130, 1286 and 1292 index the incoming and
    unconfirmed queues (256 each) with an index from the key.
-   `TCP_server.c` 1266: an assert on the socket type after the state
    machine, which holds for the types the server registers.
-   `TCP_server.c` 1316 (2): the listening socket index, below a count that
    is only set when the server is created.
-   `TCP_server.c` 1182: confirmed connection index bounded by a count that
    never shrinks while the watch exists.

The handler in slot `NET_PACKET_CRYPTO` of `packethandlers` asserts
`data[0] == NET_PACKET_CRYPTO`. In `network.c` 306, the call goes through
`packethandlers[data[0]]`.

The plan in `doc/project/toxcore.md` lists the TCP server keys as waiting
for hic to keep facts apart by the value of a small variable like the type.

# Requirements

-   Safety: hic only counts a value as stored with a callback when it sees
    every store to the fields involved. A store of the value alone, like the
    one in `ev_mod` that sets the key of a watch, counts for every callback
    the objects of that struct may hold.
-   Precision per callback: values stored with one handler say nothing about
    another handler of the same type.
-   Cost: toxcore registers few callbacks per handler (four socket types in
    the TCP server). We analyse the callback per socket type instead of per
    call site.

# Design Ideas

## 1. Stored together

A struct pairing a function pointer field with adjacent data fields forms a
registration. If a setter stores parameters into these fields on one object
(like `ev_add` storing `handler`, `obj`, and `key`), hic summarises the
field-to-parameter mapping. Each call passing a known handler `g` records
the sibling arguments for `g` in caller terms (such as a range or
`(type << 24) | index`).

A store of the other fields alone, like `watch->key = key` in `ev_mod`,
counts for every function stored in the handler field of that struct
anywhere. An object of the struct filled in any other way (`memcpy`, raw
bytes) makes the registrations of the struct unknown, the same way fields
given bytes are unknown today.

Unseen code can call callback setters like `networking_registerhandler` from
the bootstrap daemon. External code can only pass visible functions, and hic
already assumes nothing about indirect calls for those function types. For
internal callbacks checked by hic, every store is visible.

## 2. Called with the stored values

At a call `x->handler(x->obj, x->key, ...)`, with both fields read from the
same object and not changed in between, each function the handler may be
gets the values stored with it instead of the facts at the call site. This
goes through `envGiven`, like a closed function that gets the arguments its
callers pass: the registrations stand in for calls hic can't see.

## 3. Alternatives kept apart

When a function has at most four registrations, hic tracks them as separate
alternatives. Each alternative stores parameter facts. We analyse the
function once per alternative and report any fault found. Merging TCP server
keys into one range loses which queue an index targets. Separating them
makes `type = key >> 24` constant per alternative and bounds each index to
its queue.

With more than four alternatives, hic merges them like today.

Alternatives must also propagate into callees. The TCP handler passes `type`
and `index` to the static function `read_tcp_connection`, which would
otherwise merge values from all callers before calling `do_incoming` and
`do_unconfirmed`. Static functions called with alternative values therefore
receive up to four per-context analyses planned from the call graph.

After collecting registrations, hic plans function copies:

-   A callback receives one copy per registration site (calls storing the
    handler with values, calls storing values alone, or direct field
    stores) when there are two to four sites. Each copy uses that site's
    values for written fields and merged values for other fields.
-   A static function called directly from a copy with arguments derived
    from those parameters receives one copy per caller copy, up to four
    total. Callees beyond that depth receive merged values. For the TCP
    server this suffices: `do_incoming` is only called from the incoming
    copy of `read_tcp_connection`, where the index is below 256.
-   If a function has copies, those copies emit diagnostics and propagate
    facts to callees, while the base function provides the summary for
    callers. We deduplicate identical diagnostics by source location.

Each copy costs one extra analysis and we cap copies at four.

## 4. Slots

A table of structs with a function field, filled with
`table[b].function = g` directly or through a function taking `b` and `g`
(like `networking_registerhandler`), records `b` as a slot of `g`. At a call
`table[x].function(...)`, hic checks each possible function with `x`
narrowed to the slots of that function. The assert on `data[0]` then holds
where `x` is `data[0]`.

We track slots per table struct, because an unnamed function pointer
parameter can occupy any slot in its own table without polluting other
tables. Calls often use a local element pointer
(`handler = &net->packethandlers[data[0]]`). hic records the index when
creating that pointer until the index or pointer changes.

## 5. Bounded by the object stored with them

A value stored with a callback can be bounded by a field of the object
stored with it. The TCP server adds a watch for each listening socket with
the index `i` in the key, where `i` is below `num_listening_socks` of the
server it stores as the object. The handler indexes `listening_socks`, which
has that many sockets, with the index from the key.

At callback registration calls, hic records known linear sums relating
stored values to fields of the stored object. At indirect calls through
that object, candidate callbacks receive these sums over their parameters
just like static callees (`envGivenSums`). We apply a sum only if every store
site for those fields satisfies it. For a copy (step 3), this covers the
copy's site plus any unplanned sites. Stores to unrelated watch fields
(like the backend index) are ignored.

We can use a sum at the call site if nothing modifies the involved fields
in between:

-   The object field is only ever stored together with a callback.
    Otherwise the key may be about another object.
-   Each field of the object in the sum only grows. Every store adds a
    number of at least 0 to the field without wrapping, nothing takes the
    address of the field, and no object holding the field is assigned as a
    whole or given bytes. A sum keeps such a field only where the value is
    below the field (a coefficient above 0).

The TCP server needs two smaller pieces too:

-   When bit ranges do not overlap, `(type << 24) | i` and `key & 0xffffff`
    preserve linear sums (`c + i` and `key - c`) in addition to numeric
    bounds.
-   Functions often cast a parameter into a local copy like
    `TCP_Server *tcp_server = (TCP_Server *)obj`. If neither pointer is
    reassigned, sums over `obj` also apply to `tcp_server`. Aliasing the
    copy directly to `obj` failed because places inherited `obj`'s type and
    calls invalidated them.

Nullability checking consumes size facts and previously had none for copied
functions. It now intersects the bounds known across all copies reaching a
statement.

## Order and worth

We did steps 1 and 2 together, then 4, then 3, and 5 comes last. Each step
gets specs that fail first, a run on the tree and the snapshot, and the
seeded-fault check.

-   Steps 1 and 2: basic shapes passing stored keys and objects to handlers.
    These clear no reports alone because TCP keys need alternatives.
    `TCP_server.c` 1266 cleared after excluding benchmarks from external
    callers.
-   Step 4 fixes 1 report in `network.c:306`.
-   Step 3: clears `TCP_server.c` 1286 and 1292 in the handler, plus 1091
    and 1130 once alternatives propagate into `read_tcp_connection`. Line
    1182 requires the confirmed connection count to grow monotonically while
    watches exist.
-   Step 5 fixes 2 reports in `TCP_server.c:1316`.

# Alternatives Considered

## Doing nothing

About 9 reports stay, and a fault in a TCP queue index would look the same
as these.

## One handler per kind of socket

`TCP_server.c` could register one handler per socket type, with only the
index as the key. Steps 1 and 2 would then be enough, without alternatives.
This changes C that is fine as it is to suit hic, which the plan rules out
unless the result is clearer C in its own right. We list it here for that
decision.

## A model of the event loop

hic could know `ev_add` and `ev_run` by name, as it knows the C library. That
only covers the event loop. The registration summary covers the event loop,
the packet tables and any other callback with data, all from the code.

## Every function once per call site

Analysing every function once per call site keeps the facts of all callers
apart, at a cost that grows with every call. Here, only functions getting
values from registrations keep alternatives, and only while there are few.

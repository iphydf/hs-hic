---
title: Values stored with callbacks
authors: iphydf
first_proposed: 2026-12-02
last_revision: 2026-12-02
state: DRAFT
---

Values stored with callbacks, and the table slots of callbacks, as facts for
hic.

# Objective

C code often hands a function to some other code that calls it later,
together with data and a key. The event loop calls a socket's handler with
the key the socket was added with. A packet table calls the handler in slot
`b` for packets starting with `b`. The callback depends on this: it indexes
an array with the key, or asserts the first byte of the packet. hic only sees
a call through a field of some object, knows nothing of the arguments, and
reports every use.

## Goals

-   A callback gets the values stored with it, as far as hic sees every
    store. Nothing else is taken on trust.
-   We keep values from different registrations apart when merging them
    loses information, such as a socket type and the index that goes with
    it.
-   A callback in a table is only called at the slots it was put in.

## Non-goals

-   Facts about the life of an object across calls, such as a watch that
    was added and not yet deleted (`os_event.c` 286, 296 and 338). That is a
    protocol, not a value stored with a callback. It gets its own design.
-   Callbacks registered by clients through the public API. hic doesn't see
    those stores and keeps treating these calls as before.

# Background

hic gives a function called through a pointer the values that every call
through the pointer's type passes (`envThrough`, `envGiven`). The event loop
calls `watch->handler(watch->obj, watch->key, events)`, so the key can be any
`uint32_t`, and `handle_tcp_server_event` in `TCP_server.c` can't index its
queues with it.

The TCP server packs the socket type and a queue index into the key
(`tcp_socket_key`), and the handler decodes both. This leads to the following
reports in the tree:

-   `TCP_server.c` 1091, 1130, 1286 and 1292 index the incoming and
    unconfirmed queues (256 each) with an index from the key.
-   `TCP_server.c` 1266: an assert on the socket type after the state
    machine, which holds for the types the server registers.
-   `TCP_server.c` 1316 (2): the listening socket index, below a count that
    is only set when the server is created.
-   `TCP_server.c` 1182: the index of a confirmed connection, below a count
    that only grows while the watch exists.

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
-   Cost: toxcore has a few registrations per callback (the TCP server has
    four kinds of socket). Keeping them apart costs about one more analysis
    of the callback per kind, not per call.

# Design Ideas

## 1. Stored together

A struct with a function pointer field and other fields stored next to it
forms a registration. A function that stores its parameters into these
fields of one object, like `ev_add` with `handler`, `obj` and `key`, gets a
summary mapping each field to the parameter stored in it. Every call to it
with a known function `g` as the handler records the other arguments as
stored with `g`, in the terms of the caller: a range, or a sum like
`(type << 24) | index`.

A store of the other fields alone, like `watch->key = key` in `ev_mod`,
counts for every function stored in the handler field of that struct
anywhere. An object of the struct filled in any other way (`memcpy`, raw
bytes) makes the registrations of the struct unknown, the same way fields
given bytes are unknown today.

Code hic doesn't see may call a function that stores a callback, like
`networking_registerhandler` from the bootstrap daemon. That code can only
store functions it can name, and a function type with such a function is
one hic already takes nothing of at calls through it. For the functions hic
does check through a pointer, every store is seen.

## 2. Called with the stored values

At a call `x->handler(x->obj, x->key, ...)`, with both fields read from the
same object and not changed in between, each function the handler may be
gets the values stored with it instead of the facts at the call site. This
goes through `envGiven`, like a closed function that gets the arguments its
callers pass: the registrations stand in for calls hic can't see.

## 3. Alternatives kept apart

The values a function gets from different registrations stay a list of
alternatives as long as there are few (four or fewer). Each alternative is a
set of facts about the parameters. hic analyses the function once per
alternative, and reports a fault if any alternative has it. Merging the TCP
server keys into one range loses the queue each index belongs to. Kept
apart, `type = key >> 24` is a constant in each alternative, and the index
has the range of that queue.

With more than four alternatives, hic merges them like today.

The alternatives also have to follow the values into the functions the
callback calls. The TCP handler passes the type and the index on to
`read_tcp_connection`, a static function, which merges the values from all
its callers again. `do_incoming` and `do_unconfirmed` sit behind it. So a
static function called with values from an alternative gets one analysis per
calling context too, planned ahead from the call graph, with at most four
per function.

hic plans the copies once it knows the registrations:

-   A callback gets one copy per place that stores values with it: each call
    storing it with values, each call storing values alone, and each store
    of a value field in a function body. Two to four places give copies.
    In a copy, the values of that place are what the callback is given. A
    field that place doesn't store has the values of all places.
-   A static function called by name from a copy, with an argument made
    from the parameters given those values (directly or through locals
    initialised from them), gets one copy per such call in each copy of the
    caller, if that makes four or fewer. The functions these copies call
    get their values merged, as today. For the TCP server this is enough:
    `do_incoming` is only called from the copy of `read_tcp_connection` for
    incoming sockets, where the index is below 256.
-   A function with copies doesn't report or pass values to the functions
    it calls: the copies do both. The summary of the function stays for the
    callers. A copy reports at the same places, and hic reports each place
    once.

The copies cost one analysis each, and only exist where there are few.

## 4. Slots

A table of structs with a function field, filled with
`table[b].function = g` directly or through a function taking `b` and `g`
(like `networking_registerhandler`), records `b` as a slot of `g`. At a call
`table[x].function(...)`, hic checks each possible function with `x`
narrowed to the slots of that function. The assert on `data[0]` then holds
where `x` is `data[0]`.

The slots are kept per struct of the table, because a function value stored
without a name (a parameter passed on) may be at any slot of its own table,
not of every table. The call often goes through a local pointer to the
element (`handler = &net->packethandlers[data[0]]`). hic keeps the value of
the index where the pointer is made, for as long as nothing changes it.

## 5. Bounded by the object stored with them

A value stored with a callback can be bounded by a field of the object
stored with it. The TCP server adds a watch for each listening socket with
the index `i` in the key, where `i` is below `num_listening_socks` of the
server it stores as the object. The handler indexes `listening_socks`, which
has that many sockets, with the index from the key.

At a call that stores a callback, hic keeps the sums the facts there know
between the values stored and the fields of the object stored. At a call
through the object, each function the callback may be gets these sums over
the parameters, as a static function gets sums from the calls to it
(`envGivenSums`). A sum holds there if every place storing the values in
it knows it. For a copy (step 3), that is the place of the copy and the
places the plan doesn't know. A place storing other fields of the watch,
like its index in the backend, doesn't count.

A sum only holds at the call if nothing in between changes the places in
the sum:

-   The object field is only ever stored together with a callback.
    Otherwise the key may be about another object.
-   Each field of the object in the sum only grows. Every store adds a
    number of at least 0 to the field without wrapping, nothing takes the
    address of the field, and no object holding the field is assigned as a
    whole or given bytes. A sum keeps such a field only where the value is
    below the field (a coefficient above 0).

The TCP server needs two smaller pieces too:

-   `(type << 24) | i` and `key & 0xffffff` keep the sums they're made of,
    not just their bounds, where the bits don't overlap: `c + i` and
    `key - c`.
-   A function may start by declaring a copy of a parameter, like
    `TCP_Server *tcp_server = (TCP_Server *)obj`. If neither pointer
    changes after, the sums given in terms of `obj` hold of `tcp_server`.
    We tried naming every such copy as the place it points to, but the
    places then took the type of `obj`, and any call forgot them.

The check for null pointers takes facts from the size analysis, and had
none for a function analysed as copies. It now takes the bounds every copy
reaching a statement knows.

## Order and worth

We did steps 1 and 2 together, then 4, then 3, and 5 comes last. Each step
gets specs that fail first, a run on the tree and the snapshot, and the
seeded-fault check.

-   Steps 1 and 2: the probe shapes, where a handler gets the key and the
    object stored with it. They clear nothing in the tree on their own,
    because the TCP keys need alternatives. `TCP_server.c` 1266 went with a
    fix to how we measure: benchmarks no longer count as code calling
    toxcore from outside.
-   Step 4: `network.c` 306 (1).
-   Step 3: `TCP_server.c` 1286 and 1292 in the handler; 1091 and 1130
    once the alternatives follow into `read_tcp_connection`. 1182 needs the
    count of confirmed connections to only grow while their watches exist.
-   Step 5: `TCP_server.c` 1316 (2).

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

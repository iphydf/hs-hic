---
title: Indices objects keep into a table
authors: iphydf
first_proposed: 2026-12-02
last_revision: 2026-12-02
state: DRAFT
---

Tracks object self-indices into containing tables as facts in hic.

# Objective

Some toxcore objects store their own table index. The event loop backend
stores each watch at `watches[watch->backend_index]`. The TCP server packs
a connection index into the watch key. Callers assume the index is below the
table count while the object remains registered, maintained on add, move,
and remove. hic does not know this invariant and reports every use.

## Goals

-   Check all table add, move, and remove code. Every index must stay below
    the count and point to the matching object.
-   Assume `index < count` inside functions operating on registered table
    objects.
-   Document any watch lifetime assumption in `doc/model/trust.md` until hic
    verifies it.

## Non-goals

-   Checking the life of objects. hic doesn't yet check anywhere that a
    pointer is only used while the object exists. That's
    `lifetimes.md`, and this design depends on it for watches (design
    idea 1).
-   Zero-count assertions on destruction (`ev.c:176`, `os_event.c:506`),
    which depend on callers deleting every watch first.
-   Nullability of a connection watch (`TCP_server.c:891` and `1123`). A
    connection with an active status always has a watch, which per-object
    field facts can handle later.

# Background

Current reports caused by stored indices:

-   `os_event.c:286` and `296` (4 reports total): `os_ev_mod` writes to
    `handles` or `pfds` using `ev_watch_backend_index(watch)`.
-   `os_event.c` 338: `os_ev_del` removes the slot at the index of the
    watch. `os_ev_remove` asserts the index is below `watches_count`.
-   `TCP_server.c` 1182: `do_confirmed_recv` gets the index of a confirmed
    connection from the key `confirm_tcp_connection` gave its watch. The
    loop in it is fine: hic knows the index stays below the count where
    `tcp_process_secure_packet` returns true. The gap is on entry.
-   `TCP_server.c:868`: a connection link stores the peer connection index
    while the link status is 2.
-   `TCP_server.c:195`: `accepted_key_list` maps each connection key to its
    index. `free_accepted_connections` resets the count to 0.

The event backend table is the simplest case. Adding appends the watch:

```c
const uint32_t index = os_ev->watches_count;
ev_watch_set_backend_index(watch, index);
os_ev->watches[index] = watch;
++os_ev->watches_count;
```

Removing swaps the last watch into the vacated slot and updates its index:

```c
const uint32_t last = os_ev->watches_count - 1;
os_ev->watches[index] = os_ev->watches[last];
ev_watch_set_backend_index(os_ev->watches[index], index);
--os_ev->watches_count;
```

Proving this requires reasoning over all watches simultaneously. Only the
watch at `watches[last]` has index `last`, because every slot matches its
watch index. After the swap, no remaining watch has index `>= last`. Current
facts in hic track individual variables and paths rather than universal
quantifiers over all watches.

# Requirements

-   Safety: hic only trusts an index after checking every function that
    mutates the table, count, or index field. Any unrecognised store marks
    the table unchecked so uses still report.
-   Modularity: functions using a watch only depend on the invariant, not
    the table implementation.
-   Cost: toxcore only has a few tables. We check each table once per
    mutating function.

# Design Ideas

## 1. Lifetime and owner from the API

`ev.h` says `ev_add` returns the watch to pass to `ev_mod` and `ev_del`. We
read that as the same `Ev`, until `ev_del`. A watch given to the functions
of an event loop is then in the table of that loop.

A watch used after `ev_del`, or given to another `Ev`, would make the
index point anywhere. `lifetimes.md` checks both (design ideas 1, 2 and
5). The `Ev` is checked for `ev_del` now, and not yet for `ev_mod`.

## 2. Tables with back indices

A table consists of a pointer array `T` and count `C` in one struct, paired
with an integer field `K` in the element struct. The invariant is:

-   for every `j < C`, `T[j]->K == j`;
-   for every registered object `o`, `o->K < C` and `T[o->K] == o`.

hic finds tables from the code: a function storing `x` at `T[i]` and `i` in
`x->K` (directly or through a setter like `ev_watch_set_backend_index`). It
checks the invariant at the end of each function that changes `T`, `C` or
`K`, assuming it at the start. hic accepts the two shapes above. Adding
puts the object at `C` before counting it. Removing at `i` moves `T[C - 1]`
in and sets the index of the moved object, before counting down. Any
other store to `T`, `C` or `K` leaves the table unchecked.

With the invariant, a function given an object in the table (by the API,
design idea 1) knows `o->K < C`. For the backend, `os_ev_mod` and
`os_ev_del` are called through the `Ev_Funcs` table with the watch and the
backend's `self`, so the facts go to them the way stored values go to a
callback.

This fixes 5 reports in `os_event.c` on lines 286, 296 and 338.

The lines went another way since. `os_ev_mod` and `os_ev_remove` test
the index against the count, so no use needs the invariant. Only
`os_ev_set` was left, a static function given the index. Its callers know
the index is below the count, and the count at most the capacity. hic now
gives the function the sum of the two.

## 3. Keys that name a slot

The TCP server keeps the index in the key of the watch. The table is the
connection array, and each element holds the watch. The invariant has the same
shape with the slot in the key (`key & 0xffffff`, design step 5 of
`callbacks.md`) and the link going the other way:
`accepted_connections[index].watch == w`. The count drops to 0 in
`free_accepted_connections`, after it has deleted the watches of the
connections left. `kill_accepted` deletes the watch of the last one just
after. The check has to see both as taking the watches out of the table.

This clears `TCP_server.c:1182` but is more involved: the key packs a type
with the index and `move_secure_connection` copies entire connections.

## 4. Links and lists

`TCP_server.c` 868 and 195 keep indices in other connections' links and in
`accepted_key_list`. `rm_connection_index` and `bs_list_remove` keep them
right before a connection goes. Each is another shape of the same
invariant, with another condition for being in the table: the status of a
link, or the key being in the list. We'd look at these after 2 and 3, once we know
what the checks cost.

## Order and worth

-   1 and 2: `os_event.c` (5). The smallest piece. It builds the parts 3
    and 4 need: tables, invariants checked at the end of functions, and
    facts about all the objects in a table.
-   Step 3: 1 report at `TCP_server.c:1182`.
-   Step 4: 2 reports at `TCP_server.c:868` and `195`.

Each step requires failing-first tests, a full tree run, snapshot diff, and
the seeded-fault check. Add a seeded fault in `os_ev_remove` that moves a
watch without updating its index and verify hic reports it.

# Alternatives Considered

## Doing nothing

8 reports stay in the waiting list. A real fault in `os_ev_remove`, like
forgetting to tell the moved watch its new slot, would look the same as
these.

## Taking kept indices on trust

Assuming every object index field is below the table count would hide the
exact bug class we want to catch: stale indices after moves or removals.

## Checks in the C

`os_ev_mod` could check the index against the count. That's dead code where
the invariant holds, and hic would still need the invariant to know the
check never fails. The plan rules out changing C that's fine as it is.

## A general heap invariant checker

hic could check any invariant over all objects of a type, written as an
annotation. That covers more than tables, but needs a language for the
invariants and a prover for them. Tables with back indices are the shape
toxcore has; we start there.

# Open Questions

-   Should we implement step 3 for a single report or defer line 1182 along
    with lines 868 and 195?

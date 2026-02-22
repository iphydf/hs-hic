---
title: Indices objects keep into a table
authors: iphydf
first_proposed: 2026-12-02
last_revision: 2026-12-02
state: DRAFT
---

Indices of objects into the tables holding them, as facts for hic.

# Objective

Some toxcore objects keep their own place in a table. The backend of the
event loop keeps each watch at `watches[watch->backend_index]`. The TCP
server puts the index of a connection in the key of the watch for it.
The code that uses the index takes it to be below the table's count. That
holds while the object is in the table, which the code makes sure of when
it adds, moves and removes objects. hic sees none of this and reports every
use.

## Goals

-   hic checks the code adding, moving and removing objects. Each index
    stays below the count, at the slot with the object.
-   A function using an object in a table knows the index is below the
    count.
-   Any assumption about the life of a watch goes in `doc/model/trust.md`,
    until hic checks it.

## Non-goals

-   Checking the life of objects. hic doesn't yet check anywhere that a
    pointer is only used while the object exists. That's
    `lifetimes.md`, and this design depends on it for watches (design
    idea 1).
-   Counts that must be 0 when the owner is killed (`ev.c` 176, `os_event.c`
    506). They say every watch was deleted first, which is about the
    callers.
-   The nullness of a connection's watch (`TCP_server.c` 891 and 1123). A
    connection with a status has a watch: a fact about one object, which
    the field facts can take on later.

# Background

The reports in the tree that come from a kept index:

-   `os_event.c` 286 (2) and 296 (2): `os_ev_mod` sets the slot at
    `ev_watch_backend_index(watch)` in `handles` or `pfds`.
-   `os_event.c` 338: `os_ev_del` removes the slot at the index of the
    watch. `os_ev_remove` asserts the index is below `watches_count`.
-   `TCP_server.c` 1182: `do_confirmed_recv` gets the index of a confirmed
    connection from the key `confirm_tcp_connection` gave its watch. The
    loop in it is fine: hic knows the index stays below the count where
    `tcp_process_secure_packet` returns true. The gap is on entry.
-   `TCP_server.c` 868: a link between two connections keeps the index of
    the other connection while the status of the link is 2.
-   `TCP_server.c` 195: `accepted_key_list` keeps the index of each
    connection under its key, and `free_accepted_connections` sets the count
    to 0.

The backend's table is the plain case. Adding puts the watch at the end:

```c
const uint32_t index = os_ev->watches_count;
ev_watch_set_backend_index(watch, index);
os_ev->watches[index] = watch;
++os_ev->watches_count;
```

Removing moves the last watch into the slot and tells it so:

```c
const uint32_t last = os_ev->watches_count - 1;
os_ev->watches[index] = os_ev->watches[last];
ev_watch_set_backend_index(os_ev->watches[index], index);
--os_ev->watches_count;
```

The proof of this needs all the watches at once. The only watch with index
`last` is the one at `watches[last]`, because each slot holds the watch
with that index. So after the move no watch still in the table has an index of
`last` or more. hic's facts are about variables and places one at a time,
and have nothing that says "every watch".

# Requirements

-   Safety: hic only uses an index where it has checked every function that
    changes the table, the count or the index field. A store hic can't put
    in one of the shapes it checks makes the table unchecked, and its uses
    are reported as today.
-   The checks stay modular: a function using a watch only needs the
    invariant, not the code of the table.
-   Cost: toxcore has a few tables. hic checks each one once in every
    function changing the table.

# Design Ideas

## 1. Lifetime and owner from the API

`ev.h` says `ev_add` returns the watch to pass to `ev_mod` and `ev_del`. We
read that as the same `Ev`, until `ev_del`. A watch given to the functions
of an event loop is then in the table of that loop.

A watch used after `ev_del`, or given to another `Ev`, would make the
index point anywhere. `lifetimes.md` checks both (design ideas 1, 2 and
5). The `Ev` is checked for `ev_del` now, and not yet for `ev_mod`.

## 2. Tables with back indices

A table is a pointer array field `T` with a count `C` in one struct, and an
integer field `K` in the struct its elements point to. The invariant is:

-   the element at each slot below the count has that index:
    `T[j]->K == j` for `j < C`, and
-   every object in the table is at its slot: `o->K < C` and `T[o->K] == o`.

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

This clears `os_event.c` 286 (2), 296 (2) and 338.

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

This clears `TCP_server.c` 1182, and is the larger piece: the key packs a
type with the index, and the moves go through `move_secure_connection`,
which copies the whole connection.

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
-   3: `TCP_server.c` 1182 (1).
-   4: `TCP_server.c` 868 and 195 (2).

Each step gets specs that fail first, a run on the tree and the snapshot,
and the seeded-fault check, with a seeded fault in `os_ev_remove` (moving
the watch without telling it its slot) that must be reported.

# Alternatives Considered

## Doing nothing

8 reports stay in the waiting list. A real fault in `os_ev_remove`, like
forgetting to tell the moved watch its new slot, would look the same as
these.

## Taking kept indices on trust

hic could take any index read from an object's field as below the count of
the table it indexes. That hides exactly the faults this code can have:
stale indices after a move or a removal.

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

-   Is 3 worth one report, or should 1182 wait with 868 and 195?

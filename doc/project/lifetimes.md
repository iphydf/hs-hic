---
title: Lifetimes of objects
authors: iphydf
first_proposed: 2026-12-02
last_revision: 2026-12-03
state: DRAFT
---

Checking that every pointer toxcore uses points to an object that still
exists.

# Objective

hic proves buffer sizes and nullness assuming every dereferenced pointer refers to a live object. A pointer to freed memory or a returned function's local invalidates those proofs. hic must prove object lifetimes so its other proofs hold without this assumption.

## Goals

-   hic reports a use of freed memory, a second free, and a pointer to a
    freed object or a dead local left in memory that lives on, wherever it
    can't show they don't happen.
-   It works from the code. toxcore has no ownership annotations, and the
    kinds of pointers are clear from how the code uses them.
-   Other checks can rely on these facts: any object a function uses is live
    (for `kept-indices.md`).
-   Until it's done, `doc/model/trust.md` says that hic takes lifetimes as
    given.

## Non-goals

-   Leaks. Memory nothing points to any more is not a safety fault, and
    tokstyle's `-Wmemory-lifetime` finds it. If design idea 2 sees one
    anyway, we keep the report, but we don't design for them.
-   Objects shared between threads (toxav). hic checks toxcore, which runs
    on one thread.

# Background

hic has no notion of freeing today. `Escape.hs` knows which pointers a
function may keep past a call, which is part of what this needs.

## How toxcore manages objects

We looked at every pointer field that points to a toxcore struct
(`tmp/tools/hs-hic/lifetimes/fields.py`) and every free
(`frees.py`). Pointer fields come in three kinds:

-   Shared objects: referenced by many structs and never freed through them,
    such as `Memory` (40 fields), `Logger` (25), `Mono_Time` (23), `Random`
    (15), `Networking_Core` (11), `DHT` (9), and `Ev` (8). Constructors pass
    these pointers as parameters. `new_messenger` creates them in order.
    `kill_messenger` destroys dependent objects first, before freeing `DHT`,
    the network, or `Net_Crypto`.
-   Owned objects and arrays: a single field owns the memory, such as
    `Messenger.friends`, `GC_Chat.peers`, and
    `TCP_Server.accepted_connections`. The owner allocates, reallocates, and
    frees this memory.
-   Handles: another module creates and destroys the handle, such as
    `Ev_Watch` (5 fields) between `ev_add` and `ev_del`.

Structs also store callback user-data pointers. Constructors register these
callbacks, and destructors unregister them before freeing the object (for
example, `kill_onion` resets packet handlers to nullptr).

Of the 376 frees, 281 free a local or a parameter. In 43, the freed field
gets nullptr, a wipe or an empty value right after. 38 free the object
holding the field too. The other 14 give the field new memory right
after, free a field of a local struct, walk a list, free the element a ring
buffer drops (toxav), or free the entries of an array that the caller is
about to drop (`free_group_secrets`). We found none that leave a field pointing at freed
memory.

The code reallocates arrays in 39 places, and 63 locals point at an element
of an array (`Friend *f = &m->friends[i]`). Such a pointer dies when the
array moves, which is the fault this check can find most often.

## What exists elsewhere

Proving lifetime safety for unannotated C remains open. Sound verifiers
require annotations: RefinedC and VeriFast require ownership specifications,
while Cyclone requires regions or unique pointer types. Unannotated tools find
bugs instead of proving safety, such as Clang lifetime safety analysis and
Infer Pulse. Two designs come close to hic's needs. Crown infers owning C
pointers under a single-owner assumption to avoid alias analysis. Pulse
records freed pointers in function summaries so callers invalidate them.

# Requirements

-   Safety: hic must report any pointer use it cannot prove live, matching
    buffer size checks.
-   Modular: each function summary lists freed objects and dangling places.
    Callers use these summaries.
-   From the code: hic infers pointer field kinds automatically and keeps one
    kind per field across the program.
-   Cost: about what the nullness check costs, since it follows the same
    places.

# Design Ideas

## 1. Freed places within a function

After a call frees the object a variable or place points to, that pointer
is invalid until it gets a new value. So is every other pointer the
function knows to point to the same object. A use of an invalid pointer is
a fault: a read or a write through the pointer, a call that does either,
or a second free.

Function summaries record parameters freed by the function. `free` and
`mem_delete` free the passed pointer. `kill_onion(onion)` frees `onion` and its
owned fields. tokstyle infers destructors the same way (`Destructors.hs`).

Functions assume incoming pointers and reachable pointers refer to live
objects. A call uses every place the callee dereferences, calls, frees,
passes on, or returns before overwriting that place. The summary lists these
parameter and global places so callers can check them at the call site. List
traversal paths cannot be named individually, so one summary entry represents
every element reachable from the list head.

Reallocation frees the old array. Any local or tracked pointer to an element
of the old array becomes invalid immediately.

The new array copies pointers from the old array. Initially, hic gave new
array places fresh names, missing use-after-free bugs when a pointer was
freed through the old array and read through the new array. Now the new
memory records the old memory as its source. Unmodified places in the new
memory inherit values from the corresponding old places. Summaries record
this source too: `mem_vrealloc` returns a copy of the second parameter's
memory, and `realloc_groupchats` assigns `c->chats` a copy of the original
`c->chats` array.

We implemented this in `Refined/Lifetimes.hs`. Objects are named by origin:

-   a local variable or global
-   the target of a pointer in another object at function entry or after an
    update
-   memory allocated by a call
-   for unsummarised calls, an object reachable from the arguments

A place is a variable, field, or array element. Places are named by their
containing object rather than the access path, so after `t = s`, `t->buf` and
`s->buf` name the same place. Pointers name places too, so `&a->items[i]` and
`a->items[i]` match. The first version named places syntactically, so freeing
`t->buf` did not invalidate `s->buf`.

Whole-struct assignment copies all direct pointer fields without following
nested pointers. Array elements map to all elements. Previously, struct
assignment only created fresh values, so `*a = *b` after freeing `b->buf`
missed the dangling `a->buf`.

A struct declared with a list gets the values of the list, field by field:
after `const Net_Packet packet = {data, length};`, `packet.data` points
where `data` does. Before, such a struct held nothing known, and a pointer
freed after going into the list went without a report.

Repeated allocations at the same place (such as in a loop) name the latest
object separately and group all earlier ones as older. Repeated traversal
through the same field (like a linked list's next pointer) collapses into one
reachable-object name to bound the name set. Freeing an object marks all
pointers into it as dangling. Storing the mark on the pointer preserves
branch-specific facts across joins. Reallocation only frees the old memory on
non-null returns, so the null branch retains the old pointer.

The summary of a function lists the objects freed through the parameters,
and the kind of pointer returned: new memory, or a pointer into an object
a parameter leads to (`get_conn` returns `&fr_c->conns[i]`). For a call without a summary, C's
types limit what the result can be. A pointer of one type only points
into an object of that type, an object holding that type, or bytes, so an
`Ev *` made from a `Memory *` can't be the `Memory`.

Objects with different names are taken to be different: the objects two
parameters point to, or two fields. That's what design ideas 3 and
4 have to show. An element at an index the function changes is taken to be
another element.

Elements at two indices may be the same one, unless both indices are
constants. At first `chats[i]` and `chats[j]` counted as two elements, so
a pointer into one went without a report after a free through the other.
On the tree that's 3 more reports, all about the connections
`kill_accepted` kills, and 2 more on the snapshot.

With ideas 1, 2, and list rules enabled on the tree, hic emitted 17 lifetime
reports while the other 98 reports stayed unchanged. `resolve_bootstrap_node`
now sets `*root` to nullptr after freeing so callers cannot see a freed
array. Three use-after-free cases were still missed then:

-   A call following a place the caller had freed through
    (`free(s->buf); get(s);`).
-   A copy of a struct holding a freed pointer.
-   A call that both frees and may update a place: overwriting the place
    dropped the old value and its dangling marks.

Checking those cases raised lifetime reports to 730. Three additions reduced
them to 187: callee value summaries, separate return paths, and marks on the
place used to reach a freed object. Evaluating each callee path separately
increased reports to 194 because merging paths was unsound. Dropping
unreachable object places and splitting null pointer paths reduced reports to
185. Checking reallocated copies and returned memory brought reports to 246.
Tracking return values that distinguish callee paths lowered reports to 203.
Among the original 17, TCP server queues and `move_secure_connection` are now
resolved. The remaining 203 reports are:

-   Group chats, in the loop of `do_gc` and in the functions making a chat
    (94). The frees of `group_delete` no longer count: the cleared chat
    holds none of the freed objects, and the call doesn't take the way where
    `chat` is null. The calls in the loop free TCP connections and the
    buffers of peers, and leave the element they were in at any index
    (`tcp_connections[*].connection`, `peers[*].gconn`), which is the count
    case of `kept-indices.md`. Deleting a peer moves the last one into its
    place and shrinks the array, and deleting a chat frees the secrets of
    the entries past the new count. `ev_del` puts watches on the list of
    deleted watches.
-   The accepted connections of the TCP server (45).
    `free_accepted_connections` only runs when no connection is left, and
    the connection being killed was cleared just before (`kept-indices.md`).
    `ev_del` puts a watch on the list of deleted watches while the loop
    runs.
-   The same places seen from the public functions in `tox.c` and
    `tox_events.c` (18).
-   Remaining untraced reports: group chat announce lists (11), conference
    loading (10), conference audio (6), and others (19).

On the snapshot, hic allocates 108 GB compared to 93 GB before these changes
and 74 GB without the check. We reduced memory from 159 GB with identical
reports by retiring updated call names in one pass and re-analysing functions
only when a used summary changes. Later, faster sum bound computation brought
this down to 101 GB and 104 s (from 108 GB and 112 s). Dropping unreachable
places at joins adds 7% allocation and 9% runtime (106 GB and 107 s versus
99 GB and 98 s in cabal builds). Tracking reallocated copies adds no cost.

Keeping ways apart (below) cost 37% more at first: 153 GB and 148 s against
111 GB and 108 s. Most of it was work done again for each way where the ways
didn't differ. A call now works out the ways of the callee with the same
summary once, and retires only names the facts have. Footprints are worked
out once per function. Events come from the same pass as facts. A free
leaves places it doesn't reach alone. With the same reports, that's 123 GB
and 124 s.

Previously, the check iterated over functions in source order up to six
times using summaries from the previous round. Frees therefore propagated at
most six calls up, so reports did not reflect converged summaries. Now hic
analyses callees first and iterates mutually recursive functions to a fixed
point. On the tree this yields 276 reports instead of 202 (44 removed and
118 added). The old order needs 60 rounds at six times the cost to reach the
same 276 reports.

Three more changes cut the cost with those reports. The objects reached
from others are found through the pointers listed by object. The freed
objects a pointer may point into are found by the shape of their names. The
blocks of a function are worked out in the order of the flow, and a block
waiting to be worked out isn't queued again. Before, each change queued
every following block once more. The size check uses the same solver. Two
results of the size check differ, both in loops, where the order decides
when a bound is given up: one assert in `Messenger.c` is no longer proved,
and one bound is 39 where the old order gave 38.

Three smaller optimisations followed with identical reports. The solver now
retains post-statement facts from the final block pass, avoiding a second
walk to collect events. Summaries assign each exit path an index so callers
can group paths by index. To decide whether to re-analyse a function, the
size check now compares only summaries of functions called within it rather
than every referenced symbol.

On the tree, allocation dropped from 237 GB to 145 GB and runtime from 254 s
to 165 s. Snapshot allocation dropped from 120 GB to 67 GB.

## 2. No pointer to a freed object left behind

At function exit, every reachable place that pointed to a freed object must
receive a new value or belong to a freed object. Reachable places are those
accessible from parameters, globals, or returned memory. Remaining dangling
places go into the summary, such as the entries `free_group_secrets` frees
starting at `first`. Callers drop those entries by lowering the count, and
hic checks them the same way.

Combining ideas 1 and 2 guarantees that every pointer read from memory points
to a live object. Other checks rely on this guarantee.

### Places that go with their object

A place in a freed object isn't left behind: it's gone too. hic first
took that for any object freed on some way here. That dropped places it
should report. In a loop, one way frees `p->q` and returns. Another way
frees `p` and clears `s->p`. `s->p->q` is left dangling on the first way,
and hic said nothing.

Now an object counts as gone only when every incoming path definitely freed
it. A free is definite when the callee always frees and the place names a
single object. Three more rules keep list walks quiet:

-   A free through `pp->data` marks the place in the node. A free of `pp`
    takes those marks away again, while `pp` hasn't changed.
-   A node read from the link of a node since freed is loose: no other
    link holds it. Freeing it leaves the links of other nodes alone. hic
    only does this for lists it has checked: queues, lists with a flag,
    lists linked both ways, and a field pointing to its own struct that
    only gets null or a new node.
-   A field that only ever holds the object it's in goes with that
    object. The callback objects of a TCP client connection are like
    that. A pointer read from such a field is freed with the object,
    where any other field read through a pointer is taken to point to
    another object.
-   A field that only gets null or new memory, once for each, holds
    memory no other place of that field holds. Freeing through it in one
    object leaves the same field of other objects alone.

A freeing walk assumes the next node was not already freed. hic applies this
assumption only to verified list links and unique-allocation fields. Walking
any other list reports each use.

The summary of a function says which frees are sure. It also says which
objects the function frees on some ways out and leaves alone on the
others. A function may report a place itself. The callers still get the
mark, and don't report the place again.

We built it on the check of idea 1:

-   A place disappears with its containing object. Once `s` is freed, `s->buf`
    is not left behind; any access goes through `s`, which idea 1 reports.
-   At function exit, all remaining dangling places except local variables
    are recorded as leftovers. When a tracked index changes, the old element
    remains recorded as an arbitrary element (`c->chats[*].secrets`).
-   Summaries express leftover places relative to parameters, just like freed
    objects, collapsing dynamic indices to arbitrary elements. If a parameter
    index is unchanged, it maps directly to the caller's argument, so
    `get_tcp_connection(tcp_c, i)` refers to element `i` rather than the
    whole array. Call sites propagate these leftovers into the caller.
-   Returned allocations count as reachable too. Earlier, hic only checked
    parameters and globals, missing freed pointers inside returned memory.
-   External functions and function-pointer targets (like callbacks) have no
    visible caller to consume a summary. Such functions report leftovers
    directly. Any function also reports leftovers that callers cannot name.

Freeing an object marks variables and named places pointing into it on the
freeing path only, so joining with a non-freeing path does not mark them.
The access place used to reach the object is also marked so leftovers include
it even when unnamed in code. Casting a void pointer to a struct pointer
types the target object, giving callback user data a concrete type. Calls
that zero an entire object, like
`crypto_memzero(con, sizeof(TCP_Secure_Connection))`, overwrite every field
in that object.

An unmodified place retains the entry value or the value after the last whole
update. If one path frees the object and clears the place while another path
touches neither, the join previously saw a freed object still referenced by
the untouched path. Advancing the loop index then made the element appear
dangling. In `gcc_handle_ack`, freeing and clearing an entry on one branch
while returning early on another made every array entry appear dangling. Now
joins take the place's value per path, keeping the dangling mark on the
freeing path only. Tree reports drop from 231 to 227, and snapshot reports
from 1188 to 1185.

Because a callee may leave a place unchanged, potentially modified places
retain their previous targets and marks. Summaries record end-of-function
values for caller-visible places (entry values or fresh allocations) and
places overwritten on every exit path. Call sites apply these values using
pre-call targets. `move_secure_connection` copies `*con_old` into `*con_new`
and clears `*con_old`, removing any watch previously freed in `*con_new`.

The callee answers for frees through a place, and through a place another
gets the value of. The summary says whether either is left dangling. The caller still marks a pointer it knows into an object the
callee frees through another place, because the callee takes the two to be
different objects. So `grow_chats`
reallocating `g->chats` leaves nothing dangling in its caller, but a copy
of `g->chats` the caller keeps elsewhere is left dangling.

Loop calls allocate fresh memory each iteration, retiring the previous
iteration's allocation to an older name. Callee places, assigned values, and
handled frees now use these retired names to match post-call facts. Earlier,
they used pre-call names. In `send_relays`, `add_tcp_relay_connection` may
reallocate `tcp_connections` each iteration, leaving priority queue frees
unmatched and marking every queue head dangling. Fixing this drops tree
reports from 410 to 252 and priority queue reports from 175 to 57.

An element the caller names may be one the callee answers for at another
index. The callee answers for that element too. Either the two are the
same element, which the callee gave a value, or they're different, and the
nodes freed through the other belong to that one alone, as an owned field
holds nodes no other field does. `handle_tcp_packet` writes to the
connection it handles and then to another, so the start of the first
priority queue looked freed. The tree goes from 252 reports to 248.

Some ways out are only taken where a number the function is given has
certain values: `wipe_secure_connection` only clears the connection where
its status isn't 0. Each way keeps the comparisons of numbers with
constants it made, for numbers reached from the parameters or the globals
that still have the value from the start. The summary keeps ways with
different comparisons apart, and a call takes the ways that the buffer
size check doesn't rule out where the call is.
`kill_tcp_secure_connection` returns early where the status is
`TCP_STATUS_NO_STATUS`, so where it calls `wipe_secure_connection`, the
connection is always cleared.

Call sites evaluate each feasible callee path separately and join the
results. Values assigned on one path receive no dangling marks from frees on
another path, and untouched places keep their marks. Merging paths before
applying them lost these marks because a dangling pointer on the freeing path
looked overwritten. For example, `ev_del` either frees a watch or appends it
to the deleted-watch list while the loop runs. Merging both paths made the
list appear to store a freed watch. Testing a boolean or integer directly
(`if (ev->running)`) counts as comparing against 0.

Null pointer checks also count as comparisons against 0, so `group_delete`
returning early when `c` or `chat` is null forms its own path. The nullness
check identifies non-null call arguments so callers skip null-only paths. At a
join, a path keeps the union of incoming comparison sets because either
condition may hold (after `if (c == nullptr || chat == nullptr)`, at least
one is null). Callers rule out a joined path only when every set is
contradicted.

Return values can also distinguish callee paths. `tox_events_add` returns
false only when the event is not stored, and callers free the event on false.
Summaries split paths by constant return values too. Branching immediately on
a call result, as in `if (!tox_events_add(...))`, selects only matching
callee paths. This applies only directly after the call, not when stored in a
variable first. Paths that do not touch a place modified by another path
record that the place keeps its entry value.

Previously, functions ending in a loop had no exit blocks and produced empty
summaries. Now every block branching to the exit counts as an end.

A place matters only while its containing object remains reachable. Before a
join, each path drops places in unreachable objects so marks on a freed and
discarded object do not pollute a path that kept it. In `do_gc`, the
chat-deletion path frees TCP connections and clears the chat, leaving the
retention path unaffected. An object is reachable when it is:

-   a local variable or global
-   a live object reachable from caller parameters or globals
-   the target of a pointer in a reachable object (current value, or the
    entry/last-overwritten value if unmodified)
-   pointed to from elements behind a moved index: arrays keep them,
-   reachable from another reachable object (representing multiple instances)

Freed objects are never reachable, even when caller-visible. Summaries leave
caller pointers to them dangling, and uses go through those pointers.

### Ways kept apart

Most remaining reports stem from joining paths too early. Call sites join
callee paths immediately, preventing later branches from splitting them:

-   `ev_del` either frees a watch or appends it to the deleted-watch list
    while the loop runs. Across a kill loop, one pass appears to list a watch
    while another frees the same name. Because `ev->running` stays constant
    across passes, both cannot happen.
-   `kill_tcp_relay_connection` calls `get_tcp_connection` to validate the
    index and fetch the connection, then calls `wipe_tcp_connection` to
    validate the index again. hic explores the second check failing, leaving
    the freed connection in the array.
-   `peer_delete` moves the last peer into the deleted slot. When deleting
    the last peer, `chat->peers[chat->num_peers]` clears it instead. hic
    treats the two indices as distinct elements, leaving the freed buffers
    behind.

We measured them by changing a copy of the C that hic is given. Without the
list of deleted watches, 57 of the 203 reports go. With the other two written
plainly as well, 20 more go.

At each program point, hic maintains several distinct paths. Every path
stores its own facts and comparison set:

-   Comparisons are with constants: numbers, and pointers against nullptr.
    Those of parameters and globals go in summaries. Those of the
    function's own variables and call results stay in the function.
-   Call sites select every callee path not ruled out by existing
    comparisons or by size and nullness checks. Each feasible callee path
    extends the caller path with renamed comparisons. Constant return values
    become comparisons on the call result.
-   Branches drop contradicted ways.
-   Ways with matching comparisons join. So do ways with equal facts.
    Past 8, everything joins, keeping only shared comparisons.
-   Comparisons of a number end when it changes.

This unifies summary comparisons and post-call return tests under one
mechanism. In callers of `ev_del`, the running and non-running paths stay
separate as long as nothing modifies `ev->running`. `ev_del` modifies only
other `Ev` fields.

Two more kinds of comparison cover the other two cases:

-   Two-number comparisons: `tcp_connections_number` is below
    `tcp_c->tcp_connections_count` when `get_tcp_connection` returns a
    connection, ruling out the early return in `wipe_tcp_connection`.
-   Indices known to be equal name the same element. On the way where
    `chat->num_peers == peer_number`, `chat->peers[chat->num_peers]` is
    `chat->peers[peer_number]`.

Every execution follows a single path. Path facts apply whenever path
comparisons match, so keeping paths separate is strictly more precise than
joining. We drop paths when comparisons contradict. Analysing paths
separately increases cost, but the 8-path cap bounds it and most functions
have a single path.

Constant comparisons are implemented, reducing the 203 reports to 192.
Comparisons keep paths separate across joins only while nothing can modify
the compared number. In the TCP server, all watches share one `Ev`, so
`ev_del` paths stay apart and 14 reports disappear. The single
`kill_tcp_relay_connection` report splits into its three callers, and
`tox_iterate_internal` adds one. In group chats, each TCP connection reaches
`Ev` through its own field, which hic treats as distinct `Ev` objects (3).
`kill_tcp_connection` clears the connection, which may modify `running` as
far as hic knows, so those reports remain.

The remaining reports mostly involve array elements: distinguishing elements
by content and handling entries past a count. `free_accepted_connections`
kills only connections with a status, and the entry cleared by `del_accepted`
has none. `free_group_secrets` frees secrets past the new count. Both need
per-element array facts, like the table invariants in `kept-indices.md`.

### Arrays that move

Reallocation copies old memory into a new block and frees the old block on
non-null return. hic names the new block after the call. After

```c
GC_Peer *tmp = (GC_Peer *)mem_vrealloc(chat->mem, chat->peers, n, sizeof(GC_Peer));
if (tmp != nullptr) {
    chat->peers = tmp;
}
```

`chat->peers` points to the old array on one way and the new one on the
other, and after the join to either. A store through it then only may
change each array, so a peer cleared after the free keeps its freed
buffers in the other one. Over the loops of `do_peer_delete` and
`load_gc_peers`, which delete and add peers, that's 18 reports in the loop
of `do_gc`, and 6 more in `kill_accepted`.

In C, the array keeps the same elements and values before and after
reallocation. Only the base address changes, invalidating existing element
pointers unless reallocation returned null. hic now models this directly:

-   When reallocation succeeds, the new memory adopts the old name and its
    contents. Existing pointers into the old memory point to the retired
    older name and become permanently dangling.
-   On the null-result path, nothing moved.
-   hic settles moves at joins and function exits so immediate null checks
    still observe the raw call result.
-   Summaries list moved arrays by place. After the call, caller pointers
    into a moved array dangle, except the array field itself.

Both paths then share one array name. Stores through `chat->peers` update
that array directly. We first tested this by making `mem_brealloc` return its
argument in a C copy: 24 of 227 reports disappeared, and 4 appeared in
`group.c`. The real implementation removes all 18 peer reports, while the 6
`kill_accepted` reports remain because the real code actually frees the old
array.

The 4 `group.c` reports had another cause. `load_group` initialises a
conference with `*g = empty_group_c`, a zero-initialised global, and hic
assumed `g->frozen` pointed to `empty_group_c.frozen`. Every conference
shared that object, so growing one conference's frozen peers freed it for
all. Keeping the array name let that mark reach `wipe_group_chat`. Constant
zero-initialised globals now behave like zero literals (matching
`assignChanges`), with unknown pointer targets. `group_delete` clears chats
with `empty_gc_chat` the same way. The global must be `const`; non-const
globals can receive pointers via their address, which was missed at first.

Together, the tree goes from 227 reports to 199, and the snapshot from 1185
to 1079, with nothing new. On the snapshot, most of those gone were
copies of `empty_gc_chat`.

toxcore reallocates through its wrapper `mem_vrealloc`. Earlier, hic settled
the move at `mem_vrealloc` exit, so its summary reported only a moved block
and an unknown new allocation. `realloc_groupchats` stored that result into
`c->chats`, giving `do_gc` multiple names for the chats array (5 reports) and
missing pointers freed before and read after reallocation.

-   An end that returns the new memory leaves the move as the reallocation
    made it. The summary reads like that of the C library's `realloc`: the
    old memory is freed unless the result is null, and the result is a
    copy of it. The caller tests the result and settles the move itself.
-   A join may settle the move before the return. The summary is the same
    then.
-   A join settles a move only where the other way doesn't know the new
    memory. A function with many ways joins the ways of a callee right at
    the call, before it tests the result. `delpeer` has more than 8.
    Settled there, the old array was freed for good on the way where the
    result is null.

### Entries past the count

`group_delete` drops trailing chat slots that no longer contain a group:

```c
free_group_secrets(c, i);
c->num_chats = i;
```

`free_group_secrets` frees the secrets of the entries from `i` to the old
count. Those entries keep the freed pointers, but nothing reads the
pointers. Every read of `c->chats[k]` is below `c->num_chats`, which the
buffer size check knows, and `get_new_group_index` gives an entry past the
count new secrets before counting it again. hic marks every element, so in the loop of `do_gc` each
chat seems to hold freed secrets (14 reports).

-   A free of elements at an index the size check knows is at least a
    number of the function is from that number on: `free_group_secrets`
    frees the secrets of `c->chats` from `first` on.
-   A caller renames the number for its arguments. A function that ends
    with the count of the array given that number frees past the count:
    `group_delete` frees secrets past `c->num_chats`.
-   A caller marks the elements as freed past the count. A read of an
    element at an index the size check knows is below the count doesn't
    see that mark. Any other read does, so a read past the count is still
    reported.

A first try did the first two, and the bound reached `do_gc`. It needs
three more parts before it takes reports away without losing any:

-   Leftover dangling places must carry the bound too. Callers use them to
    mark elements; without bounds, reads past the count were missed.
-   A callee's uses of the elements need a bound too. `group_delete`
    only frees secrets below the count. Earlier calls freed others past it.
-   A call that may change the count makes the bound go, and
    `group_delete` changes `num_chats` every time. The bound can stay
    where the call only makes the count smaller, which the size check
    would have to say in its summary.

The third part is insufficient in `do_gc`. The loop calls `do_gc_tcp` and
invokes an unknown callback. That callback can execute any store reachable
from client-callable functions, including `get_new_group_index` incrementing
`num_chats`. The bound must therefore hold across all count stores, just like
array-length invariants in the size check. We check every store to the count:

-   Decreasing the count keeps the bound valid.
-   A store that makes the count larger first has to give the entries
    coming in a value as a whole: `c->chats[new_index] = empty_gc_chat`.
    Otherwise it's reported there.

A probe shows how far that gets in `do_gc`. Reading `c->chats[i]` after
`do_gc_tcp` is reported out of bounds, while reading before it is safe,
because the callback may modify `num_chats`. Only reads before that call are
known to be below the count, covering just 1 of the 7 secret reports in the
loop. The loop also has 33 reports on chat connections, including some before
the callback. We trace those first.

We implemented a structural rule instead, similar to flagged lists.
`free_group_secrets` loops from `first` to the count and frees only each
entry's secrets. `group_delete` decrements an index from the count, calls
`free_group_secrets`, and immediately stores that index to the count with no
intervening calls or stores, so the count never grows. The only other store
to the count is `++c->num_chats` in `get_new_group_index`, preceded
immediately by overwriting the new entry as a whole.

Every store to the count has one of the two shapes, so no entry below
the count holds freed secrets. The call in `group_delete` then leaves
no mark on the places of the array. A pointer into the array from
before the call may point to an entry that left, so the array counts
as moved there. The reallocation that follows moves it anyway. A read
past the count is for the size check to report.

Any store to the count outside these shapes disables the rule and restores
the reports. Tree reports drop from 133 to 122 with no extra allocation.

Each chat stores `moderation.self_secret_sig_key`, pointing into its own
`secrets`. When entries are dropped, either this pointer leaves with its
entry or the secrets remain live. Initially hic matched the secrets by entry
name, which failed for fresh secrets allocated in `get_new_group_index`. Now
hic checks the field directly: every store assigns either zero or a pointer
into the same chat's `secrets`:

```c
chat->moderation.self_secret_sig_key = get_sig_sk(&chat->secrets->self_secret_key);
```

`get_sig_sk` only returns a pointer into the object it's given. `secrets`
holds memory no other chat's `secrets` holds: it gets new memory once, and
`group_delete` puts the old value back after it clears the chat. A
free of the secrets of leaving entries then leaves that field alone in
every entry of the array. A store of another shape switches this off.

## 3. Kinds of pointer fields

hic infers pointer field kinds from all stores to each field:

-   owned: stores allocated memory and frees it through the field
-   shared: stores incoming pointers and never frees through the field
-   handle: given what one function returns (`ev_add`), and given back to
    another (`ev_del`).

Fields stored in multiple conflicting ways are marked unknown, and hic
reports their uses.

### Lists

A list is freed by walking it: `next = n->next; free(n); n = next;`.
Once there's more than one node behind or ahead, the objects reached
through `next` can't be told apart, so the next node may be the one freed.
Two facts tell them apart:

-   A pointer read from a field of the object a variable points to points
    to another object: a node isn't its own next. While neither changes,
    freeing through the variable leaves that pointer alone.
-   A variable that only moves on to the next node (`n = next`,
    `p = p->next`) has every node freed through it behind. A node read
    ahead isn't one of those.

Variable copies (`pp = p`) and places used identically (`ev->deleted`) count
as the cursor variable. Nodes freed through a copy stay behind any variable
ahead of that copy. Both facts hold for acyclic lists, which toxcore uses.
Owned fields enforce acyclicity because they store only fresh allocations or
values moved from another owned field, so no node has two parents.

Copying a cursor variable also copies its behind-set. In
`wipe_priority_list`, `pp = p; p = p->next;` runs before
`mem_delete(mem, pp->data)`. Previously, data freed in the prior iteration
was behind `p` only, so `pp->data` looked aliased. Objects freed through a
place are not behind that place because the place still points to them; a
second free through that place is reported. This removes the two reports in
`TCP_common.c`.

Three additional rules support list walks:

-   Dangling pointers record the freed object. Reads through a cursor can
    therefore exclude behind-nodes even from previously assigned places.
-   The objects reached along a list are beyond the first, not it.
-   Objects reached through different fields are disjoint: node data is not
    a list node.

Group announces are a list linked both ways (`next_announce`,
`prev_announce`), with the first in `root_announces`. `remove_announces`
points the neighbours of a node past the node and frees the node. Along
the list hic can't tell the nodes apart, so after the free any node
reached from the list may be the one freed: 23 reports, through `do_gca`
up to `tox_iterate`.

In doubly-linked lists, each neighbour points back to the node and the head
has no predecessor. hic recognises two fields as a doubly-linked list when
every store to those fields and the head field matches one of two shapes:

-   `add`: sets the new node previous pointer to null, points the old head
    previous pointer to the new node, sets the new node next pointer to the
    old head, and updates the head to the new node.
-   `take`: points the predecessor (or head field) to the next node and the
    successor to the predecessor.

An unlinked node is no longer stored in any list field. Summaries record when
a function unlinks an argument node. At the call site, freeing that node
leaves no dangling marks on caller places reached through those list fields.

The TCP priority queue is a list with a field for its last node
(`priority_queue_end`). `add_priority` adds a node after it, and
`send_pending_data` frees nodes from the front. A call may have moved
the array of connections. hic then can't tell the nodes of a queue
apart, so the next of the last node may be one of the nodes freed: 15
reports, up to `tox_iterate`.

The last node of a queue has no next. hic takes two fields as a queue
when every store to them is null or part of adding a node:

-   The new node is allocated in the same block and gets null as next.
-   Code reads and updates the tail field through one unchanged pointer.
-   The node that was last gets the new node as next, and the field
    then gets the new node. No call and no return comes between the null
    and these two stores.

A struct with the field in it may only be copied whole as a move, where
the struct copied from is set to zero right after
(`move_secure_connection`). Otherwise two of them would hold the same
last node, and a node added through one would be the next of the other's
last. Then the next of the node the field points to is null wherever a
function starts, ends or calls another, as long as that node wasn't
freed. The rule below makes sure it wasn't, and hic takes no queue
without it.

Nodes leave such a queue from the front. `send_pending_data` walks from
the first node and frees each node behind its cursor. Then it stores the
cursor as the first node, and null as the last node where the cursor is
null. When the connection array may have moved, queues of distinct
connections share names, so freeing nodes from one queue appears to free
another queue's head (41 reports).

Queue removals stay front-only when all of the following hold:

-   Adding a node to an empty queue updates the head field inside the same
    `if` statement that appends to the tail otherwise.
-   That field gets nothing else but null and the cursor of a walk.
-   Each walk reads the head and advances by `next` in a loop without
    returning. Immediately after the loop, it writes the cursor back to the
    head field and sets the tail field to null if the cursor is null.
-   A call may pass a node only as the behind-cursor copy in a walk or as an
    unlinked fresh node right before returning.
-   We forbid passing nodes as parameters, returning nodes, or storing nodes
    in other fields, globals, or address-taken variables.

No node can then belong to two queues. Nodes freed through the head field
cannot remain in any head, tail, or next field at function exit unless the
callee summary records a leftover. These frees therefore do not mark queue
fields in callers, though caller local variables pointing to a node are still
marked.

toxcore needed one change for this shape. `wipe_priority_list` previously
took the head node and left clearing both ends to its callers two calls
later. Passing the connection lets `wipe_priority_list` clear both ends
directly, matching the standard walk shape. `tcp_free_recv_partial` now takes
the connection too. Tree reports drop from 248 to 192 with no extra
allocation.

The event loop puts off deleting a watch while it runs. `ev_del` asserts
that the watch isn't deleted yet. Then the watch gets `deleted` set and
goes first on `ev->deleted`, or is freed at once. `ev_run` frees the
list before it returns. Behind an array that may have moved,
hic can't tell the watch freed at once from one on the list: 36 reports.

hic takes two fields and a flag as a list like that where a node is put
first in one shape. The flag is set, then the node gets the old first as
next, then the field for the first gets the node.

Every reachable list node must have the flag set, assuming the program
follows four rules:

-   The flag gets no value but true.
-   The two fields get nothing else but null, and the next of the first
    node where a sweep frees the first and moves on.
-   No code forms the address of a list field.
-   We forbid overwriting a node as a whole or writing raw bytes (`memset`,
    `memcpy`). Any struct containing a node counts as a node.

A node with a clear flag cannot be on the list, so freeing that node leaves
list fields untouched.

For the other lists, hic settles the shape for the whole program, and
takes none where a statement breaks it. The fault then shows up as
reports in every caller that reaches the list. Not here. Every call
takes the list to hold, and a freed node to be off it. The code has to
show both where it could go wrong:

-   Violating any of the four rules produces a report at the offending line
    (`watch->deleted gets a value other than true where its node may be on
    the list of Ev.deleted`).
-   Freeing a node requires proving the flag is clear, which the size check
    tracks (for example, past the assert in `ev_del`). Freshly allocated
    nodes are also off the list if no store or call in the function can set
    the flag. Otherwise hic reports an error (`watch may still be on a list
    where it's freed`).

A fault in one function is one report in that function.

Tree reports drop from 197 to 161 with 0.5% more allocation. Three flag
reports remain from the size check: the watch passed to `ev_del`, and the
watch at both calls to `ev_mod`.

### One object through many fields

Every TCP connection holds the `Ev` of its `TCP_Connections`, and the
`TCP_Connections` of every chat holds the `Ev` of the `Messenger`. hic
treats each field as a distinct object. Reading `running` through two
connections yields different numbers, and clearing a connection invalidates
the cached value. Across a kill loop, `ev_del` paths therefore join.

Constructors initialise shared fields once from a parameter
(`temp->ev = ev`). Call sites store the new object inside an outer struct
while passing a field from that same outer struct:

-   `tcp_con->connection = new_tcp_connection(..., tcp_c->ev, ...)`, where
    `tcp_con` is an element of `tcp_c->tcp_connections`.
-   `chat->tcp_conn = new_tcp_connections(..., m->ev, ...)` with `chat` in
    `c->chats` and `m` equal to `c->messenger`. Only callers of
    `init_gc_tcp_connection` know which element `chat` is; hic uses that fact
    when all callers agree, matching caller-supplied sums.

Each gives two paths from the outer object to the same object:
`tcp_connections[*].connection->ev` is `ev`, and `chats[*].tcp_conn->ev` is
`messenger->ev`. hic assumes them and checks them like the ranges of
fields. A store to a field on either path has to keep the paths equal:
storing null does, and so does a new object made the same way. Stores in
the constructor do too, as nothing else can see the object yet. A path a
store breaks is dropped. Lifetimes then names a number through the shorter
path: `running` through any connection is `tcp_c->ev->running`, and
through any chat it's `c->messenger->ev->running`. Nothing in the loops
of kills changes either.

We measured this with a global `Ev` in `kill_tcp_connection` in a copy of
the C. That takes 20 reports away, and 31 with what callbacks of the client
change known. The 13 of the TCP server are another case: the watches are
deleted inside `ev_run`, where the list does hold them.

hic now detects 69 such path pairs from stores in the tree. A local assigned
an element address once counts as that element if its declaring block never
modifies the array or index, such as `chat = &c->chats[i]` in `do_gc`. Static
function parameters work similarly when every caller passes the same element
kind.

Because destructors wipe their targets (`group_delete` writes `empty_gc_chat`
and `kill_tcp_connection` zeroes the connection), we added two rules:

-   A store of zeros only changes the numbers in the cleared place.
    Nothing is read through the null pointers left there.
-   We treat fields initialised from constructor parameters or written only
    at allocation as fixed. Numbers read through fixed fields change only
    when the target object changes; wiping the struct still clears the field.

With these, the tree goes from 290 reports to 258: the 32 of the deleted
list in `group_chats.c` are gone, and nothing new comes. The snapshot
stays at 1220, and the cost goes from 123.5 to 125.2 GB. With either rule
switched off, the tree is back at 290. The spec for the store of zeros
comes from cutting the tree down. A chat some caller looks up isn't known
to be an element, so `group_delete` names `running` through the chat it
clears. The spec for the fixed fields calls `new_messenger` in the loop:
it stores `ev` in the new object, which changes no `ev` of the objects
made before.

Both friend connections and their onion client reference `DHT`, so
`fr_c->onion_c->dht` equals `fr_c->dht`. `remove_friend_conn` shrinks the DHT
friends array through both paths. Lifetimes named targets by access
path. Freeing the array via one path therefore left `friends` pointing to it
via the other (8 reports up to `tox_iterate`).

Two changes eliminate these reports:

-   Lifetimes now names pointer targets using the shorter path, matching
    numeric expressions. This applies to pointers unmodified since function
    entry inside pre-existing objects.
-   A pair can come from two fields of one new object. `new_messenger`
    makes the onion client with `m->dht` and keeps it in a local. It
    then gives `new_friend_connections` that local and `m->dht`. Every
    call of the constructor has to do so, and nothing but a call may
    name the constructor.

Freeing via either path now invalidates pointers read via the other, fixing a
previous soundness gap.

A field on the shorter path has to be stored once where its object is
made, and before the store that makes the pair. If `new_messenger`
stored `m->dht` again after it made the onion client, the two paths would
lead to two objects. hic took them for one before, for numbers.

Tree reports drop from 161 to 153 with 0.2% less allocation.

## 4. Shared objects outlive what holds them

A shared field holds a pointer to an object that something else frees. The
summary of a constructor says which of its parameters the new object
holds (`new_onion` holds `dht`). A function freeing an object has to free
the reachable objects holding it first. For `kill_messenger`, this is the
order of the kills.

The object of a callback is held from the registration until the callback
is set back to nullptr, or the holder goes. This only matters for objects
toxcore registers itself. We listed every object passed back to a callback
(`tmp/tools/hs-hic/lifetimes/inventory.md`):

-   Objects of clients: the log user data, the user data of `Memory`,
    `Random`, `Network` and the clock, and the data `ev_new` gets. toxcore
    only gives each back to the function of the client, and never reads
    through it. hic checks that: a field holding one is only passed to a
    callback. The client then decides the life of the object.
-   toxcore objects (~90 registrations): either the holder is destroyed first
    or the object's destructor unregisters the callback.
    `kill_friend_connections` was the one exception: it left `fr_c`
    registered as `net_crypto`'s new-connection handler, even though
    `kill_messenger` destroys `net_crypto` later. It now unregisters the
    handler like other destructors and removes locked friend connections, so
    callback cleanup no longer depends on conferences unlocking first.
-   Event callbacks store no user-data object; callers pass user data to
    `tox_iterate`.

`new_dht` registers the data search response handler and `kill_dht`
unregisters it under `#ifdef CHECK_ANNOUNCE_NODE`. Because hic treats
`#ifdef` as a two-way branch, one path registers the handler and frees `DHT`
without unregistering (3 reports). `DHT.h` actually defines this macro for
every build.

hic now takes the branch a file always compiles when a macro is defined
without a value earlier in the file or in an explicitly included header,
outside any `#if` other than the header guard, and never undefined. Tree
reports drop from 153 to 150 with no extra allocation.

`ping_new` registers two handlers with the `DHT` as the object, on the
way out that returns the new `Ping`. If it returns null, `new_dht`
kills the DHT with `dht->ping` still null, so nothing unregisters them.
hic took the handlers to be registered on that way too: 6 reports. Three
changes take them away:

-   A way out returning a pointer the nullness check knows isn't null is
    a way with a result that isn't null. A caller testing the result for
    null rules that way out.
-   The ways of a callee stay apart past the test of a local that only
    ever holds the result of that one call. They did so for a parameter
    already.
-   Constructed objects retain constructor arguments in fields (`ping->net`).
    `ping_kill` can then unregister handlers on the exact `Networking_Core`
    used during registration.

Tree reports drop from 150 to 146 with 0.3% more allocation, including two
new reports. Two error paths in `new_messenger` destroy the onion client
before friend connections, reversing `kill_messenger`'s order. Because no
friend connection exists on those paths yet, nothing reads the onion client
there today.

toxcore now kills them in the same order on every path
(`messenger-kill-order`). With that the tree is at 144.

`gc_set_topic` stores the result of
`get_gc_topic_checksum(&chat->topic_info)` in a `uint16_t`. Lifetimes
took that result for a pointer into something reached from the chat,
like the result of a call it knows nothing of. Any free under the chat
then left the checksum dangling: 5 reports.
A value of an integer type holds no pointer now. The tree goes from 144
reports to 139, and allocates no more.

`new_tcp_server` registers a callback with the onion where it's given
one, with the new server as the object, and keeps the onion in a field.
It does the same with the forwarding. `kill_tcp_server` unregisters
each where the field isn't null. Past that test the two ways join. On
one the object of the callback is null. On the other the object is the
one from the start, and that one still points to the server when the
server is freed: 4 reports, 2 of them in `new_messenger`.

A pointer has a name for the object behind it. A way that finds the
pointer null, before anything else is stored there, has no such object.
hic now takes a place in that object to have the value from the other
way at the join. Elements of arrays don't count. The name of one is the
name of another once the index moves on.

We found one more thing on the way. A client callback may change the
places that functions callable from outside may change.
`new_tcp_server` is one of those. It stores the `onion` field of the
server it allocates, and that counted as a change to the same field of
every server. A store to a field of memory the function allocates
itself now changes no object there was before the call. 2 lines in
`groupav.c` go with that.

The tree goes from 139 reports to 133, and allocates 0.1% more.

`kill_timedout` reads a connection after `connection_kill`, in code
under `#if 0`. hic took the `#if` as a branch that may go either way: 1
report. No build has that code, so hic leaves it out now. The tree is at
121 with the rule for the secrets above.

`cleanup_gca` looks up the announces of a chat with
`get_announces_by_chat_id(list, chat_id)` and removes them. The lookup
walks the list and returns a node of it. Its summary had no way to say
that, so the result counted as reached from any argument, also from the
bytes of `chat_id`. The list rule knows nothing of a node named from
there: 2 reports.

A summary now names the parameters the result is reached from. The tree
goes from 121 reports to 117, and allocates no more. The other 2 lines
are in `do_gc`.

`kill_tcp_relay_connection` gets the connection with
`get_tcp_connection(tcp_c, n)`. With none, it returns. Otherwise it
frees the client connection and calls `wipe_tcp_connection(tcp_c, n)`, which
checks `tcp_connections_number_is_valid(tcp_c, n)` again before it
clears the entry. hic couldn't rule out the way where that check fails,
and on that way the entry keeps the freed pointer: 3 reports, in the
callers.

Both checks are lookups. A lookup stores nothing and calls only other
lookups, so it gives the same for the same arguments until a store
changes a place it reads. hic takes the result of a lookup for
variables that hold one value all through the function as a number, by
the name of the lookup and the variables. A way out of a callee that
compares such a number for the parameters says so in the summary, and
a caller renames the number for the arguments. The caller knows the lookup
gave a connection, nothing between the two calls stores to the count,
the array or the status, so the way where the second check fails is
out. The tree goes from 116 reports to 113, and allocates 0.2% less.

## 5. Handles and their owners

A handle goes back to the module that gave it out. A watch given to the
wrong `Ev` would index the table of the other one. This is also what
`kept-indices.md` needs: a watch given to `ev_mod` is in the table of that
`Ev`.

A full proof would follow each handle from `ev_add` through every copy of
the object holding it. toxcore keeps to a simpler shape, which hic checks
instead:

-   The constructor sets the owner field (`tcp_server->ev`), and no other
    function writes to it.
-   Every handle stored in a place under that object comes from the owner
    of the same object: `ev_add(tcp_server->ev, ...)` for a connection in
    `tcp_server`.
-   Every handle released from under that object returns to the same owner.
-   Any struct containing handles may move only between places under the same
    parent object, as in `move_secure_connection` moving a connection between
    server queues.

Code that doesn't keep to this gets reported. Taking the owners from the
API instead would cost nothing, but would hide a wrong owner and stop
being true without anyone seeing.

We implemented this for count-tracked objects. `ev_add` creates a watch and
increments `ev->watches_count`. `ev_del` decrements the count unconditionally,
so the size check could not rule out wraparound and lost its bound.

First hic finds the two functions by shape:

-   The maker increments the count once right before returning a fresh
    allocation. All other paths return nullptr.
-   The releaser decrements the count once. If the flag is set, it returns
    early before decrementing. Afterwards, it sets the flag on a returning
    branch or finishes by passing the object to a call.
-   No other code modifies the count or flag, and all calls to both functions
    are internal to the program.

Then the count is the number of objects made and not let go. The size
check takes it as at least 1 where one is let go, if that object is one
made for the same holder. A second call for the same object finds the
flag set, or uses freed memory, which idea 1 reports. So only the holder
is left to show:

-   Every call letting an object go reads it from a field. The holder
    given is a field next to it, fixed for the life of the struct
    (`net->ev` for `net->watch`). Or it's such a field of the struct that
    has the place in an array (`tcp_server->ev` for a connection of
    `tcp_server`).
-   Every write to the field must store zero or a maker call using the same
    holder.
-   We consider a pointer under a struct when it is the address of a struct
    place, a local assigned only that address, or a parameter passed such a
    place by every caller. All 13 callers of
    `kill_tcp_secure_connection(tcp_server, con)` pass a `tcp_server`
    connection.
-   Whole-struct stores for structs containing such objects must copy from
    zero or from another place under the same struct (including byte copies).
-   The trailing call in the releaser must free the object.

A statement that breaks one of these is reported on its own line. The
size check takes the count as it is everywhere else. The list with flags
works the same way. The tree goes from 15 reports to 14, with nothing new: the
total `ev_run` returns stays in an `int`.

## 6. Locals

Storing a pointer to a local variable in memory that outlives the function is
a fault unless the function overwrites that memory before returning.
`Escape.hs` already finds where such pointers are kept.

## Order and worth

Because hic currently reports nothing about lifetimes, enabling this check
first adds reports for every place hic cannot prove safe. We will measure
this baseline on the tree and snapshot as a new report category.

-   1 and 2: freeing and reallocating in a function and across calls. This
    covers most of what goes wrong, and the 63 element pointers.
-   3 and 4: kinds of fields, and the order of kills and unregistrations.
-   5: handles, then `kept-indices.md` on top.
-   6: locals.

Each step starts with failing specs and adds a seeded-fault category:
use-after-free, element pointer used after reallocation, swapped destructors,
unregistered callback on destruction, and free without reset.

# Alternatives Considered

## Taking lifetimes as given

That is what hic does today. Buffer size and nullness proofs hold only when
no pointer outlives its target, and nothing currently verifies that property. We document this in
`doc/model/trust.md` and keep it until lifetime checking is complete.

## Annotations

toxcore could mark owned and borrowed pointers, as RefinedC or Cyclone
need. The code already shows the kind of each pointer, and the plan is
for hic to infer it from the C. Annotations would only be worth it for a
pointer of a kind hic can't infer, and we haven't seen one yet.

## A general prover

Separation logic proves all of this and more, but needs a specification
for each function. toxcore's patterns are few and regular, and the
summaries hic already has cover them.

## Finding faults only

A bug finder like Pulse reports faults that surely happen and stays quiet
about the rest. That doesn't give the other checks anything to stand on.

# Open Questions

None at the moment.

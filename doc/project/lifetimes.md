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

hic proves buffer sizes and nullness, and takes every pointer it follows to
point to an object that exists. A pointer to memory that was freed, or to
a local of a function that has returned, makes all of that wrong. hic
should prove this part too, so that its other proofs hold without that
assumption.

## Goals

-   hic reports a use of freed memory, a second free, and a pointer to a
    freed object or a dead local left in memory that lives on, wherever it
    can't show they don't happen.
-   It works from the code. toxcore has no ownership annotations, and the
    kinds of pointers are clear from how the code uses them.
-   The facts are there for the other checks: an object a function may use
    is one that exists (for `kept-indices.md`).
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

-   Shared objects, held by many others and never freed through them:
    `Memory` (40 fields), `Logger` (25), `Mono_Time` (23), `Random` (15),
    `Networking_Core` (11), `DHT` (9), `Ev` (8) and others. The holder gets
    them from the parameters of the constructor. `new_messenger` makes them in
    order, and `kill_messenger` kills the holders first: everything holding
    the `DHT`, the network or the `Net_Crypto` goes before them.
-   Owned objects and arrays, with one field that owns them:
    `Messenger.friends`, `GC_Chat.peers`,
    `TCP_Server.accepted_connections`. The owner allocates, reallocates and
    frees them.
-   Handles, which a function of another module gives out and takes back:
    `Ev_Watch` (5 fields) from `ev_add` until `ev_del`.

Objects also hold others as the object of a callback, which a constructor
registers and the destructor unregisters before it frees the object
(`kill_onion` sets each of its packet handlers back to nullptr).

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

Proving this for C without annotations is still open. The systems that
prove it need annotations: RefinedC and VeriFast take ownership in the
specifications, and Cyclone needs regions or unique pointers in the types.
The systems that work without annotations find faults rather than prove
there are none: the lifetime safety analysis in Clang, and Pulse in Infer.
Two results come close to the needs of hic. Crown infers the owning
pointers of a C program, with one owner for each object, and that
assumption avoids an alias analysis. Pulse puts the pointers a function
frees in its summary, and a caller marks them as no longer valid.

# Requirements

-   Safety: a use hic can't show is of a live object is reported, as for
    buffer sizes.
-   Modular: a summary of each function lists the freed objects and the
    places still pointing at them. Callers use the summary.
-   From the code: the kind of each pointer field is inferred, and stays
    one kind across the program.
-   Cost: about what the nullness check costs, since it follows the same
    places.

# Design Ideas

## 1. Freed places within a function

After a call frees the object a variable or place points to, that pointer
is invalid until it gets a new value. So is every other pointer the
function knows to point to the same object. A use of an invalid pointer is
a fault: a read or a write through the pointer, a call that does either,
or a second free.

A function that frees through a parameter says so in its summary. `free`
and `mem_delete` free the argument, and `kill_onion(onion)` frees `onion`
and the objects of the owned fields in it. tokstyle infers destructors from their
bodies the same way (`Destructors.hs`).

A function takes the pointers it's given, and the pointers reached
through them, to point to objects that exist. A call therefore uses each
place its callee follows, calls, frees, gives on or returns before giving
it a new value. The summary lists these places, from the parameters and the
globals, and the caller checks each one at the call. A place the callee
reaches along a list can't be named, so it stands for every place reached
from the start of the list.

A reallocation frees the old array. A local pointing at an element of it
is invalid from there on, as are other places the function knows point
into it.

The new array holds the pointers of the old array. hic gave its places new
names at first, so a pointer freed through the old array and read through
the new one went without a report. Now the new memory keeps the name of the
old memory as its source. A place in the new memory with no value of its own
has the value of the same place in the old memory. The summary names the
source too: `mem_vrealloc` returns a copy of the memory its second parameter
points to, and `realloc_groupchats` gives `c->chats` a copy of the array
`c->chats` held at the start.

We built this as `Refined/Lifetimes.hs`. An object is named by where it
comes from:

-   a variable of the function, or a global,
-   the object a pointer in another object points into, where the function
    starts, or after a change to it,
-   memory a call made, by the call,
-   for a call without a summary, an object reached from the arguments.

A place is a variable, or a field or element of an object. Its name
comes from the object holding it, not from the way the function reaches
the place, so after
`t = s`, `t->buf` and `s->buf` are the same place. A pointer points to a
place, so `&a->items[i]` and `a->items[i]` are the same place too. The
first version named places as the function wrote them, so a free through
`t->buf` left `s->buf` alone.

A struct given another's value as a whole holds the same pointers: each
pointer in it, and not through another pointer, points where the same one
in the other does. An element of an array in it is each element. The first
version only gave the struct new values, so `*a = *b` after a free through
`b->buf` left `a->buf` looking fine.

A place that gives an object again, as in a loop, names the latest one, and
all the ones before it together as older. An object reached again through
the same field, like the next node of a list, is one of the objects reached
from the first. That keeps the names few. A free leaves every pointer into
a freed object dangling. The pointer
carries the mark, so a join keeps the facts of each way apart. A reallocation
frees the old memory unless it returns null, so the branch for null keeps
the old pointer.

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

On the tree, with ideas 1 and 2 and the lists, 17 reports were about
lifetimes, and the other 98 stayed as they were. `resolve_bootstrap_node`
now sets `*root` to nullptr after the free, so callers no longer see a
freed array. Three ways to use freed memory went without a report then:

-   A call following a place the caller had freed through
    (`free(s->buf); get(s);`).
-   A copy of a struct holding a freed pointer.
-   A free through a call that may also change the place: the place only
    took the new value, and lost the old one with its marks.

With these checked, 730 reports were about lifetimes. Three more pieces took
them to 187: summaries of the values callees give, ways out kept apart, and
marks on the place a freed object was reached through. Taking each way of a
call on its own makes it 194, as merging the ways wasn't sound. Dropping the
places in objects nothing holds, and keeping the ways where a pointer is
null apart, makes it 185. Two more ways to use freed memory went without a
report: through the copy a reallocation makes, and in the memory a function
returns. With those checked, 246 reports were about lifetimes. Results that
tell the way a call took make it 203. Of the 17, the queues of the TCP server
and `move_secure_connection` are gone. The 203 are:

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
-   Not traced yet: the announce lists of group chats (11), loading a
    conference (10), conference audio (6), and others (19).

On the snapshot, hic allocates 108 GB, against 93 GB before these changes
and 74 GB without the check. Two changes brought it down from 159 GB with the
same reports: retiring the names a call changes in one pass, and analysing a
function again only where a summary it uses changed. Since then, with the
same reports again, hic works out bounds from sums with less work: 101 GB
and 104 s, against 108 GB and 112 s. Dropping the places nothing holds where
ways meet costs 7% more allocation and 9% more time (106 GB and 107 s, against
99 GB and 98 s, in builds by cabal). Copies of reallocated memory cost no
more.

Keeping ways apart (below) cost 37% more at first: 153 GB and 148 s against
111 GB and 108 s. Most of it was work done again for each way where the ways
didn't differ. A call now works out the ways of the callee with the same
summary once, and retires only names the facts have. Footprints are worked
out once per function. Events come from the same pass as facts. A free
leaves places it doesn't reach alone. With the same reports, that's 123 GB
and 124 s.

## 2. No pointer to a freed object left behind

At the end of a function, each reachable place that pointed at a freed
object has a new value, or is in a freed object too. Reachable means from
the parameters, the globals or the memory it returns. Places left pointing at freed objects go in
the summary, like the entries `free_group_secrets` frees from `first` on.
The callers drop those entries by lowering the count, and hic checks them
there the same way.

With 1 and 2 together, a pointer read from memory points to an object
that exists, and that's what the other checks take.

We built it on the check of idea 1:

-   A place goes with the object it's in. Once `s` is freed, nothing is
    left in `s->buf`, and a use of it goes through `s`, which idea 1
    reports.
-   At each end of a function, the places still pointing into freed
    objects are left, but for those in its own variables. A place at an
    index the function holds names another element once the index changes,
    and the element it named stays left: the check keeps it as an element
    at any index (`c->chats[*].secrets`).
-   The summary lists the places left as places from a parameter, like the
    objects freed, and frees of elements are at any index too. An element at
    a parameter the function doesn't change is at the argument the caller
    gives, so `get_tcp_connection(tcp_c, i)` points to element `i`, not to
    the array. A call leaves the same places in the caller, where an
    element at any index is each element.
-   New memory a function returns counts too. At first only the places
    from the parameters and the globals did, so a pointer the function
    freed in the memory it returned went without a report.
-   A function that code hic doesn't see may call, or one called through a
    pointer, like a callback, has no caller to take its summary. It reports
    its leftovers. Any function reports the leftovers no caller could
    name.

A free marks the variables and named places pointing into the object on
the way that frees it, so a join with a way that frees nothing doesn't mark
them. The place the object was reached through gets a mark too, so the
leftovers of the function include that place even where the code doesn't
name it. A void pointer cast to
one struct pointer type points to an object of that type, so the object a
callback gets has a type. A call clearing all of one object, like
`crypto_memzero(con, sizeof(TCP_Secure_Connection))`, gives every place in
it a new value.

A place no way gave a value holds the object it held at the start, or
after the last change to the whole place. When one way frees that object
and clears the place, and another way doesn't touch either, the object is
freed after the join, and the place still holds it from the other way.
Once the index moved on, the element looked dangling. `gcc_handle_ack`
frees the data of an entry and clears the entry, or returns early, so its
walk of the array left the data of every entry dangling. At a join, such a
place now takes its value from each way, so the mark stays with the way
that freed it. The tree goes from 231 reports to 227, and the snapshot
from 1188 to 1185.

A callee may also leave a place unchanged, so a place it may change keeps
its old targets and marks. The summary lists the values of the places a
function names, where a caller can name them too, at the end of the
function: the values of places at the start, or memory new to the caller.
It also lists the places the function changes as a whole on every way
out. The call gives the
places in the caller those values, from before the call.
`move_secure_connection` gives `*con_new` all of `*con_old` and clears
`*con_old`, so a watch the caller freed in `*con_new` is gone from there.

The callee answers for frees through a place, and through a place another
gets the value of. The summary says whether either is left dangling. The caller still marks a pointer it knows into an object the
callee frees through another place, because the callee takes the two to be
different objects. So `grow_chats`
reallocating `g->chats` leaves nothing dangling in its caller, but a copy
of `g->chats` the caller keeps elsewhere is left dangling.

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

A call takes each way the check doesn't rule out on its own, and joins the
results. A value one way gives then gets no marks from the frees of another
way, and a place another way doesn't give a value keeps its marks. Merging
the ways first lost those marks: on the way that freed the object, a place
still pointing to it looked given a value. `ev_del` frees the watch, or while the loop runs it puts the watch on
the list of deleted watches. Taken together, the list would hold a freed
watch. A number or a truth value tested on its own (`if (ev->running)`) is
a comparison with 0.

A pointer a function is given and tests against nullptr is a number
compared with 0 too, so `group_delete` returning early where `c` or `chat`
is null is a way of its own. The nullness check knows which arguments can't
be null where a call is, and the call doesn't take the ways where they are.
A way into a join keeps the sets of comparisons of each way into it, as
either may hold: after `if (c == nullptr || chat == nullptr)`, one of them
is null. A call rules out such a way only where it rules out each set.

A result can tell which way a call took. `tox_events_add` returns false
only where the event isn't stored, and callers free the event on false.
The summary keeps ways apart by the constant they return too. A branch that
tests the result of a call, as in `if (!tox_events_add(...))`,
takes only the ways of the call that return a value the test lets through.
That holds right after the call, so a result kept in a variable first
doesn't count yet. A way that doesn't name a place another way gives a
value keeps the value from the start there, which the summary of the way
says.

A function ending in a loop had no ends before, so its summary was empty:
the ends are now every block that goes to the exit.

A place only matters while something can reach the object it's in. Before
a join, each way drops the places in objects it doesn't hold, so the marks
in an object one way freed and let go of don't come into a way that kept
it. In `do_gc`, the way that deletes a chat frees its TCP connections and
clears the chat. The way that keeps the chat then sees nothing of what was
freed. An object is held when it's:

-   a variable or a global,
-   an object a caller can name from the parameters or the globals, and
    not freed,
-   the target of a pointer in a held object: the value of the place, or
    for a place with no value of its own, the object of the place at the
    start or after a change to the whole place,
-   pointed to from elements behind a moved index: arrays keep them,
-   an object reached from a held one, as such an object stands for many.

A freed object isn't held, even if a caller can name it. Summaries leave
the pointers of callers to it dangling, and each use goes through those.

### Ways kept apart

Most of the reports left come from ways hic joins too early. Each call
joins the callee's ways straight away, and later tests can't split them
again:

-   `ev_del` frees a watch, or while the loop runs puts it on the list of
    deleted watches. Over a loop of kills, the list holds a watch from one
    pass and another pass frees a watch of the same name. `ev->running` is
    the same in every pass, so no watch is both.
-   `kill_tcp_relay_connection` gets the connection from
    `get_tcp_connection`, which checks the index, and later
    `wipe_tcp_connection` checks it again. hic takes the way where the
    second check fails, and that way leaves the freed connection in the
    array.
-   `peer_delete` moves the last peer into the slot of the one it deletes.
    When the deleted peer is the last one, `chat->peers[chat->num_peers]`
    clears it instead. hic takes the two indices as two elements, so the
    freed buffers stay.

We measured them by changing a copy of the C that hic is given. Without the
list of deleted watches, 57 of the 203 reports go. With the other two written
plainly as well, 20 more go.

At each point, hic keeps a few ways apart. Each way has facts of its own
and a set of comparisons:

-   Comparisons are with constants: numbers, and pointers against nullptr.
    Those of parameters and globals go in summaries. Those of the
    function's own variables and call results stay in the function.
-   A call takes each callee way not ruled out, either by the comparisons
    already made or by the checks of buffer sizes and nullness. Each such
    way continues the way of the caller, with the comparisons of the callee
    renamed for it. A constant the callee returns becomes a comparison of
    the result.
-   Branches drop contradicted ways.
-   Ways with matching comparisons join. So do ways with equal facts.
    Past 8, everything joins, keeping only shared comparisons.
-   Comparisons of a number end when it changes.

This takes the place of the comparisons kept for the summary, and of the
ways kept for a test right after a call: both are ways with comparisons.
In the callers of `ev_del`, the way where the loop runs and the way where it
doesn't stay apart while nothing changes `ev->running`. `ev_del` only
changes other fields of the `Ev`.

Two more kinds of comparison cover the other two cases:

-   Comparisons of two numbers. `tcp_connections_number` is below
    `tcp_c->tcp_connections_count` on the way where `get_tcp_connection`
    returned a connection, which rules out the way of
    `wipe_tcp_connection` that returns early.
-   Indices known to be equal name the same element. On the way where
    `chat->num_peers == peer_number`, `chat->peers[chat->num_peers]` is
    `chat->peers[peer_number]`.

Every run takes one of the ways, and the facts of a way hold on every run
that made its comparisons, so the ways say all the joined facts said and
more. A way only goes where its comparisons can't all hold. Each way is
analysed on its own, so functions with several ways cost more. The limit
keeps that bounded, and most functions have one way.

Comparisons with constants are in, and 192 of the 203 are left. A
comparison keeps ways apart past a join only while nothing in the function
can change the number. In the TCP server, where every watch is on the one
`Ev` of the server, the ways of `ev_del` stay apart, and 14 reports go. The
report in `kill_tcp_relay_connection` is now one in each of the three
functions calling it, and `tox_iterate_internal` has one more. In group
chats, each TCP connection reaches the `Ev` through its own field, and hic
takes each field as a separate `Ev` (3). `kill_tcp_connection`
clears the connection, which may change `running` as far as hic knows, so
those reports stay.

The rest is mostly about elements: telling them apart by their contents,
and entries past a count. `free_accepted_connections` only kills the
connections with a status, and the one `del_accepted` cleared has none.
`free_group_secrets` frees the secrets of the entries past the new count.
Both need facts about all the elements of an array, as `kept-indices.md`
has for tables.

## 3. Kinds of pointer fields

hic infers the kind of each pointer field from all the stores to it:

-   owned: given memory a function allocates, and freed through the field,
-   shared: given only pointers a function is given, and never freed
    through the field,
-   handle: given what one function returns (`ev_add`), and given back to
    another (`ev_del`).

A field stored to in more than one of these ways is unknown, and its uses
are reported.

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

Copies count as the variable (`pp = p`), and so does a place used the same
way (`ev->deleted`). A node freed through a copy is behind the variables
ahead of it too. Both facts hold for lists that end, which is what toxcore
has. Owned fields show it: an owned field only gets new memory or what
another owned field held, so no node is reached twice.

The check needs three more things for them:

-   A dangling pointer knows the object freed, so a read through a variable
    can leave out what's behind it, also from a place given a value before.
-   The objects reached along a list are beyond the first, not it.
-   The objects reached through one field are apart from those reached
    through another: the data of the nodes isn't a node.

Group announces are a list linked both ways (`next_announce`,
`prev_announce`), with the first in `root_announces`. `remove_announces`
points the neighbours of a node past the node and frees the node. Along
the list hic can't tell the nodes apart, so after the free any node
reached from the list may be the one freed: 23 reports, through `do_gca`
up to `tox_iterate`.

In such a list, the next node points back to a node, so does the
previous one, and the first has none before it. hic takes two fields as a
list like that when every store to them, and to the field holding the
first, has one of two shapes:

-   `add`: a new node gets null as previous, the old first gets the new
    node as previous, the new node gets the old first as next, and the
    first is then the new node.
-   `take`: the node before (or the field holding the first) gets the next
    node, and the node after gets the one before.

Then a node taken out is in no field of the list. A function that takes
out a node it's given says so in its summary. At a call, the free of that
node leaves no marks on the places the caller reaches from the list
through those fields.

### One object through many fields

Every TCP connection holds the `Ev` of its `TCP_Connections`, and the
`TCP_Connections` of every chat holds the `Ev` of the `Messenger`. hic takes
each such field as a separate object. `running` read through one
connection is then another number than through the next, and clearing the
connection changes it. Over a loop of kills, the ways of `ev_del` join.

A shared field gets its value in one place: the constructor stores a
parameter (`temp->ev = ev`). Each call of the constructor stores the new
object in a place under another object, and gives it a field reached from
that same object:

-   `tcp_con->connection = new_tcp_connection(..., tcp_c->ev, ...)`, where
    `tcp_con` is an element of `tcp_c->tcp_connections`.
-   `chat->tcp_conn = new_tcp_connections(..., m->ev, ...)`, where `chat` is
    an element of `c->chats` and `m` is `c->messenger`. Only the callers of
    `init_gc_tcp_connection` say which element `chat` is. hic takes that
    where every call agrees, as it does for sums callers give.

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

hic now finds these pairs from the stores, 69 of them in the tree. A
local given the address of an element once counts as that element, if
nothing in the block it's declared in changes the array or the index:
`chat = &c->chats[i]` in the loop of `do_gc`. So does a parameter of a
static function where every call gives the same kind of element.

The kills wipe the objects they kill, so we needed two more rules.
`group_delete` stores `empty_gc_chat` over the chat, and
`kill_tcp_connection` zeroes the connection.

-   A store of zeros only changes the numbers in the cleared place.
    Nothing is read through the null pointers left there.
-   Fields a constructor stores from its parameters are fixed, and so are
    fields only stored where the object is made. A number read through
    one only changes with the object behind it. The field itself still
    changes, as a wipe clears it.

With these, the tree goes from 290 reports to 258: the 32 of the deleted
list in `group_chats.c` are gone, and nothing new comes. The snapshot
stays at 1220, and the cost goes from 123.5 to 125.2 GB. With either rule
switched off, the tree is back at 290. We have no small spec for the two
rules yet. Cut-down copies of the chain keep `running` steady the same
way, but give no reports even without the rules, so what we can't make
small yet is the report itself.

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
-   Objects of toxcore, in about 90 registrations. The holder goes first,
    or the kill of the object unregisters it. `kill_friend_connections` was
    the one exception: it left `fr_c` as the object of the new connection
    handler of `net_crypto`, which `kill_messenger` kills after. It now
    unregisters it, like the other kills. The kill also removes locked
    friend connections, so removing their callbacks no longer depends on
    conferences unlocking first.
-   Event callbacks store no object: the user data comes with each call to
    `tox_iterate`.

## 5. Handles and their owners

A handle goes back to the module that gave it out. A watch given to the
wrong `Ev` would index the table of the other one. This is also what
`kept-indices.md` needs: a watch given to `ev_mod` is in the table of that
`Ev`.

A full proof would follow each handle from `ev_add` through every copy of
the object holding it. toxcore keeps to a simpler shape, which hic checks
instead:

-   Only the constructor sets the owner field (`tcp_server->ev`).
-   Every handle stored in a place under that object comes from the owner
    of the same object: `ev_add(tcp_server->ev, ...)` for a connection in
    `tcp_server`.
-   Every handle given back from under the object goes to that owner.
-   Objects holding handles only move between places under the same
    object, like `move_secure_connection` moving a connection between the
    queues of one server.

Code that doesn't keep to this gets reported. Taking the owners from the
API instead would cost nothing, but would hide a wrong owner and stop
being true without anyone seeing.

## 6. Locals

A pointer to a local in memory that lives on past the function is a fault
unless the function gives that memory another value before it returns.
`Escape.hs` already finds where such pointers are kept.

## Order and worth

hic reports nothing about lifetimes today, so this adds reports to the
tree before it takes any away: a report for each place hic can't show is
safe. We'd measure that first, on the tree and the snapshot, as a new
kind of report.

-   1 and 2: freeing and reallocating in a function and across calls. This
    covers most of what goes wrong, and the 63 element pointers.
-   3 and 4: kinds of fields, and the order of kills and unregistrations.
-   5: handles, then `kept-indices.md` on top.
-   6: locals.

Each step gets specs that fail first, and the seeded-fault check gets a
kind of seed for each: a use after a free, an element pointer used after a
reallocation, two kills swapped, a destructor that doesn't unregister its
callback, a free without a reset.

# Alternatives Considered

## Taking lifetimes as given

That's what hic does today. It means each proof of buffer sizes and
nullness holds only if no pointer outlives its object, which nothing
checks. We write that in `doc/model/trust.md` now, and keep it until this
is done.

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

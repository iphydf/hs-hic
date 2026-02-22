---
title: Callbacks by object
authors: iphydf
first_proposed: 2026-12-15
last_revision: 2026-12-15
state: DRAFT
---

Callbacks of different objects, and the handlers each can reach.

# Objective

hic resolves a call through a function pointer by the type of the pointer:
any function the program stores as that type may be the one called. That is
too wide where two objects of one struct have different handlers. toxcore
has such a struct. Net_crypto and every group chat each own a
`TCP_Connections`, and each registers its own handler for incoming data.
hic takes the TCP data of a group chat to reach the handler of net_crypto,
and through it the callbacks of the client and the code that reallocates
the chats array. So
the loop in `do_gc` seems to move the array it walks.

## Goals

-   A call through a callback field of an object reaches the handlers
    registered on objects with the same owner, where hic can show the owner.
-   hic infers owners and registrations from the code. No annotations, and
    no names of toxcore in hic.
-   hic keeps every handler of the type for a call with no owner shown.

## Non-goals

-   Telling apart two objects with the same owner field, such as the
    `TCP_Connections` of two group chats. They have the same handlers.
-   The values stored with a callback (`callbacks.md`). This design is only
    about which functions a call reaches.
-   Callbacks registered by clients through the public API. hic doesn't see
    those stores.

# Background

Three places register handlers on a `TCP_Connections`:

-   `new_net_crypto` puts `tcp_data_callback` and `tcp_oob_callback` on
    `temp->tcp_c`.
-   `init_gc_tcp_connection` puts `handle_gc_tcp_packet` and
    `handle_gc_tcp_oob_packet` on `chat->tcp_conn`.
-   The onion client puts `handle_tcp_onion` on `nc_get_tcp_c(onion_c->c)`,
    the object of net_crypto.

`new_tcp_connections` is called in two places, and each result goes into
one field: `Net_Crypto.tcp_c` and `GC_Chat.tcp_conn`.

The call doesn't go straight through that field. It takes two hops:

```c
// TCP_client.c, for a TCP_Client_Connection *conn:
conn->data_callback(conn->data_callback_object, ...);

// TCP_connection.c, the only handler ever put there:
static int tcp_conn_data_callback(void *object, ...)
{
    const TCP_Client_Connection *tcp_client_con = (const TCP_Client_Connection *)object;
    TCP_Connections *tcp_c = (TCP_Connections *)tcp_con_custom_object(tcp_client_con);
    ...
    tcp_c->tcp_data_callback(tcp_c->tcp_data_callback_object, ...);
}
```

The first hop has one handler, so the type is enough. The second needs two
facts about objects:

-   `conn->data_callback_object` is `conn` itself. Every registration is
    `routing_data_handler(con, &tcp_conn_data_callback, con)`.
-   `con->custom_object` is the `TCP_Connections` that holds `con`. The
    only store is in `new_tcp_connection`, and every call is
    `tcp_con->connection = new_tcp_connection(..., tcp_c, ...)` for a
    `tcp_con` in `tcp_c->tcp_connections`.

hic has these today:

-   `SameObjects` finds pairs of paths from one object to the same object,
    such as `tcp_c->tcp_connections[i].connection->ev` and `tcp_c->ev`. It
    knows `custom_object` is only stored by the constructor
    (`sfKept`). It doesn't have the pair that ends at the object itself.
-   `onceFields` are the fields holding memory no other place of the field
    holds. Neither `GC_Chat.tcp_conn` nor `Net_Crypto.tcp_c` is one: the rule
    wants memory from an allocation, and these get the result of a
    constructor.
-   `Effects` keeps one summary of stores for each function. A call through
    a pointer adds the summaries of every target of the type.

We ran probes before writing this:

-   With net_crypto's two handlers taken out of the targets by name, and the
    four other pieces of the `recv_partial` work in place, the tree has no
    reports left, at 1.5% less allocation than before. With the handlers
    in, three reports stay.
-   Taking them out only where `Effects` looks up targets is enough. The
    check of lifetimes uses no targets of its own.
-   The probe is wider than this design. The object of net_crypto loses
    the two handlers too.

# Requirements

-   Safety: a handler is left out of a call only where hic has shown that
    no object reaching the call has it. Every store to a callback field
    that hic can't place under an owner counts for every owner.
-   The check stays modular for everything else. Only functions given an
    object with an owner get more than one summary.
-   Cost: toxcore has two owners of one struct. The functions working on
    that struct are summarised twice. We measure allocation on the tree
    before and after.

# Design Ideas

## 1. Owner fields

An owner field is a pointer field that only ever holds an object made for
it. Every store to it is null, or a local that only ever holds the result
of one constructor and goes nowhere else. A constructor is a function
returning new memory it filled in, as `SameObjects` already has them
(`sfKeeps`). The struct with the field is only copied whole from zeros or
as a move, and nothing takes the address of the field.

The owner of an object is the field it was stored in. Objects of two owner
fields are different objects: each was made by its own call of the
constructor.

For toxcore this gives `GC_Chat.tcp_conn` and `Net_Crypto.tcp_c` as the
owners of `TCP_Connections`.

## 2. Handlers by owner

A registration is a store of a function to a callback field, `x->f = h`.
Most are in a setter, called as `set(e, &h, obj)`. hic writes `e` in the
shortest form (`canonicalFor`), through accessors that return a field of a
parameter (`sfReturned`). A path ending in an owner field registers the
handler for that owner.

A registration with any other `e` counts for every owner of the struct. So
does a store to the field outside a setter, and a call of the setter through
a pointer.

## 3. Objects inside an owned object

A `TCP_Client_Connection` has no owner field of its own. It's made for a
slot in the array of one `TCP_Connections` and points back to it. Two new
pairs for `SameObjects` say so:

-   `x->a = make(..., x, ...)` where the constructor keeps the argument in
    field `f`: then `x->a->f` is `x`. That's the pair we have for
    `make(x->b)`, with the object itself as the argument.
-   `set(x, h, x)` at every call of a setter storing its third parameter to
    `x->g`: then `x->g` is `x`.

With these, hic knows the owner of the object a callback gets:
`tcp_c->tcp_connections[i].connection->custom_object` is `tcp_c`, and
`conn->data_callback_object` is `conn`.

## 4. Summaries by owner

A function works on an owned object when a parameter is a pointer to a
struct with owners, or to a struct only reached from one (design idea 3),
and the function never changes that parameter. `Effects` gives such a
function one summary for each owner, and one for no known owner.

The argument of a call gives the owner:

-   a path ending in an owner field has that owner;
-   a parameter of the caller with an owner, or a path from it staying
    inside the object (design idea 3), has that owner;
-   anything else has no known owner.

A call through a callback field of a parameter with an owner reaches the
handlers of that owner (design idea 2). The handlers are summarised for the
owner of their own arguments the same way, so the owner carries over both
hops.

`do_gc_tcp` calls `do_tcp_connections(chat->log, chat->tcp_conn, userdata)`.
The argument ends in `GC_Chat.tcp_conn`, so the call takes the summary for
that owner. In it, `tcp_c->tcp_data_callback` only reaches
`handle_gc_tcp_packet`.

## Order and worth

1.  Owner fields and the table of handlers by owner, printed for the tree.
    We check it by hand against the three registrations.
2.  The two pairs for `SameObjects`, with specs.
3.  Summaries by owner in `Effects`, with specs that fail first: a small
    program with two owners and a loop like the one in `do_gc`, and the same with a
    registration hic can't place, which must still report.
4.  The tree with the four other pieces. The probe says no reports. The
    design keeps the handlers of net_crypto on its own object, so this run
    tests whether that is enough.

Each step gets a run on the tree, the allocation, and the seeded-fault
check. A seeded fault for step 3: a second registration of net_crypto's
handler on `chat->tcp_conn` must bring the report back.

# Alternatives Considered

## Doing nothing

One report stays (`tox.c` 1274), and the four other pieces of that work
don't land: each alone adds reports.

## Which objects a pointer may point to, for the whole program

An analysis of the whole program could say which owners a pointer may have
at each call. Without keeping callers apart, `tcp_c` in
`tcp_conn_data_callback` has both owners, and nothing is gained. Design
idea 4 keeps callers apart, only for the functions that need it.

## Paths in the summaries

A summary could say "calls field `f` of the object at this path from
parameter `k`", and each caller would put its argument in. That is more
general: it also tells two chats apart. It needs the same two pairs for the
back pointers, and a new kind of effect in every summary. Owners need one
more summary for a few functions.

## Another callback type in toxcore

Group chats could get their own callback type. The call is still through
the one field of `TCP_Connections`, so both types would have to fit it. This
changes C that is fine as it is.

# Open Questions

-   Does the tree get to no reports with the handlers of net_crypto kept
    on its own object? It does: step 4 gave no reports, at 0.3% more
    allocation than before the first step.
-   Should owner fields replace `onceFields` where both apply, or stay a
    separate set?
-   A struct with one owner field gains nothing. We skip those for now:
    only an owner of a struct with more than one gets summaries of its
    own.

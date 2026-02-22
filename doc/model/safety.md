# Hic Safety Model

Hic checks Cimple programs in two layers. We run a type checker (selectable among `refined`, `ordered`, and `simple`), and in `--solver refined` we also run a set of companion whole-program analyses. We list all assumptions behind the refined checks in [trust.md](trust.md).

## Type-system rules

Because we built the three solvers separately, some rules differ between `Refined` (`--solver refined`) and `TypeSystem.Core` (`--solver ordered` and `--solver simple`).

### Nominal identity and permitted casts

We match structs, unions, and enums by declaration name (and type arguments when parameterised), not by field layout. Casting between unrelated struct pointers (e.g. `(struct Beta *)alpha_ptr`) is a type error.

We allow a few explicit exceptions:

- `sockaddr`, `sockaddr_storage`, `sockaddr_in`, and `sockaddr_in6` can be cast among themselves (`Platform.sameObject` in `Refined`, `Core.Base.isNetworkingStruct` in `Standard` and `Ordered`).
- Explicit numeric casts and `const`-preserving casts among `char *`, `uint8_t *`, and `int8_t *` are accepted in `Refined`.
- `TyForce` and `TyBitwise` lower to `SAny` in `Refined` (exempting the expression's type); integer-to-`HANDLE` casts (`Platform.isHandle`), `(LPSTR)` on argument 0 of `WSAStringToAddressA` (`Platform.readOnlyStrings`), and files passed to `--allow-casts` are exempt from cast checks in `Refined`.

### `void *` polymorphism and `nullptr`

We lift each syntactic `void *` in a declaration to a fresh polymorphic parameter rather than treating it as an unchecked universal pointer (`Ptr (TargetOpaque (TIdParam ...))` in `Refined`, `Template` in `Standard` and `Ordered`). This applies recursively, so `void **` becomes a pointer to a pointer to a template.

We represent `nullptr` with `NullPtrTy` (a reference to `NullPtrTy` in `Refined`, and `BuiltinType NullPtrTy` in `Standard` and `Ordered`). Dereferencing a bottom reference or meeting it with a `_Nonnull` requirement produces a conflict.

`Core.Builtins` gives `memcpy` and `memcmp` a single template parameter (`memcpy<T>(T *, const T *, size_t)`) in `Standard` and `Ordered`. `Refined` does not load `Core.Builtins`. As a result, `memcpy(int32_t *, float *, 4)` passes the refined type solver, and we instead check `memcpy` buffer sizes in `BufferSize` and struct or userdata handling in `Lifetimes` and `ObjectTypes`.

### `const` qualifiers

`const` follows `Mutable < Const`, so passing `T *` to `const T *` is allowed.

In `TypeSystem.Core`, a pointer to something that isn't `const` needs the same type behind it. Joining two pointers to different types adds `const` where it's needed (see [lattice.md](lattice.md)). `Ordered` has its own check for assignments in `Ordered/Unification.hs`, which follows C11 6.3.2.3 with `QualState`.

In `Refined`, `Quals` separates semantic `qConst` from physical immutability `qPhysical` (string literals and `const` globals). Under `PMeet`, we allow dropping non-physical `const`, while mutating a physically `const` allocation produces `SConflict`.

### Pointers, arrays, and pointer arithmetic

Both pointers (`T *`) and arrays (`T[]`) allow indexing (`p[i]`, `arr[i]`) in all three checkers. In `Refined`, `decayArray` decays an array to a pointer whenever it is paired with a pointer, and `TypeSystem.Core` can join an array with a pointer.

Adding or subtracting an integer (`p + n`, `p - n`, `p++`) degrades an array to a pointer while keeping element type and qualifiers. `Refined` rejects adding two pointers (`p1 + p2`) and subtracting a pointer from an integer (`n - p`). Subtracting two pointers (`p1 - p2`) produces `int64_t` (`S64Ty`) in `Refined` and `SizeTy` in `Standard` and `Ordered`.

### Nullability

Pointers are not `_Nonnull` by default in any checker. Unannotated pointers default to `QUnspecified` in the type lattices and `MaybeNull` in `Refined.Nullability`. We check explicit `_Nonnull` and `_Nullable` annotations along control flow.

### Ownership (`_Owned`)

In Cimple syntax (`T *_Owned`), `_Owned` is only a static qualifier bit (`QOwned'` vs `QNonOwned'`). Note that `Core.Subtype` and `Refined.Transition` order ownership in opposite directions (see [lattice.md](lattice.md)). None of the checkers implements linear move semantics, use-after-move, or ownership DAGs. We check allocation and lifetime safety in `Refined.Lifetimes` instead.

### Integer types

The type solvers map C integer types (`int`, `unsigned int`, `long`, `unsigned long`, `short`, `size_t`) to `StdType` constructors (`S32Ty`, `U32Ty`, `S64Ty`, `U64Ty`, `S16Ty`, `SizeTy`). `Refined.BufferSize.Integers` models `char` (8-bit), `short` (16-bit), `int` (32-bit), `long long` (64-bit), and `long`, `size_t`, and pointers portably as either 32-bit or 64-bit.

### Unions and tagged unions

AST lifting (`TaggedUnion.hs`) recognises two-field structs `[enum_tag, named_union]`. It lifts `switch` blocks to `Match` and sequential tag and member writes to `TaggedUnionConstruct`, and emits non-fatal inference diagnostics for unguarded accesses or uncoalesced writes.

Flow-sensitive tagged-union checking in `--solver refined` runs in `Refined.Unions`. It tracks the active variant across control flow, invalidates facts through `Effects` on aliasing or effectful calls, allows numeric-only unions without pointer fields, and allows updating the tag and union member together.

## Companion whole-program analyses (`--solver refined`)

`Refined.Inference.solveCollectedWith` lowers the Hic AST back to Cimple and runs six companion analyses alongside the refined type solver.

- `BufferSize` (`Refined/BufferSize/`) checks buffer bounds, pointer arithmetic bounds, `malloc`/`calloc`/`realloc` and `sizeof`/`roomFor` sizes, declared size comments (`/*! ... */`), callback dispatch tables (`Callbacks`), lookup tables (`Held`), assertions, and callee preconditions. It also checks signed overflow and underflow, division and modulo by zero, invalid shifts, and conversions that may change the sign of a number. It doesn't report a conversion that only cuts off high bits (`uint32_t` to `uint8_t`), but checks the sizes and indices calculated from the result.
- `Nullability` (`Refined/Nullability.hs`) runs forward CFG dataflow to check `_Nonnull` and `_Nullable` dereferences, call arguments, returns, uninitialised local pointers and scalars (`unsetRoots`), and uninitialised allocated structs and pointer arrays (`unsetArrays`).
- `Lifetimes` (`Refined/Lifetimes/`, `Holders`, `Lost`, `Chains`, `Linked`, `Counted`, `Owners`, `SameObjects`, `Handlers`, `Effects`) checks use-after-free, double-free, `realloc` invalidation, pointers to local variables after their block or function ends, shared-object dangling pointers across constructor-set paths up to 4 hops (`Holders`), lost counted objects and watches (`Lost`), singly linked lists and queues (`Chains`), doubly linked and flagged lists (`Linked`), trimmed counted arrays (`Counted`), reference-counted owners (`Owners`), and per-owner callback dispatch (`Handlers` and `Effects.ownedCopies`).
- `Unions` (`Refined/Unions.hs`) checks active variants flow-sensitively on unions containing pointer fields.
- `ObjectTypes` (`Refined/ObjectTypes.hs`) tracks client `void *` userdata across callbacks and reports internal functions that cast client `void *` to non-byte or non-`void *` struct types.
- `Platform` (`Refined/Inference/Platform.hs`) enforces OS-layer isolation and bans unsafe libc calls, while `Desugar` (`Refined/Desugar.hs`) reports macros it could not expand.

## Boundaries and limitations

We document external-call assumptions, unchecked library functions, and ABI assumptions in [trust.md](trust.md).

`--solver refined` doesn't report most errors that a C compiler already finds: undefined names, unknown struct fields, wrong argument counts, missing `return` statements, and stores through a pointer to `const`. It also doesn't report memory leaks, except for counted objects and watches (`Lost`).

Cimple does not support `volatile`, `restrict`, anonymous inline structs or unions inside struct declarations, or raw C function-pointer field syntax (we use `typedef` for function pointers).

Several strict-mode type-solver ideas (external escape and contamination of existentials, immutable post-init union tags, and global template isolation) are still marked `pendingWith` in `test/Language/Hic/Refined/InferenceSpec.hs` and are not implemented. Also, `Scoped` AST lifting (`Inference/Passes/Scoped.hs`) emits no leak diagnostics (`featureValidate` returns `[]`).

## Examples

### Heterogeneous callback struct

```c
typedef void my_callback_cb(void *userdata);

struct My_Callback {
    my_callback_cb *cb;
    void *userdata;
};

struct Callbacks {
    struct My_Callback cbs[256];
};
```

In `Refined`, each `void *` becomes a polymorphic parameter on `My_Callback`. When we see `m->cb(m->userdata)`, `recordStructCalls` records the struct self-callback link, and `applyStructCalls` replays it on every instance that accesses both fields (`cbs[0]`, `cbs[1]`, etc., each with its own `TIdInstance` and cached `TIdSkolem`s).

### Tagged union

```c
typedef enum Packet_Type {
    PACKET_INT,
    PACKET_STR,
} Packet_Type;

union Packet_Data {
    int32_t i;
    char *s;
};

struct Packet {
    Packet_Type type;
    union Packet_Data data;
};

static void handle_packet(const struct Packet *_Nonnull p)
{
    switch (p->type) {
        case PACKET_INT: {
            print_int(p->data.i);
            break;
        }

        case PACKET_STR: {
            print_str(p->data.s);
            break;
        }
    }
}
```

`TaggedUnion` lifts `struct Packet` to `TaggedUnion`, the `switch` to `Match`, and `p->data.i` and `p->data.s` to `TaggedUnionMemberAccess`. `Refined.Unions` checks that pointer-bearing members like `p->data.s` are only read when `p->type == PACKET_STR`.

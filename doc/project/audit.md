---
title: Codebase and Documentation Audit
authors: iphydf
first_proposed: 2026-12-16
last_revision: 2026-12-16
state: DRAFT
---

A full audit of `hs-hic` at `full-impl` (`4d94068`), covering soundness bugs,
round-trip defects, test gaps, CLI/build issues, and documentation drift, with
each item classified by whether **code + tests** or **docs** should be updated.

# Architectural Context

`hs-hic` currently houses four distinct layers side by side:

1. **AST reverse-compiler** (`src/Language/Hic/Ast.hs`, `Inference/Passes/*`):
   lifts Cimple patterns (`TaggedUnion`, `Match`, `ForEach`, `Find`, `Scoped`,
   `Raise`) and lowers them back to Cimple.
2. **Ordered and Standard type checkers** (`TypeSystem/Ordered/*`,
   `TypeSystem/Standard/*`, backed by `TypeSystem/Core/*`, `Core/GraphAlgebra`,
   `Core/AlgebraicSolver`): selectable via `--solver ordered` and
   `--solver simple`. These are intentionally kept as side goals to finish on
   `c-toxcore` once the `refined` implementation is in good shape.
3. **Refined lattice and product-automaton solver** (`Refined/{Types,Transition,
   Solver,Context,PathContext,Pretty,Inference,Inference/*}`): runs first under
   the default `--solver refined`.
4. **Flow-sensitive and interprocedural C checkers** (`Refined/{BufferSize,
   Nullability,Lifetimes,Effects,Handlers,Owners,Linked,Counted,SameObjects,
   Desugar}`): added in `4d94068`, invoked inside `solveCollectedWith`
   (`src/Language/Hic/Refined/Inference.hs:111-131`) on the **lowered** Cimple
   AST, bypassing both AST lifting and the `Ordered`/`Standard` type systems.

Much of the documentation drift stems from older docs mixing layers 1, 2, and 3
together without separating them from layer 4.

---

# 1. Active Dataflow Checkers (Code + Tests)

## 1.1 BufferSize, Facts, Integers, and Env

- [x] **Linear inequality solver drops unbounded variables
  (`src/Language/Hic/Refined/BufferSize/Facts.hs:248-254, 371-387`) [CRITICAL]**
  - Fixed in `Facts.hs` by indexing `knownSums` directly from post-normalisation
    `Map.keys g'` and dropping empty normalised sums (removing dead `madeOf` and
    `partsOf`), with regression specs for both `fDefs` and `fLinear` in
    `BufferSizeSpec.hs`. On `c-toxcore`: 0 errors and slightly faster/leaner
    (`-1.8s` CPU, `-644 MB` heap vs baseline).

- [x] **Cross-analysis hole: `(nullptr, 10)` and `(c ? buf10 : nullptr, 10)`
  bypass both `BufferSize` and `Nullability`
  (`Nullability.hs:1019-1046, 1131`; `BufferSize.hs:794-800, 3767, 3826, 3982`;
  `BufferSize/Facts.hs:685-686, 701-702, 779-780`) [CRITICAL]**
  - Fixed in `Nullability.hs`, `BufferSize.hs` (`knownMayNeedNonNull`), and
    `BufferSize/Env.hs` (`isContextParam`), with flow-sensitive `ZeroGuard`
    tracking and regression specs in `NullabilitySpec.hs`. On `c-toxcore`, 0
    false positives remain (the 53 new reports are all genuine missing
    `[_Nonnull SIZE]` annotations on `toxcore/events/*.c` setters passed to
    `memcpy`).

- [x] **Unchecked pointer dereferences and pointer arithmetic
  (`BufferSize.hs:3386-3417`; `Nullability.hs:1090-1144`) [CRITICAL]**
  - `BufferSize.checkStmt` only calls `indexFailures` on `ArrayAccess` and
    `BinaryExpr BopPlus` (with `addr = True`, permitting one-past-the-end).
    `*p`, `p->f`, `p += k`, `p -= k`, `++p`, `--p`, and `p - k` are never
    bounds-checked.
  - *Counterexample*: `uint8_t buf[4]; return *(buf + 4);` reports zero errors.
  - `Nullability.checkStmt` never checks `p + k`, `p - k`, `++p`, `--p`,
    `p += k`, or `p -= k` on `IsNull`/`MaybeNull` pointers (despite the comment
    at line 1068 noting null pointer arithmetic is UB).
  - *Fix*: Check `*p` and `p->f` as `index 0` (`addr = False`), check pointer
    arithmetic/increments with `addr = True`, and check pointer arithmetic
    operands in `Nullability`.
  - Fixed in `Errors.hs` (`NullUse.Offset`), `Pretty.hs`, `Nullability.hs`
    (`walk` checks `Offset` on `++p`, `--p`, `p += k`, `p -= k`, `p + k`,
    `p - k`), and `BufferSize.hs` (`derefFailures` on `*p`/`p->f`,
    `indexFailures` on `p += k`/`++p`, `minusFailures` + backward `movePointer`
    on `p - k`/`p -= k`/`--p`), together with precision fixes for
    `TernaryExpr` condition narrowing in `sizeOf`, trailing-array struct
    allocations in `allocated`, `typedFacts` fallback in `indexFailures`,
    error-code-only functions in `returnCounted`, `fLinear` root range sync in
    `setIntValue`, and sentinel-terminated `const` local pointer arrays
    (`fcSentinels`/`sentinelCappedIn`). On `c-toxcore`, 0 errors remain in
    `toxcore` + `toxav` (`222` in `third_party/cmp`).

- [ ] **Unsound `loopSums` ignores unsigned wraparound and conditional
  subexpressions (`BufferSize.hs:342-486`) [CRITICAL]**
  - Synthesizes `sum(w_c * c) <= entry` from syntactic step deltas without
    proving participating counters cannot wrap around (`uint8_t rem = 5;
    while (i < 100) { buf[i] = 0; ++i; --rem; }` falsely proves `i <= 5`;
    `++b` on `uint8_t` with `i < 300` falsely proves `i <= 255`).
  - `stepsOn` (`416`) walks all `subnodes stmt`, counting increments/decrements
    inside `cond ? ++a : 0`, `0 && --rem`, and `1 || --rem` as unconditional.
  - *Fix*: Require non-wrapping proofs on every counter in a loop sum and ignore
    side effects inside `TernaryExpr`, `BopAnd`, and `BopOr`.

- [ ] **Parameter-index shift on `NonNullParam`/`NullableParam`
  (`Nullability.hs:1271, 1353, 1413`; `BufferSize.hs:1521`;
  `Desugar.hs:377`) [HIGH]**
  - `outSetsIn`, `verifiedSetters`, `besideIn`, `returnedPlaces`, and
    `inlineGetters` extract parameter names with
    `[ p | Fix (VarDecl _ (L _ _ p) _) <- params ]`, silently dropping
    `NonNullParam`/`NullableParam` parameters and shifting all later parameter
    indices down by 1.
  - *Fix*: Share one helper that unwraps `NonNullParam`/`NullableParam` across
    all analyses and add tests with annotated parameter lists.

- [ ] **Integer type, conversion, and UB bugs
  (`BufferSize/Integers.hs:80-83, 147-148, 181-199, 243-247, 301-302`;
  `BufferSize.hs:3399, 3407, 3739, 4124-4154`) [HIGH]**
  - `size_t` / `unsigned long` and `ptrdiff_t` / `ssize_t` / `long` share
    identical `IntType` values, so `keepsValue` (`from == to = True`) silently
    allows `size_t -> unsigned long` (64-to-32 truncation on Windows LLP64).
  - `conversionFailures` (`BufferSize.hs:3739`) checks `itCanHold` (64-bit max)
    instead of `itHolds` (32-bit guaranteed max), letting `uint32_t -> long`
    pass without `TooBigForSigned`.
  - Missing standard types (`short`, `unsigned short`, `signed char`,
    `unsigned char`, `intptr_t`, `uintptr_t`, `intmax_t`, `uintmax_t`) fall back
    to `[0, 2^31-1]` via `arithmeticHolds`, hiding `unsigned char` wraparound
    and `short` overflow.
  - `commonType` on `long + uint32_t` returns unsigned, missing signed overflow
    on LP64 where C usual arithmetic conversions yield signed `long`.
  - No checks for division/modulo by zero, `INT_MIN / -1`, `INT_MIN % -1`,
    negative shifts, shift counts `>= bitwidth` (currently allowed up to 64 and
    evaluated to 0 on 32-bit values), or conversions in compound assignments
    (`+=`, `-=`, etc.) and array/struct initializers.

- [ ] **Aliasing and pair-member invalidation gaps
  (`BufferSize.hs:2127-2134, 2815-2834`) [HIGH]**
  - `beforeStore` (`2826`) and `unknownStore` (`2834`) skip invalidating pair
    members (`not (isPairMember ctx n)`), so aliased `b->data = malloc(1);
    b->length = 1;` leaves `a->length >= 10` intact and hides OOB `a->data[9]`.
  - `beforeStore` (`2822`) checks syntactic `lastStep` equality, so `*p = 0`
    (`Deref`) never invalidates `s->x` or `arr[0]`.
  - Ignores C character-type aliasing (`char *` / `uint8_t *` writing into
    typed objects).

- [ ] **Flat `static` function namespaces across files
  (`Desugar.hs:374, 408`; `Env.hs:600-601, 633, 639-640`; `Held.hs:43-44`;
  `Copies.hs:66, 87`; `Escape.hs:60`; `BufferSize.hs:5214, 6187, 6696-6736`;
  `Nullability.hs:271, 1268, 1332`; `SameObjects.hs:268, 274, 354, 604, 622,
  682`) [HIGH]**
  - All summary, getter, precondition, and contract maps are keyed by bare
    `Text` function name. Two unrelated `static` functions with the same name in
    different `.c` files collide (merging summaries or rewriting calls in one
    file with a getter from another).
  - *Fix*: Scope `static` functions by `(FilePath, Text)` or alpha-rename
    file-local `static` definitions and references in `Desugar.hs`.

- [ ] **Missing libc nullability contracts
  (`Nullability.hs:257-266, 1120-1136`; `Libraries.hs:29-128`) [HIGH]**
  - Standard library functions (`memcpy`, `memmove`, `memset`, `memcmp`,
    `strlen`, `strchr`, `strrchr`, `strcmp`, `qsort`) have no entries in
    `dFunctions`, so `memcpy(nullptr, src, 10)` and `strlen(nullptr)` pass with
    zero errors.

- [ ] **Type/struct/ownership/zeroed modeling bugs in `Env.hs`
  (`BufferSize/Env.hs:93-98, 466-494, 756-824, 841-852, 970-974, 1132-1189,
  1294-1315, 1351-1393, 1511-1540`) [HIGH]**
  - `CType` conflates `T (*p)[N]` with `T *p[N]` (miscomputing `sizeof` of a
    pointer to a typedef'd array).
  - `aggregatesOf` / `layoutR` flattens both `#ifdef` and `#else` struct
    branches into one member list and sums both into `rLow`, and counts
    bitfields as full `sizeof(ty)`.
  - `ownedFieldsOf` misses `ConstDefn`, struct arrays, compound literals,
    structs with `#ifdef` members (absent from `envFieldOrder`), uninitialized
    locals, and `realloc` aliasing.
  - `zeroedFunctions` misses local pointer aliases (`uint8_t *q = v; q[0] = 1;`)
    and does not verify `size` wasn't mutated between `malloc(n)` and
    `memset(v, 0, n)`.
  - `stringBytes` overcounts hex/octal escapes (`"\x41"` returns 3 instead of
    2).
  - `preconditionsOf` misses `abort()`/`exit()` in `exits`.
  - `returnsExprOf` ignores integer promotions and wider constants/fields.

- [ ] **Other localized soundness bugs in `BufferSize`, `Nullability`, `Escape`,
  `Held`, and `Callbacks` [MEDIUM-HIGH]**
  - `BufferSize/Callbacks.hs:96, 131`: `assignedIn` applies `nub`, making
    `length (filter (== obj) assigned) <= 1` always true (`w = w1; w->cb = h;
    w = w2; w->key = k;` falsely paired on one object). Also `unsafe` (`109-120`)
    misses compound-literal struct assignments and embedded structs;
    `growingFields` (`195`) skips `resolveType`, ignores public structs, and
    allows unsigned wraparound via large literals.
  - `BufferSize.hs:7197-7201`: `Safe` phase stops after `summaryRounds = 30`
    and returns unconverged summaries silently.
  - `BufferSize.hs:5081-5097, 7215-7218`: closed-world field bounds
    (`boundFields`, `envFieldRanges`) are applied to public structs even under
    `OpenWorld`.
  - `BufferSize.hs:1820-1858`: `testedCall` omits truncation check when local
    `v` is narrower than `sigReturn`.
  - `BufferSize.hs:2105`: `isZero` checks `LiteralExpr C.ConstId "false"`
    instead of `LiteralExpr C.Bool "false"`.
  - `Nullability.hs:542-554` (`addressArrays`): does not check
    `length es == dim` (`int *const a[4] = {&x, &y}; *a[2]` reports 0 errors).
  - `Nullability.hs:558-580` (`filledArrays`): marks elements `_Nonnull` even
    before the fill call or on paths skipping it, and treats read-only
    `const arr[_Nonnull]` parameters as fillers.
  - `Nullability.hs:1376-1431` (`besideIn`): ignores `withBytes`, public
    structs, whole-struct writes, and leaks `NotNull` across unrelated
    `(cb, obj)` pairs in the same setter.
  - `BufferSize/Escape.hs:77-134`: `roots` misses struct array decay
    (`global = p->arr`); `addressesKept` misses `&arr[i + 1]` and `s.arr`.
  - `BufferSize/Held.hs:77-155, 179-205`: `newBuffer` accepts any non-param
    local or arbitrary `FunctionCall` as a fresh buffer; `putsOf`/`returnOf`
    miss reassigned parameters; `memcpy` check (`141`) matches `p->e` inside
    `src`'s index expression (`memcpy(p->e, other + p->e[0], n)`).
  - `BufferSize/Env.hs:1433-1447` (`isLengthName`): pairs `buf` with any
    immediately following integer ending in `_length`/`_len`/`_size` regardless
    of prefix (e.g. `void f(uint8_t *out, size_t key_size, uint8_t *key)` pairs
    `out` with `key_size`).

## 1.2 Lifetimes, Effects, Handlers, Owners, Linked, Counted, SameObjects, Desugar

- [ ] **`realloc` treated as fresh memory (`stFresh` / `envAllocSizes`)
  (`BufferSize/Env.hs:1508`; `SameObjects.hs:387-389`; `Handlers.hs:115-122`;
  `Lifetimes.hs:1307, 2976`; `Linked.hs:80, 108, 461`;
  `BufferSize.hs:1784`) [HIGH]**
  - Separating fresh allocators from reallocators is needed across all six
    consumers so reallocated aliased pointers are not treated as unique/fresh
    or off-list.

- [ ] **Indirect / function-pointer calls ignored in `Lifetimes`
  (`Lifetimes.hs:1924-1930, 2793-2794, 3537-3542`) [CRITICAL]**
  - `calleeFrees` looks up typedef names in `cxDone` (keyed by function names),
    and `calleeUses`/`calleeWays` require direct `calleeName`. Except for
    `memory_dealloc_cb` and `memory_realloc_cb`, indirect calls assume zero
    frees, zero uses, and zero leftovers.
  - *Fix*: Resolve targets via `Effects.targetsOf` / `Handlers` / `smClient`
    (or record explicitly as an unchecked trust boundary if deferred).

- [ ] **`changeWhole` / `zeroed` / `*arr = empty` wipes dangling marks on all
  array elements (`Lifetimes.hs:1634-1635, 1893-1911, 1960-1971, 2912-2915`)
  [CRITICAL]**
  - `arr` targets `Place o []`; `memset(arr, 0, sizeof(Elem))` or
    `*arr = empty` calls `changeWhole` with `s = []`. Because
    `[] isPrefixOf [Index "1" False, Field "buf"]` is `True`, element 1's
    dangling pointer is erased.

- [ ] **`callWith.answered` suppresses dangling marks across distinct variable
  indices unconditionally (`Lifetimes.hs:3173`) [CRITICAL]**
  - Suppresses dangling marks for any `maySame` index pair without verifying
    `cxOnce` or non-aliasing (`b->items[i].data = b->items[j].data;
    drop_item(b, j); return *b->items[i].data;` reports zero errors).

- [ ] **Variable-index aliasing stores missed by `stored` + `valueBeside`
  (`Lifetimes.hs:1254-1266, 2185-2199`) [CRITICAL]**
  - `t->chats[j].peers = p; free(p); t->chats[i].peers->pending = true;`
    misses `[Index "j"]` when looking up `[Index "i"]` and returns fresh
    `defaultAt` (zero errors).

- [ ] **Other `Lifetimes.hs` soundness gaps [HIGH]**
  - `leftoversAt` (`3698`) omits `fMoved` (unlike `heldObjects` at `1158-1159`),
    dropping dangling pointers reachable through loop-indexed elements.
  - Globals are dropped from `suFrees`, `suLeaves`, `suMoves`, and `suReturns`
    (`fromParam` discards `Global`), and unknown 0-pointer-arg calls default to
    fresh `Made` (`1780-1782`).
  - Struct compound literals (`*out = (Item){ d }`), nested initialiser lists
    (`Outer o = {{d}}`), local pointer arrays (`int *arr[1] = {d}`),
    `memcpy`/`memmove` of structs, and unparseable struct LHS (`*(a + 1) = *b`)
    drop pointer/dangling tracking.
  - Escaping pointers to stack locals (`return &x`, `*out = &x`, `g = &x`) are
    completely unchecked (`leftoversAt:3677` skips `onStack`).
  - `freshOnce` (`1304-1314`) allows self-cycles (`v->next = v`), loop-reused
    allocations, and intermediate pointer rebinding; `selfFields`/`onceFields`/
    `plainLinks`/`insideFields` check `stCopied` directly instead of `around`
    for enclosing wrapper structs.
  - `cxEscaped` (`1452`) misses `&arr[i]`, `&s.f`, `&(v)`, and array-to-pointer
    decay.
  - Recursive SCC fixpoint (`3904-3910`) stops after 6 rounds without a
    conservative fallback.

- [ ] **`Effects.hs` bugs [CRITICAL/HIGH]**
  - `mayChange _ Anything [LOwn "arr"]` returns `False` (`205`), `given Anything`
    drops `LOwn` array args (`1014-1016`), and `movedFrom` (`891`) only follows
    the LHS of `+`/`-` and misses ternaries.
  - `intoNew` (`605-619`) is broken by local variable shadowing in sibling
    blocks.
  - `functionTargets` (`380-381`) drops declared-only (undefined) functions
    taken as values; `protoType` (`844-869`) fails to normalize struct typedefs
    and top-level parameter `const`, dropping valid callback targets.
  - `smAddressable` (`471-478`) misses top-level initialisers (`static int *p =
    &g.field;`); `bytesThrough` (`754-755`) assumes client callbacks write zero
    bytes.

- [ ] **`Handlers.hs` bugs [CRITICAL/HIGH]**
  - `hdCarriers` (`78`) checks `isJust` instead of `(== Just probe)` (despite
    the comment on line 94), tagging results with the wrong owner.
  - `hdCallbacks` (`80-86`) ignores `stAddressed`, `stCopied`/`around`,
    non-zero initialisers/compound literals, `outside` calls to public setters,
    and setters stored in global tables (`209-210`).
  - `valuesOf` (`251-260`) treats globals and `static` locals as function
    locals; `ownerOf` (`229-230`) steps blindly through `UopDeref`/
    `ArrayAccess`; `hdCarry` (`96`) flattens multi-step `sfBacks` paths.

- [ ] **`Owners.hs` and `countedFields` bugs [CRITICAL/HIGH]**
  - `Owners.hs:238`: `Map.fromList` silently drops holder conflicts when one
    field is released to two different holders.
  - `Owners.hs:210-213, 172`: `moves` omits `around` for embedded structs;
    `variableStores` ignores control-flow order; misses `InitialiserList`.
  - `BufferSize.hs:1739-1805`: `countedFields` checks `w->deleted` in `cond`
    without checking polarity or operator (`if (!w->deleted) return;` passes!),
    allows early returns after `--h->count`, skips whole-struct writes on
    holder/flag structs, ignores `op == C.AopEq` on `isTrue rhs`, and ignores
    unsigned wraparound on `++h->count`.
  - `Lifetimes.hs:3923` (`NotLetGo`): checks `not (fsUnlessNull fr)` instead of
    `fsSure fr` (a conditional `maybe_free(w)` passes).

- [ ] **`Linked.hs` and `Counted.hs` bugs [CRITICAL/HIGH]**
  - `Linked.hs:85-86, 260-261, 328-330, 588-589`: matches allowed stores by
    `(pathOf lhs, pathOf rhs)` instead of AST node identity, whitelisting bad
    stores elsewhere in the same function.
  - `Linked.hs:148-152, 106-114, 73, 248, 543-579`: `unlinks` ignores returns
    and frees between `s1` and `s2`; `adds` flattens `if`/`else` branches and
    omits `v->prev = nullptr`; missing `around` checks and `InitialiserList`
    checks; `Lifetimes.hs:2936` exempts all arguments of a sweep call.
  - `Counted.hs:105-123, 139-163`: `grows` allows multiple `++h->count` after
    one store and self-assignment `items[k] = items[k]`; `callsIn` never checks
    loop condition prevents unsigned underflow (`for (i = count; i >= 0; --i)`).

- [ ] **`Desugar.hs` rewrite bugs (`Desugar.hs:41-80, 231, 255-307, 327-328,
  354-396, 404-466`) [HIGH]**
  - `unrollSmallLoops` (`327-328`) uses `length xs` as the array size even for
    explicitly sized arrays (`int a[10] = {1, 2};` unrolls only 2 iterations,
    hiding 2..9) and does not reject `Goto`/`Label`.
  - `inlineGetters` (`370-396`) ignores local/param shadowing and narrowing or
    signedness-changing return types.
  - `storeInitialisers` (`255-307`) omits zero-initialization of trailing
    omitted fields and silently overwrites `#ifdef` struct variants.
  - `writeOutMacros` (`41-80`) lacks cycle guards, linearly mutates macros
    across `#ifdef`/`#else`, and duplicates side-effecting macro arguments.
  - `settleDefined` (`231`) misses `#ifndef FOO ... #endif` without `#else`.
  - `nameConditionCalls` (`404-466`) evaluates only one of C's unspecified
    operand orders for side-effecting calls in conditions.

- [ ] **`SameObjects.hs` non-termination, crash, and soundness bugs
  (`SameObjects.hs:258, 596, 620-629, 661-670, 711-722`) [HIGH]**
  - `canonicalWith` (`711-722`) can infinitely loop on symmetric `Same` pairs
    (`a -> b -> a`); `settled` (`620-623`) falsely succeeds when writers are in
    different functions.
  - `fnParams fn !! i` (`258`) crashes with index-out-of-bounds on static
    variadic functions.
  - `sameType` (`661-670`) fails open on untyped/cast `realloc`.
  - `startsBefore` (`596`) compares `AlexPn` source offsets instead of CFG
    dominance.

---

# 2. Refined Type Solver & Inference (Code + Tests)

- [ ] **Broken `PMeet` existential unpacking
  (`Refined/Transition.hs:1131-1135, 1164-1167`) [CRITICAL]**
  - `stepObjectPackR` / `stepObjectPackL` apply `fmap (\idL' -> next idL' bodyR) sL'`,
    pairing each type argument of a concrete nominal struct against the entire
    existential body (`i32` vs `My_Callback<T>` -> instant `SConflict`).

- [ ] **Missing pointer/array invariance and `const` soundness
  (`Refined/Transition.hs:342-419, 442-448, 492-497, 906, 989, 1018`;
  `Refined/Inference/Types.hs:143`) [CRITICAL]**
  - `TargetObject` and `Arr` always pass `[Covariant]`; passing `const T*` to
    `T*` silently produces `Quals False False` with no conflict (see also
    `TransitionSpec.hs:422-428`).
  - `stepReference` never checks `isContradiction` for `qPhysical`.
  - `refineVarL`/`refineVarR` invert `qPhysical` (`||` for `PJoin`, `&&` for
    `PMeet`, opposite to `stepObject`/`stepReference`).
  - `Ownership` ordering in `Refined/Transition.hs:353-355` is the opposite of
    `TypeSystem/Core/Qualification.hs:65`.

- [ ] **Broken `RFunction` contravariance and `CInherit` one-way inheritance
  (`Refined/Transition.hs:325, 918-920`; `Refined/Solver.hs:194`) [CRITICAL]**
  - `stepFunction` applies `Contravariant` (`PMeet -> PJoin`), so meeting
    `RFunction [S32Ty]` with `RFunction [F32Ty]` joins to `SAny` with no
    conflict.
  - `TargetFunction` swaps `(aR, aL)` and `(teRefineL, teRefineR)` in `env`,
    but `Solver.hs:194` recomputes `(True, not (psOneWay ps))` from `psOneWay`,
    allowing call sites under `CInherit` to refine callee definitions.

- [ ] **Existentials, De Bruijn canonicalization, and `PJoin` bugs
  (`Refined/Inference/Lifter.hs:90-95`; `Refined/Transition.hs:514-517,
  1091, 1189-1208`; `Refined/Context.hs:73, 85, 92`) [HIGH]**
  - `TIdDeBruijn` is never constructed anywhere in `src/` (`Lifter.hs` keeps
    raw refinable `TIdParam`s).
  - `stepObjectExistential` (`1091`) pushes `[0..k-1]` repeatedly for nested
    existentials, breaking `eqTid` on outer binders (`[0, 0]` maps index 1 to
    0). `pushMapping` masks values to 4 bits (`.&. 0xF`) despite capping depth
    at 30, and `getMapping` has no `idx < 0` check.
  - `stepObjectNominal` existential promotion (`1189-1208`) drops `psNodeR`,
    ignores `teFixed`, and fails to increment `depthR`.
  - `PJoin` is never emitted anywhere by `Refined.Inference`.

- [ ] **Hash-only `Eq`/`Ord`, non-termination risks, and Skolem key collisions
  (`Refined/Context.hs:56-60`; `Refined/Solver.hs:97, 123, 215`;
  `Refined/Transition.hs:102-104, 136-149, 210-221, 541-543, 811-818, 854,
  986-1022, 1072`) [HIGH]**
  - `MappingRefinements` implements `Eq` and `Ord` solely via 64-bit XOR
    `mrHash` (no map tie-breaker), and `Solver.hs:215` checks only `mrHash` to
    detect refinement changes.
  - `getEffectiveNode` and `boundVarKey` lack cycle guards while
    `stableCompareTID` is non-total (masks `TIdInstance` to 32 bits, hashes
    `TIdName` and `TIdSkolem`), allowing 2-cycles `A -> B -> A`.
  - `getStableNodeIdent'` maps every `Ptr` node to `(9, 1)`, causing
    `TIdSkolem` `variableKey` collisions across distinct pointer expressions
    (`(&a)->cb` vs `(&b)->cb`).
  - `getEffectiveNode` passes a single `depth` down variable chains; several
    sites read/bind raw `psNodeL`/`psNodeR` instead of `effIdL`/`effIdR`.
  - `Solver.hs:97, 123` uses `Map.fromList` keyed by `ProductState` (ignoring
    origin/file), silently dropping constraints with colliding keys.

- [ ] **Lattice / Safety Algebra bugs and dead code in `Refined.Transition`
  (`Refined/Transition.hs:251-296, 323, 367-390, 451-489, 571-581, 598-637,
  1220-1231`) [MEDIUM-HIGH]**
  - `(VSingleton S32Ty 2) join (VSingleton S32Ty 3)` falls through to
    `SConflict` instead of widening to `VBuiltin S32Ty`.
  - Several `PJoin` catch-alls return `SConflict` instead of `SAny`.
  - `isBot'`/`isTop'` collapse entire `VVariant`/`RFunction`/`VNominal` nodes
    if any child is `Bot`/`NullPtrTy` and never memoize `False` results.
  - `VProperty`/`VSizeExpr` vs `VBuiltin` (`451-489`) is asymmetric, bypasses
    `isContradiction`, and sets `qPhysical = qPhysical qR` despite the comment
    on line 453 saying to force `False`.
  - Shadowed/dead code at lines `571-581` (`VBuiltin NullPtrTy`) and
    `1220-1231` (`teCurrentPath` is always `emptyPath`).

- [ ] **Additional `Refined.Inference.*` bugs & `pendingWith` gaps
  (`Refined/Inference.hs:401, 479, 533-544, 630-666`;
  `Refined/Inference/Translator.hs:151-179, 225-234, 259-264`;
  `Refined/Inference/Substitution.hs:70-95`; `Refined/Pretty.hs:73, 76`)**
  - `ConstDefn` (`Inference.hs:479`) reverses constraint order
    (`addConstraintCoerced loc ctx nid iId`), rejecting
    `const int32_t x = sizeof(int32_t);`.
  - `Translator.nodeToTypeInfo` and `Inference.collectFunction` drop
    `NonNullParam`, `NullableParam`, `TyBitwise`, and `TyForce` to
    `Unsupported`/`SAny` and omit them from `tsVars`.
  - `collectRefinementsCimple` (`Inference.hs:401`) throws `error` on unhandled
    nodes.
  - `VSizeExpr` (`Inference.hs:630-666`, `Transition.hs:1302-1348`) ignores
    `BopPlus` (accepting `sizeof(T) + 16` and dropping terms in
    `sizeof(T) + sizeof(T)`), drops duplicate property terms, and hashes only
    `VNominal` names.
  - Cyclic `substitute` (`Substitution.hs:70-95`) leaves stale back-edges to old
    node IDs; standalone `VoidTy` allocates duplicate nodes in `Translator.hs`.
  - `Pretty.hs:73, 76` uses `T.pack $ show $ lexemeText l`, printing extra
    quotes (`struct "Foo"`).
  - 7 `pendingWith` specs in `test/Language/Hic/Refined/InferenceSpec.hs`
    (`552, 907, 1043, 1079, 1164, 1180, 1332`), notably line 907 (`"a pointer
    parameter stored in a void * field loses its type"`) and line 1079
    (`"unrelated uses of global templates are not yet isolated"`).

---

# 3. AST Lifting and Lowering (Code + Tests)

- [ ] **`TaggedUnionMemberAccess` hardcodes `PointerAccess` on lowering
  (`Ast.hs:148-152`; `Passes/TaggedUnion.hs:257-265, 512-513`;
  `Refined/Inference.hs:123`) [CRITICAL]**
  - Lifts both `.` and `->` accesses but stores no `isPtr :: Bool` and always
    lowers to `C.PointerAccess` (`s.data.mem` -> `s->data.mem`), breaking round
    trip and corrupting the lowered AST fed to `BufferSize`/`Nullability`/
    `Lifetimes`. Also drops union field source locations via `dummyLexeme`.

- [ ] **`Context.collectContextWith` inserts every `C.Struct` into `ctxUnions`
  (`Inference/Context.hs:50-53, 59-65`; `Passes/TaggedUnion.hs:184-202, 331`)
  [HIGH]**
  - Any 2-field struct `{ Enum tag; SomeStruct payload; }` is falsely promoted
    to a `TaggedUnion`.
  - Commented/bitfield/array members yield `""` in `extractEnumMember` and
    `extractMemberName`, which matches every enum via `"" isSuffixOf x`.

- [ ] **Other `TaggedUnion` and `Type` pass bugs
  (`Passes/TaggedUnion.hs:70-81, 173-177, 204-255, 275-310, 368-380, 416-448,
  497-506`; `Passes/Type.hs:36-56`) [HIGH]**
  - `infer` does not thread local `VarDeclStmt` bindings across `CompoundStmt`,
    causing `switch (local_tu.type)` to fail lifting and emit false diagnostics;
    `updateFromParam` ignores `Commented`/`NonNullParam`/`NullableParam`.
  - `inferGetter` ignores object/`isPtr` of `thenExpr`, accepts `->` while
    lowering to `.`, and never checks `tagField`, `unionField`, or `(tagVal,
    member)` correspondence; `validateFile` for `TaggedUnionGet` is a no-op;
    `inferTagGetter` never checks `tagField == tuTagField`.
  - `partitionCases` drops comments/`#ifdef` inside `switch` and moves
    `default:` to the end; `isSupportedBody` rejects unbraced `case X: break;`;
    `validateFile` skips `TaggedUnionConstruct` subexpressions; `matchObjName`
    collapses `a->x` and `a->y` to `"a"` while rejecting `events[0]`.
  - `Type.getType` does not resolve typedefs on member types.

- [ ] **`Iteration` pass crashes and mislifts
  (`Passes/Iteration.hs:59-66, 109, 141, 146-153, 177-181, 189-203, 217-275,
  342, 350-354`) [HIGH]**
  - `stripHic` crashes with `error "Unexpected HicNode in identifyContainers"`
    when a `for` loop indexes a `TaggedUnionMemberAccess` inside a `Match`.
  - `findUsages` wildcards `IterationElement`'s iterator (`_`), corrupting
    nested loops (`for (i...) for (j...) arr[j]`).
  - `inferFind` breaks round trip on braceless `if`, never checks `return`/
    `break`, and unconditionally swallows the next statement after any
    `for { if (...) }` loop as `fOnMissing`.
  - `isAssigned` misses `arr[++i] = 0`, `(i) = 5`, and `&i`; `inferFor` ignores
    init value, bound/op, and bound mutation; `findLoop` only inspects the
    first loop in a block; `substitute` ignores shadowing and drops source
    locations.

- [ ] **`Raise`, `Transition`, and `Engine.fixpoint` bugs
  (`Passes/Raise.hs:37-76`; `Ast.hs:106-109`; `Inference.hs:24-30`;
  `Inference/Engine.hs:49-59`) [MEDIUM-HIGH]**
  - `Raise.isErrorValue` treats positive literal `1` as an error sentinel and
    matches any assignment (mislifting `examples/test-net-pack.c`), and accepts
    `-false`/`-nullptr`.
  - `HicNode.Transition` has no inference or lowering pass and crashes `lower`.
  - `Engine.fixpoint` discards the `State Bool` change flag and hardcodes 3
    iterations.

---

# 4. `TypeSystem.Core`, `Ordered`, and `Standard` (Kept as Side Goals)

Once `refined` is in good shape and work resumes on making `--solver ordered`
and `--solver simple` handle `c-toxcore` well, these bugs in `TypeSystem.Core`
need fixing:

- [ ] **`VTypeRef` subtyping ignores nominal type names
  (`TypeSystem/Core/Subtype.hs:149-153`) [CRITICAL]**
  - Matches `(VTypeRef rAct _ asAct, VTypeRef rExp _ asExp)` without comparing
    the names (`struct Alpha <: struct Beta` returns `True`). Missed by
    QuickCheck because `Arbitrary (TypeInfo p)` (`Core/TypeSystem.hs:445-465`)
    omits `TypeRef` and 7 other constructors.
- [ ] **Co-inductive `seen` set omits `QualState`
  (`TypeSystem/Core/Subtype.hs:60-65`) [HIGH]**
  - Caches `(iAct, iExp, swapped)` without `q`, allowing a covariant visit in a
    function return to poison an invariant mutable pointer check in a parameter.
- [ ] **`stepSubtype` ignores `isConst` past level 1
  (`TypeSystem/Core/Subtype.hs:38, 40`) [HIGH]**
  - Accepts `int *** <: const int ** const *`, violating C11 6.3.2.3.
- [ ] **`VTemplate` subtyping ignores index, nullability, and ownership
  (`TypeSystem/Core/Subtype.hs:148`) [HIGH]**
- [ ] **Integer subtyping/widening uses `Ord StdType`
  (`Subtype.hs:97`; `Transition/Atoms.hs:116-118`; `Core/TypeSystem.hs:109-125`)
  [HIGH]**
  - Claims `uint8_t <: int8_t`, `int8_t <: uint16_t`, `int64_t <: size_t`.
- [ ] **`TypeGraph.lfp` drops qualifiers on eliminated `VTemplate` nodes
  (`TypeSystem/Core/TypeGraph.hs:299-308`) [MEDIUM]**
- [ ] **Re-enable commented-out lattice properties
  (`TypeSystem/Core/LatticeSpec.hs:546-548, 558-561`) and resolve the 8
  `pendingWith` specs across `TypeSystem/{Core,Ordered,Standard}`.**
- [ ] **Review test-only modules `TypeSystem.Core.Solver` and
  `TypeSystem.Core.Substitution`** (no callers in `src/` or `tools/`).

---

# 5. CLI, Build, Tooling, Dead Code & Test Suite Health

## 5.1 CLI & Build Config (Code)

- [ ] **`tools/hic-check.hs` exit-code and UX bugs (`tools/hic-check.hs:284-333,
  365, 380-408, 471-477`)**
  - Exits `0` when `--solver ordered` or `--solver simple` reports type errors.
  - Prints `"Type check successful."` on line 303 before running `--solver
    refined`.
  - Omits `"... and N more errors elided."` on refined failures when errors
    exceed `--max-errors`.
  - Inference `progDiagnostics` are never fatal; `--stop-after` earlier than
    `PhaseSolving` still runs Global Inference and writes `null` JSON files for
    skipped phases.
  - `checkFile` (`471-477`) writes to hardcoded `/tmp/hic-check-*.ast` and uses
    `callProcess "diff"` (which throws `IOException` on exit code 1); line 311
    calls `B.readFile` without catching `IOException`.
  - Clean up ~15 unused imports causing `-Wunused-imports` under `-Wall`
    (`hic.cabal:131`).
- [ ] **Fix `cimple` version bounds (`stack.yaml:5`, `hic.cabal:116`)**
  - Code pattern-matches on `C.AttrAllocSize` (added in `cimple` `0.0.33`;
    workspace `hs-cimple` is `0.0.34`), while `stack.yaml` pins `cimple-0.0.32`
    and `hic.cabal` says `cimple >=0.0.28`, breaking `stack build` and
    `.github/docker/Dockerfile`.
- [ ] **Fix scripts & Bazel/Cabal hygiene**
  - `tools/run-hic-check.sh:18-24`: breaks `--allow-casts foo.c` by treating
    every `*.c` argument as an input source; writes `hic-check.log` into
    workspace root.
  - `run-profile.sh:4`: hardcodes a machine-specific nix `.stack-work` hash
    path and `/src/workspace/c-toxcore/...`.
  - `tools/BUILD.bazel:32`: unused `mtl` dep; `BUILD.bazel:143-146` redundant
    glob; `BUILD.bazel:214-238` compiles `TestUtils.hs` twice; mirror or
    document `BUILD.bazel`/`tools/BUILD.bazel` `ghcopts` in `hic.cabal`.

## 5.2 Test Suite & Structural Hygiene (Code + Tests)

- [ ] **Fix 5 neutered regression tests in `LifetimesSpec.hs`
  (`LifetimesSpec.hs:1285, 1337, 1391, 2085, 2152`)**
  - The 4 positive way-splitting tests and the negative control (`2152`) all
    expect the exact same output (`["on list watch", "ev_del#2 watch"]`)
    because `Flagged` list suppression masks way-splitting.
- [ ] **Fill major unit-test coverage gaps**
  - Add dedicated specs for `Desugar`, `Counted`, `Owners`, `Linked`, and
    `BufferSize/{Facts,Integers,Escape,Held,Callbacks,Env}`.
  - Expand `SameObjectsSpec` (currently 2 tests), `EffectsSpec` (currently 5
    tests, missing 2-hop `callbacks-by-object` and `mayChange`),
    `HandlersSpec` (8 tests), `ContextSpec`, and add `ClosedExcept` tests to
    `LifetimesSpec`.
- [ ] **Delete 100%-dead code**
  - `src/Language/Hic/Refined/Lattice.hs` (0 callers anywhere).
  - `Refined/Solver.hs:59-80` (`TypeSummary`, `SolverEnv`, `FilterResult`).
  - `Refined/Context.hs:125-132` (`unsafeGetTag`, `unsafeGetId`).
  - Unused `PathContext` constructors/helpers (`pcAliases`, `simplifyPath`,
    `ParamRoot`, `InstanceRoot`, `IndexStep`, `VarStep`, `EqConst`, `NotConst`),
    or wire them up if needed.
  - Dead `updateEnv` in `Passes/Iteration.hs:42, 284-309`; decide whether to
    wire `examples/*.c` into tests/docs or remove them.
- [ ] **Refactor structural debt**
  - Break up the 7,324-line `BufferSize.hs` monolith (including the 25-field
    `Named` constructor at line 6848) into focused submodules.
  - Deduplicate AST helpers (`unwrapParam`, `stripParensAndCasts`,
    `isZeroLiteral`, `assignedVars`, `fieldAt`) across `BufferSize`,
    `Nullability`, `Desugar`, `SameObjects`, `Callbacks`, and `Env`, and align
    `BufferSize` vs `Nullability` desugaring pipelines (`copiesPerTable`).
  - Replace partial `foldl1`/`foldr1`/`minimum`/`maximum`/`Map.!`/`IntMap.!`/
    `!!`/`fromJust`/`error` calls with `NonEmpty` or safe lookups.
  - Replace hardcoded toxcore names (`Effects.hs:1126-1140`,
    `Linked.hs:206`, `Platform.hs:69`) and the unsafe `Platform.keepsNothing`
    `crypto_*` prefix wildcard (`Platform.hs:98-100`) with explicit allowlists
    or project configuration.

---

# 6. Documentation vs. Code Alignment

## 6.1 Documents to Update

| File | Current Drift | Action |
|---|---|---|
| `README.md` (`L21-30`) | Links to nonexistent `doc/design.md`; swaps `Hic.hs` and `Inference.hs`; omits Refined/BufferSize/Nullability/Lifetimes. | **Update Docs** |
| `doc/overview.md` (`L47-75`) | Lists unimplemented `Index`, `Any`, `All`, `Transition`, and compound-literal `TaggedUnionConstruct`. | **Update Docs** |
| `doc/engine/pipeline.md` (`L3-122`) | Describes legacy `Ordered` pipeline as `cimple-hic`; omits `PhaseInvariants`; misnumbers phases; claims Phase 7 uses Phase 6 types and a fixpoint; omits default `--solver refined`. | **Update Docs** (scope clearly to `--solver ordered` and add a top-level note pointing to `refined`) |
| `doc/engine/inference.md` (`L4-125`) | Claims `Any`/`All`/`Index`, `inferIteration` export, bound/init/`return`/`break` checks, and Phase 6 type validation. | **Update Docs** (+ fix `Iteration.hs` bugs in **Code**) |
| `doc/guide/debugging.md` (`L42-105`) | Wrong module names (`Hic.hs`/`Inference.hs`), broken inline bash fence, missing `structural-invariants`, nonexistent `.narFacts` / `output-inference.json` / `.hirNodes`, ignores `--solver refined` default. | **Update Docs** |
| `doc/model/safety.md` (`L22-303, 377-380`) | Claims `_Nonnull` by default, `_Owned` linear moves, no raw `T*` indexing, no kill rule, LP64 `long=i64`/`short=i16`, `ptrdiff_t = int64_t`, `pthread_create` whitelist, and `Scoped` leak diagnostics. | **Update Docs** (separate target design / lattice spec from implemented C checkers) |
| `doc/paper.md` (`L66-157`) | Claims DAG linear ownership, hard rejection of `FlavorMixed` and unlifted loops, and Toxcore evaluation of unimplemented features. | **Update Docs** |
| `doc/model/lattice.md` (`L12-350`) | Uses obsolete `RigidNodeF = Bottom \| Top \| Node` / `packNode` syntax; contradicts `Refined` on `NullPtr` collapse, index promotion, `const` synthesis, symmetric numeric decay, `sizeof(T) + 16`, and De Bruijn canonicalization. | **Update Docs** (+ fix `Refined.Transition` bugs in **Code**) |
| `doc/engine/solver.md` (`L8-222`) | Mixes `Ordered`/`GraphAlgebra` (which `Refined.Solver` does not use) with `Refined`; claims zero recursion / totality (violated by `error`/`fromJust`), Escape Rule, evidence-based promotion, opaque minimization, and Skolem scope bounding. | **Update Docs** |
| `doc/model/polymorphism.md` (`L7-114`) | Mixes `Ordered` SCC generalization (Secs 1-4) with `Refined` (Sec 5); broken ref to "Section 6.B"; claims global template isolation (`pendingWith`). | **Update Docs** (+ fix `InferenceSpec:1079` in **Code**) |
| `doc/model/trust.md` (`L3-98`) | Omits `Platform.returnsAtMost`, `findsCharacter`, `keepsNothing` (`crypto_*` wildcard), `neverReturns`, `onlyReleases`, `writesOnlyZeros`, `returnsZeros`, `copiesBytes`, `HeapAlloc`, `ifreq`/`ifconf`/`IP_ADAPTER_INFO`, `OpenWorld` closed-struct field bounds, `isLengthName` pairing, `Nullability`'s `length >= 1 => NotNull`, `addressArrays`/`filledArrays`/`appendedLists`, `modularDifference`, `growingFields`, `bytesThrough` client-callback assumption, and indirect-call lifetime blind spot; omits `lifetimes` from line 3. | **Update Docs** (+ tighten unsound heuristics in **Code**) |
| `doc/project/diagnostics.md` (`L19-81`) | All checkboxes `[ ]`, though Phases 1, 2, and 4 are already implemented (Phases 3 and 5 remain unimplemented). | **Update Docs** |
| `doc/project/toxcore.md` (`L6-923`) | Reaches 0 reports (`L657`) while retaining stale `Waiting (62)`, `Still guesses (21)`, `Order`, and resolved Open Questions (`modularDifference`, `besideIn`, `ClosedExcept`, `splitBuilds`). | **Update Docs** |
| `doc/project/lifetimes.md` (`L1-1245`) | Stale `last_revision: 2026-12-03` and *"hic has no notion of freeing today"* framing; mixes implemented pieces (Ideas 1, 2, 5, parts of 4) with unimplemented ones (Idea 6 locals, Idea 3 unified field kinds, general shared-object outliving, two-variable `Guard`s). Module header `Lifetimes.hs:6-7` also still says *"design idea 1"*. | **Update Docs** (+ update `Lifetimes.hs` header) |
| `doc/project/callbacks.md` (`L1-252`) | Still `DRAFT` with future-tense "Order and worth" even though Steps 1-5 are implemented; Step 4 claims direct table stores work (`Callbacks.hs` handles setters only). | **Update Docs** (+ fix `Callbacks.hs` `nub` bug in **Code**) |
| `doc/project/callbacks-by-object.md` (`L1-238`) | Still `DRAFT` though implemented; drifts from code on `makers`/`stCopied`, `ownerOf`/`hdGetters`/direct stores, `hdSelves`, and demand-driven `ownedCopies`. | **Update Docs** (+ fix `Handlers.hs` bugs in **Code**) |
| `doc/project/kept-indices.md` (`L1-204`) | Still `DRAFT`; Ideas 2-4 were superseded by C checks, `callSums`, `Held.hs`, and `Linked.hs`. | **Update Docs** (mark superseded/archived) |

---

# 7. Recommended Execution Order

1. **Critical soundness fixes + failing-first specs in active checkers (§1):**
   - `Facts.afterAnother` index bug, `(nullptr, len)` cross-analysis hole,
     `*p`/`p += k` bounds and null checks, `loopSums` wraparound/short-circuit,
     `NonNullParam` index shift, `realloc` in `stFresh`, `Handlers.hdCarriers`
     `probe` check, `Callbacks` `nub` bug, `Owners.Map.fromList`, `Lifetimes`
     (`changeWhole`, indirect calls, `answered`, index aliasing, `fMoved`,
     globals, compound literals/`memcpy`), `Effects.mayChange LOwn`, `Linked`
     AST node identity, `countedFields` flag polarity/`fsSure`, `Desugar`
     `unrollSmallLoops`, `Integers` LLP64/`itHolds`/UB checks, and the 5
     neutered `LifetimesSpec` tests.
2. **Refined type solver, AST inference & CLI/build fixes (§2, §3, §5.1):**
   - `stepObjectPackR`/`L`, `const` directionality, `CInherit`/`TargetFunction`,
     `ConstDefn`, `MappingRefinements` `Eq`/`Ord`, `getEffectiveNode` cycle
     safety, `TIdSkolem` key collision, `TaggedUnionMemberAccess` `isPtr`,
     `Context.ctxUnions`, `Iteration` crash/nested-loop/`Find` bugs, `hic-check`
     exit codes, and `stack.yaml`/`hic.cabal` `cimple` bounds.
3. **Documentation reconciliation (§6):**
   - Fix `README.md`, complete `doc/model/trust.md`, update/archive
     `doc/project/*.md`, and clearly delineate `refined` vs `ordered`/`simple`
     in `doc/model/*`, `doc/engine/*`, `doc/guide/debugging.md`, and
     `doc/paper.md`.
4. **Structural cleanup (§5.2):**
   - Deduplicate AST helpers, split `BufferSize.hs`, remove dead code/imports,
     replace partial functions, and expand missing test suites.
5. **Side goal: `TypeSystem.Core`, `--solver ordered`, and `--solver simple`
   (§4):**
   - Fix `Subtype.hs` (`VTypeRef`, `QualState` in `seen`, `stepSubtype`,
     `VTemplate`, `StdType` ordering) and `TypeGraph.lfp`, re-enable commented
     lattice specs, and drive `ordered`/`simple` on `c-toxcore`.

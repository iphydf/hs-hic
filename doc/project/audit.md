---
title: Codebase and Documentation Audit
authors: iphydf
first_proposed: 2026-12-16
last_revision: 2026-12-17
state: DRAFT
---

A full audit of `hs-hic` (originally at `full-impl` `4d94068`; unchecked code
items re-verified on `2026-12-17` against `fa0c001` plus staged Fix #9 and the
extracted `Env.structsWithin`/`Env.structsAround` helpers), covering soundness
bugs, round-trip defects, test gaps, CLI/build issues, and documentation drift.
Each item is classified by whether **code + tests** or **docs** should be
updated. Section 6 (documentation) was not re-audited on `2026-12-17`.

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
   Desugar}`): invoked inside `solveCollectedWith`
   (`src/Language/Hic/Refined/Inference.hs:112-132`, alongside
   `Platform.checkPlatformUse` at line 128) on the **lowered** Cimple AST
   (`map lower ast`, line 125), independently of the `Refined` solver and the
   `Ordered`/`Standard` type systems. They do not bypass Layer 1 lifting, but
   in the normal CLI `tools/hic-check.hs:334-345` runs a round-trip diff gate
   first (aborting on structural mismatches); `--exemplars` and direct library
   callers skip that gate, and `dummyLexeme` location drops slip past it.

Most documentation drift comes from older docs mixing layers 1-3 together
without separating layer 4.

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

- [x] **Unsound `loopSums` ignores unsigned wraparound and conditional
  subexpressions (`BufferSize.hs:342-486`) [CRITICAL]**
  - Synthesizes `sum(w_c * c) <= entry` from syntactic step deltas without
    proving participating counters cannot wrap around (`uint8_t rem = 5;
    while (i < 100) { buf[i] = 0; ++i; --rem; }` falsely proves `i <= 5`;
    `++b` on `uint8_t` with `i < 300` falsely proves `i <= 255`).
  - `stepsOn` (`416`) walks all `subnodes stmt`, counting increments/decrements
    inside `cond ? ++a : 0`, `0 && --rem`, and `1 || --rem` as unconditional.
  - *Fix*: Require non-wrapping proofs on every counter in a loop sum and ignore
    side effects inside `TernaryExpr`, `BopAnd`, and `BopOr`.
  - Fixed in `DataFlow.hs` (`atLoopHead` now receives back-edge facts, and
    `loopStructure` traverses `cfgSuccs` in reverse DFS order so loop bodies
    precede loop exits in reverse postorder and sequential loops converge before
    downstream loops run) and `BufferSize.hs` (shared `stepEval` /
    `anyEvaluated` / `evaluatedExprs` / `walkEvalFacts` C evaluation-order
    walkers used by `loopSums`, `assignments`, `statementExprs`,
    `evaluatedWithFacts`, `callsWithFacts`, and `overflowFailures`; `loopSums`
    verifies candidates on back-edge facts with a Houdini greatest-fixpoint
    per-path inductive check on branching loops; `stepsOn`/`moved` mark updates
    inside `TernaryExpr`, `BopAnd`, and `BopOr` as unknown; `assignments`
    evaluates short-circuiting/branching operators path-sensitively; `narrow`
    folds constant boolean/integer literals). On `c-toxcore`, all checkers
    (BufferSize, Nullability, Lifetimes, Owners, and Refined types) produce
    byte-for-byte identical output to Fix #3: 0 errors in `toxcore` + `toxav`
    and `222` in `third_party/cmp`.

- [x] **Parameter-index shift on `NonNullParam`/`NullableParam`
  (`AstUtils.hs:124`; `Nullability.hs:1571, 1654, 1716`; `BufferSize.hs:1648,
  5503`; `Desugar.hs:390`; `BufferSize/Env.hs:1434-1442`) [HIGH]**
  - `outSetsIn`, `verifiedSetters`, `besideIn`, `returnedPlaces`, and
    `inlineGetters` extracted parameter names with
    `[ p | Fix (VarDecl _ (L _ _ p) _) <- params ]`, silently dropping
    `NonNullParam`/`NullableParam` parameters and shifting all later parameter
    indices down by 1; `AstUtils.getParamName` also missed `NullableParam`.
    (Note: `hs-cimple`'s parser emits `TyNonnull`/`TyNullable` since v0.0.24,
    so the wrapper bug only affected programmatically constructed Cimple ASTs,
    but `Env.hs:paramsOf.nonnull` also had a real parsed-C bug: it checked
    `nonnullType ty` on array parameters like `int *_Nonnull arr[]` -- marking
    a nullable array of nonnull elements as nonnull -- while missing
    `DeclSpecArray Nonnull` and `TyOwner`/`TyForce`/`TyBitwise`.)
  - *Fixed*: Added shared `unwrapParam` in `AstUtils.hs` (stripping
    `NonNullParam`, `NullableParam`, `Commented`), defined `getParamName` via
    `unwrapParam`, replaced all ad-hoc parameter matchers across
    `Nullability.hs`, `BufferSize.hs`, `Desugar.hs`, `BufferSize/Env.hs`,
    `BufferSize/Copies.hs`, and `Effects.hs` (preserving 0-based C argument
    positions with `zip [0 ..]`), and fixed `Env.hs:paramsOf.nonnull` for array
    parameters and `TyOwner`/`TyForce`/`TyBitwise`. Added regression tests in
    `NullabilitySpec.hs` and `BufferSizeSpec.hs`. Verified `bazel test
    //hs-hic:testsuite` passes and `-c opt` on `c-toxcore` (`96.27s` CPU,
    `132.26 GB` heap, `620.2 MB` max residency) produces byte-for-byte
    identical diagnostics across all checkers (0 errors in `toxcore` + `toxav`,
    `222` in `third_party/cmp`).

- [x] **Integer type, conversion, and UB bugs
  (`BufferSize/Integers.hs:81-85, 148-151, 184-203, 232-233, 240-252, 308-311`;
  `BufferSize.hs:1186, 1257, 2723, 3641, 3649, 4033-4053, 4413-4446`) [HIGH]**
  - `size_t` / `unsigned long` and `ptrdiff_t` / `ssize_t` / `long` share
    identical `IntType` values (line 192), so `keepsValue` (`from == to = True`,
    line 311) preserves ranges and symbolic `Lin` forms across
    `size_t -> unsigned long` (64-to-32 truncation on Windows LLP64).
    `inlinedCall.fits` (`2723`) and `intValueOf.sameType` (`1257`) also equate
    them via `(itRank, itSigned)`. (`conversionFailures` checks sign changes
    only, not same-signedness narrowing.)
  - `conversionFailures` (`BufferSize.hs:4050`) checks `itCanHold` (64-bit max)
    instead of `itHolds` (32-bit guaranteed max), letting `uint32_t -> long`
    and `uint8_t -> char` pass without `TooBigForSigned`.
  - Missing Cimple-valid types in `intTypes` (`Integers.hs:184-203`):
    `intptr_t`, `uintptr_t`, `intmax_t`, `uintmax_t`, `long int`,
    `long signed int`, and Windows/BSD types (`DWORD`, `WORD`, `BYTE`, `BOOL`,
    `INT`, `UINT`, `LONG`, `ULONG`, `SHORT`, `USHORT`, `CHAR`, `UCHAR`,
    `LONGLONG`, `u_long`, `u_int`, `u_short`, `u_char`). Note: `hs-cimple` does
    not lex `short`, `unsigned short`, `signed char`, or `unsigned char`
    (programmatic ASTs only). For 32/64-bit missing types, `arithmeticHolds`
    (`[0, 2^31 - 1]`) is conservative; the real soundness bug is that
    `integerType` returns `Nothing`, silently disabling `conversionFailures`
    and `overflowFailures` (and `arithmeticHolds` is unsound for narrow 8/16-bit
    types like `BYTE`/`WORD`/`u_char`/`u_short`). In `c-toxcore`, `long int`
    (`Messenger.c:1296`), `long signed int` (`net_crypto.c:115, 2605-2623`),
    `uintptr_t` (`os_event.c:298`), `DWORD`, `BOOL`, `INT`, and `u_long` are
    actively used.
  - `commonType` on `long + uint32_t` (`Integers.hs:240-252`) returns unsigned,
    missing LP64 signed overflow (`4446`) and `NegativeToUnsigned` (`4039`). Needs
    an `itMayBeSigned` flag (or `Maybe Bool`).
  - No checks for division/modulo by zero, `INT_MIN / -1`, `INT_MIN % -1`,
    negative shifts, or shift counts `>= bitwidth` (`BopLsh` allows `< 64`
    regardless of width; `BopRsh` allows any `s1 >= 0` and evaluates
    `uint32_t x >> 32` to `[0, 0]`; `arith` allows `y == 64` and negative `x`;
    `BufferSize.hs:1186` converts the shift count to the promoted LHS type).
    Also no conversion checks on compound assignments (`+=`, `-=`, etc., `3641`)
    or non-expanded initialisers (arrays, `ConstDefn`, nested structs, enums,
    bitfields, or initialisers with calls; plain scalar local struct
    initialisers are checked via `Desugar.storeInitialisers`). In `c-toxcore`:
    170 div/mod, 80 shifts, 307 compound assignments.
  - *Fixed* (Fix #16, `Integers.hs`, `Env.hs`, `Core/Errors.hs`,
    `Core/Pretty.hs`, `BufferSize.hs`): added `itFamily` (separating `"long"`
    from `"size"` so `size_t`/`unsigned long` and `ptrdiff_t`/`ssize_t`/`long`
    are no longer equal in `keepsValue`, `sameType`, and `inlinedCall.fits`)
    and `itMayBeSigned` (set on `commonType` platform-dependent mixes such as
    `long + uint32_t`, cleared on non-negative enums in `Env.enumType`, and
    checked in `conversionFailures` and `overflowFailures` using the
    signed-platform `signedRange` while keeping clamping `undefinedOverflow` on
    strict `itSigned`); switched `ToSigned` in `conversionFailures` from
    `itCanHold` to `itHolds`; added missing Cimple-valid integer types
    (`intptr_t`, `uintptr_t`, `intmax_t`, `uintmax_t`, `long int` /
    `long signed int` / `signed long` / `unsigned long int` / `long long int`
    variants, Windows/BSD aliases `DWORD`/`WORD`/`BYTE`/`BOOL`/`INT`/`UINT`/
    `LONG`/`ULONG`/`SHORT`/`USHORT`/`CHAR`/`UCHAR`/`LONGLONG`/`u_long`/
    `u_int`/`u_short`/`u_char`, and C99 `(u)int_{fast,least}{8,16,32,64}_t`)
    plus `intConstMacro` for `(U)INT{8,16,32,64,MAX}_C`; updated `promote` per
    C11 6.3.1.1p2 so sub-`int`-rank types with `itCanHold` exceeding `int` (such
    as `uint_fast16_t`) do not collapse to signed `int`; added conversion
    checks on compound assignments (via shared `assignToBinOp`, also preserving
    compound-assignment ranges in `assignments`), non-expanded array/struct
    initialisers, and `CompoundLiteral`s; fixed shift-count conversion to
    `promote <$> ivType ib` instead of LHS type, tightened `arith` (`x >= 0`,
    `0 <= y < 64`) and `rangeArith`/`arithmetic` shift width checks against
    `fewestBits t`; added `DivisionByZero`, `DivisionOverflow`, and
    `InvalidShift` variants in `Core/Errors.hs` / `Core/Pretty.hs` and checked
    div/mod/shift (plus `/=`, `%=`, `<<=`, `>>=`, skipping floating-point
    division) in `overflowFailures` (keying `overflowsOnce` on `(loc, kind)`).
    Added 6 regression specs (and updated 4 existing `a->entries_count`
    `div0` expectations) in `BufferSizeSpec.hs`. `bazel test
    //hs-hic:testsuite` passes (`2435 examples, 0 failures, 15 pending` in
    `30.5s`, 0 new warnings); `-c opt` `c-toxcore` (`83.35s` CPU / `83.30s`
    elapsed, `111.88 GB` heap, `619.8 MB` max residency, 17 pre-existing
    warnings) adds 17 reports vs Fix #15 (10 real LLP64 32-bit
    `long signed int` truncation/overflow reports in `net_crypto.c:2606-2652`,
    4 Win32 `QueryPerformanceFrequency` `freq.QuadPart` div-by-zero checks in
    `mono_time.c:71-75`, 2 Win32 `sizeof(sockaddr_in/6)` -> `INT` in
    `os_network.c:288,303`, and 1 Win32 `net_socket_to_native` -> `uintptr_t`
    in `os_event.c:298`).
  - *Follow-up* (`Inference/Libraries.hs`, `BufferSize.hs`,
    `BufferSize/Env.hs`, `BufferSize/Integers.hs`, `doc/model/trust.md`,
    `BufferSizeSpec.hs`): renamed `Win_Large_Integer` to `LARGE_INTEGER`, added
    `typeSizeAtMost` (`sockaddr_in` and `sockaddr_in6` `<= 128`, applied in
    `envNamedSize`), added `outFieldAtLeast` (`QueryPerformanceFrequency`
    `QuadPart >= 1`, appended in `leftBy`), allowed terminal direct `Field`
    access on undeclared non-pointer structs in `inOwnMemory`, and generalised
    `rangeArith C.BopMod` to C99/C11 signed remainder by a positive divisor.
    Documented `typeSizeAtMost` and `QueryPerformanceFrequency` in
    `doc/model/trust.md` and added `ok_qpf` and `ok_sockaddr` regression specs.
    All 6 false Windows/socket reports are gone; 11 verified Win64 LLP64/HANDLE
    findings remain (`10` `net_crypto.c:2606-2652`, `1` `os_event.c:298`).

- [x] **Aliasing and pair-member invalidation gaps
  (`BufferSize.hs:1678-1679, 2298-2321, 3012-3031`) [HIGH]**
  - `beforeStore` (`3023`) and `unknownStore` (`3031`) skip invalidating pair
    members (`not (isPairMember ctx n)`), so aliased `b->data = malloc(1);
    b->length = 1;` leaves `a->length >= 10` intact and hides OOB `a->data[9]`.
    (Note tension with `doc/model/trust.md:69-70`, which says objects with
    different names are assumed distinct; replacing `forgetPlaces` with
    `forgetPaths` is needed to restore pair invariants cleanly.)
  - `beforeStore` (`3016-3020`) checks syntactic `lastStep` equality, so
    `*p = 0` (`Deref`) never invalidates `s->x` or `arr[0]`, and `arr[i] = 0`
    never invalidates `arr[0]` or `arr[j]`. Reuse `Effects.smAddressable` to
    contain false positives (~1,495 `*p = ...` writes in `c-toxcore`).
  - Intraprocedurally ignores C character-type aliasing (`char *` / `uint8_t *`
    writing into typed objects): `beforeStore`/`unknownStore` require exact
    `CType` equality and `storedTo.mayAlias` (`2298-2321`) checks
    `itBytes a == itBytes b`. (Interprocedurally, `Effects.mayChange` already
    handles byte/void aliasing via `smRaw` and `smAddressable`; reuse them
    intraprocedurally too. `c-toxcore` has 0 direct `(char *)&var` casts in
    `toxcore`/`toxav`, and 5 in `third_party/cmp/cmp.c`.)
  - *Fixed* (Fix #17, `Effects.hs`, `BufferSize.hs`): extended `Effects.storeAt`
    to emit `LOwn v` for stores into non-escaping local arrays; replaced
    syntactic `lastStep`/exact-`CType` checks in `BufferSize.beforeStore` and
    `unknownStore` with `Effects.storeAt` + `Effects.mayChange` (preserving
    distinct `inOwnMemory` roots and distinct constant indices on the same
    root), switched both from `forgetPlaces` (skipping `isPairMember`) to
    `forgetPaths` so aliased pair members are invalidated and restored cleanly;
    switched `storedTo.mayAlias` to `Effects.storeAt` + `Effects.mayChange`
    (retaining signed/unsigned matching-rank/family dereference aliasing for
    C11 6.5p7 while skipping array-base invalidation on element stores), and
    applied `storedTo` alongside call effects in `step` when a statement both
    calls and stores. Added 4 regression specs in `BufferSizeSpec.hs`. `bazel
    test //hs-hic:testsuite` passes (`2439 examples, 0 failures, 15 pending` in
    `28.1s`, 0 new warnings); `-c opt` `c-toxcore` (`83.89s` CPU / `83.86s`
    elapsed, `112.11 GB` heap, `611.8 MB` max residency, 17 pre-existing
    warnings) produces an empty non-timing diff vs Fix #16.

- [x] **Flat `static` function namespaces across files (15 modules) [HIGH;
  LOW on `c-toxcore`]**
  - All summary, getter, precondition, and contract maps are keyed by bare
    `Text` function name across `Desugar`, `Env`, `Held`, `Copies`, `Escape`,
    `Callbacks`, `BufferSize`, `Nullability`, `SameObjects`, `Effects`,
    `Handlers`, `Owners`, `Linked`, `Counted` (plus `Lifetimes.hs:4032` omits
    checking `call elem subnodes defn` for `cxTrims`), and `Lifetimes`. Two
    unrelated `static` functions with the same name in different `.c` files
    collide (e.g. `envZeroed`, `inlineGetters`, `declsOf`, `stFresh`,
    `startsBefore`).
  - `c-toxcore` currently has 0 cross-file `static` collisions and 0
    `static`-vs-global collisions (enforced by unity builds and `tokstyle`'s
    `DeclaredOnce`), though 12 `static` function names also appear as locals or
    parameters in other files (conservative false-escaping only).
  - *Fixed (Fix #19)*: Added `scopeStatics` (run inside `desugar` right after
    `settleDefined`, before `storeInitialisers` / `inlineGetters`) and
    `unscopeStatic` in `Desugar.hs`. Only colliding `static` functions in `.c`
    files (appearing in more than one distinct `.c` `FilePath` or matching any
    non-`static` declaration/definition) are alpha-renamed with a per-`FilePath`
    `#tu<n>` suffix, keeping same-file `#ifdef` variants and `splitBuilds`
    copies unified, renaming matching `CallbackDecl` entries, and respecting
    parameter, local, `ForStmt`, and `PreprocDefineMacro` shadowing. Stripped
    the suffix in `BufferSize.failureError`, `Nullability.nullErrors` (exporting
    shared `unscopeNullUse`), and `Lifetimes.checkLifetimes`; scoped pre-desugar
    `parsedNamesByFile` lookups in `BufferSize.unnamed` to the defining file for
    renamed statics; and added the `call \`elem\` subnodes defn` guard to
    `Lifetimes.cxTrims`. Added 3 regression specs in `BufferSizeSpec.hs`
    (cross-file isolation + shadowing, `static`-vs-global + clean diagnostics,
    and same-file `#ifdef` unification). `bazel test //hs-hic:testsuite` passes
    (`2447 examples, 0 failures, 15 pending` in `31.7s`, 0 new warnings: 17
    pre-existing); `-c opt` `c-toxcore` (`83.60s` CPU / `83.56s` elapsed,
    `110.06 GB` heap, `628.9 MB` max residency, 16 pre-existing warnings)
    produces an empty non-timing diff vs Fix #18 (`205` in `toxcore` + `toxav`,
    `222` in `third_party/cmp`).

- [x] **Missing libc nullability contracts
  (`Nullability.hs:267-276, 1357-1382`; `Libraries.hs:38-92`;
  `BufferSize/Env.hs:1512-1531`) [HIGH]**
  - Standard library functions (`memcpy`, `memmove`, `memset`, `memcmp`,
    `memchr`, `strlen`, `strnlen`, `strchr`, `strrchr`, `strstr`, `strcmp`,
    `strncmp`, `strcpy`, `strncpy`, `strcat`, `strncat`, `strdup`, `qsort`,
    `bsearch`, `snprintf`, `vsnprintf`, `atoi`, `strtol`, `fopen`, `fclose`,
    etc.) had no entries in `dFunctions`, so `strlen(nullptr)`,
    `qsort(nullptr, ...)`, `snprintf(buf, 10, nullptr)`, and C99/C11 UB
    `memcpy(nullptr, src, 0)` passed with zero errors.
  - *Fixed*: Added C99/C11 `<string.h>`, `<stdlib.h>`, and `<stdio.h>`
    nullability contracts in `Libraries.hs:libraryDecls` (strict `_Nonnull` on
    `mem*` per C99/C11 7.24.1p2; `_Nullable` `s` paired with `n` in
    `Env.hs:builtinFunctions` for `snprintf`/`vsnprintf` per C99 7.19.6.5p2;
    `memchr` added to `Env.hs:builtinFunctions` as well). Added regression tests
    in `NullabilitySpec.hs` and `BufferSizeSpec.hs`, typed `addrinfo.ai_addr`
    as `uint8_t *_Nonnull` in `Libraries.hs` (and `doc/model/trust.md`), and
    added 2 one-line guards in `c-toxcore` (`announce.c:415` and
    `group_connection.c:420`, both fixing real C11 0-byte `memcpy(..., nullptr, 0)`
    UB). Verified `bazel test //hs-hic:testsuite` passes and `-c opt` on
    `c-toxcore` (`96.73s` CPU, `132.29 GB` heap, `608.9 MB` max residency)
    produces 0 errors in `toxcore` + `toxav` and `222` in `third_party/cmp`.

- [x] **Type/struct/ownership/zeroed modeling bugs in `Env.hs`
  (`BufferSize/Env.hs:99-103, 473-487, 763-831, 851-861, 983-987, 1032-1041,
  1143-1204, 1314-1334, 1371-1410, 1540-1552`) [HIGH]**
  - `CType` (`99-103`) conflates `typedef T Arr[N]; Arr *p;` (and `&arr`) with
    `T *p[N]`, inflating `sizeof(p)` / `sizeof(&arr)` by `N`x via `typeBytes`
    (`983-987`) and peeling `ctDims` before `ctPointers` in `deref` /
    `isBufferType`. (`hs-cimple` does not parse direct `T (*p)[N]` syntax;
    `c-toxcore` has 0 hits. Wide refactor across `CType` consumers.)
  - `aggregatesOf` / `layoutR` (`473-487, 851-861`) flattens both `#ifdef` and
    `#else` struct/union branches into one member list (inflating `rLow`), and
    counts bitfields as full `sizeof(ty)`. (`c-toxcore`: 0 bitfields; 4 `#ifdef`
    aggregates, all self-sized.)
  - `ownedFieldsOf` (`1032-1041, 1143-1194`) misses `ConstDefn` (fires on
    `os_*_obj` / `*_Funcs` in `c-toxcore`, benign `const` vtables today), struct
    arrays, compound literals (1-element `(Foo){p}` parses in `hs-cimple`),
    structs with `#ifdef` members (absent from `envFieldOrder`, so `zip [] es`
    spoils nothing instead of failing closed), uninitialized locals, `realloc`
    aliasing (accepts `s->f = realloc(other, n)`), whole-struct assignments, and
    storing one fresh local into two fields.
  - `zeroedFunctions` (`763-831`) misses local pointer aliases
    (`uint8_t *q = v; q[0] = 1;`), `rootedAt` misses casts/`+`/`-`/`?:`, and
    `isWipe` uses syntactic equality without verifying `size` was unmodified
    between allocation and `memset`. (`c-toxcore`: only `mem_alloc` matches.)
  - `stringBytes` (`1199-1204`) overcounts hex/octal/unicode escapes (`"\x41"`
    returns 3 instead of 2; `c-toxcore`: 0 hits).
  - `preconditionsOf` (`1371-1410`) misses `Platform.neverReturns`
    (`abort()`/`exit()`) in `exits` -- conservative false-positive bug (spurious
    caller `PreconditionFails`), not a soundness bug (`c-toxcore`: 0 `exit`, 2
    `abort`, none followed by `assert`).
  - `returnsExprOf` (`1314-1334`) omits the wrapping `CastExpr ret` when all
    parameters share `ret`'s type, ignoring integer promotions (`uint16_t +
    uint16_t`) and wider constants/`sizeof`/casts (`x + 1ULL`) and retaining
    unwrapped symbolic `Lin` forms in `BufferSize.hs:1212-1219`. (Wider struct
    fields are already safe: a struct parameter never equals integer `ret`, so
    the cast is always added. Watch 3 `uint16_t` helpers in `c-toxcore`:
    `forwarding.c:58`, `group_announce.c:105`, `group_moderation.c:276`.) Also
    `inlinedCall.fits` (`BufferSize.hs:2722`) checks `itCanHold` instead of
    `itHolds` for constant arguments.
  - *Fixed* (Fix #14, `Env.hs`, `BufferSize.hs`): failed closed on `&arr`
    (`typeOfExpr` returns `Nothing`) and pointer-to-array typedefs `Arr *p`
    (`resolveType` returns `unknownType`; full `CType` refactor remains
    deferred to Step 13, and `c-toxcore` confirmed 0 `&arr` / `Arr *p` hits);
    dropped structs/unions containing bitfields or preprocessor branches in
    `aggregatesOf` so `layoutR` returns `unknownRange`; hardened
    `ownedFieldsOf` against uninitialised locals, multi-field reuse of one fresh
    local, duplicate declarations, non-zero `ConstDefn`/struct arrays/1-element
    compound literals/`#ifdef`-guarded structs, and whole-struct assignments
    (while allowing all-zero writes via `isZeroValue` and destructive moves
    immediately followed by zeroing the source, covering `move_secure_connection`
    and `group_chats.c` swap-and-pop); hardened `zeroedFunctions` against
    pointer aliases, casts/`+`/`-`/`?:` in `rootedAt`, modified/side-effecting
    sizes, and duplicate declarations (seeded from `freshAllocs`); fixed hex,
    octal, and unicode escape skipping in `stringBytes`; guarded `returnsExprOf`
    cast omission on `itRank >= int` and `noWidening` (and switched
    `inlinedCall.fits` to `itHolds`). `preconditionsOf`/`neverReturns`
    (false-positive-only, 0 hits in `c-toxcore`) is intentionally deferred.

- [x] **Other localized bugs in `BufferSize`, `Nullability`, `Escape`, `Held`,
  and `Callbacks` [MEDIUM-HIGH]**
  - `BufferSize/Callbacks.hs:100-107, 136`: `assignedIn` applies `nub`, making
    `length (filter (== obj) assigned) <= 1` always true (`w = w1; w->cb = h;
    w = w2; w->key = k;` falsely paired; active only under `ClosedExcept`).
    Dropping `nub` alone is insufficient: also count `VarDeclStmt` inits,
    `UopAddress`, and parameter reassignment.
  - `BufferSize/Callbacks.hs:114-125, 167-214`: `unsafe` misses compound-literal
    and embedded structs standalone (mitigated at its sole caller by
    `withBytes` = `initialisedWith` + `inStructs`), and still misses
    whole-struct `AssignExpr` and `&outer->inner`. `growingFields` (`167-214`)
    ignores public structs (`smPublic`), compares `showNodePlain` without ruling
    out side effects (`190`), and calls `AstUtils.parseInteger` (`213`) instead
    of `Integers.parseIntLiteral` (crashing on `0x10U`). In its consumer
    `BufferSize.hs:6413` (`growing`), wraparound is delegated to
    `envFieldRanges`, which blocks normal cases, except `maybe True` fails open
    if `(st, f)` was dropped during `Checking`.
  - `BufferSize.hs:7187, 7527`: `Safe` phase stops after `summaryRounds = 30`
    and returns unconverged summaries silently.
  - `BufferSize.hs:5409-5425, 7543`: closed-world field bounds (`boundFields`,
    `envFieldRanges`, and unfiltered `envFields`) ignore `World`, `opaque`, and
    `smPublic`. (`c-toxcore`: 0 hits under `ClosedExcept`, ~50 structs defined
    in internal `.h` headers under `OpenWorld`.)
  - `BufferSize.hs:2009-2040, 4624`: `resultBounds` (shared by `testedCall` and
    `returnedCall`) omits a truncation check when `v` is narrower than
    `sigReturn` (and `uncast` strips explicit narrowing casts); `fcCallTests`
    also does not check `v` is unmodified in `cond`. Check `keepsValue` against
    the call's known range so `Messenger.c:2519` and `announce.c:200` stay
    clean.
  - `BufferSize.hs:2289-2294`: `isZero` checks `LiteralExpr C.ConstId "false"`
    instead of `LiteralExpr C.Bool "false"` -- precision bug (falls back to
    `forgetPlaces`), not soundness. Reuse `Env.zeroInitialiser`.
  - `Nullability.hs:606-617` (`addressArrays`): does not check
    `length es == dim` (`int *const a[4] = {&x, &y}; *a[2]` reports 0 errors)
    or block-local shadowing. (`c-toxcore`: all 5 local `*const` pointer arrays
    are unsized `[]`.)
  - `Nullability.hs:623-645` (`filledArrays`): marks elements `_Nonnull` flow-
    insensitively (before the fill call or on paths skipping it), treats
    read-only `T *_Nonnull const arr[_Nonnull]` parameters as fillers
    (`const T *_Nonnull` is still writable), and omits shadowing checks.
    (`c-toxcore`: only 1 match, `ev.c:125`, clean under dominance + non-const
    element pointer.)
  - `Nullability.hs:1679-1735` (`besideIn`): ignores `withBytes`, public
    structs, whole-struct writes, and leaks `NotNull` across unrelated
    `(cb, obj)` pairs in the same setter (also compares `showNodePlain` without
    checking side effects). (`c-toxcore`: 0 multi-pair setters; 0 public-struct
    hits under `ClosedExcept`.)
  - `BufferSize/Escape.hs:95-104, 111-139`: `roots` misses struct array decay
    (`global = p->arr`). `addressesKept` misses `&arr[i + 1]` via `pathOf`
    and `s.arr` without `Env`/`types`.
  - `BufferSize/Held.hs:79-159, 184-208`: `newBuffer` accepts any non-param
    local (including globals) or arbitrary `FunctionCall` as a fresh buffer;
    `putsOf` rejects reassigning `p` but misses reassigning the value param `v`;
    `returnOf` misses reassigning `p`; `memcpy` check (`143-146`) matches `p->e`
    inside `src`'s index expression (`memcpy(p->e, other + p->e[0], n)`).
    (`c-toxcore`: `BS_List.ids` in `list.c` is the only table; keep in-place
    `mem_vrealloc` at `list.c:71` accepted.)
  - `BufferSize/Env.hs:1447-1471` (`isLengthName`, `outLengthParam`): pairs a
    buffer with any immediately following integer ending in `_length`/`_len`/
    `_size` regardless of prefix. (`c-toxcore` scan of 645 pairs: 0 unrelated
    pairs, 2 active false pairs on `os_realloc`/`os_secure_realloc` missing
    `GNU_ALLOC_SIZE`, and **17 legitimate mismatched-prefix pairs** such as
    `out_list`/`list_size` and `packet`/`max_packet_length` -- do not enforce
    naive exact-prefix equality.)
  - *Note (Fix #14)*: all localized sub-items except public-struct gating
    (Step 6) and `os_realloc`/`os_secure_realloc` (`hs-cimple` `Parser.y:752-756`
    rejects `GNU_ALLOC_SIZE` on `static` functions; `c-toxcore` left unchanged)
    are fixed in `Callbacks.hs` (dropped `nub` in `assignedIn`, counted
    `VarDeclStmt`/`UopAddress`/param entry, added `unsafe` whole-struct/compound-
    literal/`&outer->inner` checks closed over `structsWithin` excluding
    `isZeroValue`, guarded `growingFields` with `changesNothing` and switched
    to `parseIntLiteral`), `Held.hs` (fresh/null/in-place-realloc `newBuffer`,
    param reassignment checks in `putsOf`/`returnOf`, `withinArray` for
    `memcpy`/`memmove`), `Escape.hs` (struct array decay in `roots`,
    `addressedRoot` + `s.arr` decay in `addressesKept`), `Nullability.hs`
    (lexically scoped `addressArrayReads` with explicit-dim checks, `coWritable`
    + CFG-dominance + single-decl checks in `filledArrays`, per-pair
    `verifiedSetters` + `changesNothing` + `withBytes`/whole-struct exclusion +
    base-field modification checks in `besideIn`), and `BufferSize.hs`
    (`resultBounds` `keepsValue` across intermediate casts + `fcCallTests`
    unmodified-cond check, `summaryRounds = 30` conservative fallback,
    `zeroInitialiser` reuse, `growing` `envWrittenFields` check). Added 16
    regression specs in `BufferSizeSpec.hs` and `NullabilitySpec.hs`. `bazel
    test //hs-hic:testsuite` passes (`2424 examples, 0 failures, 15 pending` in
    `30.0s`, 0 new warnings); `-c opt` `c-toxcore` (`86.92s` CPU / `86.87s`
    elapsed, `116.64 GB` heap, `598.4 MB` max residency) has 0 errors in
    `toxcore` + `toxav` and 0 non-timing diff vs Fix #13 (`222` in
    `third_party/cmp`).
  - *Fixed* (Fix #15, `Effects.hs`, `BufferSize.hs`, `Nullability.hs`):
    exported `publicStructs` (`smPublic`) from `Effects.hs`; computed
    `externalStructs` in `BufferSize.hs` (all `.h` structs/unions under
    `OpenWorld`, or `smPublic` under `ClosedExcept`, closed over
    `structsWithin`), gated `growingFields`, `boundFields`, `envFieldRanges`,
    and `envFields` on it, exported `sizeExternal`, and passed
    `sizeWithBytes <> sizeExternal` into `Nullability.besideIn`. Added 5
    regression specs in `BufferSizeSpec.hs` and `NullabilitySpec.hs`. `bazel
    test //hs-hic:testsuite` passes (`2429 examples, 0 failures, 15 pending` in
    `30.5s`, 0 new warnings); `-c opt` `c-toxcore` (`83.52s` CPU / `83.50s`
    elapsed, `111.33 GB` heap, `611.1 MB` max residency, 17 pre-existing
    warnings) adds 154 new reports (148 BufferSize, 6 Nullability: 81 in
    `group_chats.c`, 40 `Messenger.c`, 23 `group_connection.c`, 5
    `group_moderation.c`, 3 `friend_connection.c`, 2 `tox.c`; `222` unchanged
    in `third_party/cmp`). All 154 come from the single transitive include
    chain `toxav/groupav.h -> toxcore/group.h -> toxcore/Messenger.h ->
    group_common.h, friend_connection.h` because `--called-outside` includes
    `toxav/groupav.h`'s 7 functions called from unanalysed `toxav/toxav_old.c`
    (which genuinely includes `Messenger.h` and dereferences `tox->m`); the
    other 35 headers matching `--called-outside` add 0 reports. (Note:
    `os_realloc`/`os_secure_realloc` remain untouched because `hs-cimple`
    `Parser.y:752-756` rejects `GNU_ALLOC_SIZE` on `static` functions.)
  - *Follow-up* (`/src/workspace/tmp/tools/hs-hic/check-tree.sh`): added
    `toxav/toxav.h` and `toxav/toxav_old.c` to the exported/copied sources,
    excluded both from the `--called-outside` directory scan (while keeping
    `toxav/toxav.h` in the public-header list), and passed both to `hic-check`.
    Confirmed on `c-toxcore` (`a0bcd34e0`) that all 154 `groupav.h`
    public-struct reports are gone (`0` remaining).

## 1.2 Lifetimes, Effects, Handlers, Owners, Linked, Counted, SameObjects, Desugar

- [x] **`realloc` treated as fresh memory (`stFresh` / `envAllocSizes`)
  (`BufferSize/Env.hs:662, 835-847, 1180, 1540-1541`; `SameObjects.hs:398`;
  `Handlers.hs:203`; `Lifetimes.hs:1360, 3085`; `Linked.hs:84, 262, 475`;
  `BufferSize.hs:1963, 5600`; `Effects.hs:726-727`; `Nullability.hs:723`)
  [HIGH]**
  - Two sources populate `envAllocSizes`: `builtinAllocSizes` (`"realloc"`,
    `Env.hs:1541`) AND `allocSizesOf` (`AttrAllocSize` / `GNU_ALLOC_SIZE`,
    `Env.hs:835-847`, pulling in `mem_brealloc`, `mem_vrealloc`, and
    `memory_realloc_cb` in `c-toxcore`).
  - Split `envAllocSizes` into `envFreshAllocs` and `envReallocs` across all 10
    unsound consumers (the 6 above plus 4 previously unlisted:
    `Env.ownedFieldsOf.fresh`, `BufferSize.freshObjects`,
    `Effects.voidSlotOf.isAllocator`, and `Nullability.fresh`; keep
    `envAllocSizes` for size, unpair, zeroed, `fieldAllocs`, and `Held` realloc
    consumers). Note `Lifetimes.returnsOf:1863` already guards reallocators.
  - `c-toxcore` has 36 `realloc`/`mem_brealloc`/`mem_vrealloc` sites; allow
    in-place `lhs = realloc(lhs, ...)` for `onceFields`, `envOwnedFields`, and
    `Held` to avoid false positives on resized arrays.
  - *Fixed* (Fix #12, `Env.hs`, `SameObjects.hs`, `Lifetimes.hs`,
    `BufferSize.hs`, `Effects.hs`, `Nullability.hs`): added `envFreshAllocs`
    and `envReallocs` (0-based pointer parameter index) plus `isFreshAlloc`
    (also accepting `realloc(nullptr, ...)`) and `isReallocOf` in `Env.hs`.
    `reallocsOf` seeds builtins (`realloc`, `reallocarray`,
    `memory_realloc_cb`), `GNU_ALLOC_SIZE` declarations containing `realloc` in
    the name, body-less `GNU_ALLOC_SIZE` function declarations taking a
    mutable `void *` parameter, and propagates transitively through function
    bodies (direct and callback-typed calls). Switched `SameObjects.stFresh`
    (covering `Handlers`, `Linked`, `keptParam`, `madeFields`,
    `writtenBeforeEscape`, and `Lifetimes.freshOnce`), `Lifetimes.offList`,
    `Lifetimes.returnsOf`, `BufferSize.countedFields.allocates`,
    `BufferSize.freshObjects`, `Env.ownedFieldsOf.fresh`,
    `Effects.voidSlotOf.isAllocator` (plus `reallocArg` propagation in `roots`
    and `converted`), and `Nullability.fresh` to fresh-only allocation checks,
    while allowing in-place `lhs = realloc(lhs, ...)` (and single-assignment
    locals) in `Lifetimes.freshOnce` and `Env.ownedFieldsOf` and keeping
    `envAllocSizes` for size/unpair/`isAllocation`/`fieldAllocs`/`Held`
    consumers. Added regression tests in `SameObjectsSpec.hs`,
    `EffectsSpec.hs`, `LifetimesSpec.hs`, and `BufferSizeSpec.hs`. `bazel test
    //hs-hic:testsuite` passes (`2395 examples, 0 failures, 15 pending` in
    `31.0s`, 0 new warnings); `-c opt` `c-toxcore` (`94.58s` CPU / `94.54s`
    elapsed, `130.67 GB` heap, `576.1 MB` max residency) has 0 errors in
    `toxcore` + `toxav` and 0 non-timing diff vs Fix #11 (`222` in
    `third_party/cmp`).
  - *Follow-up* (`BufferSize/Env.hs`, `SameObjectsSpec.hs`, `doc/model/trust.md`):
    dropped both heuristics from `reallocsOf` (removed the `allocSizes`
    parameter, `"realloc"` name matching, and body-less `GNU_ALLOC_SIZE` mutable
    `void *` matching). Kept `memory_realloc_cb` alongside `realloc` and
    `reallocarray` in `builtinReallocs` as library knowledge; `mem_brealloc` and
    `mem_vrealloc` are now inferred solely via `grow` from their bodies. Rewrote
    the two body-less specs in `SameObjectsSpec.hs` to use wrapper functions
    with bodies calling `memory_realloc_cb` and `realloc`, and documented in
    `doc/model/trust.md` that any other body-less `GNU_ALLOC_SIZE` declaration
    is assumed to return fresh memory (`envFreshAllocs`).

- [x] **Indirect / function-pointer calls ignored in `Lifetimes`
  (`Lifetimes.hs:1864-1868, 1998-2004, 2896-2897, 3138, 3462, 3667-3669, 4040`)
  [CRITICAL]**
  - `calleeFrees` looks up typedef names in `cxDone` (keyed by function names),
    and `calleeUses`, `calleeWays`, `returnsOf`, `carriedNumbers`, and
    `callWith.keeping` require direct `calleeName`. `callsOf` (`4040`) also
    omits indirect edges from the SCC graph. Except for `memory_dealloc_cb` and
    `memory_realloc_cb` (and `Effects.callEffects` for mutations), indirect
    calls assume zero frees, zero uses, and zero leftovers.
  - *Fix*: Export `smClient`, `handlersAt`, `ownerIn`, `callsNothingBack`,
    `notFromCallbacks`, and `callbackSpares` from `Effects.hs` and stage as (1)
    internal targets via `handlersAt` + `targetsOf` plus indirect SCC edges,
    then (2) `smClient` callbacks (or document explicitly as a trust boundary).
    High FP risk (`c-toxcore` has 212 `->field()` calls).
  - *Fixed* (Fix #18, `Effects.hs`, `Lifetimes.hs`): exported
    `IndirectTargets` and `indirectTargets` from `Effects.hs` (reusing
    `handlersAt`, `ownerOf`, `smTargets`, `smOwned`, `callsNothingBack`,
    `callbackSpares`, and `smClient`); wired internal indirect targets (while
    preserving `builtinFrees` for `memory_dealloc_cb`/`memory_realloc_cb`) into
    `calleeFrees` (also fixing `eitherFrees` to clear `fsSure`/`fsLeft` on
    one-sided entries), `calleeUses`, `calleeWays` (one way per target so
    `suFrees` stays paired with `suGives`/`suUnlinks` before joining post-call
    facts), `returnsOf`, `carriedNumbers`, `calledWays.keeping`, and `callsOf`
    SCC edges; added conservative `clientFrees` on non-`const`, non-`UopAddress`
    pointer arguments to non-spared public/external structs (`sizeExternal`) for
    client callbacks with no internal targets (sparing opaque structs,
    `callsNothingBack`, and `callbackSpares`); added `collapseUses` (widening
    repeated-field or `> 4`-field `Uses` paths to `usAlong = True` and pruning
    subsumed entries) and `maxSummaryFields = 6` in
    `fromRootWith`/`placeFromRootWith` so cyclic indirect-call SCCs converge in
    bounded depth (note: the 6-field summary cap is a bounded-depth
    approximation for convergence on mutually recursive callback cycles).

- [x] **`changeWhole` / `zeroed` / `*arr = empty` wipes dangling marks on all
  array elements (`Lifetimes.hs:1251-1256, 1688-1690, 1807, 1966-1984,
  2037-2048, 3024, 3238-3239`) [CRITICAL]**
  - For a pointer `Elem *arr`, `walkSteps` yields `Place o []` (not
    `[Index "0" False]`), and `valueOf` (`1807`) also drops `+ k` on `arr + k`.
    `memset(arr, 0, sizeof(Elem))`, `memset(arr + k, 0, sizeof(Elem))`,
    `*arr = empty`, and callee `suWhole` (`3238-3239`) call `changeWhole` with
    `s = []`. Because `[] isPrefixOf [Index "1" False, Field "buf"]` is `True`,
    this erases dangling pointers on sibling elements and `wholeAt:1251-1256`
    bumps every element version.
  - *Fixed* (Fix #13, `Lifetimes.hs`): restricted `wholeAt` and `changeWhole`
    with `withinElement` (only matching index-0 suffixes after `stripPrefix`),
    guarded `zeroed`, `copyWhole`, and `callWith` `suWhole` with `strongPlace`
    (no index steps), and added `isPointerLike` / `shiftPointer` for `+`/`-`,
    `++`/`--`, and `+=`/`-=`. Added regression tests in `LifetimesSpec.hs`.

- [x] **`callWith.answered` suppresses dangling marks across distinct variable
  indices unconditionally (`Lifetimes.hs:2924, 3258-3262, 3291, 3294`)
  [CRITICAL]**
  - Suppresses dangling marks for any `maySame` index pair (and `alike` outer
    objects) without checking whether `items[i].data` was written to alias
    `items[j].data` (`b->items[i].data = b->items[j].data; drop_item(b, j);
    return *b->items[i].data;` reports zero errors). `relocating.mayHold`
    (`2924`) uses the same `maySame` check.
  - Preserve disjoint entry-time elements (`LifetimesSpec.hs:1164` /
    `TCP_server.c` `priority_queue_start`).
  - *Fixed* (Fix #18, `Lifetimes.hs`): guarded non-exact `maySame`/`alike`
    matches in both `callWith.answered` and `relocating.mayHold` with
    `isForeignTarget` so an explicitly written slot holding a foreign pointer
    overlapping the freed/moved object (e.g. `items[i].data = items[j].data`)
    is no longer suppressed, while preserving disjoint entry-time slots.

- [x] **Variable-index aliasing stores missed by `stored` + `valueBeside`
  (`Lifetimes.hs:1306-1323, 2265-2283`) [CRITICAL]**
  - `valueBeside` ignores `maySame` entries and `fMoved`; `stored` does a
    strong insert without mirroring to `Index "*" False` or weakly updating
    `maySame` entries. `t->chats[j].peers = p; free(p);
    t->chats[i].peers->pending = true;` returns fresh `defaultAt` (zero
    errors). High FP risk if merged naively without tracking distinct indices.
  - *Fixed* (Fix #18, `Lifetimes.hs`): extended `valueBeside` on reads of
    unwritten indexed slots to dynamically merge targets and dangling marks from
    explicitly written `maySame` sibling slots of the same object (bounded to
    the object's key range via `takeWhileAntitone` and skipping pairs ordered by
    `knownBelow`), while introducing `ownValueAt` for `markPlace`,
    `changePlace`, `stored` weak updates, and `freeing.named` materialisation so
    sibling values are not frozen into `fPoints`. Added 5 regression specs (and
    updated 2 existing expectations at lines 502 and 583 where Fix #18 caught a
    real indirect-call double-free `free#1 watch` and a dangling
    `t->chats[i].con->first`) in `LifetimesSpec.hs`. `bazel test
    //hs-hic:testsuite` passes (`2444 examples, 0 failures, 15 pending` in
    `29.5s`, 17 test / 16 opt warnings -- 1 fewer pre-existing warning);
    `-c opt` `c-toxcore` (`82.99s` CPU / `82.97s` elapsed, `109.92 GB` heap,
    `455.5 MB` max residency) adds 34 `Lifetimes` reports vs Fix #17 across all
    212 `->field()` indirect calls (22 from `group.c` indirect delete callbacks
    `peer_on_leave`/`group_on_delete` in `group.c`/`groupav.c`/`tox.c:2363,2379`,
    9 `tox.c:1274` `tox_iterate_internal` indirect callback paths, 2
    `TCP_connection.c:1254,1668` `tcp_onion_callback` recursive callback paths,
    and 1 `tox.c:882` `dht->loaded_nodes` across `state_load` plugin dispatch).
  - *Follow-up* (`Effects.hs`, `Counted.hs`, `BufferSize.hs`, `Lifetimes.hs`,
    `EffectsSpec.hs`, `LifetimesSpec.hs`):
    - **Indirect callback wrapping (`Effects.hs`)**: updated `slotFlows` to
      handle `FunctionDefn` (peeling `Commented` via `protoOf`) and `ConstDefn`
      inside `walk`, removing both `TCP_connection.c:1254, 1668`
      `tcp_onion_callback_object` recursion reports (regression spec in
      `EffectsSpec.hs`).
    - **Widening summary depth cap (`Lifetimes.hs`)**: replaced dropping deep
      paths for frees, uses, leaves, and moves with `fromRootAlongWith`,
      `placeFromRootAlongWith`, and `freedFromRoot` (`fsAlong` + `collapseFrees`,
      `lvAlong` + `collapseLeaves` + `leftPlaces`, `suMoves` truncation flag +
      `movedAlong`, `dgAlong` for transitive `Within _ Nothing` propagation,
      `fromRootRaw` for `heldObjects`, `mergeFreed` preserving `dgAlong`,
      strict-below `o /= x` check in `freeing` for `dgAlong` on
      `Within _ Nothing x`, hoisted `alongByBase` in `callWith.answeredAlong`,
      and `relocating.mayHoldAlong` skipping unmodified slots below a truncated
      prefix while keeping separate aliases and `isForeignTarget` writes
      dangling). Stripped trailing `Deref` on truncation in `collapseUses` and
      raised `maxUseFields` from `4` to `6`. Added `bad_deep` (13-field
      transitive free) in `LifetimesSpec.hs`. Note: `fsAlong`, `suUses`, and
      `suMoves` widen transitively, whereas `lvAlong` currently marks all
      `recorded ++ named` pointer places reachable below the prefix in the
      direct caller and does not yet carry a separate `Facts` field across
      wrappers that neither touch nor name a place below the prefix (which is
      why `TCP_client.c:927` and some `tox.c:1274` return-leftover reports
      disappear at lower caps instead of staying as widened prefixes).
    - **Three `Lifetimes` false-report causes** (each added with a
      failing-first spec in `LifetimesSpec.hs`):
      1. Swap-and-pop counted arrays (`Counted.hs`, `Lifetimes.hs`): exported
         `safePopPairs` (using `Env.unaryFields env [C.UopAddress]` instead of
         `stAddressed`, excluding `sizeExternal` and whole-copied structs,
         allowing zero-assignment only after `h->arr = nullptr` in the same
         block, allowing `guardedShrink` and `UopDecr`, and checking every
         `UopIncr` via `growsWhole`); wired `cxPopPairs`/`cxPopCounts`,
         `keepsApart` with `gatherWays` `popOnly` fallback when
         `length byKey > maxWays`, `pastCount` in `leftoversAt`,
         `distinctAt`/`distinctIndex` in `freeing` and `valueBeside`, and
         `retireIndices` in `staleBy` (gated on `cxPlaces` containing an
         `IndexAt`).
      2. Relational guards and paired-buffer null checks (`BufferSize.hs`,
         `Lifetimes.hs`): added `Known.knownAtMost`, `GuardRhs` (`Const`/`At`),
         relational `Taken` (`takenConst`, `takenRel`, `flipped`),
         `possible`/`possibleWith`, `cxCompared` (including `envPairs`
         buffers), `ruledOut` (using `knownBelow`, `knownAtMost`, ranges, and
         `pairedNonNull`), and pure boolean return splitting in `endsOf` (gated
         on pure lookups in `cxAsks` so `is_groupnumber_valid` exports its
         guards).
      3. Call-site callback specialization (`Lifetimes.hs`): added `cxBound`,
         `cxSpecs`, `cxCbParams`, `cxKnownFns`, `specKey`, non-null assumption
         for `cxBound` parameters, and a bounded worklist
         (`maxSpecs = 2 * Map.size baseByName`, `<= 4` parameters) over
         unassigned invoked/forwarded function-pointer parameters, emitting
         diagnostics only when `Map.null (cxBound ctx)` (`18` specialized copies
         on `c-toxcore`, including `state_load`, with `0` SCCs hitting
         `widenSummary`).
    - **Measured `maxSummaryFields`** on `-c opt` `c-toxcore` (`a0bcd34e0`, with
      `toxav/toxav_old.c` and `maxUseFields = 6`; `222` unchanged in
      `third_party/cmp`; `0` GHC warnings after fixing the 14 pre-existing
      warnings in `BufferSize.hs` and `Lifetimes.hs` listed below):
      - `cap = 6`: `56` reports (`89.74s` CPU / `89.70s` elapsed, `117.93 GB`
        heap, `663.5 MB` max residency) -- adds `15` truncation-widening reports
        (`Messenger.c:3177` x8, `Messenger.c:3190` x5, `state.c:47` x1,
        `tox.c:882` x1) on `group_handler->chats[*].tcp_conn->...` while
        shedding `15` `tox.c:1274` and `3` `net_crypto.c:1618` reports vs
        `cap = 8`.
      - `cap = 8` (selected): `59` reports (`96.45s` CPU / `96.38s` elapsed,
        `126.51 GB` heap, `640.3 MB` max residency) -- `38.06s` faster and
        `33.55 GB` less heap than `cap = 12` (vs Fix #14 `86.92s` / `116.64 GB`
        and Fix #19 `83.60s` / `110.06 GB`), avoids the `15` `Messenger.c` /
        `state.c` / `tox.c:882` widening reports, and differs from `cap = 12` by
        `+2` `net_crypto.c:1517`, `+2` `net_crypto.c:1618`, `-1`
        `TCP_client.c:927`, `-5` `tox.c:1274`.
      - `cap = 12`: `61` reports (`134.51s` CPU / `134.44s` elapsed, `160.05 GB`
        heap, `641.8 MB` max residency).
    - **Remaining `59` reports at `maxSummaryFields = 8`** (down from `205` at
      Fix #19): `11` verified Win64 findings (`10` `net_crypto.c:2606-2652`, `1`
      `os_event.c:298`) and `48` `Lifetimes` reports (`30` at `tox.c:1274`
      `tox_iterate_internal`; `11` `frozen[*].object` at `groupav.c:427`,
      `toxav_old.c:15`, `group.c:2118, 2505, 3020` x2, `3712`,
      `net_crypto.c:1517`, `1618` x2, `tox.c:2363`, where `Group_c.frozen` is
      excluded from `safePopPairs` because `load_group` at `group.c:3645-3697`
      writes `g->frozen[j]` with loop index `j` before `++g->num_frozen`; `5`
      `peers[*].object` at `group.c:2843, 3020` x2, `net_crypto.c:1517, 1618`;
      and `2` `chats[*].{frozen,peers}` at `net_crypto.c:1618`).
    - **Testsuite**: `bazel test //hs-hic:testsuite` passes (`2453 examples, 0
      failures, 15 pending` in `31.3s`; `0` GHC warnings in `hic-refined`,
      `hs-hic`, `testsuite`, and `-c opt` `hic-check` after fixing the 14
      shadowing warnings and removing unused `settleMoves` across
      `BufferSize.hs`, `Lifetimes.hs`, and `BufferSizeSpec.hs`).
  - *Post-`d424d0b` follow-up* (`BufferSize.hs`, `Counted.hs`, `Effects.hs`,
    `Lifetimes.hs`, `EffectsSpec.hs`, `LifetimesSpec.hs`, `doc/model/trust.md`):
    - **Transitive `lvAlong` (`Lifetimes.hs`, `LifetimesSpec.hs`)**: added
      `fLeftAlong :: Map Target Dangling` on `Facts` so truncated `lvAlong`
      leftovers propagate transitively through intermediate wrappers that never
      mention a place below the prefix (and fixed `clientFrees` to pass
      `baseName (cxName ctx)`). Added failing-first 2-hop wrapper specs in
      `LifetimesSpec.hs`; lower depth caps now only add widened reports.
    - **Eliminated all `48` remaining false `Lifetimes` reports** (each backed
      by failing-first specs in `EffectsSpec.hs` / `LifetimesSpec.hs`):
      - `tox.c:1274` (`30` reports): added `freshLocals`, `freshFunctions`, and
        `soleFreshFields` to `Effects.intoNew` so constructor stores through
        private fresh pointers (such as `tox->m`) do not pollute `smClient`, and
        lifted `isOpaqueStructArg` into `callEffectsWith.client` (`trust.md`
        updated).
      - `Group_c.frozen` (`safePopPairs`): added scope-aware `fallthroughNodes`
        / `exitsAlways` (tracking `allowBreak`/`allowContinue` so nested loops
        and `switch` statements never skip `break`/`continue` branches, and
        requiring no following `Label` in exiting blocks), `touchesFieldIn` /
        `writesPathIn` (using full `subnodes` for `guardedShrink` guard
        conditions, `lockstepFor` loop conditions, and `zeroesCount` callee
        tails where an early `return` returns to the caller), local alias writes
        in `directSlot`, and `lockstepFor`/`zeroesCount` in `Counted.hs`;
        exported `BufferSize.sizeOutside` so `Lifetimes.hs` runs
        `Effects.summarise` on its own pre-`copiesPerTable` AST (fixing
        `merge_sort` `Sort_Funcs` indirect targets); restricted `isPopGuard`
        non-count operands with `isSteadyPath`.
      - Swap-and-pop slot transfers, sentinel returns, and loop retirement (`16`
        `frozen[*].object` / `peers[*].object` reports and `2`
        `chats[*].{frozen,peers}` reports): added `fPopped`/`suPopped`/`FromPopped`
        (with `calledWays.retirePop`, `solePopped` in `aliasedFrom`, and
        popped-slot skipping in `freeing`, `calleeFollows`, `leftoversAt`, and
        `joinFacts.freedOnOne`), `endsOf` `sentinelBound` + value-preserving
        `preservesRet`, `TernaryExpr` propagation in `resultIn`/`cxResults`,
        loop-local `cxResults` gated on `cxIndices` + `VarDeclStmt`
        `retireIndexVar` before `walk`, `summaryOf` shallow (`<= 2` steps) and
        0-step guard fallbacks when `ways` exceeds `maxWays`, and
        `isForeignTarget` unwrapping `Older`.
    - **Re-measured `maxSummaryFields`** on `-c opt` `c-toxcore` (`a0bcd34e0`,
      with `toxav/toxav_old.c` and `maxUseFields = 6`; `222` unchanged in
      `third_party/cmp`; `0` GHC warnings):
      - `cap = 6`: `28` reports (`97.92s` CPU / `97.87s` elapsed, `126.33 GB`
        heap, `608.4 MB` max residency) -- strict superset of `cap = 8`, adding
        `17` truncation-widening reports (`Messenger.c:3177` x8,
        `Messenger.c:3190` x5, `state.c:47` x2, `tox.c:882` x2).
      - `cap = 8` (selected): `11` reports (`110.03s` CPU / `110.73s` elapsed,
        `136.26 GB` heap, `602.4 MB` max residency) -- exact 0-line diff vs
        `cap = 12` while saving `31.59s` (`-22.3%`), `34.13 GB` (`-20.0%`) heap,
        and `150.4 MB` (`-20.0%`) max residency. Cost vs Fix #19 (`83.60s` /
        `110.06 GB` / `628.9 MB`): `+26.43s` (`+31.6%`) CPU, `+26.20 GB`
        (`+23.8%`) heap, `-26.5 MB` (`-4.2%`) max residency; vs `d424d0b`
        (`96.45s` / `126.51 GB` / `640.3 MB`): `+13.58s` (`+14.1%`) CPU,
        `+9.75 GB` (`+7.7%`) heap, `-37.9 MB` (`-5.9%`) max residency.
      - `cap = 12`: `11` reports (`141.61s` CPU / `141.51s` elapsed, `170.40 GB`
        heap, `752.7 MB` max residency).
    - **Final `11` reports at `maxSummaryFields = 8`** (`0` `Lifetimes` reports,
      `0` false reports): strictly the `11` verified Win64 LLP64/HANDLE findings
      (`10` `net_crypto.c:2606-2652`, `1` `os_event.c:298`).
    - **Testsuite**: `bazel test //hs-hic:testsuite` passes (`2459 examples, 0
      failures, 15 pending` in `31.0s`; `0` GHC warnings across `testsuite` and
      `-c opt` `hic-check`).

- [x] **Other `Lifetimes.hs` soundness gaps [HIGH]**
  - `leftoversAt.inside` (`3839`) omits `fMoved` (unlike `heldObjects` at
    `1204-1205`; `candidates` at `3823-3825` does include it), dropping dangling
    pointers inside objects reachable only through retired loop-indexed slots.
    `fCopied` (`3830`) and `reachedFrom` (`2254`) also omit `fMoved`.
  - Globals are dropped from `suFrees`, `suLeaves`, `suMoves`, and `suReturns`
    (plus `suSpared`, `handedOn`, `callWith.known`) because `fromParam` discards
    `Global`. Unknown 0-pointer-arg calls (and `foo(nullptr)` or fixed-array
    `foo(arr)`) default to fresh `Made` (`1839-1848`). (`c-toxcore` has 0
    mutable pointer globals; keep `os_memory()` `const` globals safe.)
  - Five constructs drop pointer/dangling tracking (none expanded by
    `Desugar.storeInitialisers`): 1-element struct compound literals
    (`*out = (Item){ d }`), nested initialiser lists (`Outer o = {{d}}`), local
    pointer/struct arrays (`int *arr[1] = {d}` -- 5 in `c-toxcore`),
    `memcpy`/`memmove` of structs, and unparseable struct LHS (`*(a + 1) = *b`
    or `arr[old_size + i]`; watch `TCP_server.c:148`).
  - Escaping pointers to stack locals (`return &x`, `*out = &x`, `g = &x`) are
    unchecked. Note: `onStack` at `leftoversAt:3833-3835` is NOT the bug (it
    correctly filters the holding container); the bug is that `Frame v` is never
    flagged on exit when present in returned targets or reachable param/global
    places. (`c-toxcore`: all 28 `return &` return params, arrays, or `const`
    globals.)
  - `freshOnce` (`1357-1366`) allows self-cycles (`v->next = v`), loop-reused
    allocations, and intermediate pointer rebinding (`s->p = other`).
    `onceFields` (`1344`), `plainLinks` (`1380`), `selfFields` (`1395`), and
    `insideFields` (`1430, 1435`) check `stCopied` directly instead of
    `Env.structsAround` (also note `SameObjects.stCopied` omits `VarDeclStmt`
    value copies).
  - `cxEscaped` (`1503`) misses `&arr[i]`, `&s.f`, `&(v)`, and array-to-pointer
    decay; `Lifetimes.hs:1573, 3071` and `SameObjects.hs:140, 396` share the
    same bare `UopAddress (VarExpr v)` pattern. Reuse `Escape.addressesKept`
    once fixed.
  - Recursive SCC fixpoint (`4050-4058`) stops after 6 rounds without a
    conservative fallback (and misses indirect recursion via `callsOf:4040`).
  - *Fixed* (Fix #13, `BufferSize/Env.hs`, `SameObjects.hs`, `Lifetimes.hs`):
    included `fMoved` in `reachedFrom` and `leftoversAt` (`inside`,
    `candidates`, `fCopied`); widened `Frees`, `Leaves`, `suSpared`, `suMoves`,
    `Returns`, `handedOn`, `callWith.known`, and helpers from `Int` to `Root`
    for globals; returned `Within ty Nothing (Frame "")` instead of `Made` for
    unknown 0-pointer-arg calls (with `isPointerLike`); added `initPlace` and
    `derefPlaces` plus `Platform.copiesBytes` struct-copy propagation in
    `callWith`; flagged escaping `Frame v` stack locals in `leftoversAt` via
    `escapeStarts` (and decayed 1D array parameters per C11 6.7.6.3p7 in
    `functionsIn` so `shared_key_cache_new`'s `self_secret_key` parameter is
    not treated as stack-local storage); added `Env.addressedRoot` and
    `Env.escapedVars` for `Lifetimes` and `SameObjects`; used `structsWithin`
    and excluded `stInitialised` in `onceFields`/`plainLinks`/`selfFields`/
    `insideFields`, added `VarDeclStmt` value copies to `SameObjects.stCopied`,
    and hardened `freshOnce` against self-cycles, duplicate declarations, and
    loop-reused allocations; added `widenSummary` fallback when the 6-round SCC
    cap does not converge. Added 13 regression tests in `LifetimesSpec.hs`,
    un-neutered the 5 way-splitting tests, and cleared escaping `&local`
    `userdata` fields in 7 `InferenceSpec.hs` tests. `bazel test
    //hs-hic:testsuite` passes (`2408 examples, 0 failures, 15 pending` in
    `30.0s`, 0 new warnings); `-c opt` `c-toxcore` (`93.52s` CPU / `93.46s`
    elapsed, `128.92 GB` heap, `564.2 MB` max residency) has 0 errors in
    `toxcore` + `toxav` and 0 non-timing diff vs Fix #12 (`222` in
    `third_party/cmp`).

- [x] **`Effects.hs` bugs [CRITICAL/HIGH]**
  - `mayChange _ Anything [LOwn "arr"]` returns `False` at line 205.
    `given Anything` drops `LOwn` array args at lines 1014-1016. `movedFrom`
    at line 891 follows only the LHS of `+`/`-` and misses ternaries.
  - `intoNew` (`605-619`) is broken by local variable shadowing in sibling
    blocks.
  - `functionTargets` (`380-381`) drops declared-only (undefined) functions
    taken as values; `protoType` (`844-869`) fails to normalize struct typedefs
    and top-level parameter `const`, dropping valid callback targets.
  - `smAddressable` (`471-478`) misses top-level initialisers (`static int *p =
    &g.field;`); `bytesThrough` (`754-755`) assumes client callbacks write zero
    bytes.
  - *Fixed*: Unified `Anything` with touched `LOwn` local arrays (`Anything (Set
    Text) (Set Text)`), clearing callee-local array names in `given`/`argument`/
    `calledBy` and attaching caller `ownArraysIn` via `withOwn`; handled
    commutative `i + p` and ternaries across `ownedBuffer`, `movedFrom`,
    `ownArraysIn`, `storeLocs`, and `pointee`; hardened `intoNew`/`unchanged`
    against block shadowing; included `FunctionDecl`/`CallbackDecl` in shared
    `knownFunctions` (with `Set.member g defined` guard in `BufferSize.hs:
    throughOnly`) and normalized `protoType`; scanned top-level declarations in
    `smAddressable`; enabled `bytesThrough` for client callbacks with per-slot
    `VoidSlot` (`smWrittenSlots`, tracking fields, globals, returns, and
    local/parameter `void *` vars) plus closed-world opaque-struct sparing
    (`publicStructsOf`, documented in `doc/model/trust.md`). Added 10 regression
    tests in `EffectsSpec.hs`. Verified `bazel test //hs-hic:testsuite` passes
    (2295 examples, 0 new warnings) and `-c opt` on `c-toxcore` (`95.94s` CPU,
    `128.99 GB` heap, `603.6 MB` max residency) has 0 errors in `toxcore` +
    `toxav` and 0 diff vs Fix #6 (`222` in `third_party/cmp`).

- [x] **`Handlers.hs` bugs [CRITICAL/HIGH]**
  - `hdCarriers` (`78`) checks `isJust` instead of `(== Just probe)` (despite
    the comment on line 94), tagging results with the wrong owner.
  - `hdCallbacks` (`80-86`) ignores `stAddressed`, `stCopied`/`around`,
    non-zero initialisers/compound literals, `outside` calls to public setters,
    and setters stored in global tables (`209-210`).
  - `valuesOf` (`251-260`) treats globals and `static` locals as function
    locals; `ownerOf` (`229-230`) steps blindly through `UopDeref`/
    `ArrayAccess`; `hdCarry` (`96`) flattens multi-step `sfBacks` paths.
  - *Fixed*: Checked `(== Just probe)` in `hdCarriers` (with root-struct
    constraints in `hdCarrierRoots`); added `stAddressed` (plus top-level
    `&g.field` in `SameObjects.hs:storesOf`), transitive `copied` closure over
    embedded structs and value-copy decls, and `initFields` (non-zero
    `InitialiserList`/`CompoundLiteral`) checks to `hdCallbacks`/`owners`/
    `selves`; passed `outside` into `handlersOf` and scanned all AST nodes in
    `named` to catch global-table and outside-callable setters; required
    `localDecls == 1` in `valuesOf`; restricted `UopDeref`/`ArrayAccess` in
    `ownerOf` to direct struct values; validated intermediate derefs on
    `sfBacks` and keyed `hdCarry` by `saStruct`. Added 9 regression tests in
    `HandlersSpec.hs`. Verified `bazel test //hs-hic:testsuite` passes (2304
    examples, 0 new warnings) and `-c opt` on `c-toxcore` (`93.75s` CPU,
    `128.99 GB` heap, `610.2 MB` max residency) has 0 errors in `toxcore` +
    `toxav` and 0 diff vs Fix #7 (`222` in `third_party/cmp`).

- [x] **`Owners.hs` and `countedFields` bugs [CRITICAL/HIGH]**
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
  - *Fixed*: `ownerBreaks` now collects every holder a field is released to,
    takes the one its objects are made for, and reports the other releases
    (`OtherHolder`); `moves` covers every struct holding a parent-owned struct
    by value or in an array; `variableStores` only uses a sibling store when
    every store to that path in the function is the same variable.
    `InitialiserList` was left unchanged for plain scalar local initialisers
    (expanded by `Desugar.storeInitialisers`), *caveat*: initialisers skipped
    by `storeInitialisers` (calls, `Commented` fields, enums/`TyUserDefined`,
    `TyOwner`/`TyBitwise`/`TyForce`, bitfields, nested structs, arrays,
    `ConstDefn`, `CompoundLiteral`) are covered by `SameObjects.stInitialised`
    in Fix #11 (`Owners.storeBreaks`, `SameObjects.keptFields`/`madeFields`,
    and file-scope `BreaksCount` in `Lifetimes.hs`).
    `countedFields` now takes the flag only from a term of the `||` early-return
    guard, requires every later exit to set the flag and return, requires `=`
    for flag stores, rejects whole-struct assignment, `rawStructs`, or
    `Platform.bytesWrittenThrough` calls into the flag or count struct (or
    enclosing structs via `Env.structsWithin`), and requires the maker to return
    `nullptr` on a bound test fitting `itHolds` before incrementing. (Follow-up:
    `countedFields.allocates` at `BufferSize.hs:1963` still uses `envAllocSizes`
    instead of fresh/zeroed allocators; tracked in the `realloc` item above.)
    Shared `Env.structsWithin` and `Env.structsAround` were extracted and reused
    in `Handlers.hs`, `Owners.hs`, and `countedFields`. `NotLetGo` requires
    `fsSure`. Added 7 tests in `BufferSizeSpec.hs` and 6 in `LifetimesSpec.hs`.
    Verified `bazel test //hs-hic:testsuite` passes (0 new warnings) and
    `-c opt` on `c-toxcore` (`94.29s` CPU, `128.95 GB` heap, `609.1 MB` max
    residency) has 0 errors in `toxcore` + `toxav` and 0 diff vs Fix #8 (`222`
    in `third_party/cmp`). `countedFields` also rejects counts in structs
    embedded by value inside whole-written structs, written via raw bytes
    (`rawStructs`), or passed by pointer to library functions (including
    `memset`, which resets a count). It accepts only constant bounds that fit
    the count type. `structsWithin` and `structsAround` in `BufferSize/Env.hs`
    replace the copies in `Handlers.hs` and `Owners.hs`. Added 3 tests in
    `BufferSizeSpec.hs`; on `c-toxcore` still 0 errors, `128.84 GB` heap.

- [x] **`Linked.hs` and `Counted.hs` bugs [CRITICAL/HIGH]**
  - `Linked.hs:87-90, 266-267, 298, 335-337, 604-606`: `linkedLists.kept` (also
    missing `C.AopEq`, including line 90 zero writes), `queues.firstKept`
    (`335-337`), and `breaks.linkKept` (`604-606`; `sweeps` also permits
    reassigning/shadowing `nx`) match allowed stores by `(pathOf lhs,
    pathOf rhs)` instead of AST node identity, whitelisting bad stores elsewhere
    in the same function. (Note: `queues.kept` at `266-267` is mitigated for
    `nextF`/`lastF` by the `== 2` total-store guard at line 298.)
  - `Linked.hs:110-120, 148-161`: `unlinks` ignores returns, frees, calls, and
    mutations between `s1`, `s2`, and `givenTo`. It also skips checking that
    `x` and `h` stay unchanged. `adds` flattens `if`/`else` branches via
    `subnodes` and omits `v->prev = nullptr` (preserve `if (h->first != nullptr)`
    for `group_announce.c:354-361`, which uses `mem_alloc` instead of `calloc`).
  - `Linked.hs:73, 77, 94-106, 215-224, 248, 253, 350-415, 508, 559, 572-581`:
    missing enclosing-struct checks in `linkedLists` (`77`), `wipes` (`94-106`,
    also misses `lkHolder`), and `queues` (`253` for `quNode`); `Linked.around`
    (`215-224`) misses inline struct arrays because `structName` requires
    `null ctDims` -- replace with `Env.structsAround`. Missing `InitialiserList`
    checks (and `onlyMoved:508` skips `InitialiserList`) for initialisers not
    expanded by `Desugar.storeInitialisers`. `breaks` (`572-581`) emits 0
    `TakesAddress` reports when a field is only address-taken at top level
    (`&g.flag`). (`walks` `UopAddress` on `p`/`pp`/`t` was verified already
    blocked by `nodesKept:451`.)
  - `Lifetimes.hs:3041-3052` (`freedOnList`, line `3045`): `e notElem cxSwept`
    exempts all arguments of a sweep call and ignores `fl` (`sweptIn` discards
    `fl` and arg index).
  - `Counted.hs:110-128, 146-170`: `grows` allows multiple `++h->count` after
    one store (no check for intervening count updates or `Label`/`Goto`) and
    self-assignment `items[k] = items[k]` (ignores `rhs`; note
    `group_chats.c:7495` writes `empty_gc_chat`); `callsIn` never checks `cond`
    prevents unsigned underflow (`for (i = count; i >= 0; --i)` -- all 12
    `c-toxcore` countdown loops use `!= 0` or `> 0`) or that `i` is non-global,
    unshadowed, and wide enough for `count`.
  - *Fixed*: Extracted shared `stInitialised :: Map Field [(Maybe Text, Node)]`
    in `SameObjects.hs` (reused by `Handlers.hs`, fixing single-element
    `CompoundLiteral` parsing where `ZeroInitExpr` is not wrapped in
    `InitialiserList`, and adding `C.Bool "false"` to `zeros`), and exported
    `changedIn`. Replaced `Linked.around` with `Env.structsAround` across
    `Linked.hs` and `Counted.hs`. In `Linked.hs`, matched allowed stores by
    exact `(lhs, rhs)` AST nodes and enforced `C.AopEq` on zero stores in
    `linkedLists.kept`, `queues.kept`, `queues.firstKept`, and
    `breaks.linkKept` (sharing `nullsField`, `valuesOf`, `valueIn`,
    `declCount`, `plainAssign`, and `hasControl`); tightened `unlinks` with
    `plainBetween` and `changedIn`; tightened `adds` to require all four prepend
    stores (including `v->prev = nullptr`, allowing `if (h->first != nullptr)`
    around `h->first->prev = v`) in the same block after `v`'s single allocation
    with no duplicate prepend; enforced `structsAround` in `linkedLists`,
    `wipes`, `queues`, and `breaks`; checked `stInitialised` and file-scope
    `TakesAddress` in `breaks` (grouped by `Maybe Text` and emitted in
    `Lifetimes.hs`); checked `changedIn loopBody` in `sweeps` and returned
    `(fl, call, headArgIndex)` from `sweptIn` so `Lifetimes.freedOnList` only
    exempts the head argument of the matching list. In `Counted.hs`, checked
    `stInitialised`, required zero-initialising `rhs` (`zeroIn`) and no
    intervening calls/control/labels/count writes in `grows`, and required an
    underflow-preventing loop condition (`>`, `<`, `>= 1`, `<=`, or `!= 0` /
    bare `i` when unsigned or fitting non-negative count) plus unshadowed
    non-global `i` and `Return`/`Goto`/`Label` checks in `callsIn`. Added 24
    tests in `LifetimesSpec.hs` (22 failing-first, plus `&p` regression and
    `i != 0` control). Verified `stylish-haskell` clean, `bazel test
    //hs-hic:testsuite` passes (`2344` examples, `0` failures, `15` pending,
    `29.3s`, 0 new warnings), and `-c opt` on `c-toxcore` (`93.58s` CPU,
    `129.17 GB` heap, `609.5 MB` max residency) has 0 errors in `toxcore` +
    `toxav` and 0 non-timing diff vs Fix #9 (`222` in `third_party/cmp`).

- [x] **`Desugar.hs` rewrite bugs (`Desugar.hs:49-71, 230, 238-248, 265-315,
  340-341, 368-377, 391-404, 420-456`) [HIGH]**
  - `unrollSmallLoops` (`340-341`) matches `(_ : _)` instead of
    `[DeclSpecArray _ Nothing]`, using `length xs` even for explicitly sized
    arrays (`int a[10] = {1, 2};` unrolls only 2 iterations, hiding 2..9), and
    (`368-377`) does not reject `Label`/`Goto` (duplicating `Label` corrupts
    `Core/CFG.hs` `buildLabelMap`) or unwrap `ParenExpr` around `j`.
  - `inlineGetters` (`391-404`) ignores local/param shadowing and narrowing,
    signedness-changing, or qualifier-changing return types (and rewrites inside
    unexpanded `PreprocDefineMacro` bodies). Watch `m_get_self_name_size`
    (`Messenger.c:767`) and `m_get_self_statusmessage_size` (`884`), both `int`
    returning `uint16_t` and assigned to `size_t` at `tox.c:1401, 1454`.
  - `storeInitialisers` (`265-315`) omits zero-initialisation of trailing
    omitted fields (precision in `BufferSize`, soundness in `Nullability` where
    unmapped `_Nonnull` pointers default to `NotNull`, as with skipped `{0}`),
    and overwrites duplicate full `#ifdef` `struct S` definitions (`268-275`;
    `#ifdef` *inside* a single struct safely stops expansion). Also skipped for
    `FunctionCall`, `Commented` fields, enums/`TyUserDefined`,
    `TyOwner`/`TyBitwise`/`TyForce`, bitfields, nested structs, arrays,
    `ConstDefn`, and `CompoundLiteral` (affecting `Owners`, `Linked`, and
    `Counted`).
  - `writeOutMacros` (`49-67`) lacks cycle guards (infinite loop on recursive
    statement macros), linearly mutates macros across `#ifdef`/`#else`, and
    seeds `global` (`49-51`) at file start before `#define` and across files.
  - `settleDefined` (`230, 238-248`) misses `PreprocElif` (precision), assigns
    offset 0 to all included macros, and `go` skips `Struct`/`Union`/
    `CommentSection` (leaving `#ifdef CHECK_ANNOUNCE_NODE` inside `Client_data`
    unsettled). `directives` (`166-187`) omits `CommentSection`/`Group`.
  - `nameConditionCalls` (`420-456`) evaluates only one of C's unspecified
    operand orders for side-effecting calls in conditions (e.g.
    `if (*p == f(&p))`) and ignores local/param shadowing of `f`.
  - *Fixed* (Fix #11, `Desugar.hs`): replaced the 6 duplicate `universe`
    helpers with `Env.subnodes` and shared `unparen`, `restBranch`,
    `mapBlocks`, `isIncludeGuard`, `topNodes`, `uniqueBy`, `stripOuterConst`,
    `mergeNullType`, `mergedReturns`, `mapFunctionDefns`, and `quotedInclude`.
    `unrollSmallLoops` requires `[DeclSpecArray _ Nothing]`, drops re-declared
    array names from `arrays`, rejects `Goto`/`Label`, and unwraps `ParenExpr`
    around the counter. `inlineGetters` runs only inside `FunctionDefn` bodies,
    tracks parameter/local shadowing, resolves unambiguous typedefs and struct
    fields, merges compatible unspecified nullability across prototypes via
    `mergeNullType` (so header `_Nullable` matches an unannotated `.c`
    definition such as `tox_options_get_savedata_data`, while rejecting
    conflicting or mismatched nullability, inner qualifiers, signedness, and
    width), and requires exact match modulo outer `const`. `storeInitialisers`
    drops conflicting duplicate struct definitions (keeping identical
    `typedef struct Foo {} Foo` pairs), appends trailing zero assignments
    (`nullptr`/`false`/`0`) for contiguous omitted scalar fields, and adds
    `C.Bool "false"` to `zero`. `writeOutMacros` drops cross-file `global`,
    imports quoted `#include` macros lazily with a per-branch visited-file set,
    deletes on `PreprocDefine`/`PreprocDefineConst`, isolates
    `#ifdef`/`#ifndef`/`#if`/`#elif` branches via `C.removeSloc` intersection,
    and guards recursive expansion with an active-macro set. `settleDefined`
    matches normalized quoted include paths at the `#include` offset, promotes
    `#elif` via `restBranch`, descends into `Struct`/`Union`/`CommentSection`/
    `Group`/`PreprocScopedDefine`/`SwitchStmt` via `mapBlocks`, and adds
    `CommentSection`/`Group`/`Struct`/`Union`/`Typedef` to `directives`.
    `nameConditionCalls` tracks parameter/local shadowing, merges prototype
    return types via `mergedReturns`, and hoists only when the other operand
    reads solely non-addressed locals/parameters or the callee is in the
    transitively read-only greatest fixed point. Added 25 tests in
    `DesugarSpec.hs` (registered in `hic.cabal`).

- [x] **`SameObjects.hs` non-termination, crash, and soundness bugs
  (`SameObjects.hs:271, 615, 628-649, 682-692, 733-749`) [HIGH]**
  - `canonicalWith` (`733-749`) has no visited set, fuel, or strict-length
    check, so symmetric `Same` pairs loop forever and `s->a = s->b->c` /
    `s->b = s->a->d` grows forever (so a visited set alone is insufficient).
    `Lifetimes.hs:238-240, 263-273` (`storedAt` <-> `sameAt`) also diverges on
    symmetric `Same` pairs containing `Deref`.
  - `settled` (`639-642`, and `withinNew:615`) filters `fnName fn' == fnName fn`,
    succeeding vacuously when writers are in different functions. *Caveat*:
    `c-toxcore` relies on cross-function `settled` (`TCP_connection.c:978, 1069,
    1359` vs `1659`), so verify the fresh local does not escape before writing
    `f` rather than rejecting all cross-function writers.
  - `fnParams fn !! i` (`271`) crashes with index-out-of-bounds on static
    variadic functions (`declType` drops `Ellipsis`; 0 in `c-toxcore`).
  - `reallocated` / `sameType` (`682-692`) fails open on untyped expressions,
    casts of untyped expressions, and `void *` variables, and line `684`
    returns `True` on `Nothing == Nothing`. *Caveat*: do not flip `_ -> False`
    to `True` naively (`sizeof`, int literals, and `nullptr` have `typeOfExpr =
    Nothing`); coordinate with the `realloc` split above.
  - `startsBefore` (`646-649`) compares `AlexPn` source offsets instead of CFG
    dominance; `once` (`628-634`) misses backward-`goto` loops.
  - *Fixed* (Fix #11, `SameObjects.hs`, `Lifetimes.hs`, `Owners.hs`):
    `paramAliases` replaces `!!` with `lookup` (typed `0 :: Int`).
    `canonicalWith` and `Lifetimes.storedAt`/`sameAtWith` require
    `length saShort <= length saLong` and carry visited sets (`Set Path` /
    `Set (Target, [Step])`); `madeBy` and `reallocated` also guard `onlyValue`
    with a visited set. `sameObjects` builds a lazy `Data.Map.Lazy` CFG cache
    via `Core/CFG.buildCFG` keyed by `(fnName, fnBody)`; `settled` and
    `withinNew` compare `fnName` and `fnBody`, use strict CFG dominance
    (`dominates`, skipping `__tokstyle_assume_*` for store locations) within
    the same function, and verify `writtenBeforeEscape` (dominating every
    escape of the fresh local, exempting only `Platform.onlyReleases`) for
    cross-function writers (preserving `TCP_connection.c:978/1659`); `once`
    checks CFG reachability back to the store block when `Goto`/`Label` is
    present. `reallocated` skips 1-based `envAllocSizes` size arguments and
    fails closed on all other arguments except `lhs` (with `isJust readPathOf`),
    `nullptr`, non-pointer literals/`sizeof`, or a known non-`void *` type
    distinct from `lhs` (including `ctDims`, rejecting opaque casts). For the
    Fix #9 `InitialiserList` follow-up, `keptFields`, `madeFields`, and
    `sameObjects` exclude `stInitialised` fields, `Owners.storeBreaks` reports
    `stInitialised` entries not already in `stByField`, and `ownerBreaks`
    returns `Map (Maybe Text) ...` with file-scope `BreaksCount` emitted in
    `Lifetimes.hs`. Added 13 tests in `SameObjectsSpec.hs` and 2 in
    `LifetimesSpec.hs`. `bazel test //hs-hic:testsuite` passes (`2384 examples,
    0 failures, 15 pending` in `29.2s`, 0 new warnings); `-c opt` `c-toxcore`
    (`94.92s` CPU / `94.94s` elapsed, `130.73 GB` heap, `569.7 MB` max
    residency) has 0 errors in `toxcore` + `toxav` and 0 non-timing diff vs
    Fix #10 (`222` in `third_party/cmp`).

---

# 2. Refined Type Solver & Inference (Code + Tests)

Note on reachability: this layer is independent of the Section 1 dataflow
checkers (`solveCollectedWith` runs `Solver.solveAll` and the dataflow checkers
separately and concatenates their errors). `Solver.worklist`
(`Solver.hs:223-252`) discards non-terminal `StepResult` qualifiers (`qRes`,
`nRes`, `oRes`, `qPhysical`), and `Refined.Inference` never emits `PJoin`
directly (only reachable via the `stepFunction` bug below). Items that depend on
`PJoin`, `TIdDeBruijn`, or discarded `StepResult` qualifiers are therefore
**test-only** today.

- [ ] **Broken `PMeet` existential unpacking
  (`Refined/Transition.hs:1136-1139, 1169-1171`) [HIGH; latent]**
  - `stepObjectPackR` / `stepObjectPackL` apply `fmap (\idL' -> next idL' bodyR)
    sL'`, pairing each type argument of a concrete nominal struct against the
    entire existential body (`i32` vs `My_Callback<T>` -> instant `SConflict`).
    (If `params = []`, it silently succeeds; `PJoin` returns `VExistential`.)
    Triggered by by-value assignment between a polymorphic struct and an array
    element; not hit in `c-toxcore` today.

- [ ] **Missing pointer/array invariance and `const` soundness
  (`Refined/Transition.hs:341-420, 443-449, 493-498, 910, 992-994, 1021-1023`;
  `Refined/Inference/Types.hs:222-247`) [MEDIUM-HIGH]**
  - `TargetObject` (`910`) and `Arr` (`414-415`) always pass `[Covariant]`;
    passing non-physical `const T*` to `T*` silently produces
    `Quals False False` with no conflict (see also `TransitionSpec.hs:423-429`,
    with a stale comment at `424`: `i32ConstID` is `Quals True False`). Note
    `InferenceSpec.hs:408-418` intentionally permits casting away non-physical
    `const`; confirm the contract before tightening.
  - `stepReference` (lines `341-420`) omits the `isContradiction` check for
    `qPhysical`.
  - `refineVarL`/`refineVarR` (`992-994, 1021-1023`) invert `qPhysical` (`||`
    for `PJoin`, `&&` for `PMeet`, opposite to `stepObject`/`stepReference`) --
    test-only today (`Solver` discards `StepResult` qualifiers).
  - `Ownership` `Ord` matches `TypeSystem/Core/Qualification.hs:65`, but the
    join/meet ops in `Refined/Transition.hs:352-354` are inverted relative to
    `Qualification.hs:133, 140, 147` (`QOwned' <: QNonOwned'` vs the reverse) --
    test-only today (`oRes` is discarded).

- [ ] **Broken `RFunction` contravariance and `CInherit` one-way inheritance
  (`Refined/Transition.hs:324, 922-924`; `Refined/Solver.hs:195`) [HIGH]**
  - `TargetFunction` (`922-924`) swaps `(aR, aL)` and `(teRefineL, teRefineR)`
    in `env`, but `Solver.hs:195` recomputes `(True, not (psOneWay ps))` from
    `psOneWay`, inverting the one-way direction on nested/opaque parameters
    under `CInherit` and allowing call sites to refine callee definitions.
  - `stepFunction` (`324`) applies `Contravariant` (`PMeet -> PJoin`), so
    meeting `RFunction [S32Ty]` with `RFunction [F32Ty]` joins to `SAny` with no
    conflict (practically test-only; only hit if `RFunction` sits inside
    `TargetObject`). Blocks on replacing `psOneWay` above.

- [ ] **Existentials, De Bruijn canonicalization, and `PJoin` bugs
  (`Refined/Inference/Lifter.hs:92-95`; `Refined/Transition.hs:514-519,
  1095, 1194-1212`; `Refined/Context.hs:73, 85, 92`) [LOW today; test-only]**
  - Nothing in `src/` constructs `TIdDeBruijn`; `Lifter.hs` leaves refinable
    `TIdParam`s unchanged.
  - `stepObjectExistential` (`1095`, also `1129, 1163, 1198`) pushes `[0..k-1]`
    repeatedly for nested existentials, breaking `eqTid` on outer binders
    (`[0, 0]` maps index 1 to 0). `pushMapping` (`85`) masks values to 4 bits
    (`.&. 0xF`) despite capping depth at 30, and `getMapping` (`92`) has no
    `idx < 0` check.
  - `stepObjectNominal` existential promotion (`1194-1212`) drops `psNodeR`,
    ignores `teFixed`, and fails to increment `depthR`.
  - `PJoin` is never emitted anywhere by `Refined.Inference`.

- [ ] **Hash-only `Eq`/`Ord`, non-termination risks, and Skolem key collisions
  (`Refined/Context.hs:56-60`; `Refined/Solver.hs:98, 124, 217`;
  `Refined/Transition.hs:102-104, 136-148, 209-220, 535-544, 813-820, 854-862,
  990-1033, 1076`) [MEDIUM-HIGH]**
  - `MappingRefinements` implements `Eq` and `Ord` solely via 64-bit XOR
    `mrHash` (no map tie-breaker), and `Solver.hs:217` checks only `mrHash` to
    detect refinement changes (instead of `changedKeys`).
  - `getEffectiveNode` and `boundVarKey` lack cycle guards while
    `stableCompareTID` is non-total (hashes `TIdName` and `TIdSkolem`; note its
    32-bit `TIdInstance` mask cannot fire from `Inference` because `tsNextId`
    is `Word32`), allowing 2-cycles when combined with mixed depths or cyclic
    input.
  - `getStableNodeIdent'` (`102-104`) maps every `Ptr` node to `(9, 1)` (and
    every `Arr` to `(9, 0)`), causing `TIdSkolem` `variableKey` collisions
    across distinct temporary pointer expressions (`(&a)->cb` vs `(&b)->cb`; 0
    `)->` in `c-toxcore` `.c`/`.h`).
  - `getEffectiveNode` passes a single `depth` down variable chains; several
    sites read/bind raw `psNodeL`/`psNodeR` instead of `effIdL`/`effIdR`.
  - `Solver.hs:98, 124` uses `Map.fromList` keyed by `ProductState` (ignoring
    origin/file and `PathContext`), silently dropping secondary locations or
    differing `PathContext`s on colliding keys.

- [ ] **Lattice / Safety Algebra bugs and dead code in `Refined.Transition`
  (`Refined/Transition.hs:250-295, 322, 328, 395, 451-490, 572-582, 599-638,
  1224-1236`) [MEDIUM; mostly test-only]**
  - `isBot'`/`isTop'` (`250-295`, active): `isBot'` collapses entire
    `VVariant`/`RFunction`/`VNominal` nodes if any child is `SBottom`/
    `NullPtrTy`; `isTop'` collapses `QNonnull'` `Ptr`/`Arr` when its pointee
    `isBot` (and enclosing nodes on any `isTop'` child); neither memoizes `False`
    results (exponential DAG risk).
  - `VProperty`/`VSizeExpr` vs `VBuiltin` (`451-490`, active asymmetry):
    asymmetric (commented intentional), bypasses `isContradiction`, and sets
    `qPhysical = qPhysical qR` despite the comment on line `454` saying to
    force `False` (returned `qPhysical` is discarded by `Solver`).
  - `(VSingleton S32Ty 2) join (VSingleton S32Ty 3)` (`599-600, 638`) falls
    through to `SConflict` instead of widening to `VBuiltin S32Ty`, and several
    `PJoin` catch-alls return `SConflict` instead of `SAny` (test-only;
    `TransitionSpec.hs:311-317` currently asserts `SConflict`).
  - Shadowed/dead code at lines `572-582` (`VBuiltin NullPtrTy`, reachable only
    via a stale-`nodeL` `rebindBetter` quirk) and `1224-1236` (`teCurrentPath`
    is always `emptyPath`).

- [ ] **Additional `Refined.Inference.*` bugs & `pendingWith` gaps
  (`Refined/Inference.hs:401-408, 481, 536-547, 635-672`;
  `Refined/Inference/Translator.hs:150-179, 225-234, 259-264`;
  `Refined/Inference/Substitution.hs:64-112`; `Refined/Pretty.hs:73, 76`)**
  - `ConstDefn` (`Inference.hs:481`) reverses constraint order
    (`addConstraintCoerced loc ctx nid iId`), rejecting
    `const int32_t x = sizeof(int32_t);` (and `const S x = y;` for a const
    global `y`).
  - `Translator.nodeToTypeInfo` (`150-179`) and `Inference.collectFunction`
    (`536-547`) drop `NonNullParam`, `NullableParam`, `TyBitwise`, and `TyForce`
    to `Unsupported`/`SAny` and omit them from `tsVars`. (`NonNullParam`/
    `NullableParam` are programmatic-AST only, though `unwrapParam` should be
    reused; **`TyForce` is active** on `(force ...)` casts in `c-toxcore`.)
  - `collectRefinementsCimple` (`Inference.hs:401-408`) throws `error` on the 2
    unhandled `C.NodeF` constructors: `C.TyPointer` and `C.FunctionPrototype`.
  - `VSizeExpr` (`Inference.hs:635-672`, `Transition.hs:1307-1353`) ignores
    `BopPlus` (accepting `sizeof(T) + 16` and dropping the second term in
    `sizeof(T) + sizeof(T)`), sums duplicate term coefficients via
    `fromListWith (+)` but drops earlier duplicate node IDs in `finalTerms`
    (`Map.fromList`), and hashes only `VNominal` names (ignoring type params).
  - Cyclic `substitute` (`Substitution.hs:64-112`) leaves stale back-edges to
    old node IDs; standalone `VoidTy` allocates duplicate nodes in
    `Translator.hs` (active on every `const void *`).
  - `Pretty.hs:73, 76` calls `T.pack $ show $ lexemeText l` on a `TemplateId`,
    printing `struct TIdName "Foo"` so the `"struct "` prefix check never
    matches.
  - 7 `pendingWith` specs in `test/Language/Hic/Refined/InferenceSpec.hs`
    (`554, 909, 1045, 1081, 1166, 1182, 1334`), including line `909` (`"a
    pointer parameter stored in a void * field loses its type"`) and line
    `1081` (`"unrelated uses of global templates are not yet isolated"`).

---

# 3. AST Lifting and Lowering (Code + Tests)

- [ ] **`TaggedUnionMemberAccess` hardcodes `PointerAccess` on lowering
  (`Ast.hs:148-152`; `Passes/TaggedUnion.hs:257-269, 512-513`;
  `Refined/Inference.hs:125`) [HIGH]**
  - Lifts both `.` and `->` accesses but stores no `isPtr :: Bool` and always
    lowers to `C.PointerAccess` (`s.data.mem` -> `s->data.mem`). On the normal
    CLI, `tools/hic-check.hs:334-345` aborts at the round-trip diff gate before
    Layer 4 runs; under `--exemplars` or direct library calls, the corrupted AST
    feeds straight into `BufferSize`/`Nullability`/`Lifetimes`. Also drops union
    field source locations via `dummyLexeme` (which slips past `comparable`).
    Not triggered in `c-toxcore` today (all switches use `->type`).

- [ ] **`Context.collectContextWith` inserts every `C.Struct` into `ctxUnions`
  (`Inference/Context.hs:50-53, 59-65`; `Passes/TaggedUnion.hs:184-202, 331`)
  [MEDIUM-HIGH]**
  - Any plain 2-field struct `{ Enum tag; SomeStruct payload; }` is falsely
    promoted to a `TaggedUnion`.
  - Commented, bitfield, and preprocessor members yield `""` in
    `extractEnumMember` and `extractMemberName`, matching every enum via
    `"" isSuffixOf x`. (Array members do NOT yield `""`: the dimension list is
    wildcarded.)

- [ ] **Other `TaggedUnion` and `Type` pass bugs
  (`Passes/TaggedUnion.hs:70-81, 173-177, 217-226, 241-248, 275-310, 368-380,
  416-426, 497-506`; `Passes/Type.hs:36-56`) [MEDIUM-HIGH]**
  - `infer` does not thread local `VarDeclStmt` bindings across `CompoundStmt`
    (or `C.Group`), causing `switch (local_tu.type)` to fail lifting and emit
    false diagnostics (fix `isPtr` above first); `updateFromParam` ignores
    `Commented`/`NonNullParam`/`NullableParam`.
  - `inferGetter` ignores object/`isPtr` of `thenExpr`, accepts `->` while
    lowering to `.`, and never checks `tagField`, `unionField`, or `(tagVal,
    member)` correspondence; `validateFile` for `TaggedUnionGet` (`368-372`)
    performs a vacuous access check (though it still recurses into `obj` and
    `elseExpr`); `inferTagGetter` never checks `tagField == tuTagField`.
  - `partitionCases` drops comments/`#ifdef` inside `switch` and moves
    `default:` to the end; `isSupportedBody` rejects unbraced `case X: break;`;
    `validateFile` skips `TaggedUnionConstruct` subexpressions; `matchObjName`
    collapses `a->x` and `a->y` to `"a"` while rejecting `events[0]`.
  - `Type.getType` does not resolve typedefs on member types.

- [ ] **`Iteration` pass crashes and mislifts
  (`Passes/Iteration.hs:58-66, 109, 130-153, 177-181, 189-203, 219, 238-240,
  260-275, 342, 350-354`) [HIGH]**
  - `stripHic` crashes with `error "Unexpected HicNode in identifyContainers"`
    when a `for` loop indexes a `TaggedUnionMemberAccess` inside a `Match`.
  - `findUsages` wildcards `IterationElement`'s iterator (`_`), corrupting
    inferred `feContainers` and diagnostics on nested loops (not the lowered
    `arr[j]` expression itself).
  - `inferFind` breaks round trip on a **braceless `for` body** containing `if`
    (`271, 273`; a braceless `if` inside a braced `for` round-trips), never
    checks `return`/`break`, and unconditionally swallows the next statement
    after any `for { if (...) }` loop as `fOnMissing`.
  - `isAssigned` misses `arr[++i] = 0`, `(i) = 5`, and `&i`. `inferFor`
    ignores init values, bounds/ops, and bound mutations. `findLoop` only
    checks the first loop in a block. `substitute` ignores shadowing and
    drops source locations.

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

None of these are called under `--solver refined`. Note on reachability:
`TypeSystem.Core.Subtype` is currently **test-only** (called only via
`Lattice.subtypeOf` -> test-only `TypeSystem.Core.Solver`, not by
`--solver ordered` or `--solver simple`). Only `Transition/Atoms.hs`
(`mergeInt`) and `TypeGraph.lfp` are reachable from `ordered`/`simple`.

- [ ] **`VTypeRef` subtyping ignores nominal type names
  (`TypeSystem/Core/Subtype.hs:150-154`) [LOW today; test-only]**
  - Matches `(VTypeRef rAct _ asAct, VTypeRef rExp _ asExp)` without comparing
    the names (`struct Alpha <: struct Beta` returns `True`). Missed by
    QuickCheck because `Arbitrary (TypeInfo p)` (`Core/TypeSystem.hs:445-465`)
    omits `TypeRef` and 7 other constructors (11 of 19 generated).
- [ ] **Co-inductive `seen` set omits `QualState`
  (`TypeSystem/Core/Subtype.hs:60-65`) [LOW today; test-only]**
  - Caches `(iAct, iExp, swapped)` without `q`, allowing a covariant visit to
    poison an invariant mutable pointer check whenever `swapped` matches (e.g.
    two parameters of the same function, or a return vs a callback parameter).
- [ ] **`stepSubtype` ignores `isConst` past level 1
  (`TypeSystem/Core/Subtype.hs:38, 40`) [LOW today; test-only]**
  - Accepts `int *** <: const int ** const *`, violating C11 6.3.2.3.
- [ ] **`VTemplate` subtyping ignores index, nullability, and ownership
  (`TypeSystem/Core/Subtype.hs:149`) [LOW today; test-only]**
- [ ] **Integer subtyping/widening uses `Ord StdType`
  (`Subtype.hs:97, 101, 103`; `Transition/Atoms.hs:116-118`;
  `Core/TypeSystem.hs:109-125`) [HIGH for `ordered`/`simple`]**
  - Claims `uint8_t <: int8_t`, `int8_t <: uint16_t`, `int64_t <: size_t`.
- [ ] **`TypeGraph.lfp` drops qualifiers on eliminated `VTemplate` nodes
  (`TypeSystem/Core/TypeGraph.hs:299-308`) [MEDIUM for `ordered`/`simple`]**
- [ ] **Re-enable commented-out lattice properties
  (`TypeSystem/Core/LatticeSpec.hs:548-550, 560-563`) and resolve the 8
  `pendingWith` specs across `TypeSystem/{Core,Ordered,Standard}`.**
- [ ] **Review test-only modules `TypeSystem.Core.Solver` and
  `TypeSystem.Core.Substitution`** (no callers in `src/` or `tools/`; removing
  `Solver` leaves `Subtype` and `Lattice.subtypeOf` with no `src/` callers).

---

# 5. CLI, Build, Tooling, Dead Code & Test Suite Health

## 5.1 CLI & Build Config (Code)

- [ ] **`tools/hic-check.hs` exit-code and UX bugs (`tools/hic-check.hs:284-333,
  365, 380-408, 471-477`)**
  - Exits `0` when `--solver ordered` or `--solver simple` reports type errors.
  - Prints `"Type check successful."` on line 304 before running `--solver
    refined`.
  - Omits `"... and N more errors elided."` on refined failures when errors
    exceed `--max-errors` (`381-406`).
  - Inference `progDiagnostics` are never fatal (keep non-fatal until Section 3
    false diagnostics are cleared); `--stop-after` earlier than `PhaseSolving`
    still runs Global Inference and writes `null` JSON files for skipped phases.
  - `checkFile` (`471-477`) writes to hardcoded `/tmp/hic-check-*.ast` and uses
    `callProcess "diff"` (which throws `IOException` on exit code 1); line 312
    calls `B.readFile` without catching `IOException`.
  - Clean up unused imports (14 lines/items, 16 names) causing
    `-Wunused-imports` under `-Wall` (`hic.cabal:131`).
- [ ] **Fix `cimple` version bounds (`stack.yaml:5`, `hic.cabal:116`)**
  - Code pattern-matches on `C.AttrAllocSize` (added in `cimple` `0.0.33`;
    workspace `hs-cimple` is `0.0.34`), while `stack.yaml` pins `cimple-0.0.32`
    and `hic.cabal` says `cimple >=0.0.28`, breaking `stack build` and
    `.github/docker/Dockerfile`.
- [ ] **Fix scripts & Bazel/Cabal hygiene**
  - `tools/run-hic-check.sh:18-24`: breaks `--allow-casts foo.c` by treating
    every `*.c` argument as an input source; writes `hic-check.log` into
    workspace root when output exceeds 200 lines.
  - `run-profile.sh:4`: hardcodes a machine-specific nix `.stack-work` hash
    path and `/src/workspace/c-toxcore/...`.
  - `tools/BUILD.bazel:32`: unused `mtl` dep; `BUILD.bazel:143-146` redundant
    glob; `BUILD.bazel:215-239` compiles `TestUtils.hs` twice; mirror or
    document `BUILD.bazel`/`tools/BUILD.bazel` `ghcopts` in `hic.cabal`.

## 5.2 Test Suite & Structural Hygiene (Code + Tests)

- [x] **Fix 5 neutered regression tests in `LifetimesSpec.hs`
  (`LifetimesSpec.hs:1286-1454, 2086-2204`)**
  - The 4 positive way-splitting tests and the negative control (`2153-2204`)
    all expect the exact same output (`["on list watch", "ev_del#2 watch"]`)
    because `ev_del` lacks `assert(!watch->deleted)` and `callWith.listed`
    (`Lifetimes.hs:3297-3305`) masks way-splitting.
  - *Fixed* (Fix #13): simplified `Watch` to `{ int fd; }` and `ev_del`'s
    running branch to `ev->deleted = watch; return;` so the 4 positive tests
    report `["ev_del#2 watch"]` and the negative control reports
    `["ev_del#2 watch", "left loop s->ev->deleted"]`, distinguishing the
    `ev->running` way-split without the `flagged` list mask.
- [ ] **Fill major unit-test coverage gaps**
  - Add dedicated specs for `Desugar`, `Counted`, `Owners`, `Linked`, and
    `BufferSize/{Facts,Integers,Escape,Held,Callbacks,Env}`.
  - Expand `SameObjectsSpec` (currently 2 tests), `EffectsSpec` (missing 2-hop
    `callbacks-by-object` and `mayChange`), `HandlersSpec`, `ContextSpec`, and
    add `ClosedExcept` tests to `LifetimesSpec`.
- [ ] **Delete 100%-dead code**
  - `src/Language/Hic/Refined/Lattice.hs` (0 callers anywhere).
  - `Refined/Solver.hs:59-80` (`TypeSummary`, `SolverEnv`, `FilterResult`).
  - `Refined/Context.hs:125-132` (`unsafeGetTag`, `unsafeGetId`, plus
    `deleteRefinement` at `112-119` and `tsCurrentPath` at
    `Inference/Types.hs:95, 279`).
  - Unused-in-production `PathContext` constructors/helpers (`pcAliases`,
    `simplifyPath`, `ParamRoot`, `InstanceRoot`, `IndexStep`, `VarStep`,
    `EqConst`, `NotConst` -- `simplifyPath` and constructors are used only in
    `test/`), or wire them up if needed.
  - Dead `updateEnv` in `Passes/Iteration.hs:42, 284-309`; decide whether to
    wire the 8 `examples/*.c` files into tests/docs or remove them.
- [ ] **Refactor structural debt**
  - Break up the 7,651-line `BufferSize.hs` monolith (including the 25-field
    `Named` constructor at line `7150`) into focused submodules.
  - Finish deduplicating AST helpers: `unwrapParam` is already deduplicated in
    `AstUtils.hs:127-131` and `stripped` in `Env.hs:1686-1689`, but duplicates
    remain (`Callbacks.unwrap`, `Held.unwrap`, `Env.unwrap`,
    `Nullability.unparenArg`, paren-only `unparen`, 5 `isZero` variants, local
    `assigned`/`fieldOf` helpers). Also align `BufferSize` vs `Nullability`
    desugaring pipelines (`copiesPerTable`).
  - Replace partial `foldl1`/`foldr1`/`minimum`/`maximum`/`Map.!`/`IntMap.!`/
    `!!`/`fromJust`/`error` calls (~150 non-comment hits) with `NonEmpty` or
    safe lookups.
  - Replace hardcoded toxcore names (`Effects.hs:1301-1316`,
    `Linked.hs:208-211` `crypto_memzero`, `Platform.hs:71` `os_`) and the
    `Platform.keepsNothing` prefix wildcards (`crypto_`, `randombytes_`,
    `sodium_` at `Platform.hs:100-102`; currently mitigated by `Escape.mayKeep`
    checking defined functions in `keeps` first) with explicit allowlists or
    project configuration.

---

# 6. Documentation vs. Code Alignment

*(Not re-audited on 2026-12-17; note `doc/model/trust.md` received updates for
`addrinfo.ai_addr` and opaque-struct `bytesThrough` sparing during Fixes #6-#7.)*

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

Ordered by dataflow dependencies, real soundness/crash impact, `c-toxcore`
false-positive risk, and reachability (Fixes #1-#9 are already ticked above):

1. **`Linked.hs` + `Counted.hs` + `Lifetimes.freedOnList` sweep arg:** *(done)*
2. **`Desugar.hs` + `SameObjects.hs` (+ Fix #9 `InitialiserList` follow-up):**
   *(done)*
3. **Split `realloc` from fresh allocators (`envFreshAllocs` / `envReallocs` /
   `envAllocSizes`):** *(done)*
4. **Low-risk `Lifetimes.hs` fixes + 5 neutered `LifetimesSpec.hs` tests:**
   *(done)*
5. **Localized fixes in `Callbacks`, `Held`, `Escape`, `Nullability`,
   `BufferSize`, and `Env`:** *(done)*
6. **Public-struct gating:** *(done)*
7. **`Integers.hs` + `BufferSize.hs` conversions and UB:** *(done)*
8. **`BufferSize.hs` aliasing and pair-member invalidation:** *(done)*
9. **High-blast-radius `Lifetimes.hs` fixes:** *(done)*
10. **Flat `static` function namespaces:** *(done)*
11. **CLI/build (Section 5.1) + active AST-lifting bugs (Section 3):**
    `hic-check.hs`, `stack.yaml`/`hic.cabal` `cimple >=0.0.33`, scripts/Bazel;
    then `Iteration.stripHic` crash, `TaggedUnionMemberAccess` `isPtr` +
    `dummyLexeme`, `ctxUnions`, `""` filter, `TaggedUnion.infer` `VarDeclStmt`
    threading (after `isPtr`), and remaining `TaggedUnion`/`Iteration`/`Raise`/
    `Engine` bugs.
12. **`Refined` type solver and inference (Section 2):** active/latent items
    first (`ConstDefn`, `Pretty.hs`, `TyForce`/`TyBitwise`,
    `MappingRefinements`, cycle guards, Skolem `Ptr`/`Arr` hash, `isBot'`/
    `isTop'` memoization, `psOneWay` -> `(psRefineL, psRefineR)`,
    `stepObjectPackR`/`L`, `stepReference` `qPhysical`,
    `collectRefinementsCimple`, `VSizeExpr`, cyclic `substitute`, `VoidTy`,
    `Solver.hs` `Map.fromList`). Defer `PJoin`-only and `TIdDeBruijn` items
    until `Inference` emits them.
13. **Dead code and structural debt (Section 5.2):** plus `CType` `T (*p)[N]`
    refactor and `Platform.keepsNothing` allowlist.
14. **Documentation reconciliation (Section 6):** once behavior settles.
15. **Side-goal solvers (Section 4):** start with `Transition/Atoms.hs`
    (`mergeInt`) and `TypeGraph.lfp` (the only items reachable from
    `ordered`/`simple`).

---

# 8. Ruled Out on Re-Verification (2026-12-17)

- `Callbacks.hs:growingFields` skipping `resolveType`: `Env.typeOfExpr` already
  calls `resolveType` (`Env.hs:1558-1559`).
- `Desugar.hs:writeOutMacros` duplicating side-effecting macro arguments:
  matches C11 6.10.3.1 preprocessor semantics (evaluating once would be
  unsound; only caveat is duplicated arguments share the call-site `AlexPn`).
- `Desugar.hs:settleDefined` and `#ifndef FOO ... #endif` without `#else`:
  `hs-cimple` produces `PreprocElse []`, already handled in `Desugar.hs:238`.
- `Env.hs:returnsExprOf` missing wider struct fields: a field access requires a
  struct parameter. A struct type never equals integer `ret`, so hic always
  emits the wrapping cast. Integer promotions and wider constants/`sizeof`/casts
  remain in Section 1.1.
- `Inference/Context.hs:extractMemberName` returning `""` for array members:
  the dimension list is wildcarded `_`, so array members return their name.

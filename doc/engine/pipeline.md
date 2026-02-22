# `hic-check` Pipeline and Phases

`hic-check` (`tools/hic-check.hs`) parses all input Cimple files into one `Language.Cimple.Program`. It then runs one of three solver pipelines selected by `--solver` (`refined`, `ordered`, or `simple`), optionally stopped early with `--stop-after`.

## Execution paths in `hic-check`

| Mode | `executePhase` phases run | Type / safety checks | AST lifting & round-trip |
| :--- | :--- | :--- | :--- |
| `--solver refined` (default) | `PhaseGlobalStructural` only | `collectRefined` + `solveCollectedWith` (Refined solver and companion analyses) | Runs after Phase 1 (before Refined); round-trips unless `--exemplars` |
| `--solver ordered` | All 7 phases (`PhaseGlobalStructural` .. `PhaseSolving`) | Reports `osrErrors` from `PhaseSolving` | Runs after `PhaseSolving`; round-trips unless `--exemplars` |
| `--solver simple` | None | `typeCheckProgram` (`Standard` 4-pass solver) | Runs after `Standard` (rebuilding `TS.collect`); round-trips unless `--exemplars` |
| `--stop-after <phase>` | `PhaseGlobalStructural` .. `<phase>` | Skipped if `<phase> < PhaseSolving` | `fromCimpleWith` still runs; round-trip and Refined are skipped if `<phase> < PhaseSolving` |

If you pass `--dump-json BASE`, `hic-check` writes all 7 `BASE-<phase>.json` files after `executePhase`, putting `null` in the files for phases that did not run.

## The 7 phases of `Language.Hic.Phase`

We define these 7 phases in `src/Language/Hic.hs` for `--solver ordered` and `--stop-after`.

### Phase 1: `PhaseGlobalStructural` (`Ordered/HotspotAnalysis.hs`)

We run `TS.collect` across the whole program to build the global `TypeSystem` (struct, union, enum, typedef, and function descriptors with normalised `P0`, `P1`, ... template parameters) and record generic hotspots (declarations containing templates).

### Phase 2: `PhaseArrayUsage` (`Ordered/ArrayUsage.hs`)

We classify every array into one of three flavours based on its index expressions across the program:

- `FlavorHomogeneous` means only variable indices are used.
- `FlavorHeterogeneous` means only literal indices are used.
- `FlavorMixed` means both literal and variable indices are used.

`ConstraintGeneration` does not promote `FlavorMixed` arrays to `FlavorHomogeneous`. Literal indices still produce indexed templates (`Template T (Just idx)`), while variable indices produce unindexed templates (`Template T Nothing`). On `c-toxcore`, packet and callback registries are classified as `FlavorHomogeneous`.

### Phase 3: `PhaseCallGraph` (`Ordered/CallGraph.hs`)

The call-graph phase builds the direct-call graph and computes bottom-up Strongly Connected Components (`Acyclic` and `Cyclic`). Indirect calls through function pointers do not appear as edges in this graph.

### Phase 4: `PhaseInvariants` (`Ordered/Invariants.hs`)

Invariant discovery looks for structural invariants (such as coordinated callback and userdata pairs in structs) over the call-graph SCCs, iterating to a fixpoint on cyclic SCCs and updating the `TypeSystem`.

### Phase 5: `PhaseNullability` (`Ordered/Nullability.hs`)

Nullability analysis runs forward dataflow over each function CFG (`Core/CFG.hs`). Branch conditions inject synthetic `__tokstyle_assume_*` CFG nodes so `_Nullable` pointers checked for non-null are refined to `_Nonnull` along the guarded path.

Right now `Ordered/Nullability.hs` treats `malloc` and `realloc` returns as non-null.

### Phase 6: `PhaseConstraintGen` (`Ordered/ConstraintGeneration.hs`)

Constraint generation walks each function body with lexical scoping to emit constraints (`Equality`, `Subtype`, `Callable`, `HasMember`, `CoordinatedPair`, etc.), upgrading guarded variables with the Phase 5 nullability facts.

Unhandled AST nodes record `cgrDiagnostics` and fall back to `VoidTy` in `convertToTypeInfo`. Neither `Ordered/Base.hs` nor `hic-check.hs` prints `cgrDiagnostics` yet.

### Phase 7: `PhaseSolving` (`Ordered/Base.hs`)

The ordered solver processes constraints bottom-up in SCC order using eager unification (`Ordered/Unification.hs`), `Core.GraphSolver` for cyclic bindings, and `captureSignature` to generalise each SCC.

- For an `Acyclic` SCC, we run 2 passes (Pass 1 binds and resolves; Pass 2 checks and reports errors).
- For a `Cyclic` SCC, we run 3 passes (Pass 1 runs all constraints, Pass 2 re-runs dependent constraints `Callable`, `HasMember`, and `CoordinatedPair`, and Pass 3 runs all constraints with error reporting).

There are two known issues in `Ordered`:

- In `Ordered/Unification.hs`, `bind` ignores both `(Nothing, Just _)` and `(Just _, Nothing)` index mismatches (only pairing matching indexed or unindexed bindings), so mixing literal and variable indices on a local array (`void *h[2]; h[0] = pi; h[i] = pf;`) can miss a mismatch.
- Bindings recorded in `ssCyclicKeys` are solved co-inductively via `Core.GraphSolver`, but `Ordered/Base.hs` still rejects some cyclic bindings through an occurs check.

## Global Inference (AST lifting)

High-level AST lifting (`Language.Hic.Inference.Engine`) is not part of `Language.Hic.Phase`. In `hic-check`, it runs with the Phase 1 `TypeSystem` (`garTypeSystem`), never with Phase 6 solved types. We run a fixed 3-pass loop over `TaggedUnion`, `Scoped`, `Raise`, and `Iteration`, print non-fatal validation diagnostics, and verify round-trip lowering modulo `C.removeSloc . C.elideGroups`. See [inference.md](inference.md).

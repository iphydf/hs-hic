# Solvers and Companion Analyses

Hic has three type solvers (`Standard`, `Ordered`, and `Refined`), a shared graph-algebra engine (`TypeSystem.Core`) used by `Standard` and `Ordered`, and a set of whole-program memory, integer, and lifetime analyses run by `--solver refined`.

## `Standard` solver (`--solver simple`)

`Language.Hic.TypeSystem.Standard.Solver` (`solveConstraints`) runs 4 fixed passes over a flat list of constraints collected from the whole program. Passes 1 to 3 refine bindings, and Pass 4 checks and reports errors. Cyclic bindings go through `TypeSystem.Core.GraphSolver`.

## `Ordered` solver (`--solver ordered`)

`Language.Hic.TypeSystem.Ordered.Base` (`runOrderedSolver`) solves per-function constraints produced by `Ordered.ConstraintGeneration` (`Equality`, `Subtype`, `Callable`, `HasMember`, and `CoordinatedPair`). `Lub` exists in the `Constraint` ADT, but we never generate it and `Ordered/Base.hs` ignores it.

We run bottom-up over call-graph SCCs with eager unification (`Ordered/Unification.hs`), using 2 fixed passes for `Acyclic` SCCs and 3 fixed passes for `Cyclic` SCCs. There is no worklist loop and no post-solving AST inflation stage.

In `resolveBindings`, non-cyclic bindings use chain substitution (`resolveDeep`), while cyclic bindings (`ssCyclicKeys`) delegate to `TypeSystem.Core.GraphSolver`. At the end of each SCC, `captureSignature` converts remaining local solver variables into canonical `TIdParam`s and updates the `TypeSystem`.

## `TypeSystem.Core` graph solver

We use `TypeSystem.Core` in `Standard` and `Ordered` for cyclic bindings, and in `Core.Lattice` for `join`, `meet`, and `subtypeOf`.

- `TypeSystem/Core/TypeGraph.hs` represents `TypeInfo` trees as finite directed graphs of `RigidNodeF` nodes with absolute `NodeId`s, preserving bisimilarity across `fromTypeInfo` and `toTypeInfo`.
- `TypeSystem/Core/Bounds.hs` finds the join and meet of two graphs (see [lattice.md](../model/lattice.md)).
- `Core/GraphAlgebra.hs` minimises graphs with Moore partition refinement (`minimize`). It calls `error` if a node is missing.
- `Core/AlgebraicSolver.hs` and `TypeSystem/Core/GraphSolver.hs` run Kleene-style variable elimination over a strictly shrinking variable set, solving local least fixed points via `TypeGraph.lfp`.

## `Refined` type solver (`--solver refined`)

The refined solver (`Refined/Inference.hs`, `Refined/Solver.hs`, `Refined/Transition.hs`) does not use `Core.GraphAlgebra` (it never imports it) and does not minimise graphs.

### Collection (`collectRefined`)

`collectRefined` walks the lifted Hic AST across all files and collects four inputs for the solver:

- `colNodes` is a flat `Map Word32 (AnyRigidNodeF TemplateId Word32)` graph.
- `colRegistry` stores nominal struct, union, and enum definitions (`Refined/Registry.hs`).
- `colDefinitions` lists `(varNode, declaredTypeNode)` pairs for declared variables and struct-pointer fields.
- `colConstraints` holds `CSubtype` constraints (always emitted with `PMeet`) and one-way `CInherit` constraints.

We build existential wrappers (`VExistential`) eagerly during lifting and translation (`Lifter.hs` and `Translator.hs`). `tsNodes`, `tsSkolems`, and `MappingRefinements` stay flat and global across the program rather than being popped on scope exit.

### Global worklist solving (`Refined/Solver.hs`)

`Refined/Solver.hs` exposes `solve` (a fail-fast worklist that stops at the first `SConflict`) and `solveAll` (which `solveCollectedWith` uses). `solveAll` runs five steps:

1. It pre-binds declaration variables from `colDefinitions` to their declared types and marks their keys immutable in `teFixed`, so assignments are always checked against declarations regardless of constraint order.
2. It steps reachable `ProductState`s via `Refined.Transition.step` and tracks reverse dependencies (`deps` and `revDeps`) so refinement changes re-enqueue affected states.
3. It resolves competing variable refinements with a deterministic preference order (`betterBinding`) and caps binder depth at 30 (`MappingContext` is a 128-bit bitfield).
4. It discards refinements from conflicting states to stop one error from cascading into others.
5. Once the worklist finishes, `finalConflicts` filters to conflicts still reachable from root constraints under the final refinements, dropping transient conflicts superseded by `betterBinding`.

## Companion `Refined` analyses (`solveCollectedWith`)

Alongside `solveAll`, `solveCollectedWith` lowers the Hic AST back to Cimple and runs the companion whole-program analyses that make up most of `src/Language/Hic/Refined/`.

- `BufferSize` (`Refined/BufferSize/`) runs an inter-procedural linear inequality (Fourier-Motzkin) analysis over buffer sizes, pointer offsets, and integer ranges. It handles declared size comments (`Declared`), lookup tables (`Held`), monotonic literal-incremented fields (`growingFields`), closed-callee per-call-site integer specialisation, and callback dispatch tables (`Callbacks`: 2 to 4 site copies per registered callback with `fnSuperseded`, setter-only table slots where direct stores via `rdNamed` disable the slot, and invalidation when a slot variable is mutated before invocation).
- `Nullability` (`Refined/Nullability.hs`) runs forward CFG dataflow for `_Nonnull` and `_Nullable` pointers, uninitialised locals (`unsetRoots`), and uninitialised allocations (`unsetArrays`).
- `Effects` (`Refined/Effects.hs`) and `Handlers` (`Refined/Handlers.hs`) compute inter-procedural write and call summaries and per-owner callback dispatch (`hdOwners`, `hdGetters`, `hdCarriers`, `hdSelves`) with demand-driven per-owner copies (`Effects.ownedCopies`). Note that `Handlers.makers` does not currently check whether an allocated pointer escapes before returning.
- `Lifetimes` (`Refined/Lifetimes/`, `Holders`, `Lost`, `Chains`, `Linked`, `Counted`, `Owners`, `SameObjects`) checks use-after-free, double-free, `realloc` invalidation, escaping stack locals, shared-object constructor paths up to 4 hops (`Holders`), lost counted objects and watches (`Lost`), singly linked lists and queues (`Chains`), doubly linked and flagged lists (`Linked`), trimmed counted arrays (`Counted`), and reference-counted holders (`Owners`).
- `Unions`, `ObjectTypes`, `Platform`, and `Desugar` check flow-sensitive pointer-bearing tagged unions, client `void *` userdata object types, OS-layer isolation and banned calls, and unexpanded macros.

### Measured cost on `c-toxcore`

On the `//c-toxcore/testing:hic_test` input set (192 files, 99,903 raw lines), `collectRefined` takes about 1.1 s (126,507 nodes, 1,070 registry types), and `solveCollectedWith` (`solveAll` plus all companion analyses) takes about 82 s (116,743 refined solver steps).

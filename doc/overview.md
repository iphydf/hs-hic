# Hic Overview

Hic loads an entire Cimple program (all headers and `.c` files) at once and runs two layers of processing. First, it can lift common C patterns into higher-level AST nodes and lower them back. Second, it runs static analysis using one of three selectable checkers.

## Whole-program loading

C compilers inspect one translation unit at a time. We parse every input file into a single `Language.Cimple.Program` instead. That gives both the lifting passes and the static analysers access to struct layouts, typedefs, call graphs, callee summaries, and cross-file contracts without repeating internal invariants in headers.

## Static analysis

You can select one of three solvers in `hic-check` with `--solver`.

### Refined (`--solver refined`, default)

The refined checker runs a global `Word32`-indexed type-constraint solver (`Language.Hic.Refined.Solver`) along with companion whole-program analyses.

- `BufferSize` checks buffer bounds, pointer arithmetic, signed overflow, division, shifts, integer conversions, assertions, and callee preconditions.
- `Nullability` runs CFG dataflow for nullability and unset pointers or locals.
- `Lifetimes` checks use-after-free, dangling pointers, escaping locals, shared-object holders, intrusive lists and queues, counted arrays, and reference-counted owners.
- `Unions` checks pointer-bearing tagged unions flow-sensitively.
- `ObjectTypes` checks `void *` callback and userdata types.
- `Platform` enforces OS-layer isolation and bans unsafe libc calls, and `Desugar` reports macros it could not expand.

See [doc/model/safety.md](model/safety.md) and [doc/model/trust.md](model/trust.md) for the exact rules and assumptions.

### Ordered (`--solver ordered`) and simple (`--solver simple`)

`ordered` runs a 7-phase pipeline (`Phase` in `Language.Hic`) over call-graph SCCs. It classifies array usage, discovers structural invariants, runs CFG nullability, generates constraints, and solves them with eager unification (using `TypeSystem.Core.GraphSolver` for cyclic bindings). `simple` runs the older 4-pass global constraint solver in `Language.Hic.TypeSystem.Standard`. See [doc/engine/pipeline.md](engine/pipeline.md).

## AST lifting and lowering

`Language.Hic.Inference.Engine` runs a fixed 3-pass loop over four `Feature` passes (`TaggedUnion`, `Scoped`, `Raise`, and `Iteration`). It uses the Phase 1 `TypeSystem` and a whole-program `Context` holding enums, unions, typedefs, and discovered tagged unions.

### Reversibility

Every lifted node stores enough of the original Cimple AST to lower back through `Language.Hic.Inference.lower` and `Program.toCimple`. `hic-check` checks round-trip equality after stripping source positions and flattening `C.Group` nodes in one pass (`comparable`, equivalent to `C.removeSloc . C.elideGroups`), because `Scoped`, `Raise`, `TaggedUnionConstruct`, and `Find` lower to `C.Group`.

`TaggedUnion.hs` doesn't lift a `switch` that puts `default:` before a `case:`, because `Match` lowers `default` at the end.

### Implemented `HicNode` constructs

The 12 lifted constructs in `src/Language/Hic/Ast.hs` fall into four groups:

- Control flow: `Scoped` wraps a `CompoundStmt` that starts with an initialised `VarDeclStmt`, ends with a `Label` (e.g. `CLEANUP: free(x);`), and has at least one `goto` to that label in between. `Raise` pairs an assignment with an immediately following `return err;` where `err` is `1`, `-1`, `nullptr`, or `false`.
- Iteration: `ForEach` lifts a `for` loop stepped by `++i` or `i += 1` over one or more stable container expressions `c[i]`, as long as the body doesn't assign to `i`. `Find` lifts a `for` loop with a single `if (pred) then_` (no `else`) where `pred` indexes `c[i]`, paired with the next statement if there is one. Inside those loops, `IterationElement` and `IterationIndex` mark element and index uses.
- Tagged unions: `TaggedUnion` matches a two-field `struct` containing a known `enum` tag field followed by a known `union` field. `Match` lifts a `switch` on that tag field when every case ends in `break` or `return`, and `TaggedUnionMemberAccess` lifts matching `obj->data.member` or `obj.data.member` accesses inside a `Match` arm.
- Tagged-union helpers: `TaggedUnionGet` lifts a function consisting of `return obj->tag == val ? obj->data.member : else;` (or `.` access), `TaggedUnionGetTag` lifts `return obj->field;` (or `.` access), and `TaggedUnionConstruct` coalesces consecutive tag and member assignments (`obj.tag = val; obj.data.member = data;`) when `val` matches `member`.

`Ast.hs` also defines a `Transition` constructor that we neither lift nor lower (`lowerHic` fails with `error` on it). See [doc/engine/inference.md](engine/inference.md) for details.

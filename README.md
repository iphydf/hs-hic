# Hic: High Integrity Cimple

Hic is a whole-program static analyser and AST lifter for [Cimple](https://hackage.haskell.org/package/cimple). We load all headers and source files together, check them for type, memory, and integer safety, and lift selected C patterns into higher-level AST nodes that lower back to Cimple.

## What Hic checks

By default (`--solver refined`), Hic runs our refined type solver together with whole-program safety checks. These cover types and casts, buffer bounds and pointer arithmetic, signed overflow, division, shifts, and integer conversions. They also check assertions, callee preconditions, nullability, unset pointers and locals, object lifetimes (use-after-free, dangling pointers, escaping locals, shared-object holders, intrusive lists and queues, counted arrays, and reference-counted owners), pointer-bearing tagged unions, `void *` callback object types, platform-layer isolation, banned libc calls, and unreadable macros.

We also keep two older type checkers for `void *` templates, callbacks, and pointer qualifiers. `--solver ordered` runs a 7-phase pipeline over call-graph SCCs, and `--solver simple` runs a 4-pass global constraint solver.

On the AST side, Hic recognises common C patterns (`TaggedUnion`/`Match`, `Scoped`, `Raise`, `ForEach`/`Find`) and lowers them back to Cimple. `hic-check` verifies the round-trip after stripping source positions and flattening `C.Group` nodes.

## Project layout

- `src/Language/Hic.hs` contains the 7-phase driver for the ordered checker (`executePhase`) and top-level re-exports.
- `src/Language/Hic/Core/` holds AST utilities, the CFG and dataflow framework, error types, pretty-printing, graph algebra, and the algebraic solver.
- `src/Language/Hic/TypeSystem/{Core,Standard,Ordered}/` contains the shared type graph, lattice, and subtyping code, together with the standard and ordered type checkers.
- `src/Language/Hic/Inference.hs` implements lowering (`lower`), and `src/Language/Hic/Inference/` holds the lifting engine (`Engine.hs`), whole-program lifting context (`Context.hs`), `Program` wrappers (`Program.hs`), and the four lifting passes (`Passes/{TaggedUnion,Scoped,Raise,Iteration}.hs`).
- `src/Language/Hic/Refined/` contains the refined type solver and its companion analyses (`BufferSize`, `Nullability`, `Lifetimes`, `Effects`, `Handlers`, `SameObjects`, `Unions`, `ObjectTypes`, `Chains`, `Linked`, `Counted`, `Owners`, `Desugar`, `Inference/Platform`, and `Inference/Libraries`).
- `tools/hic-check.hs` and `tools/hic.bzl` provide the CLI tool and the Bazel `hic_test` rule.

## Running

```sh
bazel test //hs-hic:testsuite //hs-hic/tools:hic_check_cli_test
bazel run //hs-hic/tools:hic-check -- $PWD/path/to/file.c
bazel test //c-toxcore/testing:hic_test
```

## Documentation

- [doc/overview.md](doc/overview.md) gives an overview of the architecture and the lifted constructs.
- [doc/model/safety.md](doc/model/safety.md) describes the safety checks in each checker and refined analysis.
- [doc/model/trust.md](doc/model/trust.md) lists the assumptions the refined checks rely on.
- [doc/model/polymorphism.md](doc/model/polymorphism.md) explains how the checkers handle `void *` templates and call sites.
- [doc/model/lattice.md](doc/model/lattice.md) documents the type order, join, and meet in `TypeSystem.Core` and `Refined`.
- [doc/engine/pipeline.md](doc/engine/pipeline.md) describes the execution paths and phases in `hic-check`.
- [doc/engine/solver.md](doc/engine/solver.md) covers the internals of the standard, ordered, core graph, and refined solvers.
- [doc/engine/inference.md](doc/engine/inference.md) documents the AST lifting passes and lowering.
- [doc/guide/debugging.md](doc/guide/debugging.md) explains how to inspect ASTs, dump phase JSON, and run tests.

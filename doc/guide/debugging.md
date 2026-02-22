# Hic Debugging Guide

## Inspecting Cimple ASTs

To see the exact Cimple AST for a C file, run `dump-ast` from `hs-cimple`:

```sh
bazel run //hs-cimple/tools:dump-ast -- $PWD/path/to/file.c
# Or JSON output:
bazel run //hs-cimple/tools:dump-ast -- --json $PWD/path/to/file.c
```

Pass absolute paths (e.g. via `$PWD`) when using `bazel run`, because Bazel runs the binary in its own execroot rather than your shell directory.

## Adding a lifting pass

To add a new high-level construct, we touch six places:

1. Add a constructor to `HicNode` in `src/Language/Hic/Ast.hs` and update its `C.Concats` and `Bifunctor` instances.
2. Implement a `Feature` (`featureGather`, `featureInfer`, `featureValidate`, and `featureLower`) in a new module under `src/Language/Hic/Inference/Passes/`.
3. Register the `Feature` in both `src/Language/Hic/Inference/Engine.hs` (lifting and validation) and `src/Language/Hic/Inference.hs` (`lowerHic`).
4. Update the pattern matches in `src/Language/Hic/Inference/Analyze.hs` (`nodeName`), `src/Language/Hic/Pretty.hs` (`ppHicNode`), and `src/Language/Hic/Refined/Inference.hs` (`collectRefinementsHic`).
5. Add the new module to `hic.cabal`, because `hic.cabal` lists modules explicitly (unlike `BUILD.bazel`).
6. Check round-trip integrity with `bazel test //hs-hic:testsuite` and `bazel test //c-toxcore/testing:hic_test`.

## Debugging the refined analyser

`hic-check` runs the refined analyser by default (`--solver refined`). These flags are the main ones we use while debugging:

- `--cost-report N` prints the top `N` functions by type nodes created, top `N` functions by solver steps, and top `N` structs by type parameter count.
- `--called-outside FILE` switches buffer-size, nullability, effects, and lifetime checks from `OpenWorld` to `ClosedExcept`, reading one externally callable function name per line.
- `--allow-casts FILE` suppresses `RefinedCastMismatch` reports in `FILE` (you can pass it more than once).
- `--max-errors N` caps printed diagnostics (the default is `5`; `hic-test.sh` passes `100000`).
- `--no-owner` and `--no-nullable` strip `_Owned` or `_Nonnull`/`_Nullable` annotations before checking.
- `--exemplars` prints one lifted exemplar per inferred `HicNode` kind instead of running round-trip checking.
- `--color` forces ANSI colour output even when stdout is not a TTY.

Several modules under `src/Language/Hic/` also define a local `debugging :: Bool` flag (`False` by default) that enables `dtrace` and `dtraceM` logging.

To run `hic-check` against `c-toxcore` with the exact CI inputs and external-caller list, run:

```sh
bazel test //c-toxcore/testing:hic_test
```

We also have `./hs-hic/tools/run-hic-check.sh`, which runs `hic-check` in `OpenWorld` mode (without `--called-outside`) over `c-toxcore/toxcore/` and `toxencryptsave/defines.h`. It skips `toxav/` and `third_party/cmp/`, and saves logs longer than 200 lines to `hic-check.log` in the workspace root.

## Debugging the ordered type checker

The ordered checker runs 7 phases (`global-structural`, `array-usage`, `call-graph`, `structural-invariants`, `nullability`, `constraint-gen`, and `solving`). You can dump intermediate JSON by passing `--solver ordered` (or `--stop-after PHASE`) with `--dump-json $PWD/output`:

```sh
bazel run //hs-hic/tools:hic-check -- \
    --solver ordered \
    --stop-after nullability \
    --dump-json $PWD/output \
    $PWD/file.c
```

Use an absolute prefix (`$PWD/output`) under `bazel run`, otherwise `hic-check` writes to Bazel's execroot. `--dump-json` always writes all 7 `output-<phase>.json` files, putting `null` in the files for phases that did not run. If you omit `--stop-after` with the default `--solver refined`, only `global-structural` runs.

You can inspect the dumped JSON with `jq`:

```sh
# List generic hotspots:
jq '.garHotspots' output-global-structural.json

# Count mixed-access arrays:
jq '.aurFlavors | map(select(.[1] == "FlavorMixed")) | length' output-array-usage.json

# Find cyclic SCCs in the call graph:
jq '.cgrSccs | map(select(.tag == "Cyclic"))' output-call-graph.json

# View constraints for one function:
jq '.cgrConstraints["my_func"]' output-constraint-gen.json

# Check nullability facts:
jq '.nrFunctionFacts' output-nullability.json
jq '.nrStatementFacts' output-nullability.json
```

## Running and filtering tests

We expose six Bazel test targets:

```sh
bazel test //hs-hic:testsuite                  # All Hspec specs (Core, Inference, Refined, Standard, Ordered)
bazel test //hs-hic:test-typesystem-core       # TypeSystem.Core specs only
bazel test //hs-hic:test-typesystem-standard   # TypeSystem.Standard specs only
bazel test //hs-hic:test-typesystem-ordered    # TypeSystem.Ordered specs only
bazel test //hs-hic/tools:hic_check_cli_test   # CLI exit codes, banners, and flags
bazel test //c-toxcore/testing:hic_test        # Full toxcore + toxav check against hic_known.txt
```

`ProgramsSpec` checks each program in `test/programs`. A comment `// error: text` at the end of a line says what we must report there.

To run a single spec, pass `--match`:

```sh
bazel run //hs-hic:test-typesystem-ordered -- --match="some test description"
# Or via bazel test:
bazel test //hs-hic:test-typesystem-ordered --test_arg=--match="some test description"
```

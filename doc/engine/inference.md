# AST Lifting and Lowering

Hic lifts selected Cimple idioms into higher-level `HicNode` constructs (`src/Language/Hic/Ast.hs`) and lowers them back to Cimple (`src/Language/Hic/Inference.hs`).

## Engine (`Inference/Engine.hs`)

`inferProgramWith` wraps every Cimple node in `CimpleNode`, builds a `Context` (`Inference/Context.hs`, holding enums, unions, typedefs, and discovered tagged unions) from the Phase 1 `TypeSystem`, and runs a fixed 3-pass loop over four `Feature` passes:

1. `TaggedUnion` (`Inference/Passes/TaggedUnion.hs`)
2. `Scoped` (`Inference/Passes/Scoped.hs`)
3. `Raise` (`Inference/Passes/Raise.hs`)
4. `Iteration` (`Inference/Passes/Iteration.hs`)

Each pass runs `featureGather` (updating `Context`) followed by `featureInfer` (rewriting ASTs). After the 3 passes finish, `featureValidate` collects non-fatal diagnostics. Lifting never uses Phase 6 solved types from `Ordered`.

## `Iteration` pass (`Inference/Passes/Iteration.hs`)

`Iteration` lifts `for` loops into `ForEach`, `Find`, `IterationElement`, and `IterationIndex`. We do not have `Any`, `All`, or `IndexOf` constructs. The pass is purely syntactic, and `attemptTransform` ignores both `_ctx` and `_env`.

### Matching rules

- `matchInit` matches a `VarDeclStmt` with any initialiser (without checking the type or an initial value of `0`) or an `AssignExpr` `i = val`.
- `matchCond` matches any `BinaryExpr` `i <op> bound` (without checking the comparison operator or bound shape).
- `matchStep` matches `++i` (`UopIncr`) or `i += 1`.
- `identifyContainers` collects every `c[i]` indexing in the loop body and requires every unique container `c` to satisfy `isStable` (variables, `.` or `->` accesses, constant-indexed array accesses, and parentheses).
- `isAssigned` rejects `ForEach` lifting if the loop body assigns to or increments or decrements `i`. It does not check whether the bound expression is modified.
- `inferFind` matches a `ForStmt` or already-lifted `ForEach` inside a `CompoundStmt` when the loop body is a single `if (pred) then_` without `else`, and `pred` uses `i` to index a stable container. It does not check that `then_` contains `return` or `break`, and on a raw `ForStmt` it does not run `isAssigned`. If there is a statement immediately after the loop in the `CompoundStmt`, we attach it as `fOnMissing`.

### `HicNode` representation (`src/Language/Hic/Ast.hs`)

```haskell
| ForEach
    { feIterators  :: [lexeme]
    , feInit       :: a
    , feCond       :: a
    , feStep       :: a
    , feContainers :: [a]
    , feBody       :: a
    , feHasIndex   :: Bool
    }
| Find
    { fIterator  :: lexeme
    , fInit      :: a
    , fCond      :: a
    , fStep      :: a
    , fContainer :: a
    , fPredicate :: a
    , fOnFound   :: a
    , fOnMissing :: Maybe a
    }
| IterationElement
    { ieIterator  :: lexeme
    , ieContainer :: a
    }
| IterationIndex
    { iiIterator :: lexeme
    }
```

### Pretty-printed syntax (`src/Language/Hic/Pretty.hs`)

`Pretty.hs` renders lifted loops in four forms:

```text
for_each i in arr { ... }                      // single container, no index use
for_each (index, i) in enumerate(arr) { ... }  // single container, with index use
for_each index in (a, b) { ... }               // multiple containers
find i in arr where pred { ... } else { ... }  // search loop (else only when fOnMissing is Just)
```

### Example from `c-toxcore`

In `c-toxcore/toxcore/net_crypto.c` (`getcryptconnection_id`):

```c
for (uint32_t i = 0; i < c->crypto_connections_count; ++i) {
    if (!crypt_connection_id_is_valid(c, i)) {
        continue;
    }

    if (pk_equal(public_key, c->crypto_connections[i].peer_id_public_key)) {
        return i;
    }
}

return -1;
```

Because the body has two `if` statements (including the `continue` guard), `inferFind` does not match. Instead, `Iteration` lifts the loop to `ForEach` with `feHasIndex = True`:

```text
for_each (index, i) in enumerate(c->crypto_connections) {
  if (!crypt_connection_id_is_valid(c, index)) {
    continue;
  }

  if (pk_equal(public_key, i.peer_id_public_key)) {
    return index;
  }
}
```

### Validation diagnostics

`Iteration.validate` emits a non-fatal diagnostic when a `for` loop matches `matchInit`, `matchCond`, and `matchStep` and indexes with `i`, but either mutates `i` in the body or uses a non-stable container expression.

## Other lifting passes

- `TaggedUnion` (`Inference/Passes/TaggedUnion.hs`) discovers 2-field structs `[enum_tag, named_union]`. It lifts `switch` blocks on the tag field to `Match`, `obj->data.member` or `obj.data.member` accesses inside matching arms to `TaggedUnionMemberAccess`, single-ternary getter functions to `TaggedUnionGet`, single-return tag getter functions to `TaggedUnionGetTag`, and consecutive `tag = val; data.member = expr;` assignments to `TaggedUnionConstruct`. It emits non-fatal diagnostics for unguarded union accesses and uncoalesced writes.
- `Scoped` (`Inference/Passes/Scoped.hs`) lifts a `CompoundStmt` that starts with an initialised `VarDeclStmt` and ends with a `Label`. It emits no validation diagnostics (`featureValidate` returns `[]`).
- `Raise` (`Inference/Passes/Raise.hs`) lifts an assignment statement immediately before `return err;` when `err` is `1`, `-1`, `nullptr`, or `false`.

## Lowering, reversibility, and `c-toxcore` counts

`Language.Hic.Inference.lower` lowers each `HicNode` by dispatching to `featureLower` on each `Feature`. `hic-check` checks round-trip equality after stripping source locations (`C.removeSloc`) and flattening `C.Group` nodes (`C.elideGroups`), because `Scoped`, `Raise`, `TaggedUnionConstruct`, and `Find` lower to `C.Group`.

Two limits remain in lowering:

- `TaggedUnion.hs` doesn't lift a `switch` with `default:` before a `case:`, or with a `break` after a `return`, because lowering a `Match` wouldn't give the same code.
- `Ast.Transition` is unimplemented and makes `lowerHic` fail with `error`.

On the `//c-toxcore/testing:hic_test` input set (192 files, 99,903 raw lines), `hic-check` reports these lifted construct counts:

| Construct | Count |
| :--- | ---: |
| `IterationElement` | 476 |
| `Raise` | 199 |
| `ForEach` | 177 |
| `IterationIndex` | 160 |
| `TaggedUnionMemberAccess` | 160 |
| `Find` | 79 |
| `TaggedUnionConstruct` | 46 |
| `TaggedUnionGet` | 40 |
| `Match` | 4 |
| `TaggedUnion` | 3 |
| `TaggedUnionGetTag` | 1 |
| `Scoped` | 0 |

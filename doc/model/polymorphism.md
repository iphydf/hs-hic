# Polymorphism Across Hic Checkers

Hic lifts syntactic `void *` in declarations into polymorphic type variables so unrelated call sites and struct instances can use different concrete types without conflicting. We implement this differently in `Standard`/`Ordered` and in `Refined`.

## `Standard` (`--solver simple`) and `Ordered` (`--solver ordered`)

### Phase separation (`Core.TypeSystem.Phase`)

`Language.Hic.Core.TypeSystem` indexes template identifiers by `Phase = Global | Local`.

- `TemplateId 'Global` (`TIdName`, `TIdParam`, `TIdAnonymous`, `TIdRec`) is used in the global `TypeSystem` built during structural collection.
- `TemplateId 'Local` (`TIdInst`, `TIdPoly`, `TIdSolver`, `TIdAnonymous`, `TIdRec`) is used while generating and solving constraints for function bodies.

Each syntactic `void *` gets an integer-numbered `TIdAnonymous Int (Maybe Text)` so distinct `void *` parameters in the same signature stay separate. We strip source positions (`AlexPosn`) to `0 0 0`, so they are not part of template identity.

### Instantiation

When a generic function or type definition is used at a call site, a `foldFix` pass (`refreshTemplates` or `instantiate`) clones global `TIdParam` variables into fresh local `TIdInst` or `TIdSolver` variables for that call site. That keeps call site A from constraining call site B.

### Solving and generalisation

`Ordered` (`Ordered/Base.hs`) solves call-graph Strongly Connected Components (SCCs) bottom-up using eager unification (`Ordered/Unification.hs`). It runs 2 fixed passes for `Acyclic` SCCs and 3 fixed passes for `Cyclic` SCCs, and resolves cyclic bindings with `TypeSystem.Core.GraphSolver`. After solving an SCC, `captureSignature` converts remaining local variables (`TIdInst`, `TIdPoly`, `TIdSolver`) back to `TIdParam` via `convertBack`, canonicalises parameter numbers with `normalizeDescr`, and stores the updated `FuncDescr` in the `TypeSystem` for callers. Note that `captureSignature` converts all remaining local variables without checking a global environment `ftv`.

`Standard` (`Standard/Solver.hs`) solves all constraints globally in 4 fixed passes without SCC generalisation, delegating cyclic bindings to `Core.GraphSolver`.

### Nullability conventions

Functions satisfy `_Nonnull` pointer requirements. Arrays default to `_Nonnull` in `Ordered`, but not in `Standard`.

## `Refined` (`--solver refined`)

`Refined` does not use `Core.TypeSystem.Phase` or SCC generalisation. Instead, we build a flat `Word32`-indexed type graph across the whole program (`Refined/Inference.hs`, `Refined/Inference/Translator.hs`, `Refined/Inference/Lifter.hs`) and solve it in `Refined/Solver.hs`.

### Lifting `void *`

`Translator.hs` translates each `void *` to `Ptr (TargetOpaque (TIdParam ...))` (or `VVar` when nested or dereferenced). A function returning `void *` (e.g. `malloc`) returns a polymorphic `Ptr (TargetOpaque tid)`, not `SAny`. Each call site then instantiates its own parameter.

### Function signatures and call-site refresh

1. `ownSignature` gives each function definition a fresh set of `TIdParam` variables.
2. At every call site, `refreshSignature` replaces the parameter and return template variables of the callee with fresh `TIdSkolem` variables and emits one-way `CInherit` constraints (`psOneWay = True`) from the fresh call-site nodes to the signature nodes of the callee.
3. Because `CInherit` refines only the left (call-site) side, callers inherit constraints from the callee without merging arguments from two different callers into the signature of the callee.

### Struct instances and Skolems

Local struct declarations and constant-indexed array accesses (`arr[0]`, `arr[1]`) call `refreshInstance`, which allocates a fresh `TIdInstance` node per variable or constant slot.

Field lookup (`memberOf`) substitutes concrete struct arguments when they are known and turns unbound struct parameters into per-instance Skolems cached by `(inst, tid)` (`instanceSkolem`, producing `TIdSkolem inst inst (hash tid)`).

Struct-pointer fields get a dedicated cached `TIdInstance` (`pointerFieldInstance`), so `x->inner->cb` and `x->inner->userdata` share an inner instance while `y->inner` gets its own instance.

### Struct-pointer parameters and self-callback links

For struct-pointer parameters, `Translator.hs` builds an unparameterised `VNominal name []` and `memberOf` accesses fields with `viaPointer = True`, treating the pointee existentially by turning each struct parameter into a Skolem on that instance.

When code calls a callback field with another field of the same struct (`p->cb(p->userdata)`), `recordStructCalls` records `(structName, cbField, argIndex, dataField)` during collection. Once collection finishes, `applyStructCalls` replays that call constraint on every struct instance that accessed both fields.

Separately, `Refined.ObjectTypes` tracks client `void *` userdata across callback registrations and invocations across translation units.

### Limitations

`test/Language/Hic/Refined/InferenceSpec.hs` currently leaves global template isolation across functions and storing a pointer parameter directly into a `void *` struct field as `pendingWith`. Also, `Refined.Nullability` does not treat parameter arrays (`T arr[N]`) as implicitly `_Nonnull` unless annotated.

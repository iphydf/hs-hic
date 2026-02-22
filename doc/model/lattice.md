# Type Lattice and Transition Rules

Hic contains two independent lattice implementations. We use `Language.Hic.TypeSystem.Core` in `Standard` (`--solver simple`) and `Ordered` (`--solver ordered`), and `Language.Hic.Refined` in `--solver refined`.

Both work on graphs of canonical rigid nodes, but they have different node ADTs, qualifier models, ownership directions, and terminal sets.

## Part 1: `TypeSystem.Core`

The core lattice lives in `RigidNode.hs`, `Qualification.hs`, `TypeGraph.hs`, `Subtype.hs`, `Bounds.hs`, and `Lattice.hs` in `TypeSystem/Core`.

### Execution model

`Core.Lattice` (`join`, `meet`, `subtypeOf`) converts `TypeInfo` trees to `TypeGraph`s with `fromTypeInfo`. `subtypeOf` compares the graphs with `subtypeOfGraph`. `join` and `meet` find the bound with `boundGraph` and convert it back with `toTypeInfo`.

### Rigid node representation (`Core/RigidNode.hs`)

```haskell
data RigidNodeF tid a
    = RFunction a [a] Constness (Maybe (Lexeme tid))
    | RValue (ValueStructure tid a) Constness (Maybe (Lexeme tid))
    | RSpecial SpecialNode

data ValueStructure tid a
    = VBuiltin StdType
    | VPointer a Nullability Ownership
    | VTemplate (FullTemplateF tid a) Nullability Ownership
    | VTypeRef TypeRef (Lexeme tid) [a] Nullability Ownership
    | VArray (Maybe a) [a] Nullability Ownership
    | VSingleton StdType Integer
    | VExternal (Lexeme tid)
    | VIntLit (Lexeme tid)
    | VNameLit (Lexeme tid)
    | VEnumMem (Lexeme tid)
    | VVarArg

data SpecialNode = SUnconstrained | SConflict
```

Nullability and ownership live on `VPointer`, `VTemplate`, `VTypeRef`, and `VArray`. `Core` does not exclude `VArray` of functions or `VoidTy` at the Haskell type level, and it does not collapse `VPointer SConflict` to `SConflict`.

### Order (`Core/Subtype.hs`)

- Nullability is ordered `QNonnull' < QUnspecified < QNullable'`.
- Constness is ordered `QMutable' < QConst'`.
- Ownership is ordered `QNonOwned' < QOwned'`.
- A type with a size is below the same type without one.
- `SUnconstrained` is below every type and `SConflict` is above every type, except where a type has to stay the same.

`subtypeOfGraph` keeps a `Variance` for each part of the type. It starts as `Covariant`, where a subtype is enough. If the upper type points to something that isn't `const`, code can write through that pointer, so everything behind it has to stay the same (`Invariant`). A `const` further down doesn't change that. So `int32_t **` is below `const int32_t *const *`, but not below `const int32_t **`.

Function parameters are contravariant.

In an `Invariant` part, these still hold:

- `SUnconstrained` is below every type. In a function parameter (`InvariantParam`), every type is below `SConflict` instead.
- A singleton is below its builtin type.
- An array with dimensions is below the same array without them, so `int32_t (*)[3]` is below `int32_t (*)[]`.

An array is only below a pointer at a `Value` place in a `Covariant` part, because `int32_t (*)[3]` isn't an `int32_t **` or `int32_t * const *`.

### Join and meet (`Core/Bounds.hs`)

A join of two pointers can keep what they point to writable if it's the same on both sides. Otherwise it has to be `const`: the join of `int16_t **` and `int32_t **` is `const int32_t *const *`. We can't decide that on one level, because it depends on everything further down.

So `boundGraph` first collects all possible answers for each pair of nodes, best first. Then it removes answers with a part that has no answer, until nothing changes. The bound is made from the first answers that are left. `join` and `meet` use the same rules as `subtypeOf`.

### Template indices

Two templates with the same name join and meet their indices like other types. If only one of them has an index (`T` and `T[0]`), they join to `SConflict`.

### Checked properties

`test/Language/Hic/TypeSystem/Core/LatticeSpec.hs` checks these with QuickCheck:

- `join` and `meet` are idempotent, symmetric, associative, monotonic, and absorb each other.
- `join` is an upper bound and `meet` is a lower bound.
- `subtypeOf a b` holds exactly if `join a b` is `b`, and exactly if `meet a b` is `a`.

## Part 2: `Refined`

The refined lattice lives in `Refined/Types.hs`, `Refined/State.hs`, `Refined/Context.hs`, and `Refined/Transition.hs`.

### Kind-indexed GADT (`Refined/Types.hs`)

```haskell
data StructureKind = KObject | KReference | KFunction

data RigidNodeF (k :: StructureKind) tid a where
    RObject    :: ObjectStructure tid a -> Quals -> RigidNodeF 'KObject tid a
    RReference :: RefStructure tid a -> Nullability -> Ownership -> Quals -> RigidNodeF 'KReference tid a
    RFunction  :: [a] -> ReturnType a -> RigidNodeF 'KFunction tid a
    RTerminal  :: TerminalNode a -> RigidNodeF k tid a

data ObjectStructure tid a
    = VBuiltin StdType
    | VSingleton StdType Integer
    | VNominal (Lexeme tid) [a]
    | VEnum (Lexeme tid)
    | VVar tid (Maybe (Index tid))
    | VExistential [tid] a
    | VVariant (IntMap a)
    | VProperty a PropertyKind
    | VSizeExpr [(a, Integer)]

data RefStructure tid a
    = Arr a [a]
    | Ptr (PtrTarget tid a)

data PtrTarget tid a
    = TargetObject a
    | TargetFunction [a] (ReturnType a)
    | TargetOpaque tid

data ReturnType a = RetVal a | RetVoid

data TerminalNode a = SBottom | SAny | SConflict | STerminal a

data Quals = Quals { qConst :: Bool, qPhysical :: Bool }
```

The GADT ensures that `Nullability` and `Ownership` appear only on `RReference`, `Quals` appears only on `RObject` and `RReference`, and `TargetOpaque` appears only under `Ptr`. We store nodes homogeneously in `Map Word32 (AnyRigidNodeF TemplateId Word32)`, so child edges are untyped `Word32` IDs. That `Arr` elements and `TargetObject` pointees resolve to `RObject` is a runtime invariant rather than a Haskell type-level guarantee.

### Qualifiers, ownership, and array decay (`Refined/Transition.hs`)

In `Quals`, `qConst` joins with `||` and meets with `&&`, while `qPhysical` joins with `&&` and meets with `||`. Meeting a physically `const` object (`qPhysical = True`, e.g. string literals and `const` globals) with a mutable requirement (`qConst = False`) yields `SConflict`. Dropping non-physical `const` under `PMeet` is allowed.

Nullability is ordered `QNonnull' < QUnspecified < QNullable'` (Join = `max`, Meet = `min`).

Ownership uses Join = `min` (`QNonOwned'` wins) and Meet = `max` (`QOwned'` wins). That is the opposite of `Core.Subtype`.

`decayArray` converts `Arr e _` to `Ptr (TargetObject e)` whenever it is paired with `Ptr _`.

### Safety algebra (`SBottom`, `SAny`, `SConflict`)

`Refined.Transition` uses three lattice terminals, plus `STerminal ProductState` to defer a step after following an existing refinement.

- `SBottom` represents an uninhabited type or null pointer target (`NullPtrTy` under a reference collapses to `SBottom`). It is the identity for join and the zero for meet outside the witness set.
- `SAny` is the universal supertype. It is the absorber for join and the identity for meet on live nodes.
- `SConflict` is the absorbing error state for both join and meet.

The witness set (`isNonnull`) consists of `RReference _ QNonnull' _ _` and `RFunction _ _`. Meeting a `QNonnull'` pointer with `SBottom` or `NullPtrTy` produces `SConflict` (`isNonnullContradiction`), whereas a nullable or unspecified pointer to `NullPtrTy` collapses to `SBottom`. Note that the `Arr` branch of `stepReference` currently checks `resIsBot` before `resIsTop` and omits `isNonnullContradiction`.

Mismatched node categories (`stepMismatch`) and the `VBuiltin`/`VVar` catch-alls in `stepObject` yield `SAny` under `PJoin` and `SConflict` under `PMeet`. The final catch-all in `stepObject` yields `SConflict` under both polarities.

### Symbolic properties (`VProperty`) and size expressions (`VSizeExpr`)

`PropertyKind` defines `PSize`, `PAlign`, and `POffset Text`, though C inference (`Refined/Inference.hs`) only constructs `PSize` (from `sizeof(T)` and `hardenCall` on `"malloc"` and `"my_qsort"`).

`BopMul` builds `VSizeExpr [(pId, n)]` only when multiplying a constant integer literal (`VSingleton`) by a `VProperty`. Adding or subtracting an offset (e.g. `sizeof(T) + 16`) falls through to `mLhs <|> mRhs`, dropping `+ 16`. We check concrete byte-size bounds separately in `Refined.BufferSize`.

`stepObject` applies directional decay between symbolic properties and plain integers:

- `(VProperty _ _, VBuiltin bR)` (`bR /= NullPtrTy`) decays to `VBuiltin bR` under both `PJoin` and `PMeet`, so `sizeof(T)` can flow into an integer variable.
- `(VBuiltin bL, VProperty _ _)` decays to `VBuiltin bL` under `PJoin`, but conflicts (`SConflict`) under `PMeet`. That rejects an arbitrary integer variable where `sizeof(T)` is required.
- `(VSingleton bt v, VProperty _ _)` and `(VProperty _ _, VSingleton bt v)` accept integer literals under `PMeet` (returning `VSingleton bt v`) and widen to `VBuiltin bt` under `PJoin`.
- The same four rules apply to `VSizeExpr`.

### Existentials, nominals, and `ProductState`

Stepping two `VExistential` nodes or packing a concrete struct into an existential synchronises binders through `MappingContext` (a 128-bit bitfield holding up to 30 binder slots) and caps `psDepthL` and `psDepthR` at 30. `stepObject` has alpha-equivalence code for `TIdDeBruijn`, though C inference (`Lifter.hs` and `Translator.hs`) currently emits `TIdParam` binders instead.

For `VNominal`, structs with different names or differing non-empty parameter counts yield `SConflict`, while an unparameterised nominal (`VNominal name []`) matches any parameter list of the same nominal name. `stepObjectNominal` includes `PJoin` existential promotion (`findExistentialPromotion`), though C inference only emits `PMeet` constraints.

`ProductState` (`Refined/State.hs`) keys memoisation on `(psNodeL, psNodeR, psPolarity, psOneWay, psGamma, psDepthL, psDepthR, psParentVar)`, ignoring the diagnostic metadata in `psOrigin` and `psFile`.

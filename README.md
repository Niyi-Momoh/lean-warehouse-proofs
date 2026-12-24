# Warehouse Proofs

Lean 4 proofs about two programs: a safety checker for warehouse robots, and a resolver
that merges conflicting updates from several systems. The project uses core Lean only.

## Results

| Theorem | What it says |
|---|---|
| `Fleet.checkStep_iff` | The checker accepts one tick of movement exactly when it meets the specification |
| `Fleet.checkRun_safe` | An accepted run of any length never puts two robots in one cell |
| `Resolver.original_order_independent` | Arrival order does not matter, provided updates with equal keys are equal |
| `Resolver.repaired_order_independent` | With the value as a final tie-break, no such assumption is needed |
| `Resolver.repair_conservative` | The repair never changes a result the original key already decided |

## What the proof found

The models come from two Python projects,
[warehouse-fleet-sim](https://github.com/Niyi-Momoh/warehouse-fleet-sim) and
[Lec-Asset-Agent](https://github.com/Niyi-Momoh/Lec-Asset-Agent). The Python resolver was
designed to give the same answer in any arrival order. The proof would not go through
without assuming that equal keys mean equal updates.

That assumption can fail. Two updates with the same time, reliability, sequence number and
source, but different values, give a different result in each order. `Tests.lean` contains
the counterexample.

## The fleet specification

One tick is valid when, for every robot:

- it finishes on a free cell
- it moves at most one cell, by Manhattan distance
- it does not share its final cell with another robot
- it does not swap cells with another robot

The swap rule belongs to the step rather than the state. Two robots that swap are on
different cells before and after, so a check on states alone would miss it.

## Layout

| File | Contents |
|---|---|
| `WarehouseProofs/Fleet.lean` | Specification, executable checker and safety proofs |
| `WarehouseProofs/Resolver.lean` | General fold theorem, the original order and the repaired order |
| `WarehouseProofs/Tests.lean` | Concrete cases, checked during the build |
| `WarehouseProofs/Warmup.lean`, `Practice.lean` | Short induction and indexing examples |
| `Audit.lean` | Fails if a main theorem gains a new axiom or a `sorry` |

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```bash
lake build
lake env lean Audit.lean
```

The Lean version is fixed in `lean-toolchain`.

## Limitations

- The proofs cover these Lean models, not the Python code. The match between them was made by reading.
- Safety does not mean progress: a fleet that never moves is safe.
- Movement is one cell per tick, with no robot size, speed or timing error.
- Update values and sources are modelled as natural numbers.

Licensed under MIT.

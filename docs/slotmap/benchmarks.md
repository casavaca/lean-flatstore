# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in one line: an access is one borrowed array get and a load with no dictionary call
and no reference counting, and what the store costs over hand-written code is the *arithmetic* — an
address is a `Nat`, so computing one is a tagged multiply and add where hand-written code has a
shift and an add in registers.

## Variants

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store), `own-gen`
(the generated owning store, walked with the unchecked reads), `slotmap` and `own` (the same two
through the generic API), `direct` (the same traversal as `own` with the liveness checks, so that
the two differ only in the checks), `hand` (the same workload written by hand on word arrays, with
no store, no schema and no proofs), `hashmap` (`Std.HashMap` records with an id counter), `model`,
and `hot-slotmap`, `hot-hand`, `hot-hashmap`, `churn-slotmap` (batched free and reuse), `words`.
Run each variant in a separate process: one that runs after another in the same process reuses
memory the first one mapped and is measured faster than it is.

```
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
```

## Numbers (Lean v4.37.0-rc1)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`). The figures are **instructions**,
counted by `valgrind --tool=callgrind` as the inclusive cost of each phase's function, so they do
not depend on the machine's load or on where the code landed in the executable, and the same binary
gives the same counts anywhere. Time is not reported: it moves with the machine and the run.

```
valgrind --tool=callgrind ./.lake/build/bin/bench gen 1000000 1
callgrind_annotate --inclusive=yes callgrind.out.<pid> | grep -E 'build|bump|sum'
```

Only variants with the same loop shape can be compared phase by phase: `gen`, `own-gen`, `own` and
`direct` walk the edge list as a tail recursion, `slotmap` builds the list of neighbours first, and
`hand` uses nested `for` loops.

| ring, instructions | `gen` | `own-gen` | `slotmap` | `own` | `direct` | by hand | `Std.HashMap` |
|---|---|---|---|---|---|---|---|
| n = 10⁵, ×10⁶, total | 390 | 657 | 630 | 732 | 553 | **316** | 388 |
| build | 240 | 498 | 367 | 566 | 367 | 144 | 226 |
| bump | 95 | 105 | 140 | 107 | 114 | 74 | 80 |
| sum | 55 | 55 | 123 | 59 | 72 | 98 | 82 |
| n = 10⁶, ×10⁹, total | 3.84 | 6.49 | 6.24 | 7.23 | 5.47 | **3.12** | 3.72 |
| build | 2.34 | 4.89 | 3.60 | 5.57 | 3.60 | 1.41 | 2.10 |
| bump | 0.95 | 1.05 | 1.40 | 1.07 | 1.14 | 0.74 | 0.80 |
| sum | 0.55 | 0.55 | 1.23 | 0.59 | 0.72 | 0.97 | 0.82 |

`total` is the three phases; freeing the store and starting the process are not in it.

- **The generated store is level with `Std.HashMap` on the whole ring: 3.84 against 3.72·10⁹
  instructions at n = 10⁶.** `sum` takes 1.5× fewer (0.55 against 0.82), `build` 1.11× more (2.34
  against 2.10) and `bump` 1.19× more (0.95 against 0.80). The store writes a header and every
  field through `Nat` arithmetic where the hash map hashes an `id`, and it reads a neighbour by
  following a slot number where the hash map probes: that is the trade.
- **What the store still costs over hand-written code is the arithmetic: 1.23× the instructions**
  (3.84 against 3.12·10⁹ at n = 10⁶). An address is a `Nat`, so computing one is a tagged multiply
  and add with a small-integer check, where the hand-written version has a shift and an add in
  registers. What is left of the gap is in `build` (2.34 against 1.41) and `bump` (0.95 against
  0.74); `sum` takes fewer instructions than the hand-written loop, which has a different shape.
  Where that arithmetic is hottest — the header to compare and the slot address — it is already
  computed in a 64-bit word under one guard, with a theorem that the result equals the `Nat`
  formula. What remains is that `Mem` takes and returns `Nat`s, so every value crosses a
  small-integer test at the boundary; closing that means `Mem` taking `UInt64` addresses, which
  puts a capacity bound back into the memory.
- **What closed the rest was removing work, not making the arithmetic cheaper.** Three changes,
  together 29.7% of the instructions of `gen`: a kind's `new` writes its fields as a straight line
  at literal offsets instead of walking the schema's field list through a codec dictionary and a
  closure (−19.3%); a pointer whose fields are touched together checks liveness once, which takes
  the ring's header reads from 3.6 to 2.7 million per 10⁵ nodes (−8.4%); and `Mem.write` is
  `@[inline]`, so a write inside the array is a bounds compare and a store where it is made
  (−2.2%). The three are independent: separately they save 1.12, 0.49 and 0.13·10⁹ instructions,
  and together 1.73·10⁹, which is their sum.
- **The generated store and the generic one are the same store.** `gen` against `slotmap` is the
  difference between typed accessors and the generic API on two different loop shapes, not two
  implementations. The typed accessors are also where the straight-line `new` and the shared
  liveness check are generated, which is most of the distance between the two columns.
- **Ownership does not save instructions on this workload.** `own-gen` against `gen`: `sum` is
  level (0.55 against 0.55) and `bump` takes 1.05 against 0.95, so the checks ownership removes cost
  less than the bookkeeping it adds, while `build` takes 4.89 against 2.34 for the back-pointer and
  owner words. Ownership is worth it for what it proves — an own field of a live object holds a live
  object — not for speed.
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **128 MB** peak resident memory. The small kind's
  slot is 2 words rather than the widest kind's 17, which is 33 MB of slots for this schema against
  153 MB if every kind had one width.

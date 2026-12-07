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
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: time and peak memory
```

## Numbers (Ryzen 7 3700X, Lean v4.37.0-rc1, one core)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`). Each variant runs in its own
process, pinned to one core; the figure is the minimum of several runs, so memory is already
faulted in. Another process on the machine moves every number, so **compare within one batch
only** — and within one binary: a change that touches no variant's instructions still moves its
time by a few percent, because the functions land elsewhere in the executable (see the last bullet).

Only variants with the same loop shape can be compared phase by phase: `gen`, `own-gen`, `own` and
`direct` walk the edge list as a tail recursion, `slotmap` builds the list of neighbours first, and
`hand` uses nested `for` loops.

| ring, ms | `gen` | `own-gen` | `slotmap` | `own` | `direct` | by hand | `Std.HashMap` |
|---|---|---|---|---|---|---|---|
| n = 10⁵ total | 28.3 | 54.2 | 51.7 | 66.0 | 44.9 | **22.4** | 31.6 |
| build | 18.2 | 42.8 | 33.1 | 53.8 | 32.3 | 9.4 | 16.7 |
| bump | 6.7 | 7.8 | 9.6 | 7.6 | 8.1 | 5.0 | 5.2 |
| sum | 3.3 | 3.5 | 8.9 | 4.5 | 4.4 | 7.9 | 9.7 |
| n = 10⁶ total | 295 | 563 | 520 | 659 | 456 | **233** | 380 |
| build | 191 | 450 | 329 | 526 | 330 | 101 | 193 |
| bump | 68 | 76 | 97 | 85 | 78 | 50 | 54 |
| sum | 36 | 38 | 93 | 48 | 48 | 82 | 134 |

- **The generated store is now faster than `Std.HashMap` on the whole ring: 295 ms against 380 at
  n = 10⁶, and 28.3 against 31.6 at 10⁵.** `sum` is 3.7× faster (36 against 134), `build` is level
  (191 against 193) and `bump` is 1.27× slower (68 against 54). The store writes a header and every
  field through `Nat` arithmetic where the hash map hashes an `id`, and it reads a neighbour by
  following a slot number where the hash map probes: that is the trade. Part of the `build` margin
  is layout, not code — see the last bullet.
- **What the store still costs over hand-written code is the arithmetic: 1.19× the instructions,
  1.27× the time.** An address is a `Nat`, so computing one is a tagged multiply and add with a
  small-integer check, where the hand-written version has a shift and an add in registers. In
  instructions, which is load-independent, that is 4.08·10⁹ for `gen` against 3.42·10⁹ for `hand`
  at n = 10⁶; in time it is 295 against 233 ms, the larger factor because the store's instructions
  retire more slowly (3.11 against 3.29 per cycle): they are a dependent chain of tagged arithmetic
  and its branches, while `hand` has the shorter chain and *more* cache misses (3.3 against 3.0
  million), not fewer. What is left of the gap is in `build` (191 against 101) and `bump` (68
  against 50); `sum` is faster than the hand-written loop, which has a different shape.
  **A proved fast path inside ordinary Lean does not close the arithmetic**: computing the slot
  address and the header to compare in one 64-bit word, with a theorem that the branch equals the
  `Nat` formula, measured 9% *worse* (8.54·10⁹ against 7.83·10⁹ on the tree of the time), and 1.8%
  worse when kept only where the slow path is longest. The reason is visible in the generated C:
  `Nat → UInt64` is a call (`lean_uint64_of_nat`), `UInt64 → Nat` is another, and the guard that
  the pointer fits a word is a third, while the `lean_nat_*` operations they replace are cheap
  calls on tagged scalars — and since `Mem` takes `Nat` addresses, every fast path has to convert
  back at the boundary. Closing it means `Mem` taking `UInt64` addresses, which puts a capacity
  bound back into the memory.
- **What closed the rest was removing work, not making the arithmetic cheaper.** Three changes,
  together 29.7% of the instructions of `gen` and 41% of its `build`: a kind's `new` writes its
  fields as a straight line at literal offsets instead of walking the schema's field list through a
  codec dictionary and a closure (−19.3%); a pointer whose fields are touched together checks
  liveness once, which takes the ring's header reads from 3.6 to 2.7 million per 10⁵ nodes
  (−8.4%); and `Mem.write` is `@[inline]`, so a write inside the array is a bounds compare and a
  store where it is made (−2.2%). The three are independent: separately they save 1.12, 0.49 and
  0.13·10⁹ instructions, and together 1.73·10⁹, which is their sum.
- **The generated store and the generic one are the same store.** `gen` against `slotmap` is the
  difference between typed accessors and the generic API on two different loop shapes, not two
  implementations. The typed accessors are also where the straight-line `new` and the shared
  liveness check are generated, which is most of the distance between the two columns.
- **Ownership no longer buys time on this workload.** `own-gen` against `gen`: `sum` 38 against 36
  and `bump` 76 against 68, so the checks ownership removes now cost less than the bookkeeping it
  adds, while `build` pays 450 against 191 for the back-pointer and owner words. Ownership is worth
  it for what it proves — an own field of a live object holds a live object — not for speed.
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **150 MB** peak and a 29 ms read-write pass. The
  small kind's slot is 2 words rather than the widest kind's 17, which is 33 MB of slots for this
  schema against 153 MB if every kind had one width.
- **A few percent of every number is where the code landed in the executable.** These three changes
  grew the generated C by 14% and the object code by 12%, and that alone moves variants they do not
  touch: `Std.HashMap`'s `build` is 5% slower here than the same code compiled before them, and
  `hand`'s total swung 8% the other way between two of them, with the instruction count of both
  unchanged to seven digits. So a cross-binary comparison of one variant is worth a few percent at
  best, and the table above is one binary, one batch.

# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in one line: an access is one borrowed array get and a load with no dictionary call
and no reference counting; against `Std.HashMap` the store does the same work and misses the cache
half as often.

## Variants

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store), `own-gen`
(the generated owning store, walked with the unchecked reads), `slotmap` and `own` (the same two
through the generic API), `direct` (the same traversal as `own` with the liveness checks, so that
the two differ only in the checks), `hand` (the ceiling, below), `hashmap` (`Std.HashMap` records with an id counter), `model`,
and `hot-slotmap`, `hot-hand`, `hot-hashmap`, `churn-slotmap` (batched free and reuse), `words`.
Run each variant in a separate process: one that runs after another in the same process reuses
memory the first one mapped and is measured faster than it is.

`hand` is the same workload written directly on two `Array Nat`s with the store's slot layout and
header words, and it is a **ceiling, not an alternative**: its addresses are `UInt64` arithmetic in
registers, it reads a field with no liveness check, it never frees or reuses a slot, every kind
takes the widest kind's three words, and nothing about it is proved. No user would write it in
place of a store, since it cannot tell a freed object from a live one. It is here to say how much
work the store's memory layout needs at least, and where the store does more than that.

```
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
```

## Numbers (Lean v4.37.0-rc1)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`).

Two kinds of number, for two questions. **Instructions** say how much work the code does: counted
by `valgrind --tool=callgrind` as the inclusive cost of each phase's function, they do not depend on
the machine's load or on where the code landed in the executable, and the same binary gives the same
counts anywhere. **Time** says what that work costs on a real cache hierarchy, which instructions do
not see: a store whose data is contiguous runs the same instructions faster than one that chases
pointers. Time is one machine's, so it is given with the machine and how it was taken.

```
valgrind --tool=callgrind ./.lake/build/bin/bench gen 1000000 1
callgrind_annotate --inclusive=yes callgrind.out.<pid> | grep -E 'build|bump|sum'
```

Only variants with the same loop shape can be compared phase by phase: `gen`, `own-gen`, `own` and
`direct` walk the edge list as a tail recursion, `slotmap` builds the list of neighbours first, and
`hand` uses nested `for` loops.

### Instructions

| ring, instructions | `gen` | `own-gen` | `slotmap` | `own` | `direct` | ceiling | `Std.HashMap` |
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

### Time (Ryzen 7 3700X, one core)

Each variant in its own process pinned to one core, five runs per process, the variants interleaved
over three rounds; the figure is the minimum of the fifteen runs, so memory is already faulted in.
The three rounds' minima of a variant's total agree within 4%.

| ring, ms | `gen` | `own-gen` | `slotmap` | `own` | `direct` | ceiling | `Std.HashMap` |
|---|---|---|---|---|---|---|---|
| n = 10⁵ total | 27.7 | 53.0 | 50.4 | 63.4 | 44.3 | **21.9** | 31.7 |
| build | 17.8 | 42.0 | 32.2 | 51.1 | 32.0 | 9.3 | 16.6 |
| bump | 6.4 | 7.3 | 9.3 | 7.4 | 7.5 | 4.7 | 5.2 |
| sum | 3.3 | 3.5 | 8.5 | 4.5 | 4.4 | 7.7 | 9.5 |
| n = 10⁶ total | 281 | 541 | 515 | 638 | 449 | **227** | 399 |
| build | 178 | 428 | 330 | 515 | 324 | 100 | 202 |
| bump | 64 | 74 | 92 | 74 | 76 | 47 | 53 |
| sum | 36 | 37 | 89 | 48 | 47 | 79 | 141 |

Where the time goes that instructions do not show, from `perf stat` on one run of the whole process
at n = 10⁶:

| | `gen` | ceiling | `Std.HashMap` |
|---|---|---|---|
| instructions | 4.08·10⁹ | 3.42·10⁹ | 4.33·10⁹ |
| cycles | 1.28·10⁹ | 1.07·10⁹ | 1.76·10⁹ |
| instructions per cycle | 3.19 | 3.20 | 2.46 |
| L1 data-cache load misses | 14.7·10⁶ | 16.8·10⁶ | 32.8·10⁶ |
| data-TLB load misses | 0.14·10⁶ | 0.20·10⁶ | 0.34·10⁶ |

- **The store wins on time by missing the cache half as often.** On the whole ring at n = 10⁶ the
  generated store takes 281 ms against `Std.HashMap`'s 399, while their instructions are level.
  A slot map keeps an object's fields in consecutive words and finds a neighbour by a slot number,
  so it has half the L1 misses and 40% of the TLB misses of the hash map, and retires 3.19
  instructions per cycle against 2.46. `sum`, which is almost all reads, shows it most: 36 ms
  against 141. The ceiling, on the same kind of word arrays, has the store's
  instructions per cycle, so what separates the store from it is the instructions, not the cache.

### What the instructions show

- **The generated store is level with `Std.HashMap` on the whole ring in instructions: 3.84 against
  3.72·10⁹ at n = 10⁶.** `sum` takes 1.5× fewer (0.55 against 0.82), `build` 1.11× more (2.34
  against 2.10) and `bump` 1.19× more (0.95 against 0.80). The store writes a header and every
  field through `Nat` arithmetic where the hash map hashes an `id`, and it reads a neighbour by
  following a slot number where the hash map probes: that is the trade.
- **Over the ceiling the store does 1.23× the instructions** (3.84 against 3.12·10⁹ at n = 10⁶),
  in `build` (2.34 against 1.41) and `bump` (0.95 against 0.74); `sum` takes fewer than the
  ceiling's loop, which has a different shape. Part of it is work the ceiling leaves out — a
  liveness check per access, a free list, a slot width per kind — and part is the arithmetic: an
  address is a `Nat`, so computing one is a tagged multiply and add with a small-integer check,
  where the ceiling has a shift and an add in registers. Where that arithmetic is hottest — the header to compare and the slot address — it is already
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

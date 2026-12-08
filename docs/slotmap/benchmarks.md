# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in one line: an access is one borrowed array get and a load with no dictionary call
and no reference counting, so the store reads an object's fields 2.4× faster than records in an
`Array` and 3.8× faster than `Std.HashMap`, and pays for it when it allocates one.

## Variants

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store), `own-gen`
(the generated owning store, walked with the unchecked reads), `slotmap` and `own` (the same two
through the generic API), `direct` (the same traversal as `own` with the liveness checks, so that
the two differ only in the checks), `arrayidx` and `hand` (the two alternatives, below), `hashmap`
(`Std.HashMap` records with an id counter), `model`, and `hot-slotmap`, `hot-hand`, `hot-hashmap`,
`churn-slotmap` (batched free and reuse), `words`. Run each variant in a separate process: one that
runs after another in the same process reuses memory the first one mapped and is measured faster
than it is.

**`arrayidx` is what a Lean user writes before reaching for this library**: each object a record in
an `Array`, a `Nat` index for a pointer. It has no header, no generation and no free list, so it
cannot free an object and an index that outlives its object reads whatever is there now; nothing
about it is proved. It is the honest comparison — what the store's guarantees cost against the
thing they replace.

**`hand` is a ceiling, not an alternative**: the same workload written directly on two `Array Nat`s
with the store's slot layout and header words, its addresses `UInt64` arithmetic in registers, a
field read with no liveness check, no freeing or reuse of a slot, every kind as wide as the widest,
and nothing proved. No user would write it, since it cannot tell a freed object from a live one. It
says how much work the store's memory layout needs at least.

```
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
./scripts/check-reuse.sh             # that a write still reuses the table's cell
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
`arrayidx` and `hand` use nested `for` loops.

### Instructions

| ring, instructions | `gen` | `own-gen` | `slotmap` | `own` | `direct` | `arrayidx` | ceiling | `Std.HashMap` |
|---|---|---|---|---|---|---|---|---|
| n = 10⁵, ×10⁶, total | 321 | 482 | 571 | 604 | 493 | **187** | 290 | 365 |
| build | 190 | 354 | 324 | 462 | 324 | 64 | 118 | 203 |
| bump | 76 | 73 | 124 | 83 | 98 | 63 | 74 | 80 |
| sum | 55 | 55 | 123 | 59 | 72 | 60 | 98 | 82 |
| n = 10⁶, ×10⁹, total | 3.15 | 4.73 | 5.64 | 5.96 | 4.87 | **1.87** | 2.86 | 3.49 |
| build | 1.84 | 3.45 | 3.17 | 4.53 | 3.17 | 0.64 | 1.15 | 1.87 |
| bump | 0.76 | 0.73 | 1.24 | 0.83 | 0.98 | 0.63 | 0.74 | 0.80 |
| sum | 0.55 | 0.55 | 1.23 | 0.59 | 0.72 | 0.60 | 0.97 | 0.82 |

`total` is the three phases; freeing the store and starting the process are not in it. The whole
process, which is what `perf` counts, is 3.41·10⁹ for `gen` at n = 10⁶, the number
`scripts/check-reuse.sh` measures against its ceiling.

### Time (Ryzen 7 3700X, one core)

Each variant in its own process pinned to one core, five runs per process, the variants interleaved
over three rounds; the figure is the minimum of the fifteen runs, so memory is already faulted in.

| ring, ms | `gen` | `own-gen` | `slotmap` | `own` | `direct` | `arrayidx` | ceiling | `Std.HashMap` |
|---|---|---|---|---|---|---|---|---|
| n = 10⁵ total | 20.7 | 45.2 | 42.4 | 49.3 | 37.0 | **15.7** | 19.9 | 28.4 |
| build | 12.4 | 37.0 | 25.8 | 40.1 | 26.7 | 4.8 | 7.4 | 13.1 |
| bump | 4.7 | 4.7 | 7.7 | 5.0 | 6.0 | 4.5 | 5.0 | 5.5 |
| sum | 3.2 | 3.3 | 8.5 | 3.6 | 4.2 | 6.1 | 7.3 | 9.6 |
| n = 10⁶ total | 211 | 461 | 435 | 496 | 372 | **186** | 211 | 352 |
| build | 128 | 375 | 262 | 405 | 265 | 51 | 81 | 158 |
| bump | 48 | 48 | 79 | 51 | 60 | 48 | 51 | 57 |
| sum | 35 | 36 | 88 | 39 | 46 | 86 | 77 | 134 |

Where the time goes that instructions do not show, from `perf stat` on one run of the whole process
at n = 10⁶:

| | `gen` | `arrayidx` | ceiling | `Std.HashMap` |
|---|---|---|---|---|
| instructions | 3.39·10⁹ | 2.26·10⁹ | 3.16·10⁹ | 4.10·10⁹ |
| cycles | 1.01·10⁹ | 0.89·10⁹ | 0.96·10⁹ | 1.56·10⁹ |
| instructions per cycle | 3.34 | 2.53 | 3.30 | 2.62 |
| L1 data-cache load misses | 14.0·10⁶ | 26.1·10⁶ | 16.3·10⁶ | 32.3·10⁶ |

- **Reading is where the layout pays.** `sum` at n = 10⁶: 35 ms for the store, 86 for records in an
  `Array`, 134 for `Std.HashMap`. An object's fields are consecutive words at an address the store
  computes, so a read is a load; the other two follow a pointer to a heap object, and the hash map
  probes first. The store has 14.0·10⁶ L1 misses against 26.1 and 32.3, and retires 3.34
  instructions per cycle against 2.53 and 2.62.
- **Allocating is where it pays out.** `build`: 128 ms against `arrayidx`'s 51. An allocation writes
  a header word and takes a slot off a free list, which is what buys freeing and a dead handle
  staying dead; `arrayidx` pushes a record and can do neither.
- **Against `Std.HashMap` the store wins everywhere but `bump`**, and 352 ms against 211 overall.
  It also does 17% fewer instructions, so this is not only cache behaviour.
- **Against `arrayidx` the store costs 1.14× the time** (211 against 186) and 1.50× the
  instructions. That is the price of the guarantees, measured: freeing, a generation that makes a
  stale handle read as dead, size classes, and a theorem per operation.

### What the instructions show

- **Over the ceiling the store does 1.10× the instructions** (3.15 against 2.86·10⁹ of phase time
  at n = 10⁶), in `build` (1.84 against 1.15); `bump` is level and `sum` takes fewer than the
  ceiling's loop, whose `Array UInt64` of pointers boxes every element. Part of the `build` gap is
  work the ceiling leaves out — a liveness check per access, a free list, a slot width per kind —
  and part is the arithmetic: an address is a `Nat`, so computing one is a tagged multiply and add
  with a small-integer check, where the ceiling has a shift and an add in registers. Where that
  arithmetic is hottest — the header to compare and the slot address — it is already computed in a
  64-bit word under one guard, with a theorem that the result equals the `Nat` formula. What
  remains is that `Mem` takes and returns `Nat`s, so every value crosses a small-integer test at
  the boundary; closing that means `Mem` taking `UInt64` addresses, which puts a capacity bound
  back into the memory.
- **What closed the distance was removing work, not making the arithmetic cheaper.** Four changes,
  together 42% of the instructions of `gen`: a kind's `new` writes its fields as a straight line at
  literal offsets instead of walking the schema's field list through a codec dictionary and a
  closure (−19.3%); a pointer whose fields are touched together checks liveness once, which takes
  the ring's header reads from 3.6 to 2.7 million per 10⁵ nodes (−8.4%); `Mem.write` is
  `@[inline]`, so a write inside the array is a bounds compare and a store where it is made
  (−2.2%); and a write now reuses the table's cell instead of allocating a new one and freeing the
  old, which took 1.20·10⁶ of the 1.40·10⁶ table allocations of a ring out (−12.1%). The reuse is
  the one that no proof or test constrains — it depends on where the compiler puts a `reset` — so
  `scripts/check-reuse.sh` measures it.
- **The generated store and the generic one are the same store.** `gen` against `slotmap` is the
  difference between typed accessors and the generic API on two different loop shapes, not two
  implementations. The typed accessors are also where the straight-line `new` and the shared
  liveness check are generated, which is most of the distance between the two columns.
- **Ownership saves a little in the walk and costs in allocation.** `own-gen` against `gen`: `bump`
  takes 0.73 against 0.76·10⁹ instructions, because the next edge an edge owns needs no liveness
  check, and `sum` is level (0.55 against 0.55), while `build` takes 3.45 against 1.84 for the
  back-pointer and owner words. Ownership is worth it for what it proves — an own field of a live
  object holds a live object — more than for speed.
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **141–145 MB** peak resident memory over six runs,
  the spread being the allocator's. The small kind's slot is 2 words rather than the widest kind's
  17, which is 33 MB of slots for this schema against 153 MB if every kind had one width. The
  retired slot 0 of each class in use is 19 words of the total.

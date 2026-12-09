# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in one line: an access is one borrowed array get and a load with no dictionary call
and no reference counting, so reading an object's fields takes the time records in an `Array` take
while running 3.4× their instructions — the layout gives back in cycles what the wrappers cost in
work — and is 3.6× faster than `Std.HashMap`. The store pays for it when it allocates an object.

## Variants

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store), `own-gen`
(the generated owning store, walked with the unchecked reads), `slotmap` and `own` (the same two
through the generic API), `direct` (the generic store of `slotmap`, walked by the tail recursion
`own` uses and with the liveness checks), `arrayidx`, `arrayidx2` and `hand` (the alternatives, below),
`hashmap` (`Std.HashMap` records with an id counter), `model`, and `hot-slotmap`, `hot-hand`,
`hot-hashmap`, `churn-slotmap` (batched free and reuse), `words`. Run each variant in a separate
process: one that runs after another in the same process reuses memory the first one mapped
and is measured faster than it is.

**`arrayidx` is what a Lean user writes before reaching for this library**: each object a record in
an `Array`, a `Nat` index for a pointer. It has no header, no generation and no free list, so it
cannot free an object and an index that outlives its object reads whatever is there now; nothing
about it is proved. It is the honest comparison — what the store's guarantees cost against the
thing they replace.

**`arrayidx2` is that baseline with its reading loops in the shape `gen`'s have.**
`arrayidx`'s `bump` and `sum` walk the edge list with nested `for`s where the store walks it by
tail recursion, and the difference is not cosmetic: a `for` carries its state through `forIn`, a
generic position, so its `UInt64` accumulator and `Nat` cursor box once per step. That costs
`arrayidx` 0.71·10⁹ of its 1.87·10⁹ instructions at n = 10⁶ — 78% of its `sum` alone — on heap
traffic the workload never asked for, and it is the baseline's cost, not the store's. **Compare a
phase against `arrayidx2`, and the whole ring against `arrayidx`**, which is the code a user would
actually write.

**`hand` is a floor for `build` and for nothing else**: the same workload written directly on two
`Array Nat`s with the store's slot layout and header words, its addresses `UInt64` arithmetic in
registers, a field read with no liveness check, no freeing or reuse of a slot, every kind as wide
as the widest, and nothing proved. No user would write it, since it cannot tell a freed object from
a live one. Its `build` is a single `for` over a range, the shape `gen`'s `build` has, so there the
comparison holds and it is a floor: 1.15 against 1.72·10⁹ instructions at n = 10⁶. Its `bump` and
`sum` are nested `for`s and pay the same `forIn` boxing as `arrayidx` — `sum` takes 0.97·10⁹
instructions where `gen` takes 0.44 over the very same slot layout, so what those phases measure is
`hand`'s loop and not a floor for anything. Earlier revisions of this file headed this column
"ceiling"; for the reading phases that was wrong.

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

Only variants with the same loop shape can be compared phase by phase, and the reason is that the
shape itself costs: `gen`, `own-gen`, `own`, `direct` and `arrayidx2` walk the edge list as a tail
recursion, and `slotmap`, `arrayidx` and `hand` use nested
`for` loops, whose state goes through `forIn` and is boxed once per step. Against `arrayidx` or
`hand` a phase number flatters the store by that boxing; `arrayidx2` is `arrayidx` without it.

### Instructions

| ring, instructions | `gen` | `own-gen` | `slotmap` | `own` | `direct` | `arrayidx` | `arrayidx2` | `hand` | `Std.HashMap` |
|---|---|---|---|---|---|---|---|---|---|
| n = 10⁵, ×10⁶, total | 287 | 471 | 521 | 599 | 436 | 187 | **116** | 290 | 365 |
| build | 178 | 349 | 299 | 455 | 299 | 64 | 64 | 118 | 203 |
| bump | 65 | 70 | 110 | 88 | 79 | 63 | 39 | 74 | 80 |
| sum | 44 | 52 | 112 | 56 | 58 | 60 | 13 | 98 | 82 |
| n = 10⁶, ×10⁹, total | 2.81 | 4.62 | 5.15 | 5.90 | 4.30 | 1.87 | **1.16** | 2.86 | 3.49 |
| build | 1.72 | 3.41 | 2.93 | 4.46 | 2.93 | 0.64 | 0.64 | 1.15 | 1.87 |
| bump | 0.65 | 0.70 | 1.10 | 0.88 | 0.79 | 0.63 | 0.39 | 0.74 | 0.80 |
| sum | 0.44 | 0.52 | 1.12 | 0.56 | 0.58 | 0.60 | 0.13 | 0.97 | 0.82 |

`total` is the three phases; freeing the store and starting the process are not in it. The whole
process, which is what `perf` counts, is 3.05·10⁹ for `gen` at n = 10⁶, the number
`scripts/check-reuse.sh` measures against its ceiling.

### Time (Ryzen 7 3700X, one core)

Each variant in its own process pinned to one core, five runs per process, the variants interleaved
over three rounds; the figure is the minimum of the fifteen runs, so memory is already faulted in.

| ring, ms | `gen` | `own-gen` | `slotmap` | `own` | `direct` | `arrayidx` | `arrayidx2` | `hand` | `Std.HashMap` |
|---|---|---|---|---|---|---|---|---|---|
| n = 10⁵ total | 21.7 | 44.5 | 45.6 | 53.2 | 37.0 | 15.8 | **10.1** | 20.0 | 29.5 |
| build | 13.7 | 35.3 | 27.1 | 42.3 | 26.1 | 5.0 | 5.0 | 7.5 | 13.9 |
| bump | 4.4 | 5.2 | 8.7 | 6.6 | 5.8 | 4.7 | 2.6 | 4.8 | 5.7 |
| sum | 3.4 | 3.7 | 9.0 | 4.0 | 4.8 | 5.8 | 2.3 | 7.3 | 9.7 |
| n = 10⁶ total | 215 | 468 | 422 | 497 | 357 | 176 | **116** | 206 | 357 |
| build | 132 | 376 | 244 | 389 | 247 | 50 | 50 | 81 | 163 |
| bump | 45 | 52 | 84 | 66 | 58 | 43 | 29 | 48 | 57 |
| sum | 37 | 40 | 91 | 42 | 50 | 81 | 36 | 76 | 134 |

Where the time goes that instructions do not show, from `perf stat` on one run of the whole process
at n = 10⁶:

| | `gen` | `arrayidx` | `arrayidx2` | `hand` | `Std.HashMap` |
|---|---|---|---|---|---|
| instructions | 3.05·10⁹ | 2.26·10⁹ | 1.55·10⁹ | 3.16·10⁹ | 4.10·10⁹ |
| cycles | 1.04·10⁹ | 0.84·10⁹ | 0.58·10⁹ | 0.96·10⁹ | 1.58·10⁹ |
| instructions per cycle | 2.93 | 2.68 | 2.65 | 3.28 | 2.59 |
| L1 data-cache load misses | 18.3·10⁶ | 28.6·10⁶ | 19.2·10⁶ | 20.7·10⁶ | 37.0·10⁶ |

- **Reading is where the layout pays, and what it buys is cycles, not instructions.** `sum` at
  n = 10⁶: 37 ms for the store, 36 for records in an `Array` (`arrayidx2`), 134 for `Std.HashMap`.
  The two that tie did not do the same work — the store retired 0.44·10⁹ instructions in that time
  and the array of records 0.13·10⁹ — so in the same cycles on the same core the store retired 3.4×
  the instructions. An object's fields are consecutive words at an address the store computes, so a
  read is a load and the loads stream; the array of records follows a pointer per object to a
  separately allocated record and spends its cycles waiting, and the hash map probes first. That is
  the trade the design makes, measured: more instructions, fewer stalls, and in `sum` it comes out
  even.
- **Allocating is where it pays out.** `build` at n = 10⁶: 132 ms against `arrayidx`'s 50. An
  allocation writes a header word and takes a slot off a free list, which is what buys freeing and a
  dead handle staying dead; `arrayidx` pushes a record and can do neither.
- **Writing in place takes 1.55× an `Array`'s time, and it is the instructions.** `bump` at
  n = 10⁶: 45 ms for the store against `arrayidx2`'s 29, on 0.65 against 0.39·10⁹ instructions, so
  unlike `sum` the layout gives nothing back here. Per edge walked (2·10⁶ of them, callgrind): the
  store's loop is 290 instructions, of which 79 are five out-of-line bounds-checked reads — a
  header and two fields of the edge, a header and the label of the node — 26 are `clearTab` taking
  the table out of the vector, and 185 are inline: the guard, two liveness compares, the address
  arithmetic, decoding tagged words, the write, and putting the table back. The array's loop is
  176, of which 71 are allocating a new node record and freeing the old one, once per edge. It was
  52 ms before a write's address became a machine word, which took 3.9% of `bump`'s instructions
  and 13.5% of its time. (Against `arrayidx`, whose `for` boxes its state, it is 45 against 43.)
- **Against `Std.HashMap` the store wins every phase**, 215 ms against 357 overall. It also does
  19% fewer instructions, so this is not only cache behaviour.
- **Against records in an `Array` the store costs 1.22× the time** (215 against `arrayidx`'s 176)
  **and 1.50× the instructions**; against `arrayidx2`, the same baseline with the loop boxing taken
  out, 1.85× and 2.42×. That is the price of the guarantees, measured: freeing, a generation that
  makes a stale handle read as dead, size classes, and a theorem per operation. Quote the second
  pair when the question is what the library costs and the first when it is what a user would see,
  since `arrayidx` is the code they would write.

### What the instructions show

- **In `build`, the one phase where `hand` is a floor, the store does 1.50× its instructions**
  (1.72 against 1.15·10⁹ at n = 10⁶). Part of that is work `hand` leaves out — a liveness check per
  access, a free list, a slot width per kind — and part is the arithmetic: an address is a `Nat`, so
  computing one is a tagged multiply and add with a small-integer check, where `hand` has a shift
  and an add in registers. In the two reading phases the store now does fewer instructions than
  `hand`, not more (0.65 against 0.74 and 0.44 against 0.97), because `hand`'s loops box their
  state; those two comparisons say nothing about the layout.
- **The hot arithmetic is already in registers, and that did not need a capacity bound.** The
  header to compare, the slot address and the field address are computed in a 64-bit word under one
  guard, each with a theorem that the result equals the `Nat` formula, and the bounds compare inside
  a read is a machine-word compare as well, and so is the one inside a write. An earlier revision of
  this file predicted that closing these would mean `Mem` taking `UInt64` addresses and putting a
  capacity bound back into the memory. It did not: an access takes the word path when the raw
  pointer is the word it converts to and falls back on the `Nat` path when it is not, so no law
  gained a hypothesis and none changed its statement. What is still on the `Nat` side is the
  allocation path, on purpose: every write a new slot makes is past the end of its array, so it
  would take the fallback, and the fallback costs a `USize.toNat`, which boxes. A ring at n = 10⁶
  makes about eight million such writes. The word plane pays only for an access inside the array.
- **What closed the distance was removing work, not making the arithmetic cheaper.** Seven changes,
  each measured as a percentage of `gen` as that change found it, so they do not add up: a kind's
  `new` writes its fields as a straight line at literal offsets instead of walking the schema's
  field list through a codec dictionary and a closure (−19.3%); a pointer whose fields are touched
  together checks liveness once, which takes the ring's header reads from 3.6 to 2.7 million per
  10⁵ nodes (−8.4%); `Mem.write` is `@[inline]`, so a write inside the array is a bounds compare
  and a store where it is made (−2.2%); a write and an allocation reuse the table's cell instead of
  allocating a new one and freeing the old, which took 1.20·10⁶ of the 1.40·10⁶ table allocations
  of a ring out (−12.1% then; on today's code losing it again is +16.2%, 3.05 to 3.54·10⁹); taking a never-used slot reads no header, because the invariant already says that
  header is zero and so the generation is the literal `1` (−4.0%); and a read's bounds compare is a
  machine-word compare against `Array.usize` rather than a `Nat` comparison against `Array.size`
  (−6.0%, all of it in the two reading phases); and the same compare on the write side, where a
  pointer is guarded once and the slot address, the field addresses and the bounds compare inside
  each write are registers (−0.9%, and 13.5% of `bump`'s time). The reuse is the one that no proof
  or test constrains — it depends on where the compiler puts a `reset` — so
  `scripts/check-reuse.sh` measures it.
- **The generated store and the generic one are the same store.** `gen` against `slotmap` is the
  difference between typed accessors and the generic API on two different loop shapes, not two
  implementations. The typed accessors are also where the straight-line `new` and the shared
  liveness check are generated, which is most of the distance between the two columns.
- **Ownership no longer saves in the walk, and it never saved in allocation.** `own-gen` against
  `gen` at n = 10⁶: `bump` takes 0.70 against 0.65·10⁹ instructions and `sum` 0.52 against 0.44,
  both *worse*, while `build` takes 3.41 against 1.72 for the back-pointer and owner words. The
  walk used to be the one place ownership paid, by needing no liveness check for the next edge an
  edge owns. What reversed it is that the checked read is the one that moved into registers: `get`
  and `get2` compute the header and the field address in a 64-bit word under one guard, and the
  unchecked read `getA` is still on the `Nat` path, because putting it on the word path moved the
  join points the compiler needs for cell reuse and measured +5.9% on the whole process. Saving a
  compare now costs more than it saves. Ownership is worth it for what it proves — an own field of
  a live object holds a live object — and not for speed.
- **`own`'s `bump` costs more than `direct`'s, and the cause is not located.** Both walk the same
  tail recursion, `own` without the liveness checks, so its `bump` should be the cheaper of the
  pair; at n = 10⁶ it is 0.88 against `direct`'s 0.79·10⁹, and it grew by 6.7% when a write's
  address became a machine word while `direct`'s fell by 3.5%. All of the growth is allocator
  traffic: 86·10⁶ more instructions allocating and freeing against 32·10⁶ saved in the reads, so
  some record stopped being reused. It is not `OwnStore`'s own `⟨s, pars⟩`, which this file used to
  say: the generated C resets that before the guard and reuses it in both branches, and writing the
  constructor into each branch by hand changed no instruction. Moving the guard below the table's
  constructor removes the traffic and was measured worse for every other variant.
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **149–152 MB** peak resident memory over six runs,
  the spread being the allocator's. The small kind's slot is 2 words rather than the widest kind's
  17, which is 33 MB of slots for this schema against 153 MB if every kind had one width. The
  retired slot 0 of each class in use is 19 words of the total.

# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in short. Written the way a user of each library would write it, the ring at
n = 10⁶ costs FlatStore 122% to 130% of the cycles of records in an `Array`, over four rounds of
measurement, and 67% to 71% of the cycles of `Std.HashMap`. An access is one borrowed array get
and a load, with no dictionary call and no reference counting, so FlatStore executes more
instructions than the array and finishes more of them per cycle. It pays when it allocates an
object, and a schema with an own field pays again when it hangs the object on an owned list: that
schema takes 86% of `Std.HashMap`'s cycles in the latest round.

## The published rows

[`README.md`](README.md#performance) publishes five rows. Each is one variant of `bench`, chosen
because it is the code a user of that library would write; everything else in this file is a
probe, a variant that differs from one of these rows along one axis and is here to say what that
axis costs.

| n = 10⁶, whole ring | variant | cycles, `arrayidx` = 100% | ms | cycles ×10⁹ | instructions ×10⁹ | IPC |
|---|---|---|---|---|---|---|
| `Array` + index, loops optimized by hand | `arrayidx2` | 70% | 155.9 | 0.654 | 1.549 | 2.37 |
| `Array` + index, `for` loops | `arrayidx` | 100% | 223.8 | 0.938 | 2.257 | 2.41 |
| FlatStore | `gen-proof` | 127% | 283.5 | 1.187 | 3.352 | 2.82 |
| FlatStore, schema with an own field | `own-gen` | 153% | 341.7 | 1.432 | 3.765 | 2.63 |
| `Std.HashMap`, `for` loops | `hashmap` | 178% | 397.5 | 1.666 | 4.098 | 2.46 |

The rows are in order of cost, cheapest first.

IPC is instructions per cycle, the instructions column over the cycles column: how much of the work a core
finishes per tick of its clock. `scripts/bench-cycles.sh --rounds 40`, which runs n = 125000,
10⁶ and 2·10⁶; the median of 40 processes per row, whole process, kernel cycles included; ms is
`task-clock` from the same runs, and the core ran at 4.2 GHz. No row showed a slow layout cluster
in this round at any `n` (see the note on bimodality).

**How far to trust a percentage: the FlatStore row's, to within about eight points.** Four rounds
were taken on one day, each of 40 processes per variant, and the table above is the fourth. The
plain store's code did not change between them — `gen-proof` executed 3.352·10⁹ instructions in
each, and `gen` 3.049·10⁹ — and neither did `arrayidx` or `hashmap`. Cycles at n = 10⁶, ×10⁹:

| round | `arrayidx` | `gen-proof` | `gen-proof`, of `arrayidx` | `gen` | `hashmap` |
|---|---|---|---|---|---|
| first | 0.948 | 1.153 | 122% | 1.094 | 1.670 |
| second | 0.906 | 1.134 | 125% | 1.079 | 1.686 |
| third | 0.922 | 1.195 | 130% | 1.142 | 1.708 |
| fourth, the table above | 0.938 | 1.187 | 127% | 1.101 | 1.666 |

A row moves by up to about 6% from one round to the next, and the rows do not move together:
from the second round to the third `arrayidx` rose 1.7% and `hashmap` 1.3%, and `gen-proof` and
`gen` rose 5.4% and 5.9%; from the third to the fourth `arrayidx` rose 1.7% again, `hashmap` fell
2.5%, `gen-proof` fell 0.7% and `gen` 3.6%. So the published FlatStore row is 122% to 130% of the
`Array` `for` row, and 67% to 71% of the hash map's. Within a round the variants are interleaved
run for run, so a ratio inside one round does not carry the drift of the machine; what it does
carry is the binary.
The benchmark was linked again between the rounds, because other code in it changed, and where
the linker puts the store's code is known to move its cycles with its instructions fixed (the
note on bimodality below). That this is what moved `gen-proof` and `gen` across these four rounds
has not been checked on its own: no round was repeated on an unchanged binary.

A ratio is given as the share of the other's cycles, in both directions, so that neither reading
has to be worked out from the other. These are the fourth round's; for the first two rows the
range over the four rounds is beside it:

| cycles | takes of the other's | the other takes of its |
|---|---|---|
| FlatStore, of `Array` `for` | 127% (122% to 130%) | 79% (77% to 82%) |
| FlatStore, of `Std.HashMap` | 71% (67% to 71%) | 140% (140% to 149%) |
| FlatStore with an own field, of `Std.HashMap` | 86% | 116% |
| FlatStore with an own field, of `Array` `for` | 153% | 65% |
| FlatStore with an own field, of FlatStore | 121% | 83% |
| `Array` by hand, of `Array` `for` | 70% | 143% |

The own-field rows have no range because that row's code changed in every round.

And over `n`, the first column of that table at each size, in the fourth round:

| cycles, takes of the other's | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| FlatStore, of `Array` `for` | 120% | 127% | 127% |
| FlatStore, of `Std.HashMap` | 91% | 71% | 69% |
| FlatStore with an own field, of `Array` `for` | 137% | 153% | 154% |
| FlatStore with an own field, of `Std.HashMap` | 104% | 86% | 84% |

Against the hash map both FlatStore rows get relatively cheaper as `n` grows: the hash map takes
132% of the `Array` `for` code's cycles at n = 125000 and 184% at 2·10⁶. Against the `Array`,
both are level between 10⁶ and 2·10⁶.

**Why these variants.** A user of `Array` or of `Std.HashMap` walks a list with a `for` and a
cursor, so `arrayidx` and `hashmap` are written that way. Some users of `Array` then rewrite a hot
loop as a tail recursion, which is `arrayidx2`, and both are common enough to publish. A user of
FlatStore walks a list with the generated `walkNext` and `foldNext`, which is what the README
teaches, so `gen-proof` is written that way; and a user of an owning schema walks an owned list by
the recursion the README teaches for it and builds one with the generated `pushFirstEdge`, which
is `own-gen`. `gen`, the variant earlier revisions
of this file published, walks its lists by a hand-written tail recursion. Holding it against
`arrayidx` and `hashmap` compared a loop someone had optimized with two nobody had, and every
ratio that did so has been removed.

**Writing a reading loop as a tail recursion takes the `for`'s cost out, for any of them.** A `for`
keeps what its body mutates in one value; with a cursor beside an accumulator that value is a
pair, allocated once per step. For the `Array` it is the distance between its two rows, 0.938 to
0.654·10⁹ cycles. FlatStore's generated walks keep the cursor out of the `for`'s state, which is
why its row needs no second one: `gen`, with the walks replaced by a hand-written tail recursion,
takes 93% of `gen-proof`'s cycles in this round and 95% or 96% in the three before.

**What the own-field row pays for is hanging an object on an owned list.** Its walk tests nothing
on the way down the list, and its allocation is one pass, as the plain store's is:
`OwnStore.allocW` in `FlatStore/MemPrim/Own.lean` hands the plain allocation a run of writes that
writes the data fields and then empties the own fields (`clearOwnsAt`), and does not touch the
back-pointer memory, because the third part of the invariant, `OWf.dead`, says the back-pointer of
a slot not in use is `0`. `OwnStore.alloc`, the definition the laws are proved about, is three
passes — allocate, take the table out again to empty the own fields, write the back-pointer — and
`allocW_eq` says the two leave the same store when the invariant holds.

The emptying is a straight line too, in a generated store. `clearOwnsAt` is a recursion over the
kind's list of own fields, on `Nat` addresses, and it cost 56 instructions an allocation. For a
kind of a schema `slot_schema` writes the same writes out at literal offsets and hands them to
`allocCW`, which is `allocW` with the emptying passed in beside the writer; `ClearsOwns k cl` says
what is passed in is `clearOwnsAt` over the kind's own fields, and the macro proves it by `rfl`.
`allocIntoCW`, `allocOwningCW` and `pushOwnCW` are the other three entries a generated operation
uses. An allocation's emptying is 10 instructions that way. A store written by hand, `alloc` and
`free` still call `clearOwnsAt`, which is specialized on its list now (`@[specialize os]`), 16
instructions an allocation cheaper than it was.

The push is one pass as well. `genPushEdge`, the plain store's, reads the head of the list,
allocates the edge holding it and writes the new head: one allocation and one field write.
`ownGenPush` is the generated `OwnGraph.node.pushFirstEdge`, which is `OwnMap.pushOwnW` with the
emptying passed in (`pushOwnCW`): it reads
the head, allocates the edge with a run of writes that ends by putting the old head in the edge's
`next` (`allocLinkW`), points the old head's back-pointer at that field, and `put`s the edge in the
node's field. `pushOwnW_eq` says it equals an allocation, a `take` and a `put` or two, which is
the push written out. `own-gen3` is the same benchmark with the push written as the three calls a
user had before, `takeFirstEdge`, `newIntoFirstEdge` and `putNext`, each of which takes a table or
a back-pointer memory out of its vector and puts it back; `own-gen` takes 91% of `own-gen3`'s
cycles, 1.432 against 1.579·10⁹, and `own-gen3` 110% of `own-gen`'s.

What the five changes took off `own-gen`, in instructions over the whole process at n = 10⁶,
which do not move between rounds: 4.884·10⁹ with the three-pass allocation, 4.364 with the
one-pass allocation, 4.152 with the own-word and back-pointer addresses computed in machine words
under the guard the plain store's field addresses have, 3.987 with the push, 3.915 with the
store's cell reused across a push (below), 3.765 with the emptying in a straight line. The step
to machine words does not show in cycles: over five runs of `build` alone it measured 1.8% fewer,
with the ranges overlapping. The table's round was taken at 3.765·10⁹.

What is left between `own-gen` and `gen-proof` is 413 instructions per node over the whole
process, 3.765 against 3.352·10⁹. All of it is in `build`, and more than all of it: `build` alone
is 587 a node apart (`b-own-gen` against `b-gen`, 2371 against 1784), and `own-gen`'s `bump` and
`sum` execute 11% and 14% fewer instructions than `gen-proof`'s (callgrind, n = 2·10⁵). The 587
are 15 in allocating the nodes, 290 in the first push onto a node's list and 282 in the second.
What a push is made of, from callgrind on a `build` with one push per node, so that every push
finds its list empty (`b-own-gen-1e` against `b-gen-1e`, n = 2·10⁵); the second push has not been
taken apart this way:

- **The push's own inline code, 153 instructions a push more than the plain store's**, 569
  against 416. It is the largest part, it is not a call to anything, and what in it is the extra
  has not been taken apart.
- **`OwnStore` is a record of two fields**, the plain store and the back-pointer memories, and a
  push allocates one and frees one where the plain store's push allocates nothing: 17
  instructions in the allocator and 61 in the release, about 78 a push. The record is built by
  the back-pointer write at the end of a `put` (`modifyPar`). The plain store has one field,
  which the compiler erases, so there is nothing to build. Keeping the back-pointer in the
  object's own slot would make the owning store one field as well.
- **One write more on the growth path**, 20 instructions a push: five calls of `Mem.putGrow`
  against four, the fifth being the new edge's back-pointer. This part is the mechanism and not
  the implementation: the back-pointer is what lets `free` refuse an object something owns.

The out-of-line reads net out at 4 instructions fewer, one `Mem.readAt` and one `Mem.read`
against the plain store's two `Mem.read`s, and `clearTab` is called twice on both sides.

Two things that were in this list and are not now:

- **The emptying of own fields**, 56 instructions an allocation, three allocations a node, is 10
  an allocation (above).
- **A push onto an empty list made a heap allocation the three steps did not.** When the push first
  became one pass it made a heap allocation the three steps did not, about 122 instructions a
  push: `b-own-gen-1e`, a `build` with one push per node, went from 1.595 to 1.717·10⁹
  instructions. The object was the `OwnStore` record itself. With the `put` written inside the
  two arms of the test for an empty list, the compiler lifted the record's constructor above the
  point where the old record dies and could not reuse its cell; the three steps kept the
  constructor below it. The `put` now comes before the test, the cell is reused, and
  `b-own-gen-1e` went to 1.629·10⁹ with that, 34 instructions a push above the three steps, all
  of them inline: allocations, frees, writes and table round trips were equal on the two sides in
  callgrind. In time the one-pass `build` was already the cheaper on an empty list, about 115 ms
  against 122.

`slot_schema` makes the store an `OwnMap` when any kind of the schema has an own field (`hasOwn`
in `FlatStore/Schema/Syntax.lean`); a kind with no own field of its own then allocates through
`allocCW` with nothing to empty. What ownership buys is `put` and `take`, and a `free` that
cannot leave an own field holding a dead object.

## Variants

`bench VARIANT N REPS` runs one variant in its own process. The published ones are above. The
probes, each with the axis along which it leaves a published row:

- **`gen`** is `gen-proof` with `bump` and `sum` walked by a hand-written tail recursion and read
  through `get2` and `modifyLabel`: the loops as someone optimizing them would leave them.
- **`gen-proofmod`** is `gen-proof` with `modifyLabel` for the write in place of `label` and
  `setLabel`: one liveness test fewer per edge.
- **`gen-for`** is `gen-proof` without the generated walks: a nested `for` with a cursor the user
  keeps and the checked getter for every field, which is how `arrayidx` and `hashmap` are written
  and how FlatStore had to be before the walks existed. `gen-for2` is `gen-for` with `get2` and
  `modifyLabel`.
- **`gen-fold`** is `gen-proof` with the proof the walk hands over ignored, so `dst` is read with
  its own liveness test. `gen-iter` is `gen-fold` with the write walked by `walkNextM` in `StateM`,
  and `gen-itermod` is `gen-iter` with `modifyLabel`.
- **`hand`** takes the library away and keeps its slot layout: the workload written directly on
  two `Array Nat`s, with no liveness test, no free list and nothing proved; its loops are nested
  `for`s with a cursor. More below.
- **`slotmap`** is `gen-for` through the generic API (`s.get p NodeF.label`) instead of the
  generated accessors, allocation included.
- **`direct`** is `slotmap` with its nested `for`s replaced by a tail recursion: the generic API,
  the liveness tests, the loop shape `own` has.
- **`own-gen3`** is `own-gen` with the push written as the three steps it equals,
  `takeFirstEdge`, `newIntoFirstEdge` and `putNext`: what the one-pass push is worth.
- **`own`** is `own-gen` through the generic API, with the three-step push. Its allocation is the
  same one pass, with the emptying of own fields by `clearOwnsAt` and not in a straight line.
- **`b-gen`, `b-own-gen`, `b-own-gen3`** run `build` alone and report a checksum of 0, for pricing
  a push by difference. With `-1e` (`b-gen-1e`, `b-own-gen-1e`, `b-own-gen3-1e`) one edge is hung
  per node, so every push finds the list empty; with `-0e` (`b-gen-0e`, `b-own-gen-0e`) only the
  nodes are allocated.

And `model`, `hot-slotmap`, `hot-hand`, `hot-hashmap`, `churn-slotmap` (batched free and reuse),
`words`. `build` is one function for every `gen` variant, so they differ in `bump` and `sum` only.
Run each variant in a separate process: one that runs after another in the same process reuses
memory the first one mapped and is measured faster than it is.

**`arrayidx` is what a Lean user writes before reaching for this library**: each object a record in
an `Array`, a `Nat` index for a pointer. It has no header, no generation and no free list, so it
cannot free an object and an index that outlives its object reads whatever is there now; nothing
about it is proved. It is the comparison that says what the store's guarantees cost against
the thing they replace.

**`arrayidx2` is that baseline with its reading loops in the shape `gen`'s have.**
`arrayidx`'s `bump` and `sum` walk the edge list with nested `for`s where `gen` walks it by
tail recursion, and the difference is not cosmetic: a `for` carries its state through `forIn`, a
generic position, so its `UInt64` accumulator and `Nat` cursor box once per step. That costs
`arrayidx` 0.71·10⁹ of its 1.87·10⁹ instructions at n = 10⁶ — 78% of its `sum` alone — on heap
traffic the workload never asked for. **Compare a variant against the baseline written the way it
is**: `gen` against `arrayidx2`, `gen-for` against `arrayidx`. `gen-proof` against `arrayidx` is the
published comparison, each side as its user writes it.

**`hand` is a floor for `build` and for nothing else**: the same workload written directly on two
`Array Nat`s with the store's slot layout and header words, its addresses `UInt64` arithmetic in
registers, a field read with no liveness check, no freeing or reuse of a slot, every kind as wide
as the widest, and nothing proved. No user would write it, since it cannot tell a freed object from
a live one. Its `build` is a single `for` over a range, the shape `gen`'s `build` has, so there the
comparison holds and it is a floor: 1.15 against 1.72·10⁹ instructions at n = 10⁶. Its `bump` and
`sum` are nested `for`s and pay the same `forIn` boxing as `arrayidx` — `sum` takes 0.97·10⁹
instructions where `gen`, by tail recursion, takes 0.44 over the very same slot layout, so what
those phases measure is `hand`'s loop and not a floor for anything. Earlier revisions of this file headed this column
"ceiling"; for the reading phases that was wrong.

```
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
./scripts/check-reuse.sh             # that a write still reuses the table's cell
./scripts/bench-cycles.sh            # cycles and instructions, 40 rounds, layout clusters split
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
recursion, and `slotmap`, `arrayidx`, `hashmap` and `hand` use nested `for` loops with a cursor,
whose state goes through `forIn` and is allocated once per step. Against `arrayidx`, `hashmap` or
`hand` a phase number of `gen`'s flatters the store by that allocation. The two tables of phases
below were taken before the generated walks existed, so they have no column for `gen-proof`, the
published FlatStore row; its `build` is `gen`'s, and its `bump` and `sum` are not measured per
phase yet.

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

The `own-gen` and `own` columns were taken before the owning allocation became one pass, before
the owning store's addresses became machine words, before the one-pass push and before the
emptying of own fields became a straight line, and their `build` and `total` rows are too high by
what those saved: over the whole process `own-gen` went from 4.884 to 3.765·10⁹ instructions at
n = 10⁶ and `own`, which does not use the push or the generated emptying, from 6.159 to 5.384.
Their `bump` and `sum` rows stand: none of those changed a walk.

`total` is the three phases; freeing the store and starting the process are not in it. The whole
process, which is what `perf` counts, is 3.05·10⁹ for `gen` at n = 10⁶, the number
`scripts/check-reuse.sh` measures against its ceiling.

### Cycles and instructions (Ryzen 7 3700X, one core)

`scripts/bench-cycles.sh`, 40 rounds, each variant in its own process pinned to one core with one
repetition, the order inside a round shuffled, counted with `perf stat` over
`instructions:u,cycles:u,cycles:k,stalled-cycles-frontend:u`, a DRAM-refill event and `task-clock`.
Kernel cycles are in the figure: zeroing transparent huge pages costs about 40 cycles per object.
The figure is the **median of the fast layout cluster** — see the note on bimodality below for what
that means and why it is not a minimum.

The script wants free memory before it starts and makes some when there is little. With nearly all
of memory in the page cache, every page fault reclaims some first, and kernel cycles go from a
steady 0.06·10⁹ per run to anything between 0.1 and 0.8·10⁹, which is larger than most of the
differences in this file. So below 6 GB free it allocates 10 GB, touches it and lets it go, which
makes the kernel reclaim the cache and needs no root.

Whole process, which is what `perf` counts, so each row carries about 108·10⁶ cycles and 178·10⁶
instructions of Lean's module initialization; `bench bogus 1 1` is 178·10⁶ instructions on its own.
That floor is why a ratio here is smaller than the work alone would give, and why it moves with `n`.

**The round the published rows are from**, with the four probes that ran in it. The last column
is the variant's cycles as a share of `gen-proof`'s, the published FlatStore row:

| n = 10⁶ | ms | cycles 10⁹ | instr 10⁹ | IPC | cycles, of `gen-proof` |
|---|---|---|---|---|---|
| `gen-proof` | 283.5 | 1.187 | 3.352 | 2.82 | 100% |
| `gen` | 263.2 | 1.101 | 3.049 | 2.77 | 93% |
| `gen-proofmod` | 273.9 | 1.146 | 3.286 | 2.87 | 97% |
| `gen-for` | 364.7 | 1.529 | 4.144 | 2.71 | 129% |
| `own-gen` | 341.7 | 1.432 | 3.765 | 2.63 | 121% |
| `own-gen3` | 376.4 | 1.579 | 4.014 | 2.54 | 133% |
| `arrayidx` | 223.8 | 0.938 | 2.257 | 2.41 | 79% |
| `arrayidx2` | 155.9 | 0.654 | 1.549 | 2.37 | 55% |
| `Std.HashMap` | 397.5 | 1.666 | 4.098 | 2.46 | 140% |

- **Without the generated walks the store takes between a quarter and a third more cycles.**
  `gen-for` is the same store walked with a cursor the user keeps, and it takes 129% of
  `gen-proof`'s cycles (129% in the round before and 132% in the one before that) and 124% of its
  instructions. Two things differ:
  the pair a `for` allocates per step when a cursor sits beside the accumulator, and a liveness
  test per edge that the walk's proof makes unnecessary.
- **Hand-optimizing the loops is worth another 4% to 7%.** `gen` takes 93% of `gen-proof`'s cycles
  (95%, 95% and 96% in the three rounds before) on 91% of its instructions.
- **`modifyLabel` saves instructions, and whether it saves cycles is not settled.** `gen-proofmod`
  executes 98% of `gen-proof`'s instructions. Of `gen-proof`'s cycles it took 102% in the first
  round (1.174 against 1.153), 97% in the second (1.100 against 1.134), 96% in the third (1.151
  against 1.195) and 97% in this one (1.146 against 1.187). A row moves by more than that between
  rounds, so the two are reported as level.
- **The one-pass push takes 91% of the three steps' cycles**, `own-gen` against `own-gen3`, on 94%
  of their instructions.
- **Same loops, `gen` against `arrayidx2`**: both walk by tail recursion, and `gen` takes 168% of
  the array's cycles on 197% of its instructions, at IPC 2.77 against 2.37. In the two rounds
  before it took 166% and 172%, on the same instructions.

**An earlier round**, the one before the generated walks, has the four probes that were not run
again. Its `arrayidx` was 0.932·10⁹ cycles, its `Std.HashMap` 1.688 and its `gen` 1.103, against
0.938, 1.666 and 1.101 above, so the two rounds agree to within 2% on those; the rounds in
between were up to 4% away from it, so read a figure from one round against a figure from another
with that in mind. Its `own-gen` was 2.190 against 1.432 above, and that is not variation: the
owning allocation, the owning store's addresses, the push and the emptying of own fields all
changed in between. `own` below was taken before those changes too. It executes 5.384·10⁹
instructions on today's code, where the table has 6.159; its cycles have not been measured again.

| n = 10⁶, earlier round | cycles 10⁹ | instr 10⁹ | IPC | what it leaves out or adds |
|---|---|---|---|---|
| `hand` | 1.078 | 3.161 | 2.93 | the library; keeps the slot layout; `for` with a cursor |
| `direct` | 1.777 | 4.543 | 2.56 | the generated accessors; tail recursion |
| `slotmap` | 2.084 | 5.393 | 2.59 | the generated accessors; `for` with a cursor |
| `own` | 2.427 | 6.159 | 2.54 | the generated accessors, of the owning store; tail recursion |

`slotmap` and `hashmap` are both written with a `for` and a cursor, and the generic API takes more
cycles than the hash map, 2.084 against 1.688 in that round. `direct` and `slotmap` differ in the
loop shape alone and `direct` goes through the same generic API as `slotmap`, so the distance
between them is the loop's and says nothing about what the API's wrapping costs.

**A ratio is not a number, it is a curve in `n`.** The published rows' curves are in the table
under [The published rows](#the-published-rows). For the two that walk by tail recursion, `gen`
against `arrayidx2`, in this round: `gen` takes 136% of the array's cycles at n = 125000, 168% at
10⁶ and 177% at 2·10⁶, because the store's working set leaves a CCX's 16 MB of L3 sooner.
Instructions move much less over the same range — 154%, 197%, 203%. The two rounds before gave
134%, 166% and 177%, and 134%, 172% and 182%, on the same instructions.

Instructions are linear in `n` and a per-object slope is exact: 3174.4 for `gen-proof`, 2871.4 for
`gen`, 3108.4 for `gen-proofmod`, 3966.8 for `gen-for`, 3587.4 for `own-gen`, 3836.4 for
`own-gen3`, 1371.4 for `arrayidx2`, 2078.2 for `arrayidx`, 3917.0 for `Std.HashMap`. **Cycles need
not be linear**, so no per-object cycle figure is quoted. In the earlier round `gen` cost about
964 cycles per object between n = 125000 and 10⁶ and about 1178 between 10⁶ and 2·10⁶, 22% apart,
while `arrayidx2` stayed within 3%. In the second of the four rounds above `gen` cost 954 per
object on both stretches and `arrayidx2` 534 and 500; in the third, 1021 and 1007 for `gen` and
547 and 515 for `arrayidx2`; in the fourth, 977 and 966 for `gen` and 540 and 516 for
`arrayidx2`. So `gen` has been straight in the last three rounds and its level has moved by up to
7% between them.

🔴 **`gen`'s cycle count is bimodal, and ASLR decides which mode a process gets.** About one process
in three — 15% of the runs at n = 2·10⁶ in the earlier round, more on the other CCX — lands in a code
layout whose front end stalls about 115·10⁶ cycles more, which shows as `bump` +26% and `sum` +33%.
`setarch -R` collapses the two modes, but into an arbitrary one, so it does not make an A/B fair.
The mode is a property of the process, so repetitions inside one process are one sample.
`arrayidx2` is not bimodal. Two consequences: a minimum over runs reports the cost of the luckiest
layout and hides any change that only shifts how often the slow mode happens, and the per-phase
wall-clock table below was taken with an instrument that did not know this.

In the round the published rows are from, no variant had a slow cluster at any of the three `n`,
and none had in the three rounds before it. What those four rounds show instead is the plain
store's cycles moving by 5% to 6% from one build of the benchmark to the next with its
instructions unchanged (the table under [The published rows](#the-published-rows)). That would be
the same sensitivity to layout, seen between binaries rather than between processes, if layout is
the cause there, and that has not been checked.

### Time (Ryzen 7 3700X, one core) — superseded instrument

⚠️ The table below is the only per-phase data there is, and the way it was taken is wrong: five runs
per process over three rounds, minimum of fifteen. Because the layout mode is per-process that is
three independent samples, not fifteen, and the minimum within a process also favours the later runs
of it, which are faster because the first one faulted the memory in. Per-phase cycles need the
counter to be read around each phase rather than around the process; `perf stat --control` can do
it and it is not wired up yet. Read these as approximate, and read a claim about one phase as
approximate with them.

The `own-gen` and `own` columns were taken before the owning allocation became one pass, before
the owning store's addresses became machine words, before the one-pass push and before the
emptying of own fields became a straight line; their `build` and `total` are higher than the code
now costs.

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
  n = 10⁶, both by tail recursion: 37 ms for `gen`, 36 for records in an `Array` (`arrayidx2`).
  The two that tie did not do the same work — the store retired 0.44·10⁹ instructions in that time
  and the array of records 0.13·10⁹ — so in the same cycles on the same core the store retired 3.4×
  the instructions. An object's fields are consecutive words at an address the store computes, so a
  read is a load and the loads stream; the array of records follows a pointer per object to a
  separately allocated record and spends its cycles waiting. That is
  the trade the design makes, measured: more instructions, fewer stalls. ⚠️ That `sum` comes out
  even is **conditional on the fast layout**: in the slow one it is about 50 ms against 36-42, so
  about 1.3×. Per-phase cycles, which would settle it, are not measured yet.
- **Allocating is where it pays out.** `build` at n = 10⁶: 132 ms against `arrayidx`'s 50, and
  `build` is a `for` over a range in both, and the same function for `gen` and `gen-proof`. An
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
  and 13.5% of its time.
- **Same loops, the store costs 1.85× the `Array`'s time and 2.42× its instructions**: `gen`'s
  215 ms against `arrayidx2`'s 116, phases only. That is the price of the guarantees with the loop
  taken out of it: freeing, a generation that makes a stale handle read as dead, size classes, and
  a theorem per operation. What a user sees is the published rows, where each side's loop is the
  one its user writes.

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
- **Ownership saves a little in the walk and costs much more than that in building.** Against
  `gen-proof`, the plain store as its user writes it, `own-gen`'s `bump` executes 11% fewer
  instructions and its `sum` 14% fewer (callgrind at n = 2·10⁵: 139.8 against 157.6·10⁶ and 103.4
  against 120.4·10⁶), which is 174 instructions a node, and its `build` executed 1184 a node more
  when that was measured, before the owning store's addresses became machine words and before the
  one-pass push; `build` is 587 a node more now, and over the whole process the distance is 413
  ([The published rows](#the-published-rows) has what it is made of). The walk saves less than a
  liveness test per edge because only the edge's test goes: the node an edge points at is reached
  through a weak pointer and is tested as before, and so is the node at the top of each list.
  Against `gen`, the plain store with its loops optimized by hand, the table above has `own-gen`'s
  walks *worse*, 0.70 against 0.65 and 0.52 against 0.44·10⁹; that comparison was taken earlier
  and has not been repeated. One thing behind it still holds: the checked read is the one in
  registers. `get` and `get2` compute the header and the field address in a 64-bit word under one
  guard, and the unchecked reads a walk uses, `getA` for a data field and `ownWN` for an own word,
  are on the `Nat` path, because a guard there moved the join points the compiler needs for cell
  reuse: +5.9% on the whole process for `getA`, and 92.5·10⁶ instructions more in `bump` and `sum`
  together at n = 10⁶ for the own word. The owning store's *writes* of an own word and of a
  back-pointer, and the read a `take` makes, do go through the guard. Ownership is worth it for
  what it proves — an own field of a live object holds a live object — and not for speed.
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

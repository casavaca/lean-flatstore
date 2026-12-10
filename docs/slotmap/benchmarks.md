# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in short. One workload is published, a ring that is built, written along, read
along and dropped, and it frees no object while it runs: it prices the store's guarantees for a
program that does not use them. Written the way a user of each library would write it, with the
process's startup taken off, the ring at n = 10⁶ costs FlatStore 131% of the cycles of records in
an `Array` walked with `for` loops, 198% of the same `Array` code with its loops optimized by
hand, and 85% of the cycles of a `Std.HashMap` that reserves its capacity. Phase by phase it is
behind on building, two and a half times the `Array`'s time, and far ahead on dropping the
structure. A schema with an own field pays again when it hangs an object on an owned list, and
is level with the hash map.

## The published rows

[`README.md`](README.md#performance) publishes five rows. Each is one variant of `bench`, chosen
because it is the code a user of that library would write; everything else in this file is a
probe, a variant that differs from one of these rows along one axis and is here to say what that
axis costs.

**What the workload does not do.** It allocates, writes, reads and drops everything at the end.
It never frees an object while it runs, so no slot is reused, no generation is advanced and no
stale handle is read: none of what a slot map has over an `Array` is exercised, and an allocation
only ever takes a slot that was never used. The rows say what the guarantees cost when they are
not called on. A workload that deletes is in [`TODO.md`](../../TODO.md) and is not published.

| n = 10⁶, whole ring | variant | cycles less startup, `arrayidx` = 100% | cycles, whole process, `arrayidx` = 100% | ms | cycles ×10⁹ | instructions ×10⁹ | IPC |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops optimized by hand | `arrayidx2` | 66% | 71% | 155.4 | 0.653 | 1.549 | 2.37 |
| `Array` + index, `for` loops | `arrayidx` | 100% | 100% | 219.8 | 0.922 | 2.257 | 2.45 |
| FlatStore | `gen-proof` | 131% | 127% | 279.6 | 1.172 | 3.352 | 2.86 |
| FlatStore, schema with an own field | `own-gen` | 154% | 147% | 322.5 | 1.353 | 3.690 | 2.73 |
| `Std.HashMap`, capacity reserved, `for` loops | `hashmap` | 154% | 147% | 322.5 | 1.353 | 3.460 | 2.56 |

The rows are in order of cost, cheapest first; `own-gen` and `hashmap` are level, 1.3530 and
1.3533·10⁹ cycles. The ms, cycles, instructions and IPC columns are the whole process.

IPC is instructions per cycle, the instructions column over the cycles column: how many
instructions a core finishes per tick of its clock. It is given as measured. Nothing here says
why one row's is higher than another's; the rows execute different mixes of instructions.

`scripts/bench-cycles.sh --rounds 40 --variants "gen-proof own-gen hashmap arrayidx2 arrayidx"`
reproduces the five rows, at n = 125000, 10⁶ and 2·10⁶: the median of 40 processes per row, whole
process, kernel cycles included; ms is `task-clock` from the same runs, and the core ran at
4.2 GHz. No row showed a slow layout cluster in this round at any `n` (see the note on
bimodality).

**Startup, and why one column has it taken off.** A process spends a fixed amount starting Lean's
runtime before the benchmark's first line runs. The `startup` variant does that and nothing else,
and the script runs it once a round with the others: 0.1237·10⁹ cycles, 0.1780·10⁹ instructions
and 29.4 ms, median of 40. It does not depend on `n` and is the same for every variant, so it
pulls every share toward 100%. At n = 10⁶ it is 13% of `arrayidx`'s cycles, 19% of `arrayidx2`'s
and 11% of `gen-proof`'s; at n = 125000 it is 58% of `arrayidx`'s. The first share column
subtracts it from both rows before dividing, and is the one that says what the work costs. The
second is a process as run.

**The phases.** The whole ring is one `build`, one `bump`, one `sum` and one `free` added up, a
weighting that is this benchmark's own. Timed by the benchmark's clock around each phase, median
of the same 40 processes, ms at n = 10⁶:

| | variant | `build` | `bump` | `sum` | `free` | the four | `build`, of the four |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | `arrayidx2` | 58.5 | 29.1 | 12.5 | 25.5 | 125.7 | 47% |
| `Array` + index, `for` loops | `arrayidx` | 58.2 | 45.2 | 53.0 | 33.5 | 190.0 | 31% |
| FlatStore | `gen-proof` | 146.8 | 59.8 | 37.8 | 5.4 | 249.7 | 59% |
| FlatStore, schema with an own field | `own-gen` | 200.0 | 51.0 | 35.9 | 6.2 | 293.1 | 68% |
| `Std.HashMap`, capacity reserved | `hashmap` | 101.5 | 58.2 | 57.5 | 75.9 | 293.1 | 35% |

The four phases and the startup's 29.4 ms add up to the ms column of the table above to within a
millisecond. `gen-proof`'s time in each phase as a share of the other's, and in brackets the
other's as a share of `gen-proof`'s:

| `gen-proof`, of | `build` | `bump` | `sum` | `free` |
|---|---|---|---|---|
| `arrayidx` | 252% (40%) | 132% (76%) | 71% (140%) | 16% (620%) |
| `arrayidx2` | 251% (40%) | 205% (49%) | 302% (33%) | 21% (472%) |
| `hashmap` | 145% (69%) | 103% (97%) | 66% (152%) | 7% (1406%) |

- **`build` decides the whole-ring figure.** It is 59% of `gen-proof`'s four phases and 31% of
  `arrayidx`'s, and it is where the store is furthest behind. A program that builds once and walks
  many times is weighted differently and lands elsewhere; a variant that walks `K` times is not
  written yet.
- **`free` is the store's best phase** and was not reported before: 5.4 ms against 25.5 and 33.5
  for the `Array` and 75.9 for the hash map. A store is a few large arrays of words. The `Array`
  variants hold a record allocated for each node and each edge and the hash map holds those and
  its buckets, and each is released on its own.
- **`sum` and `bump` depend on which `Array` is meant.** Against `arrayidx` the store's `sum`
  takes 71% of the time and its `bump` 132%. Against `arrayidx2` they take 302% and 205%.

⚠️ **Every per-phase time published before this round was wrong in its `sum`.** `release`, the
function the benchmark passes the structure to after `sum`, had its arguments removed by the
compiler, so the structure was released before the clock was read at the end of `sum` and the
`free` column was always 0.0. For `arrayidx2` that put 25 ms of releasing into a `sum` of 12. The
statements built on it — that `sum` was level between `gen` and `arrayidx2`, at 37 ms against 36,
and that the store therefore retired 3.4 times the instructions in the same cycles — are
withdrawn, and the old table of phase times is removed from this file.

**How far to trust a percentage: the FlatStore row's, to within several points.** Five rounds
were taken on one day, each of 40 processes per variant, and the tables above are the fifth. The
plain store's code did not change between them — `gen-proof` executed 3.352·10⁹ instructions in
each, and `gen` 3.049·10⁹ — and neither did `arrayidx`. Whole-process cycles at n = 10⁶, ×10⁹:

| round | `arrayidx` | `gen-proof` | `gen-proof`, of `arrayidx` | `gen` | `hashmap-grow` |
|---|---|---|---|---|---|
| first | 0.948 | 1.153 | 122% | 1.094 | 1.670 |
| second | 0.906 | 1.134 | 125% | 1.079 | 1.686 |
| third | 0.922 | 1.195 | 130% | 1.142 | 1.708 |
| fourth | 0.938 | 1.187 | 127% | 1.101 | 1.666 |
| fifth, the tables above | 0.922 | 1.172 | 127% | 1.124 | 1.659 |

A row moves by up to about 6% from one round to the next, and the rows do not move together:
from the second round to the third `arrayidx` rose 1.7% and `gen-proof` and `gen` rose 5.4% and
5.9%; from the fourth to the fifth `arrayidx` fell 1.7%, `gen-proof` fell 1.2% and `gen` rose
2.1%. So the whole-process share of the FlatStore row is 122% to 130% of the `Array` `for` row.
Within a round the variants are interleaved run for run, so a ratio inside one round does not
carry the drift of the machine; what it does carry is the binary.
The benchmark was linked again between the rounds, because other code in it changed, and where
the linker puts the store's code is known to move its cycles with its instructions fixed (the
note on bimodality below). That this is what moved `gen-proof` and `gen` across these rounds has
not been checked on its own: no round was repeated on an unchanged binary, and five figures are
a spread, not a confidence interval.

Instructions move too, by much less. On the tree as it was before the hash map was changed to
reserve its capacity, making that change took `own-gen` from 3,764,940,589 to 3,766,940,958
instructions, 0.05%, with its Lean IR and its generated C unchanged: the C compiler laid out one
function of the same translation unit a little differently once the file around it had grown. So
an instruction count is exact for a binary and can move by a few parts in ten thousand across a
change that does not touch the code counted.

**The hash map row is not the one the first four rounds had.** Until this round `hashmap` made
its two maps empty and let them grow, while `arrayidx` made its arrays with room for everything.
`hashmap` now reserves, and the map that grows is the probe `hashmap-grow`, the last column
above. Reserving takes it from 1.659 to 1.353·10⁹ cycles and from 4.098 to 3.460·10⁹
instructions. The shares against the hash map that earlier revisions published — `gen-proof` at
67% to 71% of its cycles, `own-gen` at 86% — were against the map that grows, and are replaced by
the ones below. FlatStore has no call that reserves, so of the three it is the one whose `build`
still grows its arrays as it goes ([growth path](../design.md), `Mem.putGrow`).

A ratio is given as the share of the other's cycles, in both directions, so that neither reading
has to be worked out from the other. Fifth round, n = 10⁶; the first pair of columns has the
startup taken off both sides and the second is the whole process:

| cycles | less startup: takes of the other's | the other takes of its | whole process: takes of the other's | the other takes of its |
|---|---|---|---|---|
| FlatStore, of `Array` `for` | 131% | 76% | 127% (122% to 130% over five rounds) | 79% |
| FlatStore, of `Array` by hand | 198% | 50% | 180% | 56% |
| FlatStore, of `Std.HashMap` | 85% | 117% | 87% | 115% |
| FlatStore with an own field, of `Std.HashMap` | 100% | 100% | 100% | 100% |
| FlatStore with an own field, of `Array` `for` | 154% | 65% | 147% | 68% |
| FlatStore with an own field, of FlatStore | 117% | 85% | 115% | 87% |
| `Array` by hand, of `Array` `for` | 66% | 151% | 71% | 141% |

**The same comparison with both sides' loops written one way.** `gen-proof` walks with the walks
the library generates and `arrayidx` with a `for` and a cursor: each as its user writes it, and
not the same loop. Whole-process cycles, fifth round:

| the store, of the `Array` | variants | takes of the `Array`'s | the `Array` takes of its |
|---|---|---|---|
| generated walks, of `for` loops (published) | `gen-proof` / `arrayidx` | 127% | 79% |
| both a `for` and a cursor | `gen-for` / `arrayidx` | 164% | 61% |
| both a tail recursion by hand | `gen` / `arrayidx2` | 172% | 58% |
| generated walks, of loops by hand | `gen-proof` / `arrayidx2` | 180% | 56% |

With the loop the same on both sides the store takes 164% to 172% of the `Array`'s cycles. 127%
is what a user of each sees, and part of it is that the library's walk spares its user a cost the
`for` puts on the `Array`'s.

And over `n`, the share of the other's cycles at each size, startup taken off, in the fifth
round:

| cycles less startup, takes of the other's | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| FlatStore, of `Array` `for` | 148% | 131% | 130% |
| FlatStore, of `Std.HashMap` | 98% | 85% | 83% |
| FlatStore with an own field, of `Array` `for` | 177% | 154% | 152% |
| FlatStore with an own field, of `Std.HashMap` | 117% | 100% | 97% |

The whole-process shares at n = 125000 are 120%, 99%, 132% and 109%: with 58% of the `Array`
process being startup at that size, they mostly measure starting Lean, and the rise from 120% to
127% between n = 125000 and 10⁶ that earlier revisions showed for the first row was the startup
thinning out. With it taken off the store gets relatively cheaper as `n` grows, against both.

**Why these variants.** A user of `Array` or of `Std.HashMap` walks a list with a `for` and a
cursor, so `arrayidx` and `hashmap` are written that way, and both make their containers with
room for the `n` they are told. Some users of `Array` then rewrite a hot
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
pair, allocated once per step. For the `Array` it is the distance between its two rows, 0.922 to
0.653·10⁹ cycles. FlatStore's generated walks keep the cursor out of the `for`'s state, which is
why its row needs no second one: `gen`, with the walks replaced by a hand-written tail recursion,
takes 96% of `gen-proof`'s cycles in this round and 93% to 96% in the four before. The hash map
has no row with its loops rewritten; it would gain what the `Array` gains.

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
a back-pointer memory out of its vector and puts it back; `own-gen` takes 82% of `own-gen3`'s
cycles, 1.353 against 1.650·10⁹, and `own-gen3` 122% of `own-gen`'s.

What the six changes took off `own-gen`, in instructions over the whole process at n = 10⁶: 4.884·10⁹ with the three-pass allocation, 4.364 with the
one-pass allocation, 4.152 with the own-word and back-pointer addresses computed in machine words
under the guard the plain store's field addresses have, 3.987 with the push, 3.915 with the
store's cell reused across a push (below), 3.765 with the emptying in a straight line, 3.690
with the table's cell reused across a push (below). The step to machine words does not show in
cycles: over five runs of `build` alone it measured 1.8% fewer, with the ranges overlapping. The
table's round was taken at 3.690·10⁹.

What is left between `own-gen` and `gen-proof` is 338 instructions per node over the whole
process, 3.690 against 3.352·10⁹. All of it is in `build`, and more than all of it: `build` alone
is 512 a node apart (`b-own-gen` against `b-gen`, 2296 against 1784), and `own-gen`'s `bump` and
`sum` execute 11% and 14% fewer instructions than `gen-proof`'s (callgrind, n = 2·10⁵). The 512
are 15 in allocating the nodes, 184 in the first push onto a node's list and 313 in the second,
each by difference between `build`s that hang no edge, one edge and two edges on a node. What is
known of where they go:

- **A loop that pushes twice onto one list allocates a store record and a table once a node.**
  `OwnStore` is a record of two fields, the plain store and the back-pointer memories, and a push
  builds one. There is one incoming cell to reuse and two pushes, so one of the two records is
  allocated; the same holds for the table. A push on its own, onto an empty list, allocates
  nothing (below). The plain store has one field, which the compiler erases, so it has no record
  to build.
- **A back-pointer pass costs instructions when it writes nothing.** With the pass over the old
  head's back-pointer removed, which is wrong and was done only to price it, a push onto an empty
  list executes 37 instructions fewer. That push writes no back-pointer for an old head, so the
  37 are taking the back-pointer memory out of the store, putting it back and building the
  record.
- **One write more on the growth path**, the write past the end of an array that makes it longer
  (`Mem.putGrow`): the new edge's back-pointer, 20 instructions a push when it was last counted. This part is the mechanism and not the
  implementation: the back-pointer is what lets `free` refuse an object something owns.

Keeping the back-pointer in the object's own slot would make the owning store one field and take
the back-pointer memories away. What that could save has been priced in part: two back-pointer
passes a push at the 37 measured for one, and the 78 instructions measured for a record's
allocation and release once a node, come to about 226 instructions a node, 6% of `own-gen`. The
37 and the 78 are measured; that both passes cost 37 and that nothing else changes are assumed.

Three things that were in this list and are not now:

- **The emptying of own fields**, 56 instructions an allocation, three allocations a node, is 10
  an allocation (above).
- **A push in one pass made a heap allocation the three steps did not**, about 122 instructions a
  push: `b-own-gen-1e`, a `build` with one push per node, went from 1.595 to 1.717·10⁹
  instructions when the push became one pass. The object was the `OwnStore` record. With the
  `put` written inside the two arms of the test for an empty list, the compiler lifted the
  record's constructor above the point where the old record dies and could not reuse its cell;
  the three steps kept the constructor below it. The `put` now comes before the test and the cell
  is reused.
- **Every push allocated a table**, in the one pass and in the three steps alike, 17 instructions
  in the allocator and 61 in the release. An earlier revision of this file said the object was
  the `OwnStore` record; it was a `Table`, four fields. The push read the old head through the
  address guard, which is a branch, and everything after the read sat in that branch's join
  point. The compiler then paired the dying cell of the *node* table, which is still in the
  vector and never exclusive, with the constructor that writes the allocated *edge* table back,
  so the reuse failed and the edge table's own cell was dropped. The push now reads the old head
  without the guard (`ownWN`) and tests for an empty list inside the back-pointer's memory
  function. `b-own-gen-1e` went from 1.548 to 1.443·10⁹ instructions and its push loop makes no
  allocation, as `b-gen-1e`'s makes none; `build` went from about 205 ms to 188.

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
- **`hashmap-grow`** is `hashmap` with its two maps made empty and left to grow, which is what
  `hashmap` was before it reserved: what reserving is worth to the hash map.
- **`startup`** runs nothing: the process starts Lean's runtime, reads the clock twice and exits.
  `scripts/bench-cycles.sh` runs it every round and subtracts it.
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
./scripts/bench-cycles.sh --rounds 40 --variants "gen-proof own-gen hashmap arrayidx2 arrayidx"
                                     # the five published rows; the last variant is the control
```

## Numbers (Lean v4.37.0-rc1)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), reads every node and its neighbours (`sum`), and drops the structure (`free`).

Two kinds of number, for two questions. **Instructions** say how much work the code does: counted
by `valgrind --tool=callgrind` as the inclusive cost of each phase's function, they do not depend
on the machine's load, and one binary gives the same counts anywhere. **Time** and **cycles** say
what that work costs on a real machine, which instructions do not see. They are one machine's, so
they are given with the machine and how they were taken.

```
valgrind --tool=callgrind ./.lake/build/bin/bench gen 1000000 1
callgrind_annotate --inclusive=yes callgrind.out.<pid> | grep -E 'build|bump|sum'
```

Only variants with the same loop shape can be compared phase by phase, and the reason is that the
shape itself costs: `gen`, `own-gen`, `own`, `direct` and `arrayidx2` walk the edge list as a tail
recursion, and `slotmap`, `arrayidx`, `hashmap` and `hand` use nested `for` loops with a cursor,
whose state goes through `forIn` and is allocated once per step. Against `arrayidx`, `hashmap` or
`hand` a phase number of `gen`'s flatters the store by that allocation. The table of instructions
below was taken before the generated walks existed, so it has no column for `gen-proof`, the
published FlatStore row; its `build` is `gen`'s. The table of phase times further down is this
round's and has every variant that ran in it.

### Instructions

| ring, instructions | `gen` | `own-gen` | `slotmap` | `own` | `direct` | `arrayidx` | `arrayidx2` | `hand` | `hashmap-grow` |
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

`total` is the three phases; freeing the store and starting the process are not in it. Each
figure is the inclusive cost of the phase's own function, and the structure was released by the
caller after that function returned, so the mistake that put the release into the `sum` *time*
did not put it into these counts. A check on that: `arrayidx2`'s release was counted separately
at 42.3·10⁶ instructions at n = 2·10⁵, against 26.2·10⁶ for its `sum`, and 26.2 at 2·10⁵ is the
13 of the table at 10⁵. The last column is the hash map that grows, which is what `hashmap` was
when the table was taken; the one that reserves executes 3.460·10⁹ instructions over the whole
process where this one executes 4.098. The whole process, which is what `perf` counts, is
3.05·10⁹ for `gen` at n = 10⁶, the number `scripts/check-reuse.sh` measures against its ceiling.

### Cycles and instructions (Ryzen 7 3700X, one core)

`scripts/bench-cycles.sh`, 40 rounds, each variant in its own process pinned to one core with one
repetition, the order inside a round shuffled, counted with `perf stat` over
`instructions:u,cycles:u,cycles:k,stalled-cycles-frontend:u`, a DRAM-refill event and `task-clock`.
Kernel cycles are in the figure: zeroing transparent huge pages costs about 40 cycles per object.
The figure is the **median of the fast layout cluster** — see the note on bimodality below for what
that means and why it is not a minimum.

What the script does besides counting:

- **It reads every run's output.** The checksum each variant prints has to be the same for every
  variant at one `n` and for every round of one variant, or the script stops and names the run. A
  variant that builds no ring prints 0 and is left out of the comparison (`startup`, the `b-*`
  ones). A run that exits non-zero or prints no checksum stops it too.
- **It records the four phase times** the benchmark prints and reports their medians in a table
  of their own.
- **It runs `startup` once a round** and reports every share twice, of the whole process and with
  the startup's median subtracted from both sides.
- **It skips a counter the machine does not have.** `instructions:u`, `cycles:u` and `cycles:k`
  are required. The front-end stall counter and the DRAM-refill event, which is an AMD one, are
  probed, and a missing one leaves its column empty.
- **It wants free memory before it starts and makes some when there is little.** With nearly all
  of memory in the page cache, every page fault reclaims some first, and kernel cycles go from a
  steady 0.06·10⁹ per run to anything between 0.1 and 0.8·10⁹, which is larger than most of the
  differences in this file. So below 6 GB free it allocates 10 GB, touches it and lets it go,
  which makes the kernel reclaim the cache and needs no root.

**The round the published rows are from**, with the five probes that ran in it, whole process.
The last column is the variant's cycles as a share of `gen-proof`'s, the published FlatStore row:

| n = 10⁶ | ms | cycles 10⁹ | instr 10⁹ | IPC | cycles, of `gen-proof` |
|---|---|---|---|---|---|
| `gen-proof` | 279.6 | 1.172 | 3.352 | 2.86 | 100% |
| `gen` | 268.2 | 1.124 | 3.049 | 2.71 | 96% |
| `gen-proofmod` | 268.5 | 1.124 | 3.286 | 2.92 | 96% |
| `gen-for` | 360.7 | 1.512 | 4.144 | 2.74 | 129% |
| `own-gen` | 322.5 | 1.353 | 3.690 | 2.73 | 115% |
| `own-gen3` | 392.7 | 1.650 | 4.014 | 2.43 | 141% |
| `arrayidx` | 219.8 | 0.922 | 2.257 | 2.45 | 79% |
| `arrayidx2` | 155.4 | 0.653 | 1.549 | 2.37 | 56% |
| `hashmap` | 322.5 | 1.353 | 3.460 | 2.56 | 115% |
| `hashmap-grow` | 395.2 | 1.659 | 4.098 | 2.47 | 142% |
| `startup` | 29.4 | 0.124 | 0.178 | 1.44 | 11% |

- **Without the generated walks the store takes between a quarter and a third more cycles.**
  `gen-for` is the same store walked with a cursor the user keeps, and it takes 129% of
  `gen-proof`'s cycles (129%, 129% and 132% in the three rounds before) and 124% of its
  instructions. Two things differ:
  the pair a `for` allocates per step when a cursor sits beside the accumulator, and a liveness
  test per edge that the walk's proof makes unnecessary.
- **Hand-optimizing the loops is worth another 4% to 7%.** `gen` takes 96% of `gen-proof`'s cycles
  (95%, 95%, 96% and 93% in the four rounds before) on 91% of its instructions.
- **`modifyLabel` saves instructions, and whether it saves cycles is not settled.** `gen-proofmod`
  executes 98% of `gen-proof`'s instructions. Of `gen-proof`'s cycles it took 102% in the first
  round (1.174 against 1.153), 97% in the second (1.100 against 1.134), 96% in the third (1.151
  against 1.195), 97% in the fourth (1.146 against 1.187) and 96% in this one (1.124 against
  1.172). A row moves by more than that between rounds, so the two are reported as level; four
  rounds of five do lean one way.
- **The one-pass push takes 82% of the three steps' cycles**, `own-gen` against `own-gen3`, on 92%
  of their instructions.
- **Reserving takes the hash map to 82% of its cycles**, `hashmap` against `hashmap-grow`, on 84%
  of the instructions. All of it is in `build`: 101.5 ms against 174.1, the other three phases
  within a millisecond.
- **Same loops, `gen` against `arrayidx2`**: both walk by tail recursion, and `gen` takes 172% of
  the array's cycles on 197% of its instructions. In the three rounds before it took 166%, 172%
  and 168%, on the same instructions. With the startup taken off both it is 189% of the cycles on
  209% of the instructions.

**An earlier round**, the one before the generated walks, has the four probes that were not run
again. Its `arrayidx` was 0.932·10⁹ cycles, its `hashmap-grow` 1.688 and its `gen` 1.103, against
0.922, 1.659 and 1.124 above, so the two rounds agree to within 2% on those; the rounds in
between were up to 4% away from it, so read a figure from one round against a figure from another
with that in mind. Its `own-gen` was 2.190 against 1.353 above, and that is not variation: the
owning allocation, the owning store's addresses, the push, the emptying of own fields and the
reuse of the table's cell all changed in between. `own` below was taken before those changes too.
It executes 5.384·10⁹ instructions on today's code, where the table has 6.159; its cycles have
not been measured again.

| n = 10⁶, earlier round | cycles 10⁹ | instr 10⁹ | IPC | what it leaves out or adds |
|---|---|---|---|---|
| `hand` | 1.078 | 3.161 | 2.93 | the library; keeps the slot layout; `for` with a cursor |
| `direct` | 1.777 | 4.543 | 2.56 | the generated accessors; tail recursion |
| `slotmap` | 2.084 | 5.393 | 2.59 | the generated accessors; `for` with a cursor |
| `own` | 2.427 | 6.159 | 2.54 | the generated accessors, of the owning store; tail recursion |

`slotmap` and the hash map are both written with a `for` and a cursor, and the generic API takes
more cycles than the hash map that grows, 2.084 against 1.688 in that round. `direct` and
`slotmap` differ in the loop shape alone and `direct` goes through the same generic API as
`slotmap`, so the distance between them is the loop's and says nothing about what the API's
wrapping costs.

**A whole-process ratio is a curve in `n`, and most of the curve is the startup.** The published
rows' curves are in the table under [The published rows](#the-published-rows). For the two that
walk by tail recursion, `gen` against `arrayidx2`, in this round: over the whole process `gen`
takes 136% of the array's cycles at n = 125000, 172% at 10⁶ and 181% at 2·10⁶, on 154%, 197% and
203% of its instructions. With the startup taken off both sides the cycles are 213%, 189% and
191%, and the instructions 209% at all three. So the rise with `n` in the whole-process figures
is the fixed startup thinning out, which it does faster for the cheaper process. Earlier
revisions of this file put that rise down to the store's working set leaving the L3 cache
sooner; with the startup off there is no rise to explain, and that explanation is withdrawn.

Instructions are linear in `n` and a per-object slope is exact: 3174.4 for `gen-proof`, 2871.4 for
`gen`, 3108.4 for `gen-proofmod`, 3966.8 for `gen-for`, 3512.6 for `own-gen`, 3836.4 for
`own-gen3`, 1371.4 for `arrayidx2`, 2078.2 for `arrayidx`, 3278.4 for `hashmap`, 3917.0 for
`hashmap-grow`. A slope has no startup in it. **Cycles need not be linear**, so no per-object
cycle figure is quoted. In the earlier round `gen` cost about 964 cycles per object between
n = 125000 and 10⁶ and about 1178 between 10⁶ and 2·10⁶, 22% apart, while `arrayidx2` stayed
within 3%. In the second of the five rounds above `gen` cost 954 per object on both stretches and
`arrayidx2` 534 and 500; in the third, 1021 and 1007 for `gen` and 547 and 515 for `arrayidx2`;
in the fourth, 977 and 966 and 540 and 516; in the fifth, 1001 and 988 and 538 and 514. So `gen`
has been straight in the last four rounds and its level has moved by up to 7% between them.

🔴 **`gen`'s cycle count is bimodal, and ASLR decides which mode a process gets.** About one process
in three — 15% of the runs at n = 2·10⁶ in the earlier round, more on the other CCX — lands in a code
layout whose front end stalls about 115·10⁶ cycles more.
`setarch -R` collapses the two modes, but into an arbitrary one, so it does not make an A/B fair.
The mode is a property of the process, so repetitions inside one process are one sample.
`arrayidx2` is not bimodal. One consequence: a minimum over runs reports the cost of the luckiest
layout and hides any change that only shifts how often the slow mode happens. Taking the median
of the fast cluster, as the script does, leaves the slow mode out of the figure, which favours a
variant that has one; the script prints how many runs each cluster had, and in the five rounds
above none had any in the slow one.

What those five rounds show instead is the plain store's cycles moving by 5% to 6% from one
build of the benchmark to the next with its instructions unchanged (the table under
[The published rows](#the-published-rows)). That would be the same sensitivity to layout, seen
between binaries rather than between processes, if layout is the cause there, and that has not
been checked.

### Time by phase (Ryzen 7 3700X, one core)

The benchmark reads a clock around each phase and prints the four times; the script takes the
median over the same 40 processes the cycles come from. ms at n = 10⁶, fifth round:

| | `build` | `bump` | `sum` | `free` | the four |
|---|---|---|---|---|---|
| `gen-proof` | 146.8 | 59.8 | 37.8 | 5.4 | 249.7 |
| `gen` | 146.9 | 54.2 | 32.2 | 5.3 | 238.6 |
| `gen-proofmod` | 146.8 | 49.0 | 37.8 | 5.4 | 239.0 |
| `gen-for` | 147.7 | 86.8 | 90.2 | 5.4 | 330.1 |
| `own-gen` | 200.0 | 51.0 | 35.9 | 6.2 | 293.1 |
| `own-gen3` | 269.4 | 51.4 | 36.5 | 6.3 | 363.6 |
| `arrayidx` | 58.2 | 45.2 | 53.0 | 33.5 | 190.0 |
| `arrayidx2` | 58.5 | 29.1 | 12.5 | 25.5 | 125.7 |
| `hashmap` | 101.5 | 58.2 | 57.5 | 75.9 | 293.1 |
| `hashmap-grow` | 174.1 | 58.0 | 57.2 | 76.1 | 365.4 |

These are wall-clock times inside a process pinned to a core, not counters, and a phase is
counted from its own clock reads, so `free` is the release of the structure and nothing else.
This table replaces one taken with a different instrument, the minimum of fifteen runs in three
processes, whose `sum` column also held the release (see the warning under
[The published rows](#the-published-rows)). `hand`, `slotmap`, `direct` and `own` have not been
timed by phase since.

- **`build`: the store takes 251% of the `Array`'s time**, 146.8 ms against 58.2 to 58.5, and
  `build` is a `for` over a range in both and the same function for every `gen` variant. An
  allocation writes a header word and takes a slot off a free list, which is what buys freeing and
  a dead handle staying dead; `arrayidx` pushes a record into an array it made with room, and can
  do neither. The store cannot reserve, so its arrays grow as `build` goes. Against the hash map
  that reserves the store takes 145%, and against the one that grows 84%.
- **`bump`, same loops: `gen` takes 186% of `arrayidx2`'s time**, 54.2 ms against 29.1, on 0.65
  against 0.39·10⁹ instructions. Per edge walked (2·10⁶ of them, callgrind): the
  store's loop is 290 instructions, of which 79 are five out-of-line bounds-checked reads — a
  header and two fields of the edge, a header and the label of the node — 26 are `clearTab` taking
  the table out of the vector, and 185 are inline: the guard, two liveness compares, the address
  arithmetic, decoding tagged words, the write, and putting the table back. The array's loop is
  176, of which 71 are allocating a new node record and freeing the old one, once per edge.
  `gen-proof`, with `label` and `setLabel` where `gen` has `modifyLabel`, takes 59.8 ms, and
  `gen-proofmod` 49.0.
- **`sum`, same loops: `gen` takes 258% of `arrayidx2`'s time**, 32.2 ms against 12.5, on 0.44
  against 0.13·10⁹ instructions. Against `arrayidx`, whose `for` allocates a pair per step, `gen`
  takes 61% and `gen-proof` 71%; `gen-for`, the store with that same `for`, takes 170% of
  `arrayidx`'s `sum`.
- **`free`: the store takes 16% to 21% of the `Array`'s time and 7% of the hash map's.** 5.3 to
  6.3 ms for every store variant, 25.5 and 33.5 for the two `Array` variants, 76 for the hash
  map. The store is a few arrays of words and is released as that many objects; the others
  release a record per node and per edge.
- **Same loops, three phases: `gen` takes 233% of `arrayidx2`'s time and 242% of its
  instructions**, 233.3 ms against 100.1 for `build`, `bump` and `sum`, and 2.81 against
  1.16·10⁹. With `free` it is 190%, 238.6 against 125.7. That is the price of the guarantees with
  the loop taken out of it: freeing, a generation that makes a stale handle read as dead, size
  classes, and a theorem per operation. What a user sees is the published rows, where each side's
  loop is the one its user writes.

A single run of the whole process under `perf stat` at n = 10⁶, taken earlier, for the counters
the script does not report. The hash map here is the one that grows:

| | `gen` | `arrayidx` | `arrayidx2` | `hand` | `hashmap-grow` |
|---|---|---|---|---|---|
| instructions | 3.05·10⁹ | 2.26·10⁹ | 1.55·10⁹ | 3.16·10⁹ | 4.10·10⁹ |
| cycles | 1.04·10⁹ | 0.84·10⁹ | 0.58·10⁹ | 0.96·10⁹ | 1.58·10⁹ |
| instructions per cycle | 2.93 | 2.68 | 2.65 | 3.28 | 2.59 |
| L1 data-cache load misses | 18.3·10⁶ | 28.6·10⁶ | 19.2·10⁶ | 20.7·10⁶ | 37.0·10⁶ |

`gen` and `arrayidx2`, the two with the same loops, miss the L1 cache about as often, 18.3 against
19.2·10⁶. Earlier revisions of this file said the store's higher instructions per cycle showed
its layout at work: fields in consecutive words where the array follows a pointer to each record.
The counters do not show that. In this workload objects are visited in the order they were
allocated, so the array's records are laid out nearly in order too, and a single run counted
more DRAM refills for the store than for the array, 0.53·10⁶ for `gen-proof` against 0.22·10⁶ for
`arrayidx2`. The two execute different mixes of instructions, and that is as much as the
difference in instructions per cycle says. Whether the layout pays under an access order that is
not the allocation order is not measured; a workload for it is in [`TODO.md`](../../TODO.md).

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
  one-pass push; `build` is 512 a node more now, and over the whole process the distance is 338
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

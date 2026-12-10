# Slot map benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is.

What they show, in short. Two workloads are published.

**The ring** is built, written along, read along and dropped, and frees no object while it runs:
it prices the store's guarantees for a program that does not use them. Written the way a user of
each library would write it, with the process's startup taken off, the ring at n = 10⁶ costs
FlatStore 130% of the cycles of records in an `Array` walked with `for` loops, 193% of the same
`Array` code with its loops optimized by hand, and 81% of the cycles of a `Std.HashMap` that
reserves its capacity. Phase by phase it is behind on building, two and a half times the
`Array`'s time, and far ahead on dropping the structure. A schema with an own field pays again
when it hangs an object on an owned list, and is roughly level with the hash map.

**The churn** adds, deletes, reuses slots and reads stale handles, in phases. A structure is
compared in it only if it gives memory back when an object is deleted. Two are: **Build your
own**, the same structure written by hand without the library in the best layout we know how to
write (`churn-arena1l`), and a `Std.HashMap`. With the driver's own time taken off, at n = 10⁶
and over the eight phases added up, FlatStore takes about 108% of Build your own's time, which
takes 92% of FlatStore's, and about 47% of the hash map's, which takes 214% of its. Against Build
your own it takes 54% of the time to delete and about 150% to fill and to read in random order;
at n = 125000 it takes 128% over the eight phases and at 2·10⁶ 113%. The aim is to be level with
Build your own, and that is the distance. Filling is behind both, where they had their room
reserved and the store cannot reserve. A flat array of tombstones, which never reuses a slot, is
timed beside them for reference and not compared.
[The churn workload](#the-churn-workload) has the phases, the contestants and what the workload
leaves out.

## The published rows

[`README.md`](README.md#performance) publishes five rows for the ring. Each is one variant of `bench`,
chosen
because it is the code a user of that library would write; everything else in this file is a
probe, a variant that differs from one of these rows along one axis and is here to say what that
axis costs.

**What the workload does not do.** It allocates, writes, reads and drops everything at the end.
It never frees an object while it runs, so no slot is reused, no generation is advanced and no
stale handle is read: none of what a slot map has over an `Array` is exercised, and an allocation
only ever takes a slot that was never used. The rows say what the guarantees cost when they are
not called on. The workload that deletes is [the churn](#the-churn-workload), below.

| n = 10⁶, whole ring | variant | cycles less startup, `arrayidx` = 100% | cycles, whole process, `arrayidx` = 100% | ms | cycles ×10⁹ | instructions ×10⁹ | IPC |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops optimized by hand | `arrayidx2` | 67% | 72% | 155.6 | 0.653 | 1.549 | 2.37 |
| `Array` + index, `for` loops | `arrayidx` | 100% | 100% | 216.9 | 0.909 | 2.257 | 2.48 |
| FlatStore | `gen-proof` | 130% | 126% | 272.9 | 1.142 | 3.352 | 2.93 |
| FlatStore, schema with an own field | `own-gen` | 153% | 146% | 315.8 | 1.323 | 3.690 | 2.79 |
| `Std.HashMap`, capacity reserved, `for` loops | `hashmap` | 161% | 152% | 330.6 | 1.385 | 3.460 | 2.50 |

The rows are in order of cost, cheapest first. `own-gen` and `hashmap` are 4% apart in this
round, 1.323 against 1.385·10⁹ cycles, and were level in the round before, 1.3530 and 1.3533;
between those two rounds `own-gen` fell 2.2% and `hashmap` rose 2.4%, which is inside what a row
moves from round to round (below), so they are reported as roughly level. The ms, cycles,
instructions and IPC columns are the whole process.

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
and the script runs it once a round with the others: 0.1245·10⁹ cycles, 0.1781·10⁹ instructions
and 29.6 ms, median of 40. It does not depend on `n` and is the same for every variant, so it
pulls every share toward 100%. At n = 10⁶ it is 14% of `arrayidx`'s cycles, 19% of `arrayidx2`'s
and 11% of `gen-proof`'s; at n = 125000 it is 59% of `arrayidx`'s. The first share column
subtracts it from both rows before dividing, and is the one that says what the work costs. The
second is a process as run.

**The phases.** The whole ring is one `build`, one `bump`, one `sum` and one `free` added up, a
weighting that is this benchmark's own. Timed by the benchmark's clock around each phase, median
of the same 40 processes, ms at n = 10⁶:

| | variant | `build` | `bump` | `sum` | `free` | the four | `build`, of the four |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | `arrayidx2` | 57.65 | 29.80 | 12.60 | 25.45 | 125.50 | 46% |
| `Array` + index, `for` loops | `arrayidx` | 57.35 | 47.35 | 48.40 | 33.75 | 186.85 | 31% |
| FlatStore | `gen-proof` | 142.85 | 57.20 | 36.50 | 5.40 | 241.95 | 59% |
| FlatStore, schema with an own field | `own-gen` | 193.80 | 52.90 | 33.50 | 6.20 | 286.40 | 68% |
| `Std.HashMap`, capacity reserved | `hashmap` | 105.95 | 59.10 | 59.45 | 75.95 | 300.45 | 35% |

The four phases and the startup's 29.6 ms add up to the ms column of the table above to within
two milliseconds. `gen-proof`'s time in each phase as a share of the other's, and in brackets the
other's as a share of `gen-proof`'s:

| `gen-proof`, of | `build` | `bump` | `sum` | `free` |
|---|---|---|---|---|
| `arrayidx` | 249% (40%) | 121% (83%) | 75% (133%) | 16% (625%) |
| `arrayidx2` | 248% (40%) | 192% (52%) | 290% (35%) | 21% (471%) |
| `hashmap` | 135% (74%) | 97% (103%) | 61% (163%) | 7% (1406%) |

- **`build` decides the whole-ring figure.** It is 59% of `gen-proof`'s four phases and 31% of
  `arrayidx`'s, and it is where the store is furthest behind. A program that builds once and walks
  many times is weighted differently and lands elsewhere; a variant that walks `K` times is not
  written yet.
- **`free` is the store's best phase**: 5.4 ms against 25.5 and 33.8 for the `Array` and 76.0
  for the hash map. A store is a few large arrays of words. The `Array`
  variants hold a record allocated for each node and each edge and the hash map holds those and
  its buckets, and each is released on its own.
- **`sum` and `bump` depend on which `Array` is meant.** Against `arrayidx` the store's `sum`
  takes 75% of the time and its `bump` 121%. Against `arrayidx2` they take 290% and 192%. In the
  round before these four were 71%, 132%, 302% and 205%: a phase time moves between rounds too.

⚠️ **Every per-phase time published before the fifth round was wrong in its `sum`.** `release`, the
function the benchmark passes the structure to after `sum`, had its arguments removed by the
compiler, so the structure was released before the clock was read at the end of `sum` and the
`free` column was always 0.0. For `arrayidx2` that put 25 ms of releasing into a `sum` of 12. The
statements built on it — that `sum` was level between `gen` and `arrayidx2`, at 37 ms against 36,
and that the store therefore retired 3.4 times the instructions in the same cycles — are
withdrawn, and the old table of phase times is removed from this file.

**How far to trust a percentage: the FlatStore row's, to within several points.** Six rounds
were taken on one day, each of 40 processes per variant, and the tables above are the sixth. The
plain store's code did not change between them — `gen-proof` executed 3.352·10⁹ instructions in
each, and `gen` 3.049·10⁹ — and neither did `arrayidx`. Whole-process cycles at n = 10⁶, ×10⁹:

| round | `arrayidx` | `gen-proof` | `gen-proof`, of `arrayidx` | `gen` | `hashmap-grow` |
|---|---|---|---|---|---|
| first | 0.948 | 1.153 | 122% | 1.094 | 1.670 |
| second | 0.906 | 1.134 | 125% | 1.079 | 1.686 |
| third | 0.922 | 1.195 | 130% | 1.142 | 1.708 |
| fourth | 0.938 | 1.187 | 127% | 1.101 | 1.666 |
| fifth | 0.922 | 1.172 | 127% | 1.124 | 1.659 |
| sixth, the tables above | 0.909 | 1.142 | 126% | 1.116 | 1.700 |

A row moves by up to about 6% from one round to the next, and the rows do not move together:
from the second round to the third `arrayidx` rose 1.7% and `gen-proof` and `gen` rose 5.4% and
5.9%; from the fourth to the fifth `arrayidx` fell 1.7%, `gen-proof` fell 1.2% and `gen` rose
2.1%; from the fifth to the sixth they fell 1.4%, 2.6% and 0.7%. So the whole-process share of
the FlatStore row is 122% to 130% of the `Array` `for` row.
Within a round the variants are interleaved run for run, so a ratio inside one round does not
carry the drift of the machine; what it does carry is the binary.
The benchmark was linked again between the rounds, because other code in it changed, and where
the linker puts the store's code is known to move its cycles with its instructions fixed (the
note on bimodality below). That this is what moved `gen-proof` and `gen` across these rounds has
not been checked on its own: no round was repeated on an unchanged binary, and six figures are
a spread, not a confidence interval. The churn has one round and so no spread at all; read its
percentages with at least the room this one needs.

Instructions move too, by much less. On the tree as it was before the hash map was changed to
reserve its capacity, making that change took `own-gen` from 3,764,940,589 to 3,766,940,958
instructions, 0.05%, with its Lean IR and its generated C unchanged: the C compiler laid out one
function of the same translation unit a little differently once the file around it had grown. So
an instruction count is exact for a binary and can move by a few parts in ten thousand across a
change that does not touch the code counted.

**The hash map row is not the one the first four rounds had.** Until the fifth round `hashmap` made
its two maps empty and let them grow, while `arrayidx` made its arrays with room for everything.
`hashmap` now reserves, and the map that grows is the probe `hashmap-grow`, the last column
above. Reserving takes it from 1.700 to 1.385·10⁹ cycles and from 4.098 to 3.460·10⁹
instructions. The shares against the hash map that earlier revisions published — `gen-proof` at
67% to 71% of its cycles, `own-gen` at 86% — were against the map that grows, and are replaced by
the ones below. FlatStore has no call that reserves, so of the three it is the one whose `build`
still grows its arrays as it goes ([growth path](../design.md), `Mem.putGrow`).

A ratio is given as the share of the other's cycles, in both directions, so that neither reading
has to be worked out from the other. Sixth round, n = 10⁶; the first pair of columns has the
startup taken off both sides and the second is the whole process:

| cycles | less startup: takes of the other's | the other takes of its | whole process: takes of the other's | the other takes of its |
|---|---|---|---|---|
| FlatStore, of `Array` `for` | 130% | 77% | 126% (122% to 130% over six rounds) | 80% |
| FlatStore, of `Array` by hand | 193% | 52% | 175% | 57% |
| FlatStore, of `Std.HashMap` | 81% | 124% | 82% | 121% |
| FlatStore with an own field, of `Std.HashMap` | 95% | 105% | 96% (100% the round before) | 105% |
| FlatStore with an own field, of `Array` `for` | 153% | 65% | 146% | 69% |
| FlatStore with an own field, of FlatStore | 118% | 85% | 116% | 86% |
| `Array` by hand, of `Array` `for` | 67% | 148% | 72% | 139% |

**The same comparison with both sides' loops written one way.** `gen-proof` walks with the walks
the library generates and `arrayidx` with a `for` and a cursor: each as its user writes it, and
not the same loop. Whole-process cycles, sixth round:

| the store, of the `Array` | variants | takes of the `Array`'s | the `Array` takes of its |
|---|---|---|---|
| generated walks, of `for` loops (published) | `gen-proof` / `arrayidx` | 126% | 80% |
| both a `for` and a cursor | `gen-for` / `arrayidx` | 166% | 60% |
| both a tail recursion by hand | `gen` / `arrayidx2` | 171% | 59% |
| generated walks, of loops by hand | `gen-proof` / `arrayidx2` | 175% | 57% |

With the loop the same on both sides the store takes 166% to 171% of the `Array`'s cycles. 126%
is what a user of each sees, and part of it is that the library's walk spares its user a cost the
`for` puts on the `Array`'s.

And over `n`, the share of the other's cycles at each size, startup taken off, in the sixth
round:

| cycles less startup, takes of the other's | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| FlatStore, of `Array` `for` | 146% | 130% | 126% |
| FlatStore, of `Std.HashMap` | 91% | 81% | 78% |
| FlatStore with an own field, of `Array` `for` | 178% | 153% | 150% |
| FlatStore with an own field, of `Std.HashMap` | 111% | 95% | 92% |

The whole-process shares at n = 125000 are 119%, 95%, 132% and 106%: with 59% of the `Array`
process being startup at that size, they mostly measure starting Lean, and the rise from 119% to
126% between n = 125000 and 10⁶ that earlier revisions showed for the first row was the startup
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
pair, allocated once per step. For the `Array` it is the distance between its two rows, 0.909 to
0.653·10⁹ cycles. FlatStore's generated walks keep the cursor out of the `for`'s state, which is
why its row needs no second one: `gen`, with the walks replaced by a hand-written tail recursion,
takes 98% of `gen-proof`'s cycles in this round and 93% to 96% in the five before. The hash map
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
a back-pointer memory out of its vector and puts it back; `own-gen` takes 86% of `own-gen3`'s
cycles, 1.323 against 1.534·10⁹, and `own-gen3` 116% of `own-gen`'s (82% and 122% the round
before).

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

## The churn workload

`Bench/Churn.lean`. The ring frees nothing, so it cannot say what a program that deletes should
be written on. This workload adds objects, deletes them, reuses their slots and reads through
handles that have died, in phases that are each timed on their own.

**Who is compared.** A structure is compared only if it gives memory back when an object is
deleted: the slot or the entry has to be usable by a later insertion. One that does not is doing
less and does not pay for what it leaves out. Its times are printed for reference, and no share
is taken of them.

One kind of object, two `UInt32` fields, so an object is two words of fields in the store. The
driver holds two tables of handles: the first `n` it was given, which it keeps for good, and the
live ones, from which it deletes by swapping the last into the hole, which is what makes the
order of deletion random.

| phase | what it does |
|---|---|
| `prep` | the driver alone: a permutation of `[0, n)` by Fisher-Yates, and the two tables |
| `fill` | inserts `n` |
| `read` | reads each of the `n` live handles once, in the permutation's order |
| `delete` | deletes a random half, one at a time |
| `stale` | probes each of the original `n` handles once, in the permutation's order: half are dead |
| `refill` | inserts `n / 2`, each into a freed slot |
| `mixed` | 16 rounds, each deleting `n / 32`, inserting `n / 32`, and making `n / 16` probes that read both fields and write one, half at a live handle and half at an original one |
| `scan` | reads every live object through the driver's table of live handles |
| `drop` | releases the whole structure |

Why the phases are these:

- **`prep` is not the structure's and is there to be subtracted.** `read` has to touch every
  object once in an order that is not the order of allocation, which was the ring's order and is
  the best case for any layout. A constant stride would do that and the prefetcher would follow
  it, so the order is a permutation, and building it is kept out of the phases that use it. With
  the driver subtracted `prep` is under 0.1 ms for `churn-gen`, `churn-arena1l` and
  `churn-tomb-flat`, which is the check that the drivers are the same code, and 1.6 ms for
  `churn-hashmap`, which makes its map with room for `n` there.
- **`mixed` is sized like the phases before it**, `n / 2` deletions, `n / 2` insertions and `n`
  probes over its 16 rounds, with the live set kept at `n` and about 3% of it turned over a
  round. With `n` probes a round it would have been most of the run.
- **A probe in `mixed` reads and writes**, so a setter is on the path and the checksum pins that
  the write landed.

Every contestant runs the same sequence, from one generator with a fixed seed. An object's key
is the count of insertions and its value is drawn from the generator, so a value cannot be
computed from a handle: a contestant that kept no data would have to replay the generator in
insertion order to print the checksum. (An earlier revision made the value a fixed multiple of
the key, and a review pointed out that most of what was read could then be computed.) The
checksum folds in every value read multiplied by its position among all the probes of the run,
so reading the right objects in the wrong order changes it; the count of dead handles
recognised; and the number of live objects at the end. The ten structures print the same
checksum at every `n`, 12358545911671685627 at n = 10⁶, and the script checks that on every run.
`churn-null` reads no values and has a checksum of its own.

**The published rows**, one variant and one process each:

- **`churn-gen`, FlatStore**: the store `slot_schema` generates. `read` and `scan` use `get2`,
  one liveness test for two fields; `stale` and `mixed` use `if h : alive s p then …` and the
  `U` accessors, one test for two reads and a write. Both are taught in
  [the slot map's page](README.md#one-liveness-test-for-several-accesses).
- **`churn-arena1l`, Build your own**: the structure someone writes who wants deletion, reuse
  and stale handles recognised without a library. It is a slot map written by hand, with no
  theorem. Rust's `thunderdome` and `generational-arena` are this, and that is where the
  variant's name comes from; it frees and reuses single objects and is not an arena in the
  sense of an allocator that only grows. **This row's standard is the best we know how to
  write**, because whoever builds their own chooses the layout, and the aim is for the library
  to be level with it. A slot is three consecutive `UInt32`s in one `Array UInt32`: the
  generation, the key and the value. The free list is a second array. A handle is the slot
  number times 2³² plus the generation, in one `Nat`, as this library's handle is one `Nat`.
  Freeing a slot bumps its generation, as `thunderdome` does. An element of those arrays is a
  scalar and not a heap object (a `UInt32` in an `Array` is not boxed on a 64-bit machine; a
  `UInt64` would be), so an update is an array write and nothing is allocated to insert, delete,
  reuse or probe, which was counted. It holds any two `UInt32`s. It has no case for a slot whose
  generation runs out; the library retires such a slot and proves a retired slot's handles stay
  dead. It is this structure's fourth writing:
  [Build your own, in four writings](#build-your-own-in-four-writings).
- **`churn-hashmap`, `Std.HashMap`**: `Std.HashMap Nat Rec` with an id counter, made with room
  for `n`. A deletion is `erase`, which gives the entry's memory back, and a stale id is a key
  the map does not hold, since an id is never used twice. `read` and `scan` use `getD`. `stale`
  and `mixed` use `m[p]?`, which compiles to a call that returns an `Option`, a heap cell on a
  hit. Its capacity is enough at all three sizes: a review worked out the bucket count and the
  threshold, and the map does not rehash. This row is the container as its user writes it, and
  an entry in it is two heap objects, the bucket's list cell and the record.
- **`churn-tomb-flat`, a flat array of tombstones, not compared**: three `UInt32`s to a slot in
  one array, a word that says alive or dead and the two fields. A handle is an index, a
  deletion writes the word, and no slot is used twice, so it recognises a stale handle without a
  generation and never gives memory back: the array has `2n` slots here for a live set of `n`.
  It is `churn-arena1l` with the generation made a flag and the free list and the reuse taken
  out. It is printed beside the others to show what reclaiming costs on this workload.
- **`churn-null`** is the driver with every store operation removed: the generator, the two
  tables, the swaps and the checksum arithmetic. It is subtracted from each phase of the others.
  It is a lower bound on their drivers and not equal to them: nothing it probes is ever dead,
  so the branch on liveness and the count of misses are missing, and an insertion steps the
  generator without shifting a value out of it. One difference goes the other way and is small:
  it has no value to add up and folds the handle in instead, which costs it a conversion the
  others do not make.

`arrayidx`, a plain `Array` under an index, is not here: it cannot delete.

### Time by phase

`scripts/bench-cycles.sh --rounds 40 --variants "churn-gen churn-arena1l churn-hashmap
churn-tomb-flat churn-null"` takes the published rows; the round below ran those with the six
probes beside them, 40 processes per variant at each of three sizes, the order shuffled inside a
round, the median. ms at n = 10⁶, each phase from the benchmark's own clock:

| n = 10⁶ | `prep` | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | the eight after `prep` | whole process, `task-clock` ms | whole process, cycles ×10⁹ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `churn-gen` | 17.23 | 42.35 | 143.77 | 40.20 | 124.48 | 42.64 | 277.21 | 70.45 | 2.75 | 743.86 | 790.7 | 3.344 |
| `churn-arena1l` | 17.12 | 32.94 | 101.49 | 68.72 | 131.83 | 44.81 | 251.87 | 60.76 | 3.19 | 695.59 | 744.7 | 3.145 |
| `churn-hashmap` | 18.74 | 35.98 | 278.62 | 141.20 | 187.47 | 34.33 | 482.55 | 165.10 | 117.72 | 1442.96 | 1488.5 | 6.304 |
| *below this line: not compared* | | | | | | | | | | | | |
| *`churn-tomb-flat`: does not reclaim; shown for reference, not compared* | 17.20 | 23.27 | 116.51 | 35.39 | 111.23 | 12.07 | 197.05 | 44.73 | 4.18 | 544.44 | 588.0 | 2.485 |
| *`churn-null`: the baseline, not a contestant* | 17.15 | 14.36 | 19.69 | 6.24 | 20.38 | 4.83 | 48.89 | 13.88 | 1.39 | 129.66 | 177.1 | 0.740 |

`churn-tomb-flat` deletes by writing one word, never reuses a slot and only grows. The workload
makes `2n` insertions in all, so that array stops at `2n` slots and is charged nothing for it; a
program that runs long keeps every object it ever made there.

**The column of eight is the phases once each, and that weighting is this benchmark's.** The
phases disagree about who is ahead, so no single figure stands for them; a reader has to weigh
them by what their own program does.

`churn-gen`'s time with `churn-null`'s taken off both sides, as a share of the other's, and in
brackets the other's as a share of `churn-gen`'s. No share is taken of `churn-tomb-flat`:

| `churn-gen`, of | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | the eight |
|---|---|---|---|---|---|---|---|---|---|
| `churn-arena1l` | 151% (66%) | 152% (66%) | 54% (184%) | 93% (107%) | 95% (106%) | 112% (89%) | 121% (83%) | 76% (132%) | 108% (92%) |
| `churn-hashmap` | 129% (77%) | 48% (209%) | 25% (397%) | 62% (161%) | 128% (78%) | 53% (190%) | 37% (267%) | 1% | 47% (214%) |

Over the whole process, cycles with `churn-null`'s taken off, `churn-gen` takes 108% of
`churn-arena1l`'s and 47% of `churn-hashmap`'s, and they take 92% and 214% of its, which is what
the phases added up say.

**Against Build your own the store is about a tenth slower at this size.** It takes 108% of
`churn-arena1l`'s time over the eight phases: much less in `delete` (54%), a little less in
`stale` (93%) and `refill` (95%), and more in `read` (152%), `fill` (151%), `scan` (121%) and
`mixed` (112%). The aim for this row is to be level, and this is the distance from it. The two
are one kind of structure, flat arrays and a generation, one written by hand and one generated
with its theorems.

**One round.** These are 40 processes of one build, and the only round on this code: the driver
and the way a value is made changed in the commit that added the probes, so no earlier round's
times stand beside these. The ring's rows moved by about 5% between rounds with their code
unchanged, so a churn share is good to no better than that, and nothing here says how much
worse.

### What the store loses, and what it lacks

- **`fill`: 151% of Build your own's time and 129% of the hash map's.** Both were made with room
  for `n`. The store has no call that reserves, so each word of each new slot is a write past
  the end of an array, which then grows (the growth path, `Mem.putGrow`). The ring's `build`
  shows the same thing against the same kind of opponent. How much of the 151% is the growth
  and how much is the rest of an allocation has not been separated.
- **`read` and `scan`: 152% and 121% of Build your own's time.** See the counts below.
- **`scan` is not the scan a slot map could have.** The library has no operation that visits
  every live object of a kind, so `scan` follows the driver's table of live handles, which after
  the churn is a random walk over the slots, for every contestant. A walk in slot order would be
  one pass over two flat arrays.
- **Peak memory has not been measured on this code.** An earlier measurement was of earlier
  writings of the opponents and is withdrawn.

A way to reserve and a way to iterate are in [`TODO.md`](../../TODO.md). Neither is done.

### Instructions, cycles and one cache counter

Whole process at n = 10⁶, median of the 40 processes, with `churn-null`'s taken off (its own are
1.803·10⁹ instructions, 0.740·10⁹ cycles and 0.58·10⁶ loads filled from DRAM, the script's
`ls_refills_from_sys.ls_mabresp_lcl_dram`):

| driver off, whole process | instructions ×10⁹ | cycles ×10⁹ | loads filled from DRAM ×10⁶ |
|---|---|---|---|
| `churn-gen` | 1.419 | 2.603 | 8.75 |
| `churn-arena1l` | 1.091 | 2.404 | 7.52 |
| `churn-hashmap` | 1.550 | 5.563 | 15.39 |
| *`churn-tomb-flat`, not compared* | 0.697 | 1.745 | 5.66 |

- Against `churn-arena1l` the store executes 130% of its instructions, takes 108% of its cycles
  and has 116% of its fills from DRAM.
- Against `churn-hashmap` the store executes 92% of its instructions, takes 47% of its cycles
  and has 57% of its fills from DRAM.

So instructions do not rank the contestants as time does. What can be said about why, without
measuring more than was measured:

- **Structure.** The store keeps a class's objects in two arrays, `hdr` and `fld` of a `Table`
  (`FlatStore/MemPrim/Store.lean`): one access reads one word of `hdr`, which holds the
  generation, and two consecutive words of `fld`. `churn-arena1l` keeps the generation beside
  the fields and one access reads three consecutive `UInt32`s of one array. Both are flat, and
  neither allocates to delete or to reuse. A live object of the hash map is a record of its own
  on the heap, reached from a list cell in a bucket.
- **Order.** `read`, `stale`, `mixed` and `scan` visit objects in an order unrelated to the order
  they were allocated in. The ring never did, and there this file withdrew the claim that the
  store's layout showed in its instructions per cycle.
- **The counter.** For the hash map the fills from DRAM and the cycles move the same way and by
  similar amounts. Across the hand-written layouts they move the same way too: the four-array
  writing has 12.14·10⁶ with the driver's off, the two-array one 9.72 and the one-array one
  7.52, in the order of their times (below). It is one counter on one machine, and nothing here
  takes apart the other ways the contestants differ, in instructions, in branches and in what
  they call. Putting the store's header word in its field array is the experiment that would
  say whether that is the distance to `churn-arena1l`, and it has not been made.

**Instructions by phase have not been retaken.** `churn-X-p<k>` runs the first `k` phases of `X`
and leaves the process without releasing anything, so the difference between neighbours is one
phase's instructions. The tables an earlier revision had here were of the driver and the
writings before this round and are withdrawn rather than left beside times they do not match.
The driver is a large part of any such count: its loops are `for`s whose `UInt64` state is
allocated at every step, and `churn-null` executes 1.80 of `churn-gen`'s 3.22·10⁹ instructions
over the whole process, so an instruction figure means nothing until `churn-null`'s is taken
off.

Instructions per object, from the three sizes: 3043.7 for `churn-gen`, 2715.9 for
`churn-arena1l`, 2321.9 for `churn-tomb-flat` and 1624.7 for `churn-null`, each the same on both
stretches, so none of them has a term that grows faster than `n`. `churn-hashmap`'s is 3185 from
125000 to 10⁶ and 3569 from there to 2·10⁶, which is not straight and is not growing like `n²`
either.

### What each contestant allocates

Calls to `lean_alloc_small_object_core` in each phase over `churn-null`'s, at n = 10⁵, counted
exactly by callgrind (`scripts/alloc-count.sh --phases "…" --minus churn-null 100000`). A cell is
good to about ±4, for the reason in that script's header. The published rows:

| phase | operations | `churn-gen` | `churn-arena1l` | `churn-hashmap` | *`churn-tomb-flat`* |
|---|---|---|---|---|---|
| `fill` | 10⁵ insertions | 1 | 4 | 200,003 | 2 |
| `read` | 10⁵ reads | 1 | 0 | −1 | 3 |
| `delete` | 5·10⁴ deletions | 1 | 2 | 1 | 1 |
| `stale` | 10⁵ probes, half live | −1 | 0 | 50,001 | −1 |
| `refill` | 5·10⁴ insertions into freed slots | 2 | 6 | 100,003 | 4 |
| `mixed` | 5·10⁴ each way, 10⁵ probes | 127,089 | 50,071 | 288,571 | 50,036 |
| `scan` | 10⁵ reads | 1 | 0 | 1 | 3 |
| `drop` | | −1 | −1 | −1 | 0 |

The probes:

| phase | operations | `churn-gen-naive` | `churn-arena-rec` | `churn-arena` | `churn-arena2l` | `churn-hashmap-pack` | `churn-tomb` |
|---|---|---|---|---|---|---|---|
| `fill` | 10⁵ insertions | 3 | 100,001 | 5 | 4 | 100,001 | 200,001 |
| `read` | 10⁵ reads | −1 | 1 | 0 | 0 | 0 | 2 |
| `delete` | 5·10⁴ deletions | 1 | 50,002 | 3 | 2 | 2 | 2 |
| `stale` | 10⁵ probes, half live | 100,000 | −1 | −1 | 1 | 50,000 | 0 |
| `refill` | 5·10⁴ insertions into freed slots | 3 | 50,003 | 7 | 4 | 50,002 | 100,001 |
| `mixed` | 5·10⁴ each way, 10⁵ probes | 127,087 | 296,372 | 50,088 | 50,072 | 169,305 | 227,089 |
| `scan` | 10⁵ reads | 1 | 1 | 0 | 1 | 1 | 2 |
| `drop` | | −1 | 0 | 0 | −1 | −1 | 0 |

Every row but `mixed` reads per operation: two cells for a hash-map insertion, one `Option` for
a hash-map hit, a record for every insertion, deletion and reuse of `churn-arena-rec`, and to
within a handful a phase nothing for the store or for any of the flat hand-written layouts.

**The `mixed` row is not a count of what the structures allocate.** Each contestant's loop
carries a different state, so it boxes a different number of `UInt64`s. A review counted, by
caller, 3.00 per pair of probes for `churn-null`, 4.00 for `churn-arena`, 5.39 for
`churn-hashmap` and 5.55 for `churn-gen`, and no function of the store is among the callers; the
flat layouts' 50,0xx is that one extra box per pair and nothing per store operation. So the
times of `mixed` do compare across the columns, with this left in them: `churn-gen` makes 1.55
more allocations per pair than a flat hand-written layout, 7.75·10⁵ at n = 10⁶, estimated at 1%
to 2% of `churn-gen`'s `mixed` and against it. The estimate is the count times an assumed 15 to
25 cycles for an allocation and its release, not a measurement. `churn-arena-rec`'s 296,372 says
its write-back in a probe allocates as well; how many per write has not been taken apart.

`churn-gen-naive`'s 100,000 in `stale` is one small object per probe more than `churn-gen`. The
store's read path cannot allocate, since `alive` is a `Bool` and a getter returns a `UInt32`, and
callgrind puts the allocation in the loop's own body; which value it is has not been pinned down.

Growing an array is not in these tables, since a block that large does not come from the
small-object allocator: over the eight phases at n = 10⁵ and over `churn-null`'s, there are 36
such allocations for `churn-gen`, 34 of them in `fill`, against 2 for `churn-arena1l` and 4 for
`churn-tomb-flat`.

### Over `n`

The eight phases with `churn-null`'s taken off, `churn-gen`'s time as a share of the other's,
and in brackets the other's as a share of its:

| the eight phases, driver off | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| `churn-gen`, of `churn-arena1l` | 128% (78%) | 108% (92%) | 113% (88%) |
| `churn-gen`, of `churn-hashmap` | 60% (168%) | 47% (214%) | 49% (205%) |

**At n = 125000 the store is further behind Build your own**, and why has not been looked into.
Its `read` takes 188% of `churn-arena1l`'s time there and its `scan` 196%, where they take 152%
and 121% at 10⁶ and 170% and 123% at 2·10⁶; its `mixed` 118%, 112% and 113%. `delete` takes less
than `churn-arena1l`'s at every size, 83%, 54% and 78%, and `fill` more, 190%, 151% and 155%.
Against the hash map `fill` and `refill` are the phases it loses at 10⁶ and 2·10⁶, and `fill`
alone at 125000. A phase at the smallest size is 2 to 10 ms, `drop` aside, with a driver of 0.6
to 3 ms in it, so those shares are coarser than the ones at 10⁶.

### Build your own, in four writings

The published row is the fourth way this structure was written here, and each is a variant.
One round, n = 10⁶, the eight phases with `churn-null`'s taken off:

| Build your own's layout | variant | what one access reads | ms | `churn-gen`'s time, of its | its time, of `churn-gen`'s |
|---|---|---|---|---|---|
| a record per slot, `Array Slot`, updated with `modify` | `churn-arena-rec` | a pointer, then a record | 1105.7 | 56% | 180% |
| four parallel arrays of scalars | `churn-arena` | one word from each of three arrays | 650.5 | 94% | 106% |
| generations in one array, key and value interleaved in a second | `churn-arena2l` | one word and two consecutive words | 582.1 | 106% | 95% |
| generation, key and value in one array, three to a slot | `churn-arena1l` | three consecutive words | 565.9 | 108% | 92% |
| (`churn-gen`, for reference) | | one word and two consecutive words | 614.2 | | |

**The first writing** kept one record per slot and updated a slot with
`slots.modify i fun s => { s with … }`. That is the natural writing in Lean and it reads as an
update in place. Counting allocations in a run showed it was not: over `churn-null`, the phase
of 5·10⁴ deletions makes 50,002 allocations and the phase of 5·10⁴ insertions into freed slots
50,003, at n = 10⁵. Every deletion and every reuse allocates a record and releases the old one,
and its count in `mixed` says a probe's write-back allocates too.

Why: `Array.modify` does write a placeholder into the array's cell before it calls the function
it is given, so that the record has one reference left. But the compiler's reset/reuse pass
places its test of the record's reference count as early as it can after the record's last
read, and the write that empties the cell does not mention the record, so the test goes before
it. At that point the array still holds the record and the test always reports it shared. The
generated C has the branch that updates in place, and a first check that saw the branch there
took the structure for correct; no run takes it. A probe file tried five writings: `modify`,
reading the scalars out before `modify`, and emptying the cell by hand with `set!` all
allocate; `Array.swapAt!` does not, because it hands the record over and empties the cell in
one step.

Its instructions are not straight in `n` either: 3460 per object from 125000 to 10⁶ and 3380
from there to 2·10⁶, and from n = 5·10⁵ to 10⁶ its `delete`, `refill` and `mixed` were measured
at 2.5 to 2.6 times the instructions where its other phases take 2.0. That has not been
explained.

**The second** has no record: a slot is one index into `gens`, `links`, `keys` and `vals`. It
allocates nothing to delete or to reuse. **The third and the fourth** move what one access reads
closer together, to two arrays and then to one. The fourth is the store's own way of keeping a
kind's fields next to each other with the header word moved in beside them; the store keeps the
header in a second array. None of the four depends on what the data is. A layout that packs key
and value into one `Nat` was timed in a review and is faster still, and it works only while the
key stays below 2³⁰, as it does here; it is not counted as a way to write the structure and is
not in the repository.

So written by hand, the version that comes to mind first takes 180% of the library's time and
nothing in its source or in the generated C says so; three changes of layout later the best one
takes 92%. It is worth knowing for anyone writing such a structure in Lean: a record update
inside `Array.modify` can allocate every time while looking in place, and the way to find out is
to count allocations (`scripts/alloc-count.sh`).

### The churn's probes

Six variants that are not published rows. Each differs from one of them along one axis. Shares
are of the same round, n = 10⁶, the eight phases with `churn-null`'s taken off.

- **`churn-gen-naive`** is `churn-gen` with only what a first reading of the slot map's page
  gives: a checked getter per field, `alive` as a plain `Bool`, a checked setter. A probe that
  may be dead tests liveness four times where `churn-gen` tests once. It takes 107% of
  `churn-gen`'s time over the eight phases, 655.8 ms against 614.2, and 125% in `stale`, with
  `fill`, `read` and `refill` within 2% either way.
- **`churn-arena-rec`**, **`churn-arena`** and **`churn-arena2l`** are Build your own's first
  three writings, [above](#build-your-own-in-four-writings).
- **`churn-hashmap-pack`** is `churn-hashmap` with the record packed into one `Nat`, so the map
  is `Std.HashMap Nat Nat` and an entry is one heap object and not two; `m[p]?` is left as it
  is. 843.7 ms against 1313.3, and `churn-gen` takes 73% of its time where it takes 47% of the
  plain one's. It says how much of the hash map's time is the second object of an entry. It is
  not what a user of the container writes, and it works only while the key stays at or below
  2³¹ − 1, since the packed value has to stay under 2⁶³ not to become a big number (the bignum
  path). A hash map of `UInt64` would hold any value and box every one.
- **`churn-tomb`** is the tombstone array as `Array (Option Rec)`, a deletion writing `none`: the
  type a user reaches for first. Like `churn-tomb-flat` it reclaims nothing and is not compared.
  933.8 ms against `churn-tomb-flat`'s 414.8; a live entry in it is two heap objects, the
  `Option` and the record, and that is the difference between the two.

### What this workload is not

- **One kind, one size.** The store's size classes do nothing here.
- **No object holds a handle to another.** In a program stale handles mostly come from objects
  that refer to each other; here they come from the driver's table.
- **The live set stays at `n`**, and **probes are uniform**. A program with a hot set keeps it in
  cache under any of the contestants.
- **`2n` insertions in all.** That is why a structure that never reuses a slot is charged
  nothing here: it ends at `2n` slots.
- **`stale` and `drop` are the store's best cases against the hash map by construction**, a
  compare of one word against a failed lookup, and a few arrays against two objects for every
  entry. **`fill` is its worst.**
- **`stale` never probes a slot that has been reused.** It runs before `refill`, so the slot
  behind each dead handle is on the free list and holds no other object. A stale handle to a
  slot that another object now has is probed only in `mixed`, by its probes at original handles.
  In time the two are one compare of a word either way.
- **`mixed` reuses what it just freed.** The free list is empty when a round starts, each round
  deletes `n / 32` and then inserts `n / 32`, so an insertion gets a slot that round freed, about
  750 KB of slots at n = 10⁶ and most likely still in cache. That is a free list's best case, and
  it favours `churn-gen` and `churn-arena1l` over the hash map, whose new id lands wherever it
  hashes. This is read off the code; no run with another order was made.
- **`read` and `stale` use one permutation**, so they walk the slots in the same order and are
  not two independent samples of a random order.
- **The driver that is subtracted is an estimate, and `delete` leans on it most.** `churn-null`'s
  `delete` is 6.24 ms of `churn-gen`'s 40.20. A review found the same driver source in two
  binaries 4 ms apart in `mixed`, with every other phase equal; that is what a different link
  does to it.
- **A hash map is often not the alternative.** A cache with eviction is `mixed`, but it is looked
  up by key, and a slot map does not do that; there the hash map is an index kept beside the
  store.
- **The owning schema is not in it**: with an own field `free` means something else, and that
  is another workload.
- **`drop` and the ring's `free` measure the release and nothing more.** `release`, the function
  both hand the structure to, was checked for that: a probe that releases 3·10⁶ heap objects
  executes the same instructions to within 1.2·10³ whether it uses `release`'s way or another,
  and the `lean_mark_mt` a profile shows is 32,691,127 instructions at every `n` and in a process
  that runs no workload, which is the runtime starting. The measurements are in `release`'s
  docstring in `Bench/Bench.lean`.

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

- **`churn-gen`, `churn-arena1l`, `churn-hashmap`, `churn-tomb-flat`, `churn-null`** are the rows
  of [the churn workload](#the-churn-workload), the fourth shown and not compared and the fifth
  the driver alone. **`churn-gen-naive`, `churn-arena-rec`, `churn-arena`, `churn-arena2l`,
  `churn-hashmap-pack`, `churn-tomb`** are [its probes](#the-churns-probes). `churn-X-p<k>` runs
  `X`'s first `k` phases and leaves the process without releasing anything, for counting a
  phase's allocations or instructions by difference.

And `model`, `hot-slotmap`, `hot-hand`, `hot-hashmap`, `words`, and `churn-slotmap`, which frees
64 slots in a row and takes them straight back, has no opponent and reads no stale handle; the
churn workload replaces it, and it is kept so that old figures can be reproduced. `build` is one function for every `gen` variant, so they differ in `bump` and `sum` only.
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
                                     # the ring's five published rows; the last is the control
./scripts/bench-cycles.sh --rounds 40 \
    --variants "churn-gen churn-arena1l churn-hashmap churn-tomb-flat churn-null"
                                     # the churn's rows; the driver alone is the control
./scripts/bench-cycles.sh --rounds 40 --variants "churn-gen churn-gen-naive churn-hashmap \
    churn-hashmap-pack churn-arena churn-arena-rec churn-arena2l churn-arena1l churn-tomb \
    churn-tomb-flat churn-null"      # the same with the six probes, about 25 minutes
./scripts/alloc-count.sh --phases "churn-gen churn-arena1l churn-hashmap churn-tomb-flat" \
    --minus churn-null 100000        # allocations per phase, counted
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
what those saved: over the whole process `own-gen` went from 4.884 to 3.690·10⁹ instructions at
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
| `gen-proof` | 272.9 | 1.142 | 3.352 | 2.93 | 100% |
| `gen` | 266.2 | 1.116 | 3.049 | 2.73 | 98% |
| `gen-proofmod` | 265.6 | 1.110 | 3.286 | 2.96 | 97% |
| `gen-for` | 361.0 | 1.511 | 4.144 | 2.74 | 132% |
| `own-gen` | 315.8 | 1.323 | 3.690 | 2.79 | 116% |
| `own-gen3` | 366.1 | 1.534 | 4.014 | 2.62 | 134% |
| `arrayidx` | 216.9 | 0.909 | 2.257 | 2.48 | 80% |
| `arrayidx2` | 155.6 | 0.653 | 1.549 | 2.37 | 57% |
| `hashmap` | 330.6 | 1.385 | 3.460 | 2.50 | 121% |
| `hashmap-grow` | 405.0 | 1.700 | 4.098 | 2.41 | 149% |
| `startup` | 29.6 | 0.124 | 0.178 | 1.43 | 11% |

- **Without the generated walks the store takes between a quarter and a third more cycles.**
  `gen-for` is the same store walked with a cursor the user keeps, and it takes 132% of
  `gen-proof`'s cycles (129%, 129%, 132% and 129% in the four rounds before) and 124% of its
  instructions. Two things differ:
  the pair a `for` allocates per step when a cursor sits beside the accumulator, and a liveness
  test per edge that the walk's proof makes unnecessary.
- **Hand-optimizing the loops is worth another 2% to 7%.** `gen` takes 98% of `gen-proof`'s cycles
  (95%, 95%, 96%, 93% and 96% in the five rounds before) on 91% of its instructions.
- **`modifyLabel` saves instructions, and whether it saves cycles is not settled.** `gen-proofmod`
  executes 98% of `gen-proof`'s instructions. Of `gen-proof`'s cycles it took 102% in the first
  round (1.174 against 1.153), 97% in the second (1.100 against 1.134), 96% in the third (1.151
  against 1.195), 97% in the fourth (1.146 against 1.187), 96% in the fifth (1.124 against
  1.172) and 97% in this one (1.110 against 1.142). A row moves by more than that between rounds,
  so the two are reported as level; five rounds of six do lean one way.
- **The one-pass push takes 86% of the three steps' cycles**, `own-gen` against `own-gen3`, on 92%
  of their instructions; 82% the round before.
- **Reserving takes the hash map to 82% of its cycles**, `hashmap` against `hashmap-grow`, on 84%
  of the instructions. All of it is in `build`: 106.0 ms against 178.9, the other three phases
  within a millisecond.
- **Same loops, `gen` against `arrayidx2`**: both walk by tail recursion, and `gen` takes 171% of
  the array's cycles on 197% of its instructions. In the four rounds before it took 166%, 172%,
  168% and 172%, on the same instructions. With the startup taken off both it is 188% of the
  cycles on 209% of the instructions.

**An earlier round**, the one before the generated walks, has the four probes that were not run
again. Its `arrayidx` was 0.932·10⁹ cycles, its `hashmap-grow` 1.688 and its `gen` 1.103, against
0.909, 1.700 and 1.116 above, so the two rounds agree to within 3% on those; the rounds in
between were up to 4% away from it, so read a figure from one round against a figure from another
with that in mind. Its `own-gen` was 2.190 against 1.323 above, and that is not variation: the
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
takes 135% of the array's cycles at n = 125000, 171% at 10⁶ and 179% at 2·10⁶, on 154%, 197% and
203% of its instructions. With the startup taken off both sides the cycles are 211%, 188% and
189%, and the instructions 209% at all three. So the rise with `n` in the whole-process figures
is the fixed startup thinning out, which it does faster for the cheaper process. Earlier
revisions of this file put that rise down to the store's working set leaving the L3 cache
sooner; with the startup off there is no rise to explain, and that explanation is withdrawn.

Instructions are linear in `n` and a per-object slope is exact: 3174.4 for `gen-proof`, 2871.4 for
`gen`, 3108.4 for `gen-proofmod`, 3966.8 for `gen-for`, 3512.6 for `own-gen`, 3836.4 for
`own-gen3`, 1371.4 for `arrayidx2`, 2078.2 for `arrayidx`, 3278.4 for `hashmap`, 3917.0 for
`hashmap-grow`. A slope has no startup in it. **Cycles need not be linear**, so no per-object
cycle figure is quoted. In the earlier round `gen` cost about 964 cycles per object between
n = 125000 and 10⁶ and about 1178 between 10⁶ and 2·10⁶, 22% apart, while `arrayidx2` stayed
within 3%. In the second of the six rounds above `gen` cost 954 per object on both stretches and
`arrayidx2` 534 and 500; in the third, 1021 and 1007 for `gen` and 547 and 515 for `arrayidx2`;
in the fourth, 977 and 966 and 540 and 516; in the fifth, 1001 and 988 and 538 and 514; in the
sixth, 993 and 971 and 538 and 511. So `gen` has been straight in the last five rounds and its
level has moved by up to 7% between them.

🔴 **`gen`'s cycle count is bimodal, and ASLR decides which mode a process gets.** About one process
in three — 15% of the runs at n = 2·10⁶ in the earlier round, more on the other CCX — lands in a code
layout whose front end stalls about 115·10⁶ cycles more.
`setarch -R` collapses the two modes, but into an arbitrary one, so it does not make an A/B fair.
The mode is a property of the process, so repetitions inside one process are one sample.
`arrayidx2` is not bimodal. One consequence: a minimum over runs reports the cost of the luckiest
layout and hides any change that only shifts how often the slow mode happens. Taking the median
of the fast cluster, as the script does, leaves the slow mode out of the figure, which favours a
variant that has one; the script prints how many runs each cluster had, and in the six rounds
above none had any in the slow one.

What those six rounds show instead is the plain store's cycles moving by 5% to 6% from one
build of the benchmark to the next with its instructions unchanged (the table under
[The published rows](#the-published-rows)). That would be the same sensitivity to layout, seen
between binaries rather than between processes, if layout is the cause there, and that has not
been checked.

### Time by phase (Ryzen 7 3700X, one core)

The benchmark reads a clock around each phase and prints the four times; the script takes the
median over the same 40 processes the cycles come from. ms at n = 10⁶, sixth round:

| | `build` | `bump` | `sum` | `free` | the four |
|---|---|---|---|---|---|
| `gen-proof` | 142.85 | 57.20 | 36.50 | 5.40 | 241.95 |
| `gen` | 143.15 | 55.40 | 32.40 | 5.30 | 236.25 |
| `gen-proofmod` | 143.50 | 49.50 | 36.40 | 5.30 | 234.70 |
| `gen-for` | 143.15 | 95.95 | 86.65 | 5.30 | 331.05 |
| `own-gen` | 193.80 | 52.90 | 33.50 | 6.20 | 286.40 |
| `own-gen3` | 243.35 | 53.25 | 33.60 | 6.20 | 336.40 |
| `arrayidx` | 57.35 | 47.35 | 48.40 | 33.75 | 186.85 |
| `arrayidx2` | 57.65 | 29.80 | 12.60 | 25.45 | 125.50 |
| `hashmap` | 105.95 | 59.10 | 59.45 | 75.95 | 300.45 |
| `hashmap-grow` | 178.85 | 59.10 | 59.80 | 76.80 | 374.55 |

These are wall-clock times inside a process pinned to a core, not counters, and a phase is
counted from its own clock reads, so `free` is the release of the structure and nothing else.
This table replaces one taken with a different instrument, the minimum of fifteen runs in three
processes, whose `sum` column also held the release (see the warning under
[The published rows](#the-published-rows)). `hand`, `slotmap`, `direct` and `own` have not been
timed by phase since.

- **`build`: the store takes 249% of the `Array`'s time**, 142.9 ms against 57.4 to 57.7, and
  `build` is a `for` over a range in both and the same function for every `gen` variant. An
  allocation writes a header word and takes a slot off a free list, which is what buys freeing and
  a dead handle staying dead; `arrayidx` pushes a record into an array it made with room, and can
  do neither. The store cannot reserve, so its arrays grow as `build` goes. Against the hash map
  that reserves the store takes 135%, and against the one that grows 80%.
- **`bump`, same loops: `gen` takes 186% of `arrayidx2`'s time**, 55.4 ms against 29.8, on 0.65
  against 0.39·10⁹ instructions. Per edge walked (2·10⁶ of them, callgrind): the
  store's loop is 290 instructions, of which 79 are five out-of-line bounds-checked reads — a
  header and two fields of the edge, a header and the label of the node — 26 are `clearTab` taking
  the table out of the vector, and 185 are inline: the guard, two liveness compares, the address
  arithmetic, decoding tagged words, the write, and putting the table back. The array's loop is
  176, of which 71 are allocating a new node record and freeing the old one, once per edge.
  `gen-proof`, with `label` and `setLabel` where `gen` has `modifyLabel`, takes 57.2 ms, and
  `gen-proofmod` 49.5.
- **`sum`, same loops: `gen` takes 257% of `arrayidx2`'s time**, 32.4 ms against 12.6, on 0.44
  against 0.13·10⁹ instructions. Against `arrayidx`, whose `for` allocates a pair per step, `gen`
  takes 67% and `gen-proof` 75%; `gen-for`, the store with that same `for`, takes 179% of
  `arrayidx`'s `sum`.
- **`free`: the store takes 16% to 21% of the `Array`'s time and 7% of the hash map's.** 5.3 to
  6.2 ms for every store variant, 25.5 and 33.8 for the two `Array` variants, 76 for the hash
  map. The store is a few arrays of words and is released as that many objects; the others
  release a record per node and per edge.
- **Same loops, three phases: `gen` takes 231% of `arrayidx2`'s time and 242% of its
  instructions**, 231.0 ms against 100.1 for `build`, `bump` and `sum`, and 2.81 against
  1.16·10⁹. With `free` it is 188%, 236.3 against 125.5. That is the price of the guarantees with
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
difference in instructions per cycle says. In the sixth round, median of 40 processes, the same
counter read 0.47·10⁶ for `gen-proof`, 0.20·10⁶ for `arrayidx2`, 0.55·10⁶ for `arrayidx` and
1.08·10⁶ for `hashmap`. An access order that is not the allocation order is what
[the churn workload](#the-churn-workload) has, and its counts are there.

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

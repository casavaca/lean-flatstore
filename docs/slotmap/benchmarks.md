# Slot map benchmarks

Two workloads are measured, and they answer different questions.

- **The ring** builds a graph, writes along every edge, reads along every edge and drops the
  graph. It frees no object while it runs. It answers: what do FlatStore's guarantees cost a
  program that does not use them, against an `Array` under an index, which has none of them?
- **The churn** inserts objects, deletes them, reuses their slots and reads through handles that
  have died. It answers: what does a program that does use the guarantees pay, against the same
  structure written by hand and against a hash map?

Every figure here is from one core of a Ryzen 7 3700X at 4.2 GHz, Lean v4.37.0-rc1, each run in
its own process, the median of 40 processes, taken by `scripts/bench-cycles.sh`. A **cycle** is
one tick of the core's clock and an **instruction** is one machine instruction executed; both are
counted over the whole process, kernel included. A phase's ms is the benchmark's own clock, read
before and after the phase.

## The ring

`n` nodes with two edges each. `build` allocates the nodes and hangs the edges on them, `bump`
walks every edge list and adds one to the label at the far end, `sum` reads every node and its
neighbours, and `free` drops the whole structure. Each row is the code a user of that library
would write:

- **`Array` + index, `for` loops** (`arrayidx`): each object a record in an `Array`, a `Nat` index
  for a pointer, an edge list walked by a `for` with a cursor. It cannot free an object or tell a
  stale index from a live one.
- **`Array` + index, loops by hand** (`arrayidx2`): the same with its two reading loops rewritten
  as tail recursions, which is what someone optimizing that code does.
- **FlatStore** (`gen-proof`): the store `slot_schema` generates, its lists walked by the
  generated `walkNext` and `foldNext`.
- **FlatStore, own field** (`own-gen`): the same graph with the edge lists owned
  (`firstEdge : edge?`), built with the generated `pushFirstEdge`.
- **`Std.HashMap`** (`hashmap`): records in a hash map under an id counter, `for` loops, both maps
  made with room for all their entries, as the `Array` rows' arrays are.

**Startup** is what every process spends starting Lean's runtime before the benchmark begins:
0.124·10⁹ cycles and 29.6 ms, the same for every row and for every `n`. The first column below
has it subtracted from both rows before the share is taken.

| n = 10⁶ | cycles, startup off, `Array` `for` = 100% | cycles, whole process | ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 67% | 72% | 155.6 | 0.653 | 1.549 |
| `Array` + index, `for` loops | 100% | 100% | 216.9 | 0.909 | 2.257 |
| **FlatStore** | **130%** | **126%** | 272.9 | 1.142 | 3.352 |
| **FlatStore, own field** | **153%** | **146%** | 315.8 | 1.323 | 3.690 |
| `Std.HashMap` | 161% | 152% | 330.6 | 1.385 | 3.460 |

The phases, in ms:

| n = 10⁶ | `build` | `bump` | `sum` | `free` |
|---|---|---|---|---|
| `Array` + index, loops by hand | 57.7 | 29.8 | 12.6 | 25.5 |
| `Array` + index, `for` loops | 57.4 | 47.4 | 48.4 | 33.8 |
| FlatStore | 142.9 | 57.2 | 36.5 | 5.4 |
| FlatStore, own field | 193.8 | 52.9 | 33.5 | 6.2 |
| `Std.HashMap` | 106.0 | 59.1 | 59.5 | 76.0 |

- **Against the `Array` with `for` loops** FlatStore takes 130% of the cycles. By phase it takes
  249% of the time to build, 121% to write, 75% to read and 16% to drop.
- **Against the `Array` with loops by hand** it takes 193% of the cycles, and more time in every
  phase but `free`: 248%, 192%, 290% and 21%.
- **Against `Std.HashMap`** it takes 81% of the cycles: 135% of the time to build, 97% to write,
  61% to read and 7% to drop.
- **`build` decides the whole figure.** It is 59% of FlatStore's four phases and 31% of the
  `Array` `for` code's. A program that builds once and reads many times is weighted differently.
- **`free` is where the store is cheapest**, 5 ms against 25 to 76: a store is a few large
  arrays, and the others are of the order of `n` small objects.
- **The own-field row** takes 118% of the plain FlatStore row's cycles, and the difference is in
  `build`, 194 ms against 143. Hanging an object on an owned list also writes a word that names
  its owner.

**With both sides' loops written the same way** FlatStore takes more: 177% of the `Array`'s
cycles when both use a `for` and a cursor (`gen-for`, `arrayidx`), 188% when both use a
hand-written tail recursion (`gen`, `arrayidx2`). The 130% is the generated walk against the `for`
loop a user of `Array` writes.

**A percentage here is good to several points and no better.** Measured six times on unchanged
code, with the benchmark relinked in between, the FlatStore row took between 122% and 130% of the
`Array` `for` row's whole-process cycles.

## The churn

One kind of object, two `UInt32` fields. A driver holds a table of handles and runs nine phases,
each timed on its own. Every contestant runs the same operations, from one random-number stream,
and has to reach the same checksum, which is folded from every value read, the number of dead
handles found and the number of objects alive at the end.

| phase | what it does, at size `n` |
|---|---|
| `prep` | driver only: a random permutation and the handle tables |
| `fill` | insert `n` objects |
| `read` | read every live object once, in random order |
| `delete` | delete a random half |
| `stale` | probe each of the original `n` handles once; half are dead and must be recognised |
| `refill` | insert `n / 2`, each into a slot a deletion freed |
| `mixed` | 16 rounds, each deleting `n / 32`, inserting `n / 32` and probing `n / 16` handles, live and stale; a probe that hits writes the value back plus one |
| `scan` | read every live object through the driver's table |
| `drop` | drop the whole structure |

**Who is compared.** A structure is compared only if a deletion gives memory back for a later
insertion to use. One that does not is doing less work, and its figures are shown for reference.

- **FlatStore** (`churn-gen`): the generated store. A probe tests liveness once and reads and
  writes with the proof in hand
  ([how](README.md#one-liveness-test-for-several-accesses)).
- **Build your own** (`churn-arena1l`): the structure someone writes instead of using this
  library, to free objects, reuse their slots and recognise a stale handle: a slot array, a free
  list, and a generation in every slot and every handle. It has no theorems. Rust's crates for
  this are called generational arenas; it is not an allocator that only grows. This row is the
  best general layout we know how to write: generation, key and value in three consecutive words
  of one array.
- **`Std.HashMap`** (`churn-hashmap`): `Std.HashMap Nat Rec` under an id counter, made with room
  for `n`. An id is never reused, so a stale id is simply absent.
- **Tombstones, flat, not compared** (`churn-tomb-flat`): a liveness word, key and value in three
  consecutive words; a deletion clears the liveness word and no slot is ever reused, so its
  memory only grows.
- **Driver alone** (`churn-null`): the **driver** is the random numbers, the handle table and the
  checksum, with every store operation removed. Its time is taken off each phase before a share
  is computed, because it is not the structure's.

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | 42.4 | 143.8 | 40.2 | 124.5 | 42.6 | 277.2 | 70.5 | 2.8 | 743.9 |
| **Build your own** | 32.9 | 101.5 | 68.7 | 131.8 | 44.8 | 251.9 | 60.8 | 3.2 | 695.6 |
| **`Std.HashMap`** | 36.0 | 278.6 | 141.2 | 187.5 | 34.3 | 482.6 | 165.1 | 117.7 | 1443.0 |
| *tombstones, flat: does not reclaim, not compared* | 23.3 | 116.5 | 35.4 | 111.2 | 12.1 | 197.1 | 44.7 | 4.2 | 544.4 |
| *driver alone: the baseline* | 14.4 | 19.7 | 6.2 | 20.4 | 4.8 | 48.9 | 13.9 | 1.4 | 129.7 |

FlatStore's time as a share of the other's, the driver taken off both:

| FlatStore takes, of | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| Build your own | 151% | 152% | 54% | 93% | 95% | 112% | 121% | 76% | 108% |
| `Std.HashMap` | 129% | 48% | 25% | 62% | 128% | 53% | 37% | 1% | 47% |

The eight phases added up, at three sizes:

| FlatStore takes, of | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 128% | 108% | 113% |
| `Std.HashMap` | 60% | 47% | 49% |

- **Against Build your own** FlatStore takes about a tenth more time at 10⁶ objects and above,
  and about a quarter more at 125000. It deletes in 54% of the time; it takes about 150% to fill
  and to read. The aim is to be level with this row.
- **Against `Std.HashMap`** it takes about half the time, and less than that in every phase that
  reads or deletes. It takes more to insert, in `fill` and in `refill`.
- **`fill` is the phase FlatStore loses to both.** The other two are made with room for `n`.
  FlatStore has no operation that reserves room, so every word of a new slot goes down the
  **growth path**, a write past the end of an array that makes the array longer.
- **`scan` is not the scan a slot map could have.** The library has no operation that visits
  every live object of a kind, so `scan` follows the driver's table of handles.
- **The eight phases added up are this benchmark's weighting.** A program weights them its own
  way; the phase columns are the figures to use.

What each structure allocates, counted with `scripts/alloc-count.sh` at n = 10⁵ as calls to the
small-object allocator over the driver's own:

| over the driver | `fill`, 10⁵ inserts | `delete`, 5·10⁴ | `stale`, 10⁵ probes | `refill`, 5·10⁴ inserts |
|---|---|---|---|---|
| FlatStore | 1 | 1 | −1 | 2 |
| Build your own | 4 | 2 | 0 | 6 |
| `Std.HashMap` | 200,003 | 1 | 50,001 | 100,003 |
| tombstones, flat | 2 | 1 | −1 | 4 |

A count is good to ±4. The store, Build your own and the flat tombstones allocate nothing per
operation; the hash map allocates two objects per insertion and one per probe that hits.

### Build your own, in four writings

The Build your own row was written four ways before it was the one above. All four run in this
benchmark and reach the same checksum:

| writing | variant | allocates on a delete or a reuse | FlatStore takes, of its eight phases |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 56% |
| four parallel arrays | `churn-arena` | no | 94% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 106% |
| generation, key and value in one array | `churn-arena1l` | no | 108% |

The first is the writing that comes to mind, `slots.modify i fun s => { s with … }`. It reads as
an update in place and allocates a record on every delete and every reuse, and takes 180% of the
library's time. Nothing in its source shows that; a count of allocations does.

## What these benchmarks do not show

The ring:

- It frees no object, reuses no slot and reads no stale handle.
- Objects are visited in the order they were allocated.
- Every edge list has two edges, so a walk's fixed cost is spread over two steps.
- The whole-process figure is one `build`, one `bump`, one `sum` and one `free`.
- FlatStore grows while it allocates; the other rows reserve their room.

The churn:

- One kind of object, one size, two words.
- No object holds a handle to another.
- The number of live objects stays near `n`, and probes are uniform over them.
- `2n` objects are inserted in all, so a structure that never reuses a slot grows to `2n` and no
  further. In a program that runs longer it keeps growing.
- `mixed` deletes and then inserts in each round, so an insertion reuses a slot freed a moment
  before.
- `stale` runs before `refill`: the dead handles it probes name slots not yet reused. A stale
  handle to a reused slot is probed only in `mixed`.
- `read` and `stale` walk the same permutation.
- The driver's time is an estimate. `churn-null` meets no dead handle, so its loops lack a branch
  the others have. `delete` leans on it most: the driver is 16% of FlatStore's `delete`.
- It has been measured in one run of 40 processes.

## Measuring and reproducing

`scripts/bench-cycles.sh` runs each variant at n = 125000, 10⁶ and 2·10⁶:

- one run per process, the order shuffled within each of the 40 rounds, pinned to one core;
- `perf stat` counts instructions and cycles; the phase times are read from the benchmark's
  output;
- it checks that every variant of a workload prints the same checksum, and stops if one differs;
- it runs `startup`, a variant that does nothing, each round, and reports every share both for
  the whole process and with startup taken off;
- it splits a variant's processes into clusters by front-end stall cycles and reports the median
  of the faster cluster; no variant split in the runs published here;
- when little memory is free it makes the kernel reclaim page cache before the first run.

The last variant named is the control that shares are taken against.

```
lake build
# the ring's rows
scripts/bench-cycles.sh --rounds 40 --variants "gen-proof own-gen hashmap arrayidx2 arrayidx"
# the churn's rows
scripts/bench-cycles.sh --rounds 40 \
  --variants "churn-gen churn-arena1l churn-hashmap churn-tomb-flat churn-null"
# one variant, n = 10⁶, six runs in one process, timed per phase
.lake/build/bin/bench gen-proof 1000000 6
# allocations per phase, counted exactly under callgrind
scripts/alloc-count.sh --phases "churn-gen churn-arena1l churn-hashmap churn-tomb-flat" \
  --minus churn-null 100000
# an instruction-count check that a write still updates the store in place
scripts/check-reuse.sh
```

A variant is one name of `bench`; all of them are listed at the top of `Bench/Bench.lean`. The
workloads are `Bench/Workload.lean` (the ring) and `Bench/Churn.lean` (the churn).

## Probes

A probe is a variant that differs from a published row along one axis, to say what that axis
costs. Each figure is the probe's share of the row it is compared with at n = 10⁶: for the ring,
cycles with startup off; for the churn, the eight phases with the driver off.

| probe | compared with | what differs | takes |
|---|---|---|---|
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 97% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 97% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 136% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 118% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 125% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 107% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 103% |
| `churn-arena` | Build your own | four parallel arrays | 115% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 195% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 64% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 225% |

- **The generated walks are worth a quarter of the ring's cycles**: without them (`gen-for`) the
  store takes 136%. Writing the loops by hand instead of using the walks (`gen`) takes 97%, a
  difference inside what a figure moves by between measurements.
- **The checked accessors alone cost 7% over the churn**, and 25% in `stale`, the phase where
  half the handles are dead.
- **Reserving room is worth a fifth of the hash map's ring**: left to grow it takes 125%.
- **The one-pass push is worth 15% of the own-field row**: the three steps take 118%.
- **The hash map's record costs it a third of the churn**: with the two fields packed into the
  map's value it takes 64%. That writing is possible only for a record this small.

# Slot map benchmarks

Two workloads. **The ring** frees nothing while it runs: it prices FlatStore's guarantees for a
program that does not use them. **The churn** deletes objects, reuses their slots and reads
handles that have died: it prices a program that does use them. One core of a Ryzen 7 3700X,
Lean v4.37.0-rc1, each run in its own process, the median of 40 processes.

**How to read every table here: FlatStore is 100%.** A cell is that row's time as a share of
FlatStore's. Above 100% the row is slower than FlatStore; below 100% it is faster.

## The ring

10⁶ nodes with two edges each. `build` allocates them, `bump` writes along every edge, `sum`
reads along every edge, `free` drops the whole structure.

| n = 10⁶, FlatStore = 100% | `build` | `bump` | `sum` | `free` | **whole** |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 46% | 66% | 50% | 461% | **62%** |
| `Array` + index, `for` loops | 46% | 102% | 195% | 622% | **92%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 139% | 95% | 95% | 117% | **123%** |
| `Std.HashMap` | 77% | 126% | 247% | 1391% | **144%** |

The four phase columns are time. **whole** is the process's cycles, a cycle being one tick of the
core's clock, with the cost of starting Lean's runtime taken off.

- **An `Array` under an index is faster over the whole ring**: 92% with `for` loops, 62% with its
  loops optimized by hand. It builds in 46% of the time. It can free no object.
- **FlatStore reads in half the time of the `for` loops** (195%) and writes level with them
  (102%); the loops by hand read in half of FlatStore's time (50%). **Dropping is its best
  phase**: the `Array` rows and the hash map take 5 to 14 times as long.
- **`Std.HashMap` takes 144%.** It builds faster, 77%, and writes, reads and drops slower.

## The churn

10⁶ objects of two `UInt32` fields, eight phases timed apart: insert, read in random order,
delete half, probe handles of which half are dead, refill the freed slots, a mixed steady state,
scan, drop. **A structure is compared only if a deletion gives memory back for a later insertion
to use.** One that does not is doing less work; its row is shown and not compared.

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 74% | 66% | 176% | 109% | 105% | 75% | 96% | 134% | **90%** |
| `Std.HashMap` | 86% | 230% | 381% | 160% | 77% | 203% | 315% | 8899% | **229%** |
| *tombstones, flat: does not reclaim, not compared* | *37%* | *71%* | *80%* | *84%* | *19%* | *49%* | *63%* | *205%* | *61%* |

Every cell has the benchmark's own driver, its random numbers and handle table, taken off.
**Build your own** is the same structure written by hand, in the best layout we know, with no
theorems.

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 90% | 90% | 87% |
| `Std.HashMap` | 195% | 229% | 218% |

- **Build your own is faster: 90% of FlatStore's time, and 87–90% at the other two sizes.** It
  fills in three quarters of the time and reads in two thirds. FlatStore deletes faster: Build
  your own takes 176% there. The aim is for FlatStore to be level with this row.
- **`Std.HashMap` takes more than twice FlatStore's time**, and more in every phase that reads or
  deletes. It inserts faster, 86% in `fill` and 77% in `refill`.
- **`fill` is the one phase where FlatStore is behind both**, 74% and 86%. Every row is given
  its room before the phase starts, FlatStore through `withCapacity`, so no row there is on the
  **growth path**.

<details>
<summary>What each row is</summary>

The ring, each row the code a user of that library would write:

- **`Array` + index, `for` loops** (`arrayidx`): a record per object in an `Array`, a `Nat` index
  for a pointer, an edge list walked by a `for` with a cursor. It cannot free an object or tell
  a stale index from a live one.
- **`Array` + index, loops by hand** (`arrayidx2`): the same with its two reading loops rewritten
  as tail recursions.
- **FlatStore** (`gen-proof`): the store `slot_schema` generates, made by `withCapacity` with
  room for all its objects, its lists walked by the generated `walkNext` and `foldNext`.
- **FlatStore, own field** (`own-gen`): the edge lists owned (`firstEdge : edge?`) and built with
  the generated `pushFirstEdge`.
- **`Std.HashMap`** (`hashmap`): records under an id counter, `for` loops, both maps made with
  room for all their entries, as the `Array` rows' arrays are.

The churn. Every contestant runs the same operations from one random-number stream and has to
reach the same checksum, folded from the values read, the dead handles found and the live count.

- **FlatStore** (`churn-gen`): the generated store, made with room for `n`. A probe tests
  liveness once and reads and writes with the proof in hand ([how](README.md#one-liveness-test-for-several-accesses)).
- **Build your own** (`churn-arena1l`): what someone writes instead of this library to free
  objects, reuse their slots and recognise a stale handle: a slot array, a free list, and a
  generation in every slot and every handle. Rust's crates for this are called generational
  arenas; it is not an allocator that only grows. The layout is generation, key and value in
  three consecutive words of one array.
- **`Std.HashMap`** (`churn-hashmap`): `Std.HashMap Nat Rec` under an id counter, made with room
  for `n`. An id is never reused, so a stale id is absent.
- **Tombstones, flat** (`churn-tomb-flat`): a liveness word, key and value in three consecutive
  words. A deletion clears the liveness word and no slot is reused, so its memory only grows.
- **Driver alone** (`churn-null`): the random numbers, the handle table and the checksum with
  every store operation removed. Its time is taken off each phase before a share is computed.

`mixed` is 16 rounds, each deleting `n / 32`, inserting `n / 32` and probing `n / 16` handles,
live and stale; a probe that hits writes the value back plus one. `refill` inserts `n / 2`, each
into a slot a deletion freed. `scan` follows the driver's table of handles, because the library
has no operation that visits every live object of a kind.

</details>

<details>
<summary>The measurements in ms, cycles and instructions</summary>

The ring at n = 10⁶. An **instruction** is one machine instruction executed; cycles and
instructions are counted over the whole process. **Startup** is what a process spends starting
Lean's runtime, 0.127·10⁹ cycles and 30.1 ms for every row; **whole** above has it subtracted.

| n = 10⁶ | `build` ms | `bump` ms | `sum` ms | `free` ms | process ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | 59.0 | 29.1 | 12.6 | 24.9 | 156.3 | 0.655 | 1.549 |
| `Array` + index, `for` loops | 58.6 | 45.0 | 49.0 | 33.6 | 216.8 | 0.906 | 2.257 |
| FlatStore | 128.6 | 44.2 | 25.1 | 5.4 | 233.8 | 0.976 | 3.111 |
| FlatStore, own field | 178.8 | 42.0 | 23.8 | 6.3 | 281.1 | 1.174 | 3.532 |
| `Std.HashMap` | 99.5 | 55.8 | 62.1 | 75.1 | 323.8 | 1.353 | 3.460 |

`build` is 63% of FlatStore's four phases and 31% of the `Array` `for` row's, so the whole-ring
figure is mostly the build. The **whole** column at the other sizes, for the four other rows
top to bottom: 56%, 82%, 126% and 128% at n = 125000; 62%, 94%, 124% and 149% at n = 2·10⁶.

The churn at n = 10⁶, ms, before the driver is taken off:

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| FlatStore | 39.2 | 134.3 | 41.8 | 125.0 | 43.2 | 212.4 | 62.5 | 2.7 | 661.1 |
| Build your own | 32.8 | 95.9 | 69.0 | 134.8 | 45.2 | 166.1 | 60.8 | 3.2 | 607.7 |
| `Std.HashMap` | 35.8 | 282.9 | 142.1 | 187.9 | 34.3 | 404.8 | 166.5 | 118.4 | 1372.7 |
| tombstones, flat | 23.5 | 101.7 | 34.7 | 108.4 | 12.2 | 116.9 | 44.6 | 4.1 | 446.1 |
| driver alone | 14.4 | 20.1 | 6.1 | 21.0 | 4.8 | 26.1 | 14.0 | 1.4 | 107.9 |

FlatStore's `drop` is 1.4 ms with the driver off, which is why the hash map's 110 ms is 8130%.

</details>

<details>
<summary>Build your own in four writings, and what each structure allocates</summary>

The Build your own row was written four ways. All four run in the churn and reach the same
checksum.

| writing | variant | allocates on a delete or a reuse | eight phases, FlatStore = 100% |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 189% |
| four parallel arrays | `churn-arena` | no | 110% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 97% |
| generation, key and value in one array | `churn-arena1l` | no | 93% |

The first is the writing that comes to mind, `slots.modify i fun s => { s with … }`. It reads as
an update in place, and it allocates a record on every delete and every reuse. Nothing in its
source shows that; a count of allocations does.

What each published row allocates: calls to the small-object allocator over the driver's own,
counted with `scripts/alloc-count.sh` at n = 10⁵, good to ±4.

| over the driver | `fill`, 10⁵ inserts | `delete`, 5·10⁴ | `stale`, 10⁵ probes | `refill`, 5·10⁴ inserts |
|---|---|---|---|---|
| FlatStore | 0 | 1 | −1 | 1 |
| Build your own | 5 | 3 | −1 | 4 |
| `Std.HashMap` | 200,003 | −1 | 50,000 | 100,003 |
| tombstones, flat | 1 | 1 | −1 | 2 |

FlatStore, Build your own and the flat tombstones allocate nothing per operation. The hash map
allocates two objects per insertion and one per probe that hits.

</details>

<details>
<summary>What these benchmarks do not show</summary>

The ring:

- It frees no object, reuses no slot and reads no stale handle.
- Objects are visited in the order they were allocated.
- Every edge list has two edges, so a walk's fixed cost is spread over two steps.
- The whole figure is one `build`, one `bump`, one `sum` and one `free`.
- Every row is given its room before it builds, so no row pays for growing.
- FlatStore's row uses the generated walks and the `Array` rows do not. With a `for` and a cursor
  on both sides (`arrayidx` against `gen-for`) the `Array` takes 69% of FlatStore's cycles; with
  a hand-written tail recursion on both (`arrayidx2` against `gen`) it takes 67%.

The churn:

- One kind of object, one size, two words. No object holds a handle to another.
- The number of live objects stays near `n`, and probes are uniform over them.
- `2n` objects are inserted in all, so a structure that never reuses a slot grows to `2n` and no
  further. In a program that runs longer it keeps growing.
- `mixed` deletes and then inserts in each round, so an insertion reuses a slot just freed.
- `stale` runs before `refill`, so a stale handle to a reused slot is probed only in `mixed`.
- `read` and `stale` walk the same permutation.
- The driver's time is an estimate: `churn-null` meets no dead handle, so its loops lack a
  branch the others have. `delete` leans on it most, the driver being 22% of FlatStore's.
- The eight phases added up are this benchmark's weighting; a program weighs them its own way.

</details>

<details>
<summary>Probes</summary>

A probe differs from a published row along one axis, to say what that axis costs. Here the row
it is compared with is 100%, at n = 10⁶ (ring: cycles, startup off; churn: eight phases, driver
off).

| probe | compared with (= 100%) | what differs | takes |
|---|---|---|---|
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 93% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 100% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 134% |
| `gen-proof-grow` | FlatStore (ring) | the store starts empty and grows | 105% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 119% |
| `own-gen-grow` | FlatStore, own field | the store starts empty and grows | 106% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 125% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 104% |
| `churn-gen-grow` | FlatStore (churn) | the store starts empty and grows | 100% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 104% |
| `churn-arena` | Build your own | four parallel arrays | 118% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 192% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 63% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 229% |

`gen`'s 93% is its `sum`, which takes 60% of FlatStore's: the hand-written recursion reads two
fields under one liveness test. The checked accessors of `churn-gen-naive` cost 15% in `stale`
and little elsewhere. Starting empty costs FlatStore 8% of the ring's `build` and 14% of the
churn's `fill`, which over the churn's eight phases is half a point; it costs the hash map 74%
of its `build`.

</details>

<details>
<summary>Measuring, reproducing, and how far to trust a percentage</summary>

`scripts/bench-cycles.sh` runs each variant at n = 125000, 10⁶ and 2·10⁶:

- one run per process, the order shuffled within each of the 40 rounds, pinned to one core;
- `perf stat` counts instructions and cycles; phase times are read from the benchmark's output;
- every variant of a workload has to print the same checksum, or the script stops;
- `startup`, a variant that does nothing, runs each round and is subtracted;
- a variant's processes are split into clusters by front-end stall cycles and the faster
  cluster's median is reported; no variant split in the runs published here;
- when little memory is free the script makes the kernel reclaim page cache before the first run.

**A percentage is good to several points and no better.** Six measurements of the ring on
unchanged code, relinked in between, put the `Array` `for` row's share of FlatStore's cycles
over a range of five points. Each workload's figures here are one run of 40 processes; the
probes are a second run at n = 10⁶, with the rows they are compared with measured again in it.

```
lake build
# the ring's rows, then the churn's: every published row, and nothing else; each run's
# last table is this page's table, in percent of the FlatStore row
scripts/bench-cycles.sh
# a probe, at the one size its row is published at, against the row it is compared with
scripts/bench-cycles.sh --ns 1000000 --variants "gen-for gen-proof"
# one variant, n = 10⁶, six runs in one process, timed per phase
.lake/build/bin/bench gen-proof 1000000 6
# allocations per phase, counted exactly under callgrind
scripts/alloc-count.sh --phases "churn-gen churn-arena1l churn-hashmap churn-tomb-flat" \
  --minus churn-null 100000
# an instruction-count check that a write still updates the store in place
scripts/check-reuse.sh
```

Variants: top of `Bench/Bench.lean`. Workloads: `Bench/Workload.lean`, `Bench/Churn.lean`.

</details>

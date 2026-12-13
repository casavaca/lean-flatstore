# Slot map benchmarks

**The ring** builds and walks a graph without freeing individual objects. **The churn**
deletes objects, reuses slots and reads stale handles. We measured both on 2026-12-12
on CPU 6 of a Ryzen 7 3700X with Lean v4.37.0-rc1, using 40 independent processes per
variant and size.

**FlatStore is 100% in the main comparison tables.** A percentage above 100% means the
row took longer than FlatStore. Below 100% means it finished sooner.

## The ring

10⁶ nodes with two edges each. `build` allocates them, `bump` writes along every edge, `sum`
reads along every edge, `free` drops the whole structure.

| n = 10⁶, FlatStore = 100% | `build` | `bump` | `sum` | `free` | **whole** |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 51% | 63% | 47% | 469% | **65%** |
| `Array` + index, `for` loops | 51% | 95% | 183% | 630% | **97%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 150% | 93% | 94% | 116% | **127%** |
| `Std.HashMap` | 86% | 117% | 229% | 1427% | **151%** |

The four phase columns are time. **whole** is the process's cycles, a cycle being one tick of the
core's clock, with the cost of starting Lean's runtime taken off.

- **The hand-written `Array` loops take 65% of FlatStore's cycles.** The `for` version is
  close to FlatStore at 97%. Both build in about half the time. Neither can free an object.
- The `for` version takes 95% of FlatStore's time on `bump` and 183% on `sum`. The hand-written
  version takes 47% on `sum`. Dropping the graph takes FlatStore 5.5 ms and the two arrays
  25.8 and 34.7 ms.
- **`Std.HashMap` takes 151% overall.** It builds faster than FlatStore (86%) and loses on
  every later phase, most of all `free` (1427%). See the [measurements](#measurements) below.

## The churn

10⁶ objects of two `UInt32` fields, eight phases timed apart: insert, read in random order,
delete half, probe handles of which half are dead, refill the freed slots, a mixed steady state,
scan, drop. **A structure is compared only if a deletion gives memory back for a later insertion
to use.** One that does not is doing less work; its row is shown and not compared.

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 87% | 71% | 220% | 107% | 104% | 77% | 91% | 133% | **93%** |
| `Std.HashMap` | 100% | 233% | 486% | 164% | 79% | 207% | 313% | 8317% | **236%** |
| *tombstones, flat: does not reclaim, not compared* | *45%* | *86%* | *103%* | *88%* | *19%* | *52%* | *61%* | *203%* | *67%* |

Every cell has the benchmark's own driver, its random numbers and handle table, taken off.
**Build your own** is the same structure written by hand, in the best layout we know, with no
theorems.

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 89% | 93% | 87% |
| `Std.HashMap` | 188% | 236% | 219% |

- **Build your own takes 93% of FlatStore's time** at 10⁶ objects and 87–89% at the other
  sizes. It leads in `read` (71%), `mixed` (77%) and `fill` (87%). FlatStore has its largest
  advantage in `delete`, where Build your own takes 220%.
- **`Std.HashMap` takes 236% overall** at 10⁶ objects. It is close on `fill` (100%) and ahead
  on `refill` (79%). FlatStore wins every phase that reads or deletes.
- Each row reserves capacity before `fill`. FlatStore still appends the words of each fresh
  slot. Reserving space avoids copying a growing array, while the first writes touch new pages.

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

<a id="measurements"></a>

<details>
<summary>The measurements in ms, cycles and instructions</summary>

The ring at n = 10⁶. The process columns count user and kernel cycles together and
instructions in user space only. They include startup, which took a median of 0.125·10⁹
cycles and 29.9 ms. The **whole** ratios above subtract startup cycles.

| n = 10⁶ | `build` ms | `bump` ms | `sum` ms | `free` ms | process ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | 58.4 | 29.5 | 12.9 | 25.8 | 156.8 | 0.652 | 1.550 |
| `Array` + index, `for` loops | 58.3 | 44.7 | 49.7 | 34.7 | 217.9 | 0.906 | 2.257 |
| FlatStore | 113.8 | 47.2 | 27.1 | 5.5 | 223.9 | 0.931 | 2.713 |
| FlatStore, own field | 170.1 | 44.0 | 25.5 | 6.4 | 276.8 | 1.150 | 3.235 |
| `Std.HashMap` | 97.3 | 55.2 | 62.0 | 78.5 | 323.0 | 1.343 | 3.460 |

`build` accounts for 58.8% of FlatStore's four phases and 31% of the `Array` `for` row's.
The middle half of the 40 build times spans 113.5–114.0 ms for FlatStore and 96.9–97.8 ms
for the hash map.

The **whole** ratios include kernel cycles. To show how much these contribute, the last two
columns give median kernel cycles per process, including startup, in billions.

| Ring | whole at 125000 | whole at 10⁶ | whole at 2·10⁶ | kernel at 10⁶ | kernel at 2·10⁶ |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 57% | 65% | 65% | 0.059 | 0.098 |
| `Array` + index, `for` loops | 86% | 97% | 98% | 0.059 | 0.100 |
| FlatStore | 100% | 100% | 100% | 0.051 | 0.084 |
| FlatStore, own field | 128% | 127% | 127% | 0.058 | 0.096 |
| `Std.HashMap` | 131% | 151% | 155% | 0.101 | 0.181 |

In this run the kernel's share was small and steady at every size. The large-size ratios and
the hash map's build time have been sensitive to memory conditions in earlier runs.

The churn at n = 10⁶, ms, before the driver is taken off:

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| FlatStore | 35.4 | 125.7 | 32.5 | 116.3 | 42.1 | 199.9 | 60.6 | 2.8 | 615.3 |
| Build your own | 32.7 | 94.4 | 64.2 | 123.0 | 43.6 | 159.7 | 56.4 | 3.2 | 577.2 |
| `Std.HashMap` | 35.3 | 269.0 | 134.9 | 178.8 | 34.3 | 389.4 | 160.2 | 113.3 | 1315.2 |
| tombstones, flat | 23.9 | 110.9 | 33.3 | 104.6 | 12.1 | 114.7 | 42.5 | 4.2 | 446.2 |
| driver alone | 14.3 | 18.1 | 5.9 | 19.3 | 4.8 | 23.5 | 13.8 | 1.4 | 101.1 |

Percentages use unrounded phase medians. After subtracting the driver, `drop` takes 1.345 ms
for FlatStore and 111.860 ms for the hash map, giving 8317%.

</details>

<details>
<summary>Build your own in four writings, and what each structure allocates</summary>

The Build your own row was written four ways. All four run in the churn and reach the same
checksum. This table uses the probe run, where `churn-arena1l` took 93% of FlatStore's time.
The main run measured 93% too.

| writing | variant | allocates on a delete or a reuse | eight phases, FlatStore = 100% |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 188% |
| four parallel arrays | `churn-arena` | no | 108% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 97% |
| generation, key and value in one array | `churn-arena1l` | no | 93% |

The first is the writing that comes to mind, `slots.modify i fun s => { s with … }`. It reads as
an update in place, and it allocates a record on every delete and every reuse. Nothing in its
source shows that; a count of allocations does.

What each published row allocates: calls to the small-object allocator over the driver's own,
counted with `scripts/alloc-count.sh` at n = 10⁵, good to ±4.

| over the driver | `fill`, 10⁵ inserts | `delete`, 5·10⁴ | `stale`, 10⁵ probes | `refill`, 5·10⁴ inserts |
|---|---|---|---|---|
| FlatStore | 1 | 1 | −1 | 3 |
| Build your own | 5 | 4 | −1 | 4 |
| `Std.HashMap` | 200,003 | 2 | 49,999 | 100,003 |
| tombstones, flat | 1 | 2 | 0 | 2 |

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
- Every row reserves capacity before filling. First writes still touch new pages.
- FlatStore's row uses the generated walks and the `Array` rows do not. With a `for` and a cursor
  on both sides (`arrayidx` against `gen-for`) the `Array` takes 70% of FlatStore's cycles. With
  a hand-written tail recursion on both (`arrayidx2` against `gen`) it takes 73%.

The churn:

- One kind of object, one size, two words. No object holds a handle to another.
- The number of live objects stays near `n`, and probes are uniform over them.
- `2n` objects are inserted in all, so a structure that never reuses a slot grows to `2n` and no
  further. In a program that runs longer it keeps growing.
- `mixed` deletes and then inserts in each round, so an insertion reuses a slot just freed.
- `stale` runs before `refill`, so a stale handle to a reused slot is probed only in `mixed`.
- `read` and `stale` walk the same permutation.
- The driver's time is an estimate: `churn-null` meets no dead handle, so its loops lack a
  branch the others have. The driver accounts for 18% of FlatStore's `delete` time and about
  half of its `drop` time.
- The eight phases added up are this benchmark's weighting; a program weighs them its own way.

</details>

<details>
<summary>Probes</summary>

A probe differs from a published row along one axis, to say what that axis costs. Here the row
it is compared with is 100%, at n = 10⁶ (ring: cycles, startup off; churn: eight phases, driver
off).

| probe | compared with (= 100%) | what differs | takes |
|---|---|---|---|
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 89% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 96% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 138% |
| `gen-proof-grow` | FlatStore (ring) | the store starts empty and grows | 106% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 114% |
| `own-gen-grow` | FlatStore, own field | the store starts empty and grows | 106% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 126% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 108% |
| `churn-gen-grow` | FlatStore (churn) | the store starts empty and grows | 104% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 104% |
| `churn-arena` | Build your own | four parallel arrays | 116% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 202% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 61% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 230% |

The hand-written recursion in `gen` reads two fields under one liveness test. Its `sum` takes
57% of the generated walk's time. The checked accessors in `churn-gen-naive` add 22% to
`stale` and 8% to the eight phases combined.

Starting empty increased FlatStore's ring `build` time by 10% and churn `fill` by 16%.
The hash map's ring `build` took 77% longer without reservation. These comparisons use
controls from the same probe run. The reserved hash map's `build` was steady between the
main run and the probe run (97.3 and 97.7 ms).

</details>

<details>
<summary>Measuring, reproducing, and how far to trust a percentage</summary>

The main runs of `scripts/bench-cycles.sh` cover n = 125000, 10⁶ and 2·10⁶.

- Each of 40 rounds shuffles the order and runs each case in a fresh process on one core.
- `perf stat` counts instructions and cycles. The benchmark reports phase times.
- The script checks each nonzero checksum against its group at the same size. The driver
  runs in a separate group.
- Each round includes `startup`, an empty workload used to estimate process overhead.
- The script checks for separate clusters of front-end stall cycles. No cases split in
  these runs, so all 40 samples per case contributed to the medians.
- When little memory is free the script asks the kernel to reclaim page cache before the first
  run. For these measurements the temporary allocation was reduced from 10 GiB to 6 GiB to
  stay within available memory. The timed workloads and the analysis were unchanged.

**A percentage is good to several points and no better.** Six measurements of the ring on
unchanged code, relinked in between, put the `Array` `for` row's share of FlatStore's cycles
over a range of five points. Each main run used 40 processes per variant and size.
The probes used a separate run at n = 10⁶ with their controls measured again.

```
lake build
# the ring's rows, then the churn's: every published row, and nothing else; each run's
# last table is this page's table, in percent of the FlatStore row
scripts/bench-cycles.sh --cpu 6 --out main.csv
# The two probe runs include their controls.
scripts/bench-cycles.sh --cpu 6 --ns 1000000 --out ring-probes.csv \
  --variants "gen-proof own-gen hashmap arrayidx2 arrayidx gen gen-proofmod gen-for gen-proof-grow own-gen3 own-gen-grow hashmap-grow"
scripts/bench-cycles.sh --cpu 6 --ns 1000000 --out churn-probes.csv \
  --variants "churn-gen churn-arena1l churn-hashmap churn-tomb-flat churn-gen-naive churn-gen-grow churn-arena2l churn-arena churn-arena-rec churn-hashmap-pack churn-tomb churn-null"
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

# Slot map benchmarks

**The ring** builds and walks a graph without freeing individual objects. **The churn**
deletes objects, reuses slots and reads stale handles. We measured both on 2026-12-29
on CPU 6 of a Ryzen 7 3700X with Lean v4.38.0-rc2, using 40 independent processes per
variant and size.

**FlatStore is 100% in the main comparison tables.** A percentage above 100% means the
row took longer than FlatStore. Below 100% means it finished sooner.

## The ring

10⁶ nodes with two edges each. `build` allocates them, `bump` writes along every edge, `sum`
reads along every edge, `free` drops the whole structure.

| n = 10⁶, FlatStore = 100% | `build` | `bump` | `sum` | `free` | **whole** |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 87% | 79% | 52% | 4280% | **97%** |
| `Array` + index, `for` loops | 87% | 132% | 244% | 6600% | **154%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 215% | 84% | 83% | 100% | **155%** |
| `Std.HashMap` | 149% | 153% | 278% | 14790% | **234%** |

The four phase columns are time. **whole** is the process's cycles, a cycle being one tick of the
core's clock, with the cost of starting Lean's runtime taken off.

- **The hand-written `Array` loops take 97% of FlatStore's cycles, and the `for` version 154%.**
  Neither can free an object.
- The hand-written loops are ahead in `build` (87%), `bump` (79%) and `sum` (52%). FlatStore makes
  up the difference in `free`: it holds a graph in a few blocks of plain bytes and drops them in
  0.5 ms, where the arrays release a record per object, in 21.4 and 33.0 ms.
- **The own field costs its time in `build` (215%)** and is ahead in `bump` and `sum`.
- **`Std.HashMap` takes 234% overall** and is behind in every phase.

The benchmark prints phases to 0.1 ms, so the `free` column, whose 100% is 0.5 ms, is good only to
about 10% of each figure. See the [measurements](#measurements) below.

## The churn

10⁶ objects of two `UInt32` fields, eight phases timed apart: insert, read in random order,
delete half, probe handles of which half are dead, refill the freed slots, a mixed steady state,
scan, drop. **A structure is compared only if a deletion gives memory back for a later insertion
to use.** One that does not is doing less work; its row is shown and not compared.

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 90% | 69% | 363% | 108% | 125% | 101% | 91% | — | **105%** |
| `Std.HashMap` | 104% | 245% | 879% | 177% | 114% | 278% | 361% | — | **285%** |
| *tombstones, flat: does not reclaim, not compared* | *49%* | *69%* | *166%* | *86%* | *25%* | *72%* | *65%* | *—* | *73%* |

Every cell has the benchmark's own driver, its random numbers and handle table, taken off.
**Build your own** is the same structure written by hand, in the best layout we know, with no
theorems. `drop` has no percentage: dropping the store takes no longer than the driver's own drop, so
nothing is left to divide by. The [measurements](#measurements) have it in ms.

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 108% | 105% | 97% |
| `Std.HashMap` | 234% | 285% | 262% |

- **Build your own is level with FlatStore**: 108%, 105% and 97% of its time at the three sizes.
- Phase by phase the two differ. At 10⁶ objects Build your own is well ahead in `read` (69%), and
  ahead in `fill` (90%) and `scan` (91%). FlatStore is ahead in `stale`, `refill` and, by far,
  `delete`, where Build your own takes 363%. `mixed` is even.
- **`Std.HashMap` takes 285% overall** at 10⁶ objects. It is close on `fill` (104%) and behind in
  every other phase.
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
  room for all its objects, its lists walked by the generated `walkNext` and `foldNext`. The two
  edges pushed on each node are written as two `genPushEdge` calls, and `@[store_opt]` on the
  builder replaces them with one `genPushEdge2`, whose theorem the kernel checks
  ([how](../../FlatStore/StoreOpt.lean)).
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
instructions in user space only. They include startup, which took a median of 0.118·10⁹
cycles and 28.1 ms. The **whole** ratios above subtract startup cycles.

| n = 10⁶ | `build` ms | `bump` ms | `sum` ms | `free` ms | process ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | 55.8 | 27.5 | 10.3 | 21.4 | 143.3 | 0.601 | 1.551 |
| `Array` + index, `for` loops | 55.7 | 46.1 | 48.5 | 33.0 | 211.3 | 0.887 | 2.272 |
| FlatStore | 64.0 | 35.0 | 19.9 | 0.5 | 147.3 | 0.617 | 1.835 |
| FlatStore, own field | 137.3 | 29.3 | 16.5 | 0.5 | 212.4 | 0.890 | 2.484 |
| `Std.HashMap` | 95.4 | 53.7 | 55.4 | 74.0 | 306.9 | 1.286 | 3.401 |

`build` accounts for 54% of FlatStore's four phases and 30% of the `Array` `for` row's.
The middle half of the 40 build times spans 62.4–64.3 ms for FlatStore and 94.0–96.3 ms
for the hash map.

The **whole** ratios include kernel cycles. To show how much these contribute, the last two
columns give median kernel cycles per process, including startup, in billions.

| Ring | whole at 125000 | whole at 10⁶ | whole at 2·10⁶ | kernel at 10⁶ | kernel at 2·10⁶ |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 88% | 97% | 99% | 0.063 | 0.101 |
| `Array` + index, `for` loops | 132% | 154% | 157% | 0.064 | 0.103 |
| FlatStore | 100% | 100% | 100% | 0.062 | 0.101 |
| FlatStore, own field | 155% | 155% | 153% | 0.065 | 0.106 |
| `Std.HashMap` | 206% | 234% | 239% | 0.104 | 0.185 |

In this run the kernel's share was small at every size, and steady but for the hash map: one of its
40 processes at 10⁶ spent 2.6·10⁹ cycles in the kernel and one at 2·10⁶ spent 1.1·10⁹, which the
medians leave out. The large-size
ratios and the hash map's build time have been sensitive to memory conditions in earlier runs.

The churn at n = 10⁶, ms, before the driver is taken off:

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| FlatStore | 33.5 | 109.3 | 19.7 | 97.2 | 33.4 | 143.4 | 50.8 | 1.4 | 488.7 |
| Build your own | 31.5 | 80.5 | 56.7 | 103.9 | 40.4 | 144.6 | 47.5 | 3.1 | 508.2 |
| `Std.HashMap` | 34.3 | 245.2 | 128.9 | 157.8 | 37.3 | 366.8 | 148.1 | 105.8 | 1224.2 |
| tombstones, flat | 23.5 | 80.3 | 29.0 | 86.3 | 11.9 | 107.8 | 38.0 | 4.2 | 380.9 |
| driver alone | 13.9 | 15.8 | 5.7 | 18.2 | 4.7 | 18.0 | 13.7 | 1.4 | 91.4 |

Percentages use unrounded phase medians. `drop` takes 1.35 ms for
FlatStore and 1.37 ms for the driver alone, which is why the table above gives it no percentage.

</details>

<details>
<summary>Build your own in four writings, and what each structure allocates</summary>

The Build your own row was written four ways. All four run in the churn and reach the same
checksum. This table uses the probe run, where `churn-arena1l` took 105% of FlatStore's time, as
in the main run.

| writing | variant | allocates on a delete or a reuse | eight phases, FlatStore = 100% |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 283% |
| four parallel arrays | `churn-arena` | no | 119% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 109% |
| generation, key and value in one array | `churn-arena1l` | no | 105% |

The first is the writing that comes to mind, `slots.modify i fun s => { s with … }`. It reads as
an update in place, and it allocates a record on every delete and every reuse. Nothing in its
source shows that; a count of allocations does.

What each published row allocates: calls to the small-object allocator over the driver's own,
counted with `scripts/alloc-count.sh` at n = 10⁵, good to ±10.

| over the driver | `fill`, 10⁵ inserts | `delete`, 5·10⁴ | `stale`, 10⁵ probes | `refill`, 5·10⁴ inserts |
|---|---|---|---|---|
| FlatStore | −3 | −7 | 100,006 | 5 |
| Build your own | 4 | −5 | 6 | 8 |
| `Std.HashMap` | 199,994 | 1 | 50,006 | 99,998 |
| tombstones, flat | −2 | −3 | 6 | 6 |

No operation of FlatStore, Build your own or the flat tombstones allocates. The 100,006 in
FlatStore's `stale` come from the benchmark's `for` loop and not from the store: for each of the
50,000 dead handles the compiled loop builds two pairs to carry its counters to the next step. The
other rows' loops reuse the pairs they have. It is time charged to FlatStore's `stale`. The hash map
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
  on both sides (`arrayidx` against `gen-for`) the `Array` takes 102% of FlatStore's cycles. With
  a hand-written tail recursion on both (`arrayidx2` against `gen`) it takes 118%.

The churn:

- One kind of object, one size, two words. No object holds a handle to another.
- The number of live objects stays near `n`, and probes are uniform over them.
- `2n` objects are inserted in all, so a structure that never reuses a slot grows to `2n` and no
  further. In a program that runs longer it keeps growing.
- `mixed` deletes and then inserts in each round, so an insertion reuses a slot just freed.
- `stale` runs before `refill`, so a stale handle to a reused slot is probed only in `mixed`.
- `read` and `stale` walk the same permutation.
- The driver's time is an estimate: `churn-null` meets no dead handle, so its loops lack a
  branch the others have. The driver accounts for 29% of FlatStore's `delete` time and
  all of its `drop` time.
- The eight phases added up are this benchmark's weighting; a program weighs them its own way.

</details>

<details>
<summary>Probes</summary>

A probe differs from a published row along one axis, to say what that axis costs. Here the row
it is compared with is 100%, at n = 10⁶ (ring: cycles, startup off; churn: eight phases, driver
off).

| probe | compared with (= 100%) | what differs | takes |
|---|---|---|---|
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 82% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 91% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 150% |
| `gen-proof-grow` | FlatStore (ring) | the store starts empty and grows | 116% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 108% |
| `own-gen-grow` | FlatStore, own field | the store starts empty and grows | 113% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 128% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 107% |
| `churn-gen-grow` | FlatStore (churn) | the store starts empty and grows | 103% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 104% |
| `churn-arena` | Build your own | four parallel arrays | 113% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 269% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 58% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 250% |

The hand-written recursion in `gen` reads two fields under one liveness test. Its `bump` takes
52% of the generated walk's time and its `sum` 77%. The checked accessors in `churn-gen-naive` add
7% to `stale`, 14% to `mixed` and 7% to the eight phases combined.

Starting empty increased FlatStore's ring `build` time by 31% and churn `fill` by 50%.
The hash map's ring `build` took 78% longer without reservation. These comparisons use
controls from the same probe run. The reserved hash map's `build` was steady between the
main run and the probe run (95.4 and 94.4 ms).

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
  these runs.
- A run whose instruction count is more than 5% from its case's median is left out. That was one
  run of `arrayidx` in the ring's probe run; every other case has its 40 samples.
- When little memory is free the script asks the kernel to reclaim page cache before the first
  run. It did so once here, and free memory went from 2.0 to 10.2 GiB.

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

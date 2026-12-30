# Slot map benchmarks

**The ring** builds and walks a graph without freeing individual objects. **The churn**
deletes objects, reuses slots and reads stale handles. We measured both on 2026-12-30
on CPU 6 of a Ryzen 7 3700X with Lean v4.38.0-rc2, using 40 independent processes per
variant and size.

**FlatStore is 100% in the main comparison tables.** A percentage above 100% means the
row took longer than FlatStore. Below 100% means it finished sooner.

## The ring

10⁶ nodes with two edges each. `build` allocates them, `bump` writes along every edge, `sum`
reads along every edge, `free` drops the whole structure.

| n = 10⁶, FlatStore = 100% | `build` | `bump` | `sum` | `free` | **whole** |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 93% | 119% | 55% | 3650% | **112%** |
| `Array` + index, `for` loops | 93% | 194% | 279% | 5433% | **179%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 229% | 124% | 94% | 100% | **181%** |
| `Std.HashMap` | 154% | 244% | 299% | 12583% | **271%** |

The four phase columns are time. **whole** is the process's cycles, a cycle being one tick of the
core's clock, with the cost of starting Lean's runtime taken off.

- **The hand-written `Array` loops take 112% of FlatStore's cycles, and the `for` version 179%.**
  Neither can free an object.
- The hand-written loops are ahead in `build` (93%) and `sum` (55%), and FlatStore in `bump` and
  `free`. FlatStore holds a graph in a few blocks of plain bytes and drops them in 0.6 ms, where
  the arrays release a record per object, in 21.9 and 32.6 ms.
- **The own field costs its time in `build` (229%).** Its walks do not use `walkNext` and
  `foldNext`. `bump` takes 124% of FlatStore's time and `sum` 94%.
- **`Std.HashMap` takes 271% overall** and is behind in every phase.

The benchmark prints phases to 0.1 ms, so the `free` column, whose 100% is 0.6 ms, is good only to
about 10% of each figure. See the [measurements](#measurements) below.

## The churn

10⁶ objects of two `UInt32` fields, eight phases timed apart: insert, read in random order,
delete half, probe handles of which half are dead, refill the freed slots, a mixed steady state,
scan, drop. **A structure is compared only if a deletion gives memory back for a later insertion
to use.** One that does not is doing less work; its row is shown and not compared.

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 147% | 69% | 358% | 110% | 125% | 101% | 91% | — | **107%** |
| `Std.HashMap` | 152% | 244% | 855% | 177% | 98% | 278% | 359% | — | **288%** |
| *tombstones, flat: does not reclaim, not compared* | *73%* | *69%* | *162%* | *87%* | *25%* | *71%* | *65%* | *—* | *74%* |

Every cell has the benchmark's own driver, its random numbers and handle table, taken off.
**Build your own** is the same structure written by hand, in the best layout we know, with no
theorems. `drop` has no percentage: dropping the store takes no longer than the driver's own drop, so
nothing is left to divide by. The [measurements](#measurements) have it in ms.

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 119% | 107% | 98% |
| `Std.HashMap` | 244% | 288% | 264% |

- **Build your own is level with FlatStore at the two larger sizes**: 119%, 107% and 98% of its time at the three sizes.
- Phase by phase the two differ. At 10⁶ objects Build your own is well ahead in `read` (69%), and
  ahead in `scan` (91%). FlatStore is ahead in `fill`, `stale`, `refill` and, by far,
  `delete`, where Build your own takes 358%. `mixed` is even.
- **`Std.HashMap` takes 288% overall** at 10⁶ objects. It is close on `refill` (98%) and behind in
  every other phase.
- **`fill` is the least repeatable phase.** It is mostly first writes to new pages, so it depends on
  the state of the machine's memory: FlatStore's took 33.5 ms on 2026-12-29 and 27.0 ms here, where
  the program measured on that day takes 27.8 ms too.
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
instructions in user space only. They include startup, which took a median of 0.115·10⁹
cycles and 27.5 ms. The **whole** ratios above subtract startup cycles.

| n = 10⁶ | `build` ms | `bump` ms | `sum` ms | `free` ms | process ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | 58.4 | 27.9 | 10.4 | 21.9 | 146.4 | 0.610 | 1.551 |
| `Array` + index, `for` loops | 58.1 | 45.6 | 52.3 | 32.6 | 216.6 | 0.902 | 2.272 |
| FlatStore | 62.8 | 23.5 | 18.8 | 0.6 | 133.5 | 0.556 | 1.707 |
| FlatStore, own field | 143.9 | 29.1 | 17.7 | 0.6 | 219.6 | 0.914 | 2.484 |
| `Std.HashMap` | 96.7 | 57.5 | 56.0 | 75.5 | 313.9 | 1.308 | 3.402 |

`build` accounts for 59% of FlatStore's four phases and 31% of the `Array` `for` row's.
The middle half of the 40 build times spans 61.3–63.7 ms for FlatStore and 95.8–98.2 ms
for the hash map.

The **whole** ratios include kernel cycles. To show how much these contribute, the last two
columns give median kernel cycles per process, including startup, in billions.

| Ring | whole at 125000 | whole at 10⁶ | whole at 2·10⁶ | kernel at 10⁶ | kernel at 2·10⁶ |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 103% | 112% | 116% | 0.060 | 0.098 |
| `Array` + index, `for` loops | 155% | 179% | 184% | 0.061 | 0.101 |
| FlatStore | 100% | 100% | 100% | 0.059 | 0.098 |
| FlatStore, own field | 186% | 181% | 181% | 0.062 | 0.103 |
| `Std.HashMap` | 239% | 271% | 300% | 0.101 | 0.360 |

The kernel's share was small and steady except for the hash map at 2·10⁶, whose processes spent
0.33 to 0.56·10⁹ cycles in the kernel. **Read its 300% at that size with care**: it depends on
the state of the machine's memory. The ring's main run was taken twice for this reason, and the
second is the one shown. In the first the hash map spent a median of 0.709·10⁹ kernel cycles at
2·10⁶ and took 336%; every other share was within 2.1 points of the ones here. On 2026-12-29 it spent
0.185·10⁹ and took 239% of a slower FlatStore.

The churn at n = 10⁶, ms, before the driver is taken off:

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| FlatStore | 27.0 | 110.0 | 20.2 | 97.1 | 33.5 | 144.1 | 51.1 | 1.6 | 484.5 |
| Build your own | 33.0 | 81.1 | 57.5 | 104.6 | 40.7 | 144.9 | 47.8 | 3.8 | 513.4 |
| `Std.HashMap` | 33.7 | 245.5 | 129.3 | 158.0 | 32.9 | 367.9 | 148.5 | 106.6 | 1222.2 |
| tombstones, flat | 23.5 | 80.5 | 29.2 | 86.7 | 11.9 | 108.2 | 38.0 | 5.0 | 382.9 |
| driver alone | 14.1 | 15.8 | 5.8 | 18.2 | 4.7 | 18.3 | 13.5 | 1.7 | 92.0 |

Percentages use unrounded phase medians. `drop` takes 1.61 ms for
FlatStore and 1.65 ms for the driver alone, which is why the table above gives it no percentage.

</details>

<details>
<summary>Build your own in four writings, and what each structure allocates</summary>

The Build your own row was written four ways. All four run in the churn and reach the same
checksum. This table uses the probe run, where `churn-arena1l` took 107% of FlatStore's time, as
in the main run.

| writing | variant | allocates on a delete or a reuse | eight phases, FlatStore = 100% |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 289% |
| four parallel arrays | `churn-arena` | no | 121% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 112% |
| generation, key and value in one array | `churn-arena1l` | no | 107% |

The first is the writing that comes to mind, `slots.modify i fun s => { s with … }`. It reads as
an update in place, and it allocates a record on every delete and every reuse. Nothing in its
source shows that; a count of allocations does.

What each published row allocates: calls to the small-object allocator over the driver's own,
counted with `scripts/alloc-count.sh` at n = 10⁵, good to ±10.

| over the driver | `fill`, 10⁵ inserts | `delete`, 5·10⁴ | `stale`, 10⁵ probes | `refill`, 5·10⁴ inserts |
|---|---|---|---|---|
| FlatStore | 1 | 5 | 100,002 | 1 |
| Build your own | 8 | −1 | 6 | 0 |
| `Std.HashMap` | 200,002 | −3 | 50,006 | 99,998 |
| tombstones, flat | −2 | 1 | 2 | 6 |

No operation of FlatStore, Build your own or the flat tombstones allocates. The 100,002 in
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
  on both sides (`arrayidx` against `gen-for`) the `Array` takes 108% of FlatStore's cycles. With
  a hand-written tail recursion on both (`arrayidx2` against `gen`) it takes 123%.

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
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 92% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 95% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 165% |
| `gen-proof-grow` | FlatStore (ring) | the store starts empty and grows | 118% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 126% |
| `own-gen-grow` | FlatStore, own field | the store starts empty and grows | 113% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 127% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 107% |
| `churn-gen-grow` | FlatStore (churn) | the store starts empty and grows | 103% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 104% |
| `churn-arena` | Build your own | four parallel arrays | 113% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 269% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 58% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 250% |

The hand-written recursion in `gen` reads two fields under one liveness test. Its `bump` takes
78% of the generated walk's time and its `sum` 82%. With `modifyLabel` in the body (`gen-proofmod`)
the generated walk's `bump` is level with it, 18.0 against 18.3 ms. The checked accessors in `churn-gen-naive` add
8% to `stale`, 13% to `mixed` and 7% to the eight phases combined.

The `build` of `own-gen` and of `own-gen3` takes 5% and 27% more time than on 2026-12-29, with the same
number of instructions. That day's program and this one, run alternately, show the same gap, and the
slower one spends more cycles waiting for instructions to be fetched. The likely cause is where the
linker put the code, so the 126% of `own-gen3`, which was 108% then, is not all the cost of its writing.

Starting empty increased FlatStore's ring `build` time by 30% and churn `fill` by 76%.
The hash map's ring `build` took 77% longer without reservation. These comparisons use
controls from the same probe run. The reserved hash map's `build` was steady between the
main run and the probe run (96.7 and 95.6 ms).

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
- A run whose instruction count is more than 5% from its case's median is left out. There was
  none: every case has its 40 samples.
- When little memory is free the script asks the kernel to reclaim page cache before the first
  run.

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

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
| `Array` + index, loops by hand | 51% | 83% | 45% | 480% | **69%** |
| `Array` + index, `for` loops | 51% | 100% | 175% | 634% | **97%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 146% | 96% | 94% | 117% | **126%** |
| `Std.HashMap` | 180% | 118% | 201% | 1449% | **203%** |

The four phase columns are time. **whole** is the process's cycles, a cycle being one tick of the
core's clock, with the cost of starting Lean's runtime taken off.

- **The hand-written `Array` loops take 69% of FlatStore's cycles.** The `for` version is
  close to FlatStore at 97%. Both build in about half the time. Neither can free an object.
- The `for` version matches FlatStore on `bump` and takes 175% on `sum`. The hand-written
  version takes 45% on `sum`. Dropping the graph takes FlatStore 5.4 ms and the two arrays
  25.9 and 34.2 ms.
- **`Std.HashMap` takes 203% overall.** Its build time varied widely with time spent in the
  kernel. See the [measurements](#measurements) below.

## The churn

10⁶ objects of two `UInt32` fields, eight phases timed apart: insert, read in random order,
delete half, probe handles of which half are dead, refill the freed slots, a mixed steady state,
scan, drop. **A structure is compared only if a deletion gives memory back for a later insertion
to use.** One that does not is doing less work; its row is shown and not compared.

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 81% | 69% | 257% | 106% | 112% | 77% | 93% | 135% | **93%** |
| `Std.HashMap` | 97% | 240% | 582% | 168% | 87% | 209% | 338% | 8232% | **244%** |
| *tombstones, flat: does not reclaim, not compared* | *40%* | *84%* | *119%* | *90%* | *22%* | *53%* | *66%* | *203%* | *68%* |

Every cell has the benchmark's own driver, its random numbers and handle table, taken off.
**Build your own** is the same structure written by hand, in the best layout we know, with no
theorems.

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 88% | 93% | 86% |
| `Std.HashMap` | 179% | 244% | 232% |

- **Build your own takes 93% of FlatStore's time** at 10⁶ objects and 86–88% at the other
  sizes. It leads in `read` (69%), `mixed` (77%) and `fill` (81%). FlatStore has its largest
  advantage in `delete`, where Build your own takes 257%.
- **`Std.HashMap` takes 244% overall** at 10⁶ objects. It is close on `fill` (97%) and ahead
  on `refill` (87%). FlatStore wins every phase that reads or deletes.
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
instructions in user space only. They include startup, which took a median of 0.128·10⁹
cycles and 30.5 ms. The **whole** ratios above subtract startup cycles.

| n = 10⁶ | `build` ms | `bump` ms | `sum` ms | `free` ms | process ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|---|---|
| `Array` + index, loops by hand | 60.6 | 38.6 | 12.7 | 25.9 | 168.1 | 0.703 | 1.549 |
| `Array` + index, `for` loops | 60.7 | 46.6 | 49.9 | 34.2 | 223.1 | 0.929 | 2.256 |
| FlatStore | 117.8 | 46.4 | 28.5 | 5.4 | 230.2 | 0.957 | 2.814 |
| FlatStore, own field | 171.8 | 44.4 | 26.9 | 6.3 | 280.4 | 1.169 | 3.234 |
| `Std.HashMap` | 212.1 | 54.5 | 57.3 | 78.2 | 433.5 | 1.810 | 3.460 |

`build` accounts for 59.5% of FlatStore's four phases and 32% of the `Array` `for` row's.
The middle half of the 40 build times spans 115.5–120.2 ms for FlatStore and 190.3–236.2 ms
for the hash map.

The **whole** ratios include kernel cycles. To show how much these contribute, the last two
columns give median kernel cycles per process, including startup, in billions.

| Ring | whole at 125000 | whole at 10⁶ | whole at 2·10⁶ | kernel at 10⁶ | kernel at 2·10⁶ |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 62% | 69% | 91% | 0.061 | 0.555 |
| `Array` + index, `for` loops | 84% | 97% | 122% | 0.062 | 0.544 |
| FlatStore | 100% | 100% | 100% | 0.054 | 0.110 |
| FlatStore, own field | 126% | 126% | 144% | 0.061 | 0.446 |
| `Std.HashMap` | 128% | 203% | 313% | 0.567 | 2.919 |

At 2·10⁶ the `Array` `for` row used slightly fewer user cycles than FlatStore (1.641 vs
1.693 billion). Its higher kernel cost reverses the order for **whole**. The large-size
ratios and the hash map's build time are particularly sensitive to memory conditions.

The churn at n = 10⁶, ms, before the driver is taken off:

| n = 10⁶, ms | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | eight phases |
|---|---|---|---|---|---|---|---|---|---|
| FlatStore | 37.2 | 117.9 | 27.1 | 108.3 | 38.5 | 191.3 | 55.7 | 2.7 | 578.7 |
| Build your own | 33.0 | 87.0 | 60.3 | 113.9 | 42.4 | 151.7 | 52.7 | 3.2 | 544.3 |
| `Std.HashMap` | 36.4 | 259.3 | 129.1 | 169.6 | 34.0 | 376.6 | 154.8 | 110.5 | 1270.4 |
| tombstones, flat | 23.6 | 102.2 | 31.2 | 99.0 | 12.2 | 111.2 | 41.3 | 4.1 | 424.9 |
| driver alone | 14.5 | 17.0 | 5.9 | 18.9 | 4.8 | 21.4 | 14.0 | 1.4 | 97.9 |

Percentages use unrounded phase medians. After subtracting the driver, `drop` takes 1.325 ms
for FlatStore and 109.075 ms for the hash map, giving 8232%.

</details>

<details>
<summary>Build your own in four writings, and what each structure allocates</summary>

The Build your own row was written four ways. All four run in the churn and reach the same
checksum. This table uses the probe run, where `churn-arena1l` took 94% of FlatStore's time.
The main run measured 93%.

| writing | variant | allocates on a delete or a reuse | eight phases, FlatStore = 100% |
|---|---|---|---|
| a record per slot, updated with `Array.modify` | `churn-arena-rec` | once each | 192% |
| four parallel arrays | `churn-arena` | no | 112% |
| generations in one array, key and value interleaved in another | `churn-arena2l` | no | 98% |
| generation, key and value in one array | `churn-arena1l` | no | 94% |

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
  on both sides (`arrayidx` against `gen-for`) the `Array` takes 71% of FlatStore's cycles. With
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
  branch the others have. The driver accounts for 22% of FlatStore's `delete` time and about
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
| `gen` | FlatStore (ring) | edge lists walked by a hand-written tail recursion, two fields read under one test | 90% |
| `gen-proofmod` | FlatStore (ring) | the write is one `modifyLabel` instead of a read and a `setLabel` | 97% |
| `gen-for` | FlatStore (ring) | no generated walk: a `for` with a cursor the user keeps | 137% |
| `gen-proof-grow` | FlatStore (ring) | the store starts empty and grows | 158% |
| `own-gen3` | FlatStore, own field | a push written as `take`, `newInto` and `put` instead of `pushFirstEdge` | 116% |
| `own-gen-grow` | FlatStore, own field | the store starts empty and grows | 157% |
| `hashmap-grow` | `Std.HashMap` (ring) | the maps start empty and grow | 115% |
| `churn-gen-naive` | FlatStore (churn) | a checked getter and setter per field, no proof passed on | 108% |
| `churn-gen-grow` | FlatStore (churn) | the store starts empty and grows | 102% |
| `churn-arena2l` | Build your own | key and value interleaved in a second array | 105% |
| `churn-arena` | Build your own | four parallel arrays | 119% |
| `churn-arena-rec` | Build your own | a record per slot, updated with `Array.modify` | 205% |
| `churn-hashmap-pack` | `Std.HashMap` (churn) | the record packed into one `Nat`; needs keys below 2³¹ | 59% |
| `churn-tomb` | tombstones, flat | `Array (Option Rec)`: two heap objects per live entry | 231% |

The hand-written recursion in `gen` reads two fields under one liveness test. Its `sum` takes
53% of the generated walk's time. The checked accessors in `churn-gen-naive` add 20% to
`stale` and 8% to the eight phases combined.

Starting empty increased FlatStore's ring `build` time by 99% and churn `fill` by 15%.
The hash map's ring `build` took 22% longer without reservation. These comparisons use
controls from the same probe run. The reserved hash map's `build` alone varied from
212.1 ms in the main run to 356.6 ms in the probe run, with median kernel cycles rising
from 0.567 to 1.142 billion.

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

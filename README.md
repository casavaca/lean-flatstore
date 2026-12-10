# FlatStore

FlatStore is an attempt to work on memory directly from Lean code, the way C does: objects laid out
as words in flat memory, found by computing an address, read and written in place — but in plain
Lean, so that every operation comes with a theorem about the code that actually runs.

The memory is a growable array of machine words, written and read by address, with the laws of
reading and writing proved. A word holds a value below `2^63` directly; a larger value still works,
as a Lean big number that is allocated, which is slower — the **bignum path**, which a program
does not reach unless a field's own value has its top bit set. Code that holds the only reference to a
memory changes it in place rather than copying it.

## Structures

On this memory FlatStore implements:

- **[Slot map](docs/slotmap/README.md)** — a heap of typed objects with handles, similar to Rust's
  `slotmap`: create, read, write and free objects, with a theorem for every operation. Two
  benchmarks are published, and they answer different questions.

  **The ring** builds a graph of 10⁶ nodes, writes along every edge, reads along every edge and
  drops the whole structure, and frees nothing on the way. It prices what the store's guarantees
  cost a program that does not use them. Each library written the way its user would write it and
  the process's startup taken off, FlatStore takes about **130% of the cycles** of records in an
  `Array` under an index walked with `for` loops, and about **193%** of the same `Array` code with
  its loops optimized by hand; neither `Array` version can free an object or tell a stale index
  from a live one. It takes about **81% of the cycles** of a `Std.HashMap` that reserves its
  capacity. Seen from the other side, the two `Array` versions take 77% and 52% of FlatStore's
  cycles and the hash map 124%. A schema with a field that owns what it points at is roughly
  level with the hash map. Most of FlatStore's time is building the graph, 2.5 times the
  `Array`'s, and dropping it is where it is cheapest, about 5 ms against the `Array`'s 34 and the
  hash map's 76.

  **The churn** inserts 10⁶ objects, reads them in random order, deletes half, probes handles of
  which half have died, reuses the freed slots, and then mixes all of that, each phase timed on
  its own. It prices a program that does use the guarantees. A structure is compared in it only
  if it gives memory back when an object is deleted, so that a later insertion can use the room;
  one that does not is doing less and is not compared. Two are: **Build your own**, the same
  structure written by hand without the library, a slot array, a free list and a generation in
  every handle, with no theorem about any of it, in the best layout we know how to write; and a
  `Std.HashMap`. (Rust's crates for the first are called generational arenas. It frees and
  reuses single objects; it is not an allocator that only grows.)

  With the driver's own time taken off, at n = 10⁶ and over the eight phases added up, FlatStore
  takes about **108% of Build your own's time**, which takes about 92% of FlatStore's. It is
  about 113% at n = 2·10⁶ and about 128% at n = 125000, so the library is a tenth or so slower
  than the best hand-written structure we could write and further behind when the structure is
  small. The aim is to be level with it. What the library offers beside a speed of that order is
  a theorem for every operation, and the first version of Build your own that comes to mind, a
  record per slot, takes 180% of the library's time. FlatStore takes about **47% of the hash
  map's time**, which takes about 214% of FlatStore's. Filling is the phase it loses to both,
  151% and 129% of their time, partly because they reserve their room and FlatStore has no way
  to. The phases do not add up to one figure a reader can use; how they weigh is the reader's
  program's business.

  A ring figure moves by a few points from one round of measurement to the next, and the churn
  has been measured in one round. The tables, each phase on its own, what each row is, what each
  workload leaves out and how it was measured are in
  [the slot map's page](docs/slotmap/README.md#performance).

## Using it

Add FlatStore to your project's `lakefile.lean`:

```lean
require flatstore from git "https://github.com/casavaca/lean-flatstore" @ "main"
```

or to `lakefile.toml`:

```toml
[[require]]
name = "flatstore"
git = "https://github.com/casavaca/lean-flatstore"
rev = "main"
```

Then `import FlatStore`. Use the Lean version in this repository's `lean-toolchain`.

## What is trusted

Only Lean. The library is ordinary Lean code, with no `unsafe`, `implemented_by`, `extern` or C:
the definitions the theorems are about are the definitions that run. The theorems use no axioms
beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). How the memory
underneath is built from a plain `Array Nat` is in [`docs/design.md`](docs/design.md).

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the store and the model on one operation sequence
./.lake/build/bin/owndiff 20000      # the same for the ownership operations
./.lake/build/bin/ownfuzz 3000 20    # the ownership operations on arbitrary pointers
./.lake/build/bin/shapetest 20 5000  # kinds of different sizes, fields of one, two and four words
./.lake/build/bin/gendiff 20 5000    # a generated store against the model
./.lake/build/bin/owngendiff 20 3000 # a generated owning store against the ownership model
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
```

## Documentation

- [`docs/design.md`](docs/design.md) — the memory and what is trusted, codecs, testing, the layout of the source
- [`docs/slotmap/README.md`](docs/slotmap/README.md) — the slot map: an example, ownership, and its performance
- [`docs/slotmap/design.md`](docs/slotmap/design.md) — schemas, handles, operations, theorems, ownership, limits
- [`docs/slotmap/walkthrough.md`](docs/slotmap/walkthrough.md) — how it works, walked through with real numbers: the two memories, what a header cell holds and why, where the data is, what a stale handle compares against
- [`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md) — how the benchmarks run and what they show

## License

Apache 2.0; see [`LICENSE`](LICENSE).

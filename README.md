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
  `slotmap`: create, read, write and free objects, with a theorem for every operation. On a graph
  benchmark at n = 10⁶, each library written the way its user would write it, FlatStore takes
  **122% to 130% of the cycles** of records in an `Array` under an index, which can neither free an
  object nor tell a stale index from a live one, and **67% to 70% of the cycles** of
  `Std.HashMap`. Seen from the other side, the `Array` code takes 77% to 82% of FlatStore's cycles
  and the hash map 143% to 149%. Each is a range because three rounds of measurement, with
  FlatStore's code and its instruction count unchanged between them, gave three figures. A schema
  with a field that owns what it points at takes 95% of the hash map's cycles in the latest round,
  and the hash map 105% of its. The table, what each row is and how it was measured are in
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
python3 scripts/ci/bench_ir.py --variants "gen-proof arrayidx" --ns "125000 1000000" --out ir.json
                                     # instruction counts under Cachegrind, as the CI gate takes them
```

## Documentation

- [`docs/design.md`](docs/design.md) — the memory and what is trusted, codecs, testing, the layout of the source
- [`docs/slotmap/README.md`](docs/slotmap/README.md) — the slot map: an example, ownership, and its performance
- [`docs/slotmap/design.md`](docs/slotmap/design.md) — schemas, handles, operations, theorems, ownership, limits
- [`docs/slotmap/walkthrough.md`](docs/slotmap/walkthrough.md) — how it works, walked through with real numbers: the two memories, what a header cell holds and why, where the data is, what a stale handle compares against
- [`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md) — how the benchmarks run and what they show

## License

Apache 2.0; see [`LICENSE`](LICENSE).

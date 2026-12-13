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
  benchmarks, FlatStore = 100% in both, so above 100% is slower than FlatStore and below is
  faster:

  | n = 10⁶ | takes, of FlatStore's |
  |---|---|
  | ring (frees nothing): `Array` + index, `for` loops | 97% |
  | ring: `Array` + index, loops by hand | 69% |
  | ring: `Std.HashMap` | 203% |
  | churn (deletes, reuses, reads stale handles): Build your own | 93% |
  | churn: `Std.HashMap` | 244% |

  Build your own is the same structure written by hand in the best layout we know, with no
  theorems. The aim is to be level with it. Neither `Array` row can free an object. The hash
  map's ring build varied substantially with kernel time. See the [phase breakdown](docs/slotmap/README.md#performance)
  and [kernel measurements](docs/slotmap/benchmarks.md#measurements).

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

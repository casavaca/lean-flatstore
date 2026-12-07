# bytestore

Mutable data structures in Lean whose contents live in flat arrays of machine-word-sized cells.
User code stays pure: it passes the store in and gets a new one back, the way it uses
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads straight to the object's slot, with no hashing. This is Rust's `slotmap` with the
laws proved.

**One definition, proved and run.** The slot map is written once as ordinary Lean, over a memory of
unbounded naturals; the laws are proved about that definition; and the same definition is what
runs, because the memory underneath it is a growable `Array Nat` at run time.

## Example

Declare the kinds, their fields and the field types, and the command generates the rest:

```lean
slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge

def ring3Label : UInt32 :=
  let (a, s) := GKind.node.new GKind.Store.empty 1 .nil
  let (b, s) := GKind.node.new s 2 .nil
  let (e, s) := GKind.edge.new s a b .nil
  let s := GKind.node.setFirstEdge s a (.of e)
  GKind.node.label s (GKind.edge.dst s e)

example (s : GKind.Store) (p : GKind.Node) (v : UInt32) (h : GKind.node.alive s p) :
    GKind.node.label (GKind.node.setLabel s p v) p = v :=
  GKind.node.label_set_self s p v h
```

That gives the kinds and a field type per kind, the `Schema` instance with every proof, a pointer
type per kind (`GKind.Node`), a store, and the typed accessors — each of the type the field was
declared with — and the laws with them. The example is `Test/Macro.lean`; the schema language,
ownership and the laws are in [`docs/slotmap/design.md`](docs/slotmap/design.md).

## What is proved, what is trusted

Nothing is trusted beyond Lean itself. A memory is an `Array Nat` taken up to what it reads (a
`Quotient`), and `empty`, `read`, `write`, `readU64` and `writeU64` in `Bytestore/MemPrim/Mem.lean`
are ordinary definitions with no `unsafeCast`, `implemented_by` or C. Everything above them —
every address, every header word, every free-list link — is `Nat` arithmetic the kernel checks.
The laws have no `sorry` and depend only on `propext`, `Classical.choice` and `Quot.sound`. See
[`docs/design.md`](docs/design.md).

## Performance

The ring workload at n = 10⁶ (build `n` nodes with two edges each, walk every edge list writing as
it goes, read every node and its neighbours). Time on one core of a Ryzen 7 3700X, minimum of
fifteen runs; instructions as callgrind counts them, which any machine reproduces:

| | generated store | `Std.HashMap` | by hand |
|---|---|---|---|
| total, ms | 281 | 399 | 227 |
| build | 178 | 202 | 100 |
| bump | 64 | 53 | 47 |
| sum | 36 | 141 | 79 |
| total, instructions ×10⁹ | 3.84 | 3.72 | 3.12 |

The store does the hash map's work in instructions and takes 30% less time, because its objects
are contiguous words and it misses the cache half as often.

Method, every variant and what the numbers show: [`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md).

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the store and the model on one operation sequence
./.lake/build/bin/owndiff 20000      # the same for the ownership operations
./.lake/build/bin/ownfuzz 20 3000    # the ownership operations on arbitrary pointers
./.lake/build/bin/shapetest 20 5000  # kinds of different sizes, fields of one, two and four words
./.lake/build/bin/gendiff 20 5000    # a generated store against the model
./.lake/build/bin/owngendiff 20 3000 # a generated owning store against the ownership model
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: peak memory
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
```

## Documentation

- [`docs/design.md`](docs/design.md) — the memory and what is trusted, codecs, testing, the layout of the source
- [`docs/slotmap/design.md`](docs/slotmap/design.md) — the slot map: schemas, pointers, headers, operations, laws, ownership, limits
- [`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md) — how the benchmarks run and what they show

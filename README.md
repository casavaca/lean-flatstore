# FlatStore

FlatStore is an attempt to work on memory directly from Lean code, the way C does: objects laid out
as words in flat memory, found by computing an address, read and written in place — but in plain
Lean, so that every operation comes with a theorem about the code that actually runs.

The memory is a growable array of machine words, written and read by address. On it FlatStore
builds a heap of typed objects: you describe your objects once, and it gives you functions to
create, read, write and free them, with the theorems. Usage is similar to Rust's
[`slotmap`](https://docs.rs/slotmap) crate: creating an object gives you a handle, and the handle of
a freed object stays invalid instead of reaching whatever is created in its place.

Every operation takes the store and returns the changed store, the way `Std.HashMap` does. Because
your code holds the only reference to the store, Lean changes it in place rather than copying it.
A word holds a value below `2^63` directly; a larger value still works, as a Lean big number that is
allocated, which is slower.

## Example

A graph with two kinds of object, nodes and edges:

```lean
slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge
```

A node has a `UInt32` label and the first edge of its edge list; an edge has the two nodes it joins
and the next edge in the list. `Ptr k` is a handle to an object of kind `k`, and `PtrN k` one that
may be empty (`.nil`). From these three lines `slot_schema` generates, for each kind, a function
that creates an object (`GKind.node.new`), a getter and a setter per field (`GKind.node.label`,
`GKind.node.setFirstEdge`, …), and a theorem per law. Using them:

```lean
-- two nodes labelled 1 and 2, an edge from the first to the second,
-- and the label of the node at the far end of that edge: 2
def ring3Label : UInt32 :=
  let (a, s) := GKind.node.new GKind.Store.empty 1 .nil   -- a node with label 1, no edges
  let (b, s) := GKind.node.new s 2 .nil                   -- a node with label 2
  let (e, s) := GKind.edge.new s a b .nil                 -- an edge a → b
  let s := GKind.node.setFirstEdge s a (.of e)            -- hang it on a's edge list
  GKind.node.label s (GKind.edge.dst s e)                 -- follow the edge, read the label

-- one of the generated theorems: a value written to a live node's label reads back
example (s : GKind.Store) (p : GKind.Node) (v : UInt32) (h : GKind.node.alive s p) :
    GKind.node.label (GKind.node.setLabel s p v) p = v :=
  GKind.node.label_set_self s p v h
```

The example is `Test/Macro.lean`. Fields that own what they point at, the full list of theorems
and how a store is laid out are in [`docs/slotmap/design.md`](docs/slotmap/design.md).

## What is trusted

Only Lean. The library is ordinary Lean code, with no `unsafe`, `implemented_by`, `extern` or C:
the definitions the theorems are about are the definitions that run. The theorems use no axioms
beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). How the memory
underneath is built from a plain `Array Nat` is in [`docs/design.md`](docs/design.md).

## Performance

The benchmark builds a ring of 10⁶ nodes with two edges each (`build`), walks every edge list
updating the labels it reaches (`bump`), then reads every node and its neighbours (`sum`), once
with FlatStore and once with the same objects as records in a `Std.HashMap`. Time is measured on
one core of a Ryzen 7 3700X, each run in its own process, the minimum of fifteen runs; instructions
are counted with `valgrind --tool=callgrind`, which gives the same count on any machine.

| | FlatStore | `Std.HashMap` |
|---|---|---|
| total, ms | 281 | 399 |
| build | 178 | 202 |
| bump | 64 | 53 |
| sum | 36 | 141 |
| total, instructions ×10⁹ | 3.84 | 3.72 |

The two do about the same number of instructions, and FlatStore takes 30% less time: it keeps an
object's fields next to each other and finds an object by computing its address, so it misses the
cache half as often as the hash map. Every variant and how to reproduce the numbers:
[`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md).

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
- [`docs/slotmap/design.md`](docs/slotmap/design.md) — schemas, handles, operations, theorems, ownership, limits
- [`docs/slotmap/benchmarks.md`](docs/slotmap/benchmarks.md) — how the benchmarks run and what they show

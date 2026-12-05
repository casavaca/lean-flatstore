# bytestore

One interface for pointer-based mutable data structures in Lean, with two implementations: hash
maps for reasoning and differential testing, and a flat byte array for running.

A user declares the kinds of objects, their fields and the field types, then writes code and
proofs against the interface. The library supplies the allocator, both implementations and the
laws the proofs use.

## The interface

```lean
class Store (S : Type) (K : outParam Type) [Schema K] where
  empty  : S
  get    : S → Ptr k → (f : Field k) → Ty f
  set    : S → Ptr k → (f : Field k) → Ty f → S
  alive  : S → Ptr k → Bool
  alloc  : S → (k : K) → ((f : Field k) → Ty f) → Ptr k × S
  free   : S → Ptr k → S
```

A `Ptr k` is one word: a slot number and the slot's generation. Freeing a slot, or handing it out
again, bumps the generation, so pointers to a freed object read as dead rather than as whatever
now lives in the slot. Validity is therefore a runtime `Bool`, not a proposition.

A field value is one 64-bit word. `WordCodec α` says how a type fits in a word and proves the
round trip; the library supplies codecs for `UInt8/16/32/64`, `Bool`, `Ptr k` and `PtrN k` (a
pointer that may be absent, since `Option (Ptr k)` does not fit in a word injectively).

## The six laws

Proved once for both implementations, with no `sorry`, and depending only on `propext`,
`Classical.choice` and `Quot.sound`:

| Law | What it says |
|---|---|
| `get_set_eq` | writing a field of a live object and reading it back gives the value written |
| `get_set_ne` | writing one location leaves every other location unchanged |
| `get_dead` | a dead pointer reads the default value |
| `alive_set` | writing a field does not change which objects are alive |
| `alloc_fresh` | the new pointer was dead, is now alive, has the given fields, and nothing else changed |
| `free_dead` | after `free` the pointer is dead and nothing else changed |

The laws hold for every pointer, live or dead, and carry no invariant for the client to thread
through. `Example/Graph.lean` proves a small client fact (`addEdge` puts the new edge at the head
of the list) from the laws alone: its only axiom is `propext`.

## Usage

```lean
inductive Kind | node | edge
inductive NodeF | label | firstEdge
inductive EdgeF | src | dst | next

instance : Schema Kind where
  Field := fun | .node => NodeF | .edge => EdgeF
  Ty    := ...        -- the type of each field
  index := ...        -- which word of the slot each field occupies
  ...

variable {S : Type} [Store S Kind]

def addEdge (s : S) (a b : Node) : Edge × S :=
  let old := Store.get s a NodeF.firstEdge
  let (e, s) := Store.alloc s Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, Store.set s a NodeF.firstEdge (.of e))
```

The same code runs on `ByteStore Kind` and on `HashStore Kind`.

```
lake build
./.lake/build/bin/difftest 20000     # both implementations on the same operation sequence
./.lake/build/bin/bench 1000000      # timings
./.lake/build/bin/micro write 1000   # smallest linearity checks
```

Run the executables with `LEAN_ABORT_ON_NONLINEAR=1`: the byte array is marked with
`ByteArray.markLinear`, so any write that copies it instead of updating it in place aborts rather
than quietly costing a copy.

## Numbers (16 cores, Lean v4.37.0-rc1)

`difftest 20000`: the two implementations agree on 1982 label reads, 1982 edge walks, 2018 reads
through freed pointers and 2 037 171 liveness bits, with no copies.

`bench`: build a ring of `n` nodes with two edges each, bump labels along every edge list, then
read every label and its neighbours' labels.

| n | ByteStore | HashStore |
|---|---|---|
| 100 000 | 324 ms | 244 ms |
| 1 000 000 | 2861 ms | 2626 ms |

**The byte implementation is currently 1.1–1.3× slower than the hash maps, not faster.** The byte
loads are not the reason: a 64-bit word read measures 12 ns, and this workload does on the order
of 10^7 of them. The cost is the per-access abstraction, which both implementations pay and which
dominates the difference:

- every `get` and `set` first reads the object's header word to check liveness, which doubles the
  word reads;
- `(codec f).enc` and `.dec` go through a dictionary and a closure for each field access;
- slot offsets are computed in `Nat`.

Making the byte implementation win needs those removed: a `get` variant that takes a liveness
proof instead of re-reading the header, codecs resolved at compile time, and offsets in `UInt64`.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in the one slot width the schema
  declares; variable-length parts (an operand array, a string) need a separate allocation, which
  this version does not provide.
- **One word per field.** Anything wider has to live in a side table.
- **Memory only grows by doubling**, one byte at a time (`pushZeros`); a bulk fill would be
  faster.
- **Linearity is checked at run time, not in the types.** The structures that hold a store must
  be destructured before a write, or the record keeps a second reference to the memory and every
  write copies it. `Arena.setW`, `Arena.claim` and `Arena.freeAt` therefore have `@[csimp]`
  implementations that destructure first, and `Example/DiffTest.lean` does the same with its
  `Run` record. The `markLinear` check catches a regression only on a path the tests run.
- **Calling `Mem.write` through a class dictionary in a loop can copy** even when the data is
  unshared (`micro mem` still aborts, while `micro write` and `micro alloc` do not): the loop
  state and the closure argument both hold the array. Code that goes through the arena is
  specialized and does not hit this.
- `Char` has no codec yet: it needs a proof about valid code points.

## Layout

```
Bytestore/Codec.lean   WordCodec and the instances for the scalar types
Bytestore/Mem.lean     word memories: the Mem class, the byte array and the hash map instances
Bytestore/Bits.lean    pointer and header word layouts (arithmetic, so omega proves them)
Bytestore/Store.lean   Schema, Ptr, PtrN and the Store class with its laws
Bytestore/Arena.lean   the allocator and the laws, proved once for any Mem
Example/Graph.lean     a graph schema, generic code over any store, and a client proof
Example/DiffTest.lean  the differential test
Example/Bench.lean     the benchmark
Example/Micro.lean     smallest cases, for the linearity check
```

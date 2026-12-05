# bytestore

Mutable data structures in Lean whose contents live in flat byte arrays. User code stays pure: it
passes the store in and gets a new one back, the way it uses `Std.HashMap`. The store is updated
in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads straight to the object's slot, with no hashing. This is Rust's `slotmap` with the
laws proved.

The laws are proved on a model with no capacity limit, and every operation runs as the byte
implementation. `DESIGN.md` has the design and what it trusts.

## Usage

Declare the kinds of objects, their fields and the field types:

```lean
inductive Kind | node | edge
inductive NodeF | label | firstEdge
inductive EdgeF | src | dst | next

instance : Schema Kind where
  Field := fun | .node => NodeF | .edge => EdgeF
  Ty    := ...        -- the type of each field
  index := ...        -- which word of the slot each field occupies
  ...                 -- width, the field list, a codec and a default per field
```

Then write code against the slot map:

```lean
def addEdge (s : SlotMap Kind) (a b : Ptr Kind.node) : Ptr Kind.edge × SlotMap Kind :=
  let old := s.get a NodeF.firstEdge
  let (e, s) := s.alloc Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, s.set a NodeF.firstEdge (.of e))
```

A `Ptr k` is a slot number and the slot's generation. `free` bumps the generation and retires the
slot at its last one, so a pointer to a freed object reads as dead for good rather than as
whatever lives in the slot later. A field is one word; `Codec α` says how a type fits in a word
and proves the round trip. The library has codecs for `UInt8/16/32/64`, `Bool`, `Ptr k` and
`PtrN k`, a pointer that may be absent.

Reading has two forms, as `Std.HashMap` has: `get` returns the field's default for a dead pointer,
and `getA` takes a proof that the pointer is alive and skips the check:

```lean
if h : s.alive p then s.getA p NodeF.label h else 0
```

## The laws

Fourteen laws, no `sorry`, depending only on `propext`, `Classical.choice` and `Quot.sound`:

| Law | What it says |
|---|---|
| `get_set_self` | writing a field of a live object and reading it back gives the value written |
| `get_set_other`, `get_set_field` | writing one location leaves every other location unchanged |
| `get_dead` | a dead pointer reads the default value |
| `getA_eq_get` | `getA` reads what `get` reads |
| `alive_set` | writing a field does not change which objects are alive |
| `raw_ne_zero` | a live pointer is not the default pointer |
| `alloc_fresh` | the new pointer was dead, is now alive, has the given fields, and nothing else changed |
| `free_dead` | after `free` the pointer is dead and nothing else changed |
| `freed_free_self`, `freed_set`, `freed_free`, `freed_alloc`, `not_alive_of_freed` | a pointer that has been freed reads as dead in every store reached from there, however many operations later |

They hold for every pointer, live or dead, and carry no invariant for the client to thread
through. `Test/Graph.lean` proves a client fact (`addEdge` puts the new edge at the head of the
list) from the laws alone.

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the implementation and the model on one operation sequence
./.lake/build/bin/bench 1000000      # the slot map against Std.HashMap
./.lake/build/bin/micro hand 1000000 # the same workload written by hand on byte arrays
```

Run them with `LEAN_ABORT_ON_NONLINEAR=1`: the byte arrays are marked with
`ByteArray.markLinear`, so a write that copies one instead of updating it in place aborts rather
than quietly costing a copy.

The C of `c/mem.c` is checked two ways. CBMC verifies both functions against their Lean
definitions for every input:

```
cbmc --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
     --unwind 30 --function verify_read64 c/verify/harness.c
```

and `c/verify/santest.c` runs them over the offsets around the array bounds under UBSan and ASan.

## Numbers (16 cores, Lean v4.37.0-rc1, minimum of five runs)

The ring workload builds `n` nodes with two edges each, walks every edge list writing as it goes,
then reads every node and its neighbours. The hot workload allocates `n` nodes and then does
`10 * n` reads and writes at pseudorandom nodes, which fits in cache.

| workload | slot map | by hand on byte arrays | `Std.HashMap` |
|---|---|---|---|
| ring, n = 100 000 | 141 ms | 60 ms | 32 ms |
| ring, n = 1 000 000 | 1434 ms | 692 ms | 542 ms |
| hot, n = 100 000 | 98 ms | 56 ms | 76 ms |

**The slot map is slower than `Std.HashMap` on both workloads, and the generic layer is why.**
Written by hand on the same two byte arrays, with the same slot layout but no schema and no codec,
the hot workload beats `Std.HashMap` by 1.4× — and the slot map is 1.75× slower than that hand
version. The gap is per-access indirection: `Schema.codec f` is a dictionary lookup and
`(codec f).encW`/`.decW` a closure call, neither of which the specializer folds away, because
`alloc` writes the fields by walking the schema's field list, where the field is not a literal.

On the ring workload even the hand-written version loses to `Std.HashMap`, because that workload
chases pointers through three million objects: the hash map does one lookup per record where the
byte layout does one access per field, and both miss cache.

A 64-bit word read and write with no slots at all (`micro words`) is 11 ns per pair, so the memory
layer is not the cost.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in the one slot width the schema
  declares; a variable-length part (an operand array, a string) needs a separate allocation, which
  this version does not provide.
- **One word per field.** Anything wider has to live in a side table. `Char` has no codec yet: it
  needs a proof about valid code points.
- **A store holds fewer than `2^43` slots.** A slot takes at least 16 bytes and a process has
  `2^47` bytes of address space, so reaching that bound means memory is exhausted; `alloc` then
  aborts the process, as Lean's runtime does for an array capacity it cannot represent.
- **A slot is retired after `2^20` uses.** Its memory stays allocated and is not handed out again.
  A program that allocates and frees in a tight loop retires one slot per million reuses of it.
- **`Refine.lean` covers `empty`, `alive`, `get` and `set`.** The same for `alloc` and `free` is
  not proved yet, so for those two the differential test is the only check that the byte
  implementation computes what the model does.
- **Linearity is checked at run time, not in the types.** A record that holds a store must be
  destructured before a write, or it keeps a second reference to the memory and every write copies
  it. The operations of `Impl.lean` and the `Run` record of `Test/DiffTest.lean` are written that
  way; the `markLinear` check catches a regression only on a path the tests run.

## Layout

```
c/mem.c                      the 64-bit load and store, and the out-of-memory abort
c/verify/                    the CBMC harnesses and the sanitizer test
Bytestore/Bits.lean          pointer and header word layouts (arithmetic, so omega proves them)
Bytestore/Codec.lean         Codec and the instances for the scalar types
Bytestore/Mem.lean           words in a byte array, and the model's unbounded words
Bytestore/SlotMap/Schema.lean  Schema, Ptr and PtrN
Bytestore/SlotMap/Spec.lean    the user's whole view: the operations and the laws
Bytestore/SlotMap/Model.lean   the unbounded model the laws are proved on
Bytestore/SlotMap/Impl.lean    the byte implementation
Bytestore/SlotMap/Refine.lean  the implementation agrees with the model
Test/Graph.lean              a graph schema, a client proof, and the workload
Test/DiffTest.lean           the differential test
Bench/Bench.lean             the slot map against Std.HashMap
Bench/Micro.lean             the same workload by hand, and words with no slots
```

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

Declare the kinds, their fields and the field types, and the command generates the rest:

```lean
slot_schema Kind where
  | node => label : UInt32, firstEdge : PtrN Kind.edge
  | edge => src : Ptr Kind.node, dst : Ptr Kind.node, next : PtrN Kind.edge
```

That gives the kinds and a field type per kind, the `Schema` instance with every proof, a pointer
type per kind (`Kind.Node`), a store, and the typed accessors — each of the type the field was
declared with, so no `Ty f` reaches your code:

```lean
let (a, s) := Kind.node.new Kind.Store.empty 1 .nil
let (e, s) := Kind.edge.new s a a .nil
let s := Kind.node.setFirstEdge s a (.of e)
Kind.node.label s (Kind.edge.dst s e)        -- : UInt32
```

The laws come with it: `Kind.node.label_set_self`, `Kind.node.label_dead`, `Kind.node.free_dead`,
and for the owning store the `OwnMap` laws through one definition.

The generated store is the fast one, and the one to use: its byte arrays are record fields, one
pair per **size class**, so an access is a projection the compiler borrows and the offsets are
literals. A kind's class is the smallest of 1, 2, 3, 4, 6, 8, 12, 16, … words that holds its
fields, so a kind pays for its own fields and not for the widest kind's. `SlotMap K` is the
generic store, for a schema written by hand; it is about 15% slower per access, because a byte
array read out of an `Array` is an owned reference rather than a borrowed projection.

A `Ptr k` is a slot number and the slot's generation. `free` keeps the generation and the next
`alloc` that reuses the slot raises it; a slot freed at its last generation is retired, so a
pointer to a freed object reads as dead for good rather than as whatever lives in the slot later.

A field takes a fixed number of words, fixed where the schema is written. `Codec α n` says how an
`α` fits in `n` words and proves the round trip, which makes it lossless: a type with more values
than `n` words hold has no codec, so a field of such a type is rejected where it is declared, with
a message that names the type. The library has codecs for `UInt8/16/32/64` and `Bool`, each one
word, and its own for `Ptr k` and `PtrN k`, a pointer that may be absent.

Reading has two forms, as `Std.HashMap` has: the generated getter returns the field's default for
a dead pointer, and the `U` form takes a proof that the pointer is alive and skips the check:

```lean
if h : Kind.node.alive s p then Kind.node.labelU s p h else 0
```

## Ownership

`OwnMap K` is the slot map where the schema marks some pointer fields as **own fields**. Every
object has at most one owner, and an object is freed through its owner, so an own field of a live
object always holds a live object. `OwnMap` carries that invariant.

```lean
slot_schema OKind where
  | node => label : UInt32, own firstEdge : edge
  | edge => src : Ptr OKind.node, dst : Ptr OKind.node, own next : edge
```

`own f : k` is a field that owns what it holds, and the command generates the owning store
`OKind.OStore` beside the plain one, with `OKind.node.putFirstEdge`, `OKind.node.takeFirstEdge`,
`OKind.node.firstEdge`, `OKind.node.oowned` and `OKind.node.ofree`. For a schema written by hand,
`OwnMap K` is the generic version:

```lean
-- a node owns the head of its edge list, an edge owns the next edge; src and dst stay weak
def addEdge (u : OwnMap OKind) (a b : ONode) : OwnMap OKind :=
  let (old, u) := u.take a ONodeO.firstEdge          -- detach the old head: ownership moves
  let (e, u) := u.allocInto a ONodeO.firstEdge fun   -- the new head, owned by `a`
    | OEdgeF.src => a
    | OEdgeF.dst => b
  match old.toOption with
  | some o => u.put e OEdgeO.next o                  -- the old head is now owned by the new edge
  | none => u
```

`LivePtr u k` is a pointer with a proof that it is alive in the store `u` — one field at run time,
the pointer. `getL` reads a field through one with no liveness check, and `childN` walks an own
field with none either, because the invariant already gives the result's liveness:

```lean
def sumEdges (u : OwnMap OKind) (e : OwnMap.LivePtr u OKind.edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d := u.getL e OEdgeF.dst                     -- no check
    let acc := acc + (u.get d ONodeF.label).toUInt64  -- checked: `dst` is a weak pointer
    let q := u.childN e OEdgeO.next                  -- no check
    if h : q.raw = 0 then acc
    else sumEdges u (u.live e OEdgeO.next h) fuel acc
```

`put` does nothing to an object that already has an owner, and `free` does nothing to an owned
object: `freeAt n o` takes the object out of the field and frees it. What the freed object's own
fields held stays alive and loses its owner, so forgetting to move it out leaks it rather than
leaving a dangling pointer. A weak pointer is an ordinary field of type `Ptr` or `PtrN`: many may
point at one object, and reading through one is checked.

## The laws

The laws of the slot map and of ownership, no `sorry`, depending only on `propext`,
`Classical.choice` and `Quot.sound`. A generated store's laws are these, unfolded through one
definition:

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

| Law | What it says (ownership) |
|---|---|
| `alive_childN` | what an own field of a live object holds is alive — this is what removes the check |
| `child_put`, `child_take`, `take_fst` | `put` fills an empty own field, `take` empties it and returns what it held |
| `owned_take` | what `take` returns has no owner, so `free` accepts it |
| `free_dead`, `free_owned` | `free` kills an unowned live object and does nothing to an owned one |
| `alloc_fresh`, `get_alloc_self` | a new object is alive, unowned, with empty own fields, and has the fields it was given |
| `get_put`, `get_take` | `put` and `take` write one own word, so every live object's data fields read as before |
| `child_set`, `owned_set` | a data write touches neither an own word nor an owner word |
| `child_put_other`, `owned_put_other`, `child_take_other`, `owned_take_other` | `put` and `take` change one own field and one owner word, and nothing else |
| `child_alloc_other`, `owned_alloc_other`, `owned_free_other` | `alloc` writes the new object's words only; `free` clears the owner words of what the freed object held and no others |
| `alive_set`, `alive_put`, `alive_take`, `alive_free` | which objects are alive changes only at `free` and `alloc` |
| `freed_*`, `not_alive_of_freed` | a freed pointer reads as dead for good, as in the plain slot map |

They hold for every pointer, live or dead — including one built by hand out of a `Nat` too large
for a word, which every operation treats as dead — and carry no invariant for the client to thread
through. `Test/Graph.lean` proves a client fact (`addEdge` puts the new edge at the head of the
list) from the laws alone.

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the implementation and the model on one operation sequence
./.lake/build/bin/owndiff 20000      # the same for the ownership operations
./.lake/build/bin/ownfuzz 20 3000    # the ownership operations on arbitrary pointers
./.lake/build/bin/shapetest 20 5000  # kinds of different sizes, fields of one, two and four words
./.lake/build/bin/gendiff 20 5000    # a generated store against the model
./.lake/build/bin/owngendiff 20 3000 # a generated owning store against OwnMap
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: time and peak memory
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
```

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store),
`own-gen` (the generated owning store, walked with the unchecked reads), `slotmap`, `own` (the
generic owning store, walked through `LivePtr`), `direct` (the generic plain store with the same
traversal as `own`, so that the two differ only in the liveness checks), `hand` (the same workload
written by hand on the same byte arrays), `hashmap` (`Std.HashMap` records with an id counter),
`model`, and `hot-slotmap`,
`hot-hand`, `hot-hashmap`, `churn-slotmap` (batched free and reuse), `words`. Run each variant in a separate
process: one that runs after another in the same process reuses memory the first one mapped and
is measured faster than it is.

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

## Numbers (Ryzen 7 3700X, Lean v4.37.0-rc1, one core)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`). Each variant runs in its own
process; the figure is the minimum of runs 2–6, so memory is already faulted in. Another process
on the machine moves every number, so **compare within one batch only** — this batch was taken
with one other job running, which is why the absolute numbers are higher than a quiet machine's.

Only variants with the same loop shape can be compared phase by phase: `gen`, `own-gen`, `own` and
`direct` walk the edge list as a tail recursion, `slotmap` builds the list of neighbours first,
and `hand` uses nested `for` loops.

| ring, one batch, ms | `gen` | `own-gen` | `direct` | `slotmap` | `own` | by hand | `Std.HashMap` |
|---|---|---|---|---|---|---|---|
| n = 10⁵ total | **27.4** | 38.7 | 52.2 | 58.4 | 77.1 | 26.0 | 60.3 |
| build | 17.4 | 29.5 | 39.7 | 37.6 | 67.0 | 14.3 | 24.9 |
| bump | 5.5 | 5.8 | 7.6 | 10.4 | 6.4 | 4.7 | 8.8 |
| sum | 4.4 | 3.3 | 4.9 | 10.3 | 3.6 | 6.9 | 26.5 |
| n = 10⁶ total | **301** | 419 | 521 | 571 | 768 | 280 | 919 |
| build | 207 | 333 | 371 | 371 | 658 | 148 | 413 |
| bump | 53 | 52 | 82 | 99 | 69 | 59 | 100 |
| sum | 42 | 34 | 68 | 100 | 41 | 73 | 406 |

`gen` and `own-gen` are the stores `slot_schema` generates; `slotmap`, `direct` and `own` are the
generic `SlotMap`/`OwnMap` over the same schema written by hand.

- **The generated store is the one to use.** It is 2.2× faster than `Std.HashMap` at n = 10⁵ and
  3× at 10⁶, and within 5% of the hand-written byte version that has no schema, no proofs and no
  liveness checks.
- **The literal offsets are most of it.** `build` is 17.4 against the generic store's 39.7 ms at
  n = 10⁵: `alloc` writes the fields at constant offsets with the codec inlined, where the generic
  one walks the schema's field list and reaches each codec through a dictionary.
- **The generic store pays for its layout.** A byte array read out of an `Array` is an owned
  reference, so every access costs a reference-count increment and decrement that a projection of
  a record field does not — about 15% of an access, which is why the macro emits a store with one
  pair of fields per size class.
- **Ownership removes the checks on an own chain and costs about 15% in `build`.** `own-gen`
  against `gen`: `bump` and `sum` are as fast or faster (52 and 34 against 53 and 42 at n = 10⁶),
  while `build` pays the back-pointer bookkeeping (333 against 207). Against the generic `own` it
  is about twice as fast at both sizes.
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **173 MB** peak and a 38 ms read-write pass, against
  **569 MB** and 59 ms when every kind has the widest kind's slot.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in its slot; a variable-length part (an
  operand array, a string) needs a separate allocation, which this version does not provide.
- **A field is a fixed number of words.** A type whose values do not fit in a fixed number of
  words has to live in a side table. `Char` has no codec yet: it needs a proof about valid code
  points.
- **A store holds fewer than `2^43` slots.** A slot with at least one field takes at least 16
  bytes and a process has
  `2^47` bytes of address space, so reaching that bound means memory is exhausted; `alloc` then
  aborts the process, as Lean's runtime does for an array capacity it cannot represent.
- **A slot is retired after `2^20 - 1` uses.** Its memory stays allocated and is not handed out
  again. A program that allocates and frees in a tight loop retires one slot per million reuses
  of it.
- **`Refine.lean` covers every operation of the slot map**: `empty`, `alive`, `get`, `set`, `free`
  and `alloc`. The same for `getA`, for every ownership operation, and for the stores
  `slot_schema` generates, is not proved, so for those the differential tests are the only check
  that the byte side computes what the model does: `difftest`, `owndiff`, `ownfuzz`, `shapetest`,
  `gendiff` and `owngendiff`.
- **A `LivePtr` belongs to one store value.** Code that writes in a loop moves it to the new store
  with `afterSet` and friends, which is free at run time but shows in the source; a store that has
  freed anything invalidates its live pointers, which are then read again from the store.
- **Linearity is checked at run time, not in the types.** A record that holds a store must be
  destructured before a write, or it keeps a second reference to the memory and every write copies
  it. The operations of `Impl.lean` and the `Run` record of `Test/DiffTest.lean` are written that
  way; the `markLinear` check catches a regression only on a path the tests run. `lincheck` covers
  the rest of the shape: it times the ring workload at `n` and `2n` and fails if any variant's
  time grows threefold.

## Layout

```
c/mem.c                      the 64-bit load and store, and the out-of-memory abort
c/verify/                    the CBMC harnesses and the sanitizer test
Bytestore/Bits.lean          pointer and header word layouts (arithmetic, so omega proves them)
Bytestore/Codec.lean         Codec and the instances for the scalar types
Bytestore/Schema/Macro.lean    a field's width, and how a slot is laid out
Bytestore/Schema/Syntax.lean   the slot_schema command: the schema, the stores, the accessors
Bytestore/Schema/Runtime.lean  what a generated store calls: the liveness test, claim, free
Bytestore/Mem.lean           words in a byte array, and the model's unbounded words
Bytestore/SlotMap/Schema.lean  Schema, Ptr and PtrN
Bytestore/SlotMap/Spec.lean    the user's whole view: the operations and the laws
Bytestore/SlotMap/Model.lean   the unbounded model the laws are proved on
Bytestore/SlotMap/Impl.lean    the byte implementation
Bytestore/SlotMap/Refine.lean  the implementation agrees with the model
Bytestore/SlotMap/OwnModel.lean  ownership: the model, its invariant and the laws' proofs
Bytestore/SlotMap/OwnImpl.lean   ownership: the byte implementation
Bytestore/SlotMap/OwnSpec.lean   ownership: OwnMap, LivePtr and the laws
Test/Macro.lean              the graph schema written with slot_schema, plain and owning
Test/Graph.lean              the same schema written by hand, a client proof, and the workload
Test/OwnGraph.lean           the same graph with the edge list owned, and a pass that deletes an edge
Test/DiffTest.lean           the differential test
Test/OwnDiff.lean            the differential test for the ownership operations
Test/OwnFuzz.lean            the ownership operations on arbitrary pointers
Test/Shapes.lean             kinds of different sizes, with one-, two- and four-word fields
Test/GenDiff.lean            the generated store against the model
Test/OwnGenDiff.lean         the generated owning store against OwnMap
Bench/Workload.lean          the workloads on the slot map, on Std.HashMap and on the model
Bench/Hand.lean              the same workloads by hand on two byte arrays, and words with no slots
Bench/Bench.lean             the driver: one variant per process, timed per phase
Bench/Linear.lean            lincheck: the ring at n and 2n, which a silent copy would make quadratic
Bench/Wide.lean              widebench: a one-word kind and a sixteen-word kind, time and peak memory
```

# bytestore

Mutable data structures in Lean whose contents live in flat arrays of 64-bit words. User code stays pure: it
passes the store in and gets a new one back, the way it uses `Std.HashMap`. The store is updated
in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads straight to the object's slot, with no hashing. This is Rust's `slotmap` with the
laws proved.

**One definition, proved and run.** The slot map is written once as ordinary Lean, over a memory of
unbounded naturals; the laws are proved about that definition; and the same definition is what runs,
because the memory underneath it is a growable array of words at run time.

What is trusted is **five functions**, and nothing else: `empty`, `read`, `write`, `readU64` and
`writeU64` on a memory, in `Bytestore/MemPrim/Mem.lean`. Everything above them — every address,
every header word, every free-list link — is `Nat` arithmetic the kernel checks. `DESIGN.md` says
exactly what is trusted about the five, including how each one treats an address too large for a
machine word: the writes abort, the reads answer `0`. `abortcheck` and `Test/Wrap.lean` are the
tests for those two halves, and CBMC covers the C that decides it.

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

The laws come with it: `Kind.node.label_set_self`, `Kind.node.label_dead`, `Kind.node.free_dead`
and the rest. `Kind.Store` *is* `MemMap Kind`, the generic store, and each accessor is the generic
operation at a concrete kind and field, so each generated law is one of the laws below applied —
nothing is generated that has to be proved again. A literal kind and field reduce the size class,
the slot width, the field index and the codec at compile time, so an access compiles to one
borrowed array read, a bounds compare, two projections and a load.

`MemMap K` is the same store for a schema written by hand.

A kind's slot belongs to the smallest **size class** of 1, 2, 3, 4, 6, 8, 12, 16, … words that
holds its fields, and each class has its own table, so a kind pays for its own fields and not for
the widest kind's.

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
`OwnMap K` is the same store:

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
`Classical.choice` and `Quot.sound`. **None of them has a capacity hypothesis**: the store's
arithmetic is `Nat`, so the laws hold of every store, and what a run-time limit costs is an abort,
not a side condition.

| Law | What it says |
|---|---|
| `get_set_self` | writing a field of a live object and reading it back gives the value written |
| `get_set_other`, `get_set_field` | writing one location leaves every other location unchanged |
| `get_dead` | a dead pointer reads the default value |
| `getA_eq_get` | `getA`, the read that skips the liveness check, reads what `get` reads |
| `alive_set` | writing a field does not change which objects are alive |
| `raw_ne_zero` | a live pointer is not the default pointer |
| `alloc_fresh` | the new pointer was dead, is now alive, has the given fields, and nothing else changed |
| `free_dead` | after `free` the pointer is dead and nothing else changed |
| `freed_free_self`, `freed_set`, `freed_free`, `freed_alloc`, `not_alive_of_freed` | a pointer that has been freed reads as dead in every store reached from there, however many operations later |

| Law | What it says (ownership) |
|---|---|
| `alive_child`, `alive_childN`, `alive_childN'` | what an own field of a live object holds is alive — this is what removes the check |
| `child_put`, `child_take` | `put` fills an empty own field, `take` empties it |
| `owned_put` | what `put` placed in a field is owned afterwards, so `free` leaves it alone |
| `alloc_fresh` | a new object is alive, unowned, with empty own fields, and with the fields it was given |
| `get_put`, `get_take` | `put` and `take` write one own word, so every live object's data fields read as before |
| `child_set`, `owned_set` | a data write touches neither an own word nor an owner word |
| `child_put_other`, `owned_put_other`, `child_take_other`, `owned_take_other` | `put` and `take` change one own field and one owner word, and nothing else |
| `child_alloc_other`, `owned_alloc_other`, `child_free_other`, `owned_free_other` | `alloc` writes the new object's words only; `free` clears the owner words of what the freed object held and no others |
| `alive_set`, `alive_put`, `alive_take` | a data write, a `put` and a `take` do not change which objects are alive |
| `childA_eq_child`, `childN_eq_child`, `getA_eq_get` | the unchecked reads read what the checked ones read |
| `get_set_self`, `get_set_other`, `get_dead`, `alive_set`, `raw_ne_zero` | the data-field laws of the plain slot map, over the owning store |

They hold for every pointer, live or dead — including one built by hand out of a `Nat` too large
for a word, which every operation treats as dead — and carry no invariant for the client to thread
through. `Test/Graph.lean` proves a client fact (`addEdge` puts the new edge at the head of the
list) from the laws alone.

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the store and the model on one operation sequence
./.lake/build/bin/owndiff 20000      # the same for the ownership operations
./.lake/build/bin/ownfuzz 20 3000    # the ownership operations on arbitrary pointers
./.lake/build/bin/shapetest 20 5000  # kinds of different sizes, fields of one, two and four words
./.lake/build/bin/gendiff 20 5000    # a generated store against the model
./.lake/build/bin/owngendiff 20 3000 # a generated owning store against the ownership model
./.lake/build/bin/abortcheck         # the two aborts of Mem.write really stop the process
./.lake/build/bin/lincheck 100000 3  # the ring at n and 2n: a silent copy would show as n^2
./.lake/build/bin/widebench 1000000  # a one-word kind and a sixteen-word kind: time and peak memory
./.lake/build/bin/bench gen 100000 6 # one variant, six runs, timed per phase
```

The models the differential tests compare against are written independently, under `Test/`:
`Test/Model.lean` and `Test/OwnModel.lean`, over `Nat`-indexed hash maps. Nothing in the library
imports them.

`bench VARIANT N REPS` runs one variant in its own process: `gen` (the generated store), `own-gen`
(the generated owning store, walked with the unchecked reads), `slotmap` and `own` (the same two
through the generic API), `direct` (the same traversal as `own` with the liveness checks, so that
the two differ only in the checks), `hand` (the same workload written by hand on word arrays, with
no store, no schema and no proofs), `hashmap` (`Std.HashMap` records with an id counter), `model`,
and `hot-slotmap`, `hot-hand`, `hot-hashmap`, `churn-slotmap` (batched free and reuse), `words`.
Run each variant in a separate process: one that runs after another in the same process reuses
memory the first one mapped and is measured faster than it is.

Run the tests with `LEAN_ABORT_ON_NONLINEAR=1`: the word arrays are marked linear
when they grow (`c/mem.c`), so a write that copies one instead of updating it in place aborts
rather than quietly costing a copy.

The C of `c/mem.c` is checked two ways. CBMC verifies the read and the write against what
`MemPrim/Mem.lean` trusts them to do, for every input up to a bound:

```
cbmc --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
     --unwind 30 -I c/verify/stub --function verify_write c/verify/harness.c
```

and `c/verify/santest.c` runs them over the indices around the array bounds and across a growth
under UBSan and ASan. `c/verify/run.sh` runs both.

## Numbers (Ryzen 7 3700X, Lean v4.37.0-rc1, one core)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`). Each variant runs in its own
process, pinned to one core; the figure is the minimum of several runs, so memory is already
faulted in. Another process on the machine moves every number, so **compare within one batch
only**.

Only variants with the same loop shape can be compared phase by phase: `gen`, `own-gen`, `own` and
`direct` walk the edge list as a tail recursion, `slotmap` builds the list of neighbours first, and
`hand` uses nested `for` loops.

| ring, ms | `gen` | `own-gen` | `slotmap` | `own` | `direct` | by hand | `Std.HashMap` |
|---|---|---|---|---|---|---|---|
| n = 10⁵ total | 175.8 | 218.6 | 179.5 | 200.7 | 155.8 | **70.2** | 108.4 |
| build | 135.0 | 186.8 | 121.5 | 170.6 | 119.0 | 44.4 | 73.3 |
| bump | 23.4 | 20.6 | 30.0 | 19.1 | 23.9 | 8.0 | 11.9 |
| sum | 12.5 | 8.0 | 20.6 | 9.9 | 12.6 | 14.3 | 19.0 |
| n = 10⁶ total | 770 | 1051 | 859 | 1018 | 763 | **440** | 614 |
| build | 581 | 880 | 577 | 862 | 570 | 309 | 419 |
| bump | 120 | 122 | 153 | 103 | 117 | 51 | 58 |
| sum | 67 | 48 | 118 | 47 | 68 | 80 | 137 |

- **What the store costs over hand-written code is the arithmetic: 2.4× the instructions, 1.75×
  the time.** An address is a `Nat`, so computing one is a tagged multiply and add with a
  small-integer check, where the hand-written version has a shift and an add in registers. In
  instructions, which is load-independent, that is 7.70·10⁹ for `gen` against 3.15·10⁹ for `hand`
  at n = 10⁶; in time it is 770 against 440 ms, the smaller factor because both are partly waiting
  on memory. The cost is uniform across the phases — reads, writes and allocation all pay it —
  which is what identifies it; there is no boxing, no bignum, no dictionary call and no reference
  counting on a table in the generated code. **A proved fast path inside ordinary Lean does not
  close it**: computing the slot address and the header to compare in one 64-bit word, with a
  theorem that the branch equals the `Nat` formula, measured 9% *worse* (8.54·10⁹ against
  7.83·10⁹), and 1.8% worse when kept only where the slow path is longest. The reason is visible in
  the generated C: `Nat → UInt64` is a call (`lean_uint64_of_nat`), `UInt64 → Nat` is another, and
  the guard that the pointer fits a word is a third, while the `lean_nat_*` operations they replace
  are cheap calls on tagged scalars — and since `Mem` takes `Nat` addresses, every fast path has to
  convert back at the boundary. Closing it means `Mem` taking `UInt64` addresses, which moves a
  bound into the trusted interface.
- **The generated store and the generic one are the same store.** `gen` against `slotmap` is the
  difference between typed accessors and the generic API on two different loop shapes, not two
  implementations.
- **`sum` beats `Std.HashMap` by 2.0× and `own-gen`'s by 2.9×**; the whole ring is within 1.3× of
  `Std.HashMap` at n = 10⁶ and 1.6× at 10⁵, while `build` is where the store is slower, because an
  allocation writes a header and every field through `Nat` arithmetic.
- **Ownership removes the checks on an own chain and costs about 50% in `build`.** `own-gen`
  against `gen`: `sum` is 48 against 67 ms and `bump` is level, while `build` pays the
  back-pointer bookkeeping (880 against 581).
- **Size classes are what the memory win is.** `widebench`, a schema with a one-word kind and a
  sixteen-word kind, 10⁶ and 1.25·10⁵ objects: **147 MB** peak and a 48 ms read-write pass. The
  small kind's slot is 2 words rather than the widest kind's 17, which is 33 MB of slots for this
  schema against 153 MB if every kind had one width.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in its slot; a variable-length part (an
  operand array, a string) needs a separate allocation, which this version does not provide.
- **A field is a fixed number of words.** A type whose values do not fit in a fixed number of
  words has to live in a side table. `Char` has no codec yet: it needs a proof about valid code
  points.
- **An address is a `Nat`, which costs 2.4× the instructions of hand-written code** (see the
  numbers, where a proved `UInt64` fast path in ordinary Lean is measured and is worse). The lever
  that would close it is a memory whose addresses are `UInt64`, which means a bound inside the
  trusted interface rather than arithmetic the kernel checks; it has not been taken.
- **A store holds fewer than `2^43` words of memory per table.** A write past that aborts the
  process, as Lean's runtime does for an array capacity it cannot represent — `64 TiB` of words,
  so reaching it means memory is exhausted. Nothing in the laws mentions it.
- **A slot is retired after `2^19 - 1` uses.** Its memory stays allocated and is not handed out
  again. A program that allocates and frees in a tight loop retires one slot per half-million
  reuses of it.
- **Five functions are trusted**: the memory primitives. They are the only place where the logic's
  definition and the compiled code are different programs; everything above them is checked. The
  differential tests (`difftest`, `owndiff`, `ownfuzz`, `shapetest`, `gendiff`, `owngendiff`) are
  what stands behind them in practice, together with CBMC on `c/mem.c` and `abortcheck` on the two
  aborts.
- **A `LivePtr` belongs to one store value.** Code that writes in a loop moves it to the new store
  with `afterSet` and friends, which is free at run time but shows in the source; a store that has
  freed anything invalidates its live pointers, which are then read again from the store.
- **Linearity is checked at run time, not in the types.** A record that holds a store must be
  destructured before a write, or it keeps a second reference to the memory and every write copies
  it. The store's own operations are written that way; the `markLinear` check catches a regression
  only on a path the tests run. `lincheck` covers the rest of the shape: it times the ring workload
  at `n` and `2n` and fails if any variant's time grows threefold.

## Layout

```
c/mem.c                       the word array: read, write, growth, and the out-of-memory abort
c/verify/                     the CBMC harnesses and the sanitizer test
Bytestore/Sealed.lean         the seal that keeps a memory's contents out of a program's reach
Bytestore/Mem.lean            the opaque declarations of c/mem.c: Words and its three functions
Bytestore/Bits.lean           arithmetic lemmas
Bytestore/Codec.lean          Codec and the instances for the scalar types
Bytestore/Schema/Class.lean   Schema, OwnSchema, Ptr and PtrN
Bytestore/Schema/Macro.lean   a field's width, and how a slot is laid out
Bytestore/Schema/Syntax.lean  the slot_schema command: the schema, the stores, the accessors
Bytestore/MemPrim/Mem.lean    the five trusted primitives and their laws
Bytestore/MemPrim/Bits.lean   the header word and how a pointer is packed
Bytestore/MemPrim/Store.lean  the slot map: every operation, written once
Bytestore/MemPrim/Spec.lean   its invariant, its laws, and MemMap
Bytestore/MemPrim/Own.lean    ownership: the operations, the invariant, OwnMap and LivePtr
Test/Model.lean               the slot map written again, independently: what difftest compares to
Test/OwnModel.lean            the same for ownership
Test/Macro.lean               the graph schema written with slot_schema, plain and owning
Test/Graph.lean               the same schema written by hand, a client proof, and the workload
Test/OwnGraph.lean            the same graph with the edge list owned, and a pass that deletes an edge
Test/DiffTest.lean            the differential test
Test/OwnDiff.lean             the differential test for the ownership operations
Test/OwnFuzz.lean             the ownership operations on arbitrary pointers
Test/Shapes.lean              kinds of different sizes, with one-, two- and four-word fields
Test/GenDiff.lean             the generated store against the model
Test/OwnGenDiff.lean          the generated owning store against the ownership model
Test/Sealed.lean              what a program cannot do to a memory, and where the seal has to be
Test/AbortCheck.lean          that the two aborts of `Mem.write` really stop the process
Test/Wrap.lean                that an address too large for a word reads 0, not another word
Bench/Workload.lean           the workloads on the store, on Std.HashMap and on the model
Bench/Hand.lean               the same workloads by hand on two word arrays, and words with no slots
Bench/Bench.lean              the driver: one variant per process, timed per phase
Bench/Linear.lean             lincheck: the ring at n and 2n, which a silent copy would make quadratic
Bench/Wide.lean               widebench: a one-word kind and a sixteen-word kind, time and peak memory
```

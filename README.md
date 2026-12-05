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

Then write code against the slot map. A field's type is `Ty f`, which a numeric literal or an
operator cannot see through, so wrap the fields you use in accessors of the type you mean —
`Test/Graph.lean` is written that way:

```lean
@[inline] def label (s : SlotMap Kind) (p : Ptr Kind.node) : UInt32 := s.get p NodeF.label
@[inline] def firstEdge (s : SlotMap Kind) (p : Ptr Kind.node) : PtrN Kind.edge :=
  s.get p NodeF.firstEdge

@[inline] def addNode (s : SlotMap Kind) (lbl : UInt32) : Ptr Kind.node × SlotMap Kind :=
  s.alloc Kind.node fun
    | NodeF.label => lbl
    | NodeF.firstEdge => .nil

def addEdge (s : SlotMap Kind) (a b : Ptr Kind.node) : Ptr Kind.edge × SlotMap Kind :=
  let old := firstEdge s a
  let (e, s) := s.alloc Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, s.set a NodeF.firstEdge (.of e))
```

A `Ptr k` is a slot number and the slot's generation. `free` keeps the generation and the next
`alloc` that reuses the slot raises it; a slot freed at its last generation is retired, so a
pointer to a freed object reads as dead for good rather than as whatever lives in the slot later.

A field is one word. `Codec α` says how a type fits in a word and proves the round trip, which
makes it lossless: a type with more values than a word has no codec, so a field of such a type is
rejected where the schema is written. The library has codecs for `UInt8/16/32/64` and `Bool`, and
its own for `Ptr k` and `PtrN k`, a pointer that may be absent.

Reading has two forms, as `Std.HashMap` has: `get` returns the field's default for a dead pointer,
and `getA` takes a proof that the pointer is alive and skips the check:

```lean
@[inline] def labelA (s : SlotMap Kind) (p : Ptr Kind.node) (h : s.alive p) : UInt32 :=
  s.getA p NodeF.label h

if h : s.alive p then labelA s p h else 0
```

## Ownership

`OwnMap K` is the slot map where the schema marks some pointer fields as **own fields**. Every
object has at most one owner, and an object is freed through its owner, so an own field of a live
object always holds a live object. `OwnMap` carries that invariant.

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

Fourteen laws for the slot map and twenty-eight for ownership, no `sorry`, depending only on
`propext`, `Classical.choice` and `Quot.sound`:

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
| `alloc_fresh` | a new object is alive, unowned, with empty own fields |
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
./.lake/build/bin/bench slotmap 100000 6   # one variant, six runs, timed per phase
```

`bench VARIANT N REPS` runs one variant in its own process: `slotmap`, `own` (the edge list owned,
walked through `LivePtr`), `direct` (the plain slot map with the same traversal as `own`, so that
the two differ only in the liveness checks), `hand` (the same workload written by hand on the same
byte arrays), `hashmap` (`Std.HashMap` records with an id counter), `model`, and `hot-slotmap`,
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
it goes (`bump`), then reads every node and its neighbours (`sum`). *Later runs* is the minimum of
runs 2–6 in one process. The first run of a process faults in memory fresh from the kernel, and
its cost moves with how much free memory the kernel has; another process on the machine moves
every number, so compare numbers from one batch only. All numbers in ms, from one batch on an
otherwise idle machine.

Only variants with the same loop shape can be compared phase by phase: `own` and `direct` both walk
the edge list as a tail recursion, `slotmap` builds the list of neighbours first, and `hand` uses
nested `for` loops.

| ring, later runs | own | direct | slot map | by hand | `Std.HashMap` |
|---|---|---|---|---|---|
| n = 10⁵ total | 35.7 | 30.8 | 36.3 | 19.6 | 30.9 |
| build | 30.0 | 23.8 | 23.2 | 8.1 | 15.7 |
| bump | 3.2 | 3.8 | 5.8 | 4.9 | 5.5 |
| sum | 2.4 | 3.1 | 7.2 | 6.6 | 9.6 |
| n = 10⁶ total | 359 | 311 | 369 | 205 | 371 |
| build | 297 | 240 | 238 | 90 | 184 |
| bump | 36.3 | 39.0 | 59.0 | 48.4 | 53.9 |
| sum | 25.6 | 32.3 | 72.2 | 66.3 | 133 |

| hot, later runs | slot map | by hand | `Std.HashMap` |
|---|---|---|---|
| n = 10⁵ | 45.8 | 42.6 | 63.1 |
| n = 10⁶ | 1327 | 1892 | 2825 |

| batched free and reuse, later runs | n = 10⁵ | n = 10⁶ |
|---|---|---|
| `churn-slotmap` | 36.7 | 391 |

- **Removing the liveness checks on an own chain is worth 7% of `bump` and 21% of `sum`** (`own`
  against `direct` at n = 10⁶). It is not more because `dst` is a weak pointer, so reading a
  neighbour's label is still checked: of the three reads per step, ownership removes the check on
  two.
- **Ownership costs 24% more in `build`** (297 against 240 ms at n = 10⁶): pushing an edge on a
  list is `take`, `allocInto`, `put` — three operations, each writing the back-pointer word —
  against the plain store's `alloc` and `set`.
- **The traversal is faster than the hand-written byte version**, which performs no checks at all
  (`sum` 26 against 66 ms at n = 10⁶). The hand version walks with nested `Id.run do` loops, so
  this measures the loop shape rather than the store: a tail recursion compiles to a tighter loop
  than the range iterators do.
- **The byte layout beats `Std.HashMap` in every traversal phase**, and `direct` beats it overall
  at both sizes.
- **`build` pays for `alloc` walking the schema's field list**, calling each codec through the
  schema's dictionary. An experiment that writes the field words at literal offsets, as a
  schema-specific `alloc` would, takes `build` from 28 to 18 ms at n = 10⁵.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in the one slot width the schema
  declares; a variable-length part (an operand array, a string) needs a separate allocation, which
  this version does not provide.
- **One word per field.** Anything wider has to live in a side table. `Char` has no codec yet: it
  needs a proof about valid code points.
- **A store holds fewer than `2^43` slots.** A slot with at least one field takes at least 16
  bytes and a process has
  `2^47` bytes of address space, so reaching that bound means memory is exhausted; `alloc` then
  aborts the process, as Lean's runtime does for an array capacity it cannot represent.
- **A slot is retired after `2^20 - 1` uses.** Its memory stays allocated and is not handed out
  again. A program that allocates and frees in a tight loop retires one slot per million reuses
  of it.
- **`Refine.lean` covers `empty`, `alive`, `get` and `set`.** The same for `alloc` and `free`, and
  for every ownership operation, is not proved yet, so for those the differential test is the only
  check that the byte implementation computes what the model does.
- **A `LivePtr` belongs to one store value.** Code that writes in a loop moves it to the new store
  with `afterSet` and friends, which is free at run time but shows in the source; a store that has
  freed anything invalidates its live pointers, which are then read again from the store.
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
Bytestore/SlotMap/OwnModel.lean  ownership: the model, its invariant and the laws' proofs
Bytestore/SlotMap/OwnImpl.lean   ownership: the byte implementation
Bytestore/SlotMap/OwnSpec.lean   ownership: OwnMap, LivePtr and the laws
Test/Graph.lean              a graph schema, a client proof, and the workload
Test/OwnGraph.lean           the same graph with the edge list owned, and a pass that deletes an edge
Test/DiffTest.lean           the differential test
Test/OwnDiff.lean            the differential test for the ownership operations
Bench/Workload.lean          the workloads on the slot map, on Std.HashMap and on the model
Bench/Hand.lean              the same workloads by hand on two byte arrays, and words with no slots
Bench/Bench.lean             the driver: one variant per process, timed per phase
```

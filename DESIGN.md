# bytestore design

bytestore is a Lean library of mutable data structures whose contents live in flat arrays of 64-bit words.
User code is pure: it passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads directly to the object's slot. Later structures (a hash table with user keys, a
B-tree) reuse the same memory and schema layers.

**There is one definition of each operation.** The slot map is written once, as ordinary Lean, over
a memory of unbounded naturals; its laws are proved about that definition; and the same definition
is what runs, because the memory underneath it is a growable array at run time. Nothing is
written twice and nothing has to be shown to agree with anything.

## What is trusted

**Nothing beyond Lean itself.** A `Mem` is an `Array Nat` taken up to what it reads: in the logic a
`Quotient` by "every address reads the same", and `read` and `write` are `Quotient.lift` of
`Array.getD` and of a write that grows the array with zeros to reach the address. A `Quotient` is
its representative at run time, so the compiled program is the same definition the laws are proved
about, with no `unsafeCast`, no `@[implemented_by]`, no `@[extern]` and no C:

```lean
Mem.empty    : Mem
Mem.read     : Mem → Nat → Nat
Mem.write    : Mem → Nat → Nat → Mem
Mem.readU64  : Mem → Nat → UInt64
Mem.writeU64 : Mem → Nat → UInt64 → Mem
```

```lean
empty.read i = 0
(m.write i v).read j = if j = i then v else m.read j
```

Trusted as for any Lean program: the kernel, the compiler, the runtime. The laws depend on
`propext`, `Classical.choice` and `Quot.sound` and on nothing else.

**Values and addresses.** A `Nat` below `2^63` is stored in the array as a tagged scalar, eight
bytes, with no allocation; one at or above it is a Lean big number, which is allocated. So no
value is out of range, and `writeU64` of a word at or above `2^63` costs an allocation instead of
being a word: measured on a field of such words, a write is 27× and a read back 32× the cost of
one below `2^63`, which is the price of the limit being gone rather than an abort. A header word,
a pointer and every address stay below `2^63`, so nothing else pays it. An address is bounded by
the memory of the machine and by nothing else: a write far
past the end grows the array with zeros and exhausts memory the way `Array.mkArray` does, and a
read past the end answers `0` whatever the address, since `Array.getD` takes a `Nat`.

**Why a program cannot tell two equal memories apart.** `Mem` is a `Quotient`, so a function out of
it must come with a proof that it respects the relation, and a function that respects "every
address reads the same" cannot depend on how long the array is or on what the unwritten tail
holds. There is nothing to seal.

**What the quotient costs.** `Array.getD` of an address inside the array is a bounds check and a
load. A write inside the array is a bounds check and a store in place; at the end of the array it
is a `push`; further out it pushes zeros first (`Mem.putSlow`). The array is not unboxed: a value
is a tagged word, and replacing one is a test of the old value for a reference count, which is
nothing for a scalar.

Making `read` and `readU64` `@[inline]` is what `lincheck` forbids. It would save about 3.5% of
the instructions of `gen`, and the `own` variant's bump then copies the array on every write — its
bump of 10⁵ nodes goes from 9 ms to 30 s — because the inlined read makes the caller hold a
reference to the field memory across the write. `put`, `write` and `writeU64` are inlined, `read`
and `readU64` are not, and `lincheck` is the test that notices if that changes.

Inlining the write side saves 2.5% of the instructions of `gen` (4.08·10⁹ against 4.19·10⁹) for 4%
more object code: a write that lands inside the array becomes a bounds compare and a store at the
call site, and `putSlow`, which is `@[noinline]`, stays one call away. A write takes its memory
owned, so inlining it hands the caller no reference it did not already have, and every `lincheck`
ratio stays at 2.0.

## Layout

```
bytestore/
├── Bytestore.lean
├── Bytestore/
│   ├── Codec.lean             encoding a field value as words
│   ├── Schema/
│   │   ├── Class.lean         Schema, OwnSchema, Ptr and PtrN
│   │   ├── Macro.lean         a field's width, and how a slot is laid out
│   │   └── Syntax.lean        the `slot_schema` command
│   └── MemPrim/
│       ├── Mem.lean           the memory: five primitives and their laws
│       ├── Bits.lean          the header word and how a pointer is packed
│       ├── Store.lean         the slot map: every operation, written once
│       ├── Spec.lean          its invariant, its laws, and MemMap
│       └── Own.lean           ownership: the operations, the invariant, OwnMap, LivePtr
├── Test/                      the models, the differential tests, a client proof
└── Bench/                     the benchmarks, against what a user would write instead
```

`Store.lean` is 323 lines: the whole slot map. `Spec.lean` and `Own.lean` are its proofs.

## Writing a schema

```lean
slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge
```

That gives the kinds, a field type per kind, the `Schema` instance with every proof, a pointer type
per kind (`GKind.Node`), and the typed operations with their laws:

```lean
let (a, s) := GKind.node.new GKind.Store.empty 1 .nil
let (e, s) := GKind.edge.new s a a .nil
let s := GKind.node.setFirstEdge s a (.of e)
GKind.node.label s (GKind.edge.dst s e)
```

**The generated store is the generic store.** `GKind.Store` is an `abbrev` for `MemMap GKind`, and
each accessor is the generic operation at a concrete kind and field:

```lean
@[inline] def GKind.node.label (s : GKind.Store) (p : GKind.Node) : UInt32 :=
  s.get p GKind.NodeField.label
```

So every law is the law from `Spec.lean` — `GKind.node.label_set_self` *is*
`MemMap.get_set_self s p NodeField.label v h` — and the macro emits no `@[implemented_by]` and no
`unsafeCast` at all. A literal kind and field reduce the class, the slot width, the field index and
the codec at compile time, so an access compiles to one borrowed array get, a bounds compare, two
projections and a load, with no match, no dictionary call and no reference counting on the table.

A kind's `new` goes one step further than the accessors. `alloc` initializes the fields by walking
the schema's field list at run time, where a field is a list element rather than a constructor, so
each step reads the field's codec out of the schema and reaches its encoder through a closure. The
macro hands `allocW` a straight line of one `writeField` per field instead, each at a literal
offset and naming the field as a constructor, and `writesFields_of` proves that line writes what
`alloc`'s run writes. So `new` compiles to the claim plus one store per field, with no list, no
codec dictionary and no closure call.

Per kind the macro also emits `GKind.edge.get2`, which reads two of that kind's fields under one
liveness check, per field `GKind.node.modifyLabel`, which reads one and writes it back under one,
and `GKind.node.setFirstEdgeU`, which writes given a liveness proof the caller already holds. For
each pair of kinds it emits `GKind.node.alive_alloc_edge` and `GKind.node.alive_allocW_edge`,
which move such a proof across an allocation of the other kind — the second for the `allocW` form
a generated `new` has — so a read, an allocation and a write back to the same object cost one
check between them. The two fields of `get2` are arguments rather than part of the name, so a
kind gets one definition and not one per pair; at a call site they are constructors, so the
indices and the codecs are still literals:

```lean
let (d, q) := GKind.edge.get2 s e .dst .next
let s := GKind.node.modifyLabel s d (· + 1)
```

`GKind.edge.get2_eq` and `GKind.node.modifyLabel_eq` are `MemMap.get2_eq` and `MemMap.modify_eq`,
so neither needs a law of its own.

A field type with no `Codec` is reported where the schema is written, naming the type.

Own fields are declared in the same place, and the command then generates the `OwnSchema` instance
and an owning store beside the plain one:

```lean
slot_schema OKind where
  | node => label : UInt32, own firstEdge : edge
  | edge => src : Ptr OKind.node, dst : Ptr OKind.node, own next : edge
```

`OKind.OStore` is `OwnMap OKind`, with `OKind.node.onew`, `OKind.node.putFirstEdge`,
`OKind.node.takeFirstEdge`, `OKind.node.firstEdge`, `OKind.node.oowned` and `OKind.node.ofree`, and
the unchecked reads the ownership layer is for: `OKind.node.firstEdgeU` reads the own word given a
proof that the object is alive, `OKind.node.alive_firstEdge` says what it holds is alive, and
`OKind.edge.oalive_oset_node_label` carries such a proof across a data write.

## Slot map

### Schema

A `Schema` is a type `K` of kinds, for each kind its fields, and for each field its type, a codec
and the first word of the slot it takes. Each kind also names a **size class** and that class's slot
width: kinds of one class share a table, and the widths are 1, 2, 3, 4, 6, 8, 12, 16, …, each at
most half again as wide as the one before, so a slot is less than half again as wide as the kind's
fields and a kind pays for its own fields rather than for the widest kind's.

A user's `Codec α n` stores a value in `n` words and proves the round trip, which makes it
lossless: a type with more values than `n` words hold has no codec, so a field of such a type is
rejected where it is declared. `n` belongs to the instance, so `get` and `set` of a field touch
exactly its `n` words and a one-word field is one load or one store.

A schema asks for a `FieldCodec`, which carries both the `Nat` words the store holds and the
`UInt64` words a scalar field is read as, and the proof that they agree below `2^64`. Its
constructor is private: the instances are the one derived from a user's `Codec` and the library's
own for pointer types, whose single `Nat` word is unbounded because a pointer is. So a user cannot
declare an encoding that round-trips in the logic while a word truncates it.

`Schema` also asks for a number per kind, written into every object's header, and the proof that
distinct kinds get distinct numbers — without it a `Ptr k` could be alive on an object of another
kind and its fields read with the wrong codecs. The schema proves that every field's words fit the
slot (`index_fit`) and that two fields of a kind do not overlap (`index_disj`).

### Pointers

`Ptr k` holds one `Nat`: `raw = slot * 2^19 + gen`, the slot number and the slot's generation when
the object was allocated. In the logic `slot` has no bound; at run time a store holds fewer than
`2^43` slots, so `raw < 2^63` and a pointer is an unboxed scalar — no allocation, no reference
count.

### The header word

One header word per slot, contiguous:

```
bit 0        1 while the slot holds an object, 0 while it does not
bits 1-19    the generation, counted up every time the slot is taken
bits 20 up   the kind number, or, while the slot is dead, the free list's link: the next free
             slot plus one, 0 at the end
```

**The top field is unbounded in the logic, and that is what makes every law unconditional.**
Nothing in the laws says a store holds fewer than so many slots: a link grows as a `Nat` and the
arithmetic stays exact. At run time a store that had handed out `2^43` slots would push a header
word to `2^63`, where it stops being a tagged scalar in the array and is stored as a big number —
`64 TiB` of headers away.

The free list lives in the dead headers themselves, so freeing and reusing a slot allocates
nothing, and a header is odd exactly when the slot is live, which is all the liveness test reads.

### Operations

```lean
empty : MemMap K
alloc : MemMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × MemMap K
allocW : MemMap K → (k : K) → (wr : Mem → Nat → Mem) → WritesFields k wr → Ptr k × MemMap K
free  : MemMap K → Ptr k → MemMap K
alive : MemMap K → Ptr k → Bool
get   : MemMap K → Ptr k → (f : Field k) → Ty f              -- a dead pointer reads `dflt f`
getA  : (s : MemMap K) → (p : Ptr k) → (f : Field k) → alive s p → Ty f
get2  : MemMap K → Ptr k → (f g : Field k) → Ty f × Ty g     -- one liveness check for two fields
set   : MemMap K → Ptr k → (f : Field k) → Ty f → MemMap K   -- a dead pointer changes nothing
setA  : (s : MemMap K) → (p : Ptr k) → (f : Field k) → Ty f → alive s p → MemMap K
modify : MemMap K → Ptr k → (f : Field k) → (Ty f → Ty f) → MemMap K
```

`alloc` always succeeds. `getA` takes a proof that the pointer is alive and skips the liveness
check, the way `m[a]` with a proof of `a ∈ m` does for `Std.HashMap`.

A liveness check is a read of the header memory, so one per operation is one header read per
field. `get2` and `modify` need no proof and no new law: they check liveness once and then reach
the same table at the same slot address for both halves, and each is equal to what it replaces
(`get2_eq`, `modify_eq`), including on a dead pointer. `setA` is for the case the two cannot
cover, a read and a write with something else in between: a caller that holds `alive s p` spends
it on the write too. `alive_alloc_kind_ne`, and `alive_allocW_kind_ne` for the `allocW` a
generated `new` goes through, are what carry such a proof across an allocation of another kind —
two kinds with different kind numbers never share a slot, so there is nothing to assume about the
pointer. Together they take the ring benchmark's header reads from 3.6 to 2.7 million per hundred
thousand nodes.

A `MemMap K` is a `Store K` together with the invariant `Wf`, which says that a live slot's header
holds its kind. Every operation returns one, carrying the proof, so a user threads no invariant
through anything.

Underneath, a `Store K` is a `Vector Table 32`, one table per size class, and a `Table` is two
memories — the headers and the fields — the next never-used slot, and the free list's head. The
length is in the type and a schema's `cls k` is a `Fin 32`, so a class's table is reached through
`cls k` as it stands and the access is `lean_array_fget`: no bounds compare and no panic branch, and
no law has a hypothesis about how many tables there are. A class number carrying its own bound is
also what lets one statement of "`k` and `k'` are in one class" serve both the table index and the
address arithmetic, with no conversion between a bounded and an unbounded form. A write takes the
table out of the vector first (`Vector.swapAt`), so the memories inside it are not shared and the
write is in place.

### Laws

| law | statement |
|---|---|
| `get_set_self` | `alive s p → get (set s p f v) p f = v` |
| `get_set_other`, `get_set_field` | writing one location leaves every other location unchanged |
| `get_dead` | `alive s p = false → get s p f = dflt f` |
| `getA_eq_get` | `getA s p f h = get s p f` |
| `get2_eq` | `get2 s p f g = (get s p f, get s p g)` |
| `modify_eq` | `modify s p f g = set s p f (g (get s p f))` |
| `setA_eq_set` | `setA s p f v h = set s p f v` |
| `alive_alloc_kind_ne` | `kindIdx k ≠ kindIdx k' → alive (alloc s k' init).2 p = alive s p` |
| `alive_allocW_kind_ne` | the same of `allocW`, the form a generated `new` allocates through |
| `alive_set` | `set` does not change which pointers are alive |
| `alloc_fresh` | the new pointer was dead and is alive with the given fields; every other pointer keeps its liveness and its fields |
| `free_dead` | after `free s p`, `p` is dead; every other pointer keeps its liveness and its fields |
| `freed_dead_forever` | a pointer that has been freed is dead in every store reached from there |

They hold for every pointer, live or dead, including one built by hand out of a `Nat` too large for
a word: `alive` reads the header of the slot the pointer names, and a slot past the ones in use is
dead. **None of them has a capacity hypothesis**, because the logic's arithmetic has no capacity,
and `getA` is covered by the same laws as `get`.

### Generations and retired slots

`free` clears the live bit and keeps the generation; an `alloc` that reuses the slot increments it,
so every pointer to the slot's earlier objects compares unequal and reads as dead. The kind in the
header makes a pointer of one kind dead on a slot holding another.

A slot whose generation has reached `maxGen = 2^19 - 1` is retired when freed: it leaves the free
list and is never reused, which is what makes `freed_dead_forever` hold with no bound on the number
of operations. A retired slot keeps its memory; a program that allocates and frees in a tight loop
retires one slot per `2^19 - 1` uses of it.

### alloc

`alloc` takes the first slot on the class's free list, or the next never-used one, writes the
header, and then writes each field at its own address. A write makes room for the address it
writes, so nothing above the memory carries a capacity condition: that is what keeps the laws
below free of one.

`allocW` is `alloc` with the run of field writes supplied as a function on the memory, and `alloc`
is `allocW` of `initFields`, so there is one definition and not two. `WritesFields k wr` says `wr`
writes what `alloc`'s run over `fields k` writes, and `allocW_eq` says the two allocate the same
object, so every law of `alloc` holds of it. That is how a generated `new` replaces the run with a
straight line of writes without a second definition to relate. The field values live inside
`WritesFields`, which is a `Prop`, so they are erased at run time.

## Ownership

A schema may mark pointer fields as **own fields**. `OwnMap K` is the slot map with them, and keeps
one more word per slot: a back-pointer to the own field that owns the object in it. Each class gets
a third memory for those words, in a `Vector Mem 32` beside the tables — reached through the same
`cls k : Fin 32`, so a back-pointer access is one `lean_array_fget` and no law has a hypothesis
about how many of those memories there are.

The back-pointer is not the owning field's word index alone but `oaddr * 32 + cls`, plus one, with
`0` meaning unowned. The class has to be in it: two objects of different classes can have the same
slot number, so without it one object's back-pointer could name another object's field, and
`owner_unique` — two own fields holding the same object are the same field — would be false.

### What the operations do

```lean
alloc     : OwnMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × OwnMap K
allocW    : OwnMap K → (k : K) → (wr : Mem → Nat → Mem) → WritesFields k wr → Ptr k × OwnMap K
allocInto : OwnMap K → Ptr k → (o : Own k) → (init) → Ptr (target o) × OwnMap K
put       : OwnMap K → Ptr k → (o : Own k) → Ptr (target o) → OwnMap K
take      : OwnMap K → Ptr k → (o : Own k) → PtrN (target o) × OwnMap K
free      : OwnMap K → Ptr k → OwnMap K
freeAt    : OwnMap K → Ptr k → (o : Own k) → OwnMap K
child     : OwnMap K → Ptr k → (o : Own k) → PtrN (target o)
owned     : OwnMap K → Ptr k → Bool
```

`put` does nothing to an object that already has an owner or into a field that is not empty, and
`free` does nothing to an owned object; `freeAt n o` takes the object out of the field and frees it.
What a freed object's own fields held stays alive and loses its owner, so forgetting to move it out
leaks it rather than leaving a dangling pointer. A weak pointer is an ordinary field of type `Ptr`
or `PtrN`: many may point at one object, and reading through one is checked.

The invariant `OWf` says that every own field of a live object is empty or holds a live object of
the field's target kind whose back-pointer names that field. `alive_childN` is what it buys: what an
own field of a live object holds is alive, so a walk down an owned chain needs no check.

The frame laws say what the operations do *not* change: `get_put` and `get_take` write one own word
and so leave every live object's data fields as they were; `child_set` and `owned_set`, a data write
touches neither an own word nor an owner word; `child_put_other`, `owned_put_other`,
`child_take_other` and `owned_take_other`, `put` and `take` change one own field and one owner word;
`child_alloc_other` and `owned_alloc_other`, `alloc` writes the new object's words only; and
`owned_free_other`, `free` clears the owner words of what the freed object held and no others.

### Live pointers

`OwnMap.LivePtr u k` is a pointer together with a proof that it is alive in the store `u` — one
field at run time, the pointer. `getL` reads a field through one with no liveness check, and
`childN` walks an own field with none either:

```lean
def sumEdges (u : OwnMap OKind) (e : OwnMap.LivePtr u OKind.edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d := u.getL e OEdgeF.dst                       -- no check
    let acc := acc + (u.get d ONodeF.label).toUInt64    -- checked: `dst` is a weak pointer
    let q := u.childN e OEdgeO.next                     -- no check
    if h : q.raw = 0 then acc
    else sumEdges u (u.live e OEdgeO.next h) fuel acc
```

A `LivePtr` belongs to one store value: code that writes in a loop moves it with `afterSet` and
friends, which is free at run time but shows in the source.

## The array under a memory

A memory is an `Array Nat`: word `i` is element `i`, and a `Nat` below `2^63` is stored in the
element itself as a tagged scalar, so a field is eight bytes and a read of it allocates nothing.
`Array.set` writes in place when the array has one reference, and `Array.push` grows it with
doubling capacity, so a run of writes at consecutive new addresses is amortised constant time.
There is no C and no `unsafe` in the library.

## Limits

Where each dimension stops, and what happens past it. Compile-time limits stop the schema from
building; run-time limits never give a wrong answer, at most a slower one.

| Dimension | Limit | Past it |
|---|---|---|
| Fields of one kind | about 50–100 in practice | `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by `cases f <;> cases g`, which is `n²` goals. Measured with one kind of `n` `UInt32` fields at the default `maxHeartbeats`: 25 fields 10 s, 50 fields 25 s, 100 fields a heartbeat timeout after about 5 minutes. A larger `maxHeartbeats` buys a little; the growth stays quadratic. |
| Kinds of one schema | quadratic in the same way | `slotWidth_cls` is `cases k <;> cases k'`; each pair is lighter than a field pair. Not measured. |
| Words of one object | `49152` (class 30) | `classOf` searches up to class 30 and `slotWidth_lt` asks for less than `2^16`; a wider kind gets a width its fields do not fit, and `index_fit` fails when the schema is built. |
| Kind numbers | below `2^31` | `kindIdx_lt`. |
| Reuses of one slot | `maxGen = 2^19 - 1` generations | The slot is retired rather than freed, so a freed pointer stays dead; its words are not reused. |
| Slots of one class | none in the logic | A pointer is `slot * 2^19 + gen`; past about `2^44` slots it is no longer below `2^63` and becomes a Lean big number in a field: correct, slower. |
| Field values | none in the logic | A word at or above `2^63` is a big number in the array. `encbench` measures a `UInt64` field with its top bit set at 6× the time of one below `2^63`. |
| Memory | the machine's | As for any Lean `Array`. |

The fields-per-kind limit is the one a user meets. Its fix is to state `index` as a prefix sum of
the field widths in declaration order and prove disjointness once from that, so the macro's
per-schema obligation is linear.

## Testing

The models the tests compare against live under `Test/`, because that is all they are for:
`Test/Model.lean` and `Test/OwnModel.lean` are the slot map and the ownership layer written again,
independently, over `Nat`-indexed hash maps. Nothing in the library imports them.

| test | what it compares |
|---|---|
| `difftest` | a sequence of allocations, writes, reads and frees on `MemMap` and on the model |
| `owndiff` | the same for the ownership operations |
| `ownfuzz` | the ownership operations on arbitrary pointers: an object owning itself, a cycle of owners, freeing an owned object, taking from an empty field |
| `shapetest` | kinds of different sizes, with fields of one, two and four words |
| `gendiff`, `owngendiff` | the stores `slot_schema` generates, against the models |
| `lincheck` | the ring workload at `n` and `2n`: a silent copy of a memory would show as `n^2` |

The store and the models pack a pointer differently — the models have no 19-bit generation — so
each side keeps its own pointers, and the tests hash what a pointer *leads to* (whether a field is
empty, the label of the object a pointer names) rather than its value.

`LEAN_ABORT_ON_NONLINEAR=1` has no effect on these arrays: it aborts on a copy of an array the
runtime marked linear, and only the old C memory marked its arrays. A silent copy now shows only as
`lincheck` going quadratic.

A branch between taking a store's record apart and writing it holds a second reference to the
memories, and then every write copies them; that is the shape the check is there to catch, and why
the liveness test sits in `alive` rather than at each use of a word.

## Benchmarks

`Bench/Bench.lean` runs one variant per process, timed per phase, because a run that follows another
in the same process reuses memory the first one mapped and is measured faster than it is. The ring
workload builds `n` nodes with two edges each, walks every edge list writing as it goes, then reads
every node and its neighbours. `README.md` has the numbers, against `hand` (the same workload
written directly on word arrays, no store and no proofs), `direct` (the same traversal with no
ownership checks) and `Std.HashMap`.

What they show, in one line: an access is one borrowed array get and a load with no dictionary call
and no reference counting, and what the store costs over hand-written code is the *arithmetic* — an
address is a `Nat`, so computing one is a tagged multiply and add where hand-written code has a
shift and an add in registers.

## Later structures

A hash table with user keys and a B-tree reuse `Mem` and the schema layer unchanged. Neither needs
anything new of the trusted base: they are more `Nat` arithmetic over the same five primitives.

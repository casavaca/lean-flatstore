# The slot map

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads directly to the object's slot, with no hashing. This is Rust's `slotmap` with the
laws proved. The memory under it, codecs and testing are in [`../design.md`](../design.md).

## Writing a schema

```lean
slot_schema Graph where
  node where
    label : UInt32
    firstEdge : Ptr? edge
  edge where
    src : Ptr node
    dst : Ptr node
    next : Ptr? edge
```

A schema is a name of your own and, under it, a block per kind with a line per field. A field's
type is either a type with a `Codec` (`UInt32`), a pointer to a kind of the same schema written by
its bare name (`Ptr node`, or `Ptr? node` for one that may be empty), or an own field, below.

That gives the kinds as `Graph.Kind`, a field type per kind, the `Schema` instance with every
proof, a pointer type per kind (`Graph.Node`), and the typed operations with their laws:

```lean
let (a, s) := Graph.node.new Graph.Store.empty 1 .nil
let (e, s) := Graph.edge.new s a a .nil
let s := Graph.node.setFirstEdge s a (.of e)
Graph.node.label s (Graph.edge.dst s e)
```

**The generated store is the generic store.** `Graph.Store` is an `abbrev` for
`MemMap Graph.Kind`, and each accessor is the generic operation at a concrete kind and field:

```lean
@[inline] def Graph.node.label (s : Graph.Store) (p : Graph.Node) : UInt32 :=
  s.get p Graph.NodeField.label
```

So every law is the law from `Spec.lean` — `Graph.node.label_set_self` *is*
`MemMap.get_set_self s p NodeField.label v h` — and the macro emits no `@[implemented_by]` and no
`unsafeCast` at all. A literal kind and field reduce the class, the slot width, the field index and
the codec at compile time, so an access compiles to one borrowed array get, a bounds compare, two
projections and a load, with no match, no dictionary call and no reference counting on the table.
`MemMap K` is the same store for a schema written by hand.

A kind's `new` goes one step further than the accessors. `alloc` initializes the fields by walking
the schema's field list at run time, where a field is a list element rather than a constructor, so
each step reads the field's codec out of the schema and reaches its encoder through a closure. The
macro hands `allocW` a straight line of one `writeField` per field instead, each at a literal
offset and naming the field as a constructor, and `writesFields_of` proves that line writes what
`alloc`'s run writes. So `new` compiles to the claim plus one store per field, with no list, no
codec dictionary and no closure call.

Per kind the macro also emits `Graph.edge.get2`, which reads two of that kind's fields under one
liveness check, per field `Graph.node.modifyLabel`, which reads one and writes it back under one,
and `Graph.node.setFirstEdgeU`, which writes given a liveness proof the caller already holds. For
each pair of kinds it emits `Graph.node.alive_alloc_edge` and `Graph.node.alive_allocW_edge`,
which move such a proof across an allocation of the other kind — the second for the `allocW` form
a generated `new` has — so a read, an allocation and a write back to the same object cost one
check between them, and `Graph.node.alive_set_node_label` for each kind and field, which moves one
across a write. The two fields of `get2` are arguments rather than part of the name, so a
kind gets one definition and not one per pair; at a call site they are constructors, so the
indices and the codecs are still literals:

```lean
let (d, q) := Graph.edge.get2 s e .dst .next
let s := Graph.node.modifyLabel s d (· + 1)
```

`Graph.edge.get2_eq` and `Graph.node.modifyLabel_eq` are `MemMap.get2_eq` and `MemMap.modify_eq`,
so neither needs a law of its own.

Reading has two forms, as `Std.HashMap` has: the generated getter returns `dflt f` for a dead
pointer — what the field's codec reads out of all-zero words, which is `0`, `false` or the null
pointer for the library's codecs — and the `U` form takes a proof that the pointer is alive and skips
the check:

```lean
if h : Graph.node.alive s p then Graph.node.labelU s p h else 0
```

A field type with no `Codec` is reported where the schema is written, naming the type.

Own fields are declared in the same place, and the command then generates the `OwnSchema` instance
and makes the schema's one store the owning one:

```lean
slot_schema OwnGraph where
  node where
    label : UInt32
    firstEdge : edge?
  edge where
    src : Ptr node
    dst : Ptr node
    next : edge?
```

An own field is the kind's bare name with a `?` after it: the word holds a child of that kind, or
nothing, and owns what it holds. The `?` is not decoration — an own field has to be allowed to be
empty, because the parent is allocated before the child exists. Owning a child that is always
there is a different layout and is not supported yet; writing `next : edge` says so.

A schema generates one store, and for this one `OwnGraph.Store` is `OwnMap OwnGraph.Kind`.
**Its data fields are the plain store's, to the name.** Every function and every theorem listed
above comes out of an owning schema too, with the same name and the same statement —
`OwnGraph.node.new`, `OwnGraph.node.label`, `OwnGraph.node.setLabel`, `OwnGraph.node.labelU`,
`OwnGraph.node.setLabelU`, `OwnGraph.node.modifyLabel`, `OwnGraph.edge.get2`,
`OwnGraph.node.alive`, `OwnGraph.node.free`, and the laws `OwnGraph.node.label_set_self`,
`label_dead`, `labelU_eq`, `setLabelU_eq`, `modifyLabel_eq`, `get2_eq`,
`OwnGraph.node.alive_alloc_edge`, `OwnGraph.node.alive_allocW_edge`,
`OwnGraph.edge.alive_set_node_label` and the one-field-at-a-time
`OwnGraph.edge.dst_setSrc`. So code written against the data fields of a store does not change
when a field of that schema starts owning what it points at.

What ownership adds is the own fields' own operations: `OwnGraph.node.firstEdge`,
`OwnGraph.node.putFirstEdge` and `OwnGraph.node.takeFirstEdge`, plus `OwnGraph.node.owned`, which
says whether something owns the object. Then the unchecked reads the ownership layer is for:
`OwnGraph.node.firstEdgeU` reads the own word given a proof that the object is alive, and
`OwnGraph.node.alive_firstEdge` says what it holds is alive.

One law reads differently in the two stores, and it is the law ownership is about:
`Graph.node.free_dead` says a freed object is dead, where `OwnGraph.node.free_dead` says so of an
object nothing owns (`OwnGraph.node.owned s p = false`). `free` leaves an owned object alone —
that is what makes an own field of a live object always hold a live object.

## Schema

A `Schema` is a type `K` of kinds, for each kind its fields, and for each field its type, a codec
and the first word of the slot it takes. Each kind also names a **size class** and that class's slot
width: kinds of one class share a table, and the widths are 1, 2, 3, 4, 6, 8, 12, 16, …, each at
most half again as wide as the one before, so a slot is less than half again as wide as the kind's
fields and a kind pays for its own fields rather than for the widest kind's.

`Schema` also asks for a number per kind, written into every object's header, and the proof that
distinct kinds get distinct numbers — without it a `Ptr k` could be alive on an object of another
kind and its fields read with the wrong codecs. The schema proves that every field's words fit the
slot (`index_fit`) and that two fields of a kind do not overlap (`index_disj`).

## Pointers

`Ptr k` holds one `Nat`: `raw = slot * 2^19 + gen`, the slot number and the slot's generation when
the object was allocated. In the logic `slot` has no bound; below `2^44` slots `raw < 2^63`, so a
pointer is an unboxed scalar — no allocation, no reference count.

## The header word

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

## Operations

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

## Laws

The laws of the slot map and of ownership, no `sorry`, depending only on `propext`,
`Classical.choice` and `Quot.sound`. **None of them has a capacity hypothesis**: the store's
arithmetic is `Nat`, so the laws hold of every store, and a run-time limit is only memory,
not a side condition.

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
| `raw_ne_zero` | a live pointer is not the default pointer |
| `alloc_fresh` | the new pointer was dead and is alive with the given fields; every other pointer keeps its liveness and its fields |
| `free_dead` | after `free s p`, `p` is dead; every other pointer keeps its liveness and its fields |
| `freed_free_self`, `freed_set`, `freed_free`, `freed_alloc`, `not_alive_of_freed` | a pointer that has been freed reads as dead in every store reached from there, however many operations later |

They hold for every pointer, live or dead, including one built by hand out of a `Nat` too large for
a word: `alive` reads the header of the slot the pointer names, and a slot past the ones in use is
dead. They carry no invariant for the client to thread through, and `getA` is covered by the same
laws as `get`. `Test/Graph.lean` proves a client fact (`addEdge` puts the new edge at the head of
the list) from the laws alone.

## Generations and retired slots

`free` clears the live bit and keeps the generation; an `alloc` that reuses the slot increments it,
so every pointer to the slot's earlier objects compares unequal and reads as dead. The kind in the
header makes a pointer of one kind dead on a slot holding another.

A slot whose generation has reached `maxGen = 2^19 - 1` is retired when freed: it leaves the free
list and is never reused, which is what makes a freed pointer dead forever with no bound on the
number of operations. A retired slot keeps its memory; a program that allocates and frees in a
tight loop retires one slot per `2^19 - 1` uses of it.

## alloc

`alloc` takes the first slot on the class's free list, or the next never-used one, writes the
header, and then writes each field at its own address. A write makes room for the address it
writes, so nothing above the memory carries a capacity condition: that is what keeps the laws
free of one.

`allocW` is `alloc` with the run of field writes supplied as a function on the memory, and `alloc`
is `allocW` of `initFields`, so there is one definition and not two. `WritesFields k wr` says `wr`
writes what `alloc`'s run over `fields k` writes, and `allocW_eq` says the two allocate the same
object, so every law of `alloc` holds of it. That is how a generated `new` replaces the run with a
straight line of writes without a second definition to relate. The field values live inside
`WritesFields`, which is a `Prop`, so they are erased at run time.

## Ownership

`OwnMap K` is the slot map where the schema marks some pointer fields as **own fields**. Every
object has at most one owner, and an object is freed through its owner, so an own field of a live
object always holds a live object. `OwnMap` carries that invariant, and keeps one more word per
slot: a back-pointer to the own field that owns the object in it. Each class gets a third memory
for those words, in a `Vector Mem 32` beside the tables — reached through the same `cls k : Fin 32`,
so a back-pointer access is one `lean_array_fget` and no law has a hypothesis about how many of
those memories there are.

The back-pointer is not the owning field's word index alone but `oaddr * 32 + cls`, plus one, with
`0` meaning unowned. The class has to be in it: two objects of different classes can have the same
slot number, so without it one object's back-pointer could name another object's field, and
`owner_unique` — two own fields holding the same object are the same field — would be false.

For a schema written by hand, `OwnMap K` is the same store as the generated `OwnGraph.Store`:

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

### What the operations do

```lean
alloc     : OwnMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × OwnMap K
allocW    : OwnMap K → (k : K) → (wr : Mem → Nat → Mem) → WritesFields k wr → Ptr k × OwnMap K
allocInto : OwnMap K → Ptr k → (o : Own k) → (init) → Ptr (target o) × OwnMap K
put       : OwnMap K → Ptr k → (o : Own k) → Ptr (target o) → OwnMap K
take      : OwnMap K → Ptr k → (o : Own k) → Ptr? (target o) × OwnMap K
free      : OwnMap K → Ptr k → OwnMap K
freeAt    : OwnMap K → Ptr k → (o : Own k) → OwnMap K
child     : OwnMap K → Ptr k → (o : Own k) → Ptr? (target o)
owned     : OwnMap K → Ptr k → Bool
```

On the data fields an `OwnMap` is a `MemMap`: `alive`, `get`, `getA`, `get2`, `set`, `setA` and
`modify` are all there, with the same signatures and the same laws under the same names, so the
list above is what ownership *adds* rather than what the store has.

`put` does nothing to an object that already has an owner or into a field that is not empty, and
`free` does nothing to an owned object; `freeAt n o` takes the object out of the field and frees it.
What a freed object's own fields held stays alive and loses its owner, so forgetting to move it out
leaks it rather than leaving a dangling pointer. A weak pointer is an ordinary field of type `Ptr`
or `Ptr?`: many may point at one object, and reading through one is checked.

The invariant `OWf` says that every own field of a live object is empty or holds a live object of
the field's target kind whose back-pointer names that field. `alive_childN` is what it buys: what an
own field of a live object holds is alive, so a walk down an owned chain needs no check.

| law | what it says (ownership) |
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
| `get_set_self`, `get_set_other`, `get_set_field`, `get_dead`, `getA_eq_get`, `get2_eq`, `setA_eq_set`, `modify_eq`, `alive_set`, `alive_alloc_kind_ne`, `alive_allocW_kind_ne`, `raw_ne_zero` | the data-field laws of the plain slot map, over the owning store, word for word |
| `free_dead` | after `free s p` of an object nothing owns, `p` is dead; the plain store's law without the hypothesis, because there `free` never refuses |

### Live pointers

`OwnMap.LivePtr u k` is a pointer together with a proof that it is alive in the store `u` — one
field at run time, the pointer. `getL` reads a field through one with no liveness check, and
`childN` walks an own field with none either, because the invariant already gives the result's
liveness:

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
friends, which is free at run time but shows in the source; a store that has freed anything
invalidates its live pointers, which are then read again from the store.

## Limits

Where each dimension stops, and what happens past it. Compile-time limits stop the schema from
building; run-time limits never give a wrong answer, at most a slower one.

| Dimension | Limit | Past it |
|---|---|---|
| Fields of one kind | about 50–100 in practice | `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by `cases f <;> cases g`, which is `n²` goals. Measured with one kind of `n` `UInt32` fields: 25 and 50 fields build, 100 fields exceeds the default `maxHeartbeats` (200000), which counts work and not time. A larger `maxHeartbeats` buys a little; the growth stays quadratic. |
| Kinds of one schema | quadratic in the same way | `slotWidth_cls` is `cases k <;> cases k'`; each pair is lighter than a field pair. Not measured. |
| Words of one object | `49152` (class 30) | `classOf` searches up to class 30 and `slotWidth_lt` asks for less than `2^16`; a wider kind gets a width its fields do not fit, and `index_fit` fails when the schema is built. |
| Kind numbers | below `2^31` | `kindIdx_lt`. |
| Reuses of one slot | `maxGen = 2^19 - 1` generations | The slot is retired rather than freed, so a freed pointer stays dead; its words are not reused. |
| Slots of one class | none in the logic | A pointer is `slot * 2^19 + gen`; past about `2^44` slots it is no longer below `2^63` and becomes a Lean big number in a field: correct, slower. |
| Field values | none in the logic | A word at or above `2^63` is a big number in the array. `encbench` measures allocating a kind whose `UInt64` field has its top bit set at 5.3× the instructions of one below `2^63`. |
| Memory | the machine's | As for any Lean `Array`. |

The fields-per-kind limit is the one a user meets. Its fix is to state `index` as a prefix sum of
the field widths in declaration order and prove disjointness once from that, so the macro's
per-schema obligation is linear.

- **Objects are fixed size.** Every kind's fields must fit in its slot; a variable-length part (an
  operand array, a string) needs a separate allocation, which this version does not provide.
- **A field is a fixed number of words.** A type whose values do not fit in a fixed number of
  words has to live in a side table. `Char` has no codec yet: it needs a proof about valid code
  points.
- **An address is a `Nat`**, so computing one is a tagged multiply and add with a small-integer
  check (see the benchmarks). The lever that would remove it is a memory whose addresses are
  `UInt64`, which puts a capacity bound back into the memory rather than arithmetic the kernel
  checks; it has not been taken.
- **A `UInt64` field whose values have the top bit set costs 5.3× the instructions** of one below
  `2^63` in `encbench` — writing it allocates a big number and reading it back as a word unpacks it.
  Nothing else in the store reaches `2^63`: a header word, a pointer and every address stay below
  it.

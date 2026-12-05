# bytestore design

bytestore is a Lean library of mutable data structures whose contents live in flat byte arrays.
User code is pure: it passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.
Proofs about user code use laws that are stated on a mathematical model with no capacity limit.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads directly to the object's slot. Later structures (a hash table with user keys, a
B-tree) reuse the same memory and encoding layers.

## Writing a schema

A schema is written with `slot_schema`, which generates it:

```lean
slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge
```

That gives the kinds, a field type per kind, the `Schema` instance with every proof, a pointer
type per kind (`GKind.Node`), and for each kind a store with the typed operations and their laws:

```lean
let (a, s) := GKind.node.new GKind.Store.empty 1 .nil
let (e, s) := GKind.edge.new s a a .nil
let s := GKind.node.setFirstEdge s a (.of e)
GKind.node.label s (GKind.edge.dst s e)
```

The widths and the offsets are worked out where the schema is written, by synthesizing each field
type's `FieldCodec` and reducing its `words`, so a field access is a load at a literal offset and
`alloc` writes its fields at literal offsets with no walk over the field list. A field type with no
`Codec` is reported there, naming the type.

Own fields are declared in the same place, and then the command generates the `OwnSchema`
instance and an owning store beside the plain one:

```lean
slot_schema OKind where
  | node => label : UInt32, own firstEdge : edge
  | edge => src : Ptr OKind.node, dst : Ptr OKind.node, own next : edge
```

That gives `OKind.OStore`, with `OKind.node.onew`, `OKind.node.putFirstEdge`,
`OKind.node.takeFirstEdge`, `OKind.node.firstEdge`, `OKind.node.oowned`, `OKind.node.ofree` and
the data-field accessors. Its representation keeps the back-pointer array per class beside the
header and field arrays. In the logic it is an `OwnMap`, so every law and every `LivePtr` is
`OwnMap`'s, unfolded through one definition.

For the walk that the ownership layer is for, the command also emits the unchecked reads: given a
proof that an object is alive, `OKind.node.firstEdgeU` reads the own word with no liveness test,
`OKind.node.alive_firstEdge` says what it holds is alive — the invariant — and
`OKind.edge.oalive_oset_node_label` carries such a proof across a data write. So a walk down an
owned list reads one word per step and checks nothing, and the proofs are the user's only
obligation. On the ring workload that is **37.2 ms at n = 10⁵ and 399 ms at 10⁶, against 74.2 and
705 for the same walk on the generic `OwnMap`** — about twice as fast.

**The generated store is the fast one**, and the one to use. Its byte arrays are record fields,
one pair per size class, so an access is a projection the compiler borrows; the generic `SlotMap`
holds them in an `Array`, where every access is an owned reference and so pays a reference-count
increment and decrement. On the ring workload the generated store runs in 21.7 ms at n = 10⁵ and
217 ms at 10⁶, against 32.3 and 314 for the best generic path. `SlotMap` remains for a schema
written by hand, and for the ownership layer, which the macro does not generate yet.

## Layout

```
bytestore/
├── c/
│   ├── mem.c                  64-bit load and store on a ByteArray, and the capacity abort
│   └── verify/                CBMC harnesses for mem.c
├── Bytestore.lean
├── Bytestore/
│   ├── Schema/
│   │   ├── Macro.lean         what a field's width is, and how a slot is laid out
│   │   ├── Syntax.lean        the `slot_schema` command
│   │   └── Runtime.lean       what a generated store calls: the liveness test, claim, free
│   ├── Mem.lean               word memory over ByteArray; the logical read64/write64
│   ├── Codec.lean             encoding field values as words
│   ├── Bits.lean              arithmetic lemmas
│   └── SlotMap/
│       ├── Spec.lean          the user-facing type, its operations and laws
│       ├── Model.lean         the unbounded model the laws are proved on
│       ├── Impl.lean          the byte implementation
│       ├── Refine.lean        the byte implementation agrees with the model
│       ├── OwnModel.lean      ownership: the model and its invariant
│       ├── OwnImpl.lean       ownership: the byte implementation
│       └── OwnSpec.lean       ownership: `OwnMap`, `LivePtr` and the laws
├── Test/                      differential tests, one per structure
└── Bench/                     benchmarks against the Std structure the user would otherwise write
```

Each structure has the same four parts. `Spec` is all a user imports and reads. `Model` and
`Impl` are two programs for the same operations. `Refine` proves that `Impl` computes what `Model`
computes for as long as the capacity limit is not reached.

## Slot map

### Schema

A user describes the objects with a `Schema`: a type `K` of kinds, for each kind its fields, and
for each field its type, a codec, and the first word of the slot it takes. Each kind also names a
**size class** and the slot width of that class: kinds of one class share a table of slots, and
`classOf`/`classWidth` suggest the widths 1, 2, 3, 4, 6, 8, 12, 16, …, each at most half again as
wide as the one before, so a slot is less than half again as wide as the kind's fields. A kind
therefore pays for its own fields rather than for the widest kind's.

A user's `Codec α n` stores a value in `n` words: `encW : α → Fin n → UInt64` gives the words and
`decW : (Fin n → UInt64) → α` reads a value back, with a proof that decoding an encoded value
returns it. `n` belongs to the instance, so it is fixed where the schema is written: the compiled
`get` and `set` of a field read and write exactly its `n` words, a one-word field is one load or
one store, and no array of words is built. The law makes a codec lossless: a type with more values
than `n` words hold has no codec of `n` words, so a field of such a type is rejected where the
schema is written, and the way to store one is as objects with pointer fields, or in a table
beside the store.

The schema proves that every field's words fit in the slot (`index_fit`) and that the words of two
fields of a kind do not overlap (`index_disj`).

A schema asks for a `FieldCodec`, which carries both the `Nat` words the model stores and the
`UInt64` words the implementation stores, and the proof that they agree below `2^64`. Its
constructor is private: the only instances are the one derived from a user's `Codec`, whose `Nat`
words are the words, and the library's own for pointer types, a single `Nat` word that is
unbounded because a pointer is. So a user cannot declare an encoding that round-trips in the logic
while the implementation truncates it.

`Schema` also asks for a number per kind, written into every object's header, and for the proof
that distinct kinds get distinct numbers. Without that proof a `Ptr k` can be alive on an object
of another kind, and its fields are then read with the wrong codecs.

### Pointers

`Ptr k` is a pointer to an object of kind `k`. It holds one `Nat`:

```
raw = slot * 2^20 + gen
```

`slot` is the slot number and `gen` the generation of the slot when the object was allocated. In
the logic `slot` has no bound. At run time a store holds fewer than `2^43` slots (see Capacity),
so `raw < 2^63` and the pointer is an unboxed scalar: no allocation, no reference count.

### Operations

```lean
empty : SlotMap K
alloc : SlotMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × SlotMap K
free  : SlotMap K → Ptr k → SlotMap K
alive : SlotMap K → Ptr k → Bool
get   : SlotMap K → Ptr k → (f : Field k) → Ty f              -- a dead pointer reads the default
getA  : (s : SlotMap K) → (p : Ptr k) → (f : Field k) → alive s p → Ty f
set   : SlotMap K → Ptr k → (f : Field k) → Ty f → SlotMap K  -- a dead pointer changes nothing
```

`alloc` always succeeds. `getA` takes a proof that the pointer is alive and skips the liveness
check, the way `m[a]` with a proof of `a ∈ m` does for `Std.HashMap`:

```lean
if h : s.alive p then s.getA p f h else fallback
```

### Laws

Each law relates one operation to the state before it:

| law | statement |
|---|---|
| `get_set_self` | `alive s p → get (set s p f v) p f = v` |
| `get_set_other` | writing one field leaves every other field of every object unchanged |
| `get_dead` | `alive s p = false → get s p f = default` |
| `getA_eq_get` | `getA s p f h = get s p f` |
| `alive_set` | `set` does not change which pointers are alive |
| `alloc_fresh` | the new pointer was dead and is alive with the given fields; every other pointer keeps its liveness and fields |
| `free_dead` | after `free s p`, `p` is dead; every other pointer keeps its liveness and fields |
| `freed_dead_forever` | a pointer that has been freed is dead in every store reached from there by the operations above |

`freed_dead_forever` is stated with a predicate `Freed s p` that `free` establishes, that every
operation preserves, and that implies `alive s p = false`.

### Generations and retired slots

A slot's header records whether it holds a live object, the object's kind, and the slot's
generation. `free` clears the live bit and keeps the generation. `alloc` that reuses a slot
increments the generation, so every pointer to the slot's earlier objects compares unequal and
reads as dead. The kind in the header makes a pointer of one kind dead on a slot that holds
another kind.

A slot whose generation has reached `2^20 - 1` is retired when it is freed: it does not return to
the free list and is never reused. A pointer therefore never matches a later object in its slot,
which is what makes `freed_dead_forever` hold without a bound on the number of operations. A
retired slot keeps its memory; a program that allocates and frees in a tight loop retires one slot
per `2^20 - 1` uses of it, the generations `1` to `2^20 - 1`.

### Capacity

A slot of a kind with at least one field takes at least 16 bytes (the header word and the field
word), and Linux gives a process `2^47` bytes of address space by default, so a process holds
fewer than `2^43` such slots. A schema all of whose kinds have no fields at all would fit twice as
many, and the limit then bounds the store before memory does.
`alloc` aborts the process when the store would need slot `2^43 - 1`, one below that, so that
every free-list link — a slot number plus one — stays below `2^43`. Reaching that limit means memory
is already exhausted, so this abort is the same event as an out-of-memory abort, and it is handled
the way Lean's own runtime handles an array capacity that cannot be represented
(`lean_mk_empty_array_with_capacity` in `lean.h`): it calls `lean_internal_panic_out_of_memory`.

### The free list

A freed slot goes on a list whose head the store keeps and whose links live in the dead slots
themselves: a dead header keeps the next slot number plus one in the bits a live header uses for
the kind (1 to 31) and the twelve top bits (52 to 63), while bit 0 stays `0` and the generation
keeps bits 32 to 51. Freeing and reusing a slot therefore allocates nothing. A header is still
even exactly when the slot is dead, which is all the liveness test reads.

### Model

The model is a pure description with unbounded naturals: for each class the next fresh slot and
the free list, and for each slot its header and field words as `Nat`. The slots of all classes
live in one space — slot `s` of class `c` is the model's slot `s * 32 + c` — so objects of
different classes never share a header or a field word, although their pointers can be the same
number. Field words have a stride of `65536`, the largest slot width. The laws are proved on the
model. The refinement relation maps the chain in the dead headers to that list, and relates header
words exactly only for live slots: a dead header holds a link on the byte side, so for those only
its parity is related.

### Implementation

The implementation keeps one `Table` per class — a header array, one word per slot, and a field
array, the class's slot width per slot — in an `Array Table` indexed by the class. A write goes
through `Array.modify`, which takes the table out of the array first, so the byte arrays inside it
are not shared and the write is in place. The class of a kind is a literal wherever `get` and
`set` are inlined, so reaching the table is one array read.

Reading a byte array out of an array hands back an owned reference, which the compiler cannot
borrow, so every access pays a reference-count increment and decrement that a store whose arrays
are record fields does not: on the ring workload, whose kinds are all of one width, that is 30% to
70%. Splitting the table into per-component arrays, and giving class `0` its arrays as record
fields, both measured worse. What removes it is generating the store type per schema, with one
pair of fields per class, which is what the schema macro is for. An array grows in steps of at
least 512 words and writes only the bytes of the step; the array's capacity, which the runtime grows
geometrically, leaves the rest of the memory untouched, so a program faults in only the memory it
uses. Offsets are computed in `UInt64`.

Every `implemented_by` wrapper of an operation that takes a store is `@[inline]`, so `get` and
`set` at a literal field compile to reads or writes at constant offsets with the codec inlined.
`alloc` writes the fields by walking the schema's field list, where the field is a variable, so it
calls each codec through the schema's dictionary; it calls `encN`, whose `Nat` words are unboxed
scalars below `2^63`, rather than `encW`, whose `UInt64` words would be allocated on the heap.

### Linking the implementation to the model

`SlotMap K` is defined as the model's state, so the laws and every user proof speak about the
model. Every operation on `SlotMap K` carries `@[implemented_by]` pointing to an `unsafe`
function that reinterprets the value as the implementation's state with `unsafeCast`, runs the
implementation, and casts the result back. `empty` builds the implementation's state, and the
constructor of `SlotMap K` is private, so at run time every `SlotMap K` is an implementation state.

`Refine.lean` proves that the implementation computes what the model computes, whenever every
table holds fewer than `2^43` slots. It relates each class's table to the model's slots of that
class; `window` is the lemma that turns one side's range of words into the other's, since the two
sides use different strides. It covers every operation of the slot map: `empty`, `alive`, `get`,
`set`, `free` and `alloc`.

`free` is where the free list enters the proof: the freed slot was live, so it is on no class's
list, and `Chain.write_other` says that writing a word that is not on the list leaves the list
alone, while `linkOfU_deadHdrU` says the new head's dead header links to the old one. A slot at its
last generation is retired, and then the list does not change at all.

`alloc` is the other half of the free list. `claim` reads the generation of the slot it reuses out
of that slot's dead header, so the relation relates a dead header's generation as well as its
parity: `hdr_dead` says the byte side's word is even and that `genHU` of it is the model's `genH`,
which holds because a dead header is `deadHdrU g + linkBitsU l` and the link uses bits 1 to 31 and
52 to 63 while the generation has bits 32 to 51. From there `claim_rel` shows the two sides pick
the same slot — `Chain` says a zero head means an empty list, and a non-zero head names the list's
first slot — and hand out the same generation; `relTab_growW` and `Chain.grow` carry the relation
through the growth that a never-used slot needs, and the free list of the reused slot survives the
header write by `Chain.write_other`. `write_rel` then does one matched field write, `initFields_rel`
a run of them, and `alloc_rel` composes the two halves. `alloc` needs two things of its caller
beyond what `set` needs: room for another slot of the class (`next + 1 < 2^43`, which is also where
the byte side's slot limit aborts) and initial field words that fit a word (what `ptrWord` aborts
on).

### Sealing the model

`SlotMap K` holds its model in a `Sealed (Model K)` (`Bytestore/Sealed.lean`), whose fields are a
predicate that holds of the model alone, the proof that it does, and a `Squash` of an opaque type.
A private constructor alone would not be enough: Lean generates a public `casesOn` for every
structure, so `SlotMap.casesOn s (fun m => m.next)` would read the byte implementation as a model
and the program would use a `UInt64` as a pointer. Through a `Sealed`, eliminating a store yields
only a predicate and a proof, which the compiler erases, and a `Squash`, which can be consumed
only by a function into a subsingleton. Reading the model is `Sealed.val`, which goes through
`Classical.choose` and so is noncomputable. `Test/Sealed.lean` records the attempts.

The `Squash` of an opaque type is there so that the compiler represents a store as a reference
counted object: a structure all of whose fields are erased compiles to a scalar.

### What is trusted

- Lean's kernel, compiler and runtime, as for any Lean program.
- The `implemented_by` wrappers: each casts its arguments, calls the implementation and casts the
  result. Every `SlotMap K` is an implementation state at run time, because the constructor is
  private and the model is sealed (below).
- The two aborts: at `2^43` slots, which happens only when memory is exhausted, and on writing a
  pointer whose `raw` does not fit in 63 bits into a field (`ptrWord`). `alloc` returns no such
  pointer before the first abort, so only a pointer built by hand with `Ptr.mk` reaches the
  second. Either way the program stops; it never reads back a different value from the logic's.
- `c/mem.c`, which CBMC checks against the Lean definitions for every input (see below).
- That the byte implementation of `getA` computes what the model does: it is the one read that
  does not test liveness, and `Refine.lean` says nothing about it. The same goes for every
  ownership operation and for the stores `slot_schema` generates; for those the differential tests
  are the only check. Every operation of the slot map itself — `empty`, `alive`, `get`, `set`,
  `free` and `alloc` — is proved.

A pointer *passed to* an operation needs no assumption either. `Ptr.mk` is public, so `raw` can
exceed a word; `alive` tests `Impl.fitsW` before anything else, so such a pointer is dead, and
the model has it dead as well, because its slot is past `next`. Every operation that uses a
pointer's word tests `alive` first, and `alive_eq`, `get_eq` and `set_rel` hold for every pointer,
however it was built.

The test sits in `alive` rather than at each use of a word for a reason worth keeping: a branch
between taking the store's record apart and writing it holds a second reference to the byte
arrays, and then every write copies them. That is what `LEAN_ABORT_ON_NONLINEAR=1` catches.

## Ownership

A schema may mark pointer fields as **own fields**. `OwnMap K` is the slot map with them, and it
keeps one more word per slot: a back-pointer to the own field that owns the object in it, the
field's word index plus one, or `0` when nothing owns it. The implementation gives each class its
own back-pointer array, indexed by the slot as its table is; one array for every class, indexed as
the model indexes its slots, would leave 31 words unused per slot and cost 86% on the ring
workload.

The frame laws say what the ownership operations do *not* change. On the data side:
`get_alloc_self`, a new object has the fields it was given, and `get_put` and `get_take`, which
write one own word and so leave every live object's data fields as they were. On the own side:
`child_set` and `owned_set`, a data write touches neither an own word nor an owner word;
`child_put_other`, `owned_put_other`, `child_take_other` and `owned_take_other`, which say `put`
and `take` change one own field and one owner word; `child_alloc_other` and `owned_alloc_other`,
which say `alloc` writes the new object's words only; and `owned_free_other`, which says `free`
clears the owner words of what the freed object held and no others.

The invariant `Wf` is that every own field of a live object is empty or holds a live object of the
field's target kind, whose back-pointer names that field. `OwnMap` carries `Wf` in the type, so
every law below holds with no hypothesis, and every operation is proved to keep it.

### What the operations do

```lean
alloc     : OwnMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × OwnMap K
allocInto : OwnMap K → Ptr k → (o : Own k) → (init) → Ptr (target o) × OwnMap K
put       : OwnMap K → Ptr k → (o : Own k) → Ptr (target o) → OwnMap K
take      : OwnMap K → Ptr k → (o : Own k) → PtrN (target o) × OwnMap K
free      : OwnMap K → Ptr k → OwnMap K
freeAt    : OwnMap K → Ptr k → (o : Own k) → OwnMap K
child     : OwnMap K → Ptr k → (o : Own k) → PtrN (target o)
owned     : OwnMap K → Ptr k → Bool
```

`alloc` gives an object with empty own fields and no owner. `put` fills an empty own field with a
live unowned object and records the back-pointer; it does nothing otherwise, so an object never
gets a second owner. `take` empties the field and clears the back-pointer, which is how ownership
moves from one field to another. `free` does nothing to an owned object: an object is freed through
its owner, with `freeAt` (`take` then `free`). What the freed object's own fields held stays alive
and loses its owner — one level, not recursive — so a program that frees an object holding others
without moving them out first leaks them; it never reads a dangling pointer.

`set` writes data fields only; own fields change only through `put` and `take`. A **weak** pointer
is an ordinary data field of type `Ptr` or `PtrN`: it may point anywhere, there may be many of
them, and reading through one is checked, so after the object it names is freed it reads the
default value.

### Live pointers

`LivePtr u k` is a pointer together with a proof that it is alive in the store `u`. It is one field
at run time — the pointer — because the proof is erased.

```lean
getL   : (u : OwnMap K) → LivePtr u k → (f : Field k) → Ty f      -- no liveness check
childN : (u : OwnMap K) → LivePtr u k → (o : Own k) → PtrN (target o)   -- no liveness check
live   : (u : OwnMap K) → (x : LivePtr u k) → (o : Own k) → (u.childN x o).raw ≠ 0 →
           LivePtr u (target o)
```

`childN` needs no check because `Wf` already says the object an own field of a live object holds is
alive; `alive_childN` is that step, and `live` packages it. So a walk down a chain of own fields
reads one word per step and nothing else, and allocates nothing: the `Option` is avoided by testing
`raw ≠ 0`, which is why `childN` returns a `PtrN` rather than an `Option (LivePtr …)`.

A `LivePtr` is tied to one store value. `afterSet`, `afterPut`, `afterTake` and `afterAlloc` move
one to the store an operation returns — each is the identity on the pointer — and `afterFree` does
too, given that the pointer is not the freed one. Indexing a `LivePtr` by a count of frees instead
of by the store would be unsound: two stores derived from the same parent can have freed the same
number of objects and different ones.

### What ownership trusts

The ownership operations are linked to their byte implementation by `@[implemented_by]` and
`unsafeCast`, as the plain slot map's are, and `OwnMap` holds its model sealed, so at run time
every `OwnMap` is an `OwnImpl`. `Refine.lean` does **not** cover them: the byte
implementation of `put`, `take`, `free`, `freeAt`, `alloc` and `allocInto`, and of the
back-pointer array, is checked by the differential test only.

## 64-bit memory access

`Mem.lean` defines `read64` and `write64` in Lean by assembling and splitting eight bytes in little
endian order; all proofs use these definitions. `@[extern]` replaces them at run time with the two
functions in `c/mem.c`. The C follows these rules:

- Copy bytes with `memcpy` and assemble the word with shifts on `uint64_t`. This has no pointer
  casts, no aliasing, no signed arithmetic, and does not depend on the machine's byte order.
- Take ownership and exclusivity exactly as `lean_float_array_uset` in `lean.h` does: the store
  calls `lean_sarray_ensure_exclusive` and writes into the result.
- Check the bounds once, so an out-of-range offset behaves as the Lean definition says.

`c/verify/` holds a CBMC harness for each function. It includes `c/mem.c` itself, with
`c/verify/stub/lean/lean.h` standing in for the Lean runtime, and asserts that the function agrees
with the Lean definition, transcribed into C in the harness. It runs the function on symbolic
bytes, a symbolic offset over the whole range of a `UInt64` and a symbolic array size up to 24,
with bounds, pointer, conversion and overflow checks on. The functions have no loops, so for each
size the check covers every input.

`c/verify/run.sh` builds `c/verify/santest.c` — the same two functions over the offsets around
the bounds, including `UINT64_MAX` — with gcc and clang, at `-O0` and `-O3`, under
`-fsanitize=undefined,address`; `c/verify/run.sh cbmc` also runs CBMC (`cbmc` on `PATH`, or
`CBMC=<path>`).

## Testing

- **Differential test**: random sequences of operations run on the model and on the
  implementation; every observation (`get`, `alive`, returned pointers) must agree. `difftest`
  covers the plain slot map, `owndiff` the ownership operations, including the owner bits and
  reads through pointers freed earlier.
- **The generated owning store**: `owngendiff` runs allocations, writes, puts, takes and frees on
  the owning store `slot_schema` generates and on `OwnMap`, on arbitrary pointers including dead
  ones, owned ones and pointers of the wrong kind, comparing a hash of every step. `OwnMap` is
  checked against the model by `owndiff`, so agreement carries through.
- **The generated store**: `gendiff` runs random allocations, writes, reads and frees on the store
  `slot_schema` generates and on the model, through pointers of both kinds including dead ones,
  and compares a hash of every step. This is what stands behind the `implemented_by` wrappers the
  macro emits.
- **Shapes**: `shapetest` runs kinds of different sizes with fields of one, two and four words,
  and reads every object through a pointer of each kind, against the model.
- **Fuzzing the ownership operations**: `ownfuzz` runs them on arbitrary pointers out of
  everything ever allocated, dead ones included, so it covers putting an object that already has
  an owner, putting into a field that is not empty, self-ownership, cycles of owners, freeing an
  owned object and taking from an empty field. It compares the whole sequence of per-step hashes
  of what the two sides answer.
- **No copies**: the store is marked with `markLinear` and the tests run with
  `LEAN_ABORT_ON_NONLINEAR=1`, so a write that would copy the store aborts the test. `lincheck`
  covers what that does not: it times the ring workload at `n` and at `2n` and fails if any
  variant's time grows by `3×` or more, which is what a silent copy per write looks like.
- **C**: `c/verify/run.sh` (above).

## Benchmarks

Each benchmark runs the same program on the slot map, on the owning slot map, on the model, written
by hand on the same two byte arrays without schema or codec, and as the code a user would write
without this library, `Std.HashMap Id Record` with a counter for ids (the baseline to beat). Each
variant runs in its own process and is reported per phase, for the first run of the process (memory
fresh from the kernel) and for later runs (memory reused).

Two variants must have the same loop shape to be compared: `direct` is the plain slot map with the
same tail-recursive traversal the owning one uses, so `own` against `direct` isolates what the
liveness checks cost, while `slotmap` builds a list of neighbours first and `hand` uses nested
`for` loops.

## Later structures

A hash table for user-supplied keys (open addressing with control bytes, as in SwissTable) and a
B-tree for ordered keys go under `Bytestore/HashMap/` and `Bytestore/BTree/` with the same four
files. Their operations and laws use the names of `Std.HashMap` and `Std.TreeMap` (`get?`,
`insert`, `erase`, `get?_insert_self`, …), so a user switches by changing the type. B-tree nodes
are slot map objects.

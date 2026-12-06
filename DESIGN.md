# bytestore design

bytestore is a Lean library of mutable data structures whose contents live in flat arrays of 64-bit words.
User code is pure: it passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads directly to the object's slot. Later structures (a hash table with user keys, a
B-tree) reuse the same memory and schema layers.

**There is one definition of each operation.** The slot map is written once, as ordinary Lean, over
a memory of unbounded naturals; its laws are proved about that definition; and the same definition
is what runs, because the memory underneath it is a growable array of words at run time. Nothing is
written twice and nothing has to be shown to agree with anything.

## What is trusted

**Five functions.** Each is a definition in the logic with an `@[implemented_by]` wrapper that runs
instead, and that pairing is the whole of the trust:

```lean
Mem.empty    : Mem
Mem.read     : Mem → Nat → Nat
Mem.write    : Mem → Nat → Nat → Mem
Mem.readU64  : Mem → Nat → UInt64
Mem.writeU64 : Mem → Nat → UInt64 → Mem
```

In the logic a `Mem` is a function `Nat → Nat`, sealed (below), and these five are its identity,
its application and its update — plain definitions, so their laws are *proved*:

```lean
empty.read i = 0
(m.write i v).read j = if j = i then v else m.read j
```

At run time a `Mem` is a `Words`, a growable array of 64-bit words, and each of the five is an
`@[implemented_by]` wrapper that casts, calls into `c/mem.c`, and casts back. **That is the whole
trusted surface**: that these five compute what their definitions say, as long as a value fits a
word and an address fits the address space. Above them the library is ordinary verified Lean —
every address, every header, every free-list link is `Nat` arithmetic the kernel checks.

**Addresses.** `Mem.addrLimit` is `2^43` words, `64 TiB`, and it bounds every primitive:

- `write` and `writeU64` **abort** the process at an address of `addrLimit` or more, and `write`
  also aborts at a value of `2^63` or more. Both are out-of-memory aborts, handled the way Lean's
  own runtime handles an array capacity it cannot represent
  (`lean_internal_panic_out_of_memory`): the program stops, and never reads back a value the logic
  disagrees with.
- `read` and `readU64` **answer `0`** past the end of the array, and an address too large to be
  one is past the end. Answering `0` is what the logic says, because an array holds only words
  that were written and the writes abort at `addrLimit`.

  The test is in `c/mem.c`, in `bytestore_words_read`, which takes the word index as the Lean `Nat`
  it already is — nothing is converted on the Lean side — compares it against the array's size in
  words, and treats an index too large to be a machine word (a Lean bignum) as past the end. No
  index is scaled or converted before that comparison, so nothing can wrap, and the compiled read
  needs no test of its own. `Test/Wrap.lean` checks this in the logic and in the compiled program,
  and `c/verify/harness.c` has two CBMC harnesses for it, one for a scalar index and one for a
  bignum.

Also trusted, as for any Lean program: the kernel, the compiler, the runtime, and `c/mem.c`, whose
read and write CBMC checks against what the five primitives need of them (see below). On the Lean
side they are `opaque` declarations in `Bytestore/Mem.lean`, with no body: no proof sees them.
`abortOutOfMemory` is an `@[extern]` declaration trusted to abort the process and nothing else; it
asks for `Nonempty α` rather than `Inhabited α`, because the call never returns and requiring a
value would mean every type an abort can occur in needs a public way to produce an arbitrary one.
`Test/AbortCheck.lean` spawns itself to check that both aborts really stop the process.

### Sealing the memory

`Mem` is a structure whose one field is a `Sealed (Nat → Nat)` (`Bytestore/Sealed.lean`): a
predicate that holds of the function alone, the proof that it does, and a `Squash` of an opaque
type. A private constructor is not enough, because Lean generates a public `casesOn`: with the
function as a plain field, this is accepted —

```lean
def peek (m : Mem) : Nat := Mem.casesOn (motive := fun _ => Nat) m (fun f => f 0)
theorem peek_eq : peek (Mem.empty.write 0 7) = 7 := rfl   -- checks
#eval peek (Mem.empty.write 0 7)                          -- prints 0
```

— a proof and a program disagreeing about one expression, because the compiled code reads the
array of words as a closure. Through a `Sealed`, eliminating a `Mem` yields a predicate and a proof,
which the compiler erases, and a `Squash`, which only a function into a subsingleton can consume;
reading the function is `Sealed.val`, which goes through `Classical.choose` and is noncomputable.
The `Squash` of an opaque type is also what makes the compiler represent a `Mem` as a
reference-counted object rather than a scalar.

**This is the only place a seal is needed.** A store is a transparent record of tables of `Mem`s:
taking one apart gives memories whose words can only be read through the five primitives, where the
logic and the run time agree.

Because of the seal, the laws depend on `Classical.choice`, with `propext` and `Quot.sound`.

### What the seal relies on

The seal is not a feature of Lean but a use of four of its behaviours, and a Lean upgrade can
change any of them without a word: the code keeps compiling, and a program and the logic quietly
disagree again. So each behaviour has a test in `Test/Sealed.lean` that `lake build` checks, and an
upgrade that changes one fails the build at the test that names it:

| behaviour | what it gives the seal | test |
|---|---|---|
| **private** constructors and fields are out of reach in other files | no other file builds a `Mem` or a `Sealed`, or reads their fields by name | `#guard_msgs` on `Mem.mk`, `m.sealed`, `Sealed.mk`, `s.pred` |
| **elimination**: the compiler erases propositions and proofs, an `∃` eliminates only into `Prop`, and a `Squash` only into a subsingleton, over an `opaque` type | `Mem.casesOn` and `Sealed.casesOn` are public, and yield nothing a program can use | `#guard_msgs` on `peek`, deciding the predicate, taking the witness of the `∃`, lifting the handle into `Nat` |
| **noncomputable**: code that uses `Classical.choose` is rejected by the compiler | `Sealed.val` reads the value in the logic only | `#guard_msgs` on `s.val` and `u.choose` in a compiled `def` |
| **representation**: a structure with one relevant field is compiled as that field, and a `Squash` of an `opaque` type is kept as an object | at run time a `Mem` is the pointer to its words, which `unsafeCast` relies on | the compiled IR of a write and a read, locked by `#guard_msgs`; `native_decide` reads across many writes and many growths of the array |

The errors are the exact text Lean prints, and the IR is the exact output of the compiler, so the
tests also fail when only the wording or the code layout changes. Then read the new output, check
the behaviour in the table still holds, and update the expected text.

Lean's own mechanism for a type whose run-time form differs from its logical one is not available
to a library: the compiler's special treatment of `Array`, `Thunk`, `Nat` and the rest comes from
the fixed list `builtinRuntimeTypes` in `Lean/Compiler/LCNF/Util.lean`, which a user's type cannot
join. Hence a structure, `unsafeCast` in `implemented_by` wrappers, and the tests above.

## Layout

```
bytestore/
├── c/
│   ├── mem.c                  the word array: read, write, growth, and the capacity abort
│   └── verify/                CBMC harnesses and the sanitizer test for mem.c
├── Bytestore.lean
├── Bytestore/
│   ├── Sealed.lean            the seal: a predicate, its proof, and a Squash
│   ├── Mem.lean               the opaque declarations of c/mem.c: Words and its functions
│   ├── Bits.lean              arithmetic lemmas
│   ├── Codec.lean             encoding a field value as words
│   ├── Schema/
│   │   ├── Class.lean         Schema, OwnSchema, Ptr and PtrN
│   │   ├── Macro.lean         a field's width, and how a slot is laid out
│   │   └── Syntax.lean        the `slot_schema` command
│   └── MemPrim/
│       ├── Mem.lean           the five trusted primitives and their laws
│       ├── Bits.lean          the header word and how a pointer is packed
│       ├── Store.lean         the slot map: every operation, written once
│       ├── Spec.lean          its invariant, its laws, and MemMap
│       └── Own.lean           ownership: the operations, the invariant, OwnMap, LivePtr
├── Test/                      the models, the differential tests, a client proof
└── Bench/                     the benchmarks, against what a user would write instead
```

`Store.lean` is 209 lines: the whole slot map. `Spec.lean` and `Own.lean` are its proofs.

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
word to `2^63`, where `Mem.write` aborts — `64 TiB` of headers away, so that is the out-of-memory
abort and nothing else.

The free list lives in the dead headers themselves, so freeing and reusing a slot allocates
nothing, and a header is odd exactly when the slot is live, which is all the liveness test reads.

### Operations

```lean
empty : MemMap K
alloc : MemMap K → (k : K) → ((f : Field k) → Ty f) → Ptr k × MemMap K
free  : MemMap K → Ptr k → MemMap K
alive : MemMap K → Ptr k → Bool
get   : MemMap K → Ptr k → (f : Field k) → Ty f              -- a dead pointer reads the default
getA  : (s : MemMap K) → (p : Ptr k) → (f : Field k) → alive s p → Ty f
set   : MemMap K → Ptr k → (f : Field k) → Ty f → MemMap K   -- a dead pointer changes nothing
```

`alloc` always succeeds. `getA` takes a proof that the pointer is alive and skips the liveness
check, the way `m[a]` with a proof of `a ∈ m` does for `Std.HashMap`.

A `MemMap K` is a `Store K` together with the invariant `Wf`, which fixes the tables' sizes and
says that a live slot's header holds its kind. Every operation returns one, carrying the proof, so
a user threads no invariant through anything.

Underneath, a `Store K` is an `Array Table` of 32 entries, one per size class, and a `Table` is two
memories — the headers and the fields — the next never-used slot, and the free list's head. A write
takes the table out of the array first (`Array.swapAt!`), so the memories inside it are not shared
and the write is in place.

### Laws

| law | statement |
|---|---|
| `get_set_self` | `alive s p → get (set s p f v) p f = v` |
| `get_set_other`, `get_set_field` | writing one location leaves every other location unchanged |
| `get_dead` | `alive s p = false → get s p f = default` |
| `getA_eq_get` | `getA s p f h = get s p f` |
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

## Ownership

A schema may mark pointer fields as **own fields**. `OwnMap K` is the slot map with them, and keeps
one more word per slot: a back-pointer to the own field that owns the object in it. Each class gets
a third memory for those words, in a second array beside the tables.

The back-pointer is not the owning field's word index alone but `oaddr * 32 + cls`, plus one, with
`0` meaning unowned. The class has to be in it: two objects of different classes can have the same
slot number, so without it one object's back-pointer could name another object's field, and
`owner_unique` — two own fields holding the same object are the same field — would be false.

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

## 64-bit memory access

A memory is a Lean scalar array with 8-byte elements, and `c/mem.c` reads and writes its elements
as `uint64_t`, the way `lean.h` reads a `FloatArray` as `double`: word `i` is element `i`, with no
bytes to assemble. `c/mem.c` holds the three functions the primitives call — the empty array, a
read, a write — and the out-of-memory abort; `Bytestore/Mem.lean` declares them `opaque`, so the
logic knows nothing about them, and `MemPrim/Mem.lean` states what they are trusted to compute.

A scalar array is the carrier because it is what the runtime already knows how to share, copy and
free, and `lean_sarray_ensure_exclusive` gives the in-place write when the array is not shared,
exactly as for `FloatArray.uset`.

CBMC verifies the read and the write for every input up to a bound:

```
cbmc --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
     --unwind 30 -I c/verify/stub --function verify_write c/verify/harness.c
```

and `c/verify/santest.c` runs them over the indices around the array bounds and across a growth
under UBSan and ASan.

A write past the end grows the array to reach it and zeroes only the new words. When the capacity
is exceeded the array moves to one of at least twice the capacity (and at least 512 words), and the
rest of that capacity is left untouched, so a program faults in only the memory it uses.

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

Run them with `LEAN_ABORT_ON_NONLINEAR=1`: the word arrays are marked linear when they
grow, so a write that copies one instead of updating it in place aborts rather than quietly costing a
copy. That is the check that found the one soundness-relevant bug of the memory layer, a write loop
whose memory argument the compiler passed *borrowed* because the caller still held it.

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

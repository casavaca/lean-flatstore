# The slot map

A slot map is a store of objects in which a handle leads straight to its object, and a handle
to a freed object reads as dead. FlatStore's slot map is Rust's `slotmap` with the laws proved. It
keeps its words in `Mem`, the memory of [`../design.md`](../design.md). How to use it is in
[`README.md`](README.md).

This page, in order:

1. [What a slot map is](#what-a-slot-map-is): objects, handles, what a handle is made of, dead
   handles.
2. [How objects are laid out](#how-objects-are-laid-out): a schema, size classes, one table of two
   memories per class, codecs.
3. [The header word](#the-header-word): its bits, the alive test, the free list, retired slots.
4. [Operations](#operations): what each one does, what `slot_schema` generates, how `alloc`
   writes an object.
5. [Laws](#laws), including the laws of the generated constructors.
6. [Ownership](#ownership): the two rules, a third memory, the operations, pushes, `own_tactic`.
7. [Limits](#limits).

## What a slot map is

A slot map holds objects. Each object has a **kind**, and the kind fixes its fields. This
section's example has two kinds:

```lean
slot_schema Shapes where
  circle where
    radius : UInt64
  square where
    side : UInt64
```

Each object sits in a **slot**. Making an object returns a **handle**: the value that names that
one object. A handle to an object of kind `k` has the type `Ptr k`, so a field of type `Ptr k`
holds a handle. A handle is not an address. It can outlive its object, so the store checks it
before each use, or asks for a proof that it is alive.

Kinds whose objects take the same number of words share one table of slots. A circle and a square
are one word each, so here one table holds both. [How objects are laid
out](#how-objects-are-laid-out) has the rest, the size classes.

![One table of five slots; handles e and f are alive, a, b and d are dead](img/slot-map.svg)

*Circles `a`, `b`, `d` and square `c` were made in slots 1 to 4. Then `a` was freed and square
`e` took slot 1. `d` was freed and circle `f` took slot 4. Last, `b` was freed. Each reuse counted
the slot's generation up to 2. Slot 0 is retired and never handed out. Follow the red arrows: each
dead handle fails a different part of the test.*

### What a handle is made of

A handle is one `Nat`, `raw = slot * 2^19 + gen` (`mkRaw` in `FlatStore/MemPrim/Bits.lean`). The
kind is not in the number. It is in the type.

![a, e and f: slot above bit 19, generation below, kind in the type](img/handle-bits.svg)

*`a` and `e` both name slot 1. Their types ask the header for different kind numbers: 0 for a
circle, 1 for a square.*

- **The slot** leads straight to the object, with no hashing and no search.
- **The generation** counts how often the slot has been taken: 1 the first time, one more at each
  reuse.
- **The kind** is the `k` of `Ptr k`, and it picks the table. Two kinds of one size class share a
  table, so the slot's header word holds a kind number too.

A handle is **alive** while its slot's header has three things: the live bit at 1, the handle's
kind number, and the handle's generation. Freeing an object sets the live bit to 0, so its handles
are dead at once. Reusing the slot sets the bit back to 1 but counts the generation up, so they
stay dead. In the figure, `b` fails on the live bit, `d` on the generation, and `a` on both the
kind and the generation.

A dead handle is not an error. Reading a field through it gives the field's default (`0` for a
number), and writing through it changes nothing. [The header word](#the-header-word) says how
one word packs those fields.

The store is a value. Each operation takes a store and returns the changed one, as `Std.HashMap`
does, and at run time the store is changed in place
([a memory is a value](../design.md#a-memory-is-a-value)).

## How objects are laid out

A **schema** lists the kinds and, for each kind, its fields and their types. `slot_schema` turns
a schema into a store. The example from here on is a graph:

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

A field of type `Ptr node` holds a handle to a `node`; one of type `Ptr? edge` holds a handle to
an `edge`, or `.nil`.
From a kind to a word in memory takes three steps: a kind gets a size class, a class gets a table,
and a table keeps each object in two memories. The figure shows all three:

![one table per size class; a table has a header and a field memory](img/store-map.svg)

*`Graph`'s two kinds: `node` (2 words) is in class 1, `edge` (3 words) in class 2. In the
table, follow the dashed lines: header word `i` goes with the three field words of slot `i`.*

**A kind gets a size class.** A kind's width is the number of words its fields take: 2 for
`node`, 3 for `edge`. Its **size class** is the narrowest class at least that wide. The class
widths are 1, 2, 3, 4, 6, 8, 12, 16, …; from class 3 on, each is at most half again as wide as the
one before. So a slot is less than half again as wide as its kind's fields, and a kind pays for
its own width, not for the widest kind's.

**A class gets a table.** Kinds of one class share one table: its slots, its slot numbers and its
free list. A store has 32 tables, one per class.

**A table keeps an object in two memories.** `hdr` holds one **header word** per slot: whether the
slot is alive, the kind in it and its generation. `fld` holds `slotWidth` words per slot: the
object's fields. Slot 0 is never handed out (grey in the figure; [the header
word](#the-header-word) says why). So every word of an object has a fixed address:

```
the header of slot s    hdr[s]
field f of slot s       fld[s * slotWidth + index f]
```

`index f` is the field's first word in the slot. `slot_schema` lays the fields out in the order
they are written, from word 0, and own fields after the data fields. So `edge`'s `src`, `dst` and
`next` are at 0, 1 and 2.

### One table, two memories, with real numbers

A schema with one kind of two words:

```lean
slot_schema Chain where
  cell where
    value : UInt32      -- index 0
    next  : Ptr? cell   -- index 1: a handle to another cell, or `.nil`
```

Its table has slots two words wide. Make `b` with the value 7 first, then `a` with the value 5 and
`a.next` holding `b`'s handle. Each of the two takes the first slot never used, and slot 0 is never
handed out, so `b` is slot 1 and `a` is slot 2:

![hdr: one word per slot; fld: two words per slot](img/two-memories.svg)

*Slot `i` is `hdr[i]` and `fld[2i]`, `fld[2i+1]`. Follow the orange arrow: `a.next` in `fld[5]`
holds `b`'s handle, which leads to slot 1.*

`fld[2]`, `fld[3]` and `fld[4]` hold the values as they are: `7`, `0` and `5`. `0` is `.nil`, the
handle that names no slot. `fld[5]` holds `b`'s handle, the number `2^19 + 1`: slot 1,
generation 1. The headers pack a kind, a live bit and a generation; [the header
word](#the-header-word) unpacks them. All the data is in `fld`, and nothing in `hdr` is
data.

<details><summary>Why two memories, and not a header in front of each slot</summary>

The two memories answer different questions. `hdr` answers *is this handle alive*; `fld` answers
*what are the object's fields*. With one header word per slot, the headers are dense, and a
liveness check reads only headers. A header in front of each slot's data would pull a cache line
of data in with every check. No benchmark isolates this: the measured numbers compare the store
against other data structures, not against itself laid out differently.

</details>

### What a schema proves

`slot_schema` writes an instance of the class `Schema` (`FlatStore/Schema/Class.lean`). The
instance is the layout above, together with the proofs that it is sound:

| part | what it is | proved with it |
|---|---|---|
| `Field k`, `Ty f` | the fields of kind `k`; the type of field `f` | |
| `codec f` | how the field's value becomes words ([codecs](#codecs)) | |
| `index f` | the field's first word in the slot | `index_fit`, `index_disj` |
| `cls k`, `slotWidth k` | the kind's class, a `Fin 32`; the width of its slots | `slotWidth_cls` |
| `kindIdx k` | a number per kind, written into every header | `kindIdx_inj` |

`index_fit` says a field's words fit in the slot, and `index_disj` that two fields of a kind do
not overlap. `slotWidth_cls` says kinds of one class have one width. `kindIdx_inj` says distinct
kinds get distinct numbers. It is needed because kinds of one class share slots: without it, a
`Ptr k` could be alive on an object of another kind, and its fields would be read with the wrong
codecs. `slot_schema` numbers the kinds 0, 1, 2, … in the order they are written.

### Codecs

A field holds a typed value, and the memory holds words. A field's **codec** turns the value into
a fixed number of words, `n`, and back. `Codec α n` (`FlatStore/Codec.lean`) is the two functions,
`encW` and `decW`, and a proof that `decW (encW a) = a`, so nothing is lost:

![A UInt32 to one word and back, a Pair to two words and back](../img/codec-trip.svg)

The library has one-word codecs for `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`; a user can
write others, such as the two-word `Pair` in `Test/Shapes.lean`. A type no fixed number of words
can hold, such as `Nat` or `String`, has none, and `slot_schema` rejects the field, naming the type.

<details><summary>What a schema actually asks for: <code>FieldCodec</code></summary>

A schema asks for a `FieldCodec` (`FlatStore/Schema/Class.lean`), which only the library can make:

![A user's Codec and the handle types pass the private FieldCodec.mk](../img/field-codec.svg)

From a user's `Codec` it makes one whose words are machine words, read with `readU64`; for
`Ptr k` and `Ptr? k` it makes one whose single word is the handle's unbounded `Nat`
(`wide = true`). `decN_mod` and `decW_eq` make a machine-word read equal to the `Nat` read for
every memory (`readFU_eq`), so the laws are about `Nat` words while the compiled code reads
`UInt64`s.

</details>

## The header word

Section 1 drew each header as three fields. The header is one `Nat`, and the three fields are bit
ranges of it (`FlatStore/MemPrim/Bits.lean`):

```
bits 0-18    the generation
bit 19       the live bit: 1 while the slot holds an object
bits 20 up   in a live slot, the kind number; in a dead slot, the free list's link
```

A live header is `mkHdr kd g = g + 2^19 + kd * 2^20`. A dead header is
`deadHdr l g = g + l * 2^20`, where `l` is the next free slot, and 0 ends the list.

![section 1's table four steps on, then three words in bits](img/header-words.svg)

*Top: section 1's table, four steps on. A thick outline marks a header word the step wrote. The
blue arrow is a link: dead slot 2 names slot 3. Bottom: the generation is bits 0-18 of a header
and of a handle alike.*

**The generation sits in a handle's bits.** A handle is `slot * 2^19 + gen`, so its generation is
bits 0-18 too. One formula, `h % 2^19`, reads it out of either (`genOf`, `genOfH`). The live bit
sits just above the generation, so the two fields stay apart only while the generation is at most
`maxGen = 2^19 - 1`. Every operation keeps it there.

**The alive test is one comparison.** `alive` does not read the live bit on its own. It builds the
header a live slot of the handle's kind and generation would hold, `mkHdr kd (genOf r)`, and
compares the whole word with the slot's header (`aliveRaw` in `FlatStore/MemPrim/Store.lean`). That
one equality checks the live bit, the kind and the generation together. For `e` it is
`1572866 = 1572866`, at the bottom of the figure.

### The free list, and retired slots

A table keeps two numbers besides its memories: `next`, the first slot never used, and
`freeHead`, the first free slot or 0. The rest of the free list is in the dead headers: each
link names the next free slot. Freeing and reusing a slot allocates nothing.

- **`alloc`** takes the slot at `freeHead`, and `freeHead` becomes that slot's link (step 2). With
  an empty list it takes `next` and counts `next` up. This is `claim` in `Store.lean`.
- **The generation counts up on reuse.** The new header's generation is the old one plus 1. So
  `g` gets slot 2 at generation 2, and `b`, at generation 1, stays dead. A slot never used has the
  header 0, so its first generation is 1.
- **`free`** writes a dead header that keeps the generation and links the old head. The slot
  becomes the new head. Step 3 frees `c`, then `g`, and leaves `2 → 3 → end`. This is `freeAt`.

**A slot at `maxGen` is retired.** Freeing it writes link 0 and leaves `freeHead` as it was
(step 4). Step 4 took and freed slot 2 524285 more times, to reach generation `maxGen`. A retired
slot is never handed out again, so a handle to it stays dead for good, however many operations
come after. What is lost: a retired slot keeps its memory. A program that allocates and frees in a
tight loop retires one slot per `2^19 - 1` uses of it.

**Slot 0 is retired from the start.** `Table.empty` writes `deadHdr 0 maxGen` into it: the header
step 4 wrote into slot 2. So no slot that can be handed out is numbered 0, and `0` means *no slot*
wherever one would go: in a link, in `freeHead`, in a back-pointer. Slot 0 is retired rather than
left unwritten, so that a slot below `next` that is neither alive nor free is one case, not two.

<details><summary>Why every word is a <code>Nat</code>, and what that costs</summary>

The field above bit 19 has no bound in the logic, and that is what keeps every law unconditional.
`alloc` never fails, so nothing bounds how many slots a store has handed out. A slot number is
then a `Nat`, and so is everything built from one: an address, a link, a handle. A fixed-width
link, such as a C++ slot map's `uint32_t freeNext`, says "at most `2^32` slots". Here that bound
would be a hypothesis on every law, and no law carries one.

At run time a `Nat` below `2^63` is a tagged scalar, with no allocation
([values](../design.md#values-a-word-or-a-big-number)). A header stays below `2^63` until a link
reaches about `2^43`, which is `64 TiB` of headers. A handle stays below it until the slot reaches
about `2^44`. Above that, a word takes the bignum path.

`UInt64` words would not do. A `UInt64` fills all 64 bits, so it has no tag, and an element of an
`Array UInt64` is a heap object: every read unboxes and every write boxes. `ByteArray` does not
box, but it is addressed per byte. The remaining route is `unsafeCast`, which this library does
without. What `Nat` words cost is a field value at or above `2^63`: it takes the bignum path
([the measurement](../design.md#values-a-word-or-a-big-number)).

</details>

## Operations

An operation takes a store and returns a value or a changed store. The store of a schema `K` is
`MemMap K` (`FlatStore/MemPrim/Spec.lean`):

```lean
empty  : MemMap K
alloc  : MemMap K → (k : K) → ((f : Field k) → Ty f) → Alloced (Ptr k) (MemMap K)
free   : MemMap K → Ptr k → MemMap K
alive  : MemMap K → Ptr k → Bool
get    : MemMap K → Ptr k → (f : Field k) → Ty f
set    : MemMap K → Ptr k → (f : Field k) → Ty f → MemMap K
get2   : MemMap K → Ptr k → (f g : Field k) → Ty f × Ty g
modify : MemMap K → Ptr k → (f : Field k) → (Ty f → Ty f) → MemMap K
getA   : (s : MemMap K) → (p : Ptr k) → (f : Field k) → alive s p → Ty f
setA   : (s : MemMap K) → (p : Ptr k) → (f : Field k) → Ty f → alive s p → MemMap K
```

- **`alloc`** makes an object of kind `k` with the value `init f` in each field `f`. It always
  succeeds. It returns an `Alloced`: the new handle as `.ptr`, the changed store as `.store`. At
  run time an `Alloced` is a pair. [alloc](#alloc) says how it writes the object.
- **`free`** frees the object. **`alive`** is the alive test of [the header
  word](#the-header-word).
- **`get`** reads the field `f`, and **`set`** writes it. Each runs the alive test first. A dead
  handle reads `dflt f`: what the field's codec reads out of all-zero words, which is `0`, `false`
  or `.nil` for the library's codecs. `set` and `free` through a dead handle change nothing.
- **`get2`** reads two fields under one test. **`modify`** reads a field and writes it back under
  one test.
- **`getA`** and **`setA`** take a proof that the handle is alive, and skip the test. This is
  `m[a]` with a proof of `a ∈ m`, for `Std.HashMap`.

A test is one read of `hdr`, so these forms save header reads. `get2` and `modify` equal what they
replace, on a dead handle too (`get2_eq`, `modify_eq`), so they need no laws of their own. `setA`
is for a read and a write with something else in between: a caller that holds `alive s p` from the
read spends it on the write. `alive_alloc_kind_ne` and `alive_allocW_kind_ne` carry that proof
across an allocation of another kind, since two kinds with different kind numbers never share a
slot.

A `MemMap K` is a `Store K` together with its invariant `Wf`. Every operation returns a `MemMap`,
with the proof, so a user threads no invariant through anything.

<details><summary>What the saved tests measure, what <code>Wf</code> says, and what a
<code>Store</code> is</summary>

`get2`, `modify`, `setA` and `alive_alloc_kind_ne` together take the ring benchmark's header
reads from 3.6 to 2.7 million per hundred thousand nodes.

`Wf` says of each table that its free list threads dead slots with none on it twice, that a slot
never used holds a zero header, that a live slot's generation is at least one, and that slot 0 is
retired.

A `Store K` is a `Vector Table 32`, one table per size class, and a `Table` is two memories (the
headers and the fields), the next never-used slot, and the free list's head. The length is in the
type and a schema's `cls k` is a `Fin 32`, so a class's table is reached through `cls k` as it
stands and the access is `lean_array_fget`: no bounds compare and no panic branch, and no law has
a hypothesis about how many tables there are. A class number carrying its own bound is also what
lets one statement of "`k` and `k'` are in one class" serve both the table index and the address
arithmetic, with no conversion between a bounded and an unbounded form. A write takes the table
out of the vector first: it reads the table, puts `Table.empty` in its place (`clearTab`) and
writes the changed table back. So the memories inside it are not shared, and the write is in
place.

</details>

## What `slot_schema` generates

`slot_schema` writes no store of its own. `Shapes.Store` is an `abbrev` for `MemMap Shapes.Kind`,
and each accessor is an operation above at a literal kind and field. `#print` shows:

```lean
def Shapes.square.side : Shapes.Store → Shapes.SquarePtr → UInt64 :=
fun s p => MemMap.get s p Shapes.SquareField.side
```

So each law of an accessor is a law of `MemMap`: `Shapes.square.side_set_self` is
`MemMap.get_set_self` at the field `side`. The macro emits no `@[implemented_by]` and no
`unsafeCast`. A schema written by hand gets the same store, `MemMap K`.

The kind and the field are literals, so the class, the slot width, the field index and the codec
reduce at compile time. What is left is a few array accesses:

![a read is tabs[0], hdr[1], fld[1]; new writes hdr[2] and fld[2]](img/read-and-new.svg)

*Section 1's table. Step 1 reads `e.side`. Step 2 makes `g`, the circle of [the header
word](#the-header-word)'s step 2. A thick outline marks a word `new` wrote.*

An access compiles to one borrowed array get, a bounds compare, two projections and a load, with no
match, no dictionary call and no reference counting on the table. `get2` takes its two fields as
arguments, so a kind gets one `get2` and not one per pair of fields. At a call site the two fields
are constructors, so they reduce too.

**`new` is a straight line of writes.** `alloc` writes the fields by walking the schema's field
list at run time. Each step reads the field's codec out of the schema and reaches its encoder
through a closure. A kind's `new` hands [`allocW`](#alloc) one `writeField` per field instead, each
at a literal offset (`#print`, the long line broken):

```lean
def Shapes.circle.new : Shapes.Store → UInt64 → Alloced Shapes.CirclePtr Shapes.Store :=
fun s radius =>
  MemMap.allocW s Shapes.Kind.circle
    (fun m base => writeField m (base + 0) Shapes.CircleField.radius radius) ⋯
```

So `new` compiles to the claim and one store per field. Which line a kind gets depends on its data
fields:

| the kind's data fields | the writer `new` hands `allocW` |
|---|---|
| two or more, each one word wide | `Mem.writeBatch` with a push per field, and the straight line |
| one field, or any field of two or more words | the straight line alone |

`Mem.writeBatch` tests once whether the slot starts at the end of the array. If it does, the fields
are pushed; otherwise the straight line runs
([a batch of pushes](../design.md#a-batch-of-pushes-memwritebatch)). Own fields are in neither
line: an owning store empties them with a line of its own ([ownership](#ownership)).

**`newBatch` takes the table out once.** A kind's `newBatch` is `MemMap.allocBatchW` handed the
same line. It takes the class's table out of the store once for all `m` objects, where `m` calls
of `new` take it out `m` times. What is lost: an owning store has no `newBatch` yet. The
[README](README.md#many-objects-in-one-call) shows the call.

The rest of what the macro emits per kind and field is the operations and laws above at a literal
kind and field. `Graph.edge.get2` is `get2`, `Graph.node.modifyLabel` is `modify`, and the `U`
forms `Graph.node.labelU` and `Graph.node.setLabelU` are `getA` and `setA`. `Graph.edge.get2_eq`
is `MemMap.get2_eq`. Three laws move a liveness proof: `Graph.node.alive_alloc_edge` and
`Graph.node.alive_allocW_edge` across an allocation of an edge, and
`Graph.node.alive_set_node_label` across a write. The
[README](README.md#one-liveness-test-for-several-accesses) shows them in use. A field that holds a
handle to its own kind gets three walks along the list it threads
([README](README.md#walking-a-list)). No law is generated for the walks yet.

An owning schema emits all of this for its data fields, under the same names. What its own fields
add is in [Ownership](#ownership).

## alloc

`alloc` claims a slot of the kind's class, writes its header, and writes each field `f` at
`fld[slot * slotWidth + index f]`. The claim (`claim` in `Store.lean`) takes the head of the free
list, or `next` ([the free list](#the-free-list-and-retired-slots)). A write past the end of a
memory grows it ([a write](../design.md#a-write-set-push-or-grow)), so `alloc` has no capacity
condition, and no law has one.

`allocW` is `alloc` with the field writes passed in: `wr m base` writes the fields into the memory
`m`, from the slot's first word `base`. `alloc` is `allocW` of `initFields`, the walk over the
field list. So there is one definition and not two, and a generated `new` is `allocW` of its
straight line. `allocW` asks for a proof that `wr` writes what the walk writes for some field
values (`Store.lean`):

```lean
def WritesFields (k : K) (wr : Mem → Nat → Mem) : Prop :=
  ∃ init : (f : Field k) → Ty f,
    ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)
```

**What `WritesFields` guarantees.** The object `allocW` makes is one `alloc` could have made. So
the store's invariant holds after it, and every law that holds whatever the field values are holds
of it too: the new handle is alive, and every other handle keeps its liveness and its fields. The
`init` is inside a `Prop`, so it is erased at run time.

**What it does not guarantee: which `init`.** A generated `new` builds the writer and its proof
from one list of its arguments. Suppose the macro put two arguments of one type in the wrong
order. The writer would store them swapped, the proof would name the swapped `init`, and both
would typecheck.

**`new.eq_alloc` pins the order.** `allocW_eq` takes an `init` and a proof that `wr` writes
exactly `initFields … init`, and concludes `allocW s k wr h = alloc s k init`. `slot_schema`
builds that `init` from the declared fields alone, the `i`-th field taking the `i`-th argument,
and proves the equation as `<kind>.new.eq_alloc`. A swapped writer fails the proof, and
`slot_schema` reports an error on the schema:

![a swapped writer passes WritesFields and fails new.eq_alloc](img/constructor-law.svg)

*Left: the writer and the `WritesFields` proof come from one swapped list, so they agree. Right:
`new.eq_alloc` builds its `init` from the declared field order, and the swap fails.*

`newBatch.eq_allocSeq` does the same for a batch, and `push2<Field>.eq_push_twice` ties a fused
push to two single pushes ([the laws](#the-laws-of-the-generated-constructors)). With the macro's
mapping reversed on purpose, each of the three failed to prove, with the "could not prove" error
[the README](README.md#when-slot_schema-cannot-declare-a-law) describes. What is still lost:
`push<Field>`, `newInto<Field>` and `newOwning<Field>` have only their `WritesFields` proof, and no
equation fixes their order.

## Laws

A **law** is a theorem about the operations. It holds for every store and every handle that meet
its own hypotheses, such as `alive s p`. That includes a handle built by hand out of any `Nat`:
`alive` reads the header of the slot the handle names, and a slot past the ones in use is dead.
**No law has a capacity hypothesis.** The store's arithmetic is `Nat`, so the only run-time limit
is memory. Every law is proved with no `sorry`, and depends only on `propext`, `Classical.choice`
and `Quot.sound`. The laws here are those of `MemMap` (`FlatStore/MemPrim/Spec.lean`); ownership
adds its own ([Ownership](#ownership)).

![four stores in a row: a set, a new and a free each change only the outlined words](img/laws.svg)

*Section 1's table, four stores in a row. Each step writes only the outlined words. The line under
each store names the laws that say what can be read from it.*

The laws, grouped by what they say. "Every other handle" means a handle with another kind number
or another raw number.

**A write changes one place.**

- `get_set_self`: after `set s p f v`, with `p` alive in `s`, `p`'s field `f` reads `v`.
- `get_set_other`: every other location reads as before. A location, `loc p f`, is the kind
  number, the handle and the field's index. `get_set_field` is the case of two fields of one
  object.
- `alive_set`: `set` changes no handle's liveness.

**A dead handle reads the default, and `alloc` and `free` leave the others alone.**

- `get_dead`: a dead handle reads `dflt f` in every field.
- `alloc_fresh`: the new handle was dead before, and is alive after with the given fields. Every
  other handle keeps its liveness and its fields.
- `alive_alloc_kind_ne`, `alive_allocW_kind_ne`: an allocation of another kind number leaves
  every handle's liveness alone, with no condition on the handle. They carry a liveness proof
  across an allocation ([Operations](#operations)).
- `free_dead`: after `free s p`, `p` is dead. Every other handle keeps its liveness and its
  fields.
- `raw_ne_zero`: a live handle's raw number is not `0`.

**Freed stays freed.** `Freed s p` says that `p`'s slot has a later generation than `p`, or is
dead at `p`'s generation. `freed_free_self`: freeing a live `p` makes it freed. `freed_set`,
`freed_free` and `freed_alloc`: a `set`, a `free` or an `alloc` keeps it freed.
`not_alive_of_freed`: a freed handle is dead. So a handle freed once is dead in every store reached
from there, however many operations later. In the figure, that is `b`.

**The shortcuts equal the checked forms.** `getA_eq_get`, `setA_eq_set`, `get2_eq` and `modify_eq`
say that `getA`, `setA`, `get2` and `modify` give what `get` and `set` give. So the laws of `get`
and `set` cover them, and they need none of their own.

**A writer that writes the fields is `alloc`.** `allocW_eq` takes `allocW` to `alloc`.
`allocBatchW_eq_allocSeq` takes `allocBatchW` to `allocSeq`, which is `m` `alloc`s in a row, and
`allocSeq_zero` and `allocSeq_succ` unroll it. So the laws of `alloc` hold of what a generated
`new` and `newBatch` make.

`Test/Graph.lean` proves a client fact from the laws alone: `addEdge` puts the new edge at the
head of the list (`firstEdge_addEdge`).

<details><summary>The statements</summary>

With `s : MemMap K`. The `MemMap.` prefix is left out.

| law | statement |
|---|---|
| `get_set_self` | `alive s p → get (set s p f v) p f = v` |
| `get_set_other` | `loc p f ≠ loc q g → get (set s p f v) q g = get s q g` |
| `get_set_field` | `f ≠ g → get (set s p f v) p g = get s p g` |
| `alive_set` | `alive (set s p f v) q = alive s q` |
| `get_dead` | `alive s p = false → get s p f = dflt f` |
| `alive_alloc_kind_ne` | `kindIdx k ≠ kindIdx k' → alive (alloc s k' init).store p = alive s p` |
| `alive_allocW_kind_ne` | the same of `allocW`, the form a generated `new` allocates through |
| `raw_ne_zero` | `alive s p → p.raw ≠ 0` |
| `getA_eq_get` | `getA s p f h = get s p f` |
| `setA_eq_set` | `setA s p f v h = set s p f v` |
| `get2_eq` | `get2 s p f g = (get s p f, get s p g)` |
| `modify_eq` | `modify s p f g = set s p f (g (get s p f))` |
| `freed_free_self` | `alive s p → Freed (free s p) p` |
| `freed_set`, `freed_free` | `Freed s p → Freed (set s q f v) p`, and the same of `free s q` |
| `freed_alloc` | `Freed s p → Freed (alloc s k' init).store p` |
| `not_alive_of_freed` | `Freed s p → alive s p = false` |

`alloc_fresh` and `free_dead`, as in `Spec.lean`, with `u : MemMap K`:

```lean
alloc_fresh (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.alive (u.alloc k init).ptr ∧
    u.alive (u.alloc k init).ptr = false ∧
    (∀ f, (u.alloc k init).store.get (u.alloc k init).ptr f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (u.alloc k init).ptr.raw) →
      (u.alloc k init).store.alive q = u.alive q ∧
        ∀ g : Field k', (u.alloc k init).store.get q g = u.get q g

free_dead (u : MemMap K) {k : K} (p : Ptr k) :
    (u.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (u.free p).alive q = u.alive q ∧ ∀ g : Field k', (u.free p).get q g = u.get q g
```

`MemMap.allocSeq s k init m i out` is `m` calls of `alloc` in a row, the first with the fields
`init i`, the next with `init (i + 1)`, and so on, each handle pushed onto `out` in turn. It is a
specification and is not meant to run: it is what `allocBatchW` is proved equal to, so every law
of `alloc` holds of each object of a batch. The last four laws, with `k`, `init`, `n`, `i`, `out`
as in `allocSeq`:

```lean
allocW_eq (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields m base init (fields k)) :
    u.allocW k wr h = u.alloc k init

allocBatchW_eq_allocSeq (u : MemMap K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (h : ∀ i, WritesFields k (wr i)) (init : Nat → (f : Field k) → Ty f) (m : Nat)
    (out : Array (Ptr k))
    (hi : ∀ (i : Nat) (mem : Mem) (base : Nat),
      wr i mem base = initFields mem base (init i) (fields k)) :
    u.allocBatchW k wr h m out = u.allocSeq k init m 0 out

allocSeq_zero : u.allocSeq k init 0 i out = (out, u)
allocSeq_succ : u.allocSeq k init (n + 1) i out =
    (u.alloc k (init i)).store.allocSeq k init n (i + 1) (out.push (u.alloc k (init i)).ptr)
```

</details>

### The laws of the generated constructors

`slot_schema` proves one equation per constructor it generates. Each says which argument lands in
which field. [alloc](#alloc) says why the laws above do not already say it.

| generated law | generated for | the constructor equals |
|---|---|---|
| `new.eq_alloc` | every kind | `alloc`, the `i`-th argument in the `i`-th data field |
| `newBatch.eq_allocSeq` | every kind of a plain store | `allocSeq`: `m` `alloc`s in a row |
| `push2<Field>.eq_push_twice` | every own field that heads a list | `push<Field>` twice |

The first two compare a constructor with `alloc`, so they fix where each value goes. The third
compares the fused push with two single pushes, not with `alloc`; it is ownership's, and
[two pushes in one pass](#two-pushes-in-one-pass) has it. What is lost: `push<Field>`,
`newInto<Field>` and `newOwning<Field>` have no equation yet, so their argument-to-field mapping
rests on the macro's writer alone.

For `Graph`'s edge, `#check @` shows (with one long line broken):

```lean
Graph.edge.new.eq_alloc : ∀ (s : Graph.Store) (a1 a2 : Ptr Graph.Kind.node)
  (a3 : Ptr? Graph.Kind.edge),
  Graph.edge.new s a1 a2 a3 =
    MemPrim.MemMap.alloc s Graph.Kind.edge fun f =>
      match f with
      | Graph.EdgeField.src => a1
      | Graph.EdgeField.dst => a2
      | Graph.EdgeField.next => a3
```

<details><summary>The batch law of <code>Graph</code>'s edge, how each law is proved, and its
name</summary>

`Graph.edge.newBatch.eq_allocSeq`, as `#check @` shows it:

```lean
Graph.edge.newBatch.eq_allocSeq : ∀ (s : Graph.Store) (m : Nat)
  (srcAt dstAt : Nat → Ptr Graph.Kind.node) (nextAt : Nat → Ptr? Graph.Kind.edge),
  Graph.edge.newBatch s m srcAt dstAt nextAt =
    MemPrim.MemMap.allocSeq s Graph.Kind.edge
      (fun i f =>
        match f with
        | Graph.EdgeField.src => srcAt i
        | Graph.EdgeField.dst => dstAt i
        | Graph.EdgeField.next => nextAt i)
      m 0 (Array.emptyWithCapacity m)
```

Each law's proof unfolds the operation and applies one library theorem:

- `new.eq_alloc`: `MemMap.allocW_eq`, or in an owning store `OwnMap.allocCW_eq_alloc`. What is
  left is the theorem's `hi`, that the macro's writer is `initFields` of the law's initializer,
  and it closes by `rfl` (after `Mem.writeBatch_eq` where the writer is the batched line).
- `newBatch.eq_allocSeq`: `MemMap.allocBatchW_eq_allocSeq`, with its `hi` closed the same way.
- `push2<Field>.eq_push_twice`: `OwnMap.pushOwn2CW_eq_pushOwnCW_pushOwnCW`, with every argument
  left to unification. If the fused push wrote a value to a different field than the two single
  pushes do, that unification would fail.

Each law's name is a child of the operation's name (`new.eq_alloc`), so no accessor the schema
generates can have it. `push2<Field>.eq_push_twice` is also declared under a short name,
`push2<Field>_eq`, where nothing else of the schema has that name. Such a name can be taken: a data
field `push2Head_eq` has a getter of that name. Where it is taken, the short name is skipped with
no message. What `slot_schema` reports when a law cannot be declared is in the
[README](README.md#when-slot_schema-cannot-declare-a-law).

</details>

## Ownership

A weak field, such as `Chain`'s `next : Ptr? cell`, holds a handle and nothing more. Every read
through it is checked, because the object it names may have been freed. An **own field** says
more: the object it holds is freed through the object that holds it. An own field is written as
the kind's bare name with a `?` after it:

```lean
slot_schema Stack where
  cell where
    value : UInt32
    next : cell?
```

This is `Chain` with `next` owning. Each cell owns the next one. So a cell is freed through the
cell above it, and a walk down `next` reads with no check. `slot_schema` makes `Stack.Store` an
`OwnMap Stack.Kind`, the owning store (`FlatStore/MemPrim/Own.lean`).

The `?` says that the field may be empty. A parent is made before its child, so an own field
starts empty, and `new` takes no argument for it. An own field that always holds a child,
`next : cell`, is not supported yet, and `slot_schema` says so.

**Two rules** make an own field safe to read without a check:

1. At most one own field holds an object. That field is the object's **owner**.
2. An object that has an owner is freed only through its owner.

Together they keep one fact true: an own field of a live object is empty or holds a live object.
`alive_childA` states it. So a walk proves the top object alive once, and each step down gets its
proof from that law.

The rules guard the reads that skip the check. A checked read through a dead handle is harmless:
it reads the field's default. A read that skips the check reads the slot's words as they are now.
Those are the freed object's words or, once the slot is reused, another object's words. Without
the rules, an own field could name such a slot.

What the rules cost:

- **`free` is refused on an object that has an owner.** It takes a proof that nothing owns its
  argument, and so does its law: `Stack.cell.free_dead` says a freed cell is dead, given that
  proof. An owned object is freed through its owner: `s.freeAt p Stack.CellOwn.next` takes the
  object out of `p.next` and frees it.
- **Freeing an owner frees nothing else.** What its own fields held stays alive, with no owner. A
  handle kept to such an object still reads it and can free it. With no handle kept, the object
  is leaked: its slot stays taken, and nothing reaches it. Freeing the children too would make
  `free` walk a chain of unknown length.
- **Ownership is not a forest.** `put` does not test whether the child is an ancestor of the
  owner, so a cycle of owners can be built. The two rules still hold on a cycle, so the reads
  without a check stay sound. But a walk down own fields does not end by itself, so it takes a
  `fuel` argument.
- **A reference that does not decide a lifetime stays weak.** A weak field has the type `Ptr k`
  or `Ptr? k`. Many weak handles may name one object, and a read through one is checked.

### A third memory: `par`

Rule 1 and the refusal of `free` need one fact per object: which own field holds it, if any. The
owning store keeps that fact in a third memory per class, `par`. Like `hdr`, it has one word per
slot:

```lean
structure OwnStore (K : Type) [OwnSchema K] where
  s : Store K                -- the tables: hdr and fld per class, as before
  pars : Vector Mem numCls   -- par per class (numCls = 32), one word per slot
```

`par[slot]` is `0` when nothing owns the object. Otherwise it is the **owner code** of the field
that holds the object: `oaddr * 32 + cls` (`ownerCode` in `Own.lean`). Here `oaddr` is the own
field's address in its `fld`, and `cls` is the owner's class. `owned p` reads one word: it is
`par[slot] ≠ 0`.

The figure follows two cells of `Stack` through a `put`, a `take` and a `free`:

```lean
let b := Stack.cell.new Stack.Store.empty 7
let a := Stack.cell.new b.store 5
let s1 := Stack.cell.putNext a.store a.ptr b.ptr   -- s1
let t := Stack.cell.takeNext s1 a.ptr              -- s2 is t.store, and t.taken is b
let s3 := Stack.cell.free s1 a.ptr                 -- s3
```

![put writes a.next and par[1] = 161; take and free a each write par[1] back to 0](img/own-ops.svg)

*Follow `par[1]`. `put` writes 161 into it, and `take` and `free a` each write 0 back. A thick
outline marks a word the step wrote.*

- **`put` writes two words.** It writes the child's handle into the own field, and the owner code
  into the child's `par` word. In s1 those are `a.next` and `par[1] = 161`.
- **`take` writes the same two words back to `0`** (s2). It hands the child back alive and with no
  owner. That is what `put` asks of a child, so a `take` and then a `put` move a child from one
  owner to another.
- **`free a` writes `a`'s header and clears the `par` word of each object that `a`'s own fields
  hold** (s3). It leaves `a`'s field words as they were. A checked read of `a` reads the default.
- **`free b` is refused in s1**, because `par[1]` is not `0`.

The owner code is built this way for three reasons:

- **It names the field, not the owner.** `owner_unique` says that two own fields holding one
  object are the same field, and a field's address says which field it is.
- **The class is in it.** Two objects of different classes can have the same slot number, and so
  the same field address. Without the class, one object's `par` word could name another object's
  field.
- **`0` is left to mean "no owner".** Slot 0 is never handed out, so a live object's slot number
  is at least 1, and so is the address of a field in its slot. So every owner code is at least 32
  (`ownerCode_ne_zero`).

### The operations

These are the figure's operations, and two allocations that are an allocation and a `put` in one.
The generated names end in the field's name. The generic names are on `OwnMap`: `put`, `take`,
`allocInto`, `allocOwning`, `free`, `freeAt`.

| operation | what it does | asks for |
|---|---|---|
| `putNext s p c` | puts `c` in `p.next` | `p` and `c` alive; nothing owns `c`; `p.next` empty |
| `takeNext s p` | empties `p.next`; hands back what it held as `.taken` | `p` alive |
| `newIntoNext s p v` | makes a cell of value `v` in `p.next` | `p` alive; `p.next` empty |
| `newOwningNext s c v` | makes a cell of value `v` that owns `c` | `c` alive; nothing owns `c` |
| `free s p` | frees `p`; what `p`'s own fields held loses its owner | nothing owns `p` |
| `s.freeAt p Stack.CellOwn.next` | takes what `p.next` holds, and frees it | `p` alive |

Each condition of `put` is a rule read back. `p` and `c` must be alive, because a dead object's
words are not there to be written. Nothing may own `c`, or `c` would have two owners. `p.next`
must be empty, or what it held would lose its owner unasked. An empty field is no failure for
`take`: it hands back `.nil`.

`newIntoNext` and `newOwningNext` ask only for the facts about the object that is already there.
The facts about the new object follow from the allocation. `newIntoNext` grows a tree down from
its root. `newOwningNext` grows a list from its last cell: the new cell takes over `c`, and nothing
owns the new cell, so it can be the next call's `c`.

**Each condition is a proof argument.** `put`, `take` and `free` come in three forms, as `a[i]`,
`a[i]?` and `a[i]!` do for an array. `putNext` takes the proofs. `putNext?` tests the conditions
and answers `none`. `putNext!` tests them, panics, and leaves the store as it was. The generated
allocations come in the proved form only. The proofs are `autoParam`s filled by `own_tactic`, so a
caller that holds the facts writes none of them. The code above writes none.
[Reading without a check, and `own_tactic`](#reading-without-a-check-and-own_tactic) says how the
tactic finds them.

**On data fields, an owning store is the plain store.** Every accessor and law of [What
`slot_schema` generates](#what-slot_schema-generates) comes out of an owning schema too, with the
same name and statement. There are two exceptions. `newBatch` is not generated. `new.eq_alloc`
states `OwnMap.alloc`, which also empties the own fields:

```lean
Stack.cell.new.eq_alloc : ∀ (s : Stack.Store) (a1 : UInt32),
  Stack.cell.new s a1 =
    MemPrim.OwnMap.alloc s Stack.Kind.cell fun f =>
      match f with
      | Stack.CellField.value => a1
```

So code written against a schema's data fields does not change when one of its fields starts to
own.

**The invariant.** `OwnMap K` is an `OwnStore K` together with its invariant `OWf`, which has
three parts. The first is the plain store's `Wf`. The second is the rules' fact: an own field of a
live object is empty, or holds a live object whose `par` word names that field. The third is that
the `par` word of a slot not in use is `0`, so an allocation leaves `par` alone.

<details><summary>The signatures, and the <code>?</code> and <code>!</code> forms</summary>

```lean
alloc      : OwnMap K → (k : K) → ((f : Field k) → Ty f) → Alloced (Ptr k) (OwnMap K)
allocW     : OwnMap K → (k : K) → (wr : Mem → Nat → Mem) → WritesFields k wr →
               Alloced (Ptr k) (OwnMap K)
child      : OwnMap K → Ptr k → (o : Own k) → Ptr? (target o)
childA     : (u : OwnMap K) → (x : Ptr k) → (o : Own k) → alive u x → Ptr? (target o)
owned      : OwnMap K → Ptr k → Bool

-- each of these asks for the conditions it cannot run without, and has a `?` and a `!` form
put       : (u : OwnMap K) → (n : Ptr k) → (o : Own k) → (c : Ptr (target o)) →
              alive u n → alive u c → owned u c = false → child u n o = .nil → OwnMap K
take      : (u : OwnMap K) → (n : Ptr k) → (o : Own k) → alive u n →
              Taken (Ptr? (target o)) (OwnMap K)
free      : (u : OwnMap K) → (p : Ptr k) → owned u p = false → OwnMap K
freeAt    : (u : OwnMap K) → (n : Ptr k) → (o : Own k) → alive u n → OwnMap K
allocInto : (u : OwnMap K) → (n : Ptr k) → (o : Own k) → (init) →
              alive u n → child u n o = .nil → Alloced (Ptr (target o)) (OwnMap K)
allocOwning : (u : OwnMap K) → (k : K) → (o : Own k) → (child : Ptr (target o)) → (init) →
              alive u child → owned u child = false → Alloced (Ptr k) (OwnMap K)
allocIntoW, allocOwningW : the same two with the straight line of writes a generated `new` has
```

`put?` answers `none`. `put!` panics and gives back the store it was handed (a local
`Inhabited ⟨u⟩`, as `Array.swapAt!` does). `putOk` is the test alone. `freeAt` is a `take` and a
`free`, with the `free`'s condition proved from the `take`.

On the data fields an `OwnMap` has `alive`, `get`, `getA`, `get2`, `set`, `setA` and `modify`,
with the plain store's signatures and laws. `getA` and `setA` find the proof they take with
`own_tactic` when it is not given.

</details>

<details><summary>An owning allocation is one pass</summary>

`OwnStore.alloc`, the definition the laws are proved about, takes three steps. It allocates, takes
the table out again to empty the new object's own fields, and writes `0` to its `par` word.
`OwnStore.allocW`, which is what runs, empties the own fields in the run of writes that writes the
data fields, and writes no `par` word. `allocW_eq` says the two leave the same store when `OWf`
holds: the third part of `OWf` says the `par` word is `0` already. `OwnMap.alloc_def` restates
`alloc` in the three steps for the proofs that want them.

In a generated store the emptying is a straight line of writes as well. `allocW` empties the own
fields with `clearOwnsAt`, a recursion over the kind's list of own fields. `slot_schema` writes
those writes out, one per own field at a literal offset, and passes them to `allocCW`: `allocW`
with the emptying as a second function beside the writer. `ClearsOwns k cl` says the function
passed is `clearOwnsAt` over `owns k`, as `WritesFields` does for a writer, and the macro proves it
by `rfl`. `allocIntoCW`, `allocOwningCW` and `pushOwnCW` are the same for `newInto`, `newOwning`
and `push`, and `pushOwn2CW` for `push2`.

**None of the `CW` forms has laws of its own about liveness, ownership or what a field holds.**
Each has a bridge to the form without the second function (`allocCW_ptr`, `allocCW_store` and
their like; for `pushOwn2CW`, the bridge is to two `pushOwnW`s). The bridge's left side mentions
both functions, so it is a `simp` rule, and it is in `own_facts` at high priority. So `own_tactic`
rewrites a `CW` form back before any law runs, and every law about `allocW`, `allocIntoW`,
`allocOwningW` and `pushOwnW` applies as it stands. The one other equation about a `CW` form is
`OwnMap.allocCW_eq_alloc`: `allocCW` with a writer of exactly `init`'s fields is `alloc` of
`init`. A generated `new.eq_alloc` is proved by it, and it is not in `own_facts`. A store written
by hand calls `allocW` and keeps `clearOwnsAt`, which is specialized on its list
(`@[specialize os]`).

</details>

<details><summary>The laws of ownership</summary>

The laws are on `OwnMap` (`FlatStore/MemPrim/Own.lean`), grouped by what they say.

- **What an own field holds is alive.** `alive_child`, `alive_childA`. This is what removes the
  check.
- **`put` and `take` do what the figure shows.** `child_put`: `put` fills the empty field.
  `owned_put`: what `put` placed is owned, so `free` is refused on it. `child_take`: `take`
  empties the field. `alive_taken`, `owned_taken`, `taken_take`: what `take` hands back is alive,
  has no owner, and is what the field held.
- **A new object is alive, unowned, with empty own fields.** `alloc_fresh` says so, and that its
  data fields are the ones it was given. `distinct_alloc`: it is no object that was alive.
  `distinct_kind`: two kinds with different kind numbers never name one object.
- **The two allocations in one.** `alive_allocInto_self`, `owned_allocInto_self`,
  `child_allocInto_self`: what `allocInto` hands back is alive, owned by the field it went into,
  and has empty own fields. `alive_allocOwning_self`, `owned_allocOwning_self`,
  `child_allocOwning`, `owned_allocOwning_child`: what `allocOwning` hands back is alive and
  unowned, its field holds the child it was given, and that child now has an owner. The `W` forms
  have the same laws.
- **Each operation leaves the rest alone.** `get_put`, `get_take`: every live object's data fields
  read as before. `child_set`, `owned_set`: a data write touches no own word and no `par` word.
  `child_put_other`, `owned_put_other`, `child_take_other`, `owned_take_other_live`: `put` and
  `take` change one own field and one `par` word. `child_alloc`, `owned_alloc`: `alloc` writes
  only the new object's words. `child_free_other`, `owned_free_other`: `free` clears the `par`
  words of what the freed object held, and no others. `alive_set`, `alive_put`, `alive_take`,
  `alive_alloc`: none of these makes a live object dead.
- **`free_dead`**: after `free s p h`, `p` is dead. It takes `free`'s proof that nothing owns `p`.
- **The data-field laws of the plain store hold word for word:** `get_set_self`,
  `get_set_other`, `get_set_field`, `get_dead`, `getA_eq_get`, `get2_eq`, `setA_eq_set`,
  `modify_eq`, `alive_set`, `alive_alloc_kind_ne`, `alive_allocW_kind_ne`, `raw_ne_zero`.
  `childA_eq_child`: the unchecked own-field read reads what `child` reads.
- **A tested form is the proved one when the conditions hold:** `put?_eq_some`, `put!_eq_put`,
  `take?_eq_some`, `take!_eq_take`, `free?_eq_some`, `free!_eq_free`, and the same for
  `allocInto` and `freeAt`. When they fail, it answers `none`, or panics and gives back the store
  it was handed: `put?_eq_none`, `put!_eq_self`, `take!_eq_self`, `free!_eq_self`,
  `freeAt!_eq_self`, ….
- **`allocCW_eq_alloc`**: `allocCW` with a writer of exactly `init`'s fields is `alloc` of `init`.

The laws of a push are under [two pushes in one pass](#two-pushes-in-one-pass).

</details>

<!-- Left for the push / own_tactic block: the OwnGraph example the push text below uses, moved
     here unchanged from the old "## Ownership" (blocks 4 and 5). It could switch to Stack, whose
     pushNext and push2Next the README already uses. -->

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

A `push` is generated for an own field when the kind the field holds has exactly one own field
that holds that same kind, which is what makes the field the head of a list: here
`OwnGraph.node.pushFirstEdge` and `OwnGraph.edge.pushNext`. Beside each `push` comes a `push2`,
which pushes two objects in one pass: `OwnGraph.node.push2FirstEdge` and `OwnGraph.edge.push2Next`
([below](#two-pushes-in-one-pass)). The own field itself is a constructor
of `OwnGraph.NodeOwn`, which is what an operation named on the store takes:
`s.freeAt a OwnGraph.NodeOwn.firstEdge` frees the head of `a`'s list through `a`.

Then the unchecked read the ownership layer is for: `OwnGraph.node.firstEdgeU` reads the own word
given that the object is alive, and `OwnGraph.node.alive_firstEdge` says what it holds is alive.

The operations in use — a new edge at the head of `a`'s list, with the old head moved under it:

```lean
-- a node owns the head of its edge list, an edge owns the next edge; src and dst stay weak
def addEdge (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  let t := OwnGraph.node.takeFirstEdge s a               -- the old head: ownership moves out
  let r := OwnGraph.node.newIntoFirstEdge t.store a a b  -- the new head, owned by `a`
  match h : t.taken.toOption with
  | some o => OwnGraph.edge.putNext r.store r.ptr o      -- the old head is the new edge's now
  | none => r.store
```

Not one condition of the `take`, the `newInto` or the `put` is written down. `a` is alive by the
caller's proof; the new edge is alive, unowned and has an empty `next` because it was just
allocated; the old head is alive and unowned because `take` is what took its owner away.
`own_tactic` moves each of those facts across the operations between where it holds and where it
is needed. The `match` binds `h`, because the laws about what a `take` hands back are stated over
`t.taken.toOption = some o`.

Each result is bound whole, with `let r := …`, and read through its field names. The fields are
what makes that writing read: `r.store` and `r.ptr` rather than `r.2` and `r.1`.

Those three calls are also one generated operation:

```lean
def addEdge1 (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  (OwnGraph.node.pushFirstEdge s a a b).store
```

`pushFirstEdge` is `OwnMap.pushOwnW n o o'`, where `o` is the field pushed into and `o'` the own
field of the new object that takes what `o` held (the macro calls it through `pushOwnCW`, which
equals it; see the invariant below). Its one condition is that `n` is alive; the
field need not be empty. At run time it is one pass: it reads the old head, allocates the new
object with a run of writes that ends by putting the old head in `o'` (`OwnStore.allocLinkW`),
points the old head's back-pointer at `o'` if there was an old head, and `put`s the new object in
`o`. The three calls each take a table or a back-pointer memory out of its vector and put it
back, and between them write `n`'s own word twice and the old head's back-pointer twice.

What is proved about it is one equation and what follows from it. `OwnMap.pushRefW` is the push
written out of the operations that already have laws — an allocation, a `take` of `o`, a `put` of
the old head into `o'` when there is one, and a `put` of the new object into `o` — and
`OwnMap.pushOwnW_eq` says `pushOwnW = pushRefW`. The allocation comes first in `pushRefW`, where a
user writing the three calls would put the `take` first; with the allocation first, the writes
that follow it sort and collapse in place into the ones `pushOwnW` makes, by
`Mem.write_write_self` (a second write to an address replaces the first), `Mem.write_comm` (writes
to different addresses commute) and `Mem.write_eq_self` (writing what an address already reads
changes nothing), each a line because a memory is a quotient by what it reads, and by
`allocW_post` in `Spec.lean`, which says a write added to the end of an allocation's run of writes
is that write made after the allocation. `Test/Macro.lean` reads the equation at this schema and
runs the one operation against the three calls on a ring, word for word.

This is `Test/Macro.lean`. A schema written out by hand reaches the same store through the
generic names — `OwnMap OKind`, `u.take a ONodeO.firstEdge`, `u.allocInto`,
`u.put r.ptr OEdgeO.next o` — with the kinds, the field types and the own-field types declared by
hand; `Test/OwnGraph.lean` is this function written that way, against the same `OwnMap`.

Taking the result apart costs the proofs. A pattern that binds the store to a name of its own —
`let ⟨old, u1⟩ := u.take a o`, or the same in a `match` — leaves nothing in the context saying
what `u1` is, and the tactic has nothing to work from: the conditions of the next operation then
have to be passed by hand or tested by a `?` or `!` form. That is the writing `ownRingLabel!` in
`Test/Macro.lean` uses, next to `ownRingLabel`, which reads the fields and writes no proof.

### Two pushes in one pass

Two edges pushed onto one list in a row are one generated operation too:

```lean
def addTwoEdges (s : OwnGraph.Store) (a b c : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  (OwnGraph.node.push2FirstEdge s a (src := a) (dst := b) (src2 := a) (dst2 := c)).store
```

`push2FirstEdge s a` takes the edge's data fields twice, as two groups. The first edge pushed gets
the first group and the second edge gets the second. Afterwards the second edge is the head of
`a`'s list, the first edge is under it, and the old head is under that. The result's `.ptr` is the
second edge. Its one condition is that `a` is alive, as for `pushFirstEdge`.

The first group's arguments are named after the fields. The second group's are named after the
field with `2` after it (`src2`). Where that name is already a field's name, or one of the fixed
parameters `s`, `p`, `hp`, the field's name gets `_2` instead (`x_2` for a kind with fields `x`
and `x2`), and then `_2_1`, `_2_2`, … until the name is free. A value is matched to its field by
its position in the group, never by its name.

`push2FirstEdge` is `OwnMap.pushOwn2CW`. Against two `pushFirstEdge` calls, it writes less:

| | two `pushFirstEdge` calls | `push2FirstEdge` |
|---|---|---|
| writes of `a`'s own word | two: the first edge, then the second | one: the second edge |
| passes over the back-pointer memory | two | one |

The one pass writes the same back-pointers the two passes write: the old head's, if there is an
old head, and the first edge's. The first edge is never written into `a`'s field and never read
back out of it.

What is proved is one equation. `OwnMap.pushOwn2CW_eq_pushOwnCW_pushOwnCW` says the fused push
equals the two pushes, the second on the store the first returns, as a whole `Alloced`: the same
handle and the same store, for every store in which `a` is alive. Its proof is in `OwnPush2.lean`.
The step `Own.lean` does not have is that an allocation commutes with a write to a live object's
own word (`setOwnW_allocW_comm`). The fused push allocates the second edge before the writes the
first push would make, and the two pushes allocate it after them.

The theorems around that equation:

- `pushOwnCW_twice_eq` is the store half, with the two pushes on the left. The equation above is
  proved from it. A `store_opt` rule that fuses two pushes in compiled code is proved from it as
  well (`ownGenPushD2_eq` in `Bench/Workload.lean`).
- `pushOwn2CW_ptr` and `pushOwn2CW_store` state the equation with two `pushOwnW`s, and are in
  `own_facts` at high priority. So `own_tactic` reads a fused push as the two pushes it is, every
  law of a push applies to it, and a third push after it needs no proof written.
- The macro proves `OwnGraph.node.push2FirstEdge.eq_push_twice` from the equation, for each list
  head ([Laws](#the-laws-of-the-generated-constructors)).

`Test/Push2Laws.lean` checks the generated laws, `Test/Push2Relations.lean` compares a fused push
with two pushes by what reads back, and `owngendiff` runs a double push on a live node against the
ownership model's push run twice.

![two pushes write a.firstEdge twice; push2 writes it once](img/push2-first-edge.svg)

*Look at the outlined field `a.firstEdge`: two pushes write it twice, the second time over `e1`.
`push2FirstEdge` writes it once, with `e2`. The list at the end is the same.*

<!-- Moved here from "The laws of the generated constructors" (block 5); placed with
     Ownership. The OwnGraph new.eq_alloc law it held is now Stack's, under "### The
     operations". -->

The generated push law of the owning `OwnGraph` schema, as `#check @` shows it:

```lean
OwnGraph.node.push2FirstEdge.eq_push_twice : ∀ (s : OwnGraph.Store) (p : OwnGraph.NodePtr)
  (a1 a2 b1 b2 : Ptr OwnGraph.Kind.node) (h : OwnGraph.node.alive s p = true),
  OwnGraph.node.push2FirstEdge s p a1 a2 b1 b2 h =
    let r := OwnGraph.node.pushFirstEdge s p a1 a2 h;
    OwnGraph.node.pushFirstEdge r.store p b1 b2 ⋯
```

<!-- Left in place from the old "### What the operations do" for the push / own_tactic block:
     its non-push part is now "### The operations" above. What is left is the guarded
     addresses (childA and the push) and the laws of a push. -->

The addresses of an own word and of a back-pointer are computed in a machine word under the guard
the plain store's field addresses have, with the `Nat` formula as the fallback and a theorem per
address that the two agree (`writeOwnG_eq`, `readOwnG_eq`, `ownerCodeG_eq`, `writeParG_eq`). Two
reads stay on the `Nat` path, through `ownWN`, and for one reason: the guard is a branch, and a
branch before a table is taken out moves where the compiler can reuse that table's cell. One is
the unchecked read a walk makes, `childA`: with the guard there the benchmark's `bump` and `sum`
together executed 92.5·10⁶ instructions more at n = 10⁶. The other is the read of the old head at
the start of a push: with the guard there every push allocated a table, and without it a push
onto an empty list allocates nothing. For the same reason the push writes the old head's
back-pointer as one `modifyPar` with the test for an empty list inside the function it is handed
(`modifyPar_ite_setPar`), and not as a test with a store built in each arm.

| law | what it says (ownership) |
|---|---|
| `pushOwnW_eq` | a push is an allocation, a `take` and a `put` or two: `pushOwnW = pushRefW` |
| `pushOwn2CW_eq_pushOwnCW_pushOwnCW` | a fused push is two pushes, handle and store |
| `pushOwn2CW_ptr`, `pushOwn2CW_store` | the same, as two `pushOwnW`s, for `own_tactic` |
| `pushOwnCW_twice_eq` | the store half, two pushes on the left, for `store_opt` |
| `alive_pushOwnW_self`, `owned_pushOwnW_self`, `child_pushOwnW`, `child_pushOwnW_link` | what a push hands back is alive and owned, the field pushed into holds it, and its own field holds what that field held before |
| `alive_pushOwnW`, `child_pushOwnW_other`, `owned_pushOwnW`, `distinct_pushOwnW`, `distinct_pushOwnW'` | a push leaves every live object alive, changes no other own field, changes who has an owner only for the new object — the old head is left out of that law, since it keeps an owner but a different one — and allocates an object that was not alive |

### Reading without a check, and `own_tactic`

A handle is a handle; what makes a read unchecked is a proof that the object is alive, and the
proof is an `autoParam`. `getA` reads a data field through one, `childA` walks an own field, and
`alive_childA` gives the next step's proof, so a walk down an owned chain writes nothing:

```lean
def sumEdges (s : OwnGraph.Store) (fuel : Nat) (acc : UInt64) (e : OwnGraph.EdgePtr)
    (he : OwnGraph.edge.alive s e := by own_tactic) : UInt64 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e                       -- no check
    let acc := acc + (OwnGraph.node.label s d).toUInt64   -- checked: `dst` is a weak handle
    let q := OwnGraph.edge.nextU s e                      -- no check
    if h : q.raw = 0 then acc else sumEdges s fuel acc ⟨q.raw⟩
```

The liveness proof is the **last** parameter, because Lean fills an `autoParam` only when the
arguments have run out; `fuel` and `acc` therefore come first. Nothing moves a proof to the new
store by hand: writing in a loop is

```lean
    let s' := OwnGraph.node.setLabel s d v
    if h : q.raw = 0 then s' else bumpEdges s' fuel ⟨q.raw⟩ v
```

and `own_tactic` carries the next edge's liveness across the write with `alive_set`.

**What the tactic is.** A `simp` with the `own_facts` set and the hypotheses, closed by `rfl`,
`assumption` or `decide`, and a `simp_all` with the same set where that fails. The set holds the
laws above — the ones that move a fact from the store an operation produced to the store it was
given — and a `simp` hypothesis is discharged with the same set, so a chain of operations peels
off one law at a time until the fact the caller holds is reached. It runs with `zetaDelta`, so a
store that arrives through `let` bindings is unfolded to the operations that made it. A generated
schema puts its accessors in the set as well, so a goal written in `OwnGraph.node.alive` becomes
one about `OwnMap.alive` before the laws run.

**What an operation of your own needs.** The set is the tactic's whole knowledge, so a `def` of
yours between two library calls is a name it has no law about and a chain through it stops. Either
tag the definition `@[own_facts]`, which lets the tactic unfold it, or state the facts it
guarantees as theorems and tag those; the slot map's
[README](README.md#extending-it-an-operation-of-your-own) works both through.

**What it does not prove.** Anything that needs the invariant rather than the history of the
store: that the tail of an edge list is not the edge that owns it, for instance, which is true but
is a fact about `OWf` and not about the operations the store was built by. Nor does it see
through a store bound by a pattern, which leaves no equation saying where the store came
from. Where it stops, `put?` and
`free!` are the answer, or the proof passed by hand — the `autoParam` is a default, not a wall.
`Test/OwnGraph.lean`'s `oDropFirstEdge` has a `put?` for that reason.

## Limits

Where each dimension stops, and what happens past it. Compile-time limits stop the schema from
building; run-time limits never give a wrong answer, at most a slower one.

| Dimension | Limit | Past it |
|---|---|---|
| Fields of one kind | about 50–100 in practice | `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by `cases f <;> cases g`, which is `n²` goals. Measured with one kind of `n` `UInt32` fields: 25 and 50 fields build, 100 fields exceeds the default `maxHeartbeats` (200000), which counts work and not time. A larger `maxHeartbeats` buys a little; the growth stays quadratic. |
| Kinds of one schema | quadratic in the same way | `slotWidth_cls` is `cases k <;> cases k'`; each pair is lighter than a field pair. Not measured. |
| Words of one object | `49152` (class 30) | `classOf` searches up to class 30 and `slotWidth_lt` asks for less than `2^16`; a wider kind gets a width its fields do not fit, and `index_fit` fails when the schema is built. |
| Kind numbers | below `2^31` | `kindIdx_lt`. |
| Reuses of one slot | `maxGen = 2^19 - 1` generations | The slot is retired rather than freed, so a freed handle stays dead; its words are not reused. |
| Slots of one class | none in the logic | A handle is `slot * 2^19 + gen`; past about `2^44` slots it is no longer below `2^63` and takes the **bignum path**, a Lean big number in a field: correct, slower. |
| Field values | none in the logic | A word at or above `2^63` takes the bignum path: it is a big number in the array. `encbench` measures allocating a kind whose `UInt64` field has its top bit set at 5.3× the instructions of one below `2^63`. |
| Memory | the machine's | As for any Lean `Array`. |

The fields-per-kind limit is the one a user meets. Its fix is to state `index` as a prefix sum of
the field widths in declaration order and prove disjointness once from that, so the macro's
per-schema obligation is linear.

- **Objects are fixed size.** Every kind's fields must fit in its slot; a variable-length part (an
  operand array, a string) needs a separate allocation, which this version does not provide.
- **A field is a fixed number of words.** A type whose values do not fit in a fixed number of
  words has to live in a side table. `Char` has no codec yet: it needs a proof about valid code
  points.
- **An address is still a `Nat` when allocating and in `getA`**, so computing one there is a
  tagged multiply and add with a small-integer check. `get`, `get2`, `set`, `setA` and `modify`
  compute theirs in a machine word under one guard, with no capacity bound and no law changed (see
  the benchmarks). Allocation stays on `Nat` because every write a new slot makes is past the end
  of its array, where the word path falls back and boxes; `getA` because moving it measured +5.9%.
- **A `UInt64` field whose values have the top bit set costs 5.3× the instructions** of one below
  `2^63` in `encbench` — writing it allocates a big number and reading it back as a word unpacks it (the bignum path).
  Nothing else in the store reaches `2^63`: a header word, a handle and every address stay below
  it.

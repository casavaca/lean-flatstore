# The slot map

A slot map is a store of objects in which a handle leads straight to its object, and a handle
to a freed object reads as dead. FlatStore's slot map is Rust's `slotmap` with the laws proved. It
keeps its words in `Mem`, the memory of [`../design.md`](../design.md). How to use it is in
[`README.md`](README.md).

This page, in order: [what a slot map is](#what-a-slot-map-is); [how objects are laid
out](#how-objects-are-laid-out); [the header word](#the-header-word);
[operations](#operations); [alloc](#alloc); [laws](#laws); [ownership](#ownership);
[limits](#limits). An appendix, [how `slot_schema` works](#how-slot_schema-works), shows the code
the macro writes.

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

Each object sits in a **slot** of a table. Making an object returns a **handle**, of type `Ptr k`
for an object of kind `k`. A handle can outlive its object, so each slot counts its uses, its
**generation**, and a handle keeps the generation it was made at:

![One table of five slots; e, c and f are alive, a, b and d are dead](img/slot-map.svg)

*How the table got here: `a`, `b`, `c`, `d` took slots 1 to 4; then `a` was freed and `e` took
its slot, `d` was freed and `f` took its slot, and `b` was freed. `c` is alive in slot 3; its
handle is not drawn.*

A dead handle is not an error: a read gives the field's default, and `set` and `free` change
nothing. The default of a field `f` is `dflt f` (`Schema.dflt` in `FlatStore/Schema/Class.lean`):
the value the field's [codec](#codecs) reads from all-zero words, so `0`, `false` or `.nil`.

### What a handle is made of

![a, e and f: slot above bit 19, generation below, kind in the type](img/handle-bits.svg)

`raw = slot * 2^19 + gen` (`mkRaw` in `FlatStore/MemPrim/Bits.lean`): the slot leads straight to
the object, with no hashing. The kind picks the table. Kinds of one size class share a table, so
the header keeps a kind number as well.

The store is a value: an operation returns the changed store, as `Std.HashMap` does, and at run
time changes it in place ([a memory is a value](../design.md#a-memory-is-a-value)).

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
an `edge`, or `.nil`. `Ptr k` and `Ptr? k` are the same structure, one `Nat` field `raw`
(`FlatStore/Schema/Class.lean`). `.nil` is `raw = 0`, which no live handle has. So a non-nil
`q : Ptr? k` becomes a `Ptr k` as `⟨q.raw⟩`, with the same number.

![one table per size class; a table has a header and a field memory](img/store-map.svg)

- **A kind gets a size class**, the narrowest at least as wide as its fields. The widths 1, 2, 3,
  4, 6, 8, 12, 16, … grow by at most half from class 3 on, so a kind pays for its own width, not
  the widest kind's.
- **Kinds of one class share its table**: the slots, the slot numbers and the free list.
- **`hdr` has one header word per slot; `fld` has `slotWidth` words per slot.** The fields are
  laid out in the order written: `index f` of `edge`'s `src`, `dst`, `next` is 0, 1, 2. (An
  [own field](#ownership), met later, goes after all the data fields.)

<details><summary>What a <code>Store</code> is in Lean</summary>

A `Store K` (`FlatStore/MemPrim/Store.lean`) has one field, `tabs : Vector Table 32`: one table
per size class, at index `cls k`. A `Table` has four fields: the memories `hdr` and `fld`,
`Table.next` and `freeHead` ([the free list](#the-free-list-and-retired-slots)).

The length is in the type and a schema's `cls k` is a `Fin 32`, so a class's table is reached
through `cls k` as it stands and the access is `lean_array_fget`: no bounds compare and no panic
branch, and no law has a hypothesis about how many tables there are. A class number carrying its
own bound is also what lets one statement of "`k` and `k'` are in one class" serve both the table
index and the address arithmetic, with no conversion between a bounded and an unbounded form.

A write takes the table out of `tabs` first: it reads the table, puts `Table.empty` in its place
(`clearTab`) and writes the changed table back. So the memories inside it are not shared, and the
write is in place.

</details>

### One table, two memories, with real numbers

```lean
slot_schema Chain where
  cell where
    value : UInt32      -- index 0
    next  : Ptr? cell   -- index 1: a handle to another cell, or `.nil`
```

![hdr: one word per slot; fld: two words per slot](img/two-memories.svg)

*`.nil` is `0`, the handle that names no slot; `b` is the number `2^19 + 1`.*

<details><summary>Why two memories, and not a header in front of each slot</summary>

The two memories answer different questions. `hdr` answers *is this handle alive*; `fld` answers
*what are the object's fields*. With one header word per slot, the headers are dense, and a
liveness check reads only headers. A header in front of each slot's data would pull a cache line
of data in with every check. No benchmark isolates this: the measured numbers compare the store
against other data structures, not against itself laid out differently.

</details>

<details><summary>The same layout in C++</summary>

A slot map as one would write it in C++, with the header in front of each slot:

```cpp
struct Header {
  bool     alive;
  uint32_t generation;    // counted up every time the slot is taken
  union {
    uint32_t kind;        // while alive: the kind of the object in the slot
    uint32_t freeNext;    // while dead: the next free slot
  };
};
struct Slot { Header hdr; char data[N]; };
std::vector<Slot> slots;
uint32_t next_slot;       // the first slot never used
uint32_t free_head;       // the free list's head
```

Here the header and the data are in two memories, and each `Header` is one word:

| C++ | here | the address of slot `i`'s words |
|---|---|---|
| `slots[i].hdr` | one word of `hdr` | `i` |
| `slots[i].data` | `slotWidth` words of `fld` | `i * slotWidth + index f` |
| `next_slot`, `free_head` | `Table.next`, `Table.freeHead` | |
| one `std::vector` per class | one `Table` per class, in a `Vector Table 32` | class `cls k` |

The `uint32_t`s are where the two differ most. This store's words are `Nat`s, with no bound;
*Why every word is a `Nat`*, under [the free list](#the-free-list-and-retired-slots), says why.

</details>

### What a schema proves

`slot_schema` writes an instance of the class `Schema` (`FlatStore/Schema/Class.lean`): the layout
above, with the proofs that it is sound.

| part | what it is | proved with it |
|---|---|---|
| `Field k`, `Ty f` | the fields of kind `k`; the type of field `f` | |
| `codec f` | how the field's value becomes words ([codecs](#codecs)) | |
| `index f` | the field's first word in the slot | `index_fit`, `index_inj`, `index_disj` |
| `cls k`, `slotWidth k` | the kind's class, a `Fin 32`; the width of its slots | `slotWidth_cls`, `slotWidth_lt` |
| `kindIdx k` | a number per kind, written into every header | `kindIdx_inj`, `kindIdx_lt` |
| `fields k` | every field of kind `k`, as a list, for `alloc` to write | `mem_fields` |

These are the eight proofs a schema carries.

<details><summary>What each proof says</summary>

- `index_fit`: a field's words fit in the slot.
- `index_inj`: two fields of a kind with one index are one field.
- `index_disj`: two fields of a kind do not overlap.
- `slotWidth_cls`: kinds of one class have one width.
- `slotWidth_lt`: a width is below `2^16`.
- `kindIdx_inj`: distinct kinds get distinct numbers. It is needed because kinds of one class
  share slots: without it, a `Ptr k` could be alive on an object of another kind, and its fields
  would be read with the wrong codecs. `slot_schema` numbers the kinds 0, 1, 2, … in the order
  they are written.
- `kindIdx_lt`: a kind number is below `2^31`, so a live header is below `2^51` and is built in
  a machine word (`hdrAt` in `Store.lean`).
- `mem_fields`: every field is in `fields k`, so `alloc` writes all of them.

[Limits](#limits) says where `slotWidth_lt` and `kindIdx_lt` stop a schema.

</details>

### Codecs

A field holds a typed value, and the memory holds words. A field's **codec** turns the value into
a fixed number of words, `n`, and back. `Codec α n` (`FlatStore/Codec.lean`) is the two functions,
`encW` and `decW`, and a proof that `decW (encW a) = a`:

![A UInt32 to one word and back, a Pair to two words and back](../img/codec-trip.svg)

The library has one-word codecs for `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`; a user can
write others, such as the two-word `Pair` in `Test/Shapes.lean`. `Nat`, `String` and `Char` have
none.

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

The header is one `Nat` (`FlatStore/MemPrim/Bits.lean`): live `mkHdr kd g = g + 2^19 + kd * 2^20`,
dead `deadHdr l g = g + l * 2^20`, where the link `l` is the next free slot and 0 ends the list.

![section 1's table four steps on, then three words in bits](img/header-words.svg)

*Thick outline: a header the step wrote. Blue arrow: a link.*

**The alive test is one comparison** (`aliveRaw` in `FlatStore/MemPrim/Store.lean`): the slot's
header against `mkHdr kd (genOf r)`, the last line of the figure. The generation reads out of a
header and a handle alike as `h % 2^19`, so it must stay at most `maxGen = 2^19 - 1`, below the
live bit.

### The free list, and retired slots

A table keeps two numbers besides its memories (`Table` in `FlatStore/MemPrim/Store.lean`).
`Table.next` is the first slot never used. It is not the `next` field of the examples' lists, and
this page always writes it `Table.next`. `freeHead` is the first free slot, or 0. The dead headers'
links are the rest of the list. Freeing and reusing a slot allocates nothing.

- **`alloc`** takes `freeHead` and moves it to the link (step 2), or with an empty list takes
  `Table.next` (`claim` in `Store.lean`). The generation goes up by 1; a header never used is 0.
- **`free`** writes a dead header with the same generation, linked to the old head (step 3).
- **A slot freed at `maxGen` is retired**: link 0, not on the list (step 4). Its handles stay dead
  for good, and its words are never reused.
- **Slot 0 is retired from the start** (`Table.empty`), so `0` means *no slot* in a link, in
  `freeHead` and in a [`par` word](#a-third-memory-par).

<details><summary>Why every word is a <code>Nat</code>, and what that costs</summary>

The field above bit 19 has no bound in the logic, and that is what keeps every law unconditional.
`alloc` never fails, so nothing bounds how many slots a store has handed out. A slot number is
then a `Nat`, and so is everything built from one: an address, a link, a handle. A fixed-width
link, such as a C++ slot map's `uint32_t freeNext`, says "at most `2^32` slots". Here that bound
would be a hypothesis on every law, and no law carries one.

At run time a `Nat` below `2^63` is a tagged scalar, with no allocation
([values](../design.md#values-a-word-or-a-big-number)). [Limits](#limits) says at what slot
numbers a header and a handle reach `2^63` and take the bignum path. Below it, a header and a
handle are built in a machine word under a guard, with the `Nat` formula as the fallback, and a
theorem says the two agree (`writeHdr_eq`, `mkRawFast_eq`).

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

- **`alloc`** makes an object of kind `k` with the value `init f` in each field `f`, and always
  succeeds. Its `Alloced` holds the new handle as `.ptr` and the changed store as `.store`; at run
  time it is a pair ([alloc](#alloc)).
- **`free`** frees the object. **`alive`** is [the alive test](#the-header-word).
- **`get`** reads the field `f`, and **`set`** writes it, each after the alive test. A dead handle
  reads the default ([what a slot map is](#what-a-slot-map-is)).
- **`get2`** and **`modify`** are the **fused forms**. `get2` reads two fields under one test.
  `modify` reads a field and writes it back under one test.
- **`getA`** and **`setA`** are the **unchecked forms**. They take a proof that the handle is
  alive and skip the test, as `m[a]` with a proof of `a ∈ m` does for `Std.HashMap`.

Each test is one read of `hdr`.

<details><summary>What the fused and unchecked forms save</summary>

`setA` is for a read and a write with something else in between: a caller that holds `alive s p`
from the read spends it on the write. `alive_alloc_kind_ne` and `alive_allocW_kind_ne` carry that
proof across an allocation of another kind, since two kinds with different kind numbers never
share a slot. `get2`, `modify`, `setA` and `alive_alloc_kind_ne` together take the
[ring benchmark](benchmarks.md#the-ring)'s header reads from 3.6 to 2.7 million per hundred
thousand nodes.

</details>

A `MemMap K` is a `Store K` together with its invariant `Wf`. Every operation returns a `MemMap`,
with the proof, so a user threads no invariant through anything.

<details><summary>What <code>Wf</code> says</summary>

`Wf` says of each table that its free list threads dead slots with none on it twice, that a slot
never used holds a zero header, that a live slot's generation is at least one, and that slot 0 is
retired.

</details>

**Each operation has a name per kind and field.** `slot_schema` generates them:
`Shapes.circle.radius s p` is `get s p .radius`. It also generates a constructor per kind:
`Shapes.circle.new s 6` makes a circle of radius 6, as `alloc` does, but by its own writes
([alloc](#alloc)). The appendix, [how `slot_schema` works](#how-slot_schema-works), shows all of
them.

## alloc

A generated `new` does not call `alloc`. It writes the fields itself, in a straight line, where
`alloc` walks the field list. That raises two questions. Does every law of `alloc` hold of what
`new` makes? And does each argument of `new` land in the field it is named after? `WritesFields`
answers the first, and `new.eq_alloc` the second.

`alloc` claims a slot ([the free list](#the-free-list-and-retired-slots)), writes its header, and
writes each field `f` at `fld[slot * slotWidth + index f]`. A write past the end of a memory grows
it ([a write](../design.md#a-write-set-push-or-grow)), so `alloc` has no capacity condition, and
no law has one.

`allocW` is `alloc` with the field writes passed in: `wr m base` writes the fields into the memory
`m`, from the slot's first word `base`. `alloc` is `allocW` of `initFields`, the walk over the
field list, so there is one definition and not two. `allocW` asks for a proof that `wr` writes what
the walk writes for some field values (`Store.lean`):

```lean
def WritesFields (k : K) (wr : Mem → Nat → Mem) : Prop :=
  ∃ init : (f : Field k) → Ty f,
    ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)
```

**What `WritesFields` guarantees.** The object `allocW` makes is one `alloc` could have made. So
the invariant holds after it, and every law that holds whatever the field values are holds of it:
the new handle is alive, and every other handle keeps its liveness and its fields. The `init` is
inside a `Prop`, so it is erased at run time.

**What it does not: which value goes in which field.** `WritesFields` asks only that *some*
`init` matches the writer, and the macro builds the writer and that `init` from one list of
values. A swap in that list swaps both:

![a swapped list gives a writer and an init that agree](img/constructor-bug.svg)

**So `new.eq_alloc` takes the order from the schema.** It names `new`'s parameters after the
fields, in the order they are written, and puts each in the field of its name:

```lean
Graph.edge.new s src dst next = MemMap.alloc s .edge (fun f => match f with
  | .src => src | .dst => dst | .next => next)
```

The code that builds it reads only the field list, never the writer. To prove it, Lean has to show
that the writer writes the same words as this `alloc`:

![a swapped writer passes WritesFields and fails new.eq_alloc](img/constructor-law.svg)

## Laws

A **law** is a theorem about the operations (`FlatStore/MemPrim/Spec.lean`). It holds for every
store and every handle, even one built by hand from any `Nat`, with no capacity hypothesis:

![a chain of stores; beside each step, the laws it shows](img/laws.svg)

All of them, by what they say (the statements are under the table):

| says | laws |
|---|---|
| `set` changes one field, and nothing else | `get_set_self`, `get_set_other`, `get_set_field`, `alive_set` |
| `new` makes a live object, and keeps the rest | `alloc_fresh`, `alive_alloc_kind_ne`, `alive_allocW_kind_ne` |
| `free` kills one handle, and keeps the rest | `free_dead` |
| a dead handle reads the default, and a `set` through it changes nothing; a live one is never `0` | `get_dead`, `set_dead`, `raw_ne_zero` |
| freed stays freed | `freed_free_self`, `freed_set`, `freed_free`, `freed_alloc`, `not_alive_of_freed` |
| a fused or unchecked form equals the checked operations | `getA_eq_get`, `setA_eq_set`, `get2_eq`, `modify_eq` |
| a writer that writes the fields is `alloc` | `allocW_eq`, `allocBatchW_eq_allocSeq`, `allocSeq_zero`, `allocSeq_succ` |

Every law depends only on `propext`, `Classical.choice` and `Quot.sound`: Lean's three standard
axioms. So no law rests on a `sorry` or on an axiom of this library's own. Ownership adds laws of
its own.

`Test/Graph.lean` proves a client fact from the laws alone: `addEdge` puts the new edge at the
head of the list (`firstEdge_addEdge`).

<details><summary>The statements</summary>

With `s : MemMap K`. The `MemMap.` prefix is left out. A location, `loc p f`, is the kind number,
the handle and the field's index. In `alloc_fresh` and `free_dead`, "every other handle" means a
handle with another kind number or another raw number. `Freed s p` says that `p`'s slot has a
later generation than `p`, or is dead at `p`'s generation.

| law | statement |
|---|---|
| `get_set_self` | `alive s p → get (set s p f v) p f = v` |
| `get_set_other` | `loc p f ≠ loc q g → get (set s p f v) q g = get s q g` |
| `get_set_field` | `f ≠ g → get (set s p f v) p g = get s p g` |
| `alive_set` | `alive (set s p f v) q = alive s q` |
| `get_dead` | `alive s p = false → get s p f = dflt f` |
| `set_dead` | `alive s p = false → set s p f v = s` |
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

A law of `alloc` reaches a generated constructor through the constructor's equation
([alloc](#alloc) says why the equation is needed). A proof rewrites with the equation, then uses
the law (`Test/NewEqAlloc.lean`):

```lean
slot_schema G where
  point where
    x : UInt32
    y : UInt32

theorem G.point.new.get_x (s : G.Store) (a b : UInt32) :
    let r := G.point.new s a b
    G.point.x r.store r.ptr = a := by
  rw [G.point.new.eq_alloc]                         -- new is alloc …
  exact (s.alloc_fresh G.Kind.point (fun f => match f with
    | G.PointField.x => a
    | G.PointField.y => b)).2.2.1 G.PointField.x     -- … and alloc_fresh reads x back
```

The two equations:

| the constructor | is proved equal to | by | generated for |
|---|---|---|---|
| `new` | `alloc`, each argument in the field of its name | `new.eq_alloc` | every kind |
| `newBatch` | `allocSeq`: `m` `alloc`s in a row | `newBatch.eq_allocSeq` | every kind of a plain store |

`push<Field>`, `newInto<Field>` and `newOwning<Field>` have no equation yet. The laws that hold
whatever the field values are reach them through `WritesFields`; which value lands in which field
rests on the macro's writer ([alloc](#alloc)). The walks along a list
([README](README.md#walking-a-list)) have no laws yet either.

<details><summary>The two laws of <code>Graph</code>'s edge, how each law is proved, and its
name</summary>

`Graph.edge.new.eq_alloc` and `Graph.edge.newBatch.eq_allocSeq`, as `#check @` shows them (with
one long line broken):

```lean
Graph.edge.new.eq_alloc : ∀ (s : Graph.Store) (src dst : Ptr Graph.Kind.node)
  (next : Ptr? Graph.Kind.edge),
  Graph.edge.new s src dst next =
    MemPrim.MemMap.alloc s Graph.Kind.edge fun f =>
      match f with
      | Graph.EdgeField.src => src
      | Graph.EdgeField.dst => dst
      | Graph.EdgeField.next => next
```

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

Each of the two was checked against a macro with its mapping reversed on purpose: the law then
fails to prove, with the "could not prove" error the
[README](README.md#when-slot_schema-cannot-declare-a-law) describes.

Each law's name is a child of the operation's name (`new.eq_alloc`), so no accessor the schema
generates can have it. What `slot_schema` reports when a law cannot be declared is in the
[README](README.md#when-slot_schema-cannot-declare-a-law).

</details>

## Ownership

A weak field, such as `Chain`'s `next : Ptr? cell`, holds a handle and nothing more, and every
read through it is checked. An **own field** says more: the object it holds can be freed only
through that field, with `freeAt`. Freeing the object that holds the field does not free it. An
own field is written as the kind's bare name with a `?` after it:

```lean
slot_schema Stack where
  cell where
    value : UInt32
    next : cell?
```

This is `Chain` with `next` owning. `slot_schema` makes `Stack.Store` an `OwnMap Stack.Kind`, the
owning store (`FlatStore/MemPrim/Own.lean`). The `?` says that the field may be empty. `new` takes
no argument for an own field, so a new object's own fields start empty. The allocations that fill
an own field as they make an object are `newIntoNext`, `newOwningNext`
([the operations](#the-operations)) and `pushNext` ([a push](#a-push-in-one-pass)). An own field
that always holds a child, `next : cell`, is not supported yet, and `slot_schema` says so.

**Two rules** make an own field safe to read without a check:

1. At most one own field holds any one object. That field is the object's **owner**.
2. An object that has an owner is freed only through its owner.

With one condition of `put`, they keep one fact true, `alive_childA`: in a store `s`, an own field
of an object alive in `s` is empty or holds an object alive in `s`. So a walk down `next` proves
the top object alive once, and each step down gets its proof from that law. A checked read through
a dead handle is harmless, but a read that skips the check reads the slot's words as they are: the
freed object's, or another object's once the slot is reused. The fact keeps an own field from
naming such a slot.

The rules keep a `free` from killing what a field holds: an owned object has one owner, and is
freed only through it, which empties that field. They leave a gap where a link is made. Suppose,
hypothetically, a `putNext` that took a dead child. Free an unowned `b`, then put its stale handle
in a live `a.next`. Neither rule is broken: `b` had no owner when it was freed, and only `a.next`
holds it. But `a.next` now names a dead slot. The real `put` asks for a live child (`hc` in
`OwnMap.put`), so it refuses this sequence. How the store keeps the fact, word by word, is
[`OWf.own`](#the-invariant-of-an-own-field).

### What the rules cost

- **`free` is refused on an object that has an owner.** It takes a proof that nothing owns its
  argument, and so does its law `Stack.cell.free_dead`. An owned object is freed through its
  owner: `s.freeAt p Stack.CellOwn.next` takes the object out of `p.next` and frees it.
- **Freeing an owner frees nothing else.** What its own fields held stays alive, with no owner. A
  handle kept to such an object still reads it and can free it; with none kept, it is leaked.
  Freeing the children too would make `free` walk a chain of unknown length.
- **Ownership is not a forest.** `put` does not test whether the child is an ancestor of the
  owner, so a cycle of owners can be built. The rules still hold on a cycle, so the reads without
  a check stay sound, but a walk down own fields does not end by itself: it takes `fuel`.
- **A reference that does not decide a lifetime stays weak**, of type `Ptr k` or `Ptr? k`. Many
  weak handles may name one object, and a read through one is checked.

### A third memory: `par`

Both rules need one fact per object: which own field holds it, if any. The owning store keeps it
in a third memory per class, `par`, with one word per slot like `hdr`:

```lean
structure OwnStore (K : Type) [OwnSchema K] where
  s : Store K                -- the tables: hdr and fld per class, as before
  pars : Vector Mem numCls   -- par per class (numCls = 32), one word per slot
```

`par[slot]` is `0`, or the **owner code** `oaddr * 32 + cls` of the field that holds the object
(`ownerCode` in `Own.lean`). `owned p` reads that one word.

```lean
let b := Stack.cell.new Stack.Store.empty 7
let a := Stack.cell.new b.store 5
let s1 := Stack.cell.putNext a.store a.ptr b.ptr   -- s1
let t := Stack.cell.takeNext s1 a.ptr              -- s2 is t.store, and t.taken is b
let s3 := Stack.cell.free s1 a.ptr                 -- s3
```

![put writes a.next and par[1] = 161; take and free a each write par[1] back to 0](img/own-ops.svg)

<details><summary>Why the owner code is built this way</summary>

- **It names the field, not the owner.** `owner_unique` says that two own fields holding one
  object are the same field, and a field's address says which field it is.
- **The class is in it.** Objects of different classes can have the same slot number, and so the
  same field address. Without the class, one object's `par` word could name another's field.
- **`0` is left to mean "no owner".** A live object's slot number is at least 1, and so is the
  address of a field in its slot, so every owner code is at least 32 (`ownerCode_ne_zero`).

</details>

### The invariant of an own field

The rules and `alive_childA` are what a caller sees. What the store keeps underneath is `OWf.own`
(`FlatStore/MemPrim/Own.lean`), one part of the invariant every `OwnMap` carries. For every own
field of a live object, its word is `0`, or both of these hold:

1. The handle names a live object of the field's target kind.
2. That object's `par` word is the owner code of this field.

Part 1 is `alive_childA` once the word is not `0`. Part 2 is rule 1. An object has one `par` word,
so two own fields that hold it have one owner code, and `owner_unique` says two live fields with
one owner code are the same field. Each operation proves `OWf` again for the store it returns.
`put` needs `hc`, that the child is alive, for part 1, and `hc0`, that nothing owns the child, for
part 2: the `par` word it writes would otherwise stop naming the field that held the child before.

### The operations

The figure above used three of them. These are all the operations that change what an own field
holds, and each asks for what keeps the rules and `OWf.own` true:

| operation | what it does | asks for | because otherwise |
|---|---|---|---|
| `putNext s p c` | puts `c` in `p.next` | `p` alive | `p.next` is not there to write |
| | | `c` alive | `p.next` would name a dead slot (`alive_childA`) |
| | | nothing owns `c` | `c` would have two owners (rule 1) |
| | | `p.next` empty | `put` would have to detach the child it held |
| `takeNext s p` | empties `p.next`; hands back what it held (`.nil` if empty) as `.taken` | `p` alive | |
| `newIntoNext s p v` | makes a cell of value `v` in `p.next` | `p` alive; `p.next` empty | as for `putNext` |
| `newOwningNext s c v` | makes a cell of value `v` that owns `c` | `c` alive; nothing owns `c` | as for `putNext` |
| `free s p` | frees `p`; what `p`'s own fields held loses its owner | nothing owns `p` | rule 2 |
| `s.freeAt p Stack.CellOwn.next` | takes what `p.next` holds, and frees it | `p` alive | |

The empty `p.next` is `put`'s contract, not the invariant's. An operation that swapped the child
and handed back the old one could keep `OWf.own` true too. `put` only fills; `take` empties, and
hands back a child with no owner, which `free` accepts.

`newIntoNext` grows a tree down from its root. `newOwningNext` grows a list up from its last cell:
nothing owns the new cell, so it can be the next call's `c`. The generated names end in the
field's name; the generic ones are on `OwnMap`: `put`, `take`, `allocInto`, `allocOwning`, `free`,
`freeAt`.

**Each condition is a proof argument with a default.** A parameter written
`(h : P := by own_tactic)` is an `autoParam`: at each call that leaves `h` out, Lean runs
[`own_tactic`](#reading-without-a-check-and-own_tactic) to produce it. So the code above writes no
proof. As with `a[i]`, `a[i]?` and `a[i]!`, `putNext?` tests and answers `none`, and `putNext!`
tests, panics and leaves the store as it was; so do `take` and `free`. The generated allocations
are proved only.

**On data fields, an owning store is the plain store**: the same accessors and laws, with the
same names and statements, so such code does not change when a field starts to own. Exceptions:
no `newBatch`, and `new.eq_alloc` states `OwnMap.alloc`, which also empties the own fields.
`OwnMap K` is an `OwnStore K` together with its invariant `OWf`.

<details><summary>The invariant, the signatures, the <code>?</code> and <code>!</code> forms,
and <code>Stack</code>'s <code>new.eq_alloc</code></summary>

`OWf` has three parts: the plain store's `Wf`; the rules' fact, that an own field of a live
object is empty or holds a live object whose `par` word names that field; and that the `par` word
of a slot not in use is `0`, so an allocation leaves `par` alone.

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

`Stack`'s `new.eq_alloc`, as `#check @` shows it:

```lean
Stack.cell.new.eq_alloc : ∀ (s : Stack.Store) (value : UInt32),
  Stack.cell.new s value =
    MemPrim.OwnMap.alloc s Stack.Kind.cell fun f =>
      match f with
      | Stack.CellField.value => value
```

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
- **`free` does what the figure shows.** `free_dead`: after `free s p h`, `p` is dead. It takes
  `free`'s proof that nothing owns `p`, and it says nothing about other objects. Those are
  separate laws: `alive_free` says every other object keeps its liveness, and
  `child_free_other` and `owned_free_other` above say which own and `par` words stay.
- **The data-field laws of the plain store hold word for word:** `get_set_self`,
  `get_set_other`, `get_set_field`, `get_dead`, `set_dead`, `getA_eq_get`, `get2_eq`, `setA_eq_set`,
  `modify_eq`, `alive_set`, `alive_alloc_kind_ne`, `alive_allocW_kind_ne`, `raw_ne_zero`.
  `childA_eq_child`: the unchecked own-field read reads what `child` reads.
- **A tested form is the proved one when the conditions hold:** `put?_eq_some`, `put!_eq_put`,
  `take?_eq_some`, `take!_eq_take`, `free?_eq_some`, `free!_eq_free`, and the same for
  `allocInto` and `freeAt`. When they fail, it answers `none`, or panics and gives back the store
  it was handed: `put?_eq_none`, `put!_eq_self`, `take!_eq_self`, `free!_eq_self`,
  `freeAt!_eq_self`, ….
- **`allocCW_eq_alloc`**: `allocCW` with a writer of exactly `init`'s fields is `alloc` of `init`.

The laws of a push are under [a push in one pass](#a-push-in-one-pass).

</details>

### A push in one pass

With the operations above, a new cell on top of `a`'s list takes three steps: `takeNext a` hands
back the old head, `newIntoNext a 9` makes the new cell in `a.next`, and `putNext` puts the old
head in the new cell's `next`. Between them they write `a.next` twice and the old head's `par`
word twice. `pushNext` does the same in one pass and writes each word once. From s1:

```lean
let r4 := Stack.cell.pushNext s1 a.ptr 9      -- s4, and r4.ptr is c
```

![pushNext writes a.next once, and each par word once](img/own-push.svg)

- **Its one condition is that `a` is alive.** The field need not be empty: an old head goes under
  the new cell.
- **It is proved equal to an allocation, a `take` and `put`s.** `OwnMap.pushOwnW_eq` says, for
  every schema, that the push is `OwnMap.pushRefW`: allocate, `take` the old head, `put` it under
  the new cell, `put` the new cell in `a.next`. So every law of an allocation, a `take` and a
  `put` carries over to a push.
- **The three steps above take the old head first, and that order is tested, not proved.** The
  table below sets the two orders side by side.
- **Only a field that heads a list gets a push**: the kind it holds has exactly one own field, of
  that same kind, so there is one place for the old head to go. A tree node with own fields `left`
  and `right` has two, and gets no push; there, write the three steps.

Each column is one sequence, read top down; the last two rows say how it is compared with the push:

| | proved: `OwnMap.pushRefW` | tested: the three steps |
|---|---|---|
| step 1 | allocate the new object | `take` the old head |
| step 2 | `take` the old head | allocate the new object into the field (`newInto…`) |
| step 3 | `put` the old head under the new object | `putNext` the old head under the new object |
| step 4 | `put` the new object in the field | — |
| field was empty | `take` hands back nothing; step 3 is skipped | the same |
| evidence | `OwnMap.pushOwnW_eq`, a proof | `Test/Macro.lean`, by `native_decide` |
| equal to the push | handle and store, for every input | `ringWords`, for one ring |

`pushOwnW_eq` holds for every schema and every input its hypotheses allow. The test builds one
ring in `OwnGraph`, of three nodes and six edges, both ways. `ringWords` reads each node's and
edge's liveness, ownership and fields through the checked getters, so the test says nothing about
words a caller cannot read, such as the free list.

<details><summary>The push's law, and the laws that follow from it</summary>

The generated `Stack.cell.pushNext` (`FlatStore/Schema/Syntax.lean`) calls `OwnMap.pushOwnCW`.
`OwnMap.pushOwnCW_ptr` and `OwnMap.pushOwnCW_store` say that its handle and its store are those of
`OwnMap.pushOwnW n o o'`, and `pushOwnW_eq` says that `pushOwnW` is `pushRefW`. Both sides of
`pushOwnW_eq` take the same writer `wr`, the one the macro builds from the named arguments. So the
theorem does not check which argument lands in which field; as for `newInto<Field>`, that rests on
the macro's writer ([the constructors' laws](#the-laws-of-the-generated-constructors)). `n` is the
object pushed onto. `o` is the own field pushed into, and `o'` is the new object's own field that
takes the old head. Own fields are values of a type the schema generates. For `Stack`, both are
`Stack.CellOwn.next`. The push fills the new cell's `next` in the allocation's own run of writes;
the three steps take the class's table out a second time to do it.

`OwnMap.pushRefW` is the push written with operations that already have laws: an allocation, a
`take` of `o`, a `put` of the old head into `o'` when there is one, and a `put` of the new object
into `o`. `OwnMap.pushOwnW_eq` says `pushOwnW = pushRefW`. In `pushRefW` the allocation comes
first, where the three steps put the `take` first. With the allocation first, the writes after it
sort and collapse into the ones `pushOwnW` makes. Three laws of `Mem` do that:

- `Mem.write_write_self`: a second write to an address replaces the first.
- `Mem.write_comm`: writes to different addresses commute.
- `Mem.write_eq_self`: writing what an address already reads changes nothing.

Two memories are equal when every address reads the same in both (`Mem.ext`), so each of the
three is proved by comparing reads, in a few lines. One more step is `allocW_post` in
`Spec.lean`: a write added to the end of an allocation's run of writes is that write made after
the allocation.

The laws of a push are all in `own_facts`, the set of laws `own_tactic` rewrites with
([below](#reading-without-a-check-and-own_tactic)):

- `alive_pushOwnW_self`, `owned_pushOwnW_self`, `child_pushOwnW`, `child_pushOwnW_link`: what a
  push hands back is alive and owned, the field pushed into holds it, and its own field holds
  what that field held before.
- `alive_pushOwnW`, `child_pushOwnW_other`: a push leaves every live object alive, and changes no
  other own field.
- `owned_pushOwnW`: a push changes who has an owner only for the new object. The old head is left
  out of that law: it keeps an owner, but a different one.
- `distinct_pushOwnW`, `distinct_pushOwnW'`: the new object is no object that was alive.

</details>

### Reading without a check, and `own_tactic`

Every read tests the header first ([Operations](#operations)). Here is when that test can fail,
and when it cannot:

![weak next: the test fails on a reused slot; own next: free b is refused](img/why-check.svg)

So under ownership the test is dead weight, and a proof can stand in for it: prove the first cell
alive once, and each next cell's proof follows (`alive_childA`).

So each field has a second read, which takes that proof instead of testing:

| field | checked read | read with a proof `hp : alive s p` |
|---|---|---|
| data | `Stack.cell.value s p` | `Stack.cell.valueU s p hp` (`OwnMap.getA`) |
| own | `Stack.cell.next s p` | `Stack.cell.nextU s p hp` (`OwnMap.childA`) |

and `Stack.cell.alive_next` (`OwnMap.alive_childA`) makes the next cell's proof:
`alive s p → (next s p).raw ≠ 0 → alive s ⟨(next s p).raw⟩`. Here `next s p` is a `Ptr? cell`,
and `⟨(next s p).raw⟩` is the same number as a `Ptr cell`
([`Ptr` and `Ptr?`](#how-objects-are-laid-out)). The same walk both ways, on s4 of the push
figure:

![the checked walk reads hdr before each read; with proofs, only fld](img/unchecked-walk.svg)

**`own_tactic` writes the proofs.** `hp` is an `autoParam` ([the operations](#the-operations)), so
the walk writes none:

```lean
def sumStack (s : Stack.Store) (fuel : Nat) (acc : UInt64) (p : Stack.CellPtr)
    (hp : Stack.cell.alive s p := by own_tactic) : UInt64 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc := acc + (Stack.cell.valueU s p).toUInt64   -- no header test
    let q := Stack.cell.nextU s p                       -- no header test
    if h : q.raw = 0 then acc else sumStack s fuel acc ⟨q.raw⟩
```

On s4, `sumStack r4.store 3 0 a.ptr` is 21. At the recursive call, `own_tactic` proves the next
cell alive from `hp`, `h` and `alive_next`. The proof is the last parameter, because Lean fills an
`autoParam` only when the arguments have run out.

**Each proof is about one store.** In s4, `a` and `c` are alive and `a.next` holds `c`. In
`s' := s4.freeAt a Stack.CellOwn.next`, `a` is still alive, `a.next` is empty, and `c` is dead. So
"while `a` is alive, `c` is too" is false across updates. A proof about s4 is used in `s'` only
after a law of the operation carries it across, or a check makes it again. `sumStack` changes
nothing, so every proof it uses is about the `s` it reads.

**A write in the loop needs no proof either.** After `setValue s p v`, the next call needs its
cell alive in the new store. `own_tactic` is a `simp` over `own_facts`. `own_facts` is a named
simp set: a list of rewrite lemmas, each tagged `@[own_facts]`. It holds laws such as `alive_set`
(`alive (set s p f v) q = alive s q`), `alive_put` and `alive_pushOwnW`, each of which turns a
fact about the store an operation returns into one about the store it was given. `own_tactic`
applies one law per operation, down to a fact the caller holds (`bumpStack` in the details
below). It does not prove:

- **A fact across a `def` of your own.** Tag the definition `@[own_facts]`, or state its
  guarantees as theorems and tag those; the slot map's
  [README](README.md#extending-it-an-operation-of-your-own) works both through.
- **A fact that needs the invariant, not the store's history**, such as that two different live
  cells' `next` fields never hold one cell. Rule 1 makes it true, but it is a fact about `OWf`.
- **A fact about a store bound by a pattern**, such as `let ⟨o, s⟩ := …`. Nothing then says which
  operations made `s`.

Where the tactic stops, pass the proof by hand, or use a `?` or `!` form, which tests the
condition when it runs.

<details><summary>How the tactic peels a chain, and a write inside a walk</summary>

It is one `simp +zetaDelta only [own_facts, *]`, closed by `rfl`, `assumption` or `decide`.
Where that fails, it tries a `simp_all` with the same set. `*` adds the hypotheses in context.
`simp` proves each law's own hypotheses with the same set. So a chain of operations is peeled one
law at a time, down to a fact the caller holds. `zetaDelta` unfolds a store bound by `let` into
the operations that made it. A generated schema puts its accessors in the set, so a goal about
`Stack.cell.alive` becomes one about `OwnMap.alive` first. The set is the tactic's whole
knowledge, so a chain through a name it has no law about stops there. The `autoParam` is a
default, not a wall.

Here `own_tactic` carries the next cell's liveness across `setValue` with `alive_set`:

```lean
def bumpStack (s : Stack.Store) (fuel : Nat) (p : Stack.CellPtr) (v : UInt32)
    (hp : Stack.cell.alive s p := by own_tactic) : Stack.Store :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    let q := Stack.cell.nextU s p
    let s' := Stack.cell.setValue s p v
    if h : q.raw = 0 then s' else bumpStack s' fuel ⟨q.raw⟩ v
```

</details>

<details><summary>Why <code>childA</code> and a push's first read compute addresses on
<code>Nat</code></summary>

The addresses of an own word and of a `par` word are computed in a machine word, under the guard
the plain store's field addresses have, with the `Nat` formula as the fallback. A theorem per
address says the two agree (`writeOwnG_eq`, `readOwnG_eq`, `ownerCodeG_eq`, `writeParG_eq`). Two
reads stay on the `Nat` path, through `ownWN`, for one reason. The guard is a branch, and a branch
before a table is taken out moves where the compiler can reuse that table's cell.

- `childA`, the read a walk makes. With the guard there, the `bump` and `sum` phases of the
  [ring benchmark](benchmarks.md#the-ring) together executed 92.5·10⁶ instructions more at
  n = 10⁶.
- The read of the old head at the start of a push. With the guard there, every push allocated a
  table. Without it, a push onto an empty list allocates nothing.

For the same reason, a push writes the old head's `par` word as one `modifyPar`, with the test
for an empty list inside the function it is handed (`modifyPar_ite_setPar`). It does not write it
as a test with a store built in each arm.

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
and `push`.

**None of the `CW` forms has laws of its own about liveness, ownership or what a field holds.**
Each has a bridge to the form without the second function (`allocCW_ptr`, `allocCW_store` and
their like). The bridge's left side mentions both functions, so it is a `simp` rule, and it is in
`own_facts` at high priority. So `own_tactic`
rewrites a `CW` form back before any law runs, and every law about `allocW`, `allocIntoW`,
`allocOwningW` and `pushOwnW` applies as it stands. The one other equation about a `CW` form is
`OwnMap.allocCW_eq_alloc`: `allocCW` with a writer of exactly `init`'s fields is `alloc` of
`init`. A generated `new.eq_alloc` is proved by it, and it is not in `own_facts`. A store written
by hand calls `allocW` and keeps `clearOwnsAt`, which is specialized on its list
(`@[specialize os]`).

</details>

## Limits

A compile-time limit stops `slot_schema` with an error on the schema. A run-time limit never gives
a wrong answer, at most a slower one.

**What `slot_schema` rejects.** The first four rows are sizes, from the one a user meets first to
one no user reaches. The last three are forms the macro does not accept.

| what | the limit | past it |
|---|---|---|
| fields of one kind | about 50–100 | the proofs run out of `maxHeartbeats` |
| kinds of one schema | quadratic, as fields are | not measured |
| words of one object | `49152` (class 30) | `index_fit` fails |
| kind numbers | below `2^31` | `kindIdx_lt` fails |
| a field's type | one with a [codec](#codecs) | rejected: `Nat`, `String` and `Char` have none |
| a kind with no field at all | rejected | a parse error, not a message of its own |
| an own field | may be empty: `next : cell?` | `next : cell` is rejected |

<details><summary>Why each limit is where it is</summary>

- **Fields of one kind.** `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by
  `cases f <;> cases g`. That is `n²` goals for `n` fields. Measured with one kind of `n` `UInt32`
  fields: 25 and 50 fields build, and 100 fields exceed the default `maxHeartbeats` (200000).
  `maxHeartbeats` counts work, not time. A larger one buys a little; the growth stays quadratic.
  The fix is to state `index` as a prefix sum of the field widths, in declaration order, and to
  prove disjointness once from that. Then a schema's proofs grow linearly.
- **Kinds of one schema.** `slotWidth_cls` is `cases k <;> cases k'`, also quadratic. Each pair
  of kinds is a lighter goal than a pair of fields.
- **Words of one object.** `classOf` searches up to class 30, `49152` words wide, and
  `slotWidth_lt` asks for less than `2^16`. A wider kind gets a slot its fields do not fit.
- **`Char`** has no codec yet: it needs a proof about valid code points.
- **A kind with no field at all.** The grammar asks for at least one field per kind,
  `many1Indent(slotField)`, so a kind with none is a parse error. One own field is enough: the
  kind's field type is then an inductive with no constructors, its `new` takes the store alone and
  states the generic `alloc` with an initializer on that type, and the own field takes word `0` of
  a one-word slot. `Test/OwnOnly.lean` runs everything generated for such a kind.

</details>

**What happens at run time.**

| what | the limit | past it |
|---|---|---|
| uses of one slot | `maxGen = 2^19 - 1` | the slot is [retired](#the-free-list-and-retired-slots) |
| slots of one class | none in the logic | past about `2^43` slots, headers take the bignum path |
| field values | none in the logic | a word at or above `2^63` takes the bignum path |
| memory | the machine's | as for any Lean `Array` |

**The bignum path** is a word at or above `2^63`, a Lean big number: correct, slower
([values](../design.md#values-a-word-or-a-big-number)). A header gets there at a link of about
`2^43` (`64 TiB` of headers), a handle at a slot of about `2^44`. Memory runs out first, so in
practice only a field value gets there.

**What is lost besides.**

- **A retired slot keeps its memory**, and its words are never reused.
- **Objects are fixed size.** A variable-length part, such as an operand array or a string, needs
  a separate allocation, and the store does not provide one.
- **An owning store has no `newBatch`** ([README](README.md#many-objects-in-one-call)).
- **Some generated functions have no law of their own**: which argument `push<Field>`,
  `newInto<Field>` and `newOwning<Field>` put in which field, and the walks along a list
  ([the laws of the generated constructors](#the-laws-of-the-generated-constructors)).
- **Ownership has costs of its own**: [what the rules cost](#what-the-rules-cost).
- **An address is a `Nat` in an allocation, in `getA`, in `childA` and in a push's read of the old
  head**: a tagged multiply and add with a small-integer check. The other accesses compute theirs
  in a machine word.

<details><summary>What the bignum path and a <code>Nat</code> address cost</summary>

`encbench` allocates a kind whose `UInt64` fields are at or above `2^63`. That takes 5.3 times the
instructions of the same allocations below `2^63`: the write allocates a big number, and reading
it back as a word unpacks it.

`get`, `get2`, `set`, `setA` and `modify` compute their addresses in a machine word under one
guard, with no law changed. An allocation stays on `Nat` because each write a new slot makes is
past the end of its array, where the word path falls back and boxes. `getA` stays because moving
it measured +5.9% on the whole process (metric not recorded). Commit `e7673d1` traces the cost to
the allocator and `lean_dec_ref_cold`, which took 3.4 and 12 million more instructions in a ring
at n = 2·10⁵. Why `childA` and a push's read of the old head stay is in the last details of
[reading without a check](#reading-without-a-check-and-own_tactic).

</details>

## How `slot_schema` works

The sections above call `Shapes.circle.radius` and `Shapes.circle.new`, and a schema's eight
proofs, without saying where they come from. `slot_schema` writes them all from a list of fields:
the `Schema` instance with its [eight proofs](#what-a-schema-proves) (about 60 lines by hand in
`Test/Shapes.lean`), the store, and a named function and laws per field.

Lean reads a file in two steps. The **parser** turns the text into a **syntax tree**: which words
go together, with no types yet. The **elaborator** turns each command's tree into definitions,
checking types and proofs. `slot_schema` hooks into both (`FlatStore/Schema/Syntax.lean`):

![text parses to a tree; elab_rules builds commands; Lean checks each](img/macro-flow.svg)

- **Three `syntax` rules** teach the parser the new command: a schema is kinds, a kind is fields,
  a field is `name : type`.
- **`elab_rules : command`** reads the tree and builds ordinary commands. Each is Lean code with
  holes, `` `(command| def $name … := …) ``, and `elabCommand` checks it as if you had typed it.
  The macro writes no compiled code and no proof terms: it writes Lean, and Lean checks it.

### What it builds

For `Shapes`, as `#print` and `#check` show it, written as if inside `namespace Shapes`, with
`MemMap.` and `Shapes.` left off and each proof as `by …`. A comment `laws, s1` points at the row
of [the laws figure](#laws) that shows the law at work.

```lean
-- 1. the kinds and the fields
inductive Kind | circle | square
inductive CircleField | radius
inductive SquareField | side

-- 2. the layout: each field's type and first word
abbrev Field : Kind → Type
  | .circle => CircleField
  | .square => SquareField
abbrev Ty : {k : Kind} → Field k → Type
  | .circle, .radius => UInt64
  | .square, .side   => UInt64
abbrev index : {k : Kind} → Field k → Nat
  | .circle, .radius => 0        -- the macro asked Lean: UInt64's codec is 1 word
  | .square, .side   => 0

instance : Schema Kind where
  Field := Field
  Ty := Ty
  index := index
  kindIdx   | .circle => 0 | .square => 1
  cls       | .circle => 0 | .square => 0    -- both 1 word wide: one table
  slotWidth | .circle => 1 | .square => 1
  codec {k} f := by cases k <;> cases f <;> exact inferInstance
  fields    | .circle => [.radius] | .square => [.side]
  kindIdx_lt := by …     kindIdx_inj := by …    slotWidth_lt := by …   slotWidth_cls := by …
  index_fit := by …      index_inj := by …      index_disj := by …     mem_fields := by …

-- 3. the store and its handles
abbrev Store := MemMap Kind
abbrev CirclePtr := Ptr Kind.circle
abbrev CirclePtr? := Ptr? Kind.circle

-- 4. per kind (circle shown): an operation of MemMap at a fixed kind and field
def circle.radius (s : Store) (p : CirclePtr) : UInt64 := get s p .radius
def circle.setRadius (s : Store) (p : CirclePtr) (v : UInt64) : Store := set s p .radius v
def circle.alive (s : Store) (p : CirclePtr) : Bool := alive s p
def circle.free (s : Store) (p : CirclePtr) : Store := free s p
def circle.new (s : Store) (radius : UInt64) : Alloced CirclePtr Store :=
  allocW s .circle (fun m base => writeField m (base + 0) .radius radius) (by …)
-- and get2, modifyRadius, radiusU, setRadiusU, newBatch

-- 5. per kind: MemMap's laws, restated for it
theorem circle.radius_set_self (s : Store) (p : CirclePtr) (v : UInt64) :    -- laws, s1
    circle.alive s p = true → circle.radius (circle.setRadius s p v) p = v := by …
theorem circle.radius_dead (s : Store) (p : CirclePtr) :                     -- laws, s1
    circle.alive s p = false → circle.radius s p = Schema.dflt CircleField.radius := by …
theorem circle.free_dead (s : Store) (p : CirclePtr) :                       -- laws, s3
    circle.alive (circle.free s p) p = false := by …
theorem circle.alive_set_square_side (s : Store) (p : CirclePtr) (q : SquarePtr) (v : UInt64) :
    circle.alive (square.setSide s q v) p = circle.alive s p := by …
theorem circle.alive_alloc_square (s : Store) (p : CirclePtr)
    (init : (f : SquareField) → Ty f) :
    circle.alive (alloc s .square init).store p = circle.alive s p := by …
-- and setRadius_dead, get2_eq, modifyRadius_eq, radiusU_eq, setRadiusU_eq, alive_set_circle_radius,
-- alive_allocW_square

-- 6. last: the laws of the constructors (the figures under alloc)
theorem circle.new.eq_alloc (s : Store) (radius : UInt64) :
    circle.new s radius = alloc s .circle (fun f => match f with | .radius => radius) := by …
-- and newBatch.eq_allocSeq
```

Two steps here are more than filling in names:

- **Part 2 needs an answer from Lean.** In the tree, `UInt64` is only a word. How many words a
  field takes comes from its codec, an instance Lean finds only once the word is elaborated as a
  type. So the macro elaborates each field type after part 1, and lays out `index`, `cls` and
  `slotWidth` from the answers.
- **Part 6 checks part 4's `new`.** A well-typed `new` can still put a value in the wrong field.
  `new.eq_alloc` is stated from the schema alone, so it catches that ([alloc](#alloc) shows how).

**What runs.** A read is the operation itself, as part 4 shows, so its laws are `MemMap`'s:
`circle.radius_set_self` is `MemMap.get_set_self` at `.radius`. A constructor is not the operation
itself: `new` hands `allocW` its writes as a straight line, where `alloc` walks the field list
through closures. In both, the kind and the field are literals, so the class, the width, the
index and the codec reduce at compile time. In the figure, `tabs[0]` is the store's table of class 0
([what a `Store` is](#how-objects-are-laid-out)):

![a read is tabs[0], hdr[1], fld[1]; new writes hdr[2] and fld[2]](img/read-and-new.svg)

<details><summary>What the compiled code is, and which kinds push their fields</summary>

An access compiles to one borrowed array get, a bounds compare, two projections and a load, with
no match, no dictionary call and no reference counting on the table. The macro emits no
`@[implemented_by]` and no `unsafeCast`, and a schema written by hand gets the same store.

A kind with two or more one-word data fields hands `allocW` `Mem.writeBatch` instead of the
straight line alone. It pushes the fields when the slot starts at the end of the array, and runs
the straight line otherwise ([a batch of pushes](../design.md#a-batch-of-pushes-memwritebatch)).
Own fields are in neither line: an owning store empties them with a line of its own.

</details>

The other functions it emits per kind and field (`get2`, `modify<Field>`, the `U` forms,
`newBatch`, the walks and the laws that carry a liveness proof), and how each is used, are in the
[README](README.md#one-liveness-test-for-several-accesses).

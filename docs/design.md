# FlatStore design

FlatStore is a Lean library of mutable data structures whose contents live in flat arrays of
64-bit words. This file is about the part every structure shares: the memory those arrays make,
why it needs no trust beyond Lean, and what it costs. Each section answers one question, with a
figure where one helps, and ends with what is still missing.

## What FlatStore is for

User code is pure. It passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. Here a graph store from [the slot map's example](slotmap/README.md#example) gains
two nodes and an edge:

```lean
def threeSteps : Graph.Store :=
  let a := Graph.node.new Graph.Store.empty 1 .nil   -- a node with label 1, no edges
  let b := Graph.node.new a.store 2 .nil             -- a node with label 2
  let e := Graph.edge.new b.store a.ptr b.ptr .nil   -- an edge a → b
  e.store
```

Each step returns a new store value: `a.store`, then `b.store`, then `e.store`. At run time they
are not copies. The code holds the only reference to each store, so each step writes into the
same arrays, in place:

![Four store values in the code are one set of arrays at run time](img/store-flow.svg)

*Top: the four store values the code names. Middle: the one set of arrays they are at run time.
Bottom: an old store kept alive makes the next write copy the arrays first.*

The bottom row is what the pure interface costs. Nothing in the types stops a program from keeping
`old`. The program stays correct and becomes slower. [Testing](#testing) says how `lincheck`
notices.

**There is one definition of each operation.** The slot map is written once, as ordinary Lean, over
a memory of unbounded naturals. Its laws are proved about that definition. The same definition is
what runs, because the memory underneath it is a growable array at run time. Nothing is written
twice, and nothing has to be shown to agree with anything.

**The map.** Each layer uses the one below it:

![The layers of FlatStore, and the document and source for each](img/design-map.svg)

The slot map is explained in [`slotmap/design.md`](slotmap/design.md). This file takes the bottom
two layers, in this order:

1. what a memory is, and why two different arrays can be one memory;
2. what a write does to the array, and what a value costs;
3. why nothing in it is trusted;
4. what that costs at run time, and a batch of pushes that wins some of it back.

Codecs, testing and the layout of the source follow.

## A memory: an address in, a value out

*On the map: `Mem`.*

The slot map needs a place to keep the words of its objects. It asks little of that place: every
address has a value, and a write changes one address. That is `Mem`, in
`FlatStore/MemPrim/Mem.lean`:

```lean
Mem.empty    : Mem
Mem.read     : Mem → Nat → Nat
Mem.write    : Mem → Nat → Nat → Mem
Mem.readU64  : Mem → Nat → UInt64
Mem.writeU64 : Mem → Nat → UInt64 → Mem
```

An address is a `Nat`, and so is a value. `readU64` and `writeU64` are `read` and `write` with the
value as a machine word. Two laws say everything a memory does:

```lean
Mem.read_empty : ∀ (i : Nat), Mem.empty.read i = 0
Mem.read_write : ∀ (m : Mem) (i v j : Nat),
  (m.write i v).read j = if j = i then v else m.read j
```

The empty memory reads `0` at every address. After a write, the address written reads the new
value, and every other address reads what it read before. So an address never written reads `0`.
`simp` computes reads with the two laws:

```lean
open FlatStore
example : ((Mem.empty.write 0 5).write 1 7).read 1 = 7 := by simp
example : ((Mem.empty.write 0 5).write 1 7).read 3 = 0 := by simp
```

Neither law mentions a size or a capacity. So the laws of what is built on a memory need no bound
either.

The same four exist with an address that is a machine word: `Mem.readAt`, `Mem.writeAt`,
`Mem.readAtU64` and `Mem.writeAtU64 : Mem → USize → …`. Each is proved equal to the `Nat` version
at `a.toNat`, so no law is stated twice. They let an address computed in a register stay in one.

**Still missing:** what a memory is at run time.

## One memory, many arrays

*On the map: `Mem` and the `Array Nat` under it.*

At run time a memory is an `Array Nat`: address `i` is element `i`, and a read past the end answers
`0`. Then different arrays read the same:

![#[5, 7], #[5, 7, 0] and #[5, 7, 0, 0] are one memory; #[5, 7, 1] is another](img/mem-same.svg)

*The first three arrays differ only in zeros stored at the end. Every address reads the same in
all three. The fourth reads `1` at address 2.*

FlatStore counts the first three as one memory. "The same memory" is defined by what each address
reads (`Mem.lean`):

```lean
-- Mem.lean, abridged
/-- Two arrays are the same memory when every address reads the same. -/
instance setoid : Setoid (Array Nat) where
  r a b := ∀ i, a.getD i 0 = b.getD i 0
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

def Mem : Type := Quotient Mem.setoid
```

`a.getD i 0` is element `i` of `a`, or `0` when `i` is past the end. `Quotient Mem.setoid` is the
type of arrays in which two arrays related by `setoid` are equal. So Lean proves the first two rows
of the figure equal:

```lean
example : (Quotient.mk _ #[5, 7] : Mem) = Quotient.mk _ #[5, 7, 0] :=
  Quotient.sound fun i => by
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => simp
```

`read` and `write` are defined on arrays and carried to `Mem` by `Quotient.lift`. `read` is
`Array.getD`, and `write` is `Mem.put`, [below](#writing-in-place-push-or-grow). `Quotient.lift`
takes a proof that arrays of one memory give the same answer, and each comes with one.

<details><summary>Why a quotient, and not the array itself?</summary>

Some equalities hold for memories and fail for arrays. Writing `0` past the end of an array makes
the array longer. The memory does not change, because that address read `0` already:

```lean
example : (Mem.put #[] 8 0).size = 9 := by decide                         -- the array grew
example : Mem.empty.write 8 0 = Mem.empty := Mem.write_eq_self _ (by simp)  -- the memory did not
```

`Mem.write_eq_self` is one equality of this kind. `Mem.write_write_self` (writing an address twice
is writing it once, with the second value) and `Mem.write_comm` (writes at two addresses commute)
are two more. With them, a run of writes to a store can be sorted and collapsed: the words two
operations both write are written once. Each is proved by `Mem.ext`: two memories that read alike
at every address are equal.

</details>

> **You might ask:** can a program ask a memory for its size? No. A function out of `Mem` must
> come with a proof that it gives one answer for all arrays of one memory. Such a function cannot
> depend on how long the array is or on what its unwritten tail holds. The size is not such a
> function:
>
> ```lean
> example : ¬ ∀ a b : Array Nat, a ≈ b → a.size = b.size := by
>   intro h
>   have := h #[] #[0] (fun i => by match i with | 0 => rfl | _ + 1 => simp)
>   simp at this
> ```
>
> So no program can tell two equal memories apart, and there is nothing to seal.

**Still missing:** what a write does to the array.

## Writing: in place, push, or grow

*On the map: the `Array Nat` under `Mem`.*

`Mem.write` is `Mem.put` on the array. `put` tests the address against the array's size, in this
order:

```lean
@[inline] def put (a : Array Nat) (i v : Nat) : Array Nat :=
  if i = a.size then a.push v
  else if h : i < a.size then a.set i v h else putGap a i v
```

On an array of size 6 the three cases look like this:

![On an array of size 6: set word 5, push word 6, grow to word 8](img/mem-write.svg)

* Word 5 is inside the array. `Array.set` overwrites it in place.
* Word 6 is the size. `Array.push` appends it, and the size becomes 7.
* Word 8 is past the end. `putGap` fills words 6 and 7 with zeros, then sets word 8. The size
  becomes 9.

A write at or past the end takes the **growth path**: the array grows. Every word of a fresh slot
is written this way, so the growth path is hot. That is why `put` tests `i = a.size` first.

"In place" has a condition. `Array.set` and `Array.push` change the array in place only when it
has one reference. A shared array is copied first: the bottom row of the figure in
[What FlatStore is for](#what-flatstore-is-for).
`Array.push` grows the capacity by doubling, so a run of writes at consecutive new addresses is
amortised constant time. `Mem.emptyWithCapacity c` starts with room for `c` words, and
`Store.withCapacity` uses it. It *is* `Mem.empty` (`Mem.emptyWithCapacity_eq_empty` holds by
`rfl`), so it changes the run time and no law.

**Still missing:** what one word of the array holds.

## Values: a word or a big number

*On the map: the `Array Nat` under `Mem`.*

A value is a `Nat`, with no upper bound. Lean stores a small `Nat` inside the array element and a
large one on the heap:

![Below 2^63 a word is in the array; 2^63 is a big number on the heap](img/mem-values.svg)

* A `Nat` below `2^63` is a **tagged scalar**: it sits in the element itself, eight bytes, and
  writing or reading it allocates nothing.
* A `Nat` at or above `2^63` is a Lean **big number**. It is allocated on the heap, and the element
  points to it. This is the **bignum path**.

What is won: no value is out of range, and no write aborts. What is lost: `writeU64` of a word at
or above `2^63` costs an allocation instead of being a word. `encbench` makes 2·10⁶ allocations of
a kind with two `UInt64` fields. With the fields at `2^63 + i` it takes 5.3 times the instructions
it takes with them at `i`, below `2^63`. That is the price of having no limit rather than an abort.

In practice a field's own value is what reaches the bignum path. A header word and an address stay
below `2^63`. A pointer stays below it until one size class has about `2^44` slots
([Limits](slotmap/design.md#limits)).

An address has no bound but the memory of the machine. A write far past the end grows the array
with zeros, and exhausts memory the way `Array.replicate` with a huge size does. A read past the end
answers `0` whatever the address, because `Array.getD` takes a `Nat`. `Test/Wrap.lean` checks that
an address too large for a machine word (`2^61`, `2^64`) reads `0`, both in the logic and in the
compiled program.

**Still missing:** why all of this can be believed without trusting FlatStore.

## What is trusted

**Nothing beyond Lean itself.** At run time a `Quotient` is its representative. So a memory is the
array itself, the compiled `read` is `Array.getD`, and the compiled `write` is `Mem.put`. Those are
the definitions the laws are proved about. There is no second implementation to trust: no
`unsafeCast`, no `@[implemented_by]`, no `@[extern]` and no C anywhere in the library.

What is trusted is what any Lean program trusts: the kernel, the compiler and the runtime. The laws
depend on Lean's three axioms and on nothing else:

```lean
#print axioms Mem.read_write
-- 'FlatStore.Mem.read_write' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Still missing:** what doing it this way costs at run time.

## What the quotient costs

**A read** of an address inside the array is `Array.getD`: a bounds check and a load.

**A write** is `put`'s tests, then a store or a push. The array is not unboxed: a value is a
tagged word, and replacing one is a test of the old value for a reference count, which is nothing
for a scalar.

**Inlining the reads does not pay.** Making `read` and `readU64` `@[inline]` saves 0.4% of the
instructions of `gen` (3.393e9 against 3.407e9). It costs 0.9% on `own-gen` (5.039e9 against
4.992e9), and emits 3.3% more C. The bounds check inside `Array.getD` lands at every call site
instead of once: the 126 calls to `Mem.read` and `Mem.readU64` in `Bench/Workload.c` go away, and
its count of array bounds checks rises by the same 126, from 148 to 274.

An inlined read also changes which reference the caller holds across a write. That can turn the
`own` variant's bump into a copy of the array on every write, which makes it quadratic in `n`.
`lincheck` is the test that notices. At this layout the inlined read keeps every ratio near 2: the
`own` variant's is 1.77 at n = 10⁵ and 2.12 at n = 4·10⁵.

So `put`, `write` and `writeU64` are inlined, and `read` and `readU64` are not. All four at a word
address are inlined: `writeAt`, `writeAtU64`, `readAt` and `readAtU64`. The measurement that made
the last two inline is in commit 5693100.

**Testing for an append first pays.** The ring initializes eleven words per node in the plain
store. The node has a header and two fields, and each of its two edges has a header and three
fields. After the initial gap for slot zero in each field array, these writes append. Testing
`i = size` first saves the bounds test and the call to `putGrow` on each append. At n = 10⁶ this
saves 96 million user instructions on `b-gen` and 114 million on `b-own-gen`, relative to 9f16f40.
Reusing a slot costs an extra equality test on a `Nat` write. Word-addressed updates through
`putAt`, including the two updates to the node's list head, still check the bounds first and go
straight to `uset`.

**Still missing:** a new object writes several fields in a row, and each write tests its address
again.

## A batch of pushes: `Mem.writeBatch`

*On the map: `Mem`, as the generated constructors use it.*

A new edge writes `src`, `dst` and `next`, one word each, at three consecutive addresses. When the
first address is the end of the array, all three are pushes, and only the first needs the test:

![Mem.writeBatch on an edge at base 6: one test and three pushes](img/write-batch.svg)

*Top: the edge starts at word 6 and the field array has size 6. One test, then three pushes; each
push makes the size the next field's address. Middle: any other start, for example a reused slot,
goes to the ordinary writer, which tests each address. Bottom: why the proof needs care.*

For a kind with at least two data fields, each one word wide, `slot_schema` generates this batch of
pushes for **one** object. (This is not `newBatch`, which makes **many** objects of a kind in one
call and is in [`slotmap/design.md`](slotmap/design.md#writing-a-schema). Each object `newBatch`
makes is written by this same batch.) Each push still checks capacity. A multiword field keeps the
whole kind on the ordinary writer. Own fields are initialized separately.

`Mem.writeBatch` takes the pushes, the ordinary writer `wr`, and a proof `h` that they agree:

```lean
Mem.writeBatch : Mem → Nat →
  (push : Array Nat → Array Nat) → (wr : Mem → Nat → Mem) →
  (∀ (a : Array Nat), Quotient.mk Mem.setoid (push a) = wr (Quotient.mk Mem.setoid a) a.size) →
  Mem
```

The test `base = a.size` looks at the array, not at the memory. Two arrays of one memory can have
different sizes, so they can take different branches: the bottom of the figure. `h` says the
pushes agree with `wr` at the end of *every* array, so both branches give the same memory. The
generated proof of `h` uses `pushField_eq` and `size_pushField`. With `h`, `writeBatch_eq` holds
for every memory, shared ones included:

```lean
Mem.writeBatch_eq : ∀ (m : Mem) (base : Nat) (push : Array Nat → Array Nat)
  (wr : Mem → Nat → Mem)
  (h : ∀ (a : Array Nat), Quotient.mk Mem.setoid (push a) = wr (Quotient.mk Mem.setoid a) a.size),
  m.writeBatch base push wr h = wr m base
```

So every law about a constructor is a law about `wr`. The pushes change the speed and nothing
else.

**Still missing:** a field holds a typed value, a `UInt32` or a `Ptr node`, and a memory holds
`Nat`s. [Codecs](#codecs) say how one becomes the other.

## Codecs

A field takes a fixed number of words, fixed where the schema is written. `Codec α n` says how an
`α` fits in `n` words and proves the round trip, which makes it lossless: a type with more values
than `n` words hold has no codec, so a field of such a type is rejected where it is declared, with
a message that names the type. The library has codecs for `UInt8/16/32/64` and `Bool`, each one
word, and its own for `Ptr k` and `Ptr? k`, a pointer that may be absent. `n` belongs to the
instance, so `get` and `set` of a field touch exactly its `n` words and a one-word field is one
load or one store.

A schema asks for a `FieldCodec`, which carries both the `Nat` words the store holds and the
`UInt64` words a scalar field is read as, and the proof that they agree below `2^64`. Its
constructor is private: the instances are the one derived from a user's `Codec` and the library's
own for pointer types, whose single `Nat` word is unbounded because a pointer is. So a user cannot
declare an encoding that round-trips in the logic while a word truncates it.

## Testing

The models the tests compare against live under `Test/`, because that is all they are for:
`Test/Model.lean` and `Test/OwnModel.lean` are the slot map and the ownership layer written again,
independently, over `Nat`-indexed hash maps. Nothing in the library imports them.

`scripts/check-reuse.sh` is not a test of correctness but of a compiler behaviour: it counts the
instructions of the ring benchmark and fails if a write has stopped reusing the table's cell (see
`clearTab` in `MemPrim/Store.lean` and the entry in `TODO.md`). Nothing else notices.

| test | what it compares |
|---|---|
| `difftest` | a sequence of allocations, writes, reads and frees on `MemMap` and on the model |
| `owndiff` | the same for the ownership operations |
| `ownfuzz` | the ownership operations on arbitrary pointers: an object owning itself, a cycle of owners, freeing an owned object, taking from an empty field |
| `shapetest` | kinds of different sizes, with fields of one, two and four words |
| `gendiff`, `owngendiff` | the stores `slot_schema` generates, against the models |
| `owngendiff`, double push | `push2<Field>` on a live node, against the model's push run twice |
| `lincheck` | the ring workload at `n` and `2n`, written by hand and through `StateM`: a silent copy of a memory would show as `n^2` |

Beside the differential tests, the constructors' generated laws (`new.eq_alloc`,
`newBatch.eq_allocSeq`, `push2<Field>.eq_push_twice`) are checked when the tests are compiled.
Each test states a law again with its right side written out by hand: the initializer field by
field, or the two single pushes. `#print axioms` pins each law to `propext`, `Classical.choice`
and `Quot.sound`. The files are in the layout below.

The store and the models pack a pointer differently — the models have no 19-bit generation — so
each side keeps its own pointers, and the tests hash what a pointer *leads to* (whether a field is
empty, the label of the object a pointer names) rather than its value.

`LEAN_ABORT_ON_NONLINEAR=1` has no effect on these arrays: it aborts on a copy of an array the
runtime marked linear, and only the old C memory marked its arrays. A silent copy now shows only as
`lincheck` going quadratic.

A branch between taking a store's record apart and writing it holds a second reference to the
memories, and then every write copies them; that is the shape the check is there to catch, and why
the liveness test sits in `alive` rather than at each use of a word.

**Linearity is checked at run time, not in the types.** A record that holds a store must be
destructured before a write, or it keeps a second reference to the memory and every write copies
it. The store's own operations are written that way, and `lincheck` is what checks the shape: it
runs the ring workload at `n` and `2n` and fails if any variant's time grows threefold.

## Layout

```
FlatStore/Codec.lean          Codec and the instances for the scalar types
FlatStore/Schema/Class.lean   Schema, OwnSchema, Ptr and Ptr?
FlatStore/Tactic.lean         own_tactic and the own_facts set it proves a condition with
FlatStore/Schema/Macro.lean   a field's width, and how a slot is laid out
FlatStore/Schema/Syntax.lean  the slot_schema command: the schema, the store, the accessors
FlatStore/MemPrim/Mem.lean    the memory: its primitives and their laws
FlatStore/MemPrim/Bits.lean   the header word and how a pointer is packed
FlatStore/MemPrim/Store.lean  the slot map: every operation, written once
FlatStore/MemPrim/Spec.lean   its invariant, its laws, and MemMap
FlatStore/MemPrim/Own.lean    ownership: the operations, the invariant, and OwnMap
FlatStore/MemPrim/OwnPush2.lean  two pushes in one pass (pushOwn2CW) and its proof
FlatStore/Schema/Walk.lean    the loops the generated walkNext, foldNext and walkNextM are made of
FlatStore/StoreOpt.lean       @[store_opt]: a definition's body rewritten by proved rules
Test/Model.lean               the slot map written again, independently: what difftest compares to
Test/OwnModel.lean            the same for ownership
Test/Macro.lean               the graph schema written with slot_schema, plain and owning
Test/MacroErrors.lean         every schema slot_schema refuses, and the message it gives
Test/Graph.lean               the same schema written by hand, a client proof, and the workload
Test/OwnGraph.lean            the same graph with the edge list owned, and a pass that deletes an edge
Test/DiffTest.lean            the differential test
Test/OwnDiff.lean             the differential test for the ownership operations
Test/OwnFuzz.lean             the ownership operations on arbitrary pointers
Test/Seq.lean                 the operation sequences difftest runs
Test/OwnSeq.lean              the operation sequences owndiff runs
Test/Stack.lean               the README's ownership examples, compiled
Test/Shapes.lean              kinds of different sizes, with one-, two- and four-word fields
Test/GenDiff.lean             the generated store against the model
Test/OwnGenDiff.lean          the generated owning store against the ownership model
Test/Wrap.lean                that an address too large for a word reads 0, not another word
Test/NewEqAlloc.lean          new.eq_alloc against a hand-written initializer; NewEqMatrix.lean
                              the same on other field shapes
Test/OwnNewEqAlloc.lean       new.eq_alloc in an owning store; OwnNewClient.lean a client of it
Test/BatchEqAllocSeq.lean     newBatch.eq_allocSeq against a hand-written initializer
Test/Push2Laws.lean           push2<Field>.eq_push_twice on several schemas, and its axioms
Test/Push2Relations.lean      push2<Field> against two push<Field> calls, by what reads back
Test/Push2NameAdversarial.lean  field names chosen to collide with push2 and its law
Test/ClassZeroOne.lean        a schema with a one-word kind and a two-word kind
Bench/Workload.lean           the workloads on the store, on Std.HashMap and on the model
Bench/MonadRing.lean          the same ring with the store threaded by StateM: lincheck's monad variant
Bench/Hand.lean               a hand-written baseline: the same workloads on two `Array Nat`s with no checks, no reuse and no proofs
Bench/Bench.lean              the driver: one variant per process, timed per phase
Bench/Linear.lean             lincheck: the ring at n and 2n, which a silent copy would make quadratic
Bench/Wide.lean               widebench: a one-word kind and a sixteen-word kind, time and peak memory
Bench/EncBench.lean           encbench: what a UInt64 field costs once its value reaches 2^63
```

`Store.lean` is the whole slot map. `Spec.lean` and `Own.lean` are its proofs.

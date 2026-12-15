# The memory under FlatStore

FlatStore is a Lean library of mutable data structures whose contents live in flat arrays of
64-bit words. This file is about the layer they all share: `Mem`, a memory from addresses to
values. Code passes a `Mem` along as a value. In the logic it is a quotient of `Array Nat`. At run
time it is one `Array Nat`, and a write is a set, a push, or a grow with zeros. The slot map
above `Mem` is explained in [`slotmap/design.md`](slotmap/design.md).

![Mem, the slot map above it, and the Array Nat it is at run time](img/design-map.svg)

## A memory is a value

`FlatStore/MemPrim/Mem.lean` gives a memory five operations and two laws:

```lean
Mem.empty    : Mem
Mem.read     : Mem → Nat → Nat
Mem.write    : Mem → Nat → Nat → Mem
Mem.readU64  : Mem → Nat → UInt64
Mem.writeU64 : Mem → Nat → UInt64 → Mem

Mem.read_empty : ∀ (i : Nat), Mem.empty.read i = 0
Mem.read_write : ∀ (m : Mem) (i v j : Nat),
  (m.write i v).read j = if j = i then v else m.read j
```

An address is a `Nat`, and so is a value. An address never written reads `0`, and `simp` computes
reads with the two laws. Neither law mentions a size, so what is built on a memory needs no bound.
`readAt`, `writeAt`, `readAtU64` and `writeAtU64` take the address as a `USize`, so it can stay in
a register. Each is proved equal to the `Nat` version at `a.toNat`.

Code on top of `Mem` is pure, the way code on `Std.HashMap` is. At run time the memories it names
are one array, changed in place:

![Three memory values in the code are one array at run time](img/mem-flow.svg)

What is won: each operation of a structure is written once, as ordinary Lean. Its laws are proved
about that definition, and the same definition is what runs. What is lost is the bottom row:
nothing in the types stops a program from keeping `old`. The program stays correct and becomes
slower. [Testing](#testing) says how `lincheck` notices.

## One memory, many arrays

Address `i` is element `i` of the array, and a read past the end answers `0`. So arrays that differ
only in zeros at the end read the same at every address:

![#[5, 7], #[5, 7, 0] and #[5, 7, 0, 0] are one memory; #[5, 7, 1] is another](img/mem-same.svg)

`Mem` counts them as one memory:

```lean
-- Mem.lean, abridged
instance setoid : Setoid (Array Nat) where
  r a b := ∀ i, a.getD i 0 = b.getD i 0
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

def Mem : Type := Quotient Mem.setoid
```

`a.getD i 0` is element `i` of `a`, or `0` past the end. `read` is `Array.getD` and `write` is
`Mem.put`, both on arrays. `Quotient.lift` carries each to `Mem`, given a proof that arrays of one
memory give the same answer.

<details><summary>Why a quotient, and not the array itself?</summary>

Some equalities hold for memories and fail for arrays. Writing `0` at address 8 of `#[]` gives
an array of size 9, yet `Mem.empty.write 8 0 = Mem.empty` (`Mem.write_eq_self`): that address read
`0` already. `Mem.write_write_self` (a second write to an address replaces the first) and
`Mem.write_comm` (writes at two addresses commute) are two more. With them a run of writes can be
sorted and collapsed, so a word two operations both write is written once. Each is proved by
`Mem.ext`: memories that read alike at every address are equal.

The quotient also hides the size. A function out of `Mem` must give one answer for all arrays of
one memory, and the size does not: `#[]` and `#[0]` are one memory with sizes 0 and 1. So no
program can tell two equal memories apart, and there is nothing to seal.

</details>

## A write: set, push, or grow

`Mem.write` is `Mem.put` on the array. `put` tests the address against the size in this order:

```lean
@[inline] def put (a : Array Nat) (i v : Nat) : Array Nat :=
  if i = a.size then a.push v
  else if h : i < a.size then a.set i v h else putGap a i v
```

![On an array of size 6: set word 5, push word 6, grow to word 8](img/mem-write.svg)

A write at or past the end takes the **growth path**. Every new word a structure allocates goes
this way, so `put` tests `i = a.size` first. `Array.push` doubles the capacity, so writes at
consecutive new addresses take amortised constant time. `Mem.emptyWithCapacity c` starts with room
for `c` words; it is `Mem.empty` by `rfl`, so it changes the run time and no law.

## Values: a word or a big number

A value is a `Nat`, with no upper bound:

![Below 2^63 a word is in the array; 2^63 is a big number on the heap](img/mem-values.svg)

Below `2^63` a `Nat` is a **tagged scalar** in the array element, and reading or writing it
allocates nothing. At or above `2^63` it is a Lean **big number** on the heap: the **bignum path**.
What is won: no value is out of range, and no write aborts. What is lost: `encbench` makes 2·10⁶
allocations of a kind with two `UInt64` fields. With the fields at `2^63 + i` it takes 5.3 times
the instructions it takes with them at `i`.

<details><summary>What reaches the bignum path, and how large an address can be</summary>

In the slot map, field values reach the bignum path. Headers and pointers stay below `2^63` while
slot numbers stay below a bound ([Limits](slotmap/design.md#limits)): about `2^43` for a dead
header `g + l * 2^20` (`l` the next free slot), about `2^44` for a pointer `slot * 2^19 + gen`.

An address is bounded only by the memory of the machine. A write far past the end grows the array
with zeros, and exhausts memory the way `Array.replicate` with a huge size does. A read past the
end answers `0` whatever the address, because `Array.getD` takes a `Nat`. `Test/Wrap.lean` checks
this at `2^61` and `2^64`, both in the logic and in the compiled program.

</details>

## What is trusted

Nothing beyond Lean itself: its kernel, compiler and runtime. At run time a `Quotient` is its
representative, so the compiled `read` and `write` are `Array.getD` and `Mem.put`, the definitions
the laws are about. The library has no `unsafeCast`, `@[implemented_by]`, `@[extern]` or C. The
laws depend on Lean's three axioms only:

```lean
#print axioms Mem.read_write
-- 'FlatStore.Mem.read_write' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What the quotient costs

A read inside the array is `Array.getD`: a bounds check and a load. A write is `put`'s tests, then
a store or a push. The array is boxed, so replacing a value tests the old one for a reference
count; for a scalar that test finds nothing to release. Two choices were measured: `read` and
`readU64` are not inlined, and `put` tests for an append first. The second costs an extra
equality test on a `Nat` write inside the array, such as one to a reused slot.

<details><summary>The measurements</summary>

They run the ring of [`slotmap/benchmarks.md`](slotmap/benchmarks.md): nodes with two edges each,
in a plain variant `gen` and a variant with own fields `own-gen`.

**Inlining the reads does not pay.** Making `read` and `readU64` `@[inline]` saves 0.4% of the
instructions of `gen` (3.393e9 against 3.407e9). It costs 0.9% on `own-gen` (5.039e9 against
4.992e9), and emits 3.3% more C. The 126 calls to `Mem.read` and `Mem.readU64` in
`Bench/Workload.c` go away, and its array bounds checks rise by the same 126, from 148 to 274.
An inlined read can also change which reference the caller holds across a write, and turn the
`own` variant's bump into a copy of the array per write, quadratic in `n`; `lincheck` notices.
At this layout the inlined read keeps every ratio near 2: the `own` variant's is 1.77 at n = 10⁵
and 2.12 at n = 4·10⁵.

So `put`, `write` and `writeU64` are inlined, and `read` and `readU64` are not. All four at a word
address are inlined; the measurement that made `readAt` and `readAtU64` inline is in commit
5693100.

**Testing for an append first pays.** The plain ring writes eleven fresh words per node: a header
and two fields for the node, and a header and three fields for each edge. After one gap at the
start of each array, they all append, and each skips the bounds test and the call to `putGrow`.
At n = 10⁶ this saves 96 million user instructions on `b-gen` and 114 million on `b-own-gen`,
relative to 9f16f40. Word-addressed updates through `putAt`, such as the ring's two updates to a
node's list head, still test the bounds first and go straight to `uset`.

</details>

## A batch of pushes: `Mem.writeBatch`

A run of writes at consecutive new addresses tests each address. When the run starts at the end of
the array, every write in it is a push, and only the first needs the test:

![Mem.writeBatch of three words at base 6: one test and three pushes](img/write-batch.svg)

```lean
Mem.writeBatch_eq : ∀ (m : Mem) (base : Nat) (push : Array Nat → Array Nat)
  (wr : Mem → Nat → Mem)
  (h : ∀ (a : Array Nat), Quotient.mk Mem.setoid (push a) = wr (Quotient.mk Mem.setoid a) a.size),
  m.writeBatch base push wr h = wr m base
```

`wr` is the ordinary writer. The test `base = a.size` looks at the array, and two arrays of one
memory can have different sizes (bottom of the figure). So `writeBatch` takes `h`: the pushes
agree with `wr` at the end of *every* array. Then `writeBatch_eq` holds for every memory, shared
ones included. Every law about a user of `writeBatch` is a law about `wr`; the pushes change only
the speed. Each push still checks capacity.

The slot map uses `writeBatch` in the constructor of a kind with at least two one-word data
fields, and so in each object `newBatch` makes
([`slotmap/design.md`](slotmap/design.md#writing-a-schema) says which kinds). Its proof of `h`
uses `pushField_eq` and `size_pushField`.

A field holds a typed value, such as a `UInt32` or a `Bool`, and a memory holds `Nat`s.
[Codecs](#codecs) say how one becomes the other.

## Codecs

A field holds a typed value, such as a `UInt32`, or a `Pair` of two `UInt64`s. Its codec fixes
how many words the value takes, `n`, and how the value becomes those words. `Codec α n` in
`FlatStore/Codec.lean` has three fields. `encW` gives the `n` words of an `α`. `decW` reads an
`α` back from `n` words. `decW_encW` proves `decW (encW a) = a`.

![A UInt32 to one word and back, a Pair to two words and back; Nat has no codec](img/codec-trip.svg)

The round trip makes a codec lossless. A type with more than `2^(64 n)` values has no codec of `n`
words, and `Nat` has no codec of any width. `slot_schema` rejects a field whose type has no codec,
and its message names the field and the type. What is lost: a string or a list has no codec
either. The message suggests storing such a value as objects with pointer fields, or in a table
beside the store.

The library has codecs of one word for `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`. A user
writes any other, such as this one of two words:

```lean
-- Test/Shapes.lean, abridged
structure Pair where
  lo : UInt64
  hi : UInt64

instance : Codec Pair 2 where
  encW p i := if i.val = 0 then p.lo else p.hi
  decW ws := ⟨ws 0, ws 1⟩
  decW_encW p := by cases p; rfl
```

`n` is part of the instance, so the width is a literal where the schema is written. A field of one
word is written with one `writeU64` and read with one `readU64`, with no loop.

A schema does not ask for a `Codec`. It asks for a `FieldCodec`, in `FlatStore/Schema/Class.lean`.
A `FieldCodec` sees a field's words two ways. `encN` and `decN` see them as `Nat`s, the words the
memory holds. `encW` and `decW` see them as `UInt64`s, the words the code reads and writes. A
third field, `wide`, says whether a `Nat` word can reach `2^64`:

![A user's Codec and the pointer types pass the private FieldCodec.mk](img/field-codec.svg)

The constructor `FieldCodec.mk` is private, so every `FieldCodec` is made by the library. From a
user's `Codec` it makes one with `wide = false`, whose `Nat` words are the `UInt64` words. For
`Ptr k` and `Ptr? k` it makes one with `wide = true`. A pointer's `raw` is a `Nat` with no bound,
so no `UInt64` holds every pointer, and the one word of a pointer field is that `Nat`. A user
supplies words and a round trip. The proofs that the two views agree are the library's.

<details><summary>Why a field that is not wide can be read as a machine word</summary>

`decN_mod` says that `decN` of a codec that is not `wide` looks only at each word mod `2^64`.
With `decW_eq`, this makes `decW` of the `readU64` words equal `decN` of the `read` words
(`readFU_eq` in `MemPrim/Store.lean`). It holds for every memory, with no bound on what the memory
holds. So the laws are about `Nat` words, and the compiled code reads `UInt64`s. For a write,
`encW_eq` says the `UInt64` word is the `Nat` word below `2^64`, and `encN_lt` says a codec that
is not `wide` stays below.

</details>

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

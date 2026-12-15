# FlatStore design

FlatStore is a Lean library of mutable data structures whose contents live in flat arrays of 64-bit words.
User code is pure: it passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.

**There is one definition of each operation.** The slot map is written once, as ordinary Lean, over
a memory of unbounded naturals; its laws are proved about that definition; and the same definition
is what runs, because the memory underneath it is a growable array at run time. Nothing is
written twice and nothing has to be shown to agree with anything.

This file is what every structure shares: the memory, what is trusted, codecs, testing and the
layout of the source. The slot map itself is [`slotmap/design.md`](slotmap/design.md).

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

and the same four at an address that is a machine word, each proved equal to the one above at
`a.toNat` (`Mem.readAt`, `Mem.writeAt`, `Mem.readAtU64`, `Mem.writeAtU64 : Mem → USize → …`).

```lean
empty.read i = 0
(m.write i v).read j = if j = i then v else m.read j
```

Trusted as for any Lean program: the kernel, the compiler, the runtime. The laws depend on
`propext`, `Classical.choice` and `Quot.sound` and on nothing else.

**Values and addresses.** A `Nat` below `2^63` is stored in the array as a tagged scalar, eight
bytes, with no allocation; one at or above it is a Lean big number, which is allocated. So no
value is out of range, and `writeU64` of a word at or above `2^63` costs an allocation instead of
being a word: `encbench`, 2·10⁶ allocations of a kind with two `UInt64` fields, takes 5.3× the
instructions with the field at `2^63` as below it, which is the price of the limit being gone
rather than an abort. A header word,
a pointer and every address stay below `2^63`, so nothing else pays it. An address is bounded by
the memory of the machine and by nothing else: a write far
past the end grows the array with zeros and exhausts memory the way `Array.mkArray` does, and a
read past the end answers `0` whatever the address, since `Array.getD` takes a `Nat`.
`Test/Wrap.lean` checks that an address too large for a machine word reads `0`.

**Why a program cannot tell two equal memories apart.** `Mem` is a `Quotient`, so a function out of
it must come with a proof that it respects the relation, and a function that respects "every
address reads the same" cannot depend on how long the array is or on what the unwritten tail
holds. There is nothing to seal.

**What the quotient costs.** `Array.getD` of an address inside the array is a bounds check and a
load. `Mem.put` tests for an append first. With `size = 6`, a write to word 6 pushes the
value, a write to word 5 overwrites it in place if the array is unique, and a write to word 8
calls `putGap` to grow the array with zeros before setting word 8. The array is not unboxed: a value
is a tagged word, and replacing one is a test of the old value for a reference count, which is
nothing for a scalar.

![a memory of size 6 and the three kinds of write](img/mem-write.svg)

*The three writes on an array of size 6. Word 5 is overwritten, word 6 is pushed, and word 8
first fills words 6 and 7 with zeros.*

Making `read` and `readU64` `@[inline]` does not pay. At this layout it saves 0.4% of the
instructions of `gen` (3.393e9 against 3.407e9), costs 0.9% on `own-gen` (5.039e9 against
4.992e9), and emits 3.3% more C, because the bounds check inside `Array.getD` lands at every call
site instead of once: the 126 calls to `Mem.read` and `Mem.readU64` in `Bench/Workload.c` go away
and its count of array bounds checks rises by the same 126, from 148 to 274. An inlined read also
changes which reference the caller holds across a write, which is what can turn the `own`
variant's bump into a copy of the array on every write and make it quadratic in `n`; `lincheck` is
the test that notices, and at this layout the inlined read keeps every ratio near 2 (the `own`
variant's is 1.77 at n = 10⁵ and 2.12 at n = 4·10⁵). `put`,
`write` and `writeU64` are inlined, `read` and `readU64` are not, and the four at a word address
follow them: `writeAt` and `writeAtU64` inlined, `readAt` and `readAtU64` not.

The ring initializes eleven words per node in the plain store. The node has a header and two
fields, and each of its two edges has a header and three fields. After the initial gap for slot
zero in each field array, these writes append. Testing `i = size` first saves the bounds test and
the call to `putGrow` on each append. At n = 10⁶ this saves 96 million user instructions on
`b-gen` and 114 million on `b-own-gen` relative to 9f16f40. Reusing a slot costs an extra equality
test on a `Nat` write. Word-addressed updates through `putAt`, including the two updates to the
node's list head, still check the bounds first and go straight to `uset`.

For a kind with at least two data fields, each one word wide, `slot_schema` also generates a
batch of pushes: the fields of **one** object, written by `Mem.writeBatch`. (This is not
`newBatch`, which makes **many** objects of a kind in one call and is in
[`slotmap/design.md`](slotmap/design.md#writing-a-schema); each object `newBatch` makes is written
by this same line.) For example, if an edge starts at word 6 and the field array has length 6,
pushing `src` makes its length 7, so `dst` and then `next` can follow without another address
check. Each push still checks capacity. If the initial length differs, the ordinary writer
handles both gaps and reused slots. A multiword field keeps the whole kind on that writer.
Own fields are initialized separately.

The length test is internal to `Mem.writeBatch`. Two arrays that differ only by trailing zeros
may take different branches. The generated proof uses `pushField_eq` and `size_pushField` to
show that the pushes agree with the ordinary writer at the end of every array. That is enough
to prove `writeBatch_eq` for every memory, including shared ones.

## The array under a memory

A memory is an `Array Nat`: word `i` is element `i`, and a `Nat` below `2^63` is stored in the
element itself as a tagged scalar, so a field is eight bytes and a read of it allocates nothing.
`Array.set` writes in place when the array has one reference, and `Array.push` grows it with
doubling capacity, so a run of writes at consecutive new addresses is amortised constant time.
There is no C and no `unsafe` in the library.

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

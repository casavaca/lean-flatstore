# The memory under FlatStore

FlatStore is a Lean library of mutable data structures whose contents live in flat arrays of
64-bit words. This file is about the layer they all share: `Mem`, a memory from addresses to
values. Code passes a `Mem` along as a value. In the logic it is a quotient of `ByteArray`. At run
time it is one `ByteArray`, and a write stores eight bytes in it. The slot map
above `Mem` is explained in [`slotmap/design.md`](slotmap/design.md).

![Mem, the slot map above it, and the ByteArray it is at run time](img/design-map.svg)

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

The word at address `i` is bytes `8i` to `8i + 7`, lowest first, and a read past the end answers
`0`. So arrays that differ
only in zeros at the end read the same at every address:

![#[5, 7], #[5, 7, 0] and #[5, 7, 0, 0] are one memory; #[5, 7, 1] is another](img/mem-same.svg)

`Mem` counts them as one memory:

```lean
-- Mem.lean, abridged
instance setoid : Setoid ByteArray where
  r a b := ∀ i, cell a i = cell b i
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

def Mem : Type := Quotient Bytes.setoid
```

`cell a i` is the word at address `i` of `a`, or `0` past the end. `Quotient.lift` carries each to `Mem`, given a proof that arrays of one
memory give the same answer.

<details><summary>Why a quotient, and not the array itself?</summary>

Some equalities hold for memories and fail for arrays. Writing `0` at address 8 of `#[]` gives
an array of nine words or more, yet `Mem.empty.write 8 0 = Mem.empty` (`Mem.write_eq_self`): that address read
`0` already. `Mem.write_write_self` (a second write to an address replaces the first) and
`Mem.write_comm` (writes at two addresses commute) are two more. With them a run of writes can be
sorted and collapsed, so a word two operations both write is written once. Each is proved by
`Mem.ext`: memories that read alike at every address are equal.

The quotient also hides the size. A function out of `Mem` must give one answer for all arrays of
one memory, and the size does not: `#[]` and `#[0]` are one memory with 0 words and 1. So no
program can tell two equal memories apart, and there is nothing to seal.

</details>

## A write: store or grow

A write inside the array is one test and one eight-byte store, `ByteArray.usetUInt64LE`; a read is
one test and one `ByteArray.ugetUInt64LE`. The test comes before the address is multiplied by 8, so
the product cannot wrap (`Bytes.of_fits`).

A write past the end takes the **growth path**: it appends zeros until the array is at least twice
as long, then stores. So writes at consecutive new addresses take amortised constant time.
`Mem.emptyWithCapacity c` starts as `c` zero words. It equals `Mem.empty`
(`emptyWithCapacity_eq_empty`), so it changes the run time and no law.

## A value that does not fit a word

A value is a `Nat`, with no upper bound, and a word holds 64 bits. The first write of a value of
`2^64` or more turns the whole memory into its **encoded form**: an `Array Nat` written out as
bytes, whose number is not a multiple of 8 (`FlatStore/MemPrim/Words.lean`). Every later access to
that memory decodes the array, so it is slow and correct. The quotient hides which form a memory is
in, so no law has a bound.

What is won: no value is out of range, and no write aborts. What is lost: every access also tests
that the size is a multiple of 8. A slot map does not reach the encoded form in practice. A codec's
words are `UInt64`, and headers and pointers stay below `2^64` up to about `2^44` slots
([Limits](slotmap/design.md#limits)). `Test/BigWord.lean` runs the compiled code across the switch.

An address is bounded only by the memory of the machine. A read past the end answers `0` whatever
the address. `Test/Wrap.lean` checks this at `2^61` and `2^64`, both in the logic and in the
compiled program.

## What is trusted

Nothing beyond Lean itself: its kernel, compiler and runtime. At run time a `Quotient` is its
representative, so the compiled `read` and `write` are the definitions the laws are about. The
runtime includes the C behind core's own `ByteArray` operations, such as `ugetUInt64LE`. The library
adds no `unsafeCast`, `@[implemented_by]`, `@[extern]` or C. The
laws depend on Lean's three axioms only:

```lean
#print axioms Mem.read_write
-- 'FlatStore.Mem.read_write' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What the quotient costs

Nothing at run time: a `Quotient` is its representative. What a memory of words costs against an
`Array Nat` is a conversion wherever a word is used as a `Nat`. The slot map avoids most of them:
it computes addresses and compares headers as machine words, and converts a pointer when it is read
out of a field and when it is passed in.

A memory holds `Nat`s. How a typed field, such as a `UInt32`, becomes words is the slot map's
business: [codecs](slotmap/design.md#codecs).

## Testing

The models the tests compare against live under `Test/`, because that is all they are for:
`Test/Model.lean` and `Test/OwnModel.lean` are the slot map and the ownership layer written again,
independently, over `Nat`-indexed hash maps. Nothing in the library imports them.

`scripts/check-reuse.sh` is not a test of correctness but of a cost: it counts the instructions of
the ring benchmark and fails if they rise past a ceiling, which is how a write or an allocation
that has started to allocate an object shows. A copy of a memory is `lincheck`'s to find.

| test | what it compares |
|---|---|
| `difftest` | a sequence of allocations, writes, reads and frees on `MemMap` and on the model |
| `owndiff` | the same for the ownership operations |
| `ownfuzz` | the ownership operations on arbitrary pointers: an object owning itself, a cycle of owners, freeing an owned object, taking from an empty field |
| `shapetest` | kinds of different sizes, with fields of one, two and four words |
| `gendiff`, `owngendiff` | the stores `slot_schema` generates, against the models |
| `lincheck` | the ring workload at `n` and `2n`, written by hand and through `StateM`: a silent copy of a memory would show as `n^2` |

Beside the differential tests, the constructors' generated laws (`new.eq_alloc`,
`newBatch.eq_allocSeq`) are checked when the tests are compiled. Each test states a law again with
its right side written out by hand: the initializer field by field. `#print axioms` pins each law
to `propext`, `Classical.choice` and `Quot.sound`. The files are in the layout below.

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
Test/ClassZeroOne.lean        a schema with a one-word kind and a two-word kind
Test/OwnOnly.lean             a kind whose fields are own fields alone: everything generated for it
Test/Heap.lean                the store's heap: malloc, mallocWrite, their laws, and that the slot map and the heap leave each other alone
Bench/Workload.lean           the workloads on the store, on Std.HashMap and on the model
Bench/MonadRing.lean          the same ring with the store threaded by StateM: lincheck's monad variant
Bench/Hand.lean               a hand-written baseline: the same workloads on two `Array Nat`s with no checks, no reuse and no proofs
Bench/Bench.lean              the driver: one variant per process, timed per phase
Bench/Linear.lean             lincheck: the ring at n and 2n, which a silent copy would make quadratic
Bench/Wide.lean               widebench: a one-word kind and a sixteen-word kind, time and peak memory
Bench/EncBench.lean           encbench: what a UInt64 field costs once its value reaches 2^63
```

`Store.lean` is the whole slot map. `Spec.lean` and `Own.lean` are its proofs.

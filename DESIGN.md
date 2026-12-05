# bytestore design

bytestore is a Lean library of mutable data structures whose contents live in flat byte arrays.
User code is pure: it passes a store value in and gets a new one back, the way it would use
`Std.HashMap`. The store is updated in place because user code holds the only reference to it.
Proofs about user code use laws that are stated on a mathematical model with no capacity limit.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads directly to the object's slot. Later structures (a hash table with user keys, a
B-tree) reuse the same memory and encoding layers.

## Layout

```
bytestore/
├── c/
│   ├── mem.c                  64-bit load and store on a ByteArray, and the capacity abort
│   └── verify/                CBMC harnesses for mem.c
├── Bytestore.lean
├── Bytestore/
│   ├── Mem.lean               word memory over ByteArray; the logical read64/write64
│   ├── Codec.lean             encoding field values as words
│   ├── Bits.lean              arithmetic lemmas
│   └── SlotMap/
│       ├── Spec.lean          the user-facing type, its operations and laws
│       ├── Model.lean         the unbounded model the laws are proved on
│       ├── Impl.lean          the byte implementation
│       └── Refine.lean        the byte implementation agrees with the model
├── Test/                      differential tests, one per structure
└── Bench/                     benchmarks against the Std structure the user would otherwise write
```

Each structure has the same four parts. `Spec` is all a user imports and reads. `Model` and
`Impl` are two programs for the same operations. `Refine` proves that `Impl` computes what `Model`
computes for as long as the capacity limit is not reached.

## Slot map

### Schema

A user describes the objects with a `Schema`: a type `K` of kinds, for each kind its fields, and
for each field its type and a `WordCodec`. A codec encodes a value as a word and decodes it back,
with a proof that decoding an encoded value returns it. Every field takes one word.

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
per `2^20` reuses of it.

### Capacity

A slot takes at least 16 bytes (one header word, at least one field word), and Linux gives a
process `2^47` bytes of address space by default, so a process holds fewer than `2^43` slots.
`alloc` aborts the process when the store would need slot `2^43`. Reaching that limit means memory
is already exhausted, so this abort is the same event as an out-of-memory abort, and it is handled
the way Lean's own runtime handles an array capacity that cannot be represented
(`lean_mk_empty_array_with_capacity` in `lean.h`): it calls `lean_internal_panic_out_of_memory`.

### Model

The model is a pure description with unbounded naturals: the next fresh slot, the free list, and
for each slot its header and field words as `Nat`. The laws are proved on the model.

### Implementation

The implementation keeps two `ByteArray`s, one header word per slot and `width` field words per
slot, where `width` is the largest number of fields of any kind. An array grows in steps of at
least 512 words and writes only the bytes of the step; the array's capacity, which the runtime grows
geometrically, leaves the rest of the memory untouched, so a program faults in only the memory it
uses. Offsets are computed in `UInt64`.

Every `implemented_by` wrapper is `@[inline]`, so `get` and `set` at a literal field compile to a
read or write at a constant offset with the codec inlined. `alloc` writes the fields by walking the
schema's field list, where the field is a variable, so it calls each codec through the schema's
dictionary; it calls `enc`, whose `Nat` result is an unboxed scalar, rather than `encW`, whose
`UInt64` result would be allocated on the heap.

### Linking the implementation to the model

`SlotMap K` is defined as the model's state, so the laws and every user proof speak about the
model. Every operation on `SlotMap K` carries `@[implemented_by]` pointing to an `unsafe`
function that reinterprets the value as the implementation's state with `unsafeCast`, runs the
implementation, and casts the result back. `empty` builds the implementation's state, and the
constructor of `SlotMap K` is private, so at run time every `SlotMap K` is an implementation state.

`Refine.lean` proves, for every operation, that the implementation followed by decoding equals the
model applied to the decoded state, whenever the store holds fewer than `2^43` slots.

### What is trusted

- Lean's kernel, compiler and runtime, as for any Lean program.
- The `implemented_by` wrappers: each casts its arguments, calls the implementation and casts the
  result, and the private constructor keeps every `SlotMap K` an implementation state.
- The abort at `2^43` slots, which happens only when memory is exhausted.
- `c/mem.c`, which CBMC checks for every input (see below).
- That every `Ptr` written into a field has `raw < 2^64`. A pointer from `alloc`, or read back out
  of a field, satisfies this; `Ptr.ofWord` builds one from a word. `Ptr.mk` takes any `Nat`, and a
  store that a larger one was written to is outside what `Refine.lean` covers.

## 64-bit memory access

`Mem.lean` defines `read64` and `write64` in Lean by assembling and splitting eight bytes in little
endian order; all proofs use these definitions. `@[extern]` replaces them at run time with the two
functions in `c/mem.c`. The C follows these rules:

- Copy bytes with `memcpy` and assemble the word with shifts on `uint64_t`. This has no pointer
  casts, no aliasing, no signed arithmetic, and does not depend on the machine's byte order.
- Take ownership and exclusivity exactly as `lean_float_array_uset` in `lean.h` does: the store
  calls `lean_sarray_ensure_exclusive` and writes into the result.
- Check the bounds once, so an out-of-range offset behaves as the Lean definition says.

`c/verify/` holds a CBMC harness for each function. It runs the function on symbolic bytes and a
symbolic offset with bounds, pointer and overflow checks on, and asserts that the result equals the
byte-by-byte definition. The functions have no loops, so the check covers every input.
`lean_sarray_ensure_exclusive` is replaced in the harness by a stub that returns its argument.

## Testing

- **Differential test**: random sequences of operations run on the model and on the
  implementation; every observation (`get`, `alive`, returned pointers) must agree.
- **No copies**: the store is marked with `markLinear` and the tests run with
  `LEAN_ABORT_ON_NONLINEAR=1`, so a write that would copy the store aborts the test.
- **C**: the differential test also runs with `mem.c` built with `-fsanitize=undefined,address`,
  with both gcc and clang, at `-O0` and `-O3`.

## Benchmarks

Each benchmark runs the same program on the slot map, on the model, written by hand on the same
two byte arrays without schema or codec (the ceiling), and as the code a user would write without
this library, `Std.HashMap Id Record` with a counter for ids (the baseline to beat). Each variant
runs in its own process and is reported per phase, for the first run of the process (memory fresh
from the kernel) and for later runs (memory reused).

## Later structures

A hash table for user-supplied keys (open addressing with control bytes, as in SwissTable) and a
B-tree for ordered keys go under `Bytestore/HashMap/` and `Bytestore/BTree/` with the same four
files. Their operations and laws use the names of `Std.HashMap` and `Std.TreeMap` (`get?`,
`insert`, `erase`, `get?_insert_self`, …), so a user switches by changing the type. B-tree nodes
are slot map objects.

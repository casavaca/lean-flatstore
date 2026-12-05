# bytestore

Mutable data structures in Lean whose contents live in flat byte arrays. User code stays pure: it
passes the store in and gets a new one back, the way it uses `Std.HashMap`. The store is updated
in place because user code holds the only reference to it.

The first structure is a **slot map**: the store hands out a key when an object is allocated, and
the key leads straight to the object's slot, with no hashing. This is Rust's `slotmap` with the
laws proved.

The laws are proved on a model with no capacity limit, and every operation runs as the byte
implementation. `DESIGN.md` has the design and what it trusts.

## Usage

Declare the kinds of objects, their fields and the field types:

```lean
inductive Kind | node | edge
inductive NodeF | label | firstEdge
inductive EdgeF | src | dst | next

instance : Schema Kind where
  Field := fun | .node => NodeF | .edge => EdgeF
  Ty    := ...        -- the type of each field
  index := ...        -- which word of the slot each field occupies
  ...                 -- width, the field list, a codec and a default per field
```

Then write code against the slot map:

```lean
def addEdge (s : SlotMap Kind) (a b : Ptr Kind.node) : Ptr Kind.edge × SlotMap Kind :=
  let old := s.get a NodeF.firstEdge
  let (e, s) := s.alloc Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, s.set a NodeF.firstEdge (.of e))
```

A `Ptr k` is a slot number and the slot's generation. `free` bumps the generation and retires the
slot at its last one, so a pointer to a freed object reads as dead for good rather than as
whatever lives in the slot later. A field is one word; `Codec α` says how a type fits in a word
and proves the round trip. The library has codecs for `UInt8/16/32/64`, `Bool`, `Ptr k` and
`PtrN k`, a pointer that may be absent.

Reading has two forms, as `Std.HashMap` has: `get` returns the field's default for a dead pointer,
and `getA` takes a proof that the pointer is alive and skips the check:

```lean
if h : s.alive p then s.getA p NodeF.label h else 0
```

## The laws

Fourteen laws, no `sorry`, depending only on `propext`, `Classical.choice` and `Quot.sound`:

| Law | What it says |
|---|---|
| `get_set_self` | writing a field of a live object and reading it back gives the value written |
| `get_set_other`, `get_set_field` | writing one location leaves every other location unchanged |
| `get_dead` | a dead pointer reads the default value |
| `getA_eq_get` | `getA` reads what `get` reads |
| `alive_set` | writing a field does not change which objects are alive |
| `raw_ne_zero` | a live pointer is not the default pointer |
| `alloc_fresh` | the new pointer was dead, is now alive, has the given fields, and nothing else changed |
| `free_dead` | after `free` the pointer is dead and nothing else changed |
| `freed_free_self`, `freed_set`, `freed_free`, `freed_alloc`, `not_alive_of_freed` | a pointer that has been freed reads as dead in every store reached from there, however many operations later |

They hold for every pointer, live or dead, and carry no invariant for the client to thread
through. `Test/Graph.lean` proves a client fact (`addEdge` puts the new edge at the head of the
list) from the laws alone.

## Running it

```
lake build
./.lake/build/bin/difftest 20000     # the implementation and the model on one operation sequence
./.lake/build/bin/bench slotmap 100000 6   # one variant, six runs, timed per phase
```

`bench VARIANT N REPS` runs one variant in its own process: `slotmap`, `hand` (the same workload
written by hand on the same byte arrays), `hashmap` (`Std.HashMap` records with an id counter),
`model`, and `hot-slotmap`, `hot-hand`, `hot-hashmap`, `words`. Run each variant in a separate
process: one that runs after another in the same process reuses memory the first one mapped and
is measured faster than it is.

Run them with `LEAN_ABORT_ON_NONLINEAR=1`: the byte arrays are marked with
`ByteArray.markLinear`, so a write that copies one instead of updating it in place aborts rather
than quietly costing a copy.

The C of `c/mem.c` is checked two ways. CBMC verifies both functions against their Lean
definitions for every input:

```
cbmc --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
     --unwind 30 --function verify_read64 c/verify/harness.c
```

and `c/verify/santest.c` runs them over the offsets around the array bounds under UBSan and ASan.

## Numbers (Ryzen 7 3700X, Lean v4.37.0-rc1, one core)

The ring workload builds `n` nodes with two edges each (`build`), walks every edge list writing as
it goes (`bump`), then reads every node and its neighbours (`sum`). The hot workload allocates `n`
nodes and then does `10 * n` reads and writes at pseudorandom nodes. *First run* is the median of
eight fresh processes: the memory comes fresh from the kernel, and its cost moves with how much
free memory the kernel has, so compare numbers from one batch only. *Later runs* is the minimum of
runs 2–6 in one process. All numbers in ms, from one batch.

| ring | slot map | by hand | `Std.HashMap` |
|---|---|---|---|
| n = 10⁵, first run | 59 | 37 | 53 |
| n = 10⁵, later runs | 37 (build 23, bump 6.1, sum 7.8) | 21 (8.6, 5.4, 6.9) | 32 (15.9, 5.6, 10.2) |
| n = 10⁶, first run | 619 | 471 | 691 |
| n = 10⁶, later runs | 378 (build 229, bump 65, sum 81) | 216 (93, 53, 69) | 404 (196, 58, 146) |

| hot, n = 10⁵ | slot map | by hand | `Std.HashMap` |
|---|---|---|---|
| first run | 55 | 59 | 90 |
| later runs | 47 | 47 | 71 |

- **The byte layout is faster than `Std.HashMap` in every phase**, written by hand. Following
  pointers through a million objects (`sum`, n = 10⁶) takes 69 ms against 146.
- **The slot map beats `Std.HashMap` on the hot workload and at n = 10⁶, and is behind at n = 10⁵.**
  Its whole gap to the hand version is in `build`, plus the liveness check: `get` and `set` read
  the slot's header word to check the pointer, which the hand version skips. With that check
  removed (an experiment, not a valid implementation) `bump` and `sum` at n = 10⁵ take 3.4 and
  5.0 ms, faster than by hand.
- **`build` pays for `alloc` walking the schema's field list**, calling each codec through the
  schema's dictionary. An experiment that writes the field words at literal offsets, as a
  schema-specific `alloc` would, takes the slot map's `build` from 28 to 18 ms at n = 10⁵.

## Limitations

- **Objects are fixed size.** Every kind's fields must fit in the one slot width the schema
  declares; a variable-length part (an operand array, a string) needs a separate allocation, which
  this version does not provide.
- **One word per field.** Anything wider has to live in a side table. `Char` has no codec yet: it
  needs a proof about valid code points.
- **A store holds fewer than `2^43` slots.** A slot takes at least 16 bytes and a process has
  `2^47` bytes of address space, so reaching that bound means memory is exhausted; `alloc` then
  aborts the process, as Lean's runtime does for an array capacity it cannot represent.
- **A slot is retired after `2^20` uses.** Its memory stays allocated and is not handed out again.
  A program that allocates and frees in a tight loop retires one slot per million reuses of it.
- **`Refine.lean` covers `empty`, `alive`, `get` and `set`.** The same for `alloc` and `free` is
  not proved yet, so for those two the differential test is the only check that the byte
  implementation computes what the model does.
- **Linearity is checked at run time, not in the types.** A record that holds a store must be
  destructured before a write, or it keeps a second reference to the memory and every write copies
  it. The operations of `Impl.lean` and the `Run` record of `Test/DiffTest.lean` are written that
  way; the `markLinear` check catches a regression only on a path the tests run.

## Layout

```
c/mem.c                      the 64-bit load and store, and the out-of-memory abort
c/verify/                    the CBMC harnesses and the sanitizer test
Bytestore/Bits.lean          pointer and header word layouts (arithmetic, so omega proves them)
Bytestore/Codec.lean         Codec and the instances for the scalar types
Bytestore/Mem.lean           words in a byte array, and the model's unbounded words
Bytestore/SlotMap/Schema.lean  Schema, Ptr and PtrN
Bytestore/SlotMap/Spec.lean    the user's whole view: the operations and the laws
Bytestore/SlotMap/Model.lean   the unbounded model the laws are proved on
Bytestore/SlotMap/Impl.lean    the byte implementation
Bytestore/SlotMap/Refine.lean  the implementation agrees with the model
Test/Graph.lean              a graph schema, a client proof, and the workload
Test/DiffTest.lean           the differential test
Bench/Workload.lean          the workloads on the slot map, on Std.HashMap and on the model
Bench/Hand.lean              the same workloads by hand on two byte arrays, and words with no slots
Bench/Bench.lean             the driver: one variant per process, timed per phase
```

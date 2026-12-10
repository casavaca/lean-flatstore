import FlatStore

/-!
# A workload that adds **and** deletes

The ring workload (`Bench/Workload.lean`) never frees an object, so nothing a slot map has over an
`Array` — freeing, slot reuse, recognising a stale handle — is exercised by it. This file is the
workload that does those things, and it is in phases, each timed on its own, so that a reader can
weight them for their own program instead of taking the sum of mine.

It replaces `churnSM`, the `churn-slotmap` variant of the ring file: that one had no opponent,
freed 64 consecutive slots and allocated 64 straight back into them, so the free list was one
contiguous run, the reuse was in place, the locality after the churn was the locality before it,
and no stale handle was ever read. `churnSM` stays only because `docs/` quotes its name.

## The object, and the four contestants

One kind, two `UInt32` fields (`key`, `value`), so an object is two words. The driver holds a table
of handles and deletes from it with a swap-remove, which is what makes the deletion order random.
Each contestant is one variant and one process:

* `churn-gen` — this library: the store and the API `slot_schema` emits.
* `churn-hashmap` — `Std.HashMap Nat Rec` and an id counter. An insert takes a fresh id, a
  deletion is `erase`, and a stale id is simply absent, because ids are never reused. Both the map
  and the driver's arrays are reserved for `n`.
* `churn-arena` — a generational arena written by hand, the thing a Lean user writes when they
  want deletion, slot reuse and stale-handle detection and do not want a library: slots in
  parallel arrays, a free list threaded through them, and a handle that is a slot number and a
  generation. This is the informative opponent; its own section below is what it costs and what
  it skips.
* `churn-null` — the driver and nothing else: the generator, the handle table's bookkeeping and
  the checksum arithmetic, with every store operation removed. Subtract it from a phase before
  quoting a ratio, or the ratio is pushed towards 1 by work that is not the store's.

A plain `Array` under `Nat` indices (the ring workload's `arrayidx`) **is not a contestant**: it
cannot delete. There is nothing to put in the `delete`, `stale` and `refill` phases, and a workload
it can run is the ring workload.

## The phases

| | what it does |
|---|---|
| `prep` | driver only: the permutation that `read` and `stale` walk in, and the two handle tables |
| `fill` | insert `n` |
| `read` | read all `n` live handles once each, in a random order that is not the allocation order |
| `delete` | delete a random half, one at a time |
| `stale` | probe each of the original `n` handles once, in random order: half are dead and must be recognised |
| `refill` | insert `n / 2`, every one of them down the slot-reuse path |
| `mixed` | the steady state: `rounds` rounds of `delete` + `insert` + probe-and-write |
| `scan` | walk every live object through the driver's table, after the churn has scrambled the slots |
| `drop` | free the whole structure |

`prep` is driver work and is there to be subtracted, not read. Two phases are the structure's best
case by construction and two are not; `docs/` is where that belongs, and the scratch design note
lists them.

## What each contestant allocates

Calls to `lean_alloc_small_object_core` in each phase, over `churn-null`'s, at n = 10⁵, counted
exactly by callgrind (the `calls=` entries of its output, one `-p<k>` process per phase boundary).
An allocation is *not* the cost of the phase, but it is the one cost that a reader can check
against what the writing has to do, and a contestant that allocates per operation where another
does not is the thing this table is for.

| phase | ops | `gen` | `hashmap` | `arena` | `tomb` |
|---|---|---|---|---|---|
| `fill` | 10⁵ insertions | 3 | 200,001 | 5 | 200,001 |
| `read` | 10⁵ reads | 0 | 0 | 0 | 1 |
| `delete` | 5·10⁴ deletions | 1 | 2 | 2 | 2 |
| `stale` | 10⁵ probes, half live | 2 | 50,003 | 3 | 3 |
| `refill` | 5·10⁴ reuse insertions | 1 | 100,002 | 5 | 100,001 |
| `mixed` | 5·10⁴ each way, 10⁵ probes | 127,296 | 288,674 | 50,088 | 227,295 |
| `scan` | 10⁵ reads | 0 | −1 | −1 | 1 |
| `drop` | | −1 | −1 | 0 | 0 |

Read every row but `mixed` as "per operation": two words per hash-map insertion, one `Option` per
hash-map hit, one `Option` plus one record per tombstone insertion, and nothing at all, to within
a handful of allocations a phase, anywhere else. **`mixed` is not comparable across the columns**,
because `churn-null`'s `mixed` body has no liveness branch and no `miss` accumulator, so each
contestant's loop carries a different state and boxes a different number of `UInt64`s per round:
`arena`'s residual is 50,088, one per probe pair and none per store operation. Compare `mixed`
between two writings of the *same* contestant, which is what the arena's section below does, and
not down the row.

Growing an array does not appear in that table: a block that large comes from `mi_malloc` and not
from the small-object allocator. Counted there, the whole workload at n = 10⁵ is 55 `mi_malloc`
calls for `churn-gen`, 24 for `churn-arena` and 19 for `churn-null` — about three dozen doublings
for the store against five for four slot arrays whose handle tables are reserved — which is the
whole of the growth path and three orders of magnitude below any row above.

## What the checksum pins

Each probe contributes `(value + 1) * position + key` to one accumulator, with `position` a counter
over every probe of the whole run, so the fold is **not** invariant under permuting the reads: a
contestant that read the right objects in the wrong order disagrees. Dead handles are counted in a
second accumulator, so "recognised the dead one" and "did not call a live one dead" are both
pinned, and the final live count pins the bookkeeping. Every contestant but `churn-null` must agree
bit for bit at the same `n`; `churn-null` reads no values and cannot, so it gets its own checksum
group in `scripts/bench-cycles.sh`.
-/

namespace Churn
open FlatStore FlatStore.Schema

/-! ## The schema -/

slot_schema Flat where
  ent where
    key : UInt32
    value : UInt32

/-- Two `UInt32` fields, so an object is two words and a slot is those two plus its header. -/
example : slotWidth Flat.Kind.ent = 2 := by decide

/-! ## The driver

Everything in this section is one definition called by every contestant, so the bookkeeping cannot
drift between them; the phase bodies below have to be written out per contestant, because that is
the only way the store's operations end up inlined into the loop instead of behind a dictionary.
-/

/-- The generator: one step of the multiplier `Bench/Workload.lean`'s `mix` uses. -/
@[inline] def step (r : UInt64) : UInt64 := r * 6364136223846793005 + 1442695040888963407

/-- An index below `m`, off the high bits, which are the ones an LCG gets right. -/
@[inline] def pick (r : UInt64) (m : Nat) : Nat := (r >>> 33).toNat % m

/-- The seed, so that every contestant and every process runs the same operations. -/
def seed : UInt64 := 0x2545F4914F6CDD1D

/-- Rounds of the `mixed` phase. -/
def rounds : Nat := 16

/-- Deletions, and insertions, per `mixed` round: `n / 32`, so the sixteen rounds turn over half
of a live set that stays at `n`, about 3% of it per round. -/
@[inline] def churnPer (n : Nat) : Nat := max 1 (n / 32)

/-- Probe *pairs* per `mixed` round, one probe at a live handle and one at an original handle, so
`n / 16` probes a round and `n` over the phase — the same order as the `read` phase rather than
sixteen times it, which is what `q = n` a round would have made it. -/
@[inline] def probePairs (n : Nat) : Nat := max 1 (n / 32)

/-- Remove the element at `i` by moving the last one into its place: O(1), and it is what leaves
the table in an order unrelated to the order the objects were allocated in. -/
@[inline] def swapRemove {α : Type} [Inhabited α] (a : Array α) (i : Nat) : Array α :=
  let last := a.size - 1
  let v := a[last]!
  (a.set! i v).pop

/-- A permutation of `[0, n)` by Fisher-Yates, and the generator state after it.

`read` and `stale` walk it so that each handle is touched exactly once in an order that is not the
allocation order — the ring workload's access order *was* its allocation order, which is the best
case for every layout. A multiplicative order (`i * stride % n`) would also touch each once, but it
is a constant stride and the prefetcher follows it, so it is not a random access pattern at all;
hence a real permutation, built once, in its own phase. -/
def mkPerm (n : Nat) (r₀ : UInt64) : Array Nat × UInt64 := Id.run do
  let mut a : Array Nat := Array.emptyWithCapacity n
  for i in [:n] do
    a := a.push i
  let mut r := r₀
  for i in [:n] do
    r := step r
    let j := i + pick r (n - i)
    let x := a[i]!
    a := a.set! i a[j]!
    a := a.set! j x
  return (a, r)

/-- The three accumulators and the live count folded into the one number the driver prints. -/
@[inline] def finish (acc miss pos : UInt64) (nlive : Nat) : UInt64 :=
  acc * 1000003 + miss * 1000033 + pos * 31 + nlive.toUInt64

/-- The phases, in order; a variant that stops early reports a prefix of these. -/
def phaseNames : Array String :=
  #["prep", "fill", "read", "delete", "stale", "refill", "mixed", "scan", "drop"]

/-! ## This library

Written the way `docs/slotmap/README.md` teaches: the generated `new`, `free` and `alive`, `get2`
for two fields under one liveness check, and the `U` accessors where the caller already holds the
proof — in `stale` and in `mixed` one `alive` covers two reads and a write back.
-/

namespace Gen

/-- The store, the driver's two handle tables, the permutation, and the four scalars the
checksum is folded from. One structure so that a phase is one call with one argument; every phase
takes it apart in a `match` first, which is what makes the store exclusive inside the phase and
keeps a write from copying the memory. -/
structure St where
  s : Flat.Store
  hs0 : Array Flat.EntPtr
  live : Array Flat.EntPtr
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨Flat.Store.empty, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- Phase `ph` of the workload at size `n`. Phase 9, the `drop`, is the driver's: it hands the
whole state to `release`. -/
def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨s, Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos, key⟩
    | 2 => Id.run do
      let mut s := s; let mut hs0 := hs0; let mut live := live; let mut key := key
      for _ in [:n] do
        key := key + 1
        let a := Flat.ent.new s key (key * 2654435761)
        s := a.store
        hs0 := hs0.push a.ptr
        live := live.push a.ptr
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let (k, v) : UInt32 × UInt32 := Flat.ent.get2 s p .key .value
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut s := s; let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        s := Flat.ent.free s live[i]!
        live := swapRemove live i
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        pos := pos + 1
        if h : Flat.ent.alive s p then
          let k := Flat.ent.keyU s p h
          let v := Flat.ent.valueU s p h
          acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
        else
          miss := miss + 1
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut s := s; let mut live := live; let mut key := key
      for _ in [:n / 2] do
        key := key + 1
        let a := Flat.ent.new s key (key * 2654435761)
        s := a.store
        live := live.push a.ptr
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut s := s; let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          s := Flat.ent.free s live[i]!
          live := swapRemove live i
        for _ in [:churnPer n] do
          key := key + 1
          let a := Flat.ent.new s key (key * 2654435761)
          s := a.store
          live := live.push a.ptr
        for _ in [:probePairs n] do
          r := step r
          let p := live[pick r live.size]!
          pos := pos + 1
          if h : Flat.ent.alive s p then
            let k := Flat.ent.keyU s p h
            let v := Flat.ent.valueU s p h
            acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
            s := Flat.ent.setValueU s p (v + 1) h
          else
            miss := miss + 1
          r := step r
          let q := hs0[pick r n]!
          pos := pos + 1
          if h : Flat.ent.alive s q then
            let k := Flat.ent.keyU s q h
            let v := Flat.ent.valueU s q h
            acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
            s := Flat.ent.setValueU s q (v + 1) h
          else
            miss := miss + 1
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let p := live[j]!
        let (k, v) : UInt32 × UInt32 := Flat.ent.get2 s p .key .value
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩

/-- The checksum of a state. Taken owned, and the driver uses the state again afterwards, so the
compiler puts an `inc` before the call and the callee's `dec` undoes it: one pair a run. -/
def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Gen

/-! ## A hash map and an id counter

What a Lean user writes today. The handle is a `Nat` from a counter and is never handed out twice,
so a stale handle is a key the map does not hold and no generation is needed. Both maps the ring
workload reserved are one map here, reserved for `n`: the live set never exceeds `n`, so it does
not rehash after `fill`.

What the API costs, counted with callgrind at n = 10⁵ as calls to `lean_alloc_small_object_core`
over `churn-null`, phase by phase: an `insert` at a fresh key is **2** — the `Rec` and the bucket's
list cell — exactly, 200,001 in `fill` for 100,000 of them and 100,002 in `refill` for 50,000.
`erase` is **0**: 2 allocations in the whole `delete` phase, for 50,000 erasures. `m[p]?` is **1**
per hit, the `Option` it has to build: `stale` probes `n` handles of which exactly `n / 2` are
live, and it pays 50,003. None of the three is avoidable through the API; the `Option` is the one
the two slot maps do not pay, because both answer "is it live" without building a value.
-/

/-- The record the map holds: one heap object per live object, against two words in a flat
array. -/
structure Rec where
  key : UInt32
  value : UInt32
  deriving Inhabited

namespace Hash

structure St where
  m : Std.HashMap Nat Rec
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32
  /-- The next id. A hash map user has to keep this; neither slot map does. -/
  id : Nat

def St.init : St := ⟨{}, #[], #[], #[], seed, 0, 0, 0, 0, 1⟩

def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Std.HashMap.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n,
        perm, r, acc, miss, pos, key, id⟩
    | 2 => Id.run do
      let mut m := m; let mut hs0 := hs0; let mut live := live
      let mut key := key; let mut id := id
      for _ in [:n] do
        key := key + 1
        m := m.insert id ⟨key, key * 2654435761⟩
        hs0 := hs0.push id
        live := live.push id
        id := id + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let rc := m.getD p default
        pos := pos + 1
        acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 4 => Id.run do
      let mut m := m; let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        m := m.erase live[i]!
        live := swapRemove live i
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        pos := pos + 1
        match m[p]? with
        | some rc => acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
        | none => miss := miss + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 6 => Id.run do
      let mut m := m; let mut live := live; let mut key := key; let mut id := id
      for _ in [:n / 2] do
        key := key + 1
        m := m.insert id ⟨key, key * 2654435761⟩
        live := live.push id
        id := id + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 7 => Id.run do
      let mut m := m; let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      let mut key := key; let mut id := id
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          m := m.erase live[i]!
          live := swapRemove live i
        for _ in [:churnPer n] do
          key := key + 1
          m := m.insert id ⟨key, key * 2654435761⟩
          live := live.push id
          id := id + 1
        for _ in [:probePairs n] do
          r := step r
          let p := live[pick r live.size]!
          pos := pos + 1
          match m[p]? with
          | some rc =>
            acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
            m := m.insert p ⟨rc.key, rc.value + 1⟩
          | none => miss := miss + 1
          r := step r
          let q := hs0[pick r n]!
          pos := pos + 1
          match m[q]? with
          | some rc =>
            acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
            m := m.insert q ⟨rc.key, rc.value + 1⟩
          | none => miss := miss + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let rc := m.getD live[j]! default
        pos := pos + 1
        acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | _ => ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Hash

/-! ## A generational arena, written by hand

The structure a Lean user writes when they want what a slot map gives and do not want a library:
slots, a free list threaded through them, a handle that is a slot number and a generation. It is
the port of Rust's `generational-arena` / `thunderdome`, with three decisions that a Lean port has
to make and a Rust one does not:

* **the handle is one `Nat`,** slot number times `2 ^ 32` plus generation, and not a structure of
  two numbers. An `Array` of a two-field structure is a heap cell per handle, 10⁶ allocations that
  neither of the other contestants pays, and `Array UInt64` is no better — `lean_box_uint64`
  allocates, so that is a heap cell per element too. A `Nat` under `2 ^ 62` is a tagged scalar in
  the array and costs nothing, which is also what this library's `Ptr` compiles to.
* **a slot is four parallel arrays and not an `Array` of a four-field record,** for the same reason
  the handle is not a structure: a record in an `Array` is a heap cell per slot, allocated on
  every insertion and — because the update below does not land in place — on every deletion and
  every slot-reuse insertion as well. `UInt32` and a `Nat` under `2 ^ 62` are both tagged scalars
  in an `Array` on a 64-bit target (`lean_box_uint32` is `lean_box` there), so `gens`, `links`,
  `keys` and `vals` hold a whole slot in four words with no heap cell at all, and every update is
  one `Array.set!`, in place while the array is unique. It is also the faster of the two: at
  n = 10⁶, 687.68 ms against 927.98 ms for a record array whose updates *do* land in place
  (medians of 7, `taskset -c 2`), because a read here is three independent array probes where the
  record array's is one array probe and then a dependent chase into the record.
* **freeing is a generation bump and nothing else.** There is no live bit: a handle is live exactly
  while the slot's generation equals the handle's, and the generation is bumped on the way out, so
  no handle that was ever handed out names a free slot. `thunderdome` does the same.

### What an `Array Slot` costs, and why `Array.modify` does not avoid it

Worth writing down, because the obvious reading of `Array.modify` is wrong and this file used to
state it. `Array.modify`'s unsafe implementation does store `box(0)` into the cell before it calls
the function, exactly so that the record arrives unshared — but the compiler's reset/reuse pass
(`Lean/Compiler/LCNF/ResetReuse.lean`, `D`) puts the `reset`, which is the `lean_is_exclusive`
test, at the **earliest** point at which the record is no longer read, and `Array.set xs i box(0)`
does not mention the record, so the test is scheduled *above* the store that would have dropped
the array's reference. The array still holds the record, the test says "shared", and `reuse`
degenerates into `lean_alloc_ctor` plus a `lean_dec` that frees the old cell: one allocation and
one free per update. Reading the slot's scalars out before the call does not help, and neither
does clearing the cell by hand with `Array.set!` — the test hoists above that store too.
`Array.swapAt!` does help, because it hands the record over and leaves the cell holding something
else in one step, so the record is only *bound* after the array has let go of it. `Churn.Tomb.bump`
keeps `Array.modify` and is in place for the mirror-image reason: its function matches an `Option`
in two arms, the cell-clearing store is live in both, so it cannot sink past the `cases` and the
test sees the unshared cell.

Counted with callgrind at n = 10⁵, as calls to `lean_alloc_small_object_core`, over `churn-null`:
the `Array Slot` writing with `Array.modify` paid 50,001 in `delete` (50,000 deletions) and 50,003
in `refill` (50,000 slot-reuse insertions); with `swapAt!`, 2 and 1; these four arrays, 2 and 5.
`fill` is one record per new slot either way — 100,001 with `modify`, 100,003 with `swapAt!` —
against 5 for four arrays.

What it skips that the library does not: a slot at its last generation has to be **retired** rather
than freed, or a handle comes back to life. This arena has no such case — at these sizes a slot is
taken about twice, so nothing reaches `2 ^ 32` — and that is one of the things the library's proofs
are about and this benchmark does not price.

A slot costs four words, one in each array — the generation, the free-list link, the key and the
value — against this library's one header word and two field words. The `Array Slot` writing cost
a 32-byte record plus the array's pointer to it, five words, and a heap object per slot on top.
-/

/-- A handle out of a slot number and a generation. Slot `0` is never handed out, so a handle is
never `0` — the same hole this library leaves, for the same reason: `0` means "no slot" in the
free list. -/
@[inline] def hMake (i g : Nat) : Nat := i * 4294967296 + g
@[inline] def hSlot (h : Nat) : Nat := h / 4294967296
@[inline] def hGen (h : Nat) : Nat := h % 4294967296

namespace Arena

/-- The four arrays a slot is spread over, the free list's head, the driver's two handle tables,
the permutation, and the scalars the checksum is folded from. Every phase takes the state apart in
a `match` first, which is what leaves each array unique inside the phase and makes `set!` write in
place instead of copying. -/
structure St where
  /-- The generation each slot is at; a handle is live exactly while it matches. -/
  gens : Array Nat
  /-- The next free slot while this one is free, `0` at the end of the list. -/
  links : Array Nat
  keys : Array UInt32
  vals : Array UInt32
  /-- The first free slot, `0` when the list is empty. -/
  freeHead : Nat
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨#[], #[], #[], #[], 0, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- A new object: off the free list if there is one, appended if there is not. The reuse branch
reads the generation and the link out before it writes, so that each `set!` sees an array no one
else holds; four `set!`s and no allocation. -/
@[inline] def ins (gens links : Array Nat) (keys vals : Array UInt32) (freeHead : Nat)
    (k v : UInt32) : Nat × Array Nat × Array Nat × Array UInt32 × Array UInt32 × Nat :=
  if freeHead == 0 then
    (hMake gens.size 1, gens.push 1, links.push 0, keys.push k, vals.push v, 0)
  else
    let g := gens[freeHead]!
    let nxt := links[freeHead]!
    (hMake freeHead g, gens, links.set! freeHead 0, keys.set! freeHead k, vals.set! freeHead v, nxt)

/-- Free the object a handle names: bump the generation, which kills every handle to it, and push
the slot on the free list. A handle that is already dead changes nothing. -/
@[inline] def del (gens links : Array Nat) (freeHead h : Nat) : Array Nat × Array Nat × Nat :=
  let i := hSlot h
  let g := gens[i]!
  if g == hGen h then (gens.set! i (g + 1), links.set! i freeHead, i)
  else (gens, links, freeHead)

/-- Both fields of a live object, the arena's `get2`: one generation compare and two array reads,
all three at the same index in three different arrays. -/
@[inline] def get2 (gens : @& Array Nat) (keys vals : @& Array UInt32) (h : Nat) :
    UInt32 × UInt32 :=
  let i := hSlot h
  if gens[i]! == hGen h then (keys[i]!, vals[i]!) else (0, 0)

def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      -- Slot 0 is a hole, so that `0` can mean "no slot" in the free list.
      ⟨(Array.emptyWithCapacity (n + 1)).push 0, (Array.emptyWithCapacity (n + 1)).push 0,
        (Array.emptyWithCapacity (n + 1)).push 0, (Array.emptyWithCapacity (n + 1)).push 0,
        freeHead, Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos,
        key⟩
    | 2 => Id.run do
      let mut gens := gens; let mut links := links; let mut keys := keys; let mut vals := vals
      let mut freeHead := freeHead
      let mut hs0 := hs0; let mut live := live; let mut key := key
      for _ in [:n] do
        key := key + 1
        let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (key * 2654435761)
        gens := g2; links := l2; keys := k2; vals := v2; freeHead := fh
        hs0 := hs0.push h
        live := live.push h
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let (k, v) := get2 gens keys vals live[perm[j]!]!
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut gens := gens; let mut links := links; let mut freeHead := freeHead
      let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        let (g2, l2, fh) := del gens links freeHead live[i]!
        gens := g2; links := l2; freeHead := fh
        live := swapRemove live i
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        let i := hSlot p
        let g := gens[i]!
        pos := pos + 1
        if g == hGen p then
          acc := acc + (vals[i]!.toUInt64 + 1) * pos + keys[i]!.toUInt64
        else
          miss := miss + 1
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut gens := gens; let mut links := links; let mut keys := keys; let mut vals := vals
      let mut freeHead := freeHead
      let mut live := live; let mut key := key
      for _ in [:n / 2] do
        key := key + 1
        let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (key * 2654435761)
        gens := g2; links := l2; keys := k2; vals := v2; freeHead := fh
        live := live.push h
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut gens := gens; let mut links := links; let mut keys := keys; let mut vals := vals
      let mut freeHead := freeHead
      let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          let (g2, l2, fh) := del gens links freeHead live[i]!
          gens := g2; links := l2; freeHead := fh
          live := swapRemove live i
        for _ in [:churnPer n] do
          key := key + 1
          let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (key * 2654435761)
          gens := g2; links := l2; keys := k2; vals := v2; freeHead := fh
          live := live.push h
        for _ in [:probePairs n] do
          r := step r
          let p := live[pick r live.size]!
          -- The write back is one `set!` into the array of values: a `UInt32` is a tagged scalar
          -- in an `Array`, so there is nothing to allocate and nothing to free.
          let i := hSlot p
          let g := gens[i]!
          pos := pos + 1
          if g == hGen p then
            let v := vals[i]!
            acc := acc + (v.toUInt64 + 1) * pos + keys[i]!.toUInt64
            vals := vals.set! i (v + 1)
          else
            miss := miss + 1
          r := step r
          let q := hs0[pick r n]!
          let i := hSlot q
          let g := gens[i]!
          pos := pos + 1
          if g == hGen q then
            let v := vals[i]!
            acc := acc + (v.toUInt64 + 1) * pos + keys[i]!.toUInt64
            vals := vals.set! i (v + 1)
          else
            miss := miss + 1
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let (k, v) := get2 gens keys vals live[j]!
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨gens, links, keys, vals, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Arena

/-! ## An array of tombstones, which never reuses anything

The naive writing: `Array (Option Rec)`, a handle is an index, a deletion writes `none` and the
slot is never handed out again. It needs no generation and it recognises a stale handle perfectly,
because an index is handed out once — and it is O(1) in every phase, so **it should win this
benchmark**. That is why it is here: it is the floor under what a generation and a free list cost,
and it is the reminder of what this workload is too short to punish. The array grows with the
number of insertions ever made, not with the live set — `2n` entries here against a live set of
`n` — so a program that runs for a day holds every object it ever made. Its `Array` is reserved
for `n` like everyone else's and pays one doubling when it passes that, which is part of the same
story and not a handicap.

A live object is two heap cells, the `Option` and the record, against the arena's one and this
library's none.
-/

namespace Tomb

structure St where
  slots : Array (Option Rec)
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨#[], #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- Bump the value of a live slot in place: the `Option` cell and the record are both exclusive
inside `Array.modify`, so neither is reallocated. It works here, and does not for a bare record,
because the function has two arms: `Array.modify`'s `box(0)` store is live in both of them, so it
cannot sink past the `cases` and the exclusivity test ends up after it. The arena's section above
is the long version. Counted with callgrind at n = 10⁵, this contestant's `delete` pays 2
allocations over `churn-null` for 50,000 deletions and its `mixed` pays 99,999 more than
`churn-gen`'s, which is the two cells of each of its 50,000 insertions and nothing for the
write backs. -/
@[inline] def bump (slots : Array (Option Rec)) (i : Nat) (v : UInt32) : Array (Option Rec) :=
  slots.modify i fun o => match o with
    | some rc => some { rc with value := v + 1 }
    | none => none

def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Array.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n,
        perm, r, acc, miss, pos, key⟩
    | 2 => Id.run do
      let mut slots := slots; let mut hs0 := hs0; let mut live := live; let mut key := key
      for _ in [:n] do
        key := key + 1
        let h := slots.size
        slots := slots.push (some ⟨key, key * 2654435761⟩)
        hs0 := hs0.push h
        live := live.push h
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      -- `miss` cannot move here, every handle in `live` is live; the branch is what reading an
      -- `Option` out of the array costs, and it is the cost this writing has and the others do not.
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        pos := pos + 1
        match slots[live[perm[j]!]!]! with
        | some rc => acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
        | none => miss := miss + 1
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut slots := slots; let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        slots := slots.set! live[i]! none
        live := swapRemove live i
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        pos := pos + 1
        match slots[hs0[perm[j]!]!]! with
        | some rc => acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
        | none => miss := miss + 1
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut slots := slots; let mut live := live; let mut key := key
      for _ in [:n / 2] do
        key := key + 1
        live := live.push slots.size
        slots := slots.push (some ⟨key, key * 2654435761⟩)
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut slots := slots; let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          slots := slots.set! live[i]! none
          live := swapRemove live i
        for _ in [:churnPer n] do
          key := key + 1
          live := live.push slots.size
          slots := slots.push (some ⟨key, key * 2654435761⟩)
        for _ in [:probePairs n] do
          r := step r
          let p := live[pick r live.size]!
          pos := pos + 1
          match slots[p]! with
          | some rc =>
            acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
            slots := bump slots p rc.value
          | none => miss := miss + 1
          r := step r
          let q := hs0[pick r n]!
          pos := pos + 1
          match slots[q]! with
          | some rc =>
            acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
            slots := bump slots q rc.value
          | none => miss := miss + 1
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:live.size] do
        pos := pos + 1
        match slots[live[j]!]! with
        | some rc => acc := acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64
        | none => miss := miss + 1
      return ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨slots, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Tomb

/-! ## The driver alone

The same loops with every store operation taken out: the generator, the two handle tables, the
swap-removes and the checksum arithmetic. Subtract a phase of this from the same phase of a
contestant to get what the structure cost.

Two deliberate differences, both of which make this a *lower* bound on the driver rather than an
estimate of it:

* there is no value to accumulate, so the handle stands in for the key and the probe counter for
  the value. The arithmetic is the same shape — one multiply and two adds — but the handle's
  `Nat.toUInt64` is a cast where the contestants have a free zero-extension of a `UInt32`.
* nothing is ever dead, so the liveness branch of `stale` and `mixed` is missing.

Its checksum cannot match the others' and is not compared against them.
-/

namespace Null

structure St where
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  /-- The id counter, as the hash map's driver keeps one. -/
  id : Nat

def St.init : St := ⟨#[], #[], #[], seed, 0, 0, 0, 1⟩

def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨hs0, live, perm, r, acc, miss, pos, id⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos, id⟩
    | 2 => Id.run do
      let mut hs0 := hs0; let mut live := live; let mut id := id
      for _ in [:n] do
        hs0 := hs0.push id
        live := live.push id
        id := id + 1
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 3 => Id.run do
      -- `miss` cannot move here, every handle in `live` is live; the branch is what reading an
      -- `Option` out of the array costs, and it is the cost this writing has and the others do not.
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        pos := pos + 1
        acc := acc + (pos + 1) * pos + p.toUInt64
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 4 => Id.run do
      let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        live := swapRemove live i
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 5 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        pos := pos + 1
        acc := acc + (pos + 1) * pos + p.toUInt64
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 6 => Id.run do
      let mut live := live; let mut id := id
      for _ in [:n / 2] do
        live := live.push id
        id := id + 1
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 7 => Id.run do
      let mut live := live; let mut r := r
      let mut acc := acc; let mut pos := pos; let mut id := id
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          live := swapRemove live i
        for _ in [:churnPer n] do
          live := live.push id
          id := id + 1
        for _ in [:probePairs n] do
          r := step r
          let p := live[pick r live.size]!
          pos := pos + 1
          acc := acc + (pos + 1) * pos + p.toUInt64
          r := step r
          let q := hs0[pick r n]!
          pos := pos + 1
          acc := acc + (pos + 1) * pos + q.toUInt64
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | 8 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:live.size] do
        let p := live[j]!
        pos := pos + 1
        acc := acc + (pos + 1) * pos + p.toUInt64
      return ⟨hs0, live, perm, r, acc, miss, pos, id⟩
    | _ => ⟨hs0, live, perm, r, acc, miss, pos, id⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Null

end Churn

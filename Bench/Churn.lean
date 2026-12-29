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

## The object, and the contestants

One kind, two `UInt32` fields (`key`, `value`), so an object is two words. The driver holds a table
of handles and deletes from it with a swap-remove, which is what makes the deletion order random.
Each contestant is one variant and one process.

Every structure is here **twice**: once as its user writes it the first time, and once as someone
writes it who has measured it. Without both tiers the comparison is whichever tier each opponent
happened to be in, and that is what it was — `churn-arena` had been tuned into parallel arrays of
scalars *because* its record-per-slot writing allocated on every delete, while the hash map and the
tombstone array were still paying two heap objects per live entry. The two tiers differ from each
other on one axis apiece, named in each section below.

| contestant | tier | what it is |
|---|---|---|
| `churn-gen` | tuned | this library: `get2` for two fields under one liveness test, and the `U` accessors where the caller already holds the proof |
| `churn-gen-naive` | naive | the same store through the API `docs/slotmap/README.md` shows: a checked getter per field, `alive` as a `Bool`, the checked setter |
| `churn-hashmap` | naive | `Std.HashMap Nat Rec` and an id counter: two heap objects per live entry |
| `churn-hashmap-pack` | tuned | `Std.HashMap Nat Nat`, both fields in one tagged-scalar `Nat`: one heap object per live entry, and it needs `key < 2 ^ 31` |
| `churn-arena` | tuned | a generational arena by hand, a slot spread over four parallel arrays of scalars |
| `churn-arena-rec` | naive | the same arena with a slot as one record in an `Array Slot`, which is how it was first written here |
| `churn-arena2l` | tuned | that arena with `key` and `value` interleaved, stride 2: two cache lines a probe |
| `churn-arena1l` | tuned | generation, key and value in one stride-3 array: one line a probe, and FlatStore's own slot layout written by hand |
| `churn-tomb` | naive | `Array (Option Rec)`, a tombstone on delete and no reuse: two heap objects per live entry |
| `churn-tomb-flat` | tuned | the same structure flat: a liveness word and the two fields in one stride-3 array, no heap object per entry |
| `churn-null` | — | the driver and nothing else |

`churn-hashmap` and its packed form take a fresh id per insert, `erase` to delete, and a stale id
is simply absent, because ids are never reused; both maps are reserved for `n`, as the driver's
arrays are. The arenas thread a free list through their slots and carry a handle that is a slot
number and a generation; `churn-arena`'s section below is what that costs and what it skips.

`churn-null` is the generator, the handle table's bookkeeping and the checksum arithmetic, with
every store operation removed. Subtract it from a phase before quoting a ratio, or the ratio is
pushed towards 1 by work that is not the store's.

Every contestant asks for the room it will need in `prep`: the arenas and the tombstone array for
their arrays, the hash maps for `n` entries, and this library's two for `n` objects of kind `ent`,
through `Flat.Store.withCapacity`. `n` is the whole of what any of them needs, because the live set
never exceeds the `n` the `fill` inserts. Beside the contestants there is one probe,
`churn-gen-grow`: `churn-gen` with the store never asked for room, so that what the room is worth
can be read off as a difference. It is not a tier and not a contestant, and its checksum is the
contestants'.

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

The tuned tier:

| phase | ops | `gen` | `hashmap-pack` | `arena` | `arena2l` | `arena1l` | `tomb-flat` |
|---|---|---|---|---|---|---|---|
| `fill` | 10⁵ insertions | 0 | 100,002 | 5 | 5 | 5 | 1 |
| `read` | 10⁵ reads | 1 | 2 | 1 | 0 | 0 | 3 |
| `delete` | 5·10⁴ deletions | 1 | −1 | 3 | 3 | 3 | 1 |
| `stale` | 10⁵ probes, half live | 100,006 | 1 | −1 | 0 | −1 | −1 |
| `refill` | 5·10⁴ reuse insertions | 1 | 50,001 | 6 | 3 | 4 | 2 |
| `mixed` | 5·10⁴ each way, 10⁵ probes | 52 | 50,053 | 104 | 87 | 87 | 54 |
| `scan` | 10⁵ reads | 2 | 2 | 1 | 2 | 3 | 4 |
| `drop` | | 0 | 1 | −1 | 0 | −2 | −2 |

The naive tier, the same run:

| phase | ops | `gen-naive` | `hashmap` | `arena-rec` | `tomb` |
|---|---|---|---|---|---|
| `fill` | 10⁵ insertions | 1 | 200,003 | 100,002 | 200,001 |
| `read` | 10⁵ reads | 2 | 1 | 1 | 2 |
| `delete` | 5·10⁴ deletions | 0 | −1 | 50,002 | 0 |
| `stale` | 10⁵ probes, half live | 100,000 | 50,000 | 0 | 1 |
| `refill` | 5·10⁴ reuse insertions | 0 | 100,003 | 50,002 | 100,000 |
| `mixed` | 5·10⁴ each way, 10⁵ probes | 53 | 238,586 | 169,319 | 100,053 |
| `scan` | 10⁵ reads | 2 | 3 | 2 | 4 |
| `drop` | | −2 | −2 | −1 | −1 |

Read every row but `mixed` as "per operation", and every cell as ±4 (`alloc-count.sh`'s header
says why):

* **two heap objects per hash-map insertion, one once the fields are packed.** `hashmap` pays
  200,003 in `fill` for 10⁵ inserts — the `Rec` and the bucket's list cell — and `hashmap-pack`
  pays 100,001, the list cell alone. That is the measurement that the packed `Nat` is a tagged
  scalar and not a bignum here. `hashmap` builds an `Option` with `m[p]?` on every hit, and `stale`
  probes 10⁵ handles of which half are live, so it pays almost exactly 50,000; `hashmap-pack`
  asks `m.getD p 0` instead, since a live packed entry is never 0, and pays none.
* **two heap objects per tombstone insertion, none when it is flat.** 200,001 in `fill` against
  `tomb-flat`'s 2; 100,001 in `refill` against 4.
* **one heap object per `Array Slot` update.** `arena-rec`'s `delete` is 50,002 for 50,000
  deletions and its `refill` 50,003 for 50,000 slot-reuse insertions, where every other writing of
  the arena is under ten a phase. The section on that writing below is why `Array.modify` does not
  avoid it, and it is why `churn-arena` was changed.
* **nothing per operation** anywhere else, to within a handful a phase: `gen`, `arena`, `arena2l`,
  `arena1l` and `tomb-flat` allocate single digits in every phase but `mixed`, and `gen`'s `stale`.

Some cells need a word. The `stale` of `gen` and of `gen-naive` is 100,000, and the driver's loop
pays none of it. Nothing on a FlatStore read path can allocate: `alive` is a `Bool` and the getters
return `UInt32`. In `gen`'s compiled loop it is the branch of a dead handle, which builds two new
pairs to carry `acc`, `miss` and `pos` where the live branch reuses the ones it was given, so two
objects for each of 50,000 dead handles: a cost of a `for` with that branch and not of the API. And **`mixed`'s residuals** are what each writing's own
store operations allocate: every `for` loop of the phase was written as a tail recursion, so the
`UInt64`s that a `for` boxes on every iteration (the accumulators, the generator state, the
position) are parameters in every contestant and in `churn-null`, and the six flat contestants are
down to 52–104 in the whole phase. What is left in the other four is the `Rec`, the `Option` and
the bucket cell their API builds: 50,053 for `hashmap-pack` (one cell per fresh insertion),
238,586 for `hashmap`, 169,319 for `arena-rec`, 100,053 for `tomb`.

Growing an array does not appear in those tables: a block that large comes from `mi_malloc` and not
from the small-object allocator. Counted there, over `churn-null`, at n = 10⁵, the `fill` of
`churn-gen` grows **1** block and the eight phases 2, against 3 for `churn-arena`, 1 for
`churn-arena1l` and 1 for `churn-tomb-flat`: the store asks for the room its slots will take in
`prep`, so filling it reallocates nothing, exactly as for the arrays. What that is worth is the
`churn-gen-grow` probe, the same contestant with the room not asked for, which grows **34** blocks
in `fill` and 35 over the phases — three dozen doublings of the header and field memories, each a
copy of everything in them. In instructions that is 3.26e6 in `__memcpy_avx_unaligned_erms` out of
the probe's 58.89e6 for the phase, and the whole of it is gone from `churn-gen`'s 55.74e6.

## What the checksum pins

Each probe contributes `(value + 1) * position + key` to one accumulator, with `position` a counter
over every probe of the whole run, so the fold is **not** invariant under permuting the reads: a
contestant that read the right objects in the wrong order disagrees. Dead handles are counted in a
second accumulator, so "recognised the dead one" and "did not call a live one dead" are both
pinned, and the final live count pins the bookkeeping. Every contestant but `churn-null` must agree
bit for bit at the same `n`; `churn-null` reads no values and cannot, so it gets its own checksum
group in `scripts/bench-cycles.sh`.

It also pins **that the data was stored**. `value` comes off the generator (`mkVal`), not out of
the key, so a contestant that kept only a liveness bit cannot reach the number: it would have to
reproduce the generator's stream per handle in insertion order, and the `mixed` phase's write backs
move each value again. Before this the value was `key * 2654435761` and every value in the run
could be computed from the key alone, which is the one thing a slot map's checksum should not
allow.

The numbers, measured on this binary: `6275136315705823779` at n = 125000,
`12358545911671685627` at n = 10⁶, `10224861380822776290` at n = 2·10⁶, each shared by all ten
contestants and by the `churn-gen-grow` probe; `churn-null`, in its own group, prints
`12340629999586709258`, `15078023970834821129` and `7683907874113651721`.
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

/-- The `value` field an insertion stores: the high half of the generator's next state, taken by
one `step` of the stream that also picks what to delete and what to probe.

It is **not** a function of the key, of the handle or of the insertion's position, and that is the
point: every phase that reads folds the value it read into the checksum, so a contestant that
answers "live" without having kept the value cannot reach the number — it would have to replay the
generator in insertion order *per handle*, which is keeping the data by another name. The `mixed`
phase writes `value + 1` back, so the value also stops being a function of the insertion alone.
Before this, `value` was `key * 2654435761` and the whole of it could be recomputed from the key.

Only the contestants compute it; `churn-null` takes the `step` and not the shift, which is one more
reason it is a lower bound on the driver rather than an estimate of it. -/
@[inline] def mkVal (r : UInt64) : UInt32 := (r >>> 32).toUInt32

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

The whole API: the generated `new`, `free` and `alive`, `get2` for two fields under one liveness
check, and the `U` accessors where the caller already holds the proof — in `stale` and in `mixed`
one `alive` covers two reads and a write back.

Two of those are **not** in `docs/slotmap/README.md`. `get2` does not occur in that file at all; it
is documented in `docs/slotmap/design.md`. The README's `U` accessors come with a proof that a
generated walk hands the body, and this workload has no list to walk, so the `if h : alive s p`
that manufactures one here is an idiom the README shows only where it describes *this benchmark*.
So this contestant is the store at its best and not the store as a first reading of the README
leaves it; `churn-gen-naive`, the next section, is the second of those, and the gap between them is
this library's naive-to-tuned span.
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

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the four `UInt64`s it
carries are parameters and stay unboxed from one probe pair to the next. -/
def probeLoop (n : Nat) (live hs0 : Array Flat.EntPtr) :
    Nat → Flat.Store → UInt64 → UInt64 → UInt64 → UInt64 →
      Flat.Store × UInt64 × UInt64 × UInt64 × UInt64
  | 0, s, r, acc, miss, pos => (s, r, acc, miss, pos)
  | k + 1, s, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let (s, acc, miss) :=
      if h : Flat.ent.alive s p then
        let k := Flat.ent.keyU s p h
        let v := Flat.ent.valueU s p h
        (Flat.ent.setValueU s p (v + 1) h, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (s, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let (s, acc, miss) :=
      if h : Flat.ent.alive s q then
        let k := Flat.ent.keyU s q h
        let v := Flat.ent.valueU s q h
        (Flat.ent.setValueU s q (v + 1) h, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (s, acc, miss + 1)
    probeLoop n live hs0 k s r acc miss pos


/-- Phase `ph` of the workload at size `n`, with `mkStore n` the store the `fill` writes into.

The store is made in the `prep` phase, where the two handle tables are made, and `mkStore` is the
only difference between the `churn-gen` contestant and the `churn-gen-grow` probe: the contestant
asks for room for `n` objects, the probe asks for nothing and lets the memories double as they
fill. Every other contestant reserves in `prep` too — the arenas their arrays, `churn-hashmap` its
map — so this is where the store's room belongs if the `fill` phase is to be a comparison of the
data structures.

Phase 9, the `drop`, is the driver's: it hands the whole state to `release`. -/
def phaseFrom (mkStore : Nat → Flat.Store) (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨mkStore n, Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos,
        key⟩
    | 2 => Id.run do
      let mut s := s; let mut hs0 := hs0; let mut live := live; let mut key := key
      let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let a := Flat.ent.new s key (mkVal r)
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
      let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let a := Flat.ent.new s key (mkVal r)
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
          r := step r
          let a := Flat.ent.new s key (mkVal r)
          s := a.store
          live := live.push a.ptr
        let (s', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) s r acc miss pos
        s := s'; r := r'; acc := acc'; miss := miss'; pos := pos'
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

/-- `churn-gen`: the store asked for room for `n` objects of kind `ent`.

`n` and not more, because `n` is the most the workload holds at once — the `fill` inserts `n`, and
every phase after it deletes before it inserts — so `n` slots is the whole of what the table ever
needs and the room is neither short nor slack. -/
def phase (n ph : Nat) (st : St) : St :=
  phaseFrom (fun n => Flat.Store.withCapacity (ent := n)) n ph st

/-- `churn-gen-grow`: the same contestant with the store never asked for room, which is what it
was before the room could be asked for. It is a probe and not a contestant — it prices the
reservation and nothing else, the way `hashmap-grow` prices the hash map's. -/
def phaseGrow (n ph : Nat) (st : St) : St := phaseFrom (fun _ => Flat.Store.empty) n ph st

/-- The checksum of a state. Taken owned, and the driver uses the state again afterwards, so the
compiler puts an `inc` before the call and the callee's `dec` undoes it: one pair a run. -/
def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Gen

/-! ## This library, with only what the README shows

`churn-gen` above is the store's whole API. This is the same workload written out of
`docs/slotmap/README.md` alone, and the difference is the API and nothing else — same store, same
layout, same operations:

* **no `get2`.** The string does not occur in `docs/slotmap/README.md` (it is documented in
  `docs/slotmap/design.md`), so `read` and `scan` here are one checked getter per field, two
  liveness tests for the two fields.
* **no proof manufactured by `if h : alive s p`.** The README's `U` accessors come with a proof the
  generated walk hands the body, and this workload has no walk to get one from: `stale` and
  `mixed` test `alive` as a plain `Bool` and then read through the checked getters, which test
  again, once per field.
* **the checked `setValue`** for the write back in `mixed`, which tests a fourth time.

So a probe of a handle that may be dead is one test in `churn-gen` and four here, and the two
contestants are the same code otherwise. This is the FlatStore column's naive tier.
-/

namespace GenNaive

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

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Flat.EntPtr) :
    Nat → Flat.Store → UInt64 → UInt64 → UInt64 → UInt64 →
      Flat.Store × UInt64 × UInt64 × UInt64 × UInt64
  | 0, s, r, acc, miss, pos => (s, r, acc, miss, pos)
  | k + 1, s, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let (s, acc, miss) :=
      if Flat.ent.alive s p then
        let k := Flat.ent.key s p
        let v := Flat.ent.value s p
        (Flat.ent.setValue s p (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (s, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let (s, acc, miss) :=
      if Flat.ent.alive s q then
        let k := Flat.ent.key s q
        let v := Flat.ent.value s q
        (Flat.ent.setValue s q (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (s, acc, miss + 1)
    probeLoop n live hs0 k s r acc miss pos


/-- The store is asked for room in `prep`, as `churn-gen`'s is: `withCapacity` is the API for it
either way, and the naive-to-tuned span this contestant measures is the reads and the writes. -/
def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Flat.Store.withCapacity (ent := n), Array.emptyWithCapacity n, Array.emptyWithCapacity n,
        perm, r, acc, miss, pos, key⟩
    | 2 => Id.run do
      let mut s := s; let mut hs0 := hs0; let mut live := live; let mut key := key
      let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let a := Flat.ent.new s key (mkVal r)
        s := a.store
        hs0 := hs0.push a.ptr
        live := live.push a.ptr
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let k := Flat.ent.key s p
        let v := Flat.ent.value s p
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
        if Flat.ent.alive s p then
          let k := Flat.ent.key s p
          let v := Flat.ent.value s p
          acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
        else
          miss := miss + 1
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut s := s; let mut live := live; let mut key := key
      let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let a := Flat.ent.new s key (mkVal r)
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
          r := step r
          let a := Flat.ent.new s key (mkVal r)
          s := a.store
          live := live.push a.ptr
        let (s', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) s r acc miss pos
        s := s'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let p := live[j]!
        let k := Flat.ent.key s p
        let v := Flat.ent.value s p
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨s, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end GenNaive

/-! ## A hash map and an id counter

What a Lean user writes today, and the naive tier of this column. The handle is a `Nat` from a
counter and is never handed out twice, so a stale handle is a key the map does not hold and no
generation is needed. Both maps the ring workload reserved are one map here, reserved for `n`: the
live set never exceeds `n`, so it does not rehash after `fill`.

What the API costs, counted with callgrind at n = 10⁵ as calls to `lean_alloc_small_object_core`
over `churn-null`, phase by phase: an `insert` at a fresh key is **2** — the `Rec` and the bucket's
list cell — 200,003 in `fill` for 100,000 of them and 100,003 in `refill` for 50,000. `erase` is
**0**: 1 allocation in the whole `delete` phase, for 50,000 erasures. `m[p]?` is **1** per hit, the
`Option` it has to build: `stale` probes `n` handles of which exactly `n / 2` are live, and it pays
50,001. The `Option` is the one neither slot map pays, because both answer "is it live" without
building a value, and it is not avoidable through this API; the `Rec` *is* avoidable, by packing
both fields into the one `Nat` the map already stores unboxed, which is `churn-hashmap-pack` below
and takes `fill` to 100,001.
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

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Std.HashMap Nat Rec → UInt64 → UInt64 → UInt64 → UInt64 →
      Std.HashMap Nat Rec × UInt64 × UInt64 × UInt64 × UInt64
  | 0, m, r, acc, miss, pos => (m, r, acc, miss, pos)
  | k + 1, m, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let (m, acc, miss) :=
      match m[p]? with
      | some rc =>
        let k := rc.key; let v := rc.value
        (m.insert p ⟨k, v + 1⟩, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      | none => (m, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let (m, acc, miss) :=
      match m[q]? with
      | some rc =>
        let k := rc.key; let v := rc.value
        (m.insert q ⟨k, v + 1⟩, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      | none => (m, acc, miss + 1)
    probeLoop n live hs0 k m r acc miss pos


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
      let mut key := key; let mut id := id; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        m := m.insert id ⟨key, mkVal r⟩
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
      let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        m := m.insert id ⟨key, mkVal r⟩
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
          r := step r
          m := m.insert id ⟨key, mkVal r⟩
          live := live.push id
          id := id + 1
        let (m', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) m r acc miss pos
        m := m'; r := r'; acc := acc'; miss := miss'; pos := pos'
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

/-! ## The hash map with both fields packed into one `Nat`

The tuned tier of the hash-map column, and the flattest a `Std.HashMap` gets: `Std.HashMap Nat Nat`
with the key in the high 32 bits of the stored number and the value in the low 32. A `Nat` that is
a tagged scalar is not a heap object, so a live entry is the bucket's list cell and nothing else,
where `churn-hashmap`'s is that cell *and* a `Rec`. A probe is `m.getD p 0` and not `m[p]?`: the
keys start at 1, so a live entry is never 0 and 0 can say "absent" without building an `Option`.

**What it depends on.** A `Nat` is a tagged scalar exactly up to `LEAN_MAX_SMALL_NAT`, which is
`SIZE_MAX >> 1` = `2 ^ 63 - 1` (`lean.h`), so `k * 2 ^ 32 + v` is unboxed exactly while
`k ≤ 2 ^ 31 - 1`. **This is not general**: two arbitrary `UInt32`s need 64 bits, and a pair with
`k ≥ 2 ^ 31` packs to a bignum, which is a heap object per insertion plus GMP arithmetic — worse
than the record it replaced. It holds here because the key is a counter that stops at `1.5 n`.
`Std.HashMap Nat UInt64` would be general and is not flat: `lean_box_uint64` allocates, so the
value would be a heap cell again. Unlike the arenas below, whose flat writings hold any `UInt32`,
the hash map's flattest writing comes with that bound on the key, and the row in the table above
is what it buys.
-/

namespace HashPack

@[inline] def pack (k v : UInt32) : Nat := k.toNat * 4294967296 + v.toNat
@[inline] def pkey (x : Nat) : UInt32 := (x / 4294967296).toUInt32
@[inline] def pval (x : Nat) : UInt32 := (x % 4294967296).toUInt32

structure St where
  m : Std.HashMap Nat Nat
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32
  id : Nat

def St.init : St := ⟨{}, #[], #[], #[], seed, 0, 0, 0, 0, 1⟩

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Std.HashMap Nat Nat → UInt64 → UInt64 → UInt64 → UInt64 →
      Std.HashMap Nat Nat × UInt64 × UInt64 × UInt64 × UInt64
  | 0, m, r, acc, miss, pos => (m, r, acc, miss, pos)
  | k + 1, m, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let (m, acc, miss) :=
      let x := m.getD p 0
      if x != 0 then
        let k := pkey x; let v := pval x
        (m.insert p (pack k (v + 1)), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (m, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let (m, acc, miss) :=
      let x := m.getD q 0
      if x != 0 then
        let k := pkey x; let v := pval x
        (m.insert q (pack k (v + 1)), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (m, acc, miss + 1)
    probeLoop n live hs0 k m r acc miss pos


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
      let mut key := key; let mut id := id; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        m := m.insert id (pack key (mkVal r))
        hs0 := hs0.push id
        live := live.push id
        id := id + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let x := m.getD p 0
        pos := pos + 1
        acc := acc + ((pval x).toUInt64 + 1) * pos + (pkey x).toUInt64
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
        let x := m.getD p 0
        if x != 0 then acc := acc + ((pval x).toUInt64 + 1) * pos + (pkey x).toUInt64
        else miss := miss + 1
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 6 => Id.run do
      let mut m := m; let mut live := live; let mut key := key; let mut id := id
      let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        m := m.insert id (pack key (mkVal r))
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
          r := step r
          m := m.insert id (pack key (mkVal r))
          live := live.push id
          id := id + 1
        let (m', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) m r acc miss pos
        m := m'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let x := m.getD live[j]! 0
        pos := pos + 1
        acc := acc + ((pval x).toUInt64 + 1) * pos + (pkey x).toUInt64
      return ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩
    | _ => ⟨m, hs0, live, perm, r, acc, miss, pos, key, id⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end HashPack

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
  (medians of 7, `taskset -c 2`, taken on the binary of `d3e2252`; that writing is not a contestant
  and those two figures have not been retaken since), because a read here is three independent
  array probes where the record array's is one array probe and then a dependent chase into the
  record. The record array whose updates do *not* land in place is a contestant,
  `churn-arena-rec`: over the eight phases at n = 10⁶ with `churn-null` subtracted it is 959 ms
  against this writing's 584 (medians of 7, `taskset -c 2`).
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
the `Array Slot` writing with `Array.modify` is the contestant `churn-arena-rec` and its row is in
the table at the top of this file — 50,002 in `delete` for 50,000 deletions, 50,003 in `refill` for
50,000 slot-reuse insertions, 100,001 in `fill` for 100,000 new slots, and 296,372 in `mixed`
against this writing's 50,088, so the write back does not land in place either. The same table has
this writing at 3 and 7 for those two phases. The `swapAt!` writing, which is not a contestant, was
2 and 1 in `delete` and `refill` and 100,003 in `fill` on the binary of `d3e2252`.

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

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) (gens : Array Nat) (keys : Array UInt32) :
    Nat → Array UInt32 → UInt64 → UInt64 → UInt64 → UInt64 →
      Array UInt32 × UInt64 × UInt64 × UInt64 × UInt64
  | 0, vals, r, acc, miss, pos => (vals, r, acc, miss, pos)
  | k + 1, vals, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let i := hSlot p
    let pos := pos + 1
    let (vals, acc, miss) :=
      if gens[hSlot p]! == hGen p then
        let v := vals[i]!
        let k := keys[i]!
        (vals.set! i (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (vals, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let i := hSlot q
    let pos := pos + 1
    let (vals, acc, miss) :=
      if gens[hSlot q]! == hGen q then
        let v := vals[i]!
        let k := keys[i]!
        (vals.set! i (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (vals, acc, miss + 1)
    probeLoop n live hs0 gens keys k vals r acc miss pos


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
      let mut hs0 := hs0; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (mkVal r)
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
      let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (mkVal r)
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
          r := step r
          let (h, g2, l2, k2, v2, fh) := ins gens links keys vals freeHead key (mkVal r)
          gens := g2; links := l2; keys := k2; vals := v2; freeHead := fh
          live := live.push h
        let (vals', r', acc', miss', pos') := probeLoop n live hs0 gens keys (probePairs n) vals r acc miss pos
        vals := vals'; r := r'; acc := acc'; miss := miss'; pos := pos'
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

/-! ## The arena as it was first written: an `Array` of records

The naive tier of the arena column, and the version this file shipped before `d3e2252`: a slot is a
four-field record, `Array Slot` holds them, and an update is `slots.modify i fun s => { s with … }`.
It is what a Lean user writes first — a slot is one thing, so it is one record — and
[the section above](#what-an-array-slot-costs-and-why-array-modify-does-not-avoid-it) is why
`modify` does not update it in place. The table above is the count: its `delete` and its `refill`
allocate about one object per operation where every other writing of the arena allocates a handful
over the whole phase.

It is kept because it is the honest naive tier. `churn-arena` was tuned into four scalar arrays
*because* of this measurement, so comparing `churn-gen` against `churn-arena` alone compares a
tuned opponent against a tuned store; this row is the other end of that axis.
-/

/-- A slot as one record: what the arena held before it was spread over parallel arrays. -/
structure Slot where
  /-- The generation the slot is at; a handle is live exactly while it matches. -/
  gen : Nat
  /-- The next free slot while this one is free, `0` at the end of the list. -/
  link : Nat
  key : UInt32
  value : UInt32
  deriving Inhabited

namespace ArenaRec

structure St where
  slots : Array Slot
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

def St.init : St := ⟨#[], 0, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- A new object: off the free list if there is one, appended if there is not. -/
@[inline] def ins (slots : Array Slot) (freeHead : Nat) (k v : UInt32) :
    Nat × Array Slot × Nat :=
  if freeHead == 0 then
    (hMake slots.size 1, slots.push ⟨1, 0, k, v⟩, 0)
  else
    let sl := slots[freeHead]!
    let g := sl.gen
    let nxt := sl.link
    (hMake freeHead g, slots.modify freeHead fun s => { s with link := 0, key := k, value := v },
      nxt)

/-- Free the object a handle names: bump the generation, which kills every handle to it, and push
the slot on the free list. A handle that is already dead changes nothing. -/
@[inline] def del (slots : Array Slot) (freeHead : Nat) (h : Nat) : Array Slot × Nat :=
  let i := hSlot h
  let g := (slots[i]!).gen
  if g == hGen h then
    (slots.modify i fun s => { s with gen := g + 1, link := freeHead }, i)
  else (slots, freeHead)

/-- Both fields of a live object: one array read, a chase into the record, one generation
compare. -/
@[inline] def get2 (slots : @& Array Slot) (h : Nat) : UInt32 × UInt32 :=
  let sl := slots[hSlot h]!
  if sl.gen == hGen h then (sl.key, sl.value) else (0, 0)

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Array Slot → UInt64 → UInt64 → UInt64 → UInt64 →
      Array Slot × UInt64 × UInt64 × UInt64 × UInt64
  | 0, slots, r, acc, miss, pos => (slots, r, acc, miss, pos)
  | k + 1, slots, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let i := hSlot p
    let pos := pos + 1
    let (slots, acc, miss) :=
      if slots[hSlot p]!.gen == hGen p then
        let sl := slots[i]!
        let k := sl.key; let v := sl.value
        (slots.modify i fun s => { s with value := v + 1 }, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (slots, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let i := hSlot q
    let pos := pos + 1
    let (slots, acc, miss) :=
      if slots[hSlot q]!.gen == hGen q then
        let sl := slots[i]!
        let k := sl.key; let v := sl.value
        (slots.modify i fun s => { s with value := v + 1 }, acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (slots, acc, miss + 1)
    probeLoop n live hs0 k slots r acc miss pos


def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      -- Slot 0 is a hole, so that `0` can mean "no slot" in the free list.
      ⟨(Array.emptyWithCapacity (n + 1)).push default, freeHead,
        Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos, key⟩
    | 2 => Id.run do
      let mut slots := slots; let mut freeHead := freeHead
      let mut hs0 := hs0; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let (h, sl, fh) := ins slots freeHead key (mkVal r)
        slots := sl; freeHead := fh
        hs0 := hs0.push h
        live := live.push h
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let (k, v) := get2 slots live[perm[j]!]!
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut slots := slots; let mut freeHead := freeHead
      let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let i := pick r live.size
        let (sl, fh) := del slots freeHead live[i]!
        slots := sl; freeHead := fh
        live := swapRemove live i
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        let sl := slots[hSlot p]!
        let g := sl.gen; let k := sl.key; let v := sl.value
        pos := pos + 1
        if g == hGen p then
          acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
        else
          miss := miss + 1
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut slots := slots; let mut freeHead := freeHead
      let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let (h, sl, fh) := ins slots freeHead key (mkVal r)
        slots := sl; freeHead := fh
        live := live.push h
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut slots := slots; let mut freeHead := freeHead
      let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let i := pick r live.size
          let (sl, fh) := del slots freeHead live[i]!
          slots := sl; freeHead := fh
          live := swapRemove live i
        for _ in [:churnPer n] do
          key := key + 1
          r := step r
          let (h, sl, fh) := ins slots freeHead key (mkVal r)
          slots := sl; freeHead := fh
          live := live.push h
        let (slots', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) slots r acc miss pos
        slots := slots'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let (k, v) := get2 slots live[j]!
        pos := pos + 1
        acc := acc + (v.toUInt64 + 1) * pos + k.toUInt64
      return ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨slots, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end ArenaRec

/-! ## The arena with its payload packed together: two lines a probe, and one

`churn-arena`'s four parallel arrays allocate nothing, which is what they were for, but a probe
then reads the same index out of three separate arrays: three regions, three lines. Two writings
that keep a slot's words together instead, both of them holding **arbitrary** `UInt32` fields with
no packing trick and no sentinel:

* **`churn-arena2l`** — `gens` on its own, `key` and `value` interleaved in one `Array UInt32` of
  stride 2. A probe reads the generation and then one pair of adjacent words: two lines, and the
  pair is 16-byte aligned so it is never three. The free list is threaded through `links`, which
  only a deletion or an insertion touches.
* **`churn-arena1l`** — generation, key and value side by side in one `Array UInt32` of stride 3,
  with the free list still in its own array. A probe reads three adjacent words, 24 bytes at a
  24-byte stride, so counting offsets against a 64-byte line: two slots in three sit inside one
  line and the third straddles two. One line a probe, near enough, against two for everyone else.

`churn-arena1l` is the opponent written **in FlatStore's own layout**. FlatStore's `Table` is two
`Mem`s, `hdr` and `fld` (`FlatStore/MemPrim/Store.lean`); a slot's header word lives in the first
and its two field words, adjacent, in the second, so a FlatStore probe reads one word out of one
region and two adjacent words out of another — two lines, like `arena2l`, with the split in a
different place. `arena1l` is that slot laid out as FlatStore lays out a slot's *fields* — one
header word then one word per field, contiguous — except that all three are in the one array, so it
is the one contestant here that touches a single line per probe. It is also what a user who has read
`docs/slotmap/design.md` would write by hand, and the right thing to compare the store's probe
against.

Neither keeps the library's `retire`: a slot whose generation reaches its last value has to be
retired rather than freed, or a handle comes back to life. `arena1l` is the closest to the wall,
because its generation is a `UInt32` and wraps at `2 ^ 32`, where this workload takes a slot about
twice.
-/

namespace Arena2L

structure St where
  /-- The generation each slot is at; a handle is live exactly while it matches. -/
  gens : Array Nat
  /-- The next free slot while this one is free, `0` at the end of the list. -/
  links : Array Nat
  /-- Slot `i` is `kv[2i]` (key) and `kv[2i+1]` (value). -/
  kv : Array UInt32
  freeHead : Nat
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨#[], #[], #[], 0, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) (gens : Array Nat) :
    Nat → Array UInt32 → UInt64 → UInt64 → UInt64 → UInt64 →
      Array UInt32 × UInt64 × UInt64 × UInt64 × UInt64
  | 0, kv, r, acc, miss, pos => (kv, r, acc, miss, pos)
  | k + 1, kv, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let i := hSlot p
    let pos := pos + 1
    let (kv, acc, miss) :=
      if gens[hSlot p]! == hGen p then
        let v := kv[2 * i + 1]!
        let k := kv[2 * i]!
        (kv.set! (2 * i + 1) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (kv, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let i := hSlot q
    let pos := pos + 1
    let (kv, acc, miss) :=
      if gens[hSlot q]! == hGen q then
        let v := kv[2 * i + 1]!
        let k := kv[2 * i]!
        (kv.set! (2 * i + 1) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (kv, acc, miss + 1)
    probeLoop n live hs0 gens k kv r acc miss pos


def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      -- Slot 0 is a hole, so that `0` can mean "no slot" in the free list.
      ⟨(Array.emptyWithCapacity (n + 1)).push 0, (Array.emptyWithCapacity (n + 1)).push 0,
        ((Array.emptyWithCapacity (2 * n + 2)).push 0).push 0,
        freeHead, Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos,
        key⟩
    | 2 => Id.run do
      let mut gens := gens; let mut links := links; let mut kv := kv
      let mut freeHead := freeHead
      let mut hs0 := hs0; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let v := mkVal r
        let h ←
          if freeHead == 0 then
            let i := gens.size
            gens := gens.push 1; links := links.push 0
            kv := (kv.push key).push v
            pure (hMake i 1)
          else
            let i := freeHead
            let g := gens[i]!
            freeHead := links[i]!
            links := links.set! i 0
            kv := (kv.set! (2 * i) key).set! (2 * i + 1) v
            pure (hMake i g)
        hs0 := hs0.push h
        live := live.push h
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let i := hSlot p
        pos := pos + 1
        if gens[i]! == hGen p then
          acc := acc + (kv[2 * i + 1]!.toUInt64 + 1) * pos + kv[2 * i]!.toUInt64
        else
          -- What `churn-arena`'s `get2` folds in for a dead handle, `(0 + 1) * pos + 0`. Nothing
          -- in `live` is dead here, so neither contestant takes this branch.
          acc := acc + pos
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut gens := gens; let mut links := links; let mut freeHead := freeHead
      let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let j := pick r live.size
        let h := live[j]!
        let i := hSlot h
        let g := gens[i]!
        if g == hGen h then
          gens := gens.set! i (g + 1); links := links.set! i freeHead; freeHead := i
        live := swapRemove live j
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        let i := hSlot p
        let g := gens[i]!
        pos := pos + 1
        if g == hGen p then
          acc := acc + (kv[2 * i + 1]!.toUInt64 + 1) * pos + kv[2 * i]!.toUInt64
        else
          miss := miss + 1
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut gens := gens; let mut links := links; let mut kv := kv
      let mut freeHead := freeHead
      let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let v := mkVal r
        let h ←
          if freeHead == 0 then
            let i := gens.size
            gens := gens.push 1; links := links.push 0
            kv := (kv.push key).push v
            pure (hMake i 1)
          else
            let i := freeHead
            let g := gens[i]!
            freeHead := links[i]!
            links := links.set! i 0
            kv := (kv.set! (2 * i) key).set! (2 * i + 1) v
            pure (hMake i g)
        live := live.push h
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut gens := gens; let mut links := links; let mut kv := kv
      let mut freeHead := freeHead
      let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let j := pick r live.size
          let h := live[j]!
          let i := hSlot h
          let g := gens[i]!
          if g == hGen h then
            gens := gens.set! i (g + 1); links := links.set! i freeHead; freeHead := i
          live := swapRemove live j
        for _ in [:churnPer n] do
          key := key + 1
          r := step r
          let v := mkVal r
          let h ←
            if freeHead == 0 then
              let i := gens.size
              gens := gens.push 1; links := links.push 0
              kv := (kv.push key).push v
              pure (hMake i 1)
            else
              let i := freeHead
              let g := gens[i]!
              freeHead := links[i]!
              links := links.set! i 0
              kv := (kv.set! (2 * i) key).set! (2 * i + 1) v
              pure (hMake i g)
          live := live.push h
        let (kv', r', acc', miss', pos') := probeLoop n live hs0 gens (probePairs n) kv r acc miss pos
        kv := kv'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let p := live[j]!
        let i := hSlot p
        pos := pos + 1
        if gens[i]! == hGen p then
          acc := acc + (kv[2 * i + 1]!.toUInt64 + 1) * pos + kv[2 * i]!.toUInt64
        else
          acc := acc + pos
      return ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨gens, links, kv, freeHead, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Arena2L

namespace Arena1L

/-- Slot `i` is `w[3i]` (generation), `w[3i+1]` (key), `w[3i+2]` (value): one header word and one
word per field, contiguous, which is how FlatStore lays out a slot's fields. The free list stays in
its own array, so a probe never touches it. -/
structure St where
  w : Array UInt32
  links : Array Nat
  freeHead : Nat
  /-- The number of slots: `w.size / 3`, kept so that it is not a division. -/
  slots : Nat
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨#[], #[], 0, 0, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- The handle, with the generation taken as a `UInt32`: it is a word of `w` here, not a `Nat`. -/
@[inline] def hMk (i : Nat) (g : UInt32) : Nat := i * 4294967296 + g.toNat
@[inline] def hG (h : Nat) : UInt32 := (h % 4294967296).toUInt32

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Array UInt32 → UInt64 → UInt64 → UInt64 → UInt64 →
      Array UInt32 × UInt64 × UInt64 × UInt64 × UInt64
  | 0, w, r, acc, miss, pos => (w, r, acc, miss, pos)
  | k + 1, w, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let i := hSlot p
    let pos := pos + 1
    let (w, acc, miss) :=
      if w[3 * hSlot p]! == hG p then
        let v := w[3 * i + 2]!
        let k := w[3 * i + 1]!
        (w.set! (3 * i + 2) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (w, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let i := hSlot q
    let pos := pos + 1
    let (w, acc, miss) :=
      if w[3 * hSlot q]! == hG q then
        let v := w[3 * i + 2]!
        let k := w[3 * i + 1]!
        (w.set! (3 * i + 2) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (w, acc, miss + 1)
    probeLoop n live hs0 k w r acc miss pos


def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      -- Slot 0 is a hole, so that `0` can mean "no slot" in the free list.
      ⟨(((Array.emptyWithCapacity (3 * n + 3)).push 0).push 0).push 0,
        (Array.emptyWithCapacity (n + 1)).push 0,
        freeHead, 1, Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos,
        key⟩
    | 2 => Id.run do
      let mut w := w; let mut links := links; let mut freeHead := freeHead; let mut slots := slots
      let mut hs0 := hs0; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let v := mkVal r
        let h ←
          if freeHead == 0 then
            let i := slots
            slots := slots + 1
            links := links.push 0
            w := ((w.push 1).push key).push v
            pure (hMk i 1)
          else
            let i := freeHead
            let g := w[3 * i]!
            freeHead := links[i]!
            links := links.set! i 0
            w := (w.set! (3 * i + 1) key).set! (3 * i + 2) v
            pure (hMk i g)
        hs0 := hs0.push h
        live := live.push h
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:n] do
        let p := live[perm[j]!]!
        let i := hSlot p
        pos := pos + 1
        if w[3 * i]! == hG p then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          acc := acc + pos
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut w := w; let mut links := links; let mut freeHead := freeHead
      let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let j := pick r live.size
        let h := live[j]!
        let i := hSlot h
        let g := w[3 * i]!
        if g == hG h then
          w := w.set! (3 * i) (g + 1); links := links.set! i freeHead; freeHead := i
        live := swapRemove live j
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let p := hs0[perm[j]!]!
        let i := hSlot p
        let g := w[3 * i]!
        pos := pos + 1
        if g == hG p then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          miss := miss + 1
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut w := w; let mut links := links; let mut freeHead := freeHead; let mut slots := slots
      let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        let v := mkVal r
        let h ←
          if freeHead == 0 then
            let i := slots
            slots := slots + 1
            links := links.push 0
            w := ((w.push 1).push key).push v
            pure (hMk i 1)
          else
            let i := freeHead
            let g := w[3 * i]!
            freeHead := links[i]!
            links := links.set! i 0
            w := (w.set! (3 * i + 1) key).set! (3 * i + 2) v
            pure (hMk i g)
        live := live.push h
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut w := w; let mut links := links; let mut freeHead := freeHead; let mut slots := slots
      let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let j := pick r live.size
          let h := live[j]!
          let i := hSlot h
          let g := w[3 * i]!
          if g == hG h then
            w := w.set! (3 * i) (g + 1); links := links.set! i freeHead; freeHead := i
          live := swapRemove live j
        for _ in [:churnPer n] do
          key := key + 1
          r := step r
          let v := mkVal r
          let h ←
            if freeHead == 0 then
              let i := slots
              slots := slots + 1
              links := links.push 0
              w := ((w.push 1).push key).push v
              pure (hMk i 1)
            else
              let i := freeHead
              let g := w[3 * i]!
              freeHead := links[i]!
              links := links.set! i 0
              w := (w.set! (3 * i + 1) key).set! (3 * i + 2) v
              pure (hMk i g)
          live := live.push h
        let (w', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) w r acc miss pos
        w := w'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut pos := pos
      for j in [:live.size] do
        let p := live[j]!
        let i := hSlot p
        pos := pos + 1
        if w[3 * i]! == hG p then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          acc := acc + pos
      return ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨w, links, freeHead, slots, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end Arena1L

/-! ## An array of tombstones, which never reuses anything

The naive writing: `Array (Option Rec)`, a handle is an index, a deletion writes `none` and the
slot is never handed out again. It needs no generation and it recognises a stale handle perfectly,
because an index is handed out once, and it is O(1) in every phase — so it is the floor under what
a generation and a free list cost, and the reminder of what this workload is too short to punish.

Being O(1) everywhere does not by itself make it quick, and that is worth having measured. Over
the eight phases at n = 10⁶, with `churn-null` subtracted (medians of 7 processes,
`taskset -c 2`), **this** writing costs 1.53 times `churn-gen`: its two heap cells per live entry
are paid in `fill` and `refill`, read back through a pointer chase in every probing phase, and
freed in `drop`, where it is the second slowest contestant in the table. `churn-tomb-flat`, the
same structure with the `Option` and the record gone, costs 0.64 times `churn-gen` and is the
quickest contestant there is here — which is the honest shape of this row: what a tombstone array
costs is a memory question, and this benchmark's eight phases are too short to charge it. The array
grows with the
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
allocations over `churn-null` for 50,000 deletions and its `mixed` pays 100,000 more than
`churn-gen`'s, which is the two cells of each of its 50,000 insertions and nothing for the
write backs. -/
@[inline] def bump (slots : Array (Option Rec)) (i : Nat) (v : UInt32) : Array (Option Rec) :=
  slots.modify i fun o => match o with
    | some rc => some { rc with value := v + 1 }
    | none => none

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Array (Option Rec) → UInt64 → UInt64 → UInt64 → UInt64 →
      Array (Option Rec) × UInt64 × UInt64 × UInt64 × UInt64
  | 0, slots, r, acc, miss, pos => (slots, r, acc, miss, pos)
  | k + 1, slots, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let (slots, acc, miss) :=
      match slots[p]! with
      | some rc => (bump slots p rc.value, acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64, miss)
      | none => (slots, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let (slots, acc, miss) :=
      match slots[q]! with
      | some rc => (bump slots q rc.value, acc + (rc.value.toUInt64 + 1) * pos + rc.key.toUInt64, miss)
      | none => (slots, acc, miss + 1)
    probeLoop n live hs0 k slots r acc miss pos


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
      let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let h := slots.size
        slots := slots.push (some ⟨key, mkVal r⟩)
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
      let mut slots := slots; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        live := live.push slots.size
        slots := slots.push (some ⟨key, mkVal r⟩)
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
          r := step r
          live := live.push slots.size
          slots := slots.push (some ⟨key, mkVal r⟩)
        let (slots', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) slots r acc miss pos
        slots := slots'; r := r'; acc := acc'; miss := miss'; pos := pos'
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

/-! ## The tombstone array, flat

The tuned tier of the tombstone column: the same structure — a handle is an index, a deletion marks
the slot, no slot is ever handed out twice — with the `Option` and the record gone. Slot `i` is
three words of one `Array UInt32`: `w[3i]` is `1` while the slot is live and `0` once it is not,
`w[3i+1]` is the key and `w[3i+2]` the value. A live object is no heap cell at all, where
`churn-tomb`'s is two, and a probe reads three adjacent words — the same 24-byte slot
`churn-arena1l` has, so one cache line for two slots in three and two for the third.

**It is general.** The liveness word is its own word, so the key and the value may be any
`UInt32` — there is no "`0` means dead" sentinel that would need a value the data never takes, and
nothing is packed, so no field is bounded. That is the difference from the arenas: this one is
`churn-arena1l` with the generation replaced by a one-bit flag, the free list deleted and the reuse
path deleted, which is the whole of what a tombstone array is. Its array still grows with every
insertion ever made and not with the live set — `2n` slots here for a live set of `n` — and it is
reserved for `n` slots like everyone else's, paying one doubling when it passes that.

What it still cannot do is hand a slot back out: a stale handle is recognised because the index is
never reused, and the memory is held for the life of the program. That is the axis the arena and
this library pay a generation for.
-/

namespace TombFlat

structure St where
  /-- Slot `i` is `w[3i]` (live: `1` or `0`), `w[3i+1]` (key), `w[3i+2]` (value). -/
  w : Array UInt32
  /-- The number of slots ever made, which is the next handle. -/
  cnt : Nat
  hs0 : Array Nat
  live : Array Nat
  perm : Array Nat
  r : UInt64
  acc : UInt64
  miss : UInt64
  pos : UInt64
  key : UInt32

def St.init : St := ⟨#[], 0, #[], #[], #[], seed, 0, 0, 0, 0⟩

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → Array UInt32 → UInt64 → UInt64 → UInt64 → UInt64 →
      Array UInt32 × UInt64 × UInt64 × UInt64 × UInt64
  | 0, w, r, acc, miss, pos => (w, r, acc, miss, pos)
  | k + 1, w, r, acc, miss, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let i := p
    let pos := pos + 1
    let (w, acc, miss) :=
      if w[3 * p]! == 1 then
        let v := w[3 * i + 2]!
        let k := w[3 * i + 1]!
        (w.set! (3 * i + 2) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (w, acc, miss + 1)
    let r := step r
    let q := hs0[pick r n]!
    let i := q
    let pos := pos + 1
    let (w, acc, miss) :=
      if w[3 * q]! == 1 then
        let v := w[3 * i + 2]!
        let k := w[3 * i + 1]!
        (w.set! (3 * i + 2) (v + 1), acc + (v.toUInt64 + 1) * pos + k.toUInt64, miss)
      else (w, acc, miss + 1)
    probeLoop n live hs0 k w r acc miss pos


def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Array.emptyWithCapacity (3 * n), 0, Array.emptyWithCapacity n, Array.emptyWithCapacity n,
        perm, r, acc, miss, pos, key⟩
    | 2 => Id.run do
      let mut w := w; let mut cnt := cnt
      let mut hs0 := hs0; let mut live := live; let mut key := key; let mut r := r
      for _ in [:n] do
        key := key + 1
        r := step r
        let h := cnt
        w := ((w.push 1).push key).push (mkVal r)
        cnt := cnt + 1
        hs0 := hs0.push h
        live := live.push h
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 3 => Id.run do
      -- `miss` cannot move here, every handle in `live` is live; the branch is what reading the
      -- liveness word costs, and `churn-tomb` reads an `Option` in the same place.
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let i := live[perm[j]!]!
        pos := pos + 1
        if w[3 * i]! == 1 then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          miss := miss + 1
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 4 => Id.run do
      let mut w := w; let mut live := live; let mut r := r
      for _ in [:n / 2] do
        r := step r
        let j := pick r live.size
        w := w.set! (3 * live[j]!) 0
        live := swapRemove live j
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 5 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:n] do
        let i := hs0[perm[j]!]!
        pos := pos + 1
        if w[3 * i]! == 1 then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          miss := miss + 1
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 6 => Id.run do
      let mut w := w; let mut cnt := cnt
      let mut live := live; let mut key := key; let mut r := r
      for _ in [:n / 2] do
        key := key + 1
        r := step r
        live := live.push cnt
        w := ((w.push 1).push key).push (mkVal r)
        cnt := cnt + 1
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 7 => Id.run do
      let mut w := w; let mut cnt := cnt
      let mut live := live; let mut r := r
      let mut acc := acc; let mut miss := miss; let mut pos := pos; let mut key := key
      for _ in [:rounds] do
        for _ in [:churnPer n] do
          r := step r
          let j := pick r live.size
          w := w.set! (3 * live[j]!) 0
          live := swapRemove live j
        for _ in [:churnPer n] do
          key := key + 1
          r := step r
          live := live.push cnt
          w := ((w.push 1).push key).push (mkVal r)
          cnt := cnt + 1
        let (w', r', acc', miss', pos') := probeLoop n live hs0 (probePairs n) w r acc miss pos
        w := w'; r := r'; acc := acc'; miss := miss'; pos := pos'
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | 8 => Id.run do
      let mut acc := acc; let mut miss := miss; let mut pos := pos
      for j in [:live.size] do
        let i := live[j]!
        pos := pos + 1
        if w[3 * i]! == 1 then
          acc := acc + (w[3 * i + 2]!.toUInt64 + 1) * pos + w[3 * i + 1]!.toUInt64
        else
          miss := miss + 1
      return ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩
    | _ => ⟨w, cnt, hs0, live, perm, r, acc, miss, pos, key⟩

def St.ck (st : St) : UInt64 := finish st.acc st.miss st.pos st.live.size

end TombFlat

/-! ## The driver alone

The same loops with every store operation taken out: the generator, the two handle tables, the
swap-removes and the checksum arithmetic. Subtract a phase of this from the same phase of a
contestant to get what the structure cost.

Three deliberate differences. Two of them make this a *lower* bound on the driver rather than an
estimate of it:

* nothing is ever dead, so the liveness branch of `stale` and `mixed` is missing.
* an insertion takes the generator's `step` but not the shift that turns it into a value, because
  there is nowhere to put a value. The `step` has to be here: it is what keeps the generator in the
  same state as a contestant's, so that the deletions and probes that follow pick the same indices.

One points the other way, and did not use to say so: there is no value to accumulate, so the handle
stands in for the key and the probe counter for the value, and the handle's `Nat.toUInt64` is a
conversion where a contestant's `UInt32.toUInt64` is a free zero-extension. That makes `churn-null`
a little *bigger* than the driver it stands for, so subtracting it takes a little too much off every
contestant. It is small beside the two above and it is not in the same direction as them.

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

/-- The `mixed` phase's probe-and-write loop as a tail recursion, so that the `UInt64`s it carries
are parameters and stay unboxed from one probe pair to the next (a `for` boxes them). -/
def probeLoop (n : Nat) (live hs0 : Array Nat) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 × UInt64 × UInt64
  | 0, r, acc, pos => (r, acc, pos)
  | k + 1, r, acc, pos =>
    let r := step r
    let p := live[pick r live.size]!
    let pos := pos + 1
    let acc := acc + (pos + 1) * pos + p.toUInt64
    let r := step r
    let q := hs0[pick r n]!
    let pos := pos + 1
    let acc := acc + (pos + 1) * pos + q.toUInt64
    probeLoop n live hs0 k r acc pos


def phase (n ph : Nat) (st : St) : St :=
  match st with
  | ⟨hs0, live, perm, r, acc, miss, pos, id⟩ =>
    match ph with
    | 1 =>
      let (perm, r) := mkPerm n r
      ⟨Array.emptyWithCapacity n, Array.emptyWithCapacity n, perm, r, acc, miss, pos, id⟩
    | 2 => Id.run do
      let mut hs0 := hs0; let mut live := live; let mut id := id; let mut r := r
      for _ in [:n] do
        -- The `step` an insertion's value comes off, so that the generator is in the same state
        -- here as in a contestant and the deletions and probes that follow pick the same indices.
        -- The shift that turns it into the value is not here: there is nowhere to put the value.
        r := step r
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
      let mut live := live; let mut id := id; let mut r := r
      for _ in [:n / 2] do
        r := step r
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
          r := step r
          live := live.push id
          id := id + 1
        let (r', acc', pos') := probeLoop n live hs0 (probePairs n) r acc pos
        r := r'; acc := acc'; pos := pos'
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

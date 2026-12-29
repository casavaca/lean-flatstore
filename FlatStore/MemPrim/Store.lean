import FlatStore.MemPrim.Bits
import FlatStore.Schema.Class

/-!
# The slot map, written once

One definition per operation, in `Nat` arithmetic on `Mem`, with the layout a machine uses: per
size class a header memory of one word per slot and a field memory of `slotWidth` words per slot,
slots contiguous. This is both what runs and what the laws of `Spec.lean` are proved about: there
is no second definition and no refinement.

The schema comes from `Schema/Class.lean` — kinds, fields, field codecs, size classes and slot
widths.
-/

namespace FlatStore
namespace MemPrim
open Schema

variable {K : Type} [Schema K]

/-- One class's table. `next` is the first slot never used; `freeHead` is the first free slot, or
`0` when the free list is empty.

Slot `0` is retired before the table is used, so no slot a caller can reach is numbered `0`. That
is what lets `0` stand for *none* in the three places one is needed: `freeHead`, a dead header's
link, and a back-pointer. -/
structure Table where
  hdr : Mem
  fld : Mem
  next : Nat
  freeHead : Nat

/-- A table whose one slot, slot `0`, is retired: dead at its last generation, so it is never
alive and never goes on the free list.

Retired rather than left unwritten, because that is the header `freeAt` writes to retire a slot:
slot `0` is then an ordinary slot that was born retired, and a slot below `next` that is neither
alive nor on the free list stays one case rather than two. -/
def Table.empty : Table := ⟨Mem.empty.write 0 (deadHdr 0 maxGen), Mem.empty, 1, 0⟩

instance : Inhabited Table := ⟨Table.empty⟩

/-- `Table.empty`, with the two memories of a table of `objs` slots of `w` field words allocated
already: `objs + 1` header words, one per slot and one for the retired slot `0`, and
`(objs + 1) * w` field words, which is what the slots `1 … objs` reach.

It **is** `Table.empty` (`withCapacity_eq_empty`), so a store built from it keeps every law it
had. `w` is a parameter because a table does not know its size class; `Store.withCapacity` passes
the schema's `slotWidth`. -/
def Table.withCapacity (objs w : Nat) : Table :=
  ⟨(Mem.emptyWithCapacity (objs + 1)).write 0 (deadHdr 0 maxGen),
    Mem.emptyWithCapacity ((objs + 1) * w), 1, 0⟩

@[simp] theorem Table.withCapacity_eq_empty (objs w : Nat) :
    Table.withCapacity objs w = Table.empty := by
  simp [Table.withCapacity, Table.empty]

/-- A class number is below `numCls + 1`: the index of a class's table in `Store.tabs`, which has
one more entry than there are classes. -/
theorem ixLt (c : Fin numCls) : c.val < numCls + 1 := Nat.lt_succ_of_lt c.isLt

/-- A slot map: one table per size class, and after them one entry that is the **heap** (see
`Store.heapIx`). The number of entries is in the type, so reading a class's table is an array read
with no bounds check and no panic branch.

The heap is an entry of this vector, and not a field of the structure, because a structure with
one field is erased by the compiler: `Store` is then a bare `Array Table` and an operation builds
no store object. A second field was measured at +7.7% instructions on `gen`. -/
structure Store (K : Type) [Schema K] where
  tabs : Vector Table (numCls + 1)

/-- The index of the heap in `Store.tabs`: the entry after the last class. -/
abbrev Store.heapIx : Nat := numCls

theorem Store.heapIx_lt : Store.heapIx < numCls + 1 := Nat.lt_succ_self _

/-- The table that holds a heap with no block: both memories empty and the top `1`.

It is not `Table.empty`, whose header memory holds the retired header of slot `0`. The heap's
header memory is its table of free-list heads (`Store.heapHead`), so a non-zero word `0` there
would be read as a first free block of class `0` at an address no `vmalloc` ever handed out. -/
def Table.heapEmpty : Table := ⟨Mem.empty, Mem.empty, 1, 0⟩

/-- A slot map with no objects and a heap with no block. -/
def Store.empty : Store K :=
  ⟨(Vector.replicate (numCls + 1) Table.empty).set Store.heapIx Table.heapEmpty Store.heapIx_lt⟩

instance : Inhabited (Store K) := ⟨Store.empty⟩

/-- `st` with the table of `k`'s size class replaced by an empty one that has room for `n` objects
of kind `k` allocated already.

It is a *replacement* and not an enlargement: a capacity can only be asked for when an array is
born, so there is nothing this can do for a table that already holds objects. What it is for is
`Store.withCapacity` below, which starts from `Store.empty`. -/
def Store.reserve (st : Store K) (k : K) (n : Nat) : Store K :=
  ⟨st.tabs.set (cls k).val (Table.withCapacity n (slotWidth k)) (ixLt (cls k))⟩

@[simp] theorem Store.reserve_empty (k : K) (n : Nat) :
    (Store.empty : Store K).reserve k n = Store.empty := by
  refine congrArg _ (Vector.ext fun i hi => ?_)
  simp only [Store.empty, Table.withCapacity_eq_empty, Vector.getElem_set, Vector.getElem_replicate]
  have hc := (cls k).isLt
  have hh : Store.heapIx = numCls := rfl
  split <;> split <;> first | rfl | (exfalso; omega)

/-- A slot map with no objects and room for the ones `caps` names: an entry `(k, n)` asks for room
for `n` objects of kind `k`'s **size class**.

It **is** `Store.empty` (`withCapacity_eq_empty`), so nothing that is proved about a store built
from it needs a word about capacity.

Per class and not per kind, because a table is per class: two kinds of one class share the slots,
so their rooms are one room, and an entry for the second overwrites the entry for the first rather
than adding to it. `slot_schema` generates a `withCapacity` that sums the counts of the kinds of a
class and passes one entry per class, which is what a caller writing this list by hand has to do
too. -/
def Store.withCapacity (caps : List (K × Nat)) : Store K :=
  caps.foldl (fun st kn => st.reserve kn.1 kn.2) Store.empty

@[simp] theorem Store.withCapacity_eq_empty (caps : List (K × Nat)) :
    Store.withCapacity caps = (Store.empty : Store K) := by
  show caps.foldl _ (Store.empty : Store K) = Store.empty
  induction caps with
  | nil => rfl
  | cons kn caps ih => rw [List.foldl_cons, Store.reserve_empty]; exact ih

@[inline] def Store.tab (st : Store K) (c : Fin numCls) : Table := st.tabs[c.val]'(ixLt c)

/-- The vector with `Table.empty` where the table of class `c` was.

⚠️ This is a workaround for the compiler. What a write means is `tabs.modify c.val f`, and that is
what `Store.modifyTab` should say; `Store.allocW` likewise. It is written as a read, this call and
a `set` because `Vector.modify`, compiled, allocates a new table on every write and frees the old
one, and this does not. Measured on `gen` at n = 10⁶: 3.049·10⁹ instructions with `clearTab` in
both places, 3.377·10⁹ with `Vector.modify` in `modifyTab`, 3.216·10⁹ with a plain `set` in
`allocW`, 3.543·10⁹ with both — 328 instructions per object for the first, at any n. When
`Vector.modify` reuses the cell, write both with it and delete this definition; `modifyTab_eq` and
`alloc_eq` are the only proofs that name it. `scripts/check-reuse.sh` is what notices if this stops
working.

Out of line, and with the table itself passed in and read for nothing: that is what lets a write
reuse the table's cell instead of allocating a new one.

The compiler frees the cell of a value it has taken apart so that the next allocation of the same
shape can have it, and it frees the cell at the last place the value is read. A call that does not
name the table is not such a place, so without this parameter the cell is freed while the vector
still holds the table — the cell is then shared, the reuse fails, and every write allocates a table
and frees the old one. Named here, the cell is freed after the slot has been cleared, and the table
the caller holds is the only reference to it. That is the whole difference from `Vector.modify`,
which clears the slot too, when compiled, and has its cell freed before the clearing.

Clearing the slot is worth far more than where the cell is freed. Written back with no clearing,
the table stays shared, so the memories inside it are shared too and each field write copies one:
a ring is quadratic, 10.6·10⁹ instructions at n = 10⁴ and 1.04·10¹² at n = 10⁵ against 0.21·10⁹
and 0.47·10⁹ here.

The parameter has to be read for the compiler to keep it, and a guard that is true whatever the
table holds is how it is read. The read has to be one the compiler cannot see through, or it
removes the parameter again: an address of `c.val + t.next * 0` is folded to `c.val` and the
parameter goes with it.

`clearTab` is `irreducible` because of that guard: unfolding it reaches the write only through a
comparison of two copies of a whole table field, and anything that tries to evaluate the condition
— a `decide`, an `rfl` — evaluates the operations the table was built by instead of stopping.
`clearTab_eq` is the equation, and nothing below needs any more than that. -/
@[noinline] def clearTab (tabs : Vector Table (numCls + 1)) (i : Nat) (h : i < numCls + 1)
    (t : @& Table) : Vector Table (numCls + 1) :=
  if t.next == t.next then tabs.set i Table.empty h else tabs

theorem clearTab_eq (tabs : Vector Table (numCls + 1)) (i : Nat) (h : i < numCls + 1) (t : Table) :
    clearTab tabs i h t = tabs.set i Table.empty h := by
  simp [clearTab]

attribute [irreducible] clearTab

/-- Replace the table of class `c`. The table is taken out of the vector before `f` runs, so the
memories inside it are not shared and the write is in place; the second write to the vector
overwrites the `Table.empty` the first left, which `modifyTab_eq` says.

This is `tabs.modify c.val f` written out, and it is written out only because of the compiler:
see `clearTab`. -/
@[inline] def Store.modifyTab (st : Store K) (c : Fin numCls) (f : Table → Table) : Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[c.val]'(ixLt c)
    let tabs := clearTab tabs c.val (ixLt c) t
    ⟨tabs.set c.val (f t) (ixLt c)⟩

/-! ## Reading -/

/-- The header word a live slot of kind number `kd` at the generation of `r` holds.

Built in one machine word and converted once, which is what `hdrAt_eq` says. Both parts fit a
word whatever `r` is: `% 2 ^ 19` bounds the generation, and the kind number is below `2^31` — the
bound every schema proves as `kindIdx_lt` — which the guard tests, leaving the word below `2^51`.
The guard is written as a shift against a small power because a `Nat` constant of `2^31` or more is
not a tagged constant but a heap value with a once-check, which would cost more than it saves. -/
@[inline] def hdrAt (kd r : Nat) : Nat :=
  if kd >>> 20 < 2 ^ 11 then
    (r.toUInt64 % (2 ^ 19 : Nat).toUInt64 + (2 ^ 19 : Nat).toUInt64
      + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64).toNat
  else mkHdr kd (genOf r)

theorem hdrAt_eq (kd r : Nat) : hdrAt kd r = mkHdr kd (genOf r) := by
  unfold hdrAt
  split
  case isFalse => rfl
  case isTrue h =>
    simp only [genOf_eq]; unfold mkHdr
    u64_omega

/-- `aliveRaw` for a pointer that is not a machine word, out of line: no memory hands one out. -/
@[noinline] def aliveRawSlow (t : @& Table) (kd r : Nat) : Bool :=
  t.hdr.read (slotOf r) == mkHdr kd (genOf r)

/-- `aliveRaw` below, with the slot number already a machine word.

The header the pointer asks for is built as a word and compared with the word in the memory, so
neither is ever a `Nat`. A header is unbounded in the logic, because it holds a kind number or a
free list link; `Mem.eqAtU64_eq` is what makes the word compare exact all the same. The guard is
`hdrAt`'s, and is a constant for every schema. -/
@[inline] def aliveRawU (t : Table) (kd : Nat) (u : USize) (r : Nat) : Bool :=
  if kd >>> 20 < 2 ^ 11 then
    t.hdr.eqAtU64 (slotOfU u) (u.toUInt64 % (2 ^ 19 : Nat).toUInt64 + (2 ^ 19 : Nat).toUInt64
      + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64)
  else aliveRawSlow t kd r

/-- Whether slot `slotOf r` of this table holds an object of kind number `kd` at `r`'s
generation. A pointer whose slot was never used reads a zero header, which is not alive. -/
@[inline] def aliveRaw (t : Table) (kd r : Nat) : Bool :=
  let u := r.toUSize
  if u.toNat = r then aliveRawU t kd u r else aliveRawSlow t kd r

private theorem aliveRawU_eq' (t : Table) (kd : Nat) {u : USize} {r : Nat} (h : u.toNat = r) :
    aliveRawU t kd u r = (t.hdr.read (slotOf r) == mkHdr kd (genOf r)) := by
  unfold aliveRawU
  split
  · rename_i hk
    have hu : u.toUInt64 = r.toUInt64 := by
      rw [← h]; apply UInt64.toNat_inj.mp
      rw [USize.toNat_toUInt64, Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact (Nat.mod_eq_of_lt (by have := u.toUInt64.toNat_lt; simpa using this)).symm
    rw [hu, Mem.eqAtU64_eq, slotOfU_toNat h, ← hdrAt_eq, hdrAt, ite_eq_left hk]
  · rfl

theorem aliveRaw_eq (t : Table) (kd r : Nat) :
    aliveRaw t kd r = (t.hdr.read (slotOf r) == mkHdr kd (genOf r)) := by
  simp only [aliveRaw]
  split
  · rename_i h; exact aliveRawU_eq' t kd h
  · rfl

theorem aliveRawU_eq (t : Table) (kd : Nat) {u : USize} {r : Nat} (h : u.toNat = r) :
    aliveRawU t kd u r = aliveRaw t kd r := by
  rw [aliveRawU_eq' t kd h, aliveRaw_eq]

/-- Whether `p` points at a live object. -/
@[inline] def Store.alive (st : Store K) {k : K} (p : Ptr k) : Bool :=
  aliveRaw (st.tab (cls k)) (kindIdx k) p.raw

/-- The address of the first word of slot `s` in a table of slot width `w`.

A caller that already has the slot number — `claim` hands it out — computes the address from it
rather than from a pointer, which saves taking the slot back out of the pointer. -/
@[inline] def baseOf (w s : Nat) : Nat := s * w

/-- The address of the first word of the slot of `r` in a table of slot width `w`.

Every address in that slot is this plus a field's index, so a run of field accesses computes it
once rather than once per field: that is a shift and a multiply saved per field. -/
@[inline] def slotBase (w r : Nat) : Nat := slotOf r * w

theorem slotBase_eq (w r : Nat) : slotBase w r = slotOf r * w := rfl

/-- The address of word `j` of the slot of `r`. -/
@[inline] def off (w r j : Nat) : Nat := slotBase w r + j

/-- The address of the first word of the slot of the pointer `u` in a table of slot width `w`, in
a register: a shift and a multiply, under the caller's one guard that `u` is the pointer.

`baseOfU_toNat` and `baseOfU_add_toNat` are what the guard buys: the word is the `Nat` address, and
so is the word plus any offset inside the slot. -/
@[inline] def baseOfU (w : Nat) (u : USize) : USize := slotOfU u * w.toUSize

theorem baseOfU_toNat {w : Nat} {u : USize} {r : Nat} (hw : w < 2 ^ 16) (h : u.toNat = r) :
    (baseOfU w u).toNat = slotBase w r := by
  have hr : r < USize.size := h ▸ u.toNat_lt_size
  have h1 := USize.le_size
  have h2 : USize.size = 2 ^ System.Platform.numBits := rfl
  have hb := slot_mul_lt (r := r) hw
  unfold baseOfU
  rw [USize.toNat_mul, slotOfU_toNat h, toNat_toUSize_small _ (by omega), slotBase_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem baseOfU_add_toNat {w j : Nat} {u : USize} {r : Nat} (hw : w < 2 ^ 16) (hj : j < 2 ^ 16)
    (h : u.toNat = r) : (baseOfU w u + j.toUSize).toNat = slotBase w r + j := by
  have hr : r < USize.size := h ▸ u.toNat_lt_size
  have h1 := USize.le_size
  have h2 : USize.size = 2 ^ System.Platform.numBits := rfl
  have hb := slot_mul_lt (r := r) hw
  rw [USize.toNat_add, baseOfU_toNat hw h, toNat_toUSize_small _ (by omega), slotBase_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The words of field `f` of the object `r`, as the memory holds them.

The words are the codec's `Nat` words, not its `UInt64` words: a pointer field holds a whole `Nat`
and so reads back the pointer that was written, whatever its size, which is what lets the laws
below hold with no bound on a field's value. -/
@[inline] def readF (t : Table) (base : Nat) {k : K} (f : Field k) : Fin (codec f).words → Nat :=
  fun i => t.fld.read (base + (index f + i))

/-- The words of field `f` of the object at `base`, as machine words.

A field whose type is not `wide` — every type but a pointer's — is read back from the low 64 bits
of its words alone, which `FieldCodec.decN_mod` states, so reading those words as words and
decoding with `decW` gives the same value as reading them as `Nat`s and decoding with `decN`.
`readFU_eq` is that equality. It holds for every memory, with no bound on what the words hold:
the two sides agree because `decN` of a non-wide codec factors through `% 2 ^ 64`. -/
@[inline] def readFU (t : Table) (base : Nat) {k : K} (f : Field k) :
    Fin (codec f).words → UInt64 :=
  fun i => t.fld.readU64 (base + (index f + i))

theorem readFU_eq (t : Table) (base : Nat) {k : K} (f : Field k)
    (hw : (codec f).wide = false) :
    (codec f).decW (readFU t base f) = (codec f).decN (readF t base f) := by
  rw [(codec f).decW_eq, (codec f).decN_mod hw (readF t base f)]
  congr 1

/-- The value of field `f` of the object at `base`: as words when the type is not `wide`, which
is every type but a pointer's, and as `Nat`s when it is. -/
@[inline] def valAt (t : Table) (base : Nat) {k : K} (f : Field k) : Ty f :=
  if _hw : (codec f).wide = false then (codec f).decW (readFU t base f)
  else (codec f).decN (readF t base f)

theorem valAt_eq (t : Table) (base : Nat) {k : K} (f : Field k) :
    valAt t base f = (codec f).decN (readF t base f) := by
  unfold valAt
  split
  case isTrue hw => exact readFU_eq t base f hw
  case isFalse => rfl

/-! ### The same reads off a machine-word address

`readFAt`, `readFUAt` and `valAtU` are `readF`, `readFU` and `valAt` with the slot address a
machine word. Each one's `_eq` says it is the `Nat` version at the address the word is, so nothing
below is reproved and no law gains a hypothesis. -/

@[inline] def readFAt (t : Table) (base : USize) {k : K} (f : Field k) :
    Fin (codec f).words → Nat :=
  fun i => t.fld.readAt (base + (index f + i.val).toUSize)

@[inline] def readFUAt (t : Table) (base : USize) {k : K} (f : Field k) :
    Fin (codec f).words → UInt64 :=
  fun i => t.fld.readAtU64 (base + (index f + i.val).toUSize)

@[inline] def valAtU (t : Table) (base : USize) {k : K} (f : Field k) : Ty f :=
  if _hw : (codec f).wide = false then (codec f).decW (readFUAt t base f)
  else (codec f).decN (readFAt t base f)

private theorem field_end_lt {k : K} (f : Field k) :
    index f + (codec f).words < 2 ^ 16 :=
  Nat.lt_of_le_of_lt (index_fit f) (slotWidth_lt k)

/-- A word of a field is inside the slot, so its offset is below a slot width. -/
theorem index_add_lt {k : K} (f : Field k) (i : Fin (codec f).words) :
    index f + i.val < 2 ^ 16 :=
  Nat.lt_trans (Nat.add_lt_add_left i.isLt _) (field_end_lt f)

theorem readFAt_eq (t : Table) {k : K} (f : Field k) {u : USize} {r : Nat} (h : u.toNat = r) :
    readFAt t (baseOfU (slotWidth k) u) f = readF t (slotBase (slotWidth k) r) f := by
  funext i
  unfold readFAt readF
  rw [Mem.readAt_eq, baseOfU_add_toNat (slotWidth_lt k) (index_add_lt f i) h]

theorem readFUAt_eq (t : Table) {k : K} (f : Field k) {u : USize} {r : Nat} (h : u.toNat = r) :
    readFUAt t (baseOfU (slotWidth k) u) f = readFU t (slotBase (slotWidth k) r) f := by
  funext i
  unfold readFUAt readFU
  rw [Mem.readAtU64_eq, baseOfU_add_toNat (slotWidth_lt k) (index_add_lt f i) h]

theorem valAtU_eq (t : Table) {k : K} (f : Field k) {u : USize} {r : Nat} (h : u.toNat = r) :
    valAtU t (baseOfU (slotWidth k) u) f = valAt t (slotBase (slotWidth k) r) f := by
  simp only [valAtU, valAt, readFUAt_eq t f h, readFAt_eq t f h]

/-- The field `f` of the object `p`, off a pointer already known to be a machine word. -/
@[inline] def Store.getFast (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (u : USize) (_h : u.toNat = p.raw) : Ty f :=
  let t := st.tab (cls k)
  if aliveRawU t (kindIdx k) u p.raw then valAtU t (baseOfU (slotWidth k) u) f
  else dflt f

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`.

The address is guarded once, as `get2` guards it: a pointer that is a machine word has its header
address and its field address computed in registers. -/
@[inline] def Store.get (st : Store K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.getFast p f u h
  else if st.alive p then valAt (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f
  else dflt f

theorem Store.get_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) :
    st.get p f =
      if st.alive p then (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f)
      else dflt f := by
  simp only [Store.get, Store.getFast, Store.alive]
  split
  · rename_i h
    rw [aliveRawU_eq _ _ h, valAtU_eq _ _ h, valAt_eq]
    rfl
  · rw [valAt_eq]

/-- `get` for a pointer known to be alive: it does not test liveness. The address is guarded once,
as `get` guards it. -/
@[inline] def Store.getA (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (_h : st.alive p) : Ty f :=
  let u := p.raw.toUSize
  if u.toNat = p.raw then valAtU (st.tab (cls k)) (baseOfU (slotWidth k) u) f
  else valAt (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f

theorem Store.getA_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f) := by
  simp only [Store.getA]
  split
  · rename_i hu; rw [valAtU_eq _ _ hu, valAt_eq]
  · rw [valAt_eq]

theorem Store.getA_eq_get' (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = st.get p f := by
  rw [Store.getA_eq, Store.get_eq]
  simp [h]

/-- Two fields of one object off a pointer already known to be a machine word: the slot number,
the header address and both field addresses are computed in registers. -/
@[inline] def Store.get2Fast (st : Store K) {k : K} (p : Ptr k) (f g : Field k)
    (u : USize) (_h : u.toNat = p.raw) : Ty f × Ty g :=
  let t := st.tab (cls k)
  if aliveRawU t (kindIdx k) u p.raw then
    let b := baseOfU (slotWidth k) u
    (valAtU t b f, valAtU t b g)
  else (dflt f, dflt g)

theorem Store.get2Fast_eq (st : Store K) {k : K} (p : Ptr k) (f g : Field k)
    (u : USize) (h : u.toNat = p.raw) :
    st.get2Fast p f g u h = (st.get p f, st.get p g) := by
  simp only [Store.get2Fast, Store.get_eq, Store.alive]
  rw [aliveRawU_eq _ _ h]
  split <;> simp_all [valAtU_eq _ _ h, valAt_eq]

/-- Two fields of one object, read with one liveness check.

The check is a read of the header memory, so a pointer whose fields are read one at a time pays
one such read per field: `get2` reads the header once and both fields off the same table and the
same slot address. `get2_eq` says it is the pair of `get`s, so no law has to be reproved for it —
a dead pointer still reads the defaults, which is why there is no liveness argument to supply.

The address is guarded once as well: a pointer that is a machine word goes down `get2Fast`, where
no address is ever a `Nat`, and one that is not — at or above `2 ^ 64`, which no memory can hand
out — takes the `Nat` path below. -/
@[inline] def Store.get2 (st : Store K) {k : K} (p : Ptr k) (f g : Field k) : Ty f × Ty g :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.get2Fast p f g u h
  else
    let t := st.tab (cls k)
    if aliveRaw t (kindIdx k) p.raw then
      let b := slotBase (slotWidth k) p.raw
      (valAt t b f, valAt t b g)
    else (dflt f, dflt g)

theorem Store.get2_eq (st : Store K) {k : K} (p : Ptr k) (f g : Field k) :
    st.get2 p f g = (st.get p f, st.get p g) := by
  simp only [Store.get2]
  split
  · rename_i h; exact Store.get2Fast_eq st p f g _ h
  · simp only [Store.get_eq, Store.alive]
    split <;> simp_all [valAt_eq]

/-! ## Writing -/

/-- One word of a field.

A field whose words can reach `2^64` — only a pointer's can — goes in as a `Nat`, which is
stored as it is even when it no longer fits a word, rather than as a truncated pointer that reads
back as another one. Every other word goes in as the word itself, a `UInt64` that is the same
`Nat`. -/
@[inline] def writeOne (m : Mem) (a : Nat) (v : Nat) (wide : Bool) : Mem :=
  if wide then m.write a v else m.writeU64 a v.toUInt64

/-- Write `w i` at address `o + i` for every `i < cnt`, the last word first.

The memory goes into the recursive call through the write, not around it: a parameter that a
function only passes along and returns is compiled as borrowed, and then the caller still holds it
while the write happens, so every write copies the whole memory. -/
@[specialize] def writeRange (m : Mem) (o : Nat) (w : Nat → Nat) (wide : Bool) :
    (cnt : Nat) → Mem
  | 0 => m
  | cnt + 1 => writeRange (writeOne m (o + cnt) (w cnt) wide) o w wide cnt

/-- The words of `v` as a function on every `Nat`, so that a run of writes needs no index proof. -/
@[inline] def wordsOf {k : K} (f : Field k) (v : Ty f) : Nat → Nat :=
  fun i => if h : i < (codec f).words then (codec f).encN v ⟨i, h⟩ else 0

/-- Write the words of field `f` from address `o` on. A field of one word — most of them — is a
single write, with no loop and no closure. -/
@[inline, specialize] def writeField (m : Mem) (o : Nat) {k : K} (f : Field k)
    (v : Ty f) : Mem :=
  if hw : (codec f).words = 1 then
    if _hd : (codec f).wide = false then
      -- A field of one word whose type is not `wide`: the word the codec gives is the `Nat` it
      -- stores (`encW_eq`, whose side condition `encN_lt` discharges), so the value never becomes
      -- a `Nat` on the way in.
      m.writeU64 (o + 0) ((codec f).encW v ⟨0, by omega⟩)
    else writeOne m (o + 0) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide
  else writeRange m o (wordsOf f v) (codec f).wide (codec f).words

/-! ### The same writes to a machine-word address

`writeOneAt`, `writeRangeAt` and `writeFieldAt` are `writeOne`, `writeRange` and `writeField` with
the slot address a machine word. Each one's `_eq` says it is the `Nat` version at the address the
word is, so nothing below is reproved and no law gains a hypothesis.

`writeRangeAt` keeps the field's index out of the base rather than folded into it, the way
`readFAt` does, so that every address it forms is the base plus an offset below a slot width and
`baseOfU_add_toNat` applies to each one. -/

@[inline] def writeOneAt (m : Mem) (a : USize) (v : Nat) (wide : Bool) : Mem :=
  if wide then m.writeAt a v else m.writeAtU64 a v.toUInt64

theorem writeOneAt_eq (m : Mem) (a : USize) (v : Nat) (wide : Bool) :
    writeOneAt m a v wide = writeOne m a.toNat v wide := by
  unfold writeOneAt writeOne
  split <;> simp

@[specialize] def writeRangeAt (m : Mem) (base : USize) (idx : Nat) (w : Nat → Nat)
    (wide : Bool) : (cnt : Nat) → Mem
  | 0 => m
  | cnt + 1 =>
    writeRangeAt (writeOneAt m (base + (idx + cnt).toUSize) (w cnt) wide) base idx w wide cnt

/-- A field's index is an offset inside a slot, so it is below a slot width. -/
theorem index_lt_bound {k : K} (f : Field k) : index f < 2 ^ 16 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (field_end_lt f)

theorem writeRangeAt_eq {w : Nat} {u : USize} {r : Nat} (hw : w < 2 ^ 16) (h : u.toNat = r)
    (idx : Nat) (wf : Nat → Nat) (wide : Bool) :
    ∀ (cnt : Nat) (m : Mem), idx + cnt < 2 ^ 16 →
      writeRangeAt m (baseOfU w u) idx wf wide cnt
        = writeRange m (slotBase w r + idx) wf wide cnt := by
  intro cnt
  induction cnt with
  | zero => intro m _; rfl
  | succ n ih =>
    intro m hb
    show writeRangeAt (writeOneAt m _ _ _) _ _ _ _ n = writeRange (writeOne m _ _ _) _ _ _ n
    rw [writeOneAt_eq, baseOfU_add_toNat hw (show idx + n < 2 ^ 16 by omega) h, Nat.add_assoc]
    exact ih _ (by omega)

/-- Write the words of field `f` from the slot at the machine-word address `base` on. -/
@[inline, specialize] def writeFieldAt (m : Mem) (base : USize) {k : K} (f : Field k)
    (v : Ty f) : Mem :=
  if hw : (codec f).words = 1 then
    if _hd : (codec f).wide = false then
      m.writeAtU64 (base + (index f).toUSize) ((codec f).encW v ⟨0, by omega⟩)
    else writeOneAt m (base + (index f).toUSize) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide
  else writeRangeAt m base (index f) (wordsOf f v) (codec f).wide (codec f).words

theorem writeFieldAt_eq (m : Mem) {k : K} (f : Field k) (v : Ty f) {u : USize} {r : Nat}
    (h : u.toNat = r) :
    writeFieldAt m (baseOfU (slotWidth k) u) f v
      = writeField m (slotBase (slotWidth k) r + index f) f v := by
  have hb : (baseOfU (slotWidth k) u + (index f).toUSize).toNat
      = slotBase (slotWidth k) r + index f :=
    baseOfU_add_toNat (slotWidth_lt k) (index_lt_bound f) h
  unfold writeFieldAt writeField
  split
  · split
    · rw [Mem.writeAtU64_eq, hb, Nat.add_zero]
    · rw [writeOneAt_eq, hb, Nat.add_zero]
  · exact writeRangeAt_eq (slotWidth_lt k) h _ _ _ _ _ (field_end_lt f)

/-- Write the field `f` of the slot of the raw pointer `r`, guarding the address once.

The guard sits here rather than above a caller's table constructor on purpose. A pointer that is a
machine word takes `writeFieldAt`, where the slot address, the field addresses and the bounds
compare inside each write are all registers; one that is not — at or above `2 ^ 64`, which no
memory can hand out — takes the `Nat` path. Putting the branch below the constructor leaves the
constructor in the caller's straight line, which is where `ResetReuse` has to find it for the
table's cell to be reused: the same position `Mem.write`'s own branch sits in. -/
@[inline] def writeFieldG (m : Mem) (r : Nat) {k : K} (f : Field k) (v : Ty f) : Mem :=
  let u := r.toUSize
  if _h : u.toNat = r then writeFieldAt m (baseOfU (slotWidth k) u) f v
  else writeField m (slotBase (slotWidth k) r + index f) f v

theorem writeFieldG_eq (m : Mem) (r : Nat) {k : K} (f : Field k) (v : Ty f) :
    writeFieldG m r f v = writeField m (slotBase (slotWidth k) r + index f) f v := by
  simp only [writeFieldG]
  split
  · rename_i h; exact writeFieldAt_eq m f v h
  · rfl

/-- The address of the word after the slot of `r` in a table of slot width `w`: the window a
write to any of that slot's fields stays inside. -/
@[inline] def slotEnd (w r : Nat) : Nat := slotBase w r + w

/-- Write the field `f` of the object `p` off a pointer already known to be a machine word: the
slot number, the header address and the field's addresses are computed in registers, and the
bounds compare inside each write is a machine-word compare. -/
@[inline] def Store.setFast (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (u : USize) (_h : u.toNat = p.raw) : Store K :=
  if aliveRawU (st.tab (cls k)) (kindIdx k) u p.raw then
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, writeFieldAt fld (baseOfU (slotWidth k) u) f v, next, head⟩
  else st

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing.

The address is guarded once: a pointer that is a machine word goes down `setFast`, where no
address is ever a `Nat`, and one that is not — at or above `2 ^ 64`, which no memory can hand out
— takes the `Nat` path below. `set_eq` is the bridge, so no law below is stated about either
path. -/
@[inline] def Store.set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store K :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.setFast p f v u h
  else if st.alive p then
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, writeField fld (slotBase (slotWidth k) p.raw + index f) f v, next, head⟩
  else st

/-- `set` on either path is the write at the `Nat` address: the shape every law below is proved
against. -/
theorem Store.set_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    st.set p f v =
      if st.alive p then
        st.modifyTab (cls k) (fun t =>
          match t with
          | ⟨hdr, fld, next, head⟩ =>
            ⟨hdr, writeField fld (slotBase (slotWidth k) p.raw + index f) f v, next, head⟩)
      else st := by
  simp only [Store.set, Store.setFast, Store.alive]
  split
  · rename_i h
    simp only [aliveRawU_eq _ _ h, writeFieldAt_eq _ _ _ h]
    rfl
  · rfl

/-- `set` for a pointer known to be alive: it does not test liveness. The liveness a caller
already holds then covers a read and a write of the same object rather than only the read, which
is what `setA_eq` lets it do. -/
@[inline] def Store.setA (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (_h : st.alive p) : Store K :=
  st.modifyTab (cls k) fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ => ⟨hdr, writeFieldG fld p.raw f v, next, head⟩

theorem Store.setA_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) : st.setA p f v h = st.set p f v := by
  rw [Store.set_eq]
  unfold Store.setA
  simp [h, writeFieldG_eq]

/-- Change one field of an object, reading it and writing it back with one liveness check.

`get` then `set` checks liveness twice, and each check is a read of the header memory. `modify_eq`
says this is that `set` of that `get`, so a dead pointer still changes nothing. -/
@[inline] def Store.modifyFast (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) (u : USize) (_h : u.toNat = p.raw) : Store K :=
  let t := st.tab (cls k)
  if aliveRawU t (kindIdx k) u p.raw then
    let b := baseOfU (slotWidth k) u
    let v := g (valAtU t b f)
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ => ⟨hdr, writeFieldAt fld b f v, next, head⟩
  else st

@[inline] def Store.modify (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : Store K :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.modifyFast p f g u h
  else if h : st.alive p then
    let v := g (st.getA p f h)
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, writeField fld (slotBase (slotWidth k) p.raw + index f) f v, next, head⟩
  else st

theorem Store.modify_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    st.modify p f g = st.set p f (g (st.get p f)) := by
  rw [Store.set_eq]
  simp only [Store.modify, Store.modifyFast]
  split
  · rename_i h
    simp only [Store.alive] at *
    rw [aliveRawU_eq _ _ h]
    split <;>
      simp_all [writeFieldAt_eq _ _ _ h, valAtU_eq _ _ h, valAt_eq, Store.get_eq, Store.alive]
  · split
    case isTrue h => rw [Store.getA_eq_get']
    case isFalse h => rfl

/-! ## Allocating and freeing -/

/-- Write the header of a live slot of kind number `kd` at generation `g`.

The word is built in registers and stored with `writeU64`, which is `write` of its `Nat` — so
this is `write i (mkHdr kd g)`, as `writeHdr_eq` says. Both parts fit a word: a kind number is
below `2^31` (`kindIdx_lt`) and a generation at most `maxGen`, which leaves the word below `2^51`,
and the guards test exactly that, written as shifts against small powers. -/
@[inline] def writeHdr (m : Mem) (i kd g : Nat) : Mem :=
  if kd >>> 20 < 2 ^ 11 && g >>> 10 < 2 ^ 9 then
    m.writeU64 i (g.toUInt64 + (2 ^ 19 : Nat).toUInt64 + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64)
  else m.write i (mkHdr kd g)

theorem writeHdr_eq (m : Mem) (i kd g : Nat) : writeHdr m i kd g = m.write i (mkHdr kd g) := by
  unfold writeHdr
  split
  case isFalse => rfl
  case isTrue h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Mem.writeU64_eq]; unfold mkHdr
    congr 1
    u64_omega

/-- Write the header of a live slot of kind number `kd` at generation `1`, the generation a slot
that was never used before takes.

`writeHdr` with the generation a literal: its guard is one test rather than two, and the
generation and the live bit are one constant in the word. -/
@[inline] def writeHdrGen1 (m : Mem) (i kd : Nat) : Mem :=
  if kd >>> 20 < 2 ^ 11 then
    m.writeU64 i ((2 ^ 19 + 1 : Nat).toUInt64 + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64)
  else m.write i (mkHdr kd 1)

theorem writeHdrGen1_eq (m : Mem) (i kd : Nat) :
    writeHdrGen1 m i kd = m.write i (mkHdr kd 1) := by
  simpa [writeHdr, writeHdrGen1] using writeHdr_eq m i kd 1

/-- The pointer of slot `s` at generation `g`, in registers when both fit, which is what
`mkRawFast_eq` says: a slot number is below `2^44` before the memory runs out, and a generation is
at most `maxGen`. -/
@[inline] def mkRawFast (s g : Nat) : Nat :=
  if s >>> 22 < 2 ^ 22 && g >>> 10 < 2 ^ 9 then
    (s.toUInt64 * (2 ^ 19 : Nat).toUInt64 + g.toUInt64).toNat
  else mkRaw s g

theorem mkRawFast_eq (s g : Nat) : mkRawFast s g = mkRaw s g := by
  unfold mkRawFast
  split
  case isFalse => rfl
  case isTrue h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold mkRaw
    u64_omega

/-- The pointer of slot `s` at generation `1`, the generation a slot that was never used before
takes. `mkRawFast` with the generation a literal, so one guard is left rather than two. -/
@[inline] def mkRawGen1 (s : Nat) : Nat :=
  if s >>> 22 < 2 ^ 22 then (s.toUInt64 * (2 ^ 19 : Nat).toUInt64 + 1).toNat
  else mkRaw s 1

theorem mkRawGen1_eq (s : Nat) : mkRawGen1 s = mkRaw s 1 := by
  simpa [mkRawFast, mkRawGen1] using mkRawFast_eq s 1

/-- Take a slot and mark it live: the first on the free list, or the next never-used one. The
generation of the slot is one more than the one its header holds. It hands out the slot as well as
the pointer, because the caller wants the slot's address and taking the slot back out of the
pointer is a shift the claim has no reason to make.

The never-used slot needs no read: its header is zero, which is what `TabWf.above` says, so its
next generation is `1`. Written as a literal it also folds the generation's guard out of both the
pointer and the header word. `claim_eq` is where the two paths are shown to agree, and the zero
header is its hypothesis. -/
@[inline] def claim (t : Table) (kd : Nat) : Nat × Nat × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if head == 0 then
      (mkRawGen1 next, next, ⟨writeHdrGen1 hdr next kd, fld, next + 1, 0⟩)
    else
      let h := hdr.read head
      let g := genOfH h + 1
      (mkRawFast head g, head, ⟨writeHdr hdr head kd g, fld, next, linkOf h⟩)

/-- Write the initial words of every field in `fs`.

`@[specialize]` is what keeps `init` from being reached through a closure: without it the compiler
passes the schema's dictionary along and calls `init` through `lean_apply_1`, boxing the value and
freeing it again once per field. It works on the memory rather than on the table, so the table is
not rebuilt once per field. -/
@[specialize] def initFields (m : Mem) (base : Nat) {k : K}
    (init : (f : Field k) → Ty f) : List (Field k) → Mem
  | [] => m
  | f :: fs => initFields (writeField m (base + index f) f (init f)) base init fs

/-- What it takes for a run of writes to initialize a new object of kind `k`: there are field
values whose `initFields` it is.

`initFields` walks `fields k` at run time, and each step reads the field's codec out of the schema
and reaches its `encN` through a closure, because the field it holds is a list element and not a
constructor. A straight line of `writeField`s — one per field, at a literal offset and with the
codec reduced — satisfies this, and `allocW_eq` says the two allocate the same object. That is what
`slot_schema` generates for a kind's `new`. -/
def WritesFields {K : Type} [Schema K] (k : K) (wr : Mem → Nat → Mem) : Prop :=
  ∃ init : (f : Field k) → Ty f,
    ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)

/-- A run of writes that is `initFields` of some field values writes a new object's fields. -/
theorem writesFields_of {K : Type} [Schema K] (k : K) (wr : Mem → Nat → Mem)
    (init : (f : Field k) → Ty f)
    (h : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    WritesFields k wr := ⟨init, h⟩

/-- A new object of kind `k`, its field words written by `wr` from the first word of its slot. -/
@[inline] def Store.allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) : Ptr k × Store K :=
  match st with
  | ⟨tabs⟩ =>
    -- The table is taken out of the vector before it is written, so nothing is shared.
    let t := tabs[(cls k).val]'(ixLt (cls k))
    let tabs := clearTab tabs (cls k).val (ixLt (cls k)) t
    match claim t (kindIdx k) with
    | (r, s, ⟨hdr, fld, next, head⟩) =>
      (⟨r⟩, ⟨tabs.set (cls k).val
        ⟨hdr, wr fld (baseOf (slotWidth k) s), next, head⟩ (ixLt (cls k))⟩)

/-- A new object of kind `k` with fields `init`. -/
@[inline] def Store.alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store K :=
  st.allocW k fun m base => initFields (K := K) m base init (fields k)

/-- A run of writes that writes what `initFields` writes allocates what `alloc` allocates. -/
theorem Store.allocW_eq (st : Store K) (k : K) (init : (f : Field k) → Ty f)
    (wr : Mem → Nat → Mem)
    (h : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    st.allocW k wr = st.alloc k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) := by
    funext m base; exact h m base
  subst hwr; rfl

/-- `m` allocations of kind `k` one after another, the `i`-th writing its fields with `wr i`: the
handles in order, appended to `out`, and the final store. This is the specification of
`Store.allocBatchW`; it is not meant to run. -/
def Store.allocSeqW (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem) :
    Nat → Nat → Array (Ptr k) → Array (Ptr k) × Store K
  | 0, _, out => (out, st)
  | m + 1, i, out =>
    match st.allocW k (wr i) with
    | (p, st') => st'.allocSeqW k wr m (i + 1) (out.push p)

/-- The loop of `allocBatchW` on the one table: claim a slot, write the fields at the slot's base,
and carry on with the table the claim and the writes left. The table is a loop variable, so it is
never put back into the vector in between. -/
@[specialize] def allocLoopW (k : K) (wr : Nat → Mem → Nat → Mem) :
    Nat → Nat → Table → Array (Ptr k) → Table × Array (Ptr k)
  | 0, _, t, out => (t, out)
  | m + 1, i, t, out =>
    match claim t (kindIdx k) with
    | (r, s, ⟨hdr, fld, next, head⟩) =>
      allocLoopW k wr m (i + 1) ⟨hdr, wr i fld (baseOf (slotWidth k) s), next, head⟩
        (out.push ⟨r⟩)

/-- `m` allocations of kind `k` in one go: the table of `k`'s class is taken out of the vector once,
the loop runs on it, and it is put back once. -/
@[inline] def Store.allocBatchW (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (m : Nat) (out : Array (Ptr k)) : Array (Ptr k) × Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[(cls k).val]'(ixLt (cls k))
    let tabs := clearTab tabs (cls k).val (ixLt (cls k)) t
    match allocLoopW k wr m 0 t out with
    | (t', out') => (out', ⟨tabs.set (cls k).val t' (ixLt (cls k))⟩)

/-- Mark the slot dead and push it on the free list, linking the old head into its header. A slot
at its last generation is retired instead and stays off the list. -/
@[inline] def freeAt (t : Table) (r : Nat) : Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if genOf r < maxGen then
      ⟨hdr.write (slotOf r) (deadHdr head (genOf r)), fld, next, slotOf r⟩
    else ⟨hdr.write (slotOf r) (deadHdr 0 (genOf r)), fld, next, head⟩

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def Store.free (st : Store K) {k : K} (p : Ptr k) : Store K :=
  if st.alive p then st.modifyTab (cls k) (freeAt · p.raw) else st

/-! ## The heap

A store also holds a **heap**: a memory of words that the slots do not own, for blocks of any
length. A slot holds the address of a block in one of its words; the block is reached through the
heap and never through the class's field memory.

There are two allocators over the one heap. `malloc` is a bump allocator: it hands out `n` words at
the top, nothing frees them, and a block is never reused. `vmalloc` and `vfree`, below, are the
size-class allocator the vector fields' blocks come from, which does take a block back.

The heap is the last entry of `Store.tabs`, at index `numCls` (`Store.heapIx`), and it is a
`Table` with the fields used this way:

* `fld` is the heap's memory. The first word of a block that is on a free list holds the link, the
  next block on that list;
* `next` is the **top**, the first address neither allocator has handed out. Address `0` is never
  handed out, so a slot's word of `0` means *no block*: the top starts at `1`, as a table's `next`
  does;
* `hdr` is the table of free-list heads: word `c` is the first block of class `c`, `0` for none;
* `freeHead` is unused.

It is an entry of the vector, and not a field of `Store`, so that `Store` stays a structure with
one field, which the compiler erases: a store is a bare `Array Table` and no operation builds a
store object. A second field was measured at +7.7% instructions on `gen`.
-/

/-- The table that holds the heap: `fld` is its memory and `next` is its top. -/
@[inline] def Store.heapTab (st : Store K) : Table := st.tabs[Store.heapIx]'Store.heapIx_lt

/-- The first address of the heap that neither allocator has handed out. -/
@[inline] def Store.heapTop (st : Store K) : Nat := st.heapTab.next

/-- The word at address `a` of the heap; `0` where nothing was written. -/
@[inline] def Store.heapRead (st : Store K) (a : Nat) : Nat := st.heapTab.fld.read a

/-- Replace the heap's table, taking it out of the vector first so that the write is in place:
`modifyTab`, for the heap entry. -/
@[inline] def Store.modifyHeap (st : Store K) (f : Table → Table) : Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[Store.heapIx]'Store.heapIx_lt
    let tabs := clearTab tabs Store.heapIx Store.heapIx_lt t
    ⟨tabs.set Store.heapIx (f t) Store.heapIx_lt⟩

/-- The heap with the word `v` at address `a`. Any address: the write grows the memory as `Mem.write`
does, and does not move the top, so a write past the top is a write the next `malloc` will hand out
as already written. -/
@[inline] def Store.heapWrite (st : Store K) (a v : Nat) : Store K :=
  st.modifyHeap fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ => ⟨hdr, fld.write a v, next, head⟩

/-- A block of `n` words: its address is the old top and the new top is `n` words further on.
Nothing is written: a block reads as zeros until it is written. -/
@[inline] def Store.malloc (st : Store K) (n : Nat) : Nat × Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[Store.heapIx]'Store.heapIx_lt
    let tabs := clearTab tabs Store.heapIx Store.heapIx_lt t
    match t with
    | ⟨hdr, fld, next, head⟩ => (next, ⟨tabs.set Store.heapIx ⟨hdr, fld, next + n, head⟩ Store.heapIx_lt⟩)

/-- Write `ws[i]` at `a + i` for `i` from `i` up to `i + n`, lowest address first, so that each
write to a block `malloc` just handed out is an append. -/
@[specialize] def writeWordsAux (ws : Array Nat) (a : Nat) : (n i : Nat) → Mem → Mem
  | 0, _, m => m
  | n + 1, i, m => writeWordsAux ws a n (i + 1) (m.write (a + i) (ws.getD i 0))

/-- The memory with the words of `ws` at `a`, `a + 1`, …. -/
@[inline] def writeWords (m : Mem) (a : Nat) (ws : Array Nat) : Mem :=
  writeWordsAux ws a ws.size 0 m

/-- A block that holds `ws`: `malloc ws.size` and write the words, in one pass over the heap's
table. Its address is the old top. -/
@[inline] def Store.mallocWrite (st : Store K) (ws : Array Nat) : Nat × Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[Store.heapIx]'Store.heapIx_lt
    let tabs := clearTab tabs Store.heapIx Store.heapIx_lt t
    match t with
    | ⟨hdr, fld, next, head⟩ =>
      (next, ⟨tabs.set Store.heapIx ⟨hdr, writeWords fld next ws, next + ws.size, head⟩
        Store.heapIx_lt⟩)

/-! ### Blocks of a size class

A vector field's block is allocated by a second allocator over the same heap, one that does take a
block back: `vmalloc` and `vfree`, over **size classes**, the way the slot map's tables keep their
free slots. A block of `n` words belongs to class `szCls n`, which has room for `2 ^ szCls n`
words, and each class has a free list. `vmalloc n` takes the first block of its class's list when
there is one, and grows the heap by `2 ^ szCls n` words when there is not; `vfree a n` puts the
block at `a` back on the list of class `szCls n`. Nothing is moved and nothing is merged, so a
block's address and its class are all there is to say about it.

The lists live in the heap table's two fields the bump allocator does not use. `hdr` is the table
of heads: word `c` is the first block of class `c`. A free block's first word holds the link in the
encoding of a dead slot's header, `deadHdr link 0`, so that a class's list **is** a `FreeList` of
`Spec.lean`'s inductive — the same one the free slots of a class's table are — and the one
`linkOf` reads both.

A block's class is a function of its length alone, so a block stores no capacity word: `vlen` and
`vget` read `[len, e0, …]` and `Store.vend` computes the room from the length.
-/

/-- The size class of a block of `n` words: the least `c` with `n ≤ 2 ^ c`. -/
def szCls (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Write `w 0, w 1, …` at `a + i, a + i + 1, …`, `n` words. -/
@[specialize] def writeFnAux (w : Nat → Nat) (a : Nat) : (n i : Nat) → Mem → Mem
  | 0, _, m => m
  | n + 1, i, m => writeFnAux w a n (i + 1) (m.write (a + i) (w i))

/-- The first block on the free list of class `c`, `0` when the list is empty. -/
@[inline] def Store.heapHead (st : Store K) (c : Nat) : Nat := st.heapTab.hdr.read c

/-- `vmalloc` on the heap's table: the address of a block of class `szCls n`, and the table without
it. The first block of the class's list if there is one — the list's head becomes that block's
link — and otherwise the top, which moves `2 ^ szCls n` words on. Nothing is written but the
head, so a block holds what it held before.

⚠️ The table is taken apart by the `match` and not by projections, here and in `vfreeT`: with
projections the table is still held when the heads are written, so every call copies them. -/
@[inline] def Table.vmallocT (t : Table) (n : Nat) : Nat × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    let c := szCls n
    let h := hdr.read c
    if h = 0 then (next, ⟨hdr, fld, next + 2 ^ c, head⟩)
    else
      let l := linkOf (fld.read h)
      (h, ⟨hdr.write c l, fld, next, head⟩)

/-- `vmallocT`, and then the words `w 0, …, w (n - 1)` written at the block. -/
@[inline] def Table.vmallocFnT (t : Table) (n : Nat) (w : Nat → Nat) : Nat × Table :=
  match t.vmallocT n with
  | (a, ⟨hdr, fld, next, head⟩) => (a, ⟨hdr, writeFnAux w a n 0 fld, next, head⟩)

/-- `vfree` on the heap's table: the block at `a`, of `n` words, goes to the front of the free list
of class `szCls n`, its first word becoming the link. The address `0` is no block and frees
nothing. -/
@[inline] def Table.vfreeT (t : Table) (a n : Nat) : Table :=
  if a = 0 then t
  else
    match t with
    | ⟨hdr, fld, next, head⟩ =>
      let c := szCls n
      let h := hdr.read c
      ⟨hdr.write c a, fld.write a (deadHdr h 0), next, head⟩

/-- A block of `n` words from the size-class allocator, holding `w 0, …, w (n - 1)`: its address, and the store, in one pass
over the heap's table. -/
@[inline] def Store.vmallocFn (st : Store K) (n : Nat) (w : Nat → Nat) : Nat × Store K :=
  match st with
  | ⟨tabs⟩ =>
    let t := tabs[Store.heapIx]'Store.heapIx_lt
    let tabs := clearTab tabs Store.heapIx Store.heapIx_lt t
    match t.vmallocFnT n w with
    | (a, t') => (a, ⟨tabs.set Store.heapIx t' Store.heapIx_lt⟩)

/-- A block of the size-class allocator that holds `ws`. -/
@[inline] def Store.vmallocWrite (st : Store K) (ws : Array Nat) : Nat × Store K :=
  st.vmallocFn ws.size fun i => ws.getD i 0

/-- Give the block at `a`, which was allocated for `n` words, back to the heap: it goes on the free
list of its class and a later `vmalloc` of that class hands it out again. `0` is no block and this
changes nothing. -/
@[inline] def Store.vfree (st : Store K) (a n : Nat) : Store K :=
  st.modifyHeap fun t => t.vfreeT a n

/-! ## Vector fields

A vector field of an object (`VecSchema`) holds the address of a block of the heap, `[len, e0, e1,
…]` with each element `words` words wide; address `0` is *no block* and reads as the empty vector.
These are the definitions that run. What keeps the blocks apart is `VecWf`, in `Spec.lean`, and the
store a user holds (`MemMap`) is the only way to reach these with it.
-/

section Vec
open VecSchema

variable {K : Type} [Schema K] [VecSchema K]

/-- Write `0` in the word of every vector field in `vs`, from the first word `base` of a slot: an
object that has just been allocated has empty vectors. -/
@[specialize] def zeroVecs {k : K} (m : Mem) (base : Nat) : List (Vec k) → Mem
  | [] => m
  | v :: vs => zeroVecs (m.write (base + vindex v) 0) base vs

/-- The block address a vector field of `p` holds; `0` for a dead object, and for a live one
that has no block. -/
@[inline] def Store.vword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Nat :=
  if st.alive p then (st.tab (cls k)).fld.read (slotBase (slotWidth k) p.raw + vindex v) else 0

/-- Store `a` in the word of a vector field, with the object already known to be live: the write
itself, with no test of its own. `setVword` is this behind the test, by `rfl`, and a caller that
holds the liveness — because it has just read a block address out of the slot, say — may use this
one and test once instead of twice. -/
@[inline] def Store.setVwordU (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) : Store K :=
  st.modifyTab (cls k) fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ =>
      ⟨hdr, fld.write (slotBase (slotWidth k) p.raw + vindex v) a, next, head⟩

/-- Store `a` in the word of a vector field of a live object. -/
@[inline] def Store.setVword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) : Store K :=
  if st.alive p then st.setVwordU p v a else st

/-- The length of a vector field: the first word of its block, `0` where there is none. -/
@[inline] def Store.vlen (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Nat :=
  let a := st.vword p v
  if a = 0 then 0 else st.heapRead a

/-- The words of the vector in its block: the length and the elements. The block is the room its
size class gives that many words. -/
@[inline] def Store.vsize (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Nat :=
  1 + st.vlen p v * (vcodec v).words

/-- The address one past the last word of the block of a vector field (it is only meaningful for a
block): the block starts at the slot's word and has the room of its size class, which is a function
of the length and so needs no capacity word of its own. -/
@[inline] def Store.vend (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Nat :=
  st.vword p v + 2 ^ szCls (st.vsize p v)

/-- Element `i` of a vector field, read from the block's words. -/
@[inline] def Store.vget (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) : VecTy v :=
  (vcodec v).decN fun j => st.heapRead (st.vword p v + 1 + i * (vcodec v).words + j.val)

/-- Element `i` of a vector field becomes `x`, when `i` is below the length; otherwise nothing
changes. -/
@[inline] def Store.vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v) :
    Store K :=
  if i < st.vlen p v then
    let a := st.vword p v + 1 + i * (vcodec v).words
    st.modifyHeap fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, writeFnAux (fun j => if h : j < (vcodec v).words then (vcodec v).encN x ⟨j, h⟩ else 0)
          a (vcodec v).words 0 fld, next, head⟩
  else st

/-- The word `j` of an element's words: `x`'s words, and `0` past them. -/
@[inline] def elemWord {α : Type} (c : FieldCodec α) (x : α) (j : Nat) : Nat :=
  if h : j < c.words then c.encN x ⟨j, h⟩ else 0

/-- The words of the block of `arr`: its length, then each element's words. -/
def blockWords {α : Type} (c : FieldCodec α) (arr : Array α) : Array Nat :=
  Array.ofFn (n := 1 + arr.size * c.words) fun t =>
    if t.val = 0 then arr.size
    else if h : 0 < c.words ∧ (t.val - 1) / c.words < arr.size then
      c.encN arr[(t.val - 1) / c.words] ⟨(t.val - 1) % c.words, Nat.mod_lt _ h.1⟩
    else 0

/-- The vector field of a live object becomes empty and its block, if it had one, goes back to the
heap. A dead object, and a field with no block, change nothing.

The slot word is read **once** and the liveness tested **once**, in that read.
`(st.setVword p v 0).vfree (st.vword p v) (st.vsize p v)` — which is what `vclear_eq` says this is,
and the form every law reads — would be two reads of the slot word (the address, and the length
through `vsize`) and three tests of the liveness, one in each read and one in the write. Here a
field with **no** block is left where it is, since it has nothing to give back, and a field that
**has** one belongs to a live object, so the write is the unchecked `setVwordU`.

⚠️ **Every read of `st` is bound above the write, and must stay there** — that is what the `let n`
is for. Put `st.heapRead a` under the write instead, as the second argument of `vfree`, and `st`
stays alive across the write, so the write finds the heap's array shared and **copies** it rather
than filling it in place: the same definition written that way is **+5461 instructions an object**
on a two-vector `new`/`free` and **+1336 on a `setNums`**, measured both ways. -/
@[inline] def Store.vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Store K :=
  let a := st.vword p v
  let n := 1 + (if a = 0 then 0 else st.heapRead a) * (vcodec v).words
  if a = 0 then st else (st.setVwordU p v 0).vfree a n

/-- `vclear` of every vector field in `vs`. -/
@[specialize] def Store.vclearList (st : Store K) {k : K} (p : Ptr k) : List (Vec k) → Store K
  | [] => st
  | v :: vs => Store.vclearList (st.vclear p v) p vs

/-- `vclearList` with its first step unfolded, so that for a list the compiler knows to be empty —
a schema with no vector field — the call disappears: `vclearList` is recursive and is not inlined.
This is `zeroVecsI`'s trick (`Spec.lean`), for the same reason and in the same place: the price of
getting it wrong is paid by every `free`, of every schema. -/
@[inline] def Store.vclearListI (st : Store K) {k : K} (p : Ptr k) (vs : List (Vec k)) : Store K :=
  match vs with
  | [] => st
  | v :: vs => Store.vclearList (st.vclear p v) p vs

/-- Every vector field of `p` becomes empty and its block goes back to the heap. -/
@[inline] def Store.vclearAll (st : Store K) {k : K} (p : Ptr k) : Store K :=
  st.vclearListI p (vecs k)

/-- Free the object `p`, the blocks of its vector fields first.

A block is reached only through the one slot word that holds it: no operation hands that address
to a caller and none copies it into another slot, so a vector field is its block's sole owner and
freeing the object frees the blocks. The fields are cleared **before** the slot is freed, because a
dead object's `vword` reads `0` and there would be nothing left to give back. -/
@[inline] def Store.freeObj (st : Store K) {k : K} (p : Ptr k) : Store K :=
  (st.vclearAll p).free p

/-- The vector field of a live object becomes the vector whose block words are `ws`: the old block,
if there was one, goes back to the heap first, and a block of the class of `ws.size` takes the
words, so a vector replaced by one of the same size class keeps its place. A dead object changes
nothing.

`ws` is a block's words, `[len, e0, e1, …]`: the first is the length and the rest are that many
elements, which `Spec.lean`'s `IsBlock ws (vcodec v).words` states and which every law below asks
for. `vnew` is this with the words of an array, and `vpush`'s moving branch with the words of the
old block and one element more. -/
@[inline] def Store.vnewWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat) :
    Store K :=
  if st.alive p then
    match (st.vclear p v).vmallocWrite ws with
    | (a, st') => st'.setVword p v a
  else st

/-- The vector field of a live object becomes `arr`, in a block of its own; the old block, if there
was one, goes back to the heap first, so a vector replaced by one of the same size class keeps its
place. A dead object changes nothing.

This is `vnewWords` of the words of `arr`, and `vnew_eq_vnewWords` says so by `rfl`, which is how
every law about it is a law about `vnewWords`. It is **written out** rather than called, because
writing it as the call costs the compiler the chance to hoist `blockWords` of a literal array out
of a loop: +102 instructions an object on a two-vector `new`/`free`, measured. -/
@[inline] def Store.vnew (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v)) :
    Store K :=
  if st.alive p then
    match (st.vclear p v).vmallocWrite (blockWords (vcodec v) arr) with
    | (a, st') => st'.setVword p v a
  else st

/-- `vpushIn` with the block's address and the vector's length already read: the element goes after
the last one and the length word becomes one more, in one pass over the heap's table.

`vpush` has both numbers in hand when it takes the in-place branch — the address is what it tested
against `0` and the length is what it computed the class from — so this is the form that runs and
`vpushIn` is it applied to the two reads. Nothing is read here and nothing else is written, so this
is only a push where there is room; `vpush` is what tests that. -/
@[inline] def Store.vpushInAt (st : Store K) {k : K} (v : Vec k) (x : VecTy v) (a len : Nat) :
    Store K :=
  st.modifyHeap fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ =>
      ⟨hdr, writeFnAux (elemWord (vcodec v) x) (a + (1 + len * (vcodec v).words))
        (vcodec v).words 0 (fld.write a (len + 1)), next, head⟩

/-- Append `x` to a vector field whose block has the room for it: the element goes after the last
one and the length word becomes one more, in one pass over the heap's table. Nothing else is
written, so this is only a push where `szCls` says the room is there — `vpush` is what tests
that. -/
@[inline] def Store.vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    Store K :=
  st.vpushInAt v x (st.vword p v) (st.vlen p v)

/-- The words of the block a push makes when the vector has to move: the length one more, then the
old block's element words, then `x`'s. The old words are read from the store **before** anything is
freed, which is what lets the block the push gives back be one the push itself may take. -/
def Store.pushWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) : Array Nat :=
  let a := st.vword p v
  let n0 := st.vsize p v
  Array.ofFn (n := n0 + (vcodec v).words) fun i =>
    if i.val = 0 then st.vlen p v + 1
    else if i.val < n0 then st.heapRead (a + i.val)
    else elemWord (vcodec v) x (i.val - n0)

/-- Append `x` to a vector field of a live object.

A block's room is its size class's, `2 ^ szCls (1 + len * words)`, and the words in use are
`1 + len * words`, so there may already be room for one element more. There is exactly when the
length one more is of the same size class, which is exactly when `vend` does not move, and then the
element and the new length word are written where the block is. Otherwise the vector moves to a
block of the next class up — at least double the room — and the old block goes back to the heap, so
a vector grown one element at a time is copied a logarithmic number of times and the heap holds at
most twice its words.

A block carries no capacity word: the class is a function of the length word the block already
holds, so `vlen`, `vget` and `vtoArray` read a pushed vector exactly as they read any other and
every law about them is the law it was. A dead object changes nothing: its `vword` is `0`, and a
`vnewWords` of a dead object is itself.

The slot word is read **once** and the length word **once**, and both are handed to `vpushInAt`,
which is why that form exists. The room is tested as `n0 + words ≤ 2 ^ szCls n0` rather than as
`szCls (n0 + words) = szCls n0`: `szCls_add_eq_iff` says the two are the same condition, and this
one is one `Nat.log2` instead of two. `1 <<< szCls n0` is `2 ^ szCls n0` (`Nat.one_shiftLeft`),
written as the shift because that is the instruction. -/
@[inline] def Store.vpush (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) : Store K :=
  let a := st.vword p v
  if a = 0 then st.vnewWords p v (st.pushWords p v x)
  else
    let len := st.heapRead a
    let n0 := 1 + len * (vcodec v).words
    if n0 + (vcodec v).words ≤ 1 <<< szCls n0 then st.vpushInAt v x a len
    else st.vnewWords p v (st.pushWords p v x)

/-- What a `vmove` asks for: two live objects, two fields that are not the same field, and elements
that are the same number of words wide in both. Each conjunct is decidable, and for a move of one
field between two objects of a kind the last three are `rfl`, `rfl` and the two slots' words. -/
abbrev VMovable (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k') :
    Prop :=
  st.alive p ∧ st.alive q ∧ (vcodec w).words = (vcodec v).words ∧
    (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)

/-- Move the vector of `p`'s field `v` into `q`'s field `w`: `q`'s own block, if it had one, goes
back to the heap, `q` comes to hold the address `p` held, and `p` holds none. No block is made and
no word of one is copied, so the top does not move and the cost does not depend on the length.

This is the one operation in which a block changes the field that owns it. Nothing happens unless
both objects are live, the two fields are not the same field, and an element is the same number of
words in both: a block holds `[len, e0, …]` and nothing else, so the room it was taken for is read
back from the length word only where the elements of the field it arrives at are as wide as those
of the field it left.

The element type of the two fields need not be the same type, only the same width, so what the
elements read back as is a law about the same field of two objects (`vget_vmove_self`); what holds
for any two fields is the length, the address, and the invariant. -/
@[inline] def Store.vmove (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') : Store K :=
  if VMovable st p v q w then
    let a := st.vword p v
    ((st.vclear q w).setVword p v 0).setVword q w a
  else st

/-- The whole vector field as an array. -/
def Store.vtoArray (st : Store K) {k : K} (p : Ptr k) (v : Vec k) : Array (VecTy v) :=
  Array.ofFn (n := st.vlen p v) fun i => st.vget p v i.val

end Vec

end MemPrim
end FlatStore

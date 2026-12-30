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

/-! ## The representation

A store is one field, a row of memories: two for each size class and two for the heap. For class
`c`:

* memory `2 * c` holds the headers, one word per slot. Slot `0` is retired and never handed out, so
  the link in its dead header is free to hold the head of the free list: word `0` is
  `deadHdr freeHead maxGen`;
* memory `2 * c + 1` holds the fields, `slotWidth` words per slot. Slot `0`'s words are unused, so
  word `0` holds `next`, the first slot never used.

The two memories after the last class are the heap's (see `Store.heapRaw`).

One field, because a structure with one field is erased by the compiler: a store is the bare array
of memories at run time and no operation builds a store object, or any other object, to write one.

The laws are not stated about the memories. `Store.tab` reads the **table** of a class off them,
a `Table` as below, and every operation here has a theorem saying what it does to that view. -/

/-- One class's table, as the laws see it. `next` is the first slot never used; `freeHead` is the
first free slot, or `0` when the free list is empty.

Slot `0` is retired before the table is used, so no slot a caller can reach is numbered `0`. That
is what lets `0` stand for *none* in the three places one is needed: `freeHead`, a dead header's
link, and a back-pointer.

A `Table` that an operation builds at run time, `Store.raw`, is the two memories of a class and
nothing else; it is inlined away. -/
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

/-- The table that holds a heap with no block: both memories empty and the top `1`.

It is not `Table.empty`, whose header memory holds the retired header of slot `0`. The heap's
header memory is its table of free-list heads (`Store.heapHead`). -/
def Table.heapEmpty : Table := ⟨Mem.empty, Mem.empty, 1, 0⟩

/-- A slot map: the memories of its classes and of its heap. The number of memories is in the
type, so reaching one is an array access with no bounds check and no panic branch.

`dead0` says that word `0` of a class's header memory, where the free list's head is, never reads
as a live header. It is what makes slot `0` dead whatever else a store holds, so that a live
pointer never names it and no law needs to ask. It is a proof, so the structure still has one
field at run time. -/
structure Store (K : Type) [Schema K] where
  mems : Vector Mem (2 * (numCls + 1))
  dead0 : ∀ c : Fin numCls,
    hdrAlive ((mems[2 * c.val]'(by have := c.isLt; omega)).read 0) = false

theorem hdrIx (c : Fin numCls) : 2 * c.val < 2 * (numCls + 1) := by have := c.isLt; omega
theorem fldIx (c : Fin numCls) : 2 * c.val + 1 < 2 * (numCls + 1) := by have := c.isLt; omega
theorem heapHdrIx : 2 * numCls < 2 * (numCls + 1) := by omega
theorem heapFldIx : 2 * numCls + 1 < 2 * (numCls + 1) := by omega

/-- The header memory of class `c`. -/
@[inline] def Store.hmem (st : Store K) (c : Fin numCls) : Mem := st.mems[2 * c.val]'(hdrIx c)

/-- The field memory of class `c`. -/
@[inline] def Store.fmem (st : Store K) (c : Fin numCls) : Mem := st.mems[2 * c.val + 1]'(fldIx c)

/-- The two memories of class `c` as a `Table`, with nothing read out of them. This is what the
reads run on; `next` and `freeHead` are not to be had from it. -/
@[inline] def Store.raw (st : Store K) (c : Fin numCls) : Table := ⟨st.hmem c, st.fmem c, 0, 0⟩

/-- The table of class `c`, as the laws see it: the two memories with the words of slot `0` taken
out of them into `next` and `freeHead`. It is not run — it writes both memories, which would copy
them. -/
noncomputable def Store.tab (st : Store K) (c : Fin numCls) : Table :=
  ⟨(st.hmem c).write 0 (deadHdr 0 maxGen), (st.fmem c).write 0 0, (st.fmem c).read 0,
    linkOf ((st.hmem c).read 0)⟩

theorem deadHdr0_not_alive : hdrAlive (deadHdr 0 maxGen) = false :=
  deadHdr_not_alive 0 (Nat.le_refl _)

/-- A write to another memory leaves every header's word `0` as it was. -/
theorem dead0_set {a : Vector Mem (2 * (numCls + 1))}
    (h : ∀ c : Fin numCls, hdrAlive ((a[2 * c.val]'(hdrIx c)).read 0) = false)
    (i : Nat) (hi : i < 2 * (numCls + 1)) (m : Mem)
    (hm : ∀ c : Fin numCls, i = 2 * c.val → hdrAlive (m.read 0) = false) (c : Fin numCls) :
    hdrAlive (((a.set i m hi)[2 * c.val]'(hdrIx c)).read 0) = false := by
  rw [Vector.getElem_set]
  split
  · exact hm c ‹_›
  · exact h c

/-- A slot map with no objects and a heap with no block. -/
def Store.empty : Store K :=
  ⟨Vector.ofFn fun i =>
    if i.val < 2 * numCls then
      if i.val % 2 = 0 then Mem.empty.write 0 (deadHdr 0 maxGen) else Mem.empty.write 0 1
    else if i.val = 2 * numCls then Mem.empty.write 0 1 else Mem.empty, fun c => by
    have := c.isLt
    rw [Vector.getElem_ofFn]
    dsimp only
    rw [ite_eq_left (show 2 * c.val < 2 * numCls by omega),
      ite_eq_left (show 2 * c.val % 2 = 0 by omega), Mem.read_write_self]
    exact deadHdr0_not_alive⟩

instance : Inhabited (Store K) := ⟨Store.empty⟩

/-- `st` with the two memories of `k`'s size class replaced by empty ones that have room for `n`
objects of kind `k` allocated already: `n + 1` header words, one per slot and one for the retired
slot `0`, and `(n + 1) * slotWidth k` field words.

It is a *replacement* and not an enlargement: a capacity can only be asked for when an array is
born, so there is nothing this can do for a table that already holds objects. What it is for is
`Store.withCapacity` below, which starts from `Store.empty`. -/
def Store.reserve (st : Store K) (k : K) (n : Nat) : Store K :=
  ⟨(st.mems.set (2 * (cls k).val)
      ((Mem.emptyWithCapacity (n + 1)).write 0 (deadHdr 0 maxGen)) (hdrIx _)).set
    (2 * (cls k).val + 1) ((Mem.emptyWithCapacity ((n + 1) * slotWidth k)).write 0 1) (fldIx _),
   dead0_set (dead0_set st.dead0 _ _ _ (fun _ _ => by
      rw [Mem.read_write_self]; exact deadHdr0_not_alive)) _ _ _ (fun c e => by omega)⟩

/-- Two stores with the same memories are one. -/
theorem Store.mems_inj {st st' : Store K} (h : st.mems = st'.mems) : st = st' := by
  cases st; cases st'; cases h; rfl

@[simp] theorem Store.reserve_empty (k : K) (n : Nat) :
    (Store.empty : Store K).reserve k n = Store.empty := by
  refine Store.mems_inj (Vector.ext fun i hi => ?_)
  have hc := (cls k).isLt
  simp only [Store.reserve, Store.empty, Mem.emptyWithCapacity_eq_empty, Vector.getElem_set,
    Vector.getElem_ofFn]
  split
  · rename_i h; subst h
    rw [ite_eq_left (show 2 * (cls k).val + 1 < 2 * numCls by omega),
      ite_eq_right (show ¬ (2 * (cls k).val + 1) % 2 = 0 by omega)]
  split
  · rename_i h; subst h
    rw [ite_eq_left (show 2 * (cls k).val < 2 * numCls by omega),
      ite_eq_left (show (2 * (cls k).val) % 2 = 0 by omega)]
  rfl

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

/-! ## Writing a memory in place

A memory that is still in the array while it is written is shared, and the write copies all of it.
So each of these takes the memory out first, by putting the empty memory in its place. -/

/-- The store with `g` applied to the field memory of class `c`. -/
@[inline] def Store.modifyFld (st : Store K) (c : Fin numCls) (g : Mem → Mem) : Store K :=
  match st with
  | ⟨a, h⟩ =>
    let m := a[2 * c.val + 1]'(fldIx c)
    ⟨(a.set (2 * c.val + 1) Mem.empty (fldIx c)).set (2 * c.val + 1) (g m) (fldIx c),
     dead0_set (dead0_set h _ _ _ (fun d e => by omega)) _ _ _ (fun d e => by omega)⟩

/-- The store with `g` applied to the header memory of class `c`, where `g` leaves word `0` dead. -/
@[inline] def Store.modifyHdr (st : Store K) (c : Fin numCls) (g : Mem → Mem)
    (hg : ∀ m : Mem, hdrAlive (m.read 0) = false → hdrAlive ((g m).read 0) = false) : Store K :=
  match st with
  | ⟨a, h⟩ =>
    let m := a[2 * c.val]'(hdrIx c)
    have hm : hdrAlive (m.read 0) = false := h c
    ⟨(a.set (2 * c.val) Mem.empty (hdrIx c)).set (2 * c.val) (g m) (hdrIx c), by
      intro d
      rw [Vector.set_set, Vector.getElem_set]
      split
      · exact hg m hm
      · exact h d⟩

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

/-- `aliveRaw` on the header memory, out of line. -/
@[noinline] def aliveMemSlow (m : @& Mem) (kd r : Nat) : Bool :=
  m.read (slotOf r) == mkHdr kd (genOf r)

/-- `aliveRaw` for a pointer that is not a machine word: no memory hands one out. It passes on the
header memory alone, so that the `Table` of `Store.raw` is never built as an object. -/
@[inline] def aliveRawSlow (t : Table) (kd r : Nat) : Bool := aliveMemSlow t.hdr kd r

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
  aliveRaw (st.raw (cls k)) (kindIdx k) p.raw

/-! ### The memories and the view agree on every slot but `0` -/

/-- Comparing a header word of the view with a live header is comparing the memory's: they differ
at slot `0` only, where both are dead. -/
theorem Store.hdr_eq_mkHdr (st : Store K) (c : Fin numCls) (kd s : Nat) {g : Nat}
    (hg : g ≤ maxGen) :
    ((st.tab c).hdr.read s == mkHdr kd g) = ((st.hmem c).read s == mkHdr kd g) := by
  show (((st.hmem c).write 0 (deadHdr 0 maxGen)).read s == mkHdr kd g) = _
  by_cases hs : s = 0
  case neg => rw [Mem.read_write_of_ne _ _ hs]
  subst hs
  rw [Mem.read_write_self, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun e => absurd e.symm (mkHdr_ne_deadHdr _ _ hg (Nat.le_refl _)), fun e => ?_⟩
  have h := st.dead0 c
  change hdrAlive ((st.hmem c).read 0) = false at h
  rw [e, mkHdr_alive _ hg] at h
  exact Bool.noConfusion h

theorem aliveRaw_raw (st : Store K) (c : Fin numCls) (kd r : Nat) :
    aliveRaw (st.raw c) kd r = aliveRaw (st.tab c) kd r := by
  rw [aliveRaw_eq, aliveRaw_eq]
  exact (st.hdr_eq_mkHdr c _ _ (genOf_le r)).symm

theorem Store.alive_def (st : Store K) {k : K} (p : Ptr k) :
    st.alive p = aliveRaw (st.tab (cls k)) (kindIdx k) p.raw :=
  aliveRaw_raw st _ _ _

/-- A live pointer names a slot after `0`: slot `0` is retired in the view. -/
theorem Store.slot_ne_zero_of_alive {st : Store K} {k : K} {p : Ptr k} (h : st.alive p = true) :
    slotOf p.raw ≠ 0 := by
  intro hs
  rw [Store.alive_def, aliveRaw_eq, hs, beq_iff_eq] at h
  change ((st.hmem (cls k)).write 0 (deadHdr 0 maxGen)).read 0 = _ at h
  rw [Mem.read_write_self] at h
  exact mkHdr_ne_deadHdr _ _ (genOf_le _) (Nat.le_refl _) h.symm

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

/-- A word of a field of a live object is not at address `0`, where `next` is. -/
theorem field_addr_ne_zero {k : K} {r j : Nat} (hr : slotOf r ≠ 0) (hj : j < slotWidth k) :
    slotBase (slotWidth k) r + j ≠ 0 := by
  unfold slotBase
  have : 0 < slotOf r * slotWidth k := Nat.mul_pos (Nat.pos_of_ne_zero hr) (by omega)
  omega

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

/-! ### The reads of a live object are the reads of the view -/

theorem readF_raw (st : Store K) (c : Fin numCls) {k : K} {r : Nat} (hr : slotOf r ≠ 0)
    (f : Field k) :
    readF (st.raw c) (slotBase (slotWidth k) r) f = readF (st.tab c) (slotBase (slotWidth k) r) f := by
  funext i
  refine (Mem.read_write_of_ne (st.fmem c) 0 (field_addr_ne_zero (k := k) hr ?_)).symm
  have := index_fit (K := K) f
  have := i.isLt
  omega

theorem valAt_raw (st : Store K) (c : Fin numCls) {k : K} {r : Nat} (hr : slotOf r ≠ 0)
    (f : Field k) :
    valAt (st.raw c) (slotBase (slotWidth k) r) f =
      (codec f).decN (readF (st.tab c) (slotBase (slotWidth k) r) f) := by
  rw [valAt_eq, readF_raw st c hr]

/-- The field `f` of the object `p`, off a pointer already known to be a machine word. -/
@[inline] def Store.getFast (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (u : USize) (_h : u.toNat = p.raw) : Ty f :=
  let t := st.raw (cls k)
  if aliveRawU t (kindIdx k) u p.raw then valAtU t (baseOfU (slotWidth k) u) f
  else dflt f

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`.

The address is guarded once, as `get2` guards it: a pointer that is a machine word has its header
address and its field address computed in registers. -/
@[inline] def Store.get (st : Store K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.getFast p f u h
  else if st.alive p then valAt (st.raw (cls k)) (slotBase (slotWidth k) p.raw) f
  else dflt f

theorem Store.get_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) :
    st.get p f =
      if st.alive p then (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f)
      else dflt f := by
  have key : st.get p f =
      if st.alive p then valAt (st.raw (cls k)) (slotBase (slotWidth k) p.raw) f else dflt f := by
    simp only [Store.get, Store.getFast, Store.alive]
    split
    · rename_i h
      rw [aliveRawU_eq _ _ h, valAtU_eq _ _ h]
      rfl
    · rfl
  rw [key]
  by_cases h : st.alive p = true
  · rw [ite_eq_left h, ite_eq_left h, valAt_raw st _ (Store.slot_ne_zero_of_alive h)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `get` for a pointer known to be alive: it does not test liveness. The address is guarded once,
as `get` guards it. -/
@[inline] def Store.getA (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (_h : st.alive p) : Ty f :=
  let u := p.raw.toUSize
  if u.toNat = p.raw then valAtU (st.raw (cls k)) (baseOfU (slotWidth k) u) f
  else valAt (st.raw (cls k)) (slotBase (slotWidth k) p.raw) f

theorem Store.getA_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f) := by
  have hr := Store.slot_ne_zero_of_alive h
  simp only [Store.getA]
  split
  · rename_i hu; rw [valAtU_eq _ _ hu, valAt_raw st _ hr]
  · rw [valAt_raw st _ hr]

theorem Store.getA_eq_get' (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = st.get p f := by
  rw [Store.getA_eq, Store.get_eq]
  simp [h]

/-- Test whether `p` is alive and, if it is, read its field `f`: `live` is given the proof and the
value, `dead` runs otherwise. The address is guarded once for both reads, where `alive` followed by
`getA` guards it twice. `visit_eq` says it is that pair. -/
@[inline] def Store.visit {β : Type} (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (live : st.alive p → Ty f → β) (dead : Unit → β) : β :=
  let u := p.raw.toUSize
  if hu : u.toNat = p.raw then
    if h : aliveRawU (st.raw (cls k)) (kindIdx k) u p.raw then
      live ((aliveRawU_eq _ _ hu).symm.trans h) (valAtU (st.raw (cls k)) (baseOfU (slotWidth k) u) f)
    else dead ()
  else if h : st.alive p then
    live h (valAt (st.raw (cls k)) (slotBase (slotWidth k) p.raw) f)
  else dead ()

theorem Store.visit_eq {β : Type} (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (live : st.alive p → Ty f → β) (dead : Unit → β) :
    st.visit p f live dead = if h : st.alive p then live h (st.get p f) else dead () := by
  have hv : ∀ h : st.alive p, valAt (st.raw (cls k)) (slotBase (slotWidth k) p.raw) f = st.get p f :=
    fun h => by rw [valAt_raw st _ (Store.slot_ne_zero_of_alive h), Store.get_eq, ite_eq_left h]
  simp only [Store.visit]
  split
  · rename_i hu
    have ha : aliveRawU (st.raw (cls k)) (kindIdx k) p.raw.toUSize p.raw = st.alive p :=
      aliveRawU_eq _ _ hu
    by_cases h : st.alive p = true
    · rw [dite_cond_eq_true (eq_true (ha.trans h)), dite_cond_eq_true (eq_true h),
        valAtU_eq _ _ hu, hv h]
    · rw [dite_cond_eq_false (eq_false (fun e => h (ha.symm.trans e))),
        dite_cond_eq_false (eq_false h)]
  · by_cases h : st.alive p = true
    · rw [dite_cond_eq_true (eq_true h), dite_cond_eq_true (eq_true h), hv h]
    · rw [dite_cond_eq_false (eq_false h), dite_cond_eq_false (eq_false h)]

/-- Two fields of one object off a pointer already known to be a machine word: the slot number,
the header address and both field addresses are computed in registers. -/
@[inline] def Store.get2Fast (st : Store K) {k : K} (p : Ptr k) (f g : Field k)
    (u : USize) (_h : u.toNat = p.raw) : Ty f × Ty g :=
  let t := st.raw (cls k)
  if aliveRawU t (kindIdx k) u p.raw then
    let b := baseOfU (slotWidth k) u
    (valAtU t b f, valAtU t b g)
  else (dflt f, dflt g)

theorem Store.get2Fast_eq (st : Store K) {k : K} (p : Ptr k) (f g : Field k)
    (u : USize) (h : u.toNat = p.raw) :
    st.get2Fast p f g u h = (st.get p f, st.get p g) := by
  simp only [Store.get2Fast, Store.get_eq, Store.alive]
  rw [aliveRawU_eq _ _ h]
  by_cases ha : aliveRaw (st.raw (cls k)) (kindIdx k) p.raw = true
  · have hr := Store.slot_ne_zero_of_alive (st := st) (p := p) ha
    simp only [ha, ite_true, valAtU_eq _ _ h, valAt_raw st _ hr]
  · simp only [ha, Bool.false_eq_true, ite_false]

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
    let t := st.raw (cls k)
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
    by_cases ha : aliveRaw (st.raw (cls k)) (kindIdx k) p.raw = true
    · have hr := Store.slot_ne_zero_of_alive (st := st) (p := p) ha
      simp only [ha, ite_true, valAt_raw st _ hr]
    · simp only [ha, Bool.false_eq_true, ite_false]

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

/-! ### A new object's one-word fields, written with one bounds check

`slot_schema` gives a kind whose data fields are all one word a writer that is `Mem.block`: one test
that the slot's words are inside the memory, and then a store a field. `blockOk_field` adds a field
to such a run, and its `slow` is the plain write of the field, out of line. -/

/-- The word of a one-word field. -/
@[inline] def fieldW {k : K} (f : Field k) (v : Ty f) : UInt64 :=
  if h : (codec f).words = 1 then (codec f).encW v ⟨0, by omega⟩ else 0

/-- Whether the word of `fieldW` is what the field holds: always, but for a pointer too large for
a word, and for a field that is not one word. -/
@[inline] def fieldOk {k : K} (f : Field k) (v : Ty f) : Bool :=
  if h : (codec f).words = 1 then
    !(codec f).wide || (fieldW f v).toNat == (codec f).encN v ⟨0, by omega⟩
  else false

/-- `writeField`, out of line. -/
@[noinline] def writeFieldOut (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f) : Mem :=
  writeField m o f v

theorem writeField_of_fieldOk (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    (h : fieldOk f v = true) : writeField m o f v = m.write o (fieldW f v).toNat := by
  unfold fieldOk at h
  split at h
  case isFalse => exact Bool.noConfusion h
  case isTrue hw =>
    have he : (fieldW f v) = (codec f).encW v ⟨0, by omega⟩ := dite_eq_left hw
    unfold writeField
    rw [dite_eq_left hw]
    split
    · rename_i hd
      rw [Mem.writeU64_eq, he, Nat.add_zero]
    · rename_i hd
      have hd' : (codec f).wide = true := by simpa using hd
      rw [hd'] at h
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h
      unfold writeOne
      rw [ite_eq_left hd', Nat.add_zero, h]

/-- A run of writes and one more one-word field. -/
theorem blockOk_field {n : Nat} {ok : Bool} {fast : (a : USize) → Bytes.Win a n → Bytes.Win a n}
    {slow : Mem → Nat → Mem} (h : Mem.BlockOk n ok fast slow) (i : Nat) (hi : i < n) {k : K}
    (f : Field k) (v : Ty f) :
    Mem.BlockOk n (ok && fieldOk f v) (fun a w => (fast a w).put i hi (fieldW f v))
      (fun m base => writeFieldOut (slow m base) (base + i) f v) := by
  refine ⟨h.1, fun hok a w => ?_⟩
  rw [Bool.and_eq_true] at hok
  refine ((Mem.blockOk_snoc h i hi (fieldW f v)).2 hok.1 a w).trans ?_
  exact (writeField_of_fieldOk _ _ f v hok.2).symm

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

A pointer that is a machine word takes `writeFieldAt`, where the slot address, the field addresses
and the bounds compare inside each write are all registers; one that is not — at or above `2 ^ 64`,
which no memory can hand out — takes the `Nat` path. -/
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
  if aliveRawU (st.raw (cls k)) (kindIdx k) u p.raw then
    st.modifyFld (cls k) fun fld => writeFieldAt fld (baseOfU (slotWidth k) u) f v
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
    st.modifyFld (cls k) fun fld => writeField fld (slotBase (slotWidth k) p.raw + index f) f v
  else st

/-- `set` on either path is the write at the `Nat` address: the shape every law below is proved
against. -/
theorem Store.set_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    st.set p f v =
      if st.alive p then
        st.modifyFld (cls k) fun fld => writeField fld (slotBase (slotWidth k) p.raw + index f) f v
      else st := by
  simp only [Store.set, Store.setFast, Store.alive]
  split
  case isFalse => rfl
  case isTrue h =>
    rw [aliveRawU_eq _ _ h]
    simp only [writeFieldAt_eq _ _ _ h]
    rfl

/-- `set` for a pointer known to be alive: it does not test liveness. The liveness a caller
already holds then covers a read and a write of the same object rather than only the read, which
is what `setA_eq` lets it do. -/
@[inline] def Store.setA (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (_h : st.alive p) : Store K :=
  st.modifyFld (cls k) fun fld => writeFieldG fld p.raw f v

theorem Store.setA_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) : st.setA p f v h = st.set p f v := by
  rw [Store.set_eq, ite_eq_left h]
  unfold Store.setA
  exact congrArg _ (funext fun m => by simp only [writeFieldG_eq])

/-- Change one field of an object, reading it and writing it back with one liveness check.

`get` then `set` checks liveness twice, and each check is a read of the header memory. `modify_eq`
says this is that `set` of that `get`, so a dead pointer still changes nothing. -/
@[inline] def Store.modifyFast (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) (u : USize) (_h : u.toNat = p.raw) : Store K :=
  if aliveRawU (st.raw (cls k)) (kindIdx k) u p.raw then
    st.modifyFld (cls k) fun fld =>
      let b := baseOfU (slotWidth k) u
      let v := g (valAtU ⟨fld, fld, 0, 0⟩ b f)
      writeFieldAt fld b f v
  else st

@[inline] def Store.modify (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : Store K :=
  let u := p.raw.toUSize
  if h : u.toNat = p.raw then st.modifyFast p f g u h
  else if h : st.alive p then
    let v := g (st.getA p f h)
    st.modifyFld (cls k) fun fld => writeField fld (slotBase (slotWidth k) p.raw + index f) f v
  else st

/-- Two writes of one memory that agree on the memory the store holds are one write. -/
theorem Store.modifyFld_congr (st : Store K) (c : Fin numCls) {g h : Mem → Mem}
    (e : g (st.fmem c) = h (st.fmem c)) : st.modifyFld c g = st.modifyFld c h := by
  refine Store.mems_inj ?_
  show Vector.set _ (2 * c.val + 1) (g (st.fmem c)) (fldIx c)
    = Vector.set _ (2 * c.val + 1) (h (st.fmem c)) (fldIx c)
  rw [e]

theorem Store.modify_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    st.modify p f g = st.set p f (g (st.get p f)) := by
  rw [Store.set_eq]
  simp only [Store.modify, Store.modifyFast]
  split
  · rename_i h
    rw [aliveRawU_eq _ _ h]
    change (if st.alive p then _ else st) = _
    by_cases ha : st.alive p = true
    · rw [ite_eq_left ha, ite_eq_left ha]
      refine Store.modifyFld_congr st _ ?_
      have hv : valAtU ⟨st.fmem (cls k), st.fmem (cls k), 0, 0⟩ (baseOfU (slotWidth k) p.raw.toUSize)
          f = st.get p f := by
        rw [Store.get_eq, ite_eq_left ha, valAtU_eq _ _ h,
          ← valAt_raw st _ (Store.slot_ne_zero_of_alive ha)]
        rfl
      simp only [hv, writeFieldAt_eq _ _ _ h]
    · rw [ite_eq_right ha, ite_eq_right ha]
  · split
    case isTrue h => rw [Store.getA_eq_get']
    case isFalse h => rfl

/-! ## Allocating and freeing

An allocation reads and writes the two memories of one class, a free the header memory alone. Each
is stated on the memories in `Nat` arithmetic (`claimM`, `freeM`), which is what the theorems use,
and run on machine words, going back to the `Nat` one, out of line, when a word it reads does not
fit (`claimK` and `claimK_eq`, `freeM_eq_fast`). `claim` and `freeAt` are the same two steps on
the view. -/

/-- The pointer of a slot taken from the table, the slot, and the table with the slot live: the
first slot on the free list, or the next never-used one. The generation of the slot is one more
than the one its header holds; a never-used slot's header is zero, which is what `TabWf.above`
says, so its generation is `1`. -/
def claim (t : Table) (kd : Nat) : Nat × Nat × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if head == 0 then
      (mkRaw next 1, next, ⟨hdr.write next (mkHdr kd 1), fld, next + 1, 0⟩)
    else
      let h := hdr.read head
      let g := genOfH h + 1
      (mkRaw head g, head, ⟨hdr.write head (mkHdr kd g), fld, next, linkOf h⟩)

/-- `claim` on the header memory and the field memory of a class: the pointer, the slot, and the
two memories after.

The never-used slot is `next`, read from word `0` of the field memory, and never `0`: every store an
operation made has it at least `1`, and the test is what lets `Store.dead0` be kept by every store
there is. -/
def claimM (hdr fld : Mem) (kd : Nat) : Nat × Nat × Mem × Mem :=
  let head := linkOf (hdr.read 0)
  if head == 0 then
    let n := fld.read 0
    let next := if n = 0 then 1 else n
    (mkRaw next 1, next, hdr.write next (mkHdr kd 1), fld.write 0 (next + 1))
  else
    let h := hdr.read head
    let g := genOfH h + 1
    (mkRaw head g, head, (hdr.write 0 (deadHdr (linkOf h) maxGen)).write head (mkHdr kd g), fld)

/-- The word that says a cut-off read (`Mem.readSat`) did not fit. -/
@[inline] def satWord : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The live header of kind number `kd` at generation `g`, as a word. -/
@[inline] def liveW (kd : Nat) (g : UInt64) : UInt64 :=
  g + (2 ^ 19 : Nat).toUInt64 + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64

theorem toNat_liveW {kd : Nat} {g : UInt64} (hk : kd >>> 20 < 2 ^ 11) (hg : g.toNat ≤ maxGen) :
    (liveW kd g).toNat = mkHdr kd g.toNat := by
  unfold liveW mkHdr maxGen at *
  u64_omega

/-- `claimM` out of line, for the values that do not fit a word. -/
@[noinline] def claimSlow (hdr fld : Mem) (kd : Nat) : Nat × Nat × Mem × Mem := claimM hdr fld kd

private theorem usize_round {a : UInt64} (h : a.toUSize.toUInt64 = a) : a.toUSize.toNat = a.toNat := by
  conv => rhs; rw [← h]
  rw [USize.toNat_toUInt64]

private theorem readSat_fit {m : Mem} {a : USize} (h : m.readSat a ≠ satWord) :
    m.read a.toNat = (m.readSat a).toNat := by
  have e := Mem.toNat_readSat m a
  have hs : (m.readSat a).toNat ≠ 2 ^ 64 - 1 := fun c => h (UInt64.toNat_inj.mp (by rw [c]; rfl))
  omega

/-- What a cut-off read of word `0` says of the free list's head. -/
private theorem claim_head {hdr : Mem} (h0 : hdr.readSat 0 ≠ satWord) :
    ((hdr.readSat 0) >>> 20).toNat = linkOf (hdr.read 0) := by
  have e0 : hdr.read 0 = (hdr.readSat 0).toNat := by
    have := readSat_fit h0; simpa using this
  rw [e0]; unfold linkOf
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

/-! `claimK`'s two branches on machine words are `claimM`: slot numbers and links below `2 ^ 44`,
which is every one a store can reach, keep the pointer and the header words inside 64 bits. -/

/-- The never-used slot. The one compare `next - 1 < 2 ^ 44` is `1 ≤ next ≤ 2 ^ 44`: `0` wraps. -/
private theorem claimM_new_words {hdr fld : Mem} {kd : Nat} (hk : kd >>> 20 < 2 ^ 11)
    (h0 : hdr.readSat 0 ≠ satWord) (hh : ((hdr.readSat 0 >>> 20) == 0) = true)
    (hn : fld.readSat 0 - 1 < (0x100000000000 : UInt64))
    (hu : (fld.readSat 0).toUSize.toUInt64 = fld.readSat 0) :
    claimM hdr fld kd =
      ((fld.readSat 0 * (0x80000 : UInt64) + 1).toNat, (fld.readSat 0).toNat,
        hdr.writeAtU64 (fld.readSat 0).toUSize (liveW kd 1),
        fld.writeAtU64 0 (fld.readSat 0 + 1)) := by
  have hh' : linkOf (hdr.read 0) = 0 := by
    rw [← claim_head h0, beq_iff_eq.mp hh]; rfl
  have hpos : 1 ≤ (fld.readSat 0).toNat ∧ (fld.readSat 0).toNat ≤ 2 ^ 44 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at hn
    have := (fld.readSat 0).toNat_lt
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e2 : (0x100000000000 : UInt64).toNat = 2 ^ 44 := rfl
    omega
  have en : fld.read 0 = (fld.readSat 0).toNat := by
    have e := Mem.toNat_readSat fld 0
    simp only [USize.toNat_zero] at e
    omega
  have ha := usize_round hu
  unfold claimM
  dsimp only
  rw [hh', en]
  simp only [beq_self_eq_true, ite_true, show (fld.readSat 0).toNat ≠ 0 by omega, ite_false]
  simp only [Mem.writeAtU64_eq, Mem.writeU64_eq, ha]
  rw [toNat_liveW hk (by decide)]
  simp only [USize.toNat_zero]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
  · show mkRaw _ 1 = _
    unfold mkRaw
    u64_omega
  · dsimp only
    congr 1
    u64_omega

/-- The first slot on the free list. -/
private theorem claimM_reuse_words {hdr fld : Mem} {kd : Nat} (hk : kd >>> 20 < 2 ^ 11)
    (h0 : hdr.readSat 0 ≠ satWord) (hh : ¬ ((hdr.readSat 0 >>> 20) == 0) = true)
    (hu : (hdr.readSat 0 >>> 20).toUSize.toUInt64 = hdr.readSat 0 >>> 20)
    (hs : hdr.readSat (hdr.readSat 0 >>> 20).toUSize ≠ satWord) :
    claimM hdr fld kd =
      (((hdr.readSat 0 >>> 20) * (0x80000 : UInt64)
          + (hdr.readSat (hdr.readSat 0 >>> 20).toUSize % (0x80000 : UInt64) + 1)).toNat,
        (hdr.readSat 0 >>> 20).toNat,
        (hdr.writeAtU64 0 (((hdr.readSat (hdr.readSat 0 >>> 20).toUSize >>> 20)
          * (0x100000 : UInt64)) + (0x7FFFF : UInt64))).writeAtU64 (hdr.readSat 0 >>> 20).toUSize
            (liveW kd (hdr.readSat (hdr.readSat 0 >>> 20).toUSize % (0x80000 : UInt64) + 1)),
        fld) := by
  have elink := claim_head h0
  have e0 : hdr.read 0 = (hdr.readSat 0).toNat := by
    have := readSat_fit h0; simpa using this
  have hh' : linkOf (hdr.read 0) ≠ 0 := by
    rw [← elink]
    intro c
    exact hh (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [c]; rfl)))
  have ha := usize_round hu
  have eh := readSat_fit hs
  rw [ha, elink] at eh
  have hlink : linkOf (hdr.read 0) < 2 ^ 44 := by
    rw [← elink, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := (hdr.readSat 0).toNat_lt
    have e : (20 : UInt64).toNat % 64 = 20 := rfl
    rw [e]; omega
  unfold claimM
  dsimp only
  rw [ite_eq_right (by simpa using hh')]
  simp only [Mem.writeAtU64_eq, Mem.writeU64_eq, ha, elink, USize.toNat_zero]
  have hg : (hdr.readSat ((hdr.readSat 0) >>> 20).toUSize % 0x80000 + 1).toNat
      = genOfH (hdr.read (linkOf (hdr.read 0))) + 1 := by
    rw [eh, genOfH_eq]
    u64_omega
  have hgle : genOfH (hdr.read (linkOf (hdr.read 0))) + 1 ≤ 2 ^ 19 := by
    rw [genOfH_eq]; omega
  have hlv : (liveW kd (hdr.readSat ((hdr.readSat 0) >>> 20).toUSize % 0x80000 + 1)).toNat
      = mkHdr kd (genOfH (hdr.read (linkOf (hdr.read 0))) + 1) := by
    rw [← hg]
    revert hg
    generalize (hdr.readSat ((hdr.readSat 0) >>> 20).toUSize % 0x80000 + 1) = g
    intro hg
    unfold liveW mkHdr
    u64_omega
  have hdead : (((hdr.readSat ((hdr.readSat 0) >>> 20).toUSize >>> 20) * 0x100000) + 0x7FFFF).toNat
      = deadHdr (linkOf (hdr.read (linkOf (hdr.read 0)))) maxGen := by
    rw [eh]
    unfold deadHdr linkOf maxGen
    have := (hdr.readSat ((hdr.readSat 0) >>> 20).toUSize).toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have e1 : (20 : UInt64).toNat % 64 = 20 := rfl
    have e2 : (0x100000 : UInt64).toNat = 2 ^ 20 := rfl
    have e3 : (0x7FFFF : UInt64).toNat = 2 ^ 19 - 1 := rfl
    rw [e1, e2, e3]
    omega
  rw [hdead, hlv]
  refine Prod.ext ?_ rfl
  show mkRaw _ _ = _
  unfold mkRaw
  rw [UInt64.toNat_add, UInt64.toNat_mul, hg, elink]
  have e : (0x80000 : UInt64).toNat = 2 ^ 19 := rfl
  rw [e]
  omega

/-- A claim leaves word `0` of the header memory dead. -/
theorem claimM_dead0 {hdr fld : Mem} (kd : Nat) (h : hdrAlive (hdr.read 0) = false) :
    hdrAlive ((claimM hdr fld kd).2.2.1.read 0) = false := by
  unfold claimM
  dsimp only
  split
  · dsimp only
    rw [Mem.read_write_of_ne _ _ (show (0 : Nat) ≠ (if fld.read 0 = 0 then 1 else fld.read 0) by
      split <;> omega)]
    exact h
  · rename_i hh
    have hne : (0 : Nat) ≠ linkOf (hdr.read 0) := fun e => hh (by rw [← e]; rfl)
    dsimp only
    rw [Mem.read_write_of_ne _ _ hne, Mem.read_write_self]
    exact deadHdr_not_alive _ (Nat.le_refl _)

/-- The free path's word `0` is a dead header. -/
private theorem deadWord_dead (h : UInt64) :
    hdrAlive (((h >>> 20) * (0x100000 : UInt64)) + (0x7FFFF : UInt64)).toNat = false := by
  have e : (((h >>> 20) * (0x100000 : UInt64)) + (0x7FFFF : UInt64)).toNat
      = deadHdr (h.toNat / 2 ^ 20) maxGen := by
    unfold deadHdr maxGen
    have := h.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have e1 : (20 : UInt64).toNat % 64 = 20 := rfl
    have e2 : (0x100000 : UInt64).toNat = 2 ^ 20 := rfl
    have e3 : (0x7FFFF : UInt64).toNat = 2 ^ 19 - 1 := rfl
    rw [e1, e2, e3]
    omega
  rw [e]
  exact deadHdr_not_alive _ (Nat.le_refl _)

/-- `claimM` as it is run: on machine words, going back to `claimM` out of line when a word it
reads does not fit, and with what is done with the result passed in.

An allocation takes both memories out of the array and then claims, and the compiler keeps that
order only if the claim's result is never a value it takes apart. Where it is one — a tuple coming
out of the branches — the two writes that empty the slots are moved past the claim into the code
that takes it apart, the header memory is still in the array when it is written, and every
allocation copies it.

`ret` is also handed the proof that word `0` of the header memory it gets is still dead. -/
@[inline] def claimK {α : Type} (hdr fld : Mem) (kd : Nat) (hh : hdrAlive (hdr.read 0) = false)
    (ret : Nat → Nat → (hdr' : Mem) → Mem → hdrAlive (hdr'.read 0) = false → α) : α :=
  let slow : Unit → α := fun _ =>
    match e : claimSlow hdr fld kd with
    | (a, b, c, d) => ret a b c d (by
        have := claimM_dead0 (fld := fld) kd hh
        rw [show claimM hdr fld kd = (a, b, c, d) from e] at this
        exact this)
  if kd >>> 20 < 2 ^ 11 && hdr.readSat 0 != satWord then
    let head := hdr.readSat 0 >>> 20
    if c1 : (head == 0) = true then
      let next := fld.readSat 0
      if c2 : (next - 1 < (0x100000000000 : UInt64) && next.toUSize.toUInt64 == next) = true then
        ret (next * (0x80000 : UInt64) + 1).toNat next.toNat
          (hdr.writeAtU64 next.toUSize (liveW kd 1)) (fld.writeAtU64 0 (next + 1)) (by
            have hne : (0 : Nat) ≠ next.toUSize.toNat := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c2
              rw [usize_round c2.2]
              intro e
              have : next = 0 := UInt64.toNat_inj.mp e.symm
              rw [this] at c2
              exact absurd c2.1 (by decide)
            rw [Mem.writeAtU64_eq, Mem.read_writeU64_of_ne _ _ hne]
            exact hh)
      else slow ()
    else
      let h := hdr.readSat head.toUSize
      if c2 : (head.toUSize.toUInt64 == head && h != satWord) = true then
        let g := h % (0x80000 : UInt64) + 1
        ret (head * (0x80000 : UInt64) + g).toNat head.toNat
          ((hdr.writeAtU64 0 (((h >>> 20) * (0x100000 : UInt64)) + (0x7FFFF : UInt64))).writeAtU64
            head.toUSize (liveW kd g)) fld (by
            have hne : (0 : Nat) ≠ head.toUSize.toNat := by
              simp only [Bool.and_eq_true, beq_iff_eq] at c2
              rw [usize_round c2.1]
              intro e
              have : head = 0 := UInt64.toNat_inj.mp e.symm
              exact c1 (by rw [this]; rfl)
            rw [Mem.writeAtU64_eq, Mem.read_writeU64_of_ne _ _ hne, Mem.writeAtU64_eq,
              USize.toNat_zero, Mem.read_writeU64, ite_eq_left rfl]
            exact deadWord_dead h)
      else slow ()
  else slow ()

/-- `claimK` is `claimM` with what is done with the result applied to it. -/
theorem claimK_eq {α : Type} (hdr fld : Mem) (kd : Nat) (hh : hdrAlive (hdr.read 0) = false)
    (ret : Nat → Nat → (hdr' : Mem) → Mem → hdrAlive (hdr'.read 0) = false → α) :
    claimK hdr fld kd hh ret =
      ret (claimM hdr fld kd).1 (claimM hdr fld kd).2.1 (claimM hdr fld kd).2.2.1
        (claimM hdr fld kd).2.2.2 (claimM_dead0 kd hh) := by
  have key : ∀ (q : Nat × Nat × Mem × Mem) (hq : hdrAlive (q.2.2.1.read 0) = false) a b c d pf,
      (a, b, c, d) = q → ret a b c d pf = ret q.1 q.2.1 q.2.2.1 q.2.2.2 hq := by
    rintro q hq a b c d pf rfl; rfl
  have hs : claimSlow hdr fld kd = claimM hdr fld kd := rfl
  unfold claimK
  dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h0
    split
    · rename_i h1
      split
      · rename_i h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        exact key _ _ _ _ _ _ _ (claimM_new_words h0.1 h0.2 h1 h2.1 h2.2).symm
      · exact key _ _ _ _ _ _ _ hs
    · rename_i h1
      split
      · rename_i h2
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
        exact key _ _ _ _ _ _ _ (claimM_reuse_words h0.1 h0.2 h1 h2.1 h2.2).symm
      · exact key _ _ _ _ _ _ _ hs
  · exact key _ _ _ _ _ _ _ hs

/-- Mark the slot of `r` dead in the header memory and push it on the free list whose head is in
word `0`, linking the old head into its header. A slot at its last generation is retired instead
and stays off the list. -/
def freeM (hdr : Mem) (r : Nat) : Mem :=
  if genOf r < maxGen then
    (hdr.write (slotOf r) (deadHdr (linkOf (hdr.read 0)) (genOf r))).write 0
      (deadHdr (slotOf r) maxGen)
  else hdr.write (slotOf r) (deadHdr 0 (genOf r))

/-- `freeM` out of line, for the values that do not fit a word. -/
@[noinline] def freeSlow (hdr : Mem) (r : Nat) : Mem := freeM hdr r

/-- `freeM` on machine words. -/
@[inline] def freeFast (hdr : Mem) (r : Nat) : Mem :=
  let u := r.toUSize
  if u.toNat = r then
    let s := slotOfU u
    let g := u.toUInt64 % (0x80000 : UInt64)
    if g < (0x7FFFF : UInt64) then
      let h0 := hdr.readSat 0
      if h0 != satWord && s.toUInt64 < (0x100000000000 : UInt64) then
        (hdr.writeAtU64 s (g + (h0 >>> 20) * (0x100000 : UInt64))).writeAtU64 0
          (s.toUInt64 * (0x100000 : UInt64) + (0x7FFFF : UInt64))
      else freeSlow hdr r
    else hdr.writeAtU64 s g
  else freeSlow hdr r

@[csimp] theorem freeM_eq_fast : @freeM = @freeFast := by
  funext hdr r
  unfold freeFast
  dsimp only
  split
  case isFalse => rfl
  rename_i hu
  have hs : (slotOfU r.toUSize).toNat = slotOf r := slotOfU_toNat hu
  have hg : (r.toUSize.toUInt64 % (0x80000 : UInt64)).toNat = genOf r := by
    rw [UInt64.toNat_mod, USize.toNat_toUInt64, hu]; rfl
  have hlt : (r.toUSize.toUInt64 % (0x80000 : UInt64) < 0x7FFFF) ↔ genOf r < maxGen := by
    rw [UInt64.lt_iff_toNat_lt, hg]; rfl
  split
  · rename_i h
    split
    case isFalse => rfl
    rename_i h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h'
    obtain ⟨h0, hsm⟩ := h'
    have e0 : hdr.read 0 = (hdr.readSat 0).toNat := by
      have := readSat_fit h0; simpa using this
    have hsm' : slotOf r < 2 ^ 44 := by
      rw [UInt64.lt_iff_toNat_lt, USize.toNat_toUInt64, hs] at hsm
      exact hsm
    have hgl := hlt.mp h
    unfold freeM
    rw [ite_eq_left hgl]
    simp only [Mem.writeAtU64_eq, Mem.writeU64_eq, hs, USize.toNat_zero]
    have w1 : (r.toUSize.toUInt64 % (0x80000 : UInt64) + (hdr.readSat 0 >>> 20) * 0x100000).toNat
        = deadHdr (linkOf (hdr.read 0)) (genOf r) := by
      rw [e0]
      unfold deadHdr linkOf
      have := (hdr.readSat 0).toNat_lt
      have e1 : (20 : UInt64).toNat % 64 = 20 := rfl
      have e2 : (0x100000 : UInt64).toNat = 2 ^ 20 := rfl
      have e3 : (0x80000 : UInt64).toNat = 2 ^ 19 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        UInt64.toNat_mod, USize.toNat_toUInt64, hu, e1, e2, e3, genOf_eq]
      omega
    have w2 : ((slotOfU r.toUSize).toUInt64 * 0x100000 + 0x7FFFF).toNat
        = deadHdr (slotOf r) maxGen := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, USize.toNat_toUInt64, hs]
      unfold deadHdr maxGen
      have e2 : (0x100000 : UInt64).toNat = 2 ^ 20 := rfl
      have e3 : (0x7FFFF : UInt64).toNat = 2 ^ 19 - 1 := rfl
      rw [e2, e3]
      omega
    rw [← w1, ← w2]
  · rename_i h
    have hgl : ¬ genOf r < maxGen := fun c => h (hlt.mpr c)
    unfold freeM
    rw [ite_eq_right hgl]
    simp only [Mem.writeAtU64_eq, Mem.writeU64_eq, hs, hg]
    simp [deadHdr]

/-- A free of a slot after `0` leaves word `0` of the header memory dead. -/
theorem freeM_dead0 {hdr : Mem} {r : Nat} (hr : slotOf r ≠ 0) (h : hdrAlive (hdr.read 0) = false) :
    hdrAlive ((freeM hdr r).read 0) = false := by
  unfold freeM
  split
  · rw [Mem.read_write_self]
    exact deadHdr_not_alive _ (Nat.le_refl _)
  · rw [Mem.read_write_of_ne _ _ (fun e => hr e.symm)]
    exact h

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

/-- The two memories of class `c` of `a` replaced. -/
@[inline] def Store.putBoth (a : Vector Mem (2 * (numCls + 1)))
    (h : ∀ d : Fin numCls, hdrAlive ((a[2 * d.val]'(hdrIx d)).read 0) = false)
    (c : Fin numCls) (hdr fld : Mem) (hh : hdrAlive (hdr.read 0) = false) : Store K :=
  ⟨(a.set (2 * c.val) hdr (hdrIx c)).set (2 * c.val + 1) fld (fldIx c),
   dead0_set (dead0_set h _ _ _ (fun _ _ => hh)) _ _ _ (fun d e => by omega)⟩

/-- Both memories of a class taken out of the array, so that writes to them are in place. -/
theorem dead0_takeBoth {a : Vector Mem (2 * (numCls + 1))}
    (h : ∀ d : Fin numCls, hdrAlive ((a[2 * d.val]'(hdrIx d)).read 0) = false) (c : Fin numCls) :
    ∀ d : Fin numCls, hdrAlive
      ((((a.set (2 * c.val) Mem.empty (hdrIx c)).set (2 * c.val + 1) Mem.empty
        (fldIx c))[2 * d.val]'(hdrIx d)).read 0) = false :=
  dead0_set (dead0_set h _ _ _ (fun _ _ => by rw [Mem.read_empty]; exact zero_not_alive))
    _ _ _ (fun d e => by omega)

/-- A new object of kind `k`, its field words written by `wr` from the first word of its slot. -/
@[inline] def Store.allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) : Ptr k × Store K :=
  match st with
  | ⟨a, h⟩ =>
    let c := cls k
    let hdr := a[2 * c.val]'(hdrIx c)
    let fld := a[2 * c.val + 1]'(fldIx c)
    -- Both memories are taken out before they are written, so nothing is shared.
    let a' := (a.set (2 * c.val) Mem.empty (hdrIx c)).set (2 * c.val + 1) Mem.empty (fldIx c)
    claimK hdr fld (kindIdx k) (h c) fun r s hdr' fld' e =>
      (⟨r⟩, Store.putBoth a' (dead0_takeBoth h c) c hdr' (wr fld' (baseOf (slotWidth k) s)) e)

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

/-- The loop of `allocBatchW` on the two memories of one class: claim a slot, write the fields at
the slot's base, and carry on with the memories the claim and the writes left. They are loop
variables, so they are never put back into the array in between. -/
@[specialize] def allocLoopW (k : K) (wr : Nat → Mem → Nat → Mem) :
    Nat → Nat → (hdr : Mem) → hdrAlive (hdr.read 0) = false → Mem → Array (Ptr k) →
      {q : Mem × Mem × Array (Ptr k) // hdrAlive (q.1.read 0) = false}
  | 0, _, hdr, hh, fld, out => ⟨(hdr, fld, out), hh⟩
  | m + 1, i, hdr, hh, fld, out =>
    claimK hdr fld (kindIdx k) hh fun r s hdr fld hh =>
      allocLoopW k wr m (i + 1) hdr hh (wr i fld (baseOf (slotWidth k) s)) (out.push ⟨r⟩)

/-- A step of the loop is a claim by `claimM`, the slot's writes and the rest of the loop. -/
theorem allocLoopW_succ (k : K) (wr : Nat → Mem → Nat → Mem) (m i : Nat) (hdr : Mem)
    (hh : hdrAlive (hdr.read 0) = false) (fld : Mem) (out : Array (Ptr k)) :
    allocLoopW k wr (m + 1) i hdr hh fld out =
      allocLoopW k wr m (i + 1) (claimM hdr fld (kindIdx k)).2.2.1
        (claimM_dead0 (kindIdx k) hh)
        (wr i (claimM hdr fld (kindIdx k)).2.2.2
          (baseOf (slotWidth k) (claimM hdr fld (kindIdx k)).2.1))
        (out.push ⟨(claimM hdr fld (kindIdx k)).1⟩) :=
  claimK_eq hdr fld (kindIdx k) hh fun r s hdr fld hh =>
    allocLoopW k wr m (i + 1) hdr hh (wr i fld (baseOf (slotWidth k) s)) (out.push ⟨r⟩)

/-- `m` allocations of kind `k` in one go: the memories of `k`'s class are taken out of the array
once, the loop runs on them, and they are put back once. -/
@[inline] def Store.allocBatchW (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (m : Nat) (out : Array (Ptr k)) : Array (Ptr k) × Store K :=
  match st with
  | ⟨a, h⟩ =>
    let c := cls k
    let hdr := a[2 * c.val]'(hdrIx c)
    let fld := a[2 * c.val + 1]'(fldIx c)
    let a' := (a.set (2 * c.val) Mem.empty (hdrIx c)).set (2 * c.val + 1) Mem.empty (fldIx c)
    match allocLoopW k wr m 0 hdr (h c) fld out with
    | ⟨(hdr', fld', out'), e⟩ => (out', Store.putBoth a' (dead0_takeBoth h c) c hdr' fld' e)

/-- Mark the slot dead and push it on the free list, linking the old head into its header. A slot
at its last generation is retired instead and stays off the list. This is `freeM` on the view. -/
def freeAt (t : Table) (r : Nat) : Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if genOf r < maxGen then
      ⟨hdr.write (slotOf r) (deadHdr head (genOf r)), fld, next, slotOf r⟩
    else ⟨hdr.write (slotOf r) (deadHdr 0 (genOf r)), fld, next, head⟩

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def Store.free (st : Store K) {k : K} (p : Ptr k) : Store K :=
  if h : st.alive p then
    st.modifyHdr (cls k) (freeM · p.raw)
      (fun _ hm => freeM_dead0 (Store.slot_ne_zero_of_alive h) hm)
  else st

/-! ## The heap

A store also holds a **heap**: a memory of words that the slots do not own, for blocks of any
length. A slot holds the address of a block in one of its words; the block is reached through the
heap and never through the class's field memory.

There are two allocators over the one heap. `malloc` is a bump allocator: it hands out `n` words at
the top, nothing frees them, and a block is never reused. `vmalloc` and `vfree`, below, are the
size-class allocator the vector fields' blocks come from, which does take a block back.

The heap is two memories of its own, after the last class's:

* the second is the heap's memory. The first word of a block that is on a free list holds the
  link, the next block on that list;
* the first holds, in word `0`, the **top**, the first address neither allocator has handed out,
  and in word `c + 1` the first block of class `c`, `0` for none. Address `0` of the heap is never
  handed out, so a slot's word of `0` means *no block*: the top starts at `1`, as a table's `next`
  does.

The operations below see the two as a `Table`: `hdr` the first, `fld` the second, `next` the top,
and `freeHead` unused.
-/

/-- The first of the heap's memories: the top and the free lists' heads. -/
@[inline] def Store.heapHdr (st : Store K) : Mem := st.mems[2 * numCls]'heapHdrIx

/-- The second of the heap's memories: the blocks. -/
@[inline] def Store.heapMem (st : Store K) : Mem := st.mems[2 * numCls + 1]'heapFldIx

/-- The heap as a `Table`, as the laws see it: word `0` of the first memory is `next`, and is taken
out of `hdr`. It is not run. -/
noncomputable def Store.heapTab (st : Store K) : Table :=
  ⟨st.heapHdr.write 0 0, st.heapMem, st.heapHdr.read 0, 0⟩

/-- The first address of the heap that neither allocator has handed out. -/
@[inline] def Store.heapTop (st : Store K) : Nat := st.heapHdr.read 0

/-- The word at address `a` of the heap; `0` where nothing was written. -/
@[inline] def Store.heapRead (st : Store K) (a : Nat) : Nat := st.heapMem.read a

/-- Run `f` on the heap, taking both its memories out of the array first so that the writes are in
place. -/
@[inline] def Store.withHeap {α : Type} (st : Store K) (f : Table → α × Table) : α × Store K :=
  match st with
  | ⟨a, h⟩ =>
    let hdr := a[2 * numCls]'heapHdrIx
    let fld := a[2 * numCls + 1]'heapFldIx
    let top := hdr.read 0
    let a' := (a.set (2 * numCls) Mem.empty heapHdrIx).set (2 * numCls + 1) Mem.empty heapFldIx
    match f ⟨hdr, fld, top, 0⟩ with
    | (x, ⟨hdr', fld', top', _⟩) =>
      (x, ⟨(a'.set (2 * numCls) (hdr'.write 0 top') heapHdrIx).set (2 * numCls + 1) fld' heapFldIx,
        dead0_set (dead0_set (dead0_set (dead0_set h _ _ _ (fun d e => by have := d.isLt; omega))
          _ _ _ (fun d e => by have := d.isLt; omega)) _ _ _ (fun d e => by have := d.isLt; omega))
          _ _ _ (fun d e => by have := d.isLt; omega)⟩)

/-- Replace the heap's table. -/
@[inline] def Store.modifyHeap (st : Store K) (f : Table → Table) : Store K :=
  (st.withHeap fun t => ((), f t)).2

/-- The store with `g` applied to the heap's blocks. -/
@[inline] def Store.modifyHeapMem (st : Store K) (g : Mem → Mem) : Store K :=
  match st with
  | ⟨a, h⟩ =>
    let m := a[2 * numCls + 1]'heapFldIx
    ⟨(a.set (2 * numCls + 1) Mem.empty heapFldIx).set (2 * numCls + 1) (g m) heapFldIx,
      dead0_set (dead0_set h _ _ _ (fun d e => by have := d.isLt; omega)) _ _ _
        (fun d e => by have := d.isLt; omega)⟩

/-- The heap with the word `v` at address `a`. Any address: the write grows the memory as `Mem.write`
does, and does not move the top, so a write past the top is a write the next `malloc` will hand out
as already written. -/
@[inline] def Store.heapWrite (st : Store K) (a v : Nat) : Store K :=
  st.modifyHeapMem fun m => m.write a v

/-- A block of `n` words: its address is the old top and the new top is `n` words further on.
Nothing is written: a block reads as zeros until it is written. -/
@[inline] def Store.malloc (st : Store K) (n : Nat) : Nat × Store K :=
  st.withHeap fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ => (next, ⟨hdr, fld, next + n, head⟩)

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
  st.withHeap fun t =>
    match t with
    | ⟨hdr, fld, next, head⟩ => (next, ⟨hdr, writeWords fld next ws, next + ws.size, head⟩)

/-! ### Blocks of a size class

A vector field's block is allocated by a second allocator over the same heap, one that does take a
block back: `vmalloc` and `vfree`, over **size classes**, the way the slot map's tables keep their
free slots. A block of `n` words belongs to class `szCls n`, which has room for `2 ^ szCls n`
words, and each class has a free list. `vmalloc n` takes the first block of its class's list when
there is one, and grows the heap by `2 ^ szCls n` words when there is not; `vfree a n` puts the
block at `a` back on the list of class `szCls n`. Nothing is moved and nothing is merged, so a
block's address and its class are all there is to say about it.

The lists' heads are in the first of the heap's memories: word `c + 1` is the first block of
class `c`. A free block's first word holds the link in the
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
@[inline] def Store.heapHead (st : Store K) (c : Nat) : Nat := st.heapHdr.read (c + 1)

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
    let h := hdr.read (c + 1)
    if h = 0 then (next, ⟨hdr, fld, next + 2 ^ c, head⟩)
    else
      let l := linkOf (fld.read h)
      (h, ⟨hdr.write (c + 1) l, fld, next, head⟩)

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
      let h := hdr.read (c + 1)
      ⟨hdr.write (c + 1) a, fld.write a (deadHdr h 0), next, head⟩

/-- A block of `n` words from the size-class allocator, holding `w 0, …, w (n - 1)`: its address, and the store, in one pass
over the heap's table. -/
@[inline] def Store.vmallocFn (st : Store K) (n : Nat) (w : Nat → Nat) : Nat × Store K :=
  st.withHeap fun t => t.vmallocFnT n w

/-! #### The allocator as it is run

`withHeap` takes apart the pair its function returns, and a result that is taken apart has the two
writes that empty the heap's slots moved past the allocator's own writes, which then copy the
memory (`claimK` says more). So what runs passes the address, the two memories and the top on as
arguments. `vmallocFn_eq_fast` and `vfree_eq_fast` are that it is the same function. -/

/-- `withHeap`, with what `f` computes handed to a continuation. `f` is given the two memories as
they are, the top still in word `0` of the first, and hands back the two to put in their places, so
that an operation that does not move the top neither reads nor writes it. -/
@[inline] def Store.runHeap {α : Type} (st : Store K)
    (f : Mem → Mem → (α → Mem → Mem → α × Store K) → α × Store K) : α × Store K :=
  match st with
  | ⟨a, h⟩ =>
    let hdr := a[2 * numCls]'heapHdrIx
    let fld := a[2 * numCls + 1]'heapFldIx
    let a' := (a.set (2 * numCls) Mem.empty heapHdrIx).set (2 * numCls + 1) Mem.empty heapFldIx
    f hdr fld fun x hdr' fld' =>
      (x, ⟨(a'.set (2 * numCls) hdr' heapHdrIx).set (2 * numCls + 1) fld' heapFldIx,
        dead0_set (dead0_set (dead0_set (dead0_set h _ _ _ (fun d e => by have := d.isLt; omega))
          _ _ _ (fun d e => by have := d.isLt; omega)) _ _ _ (fun d e => by have := d.isLt; omega))
          _ _ _ (fun d e => by have := d.isLt; omega)⟩)

@[inline] def Store.vmallocFnFast (st : Store K) (n : Nat) (w : Nat → Nat) : Nat × Store K :=
  st.runHeap fun hdr fld ret =>
    let c := szCls n
    let h := hdr.read (c + 1)
    -- Two tests of `h` rather than one branch: a helper for what the two branches share would be
    -- a closure, allocated each time.
    let a := if h = 0 then hdr.read 0 else h
    let hdr' := if h = 0 then hdr.write 0 (a + 2 ^ c)
      else hdr.write (c + 1) (linkOf (fld.read h))
    ret a hdr' (writeFnAux w a n 0 fld)

/-- Writing the top a header memory holds, after a list head, changes nothing. -/
theorem write_top_self (h : Mem) (c v : Nat) :
    (h.write (c + 1) v).write 0 (h.read 0) = h.write (c + 1) v :=
  Mem.write_eq_self _ (Mem.read_write_of_ne _ _ (Nat.succ_ne_zero c).symm)

@[csimp] theorem Store.vmallocFn_eq_fast : @Store.vmallocFn = @Store.vmallocFnFast := by
  funext K _ st n w
  cases st
  unfold Store.vmallocFn Store.vmallocFnFast Store.withHeap Store.runHeap Table.vmallocFnT
    Table.vmallocT
  dsimp only
  split
  · rfl
  · simp only [write_top_self]

@[inline] def Store.vfreeFast (st : Store K) (a n : Nat) : Store K :=
  (st.runHeap (α := Unit) fun hdr fld ret =>
    if a = 0 then ret () hdr fld
    else
      let c := szCls n
      let h := hdr.read (c + 1)
      ret () (hdr.write (c + 1) a) (fld.write a (deadHdr h 0))).2

/-- A block of the size-class allocator that holds `ws`. -/
@[inline] def Store.vmallocWrite (st : Store K) (ws : Array Nat) : Nat × Store K :=
  st.vmallocFn ws.size fun i => ws.getD i 0

/-- Give the block at `a`, which was allocated for `n` words, back to the heap: it goes on the free
list of its class and a later `vmalloc` of that class hands it out again. `0` is no block and this
changes nothing. -/
@[inline] def Store.vfree (st : Store K) (a n : Nat) : Store K :=
  st.modifyHeap fun t => t.vfreeT a n

@[csimp] theorem Store.vfree_eq_fast : @Store.vfree = @Store.vfreeFast := by
  funext K _ st a n
  cases st
  unfold Store.vfree Store.vfreeFast Store.modifyHeap Store.withHeap Store.runHeap Table.vfreeT
  dsimp only
  split
  · simp only [Mem.write_eq_self _ rfl]
  · simp only [write_top_self]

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
  if st.alive p then (st.fmem (cls k)).read (slotBase (slotWidth k) p.raw + vindex v) else 0

/-- Store `a` in the word of a vector field, with the object already known to be live: the write
itself, with no test of its own. `setVword` is this behind the test, by `rfl`, and a caller that
holds the liveness — because it has just read a block address out of the slot, say — may use this
one and test once instead of twice. -/
@[inline] def Store.setVwordU (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) : Store K :=
  st.modifyFld (cls k) fun fld => fld.write (slotBase (slotWidth k) p.raw + vindex v) a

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
    st.modifyHeapMem fun fld =>
      writeFnAux (fun j => if h : j < (vcodec v).words then (vcodec v).encN x ⟨j, h⟩ else 0)
        a (vcodec v).words 0 fld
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
  st.modifyHeapMem fun fld =>
    writeFnAux (elemWord (vcodec v) x) (a + (1 + len * (vcodec v).words))
      (vcodec v).words 0 (fld.write a (len + 1))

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

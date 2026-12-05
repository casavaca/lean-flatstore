import Bytestore.SlotMap.Model
import Bytestore.SlotMap.Impl

/-!
# The byte implementation agrees with the model

`Rel m s` says that the byte store `s` holds the same words as the model `m`, and that the store
is below the slot limit. Each theorem below says that one operation keeps `Rel`, or that one
observation is the same on both sides.

What the laws of `Spec.lean` state about a `SlotMap` therefore also describes the compiled
program, as long as the store stays below `2^43` slots — and reaching that bound means the address
space is exhausted, which `Impl.claim` turns into the same abort Lean's runtime raises for an
array capacity it cannot represent.

What is here: `empty` establishes `Rel`, `set` keeps it, and `alive` and `get` give the same
answer on both sides, for every pointer. `alloc` and `free` are not covered, so `Rel` is
established only for a store with no objects in it; the differential tests are what stands behind
those two. `DESIGN.md` lists this under what the library trusts.

The relation ties the byte side's free list, which is threaded through the dead headers, to the
model's list of free slots, so that both sides hand out the same slot.
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

/-- The word index of field `j` of the slot of `r`, as a `Nat`. -/
theorem toNat_offU {r j : UInt64} (hr : r.toNat < 2 ^ 63) (hj : j.toNat ≤ width K) :
    (Impl.offU (K := K) r j).toNat = Model.off (K := K) r.toNat j.toNat := by
  have hw := width_lt (K := K)
  have hwm : (width K) % 2 ^ 64 = width K := Nat.mod_eq_of_lt (by omega)
  have hprod : r.toNat / 1048576 * width K < 2 ^ 59 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (show r.toNat / 1048576 < 2 ^ 43 by omega) hw)
      (by omega)
  unfold Impl.offU Model.off Impl.widthU slotOf
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, Nat.toUInt64_eq,
    UInt64.toNat_ofNat, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod, hwm]
  omega

theorem toNat_slotU (r : UInt64) : (Impl.slotU r).toNat = slotOf r.toNat := by
  unfold Impl.slotU slotOf
  simp [UInt64.toNat_div]

theorem toNat_genU (r : UInt64) : (Impl.genU r).toNat = genOf r.toNat := by
  unfold Impl.genU genOf
  simp [UInt64.toNat_mod]

theorem toNat_genHU (h : UInt64) : (Impl.genHU h).toNat = genH h.toNat % 1048576 := by
  unfold Impl.genHU genH
  simp [UInt64.toNat_div, UInt64.toNat_mod]

theorem toNat_mkRawU {s g : UInt64} (hs : s.toNat < 2 ^ 43) (hg : g.toNat < 1048576) :
    (Impl.mkRawU s g).toNat = mkRaw s.toNat g.toNat := by
  unfold Impl.mkRawU mkRaw; u64_omega

/-- The free list as the byte side keeps it: `head` is one more than the first slot, and the dead
header of each slot on the list links to the next. -/
inductive Chain (hdr : ByteArray) : UInt64 → List Nat → Prop
  | nil : Chain hdr 0 []
  | cons {i : UInt64} {rest : List Nat} (hi : i.toNat < 2 ^ 43 - 1) :
      Chain hdr (linkOfU (rdW hdr i)) rest → Chain hdr (i + 1) (i.toNat :: rest)

/-- The byte store `s` holds the words of the model `m`, and is below the slot limit. -/
structure Rel (m : Model K) (s : Impl K) : Prop where
  next : s.next.toNat = m.next
  limit : m.next < 2 ^ 43
  /-- A live header word agrees exactly. -/
  hdr_live : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read i.toNat % 2 = 1 →
    (rdW s.hdr i).toNat = m.hdr.read i.toNat
  /-- A dead header word keeps a free-list link in its spare bits on the byte side, so only its
  parity is related: it is even on both sides, and therefore never a live header. -/
  hdr_dead : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read i.toNat % 2 = 0 →
    (rdW s.hdr i).toNat % 2 = 0
  /-- Every field word in range agrees. -/
  fld : ∀ o : UInt64, o.toNat < 2 ^ 60 → (rdW s.fld o).toNat = m.fld.read o.toNat
  /-- The arrays hold whole words, which `empty` and `growW` both give. -/
  hdr_whole : s.hdr.size % 8 = 0
  fld_whole : s.fld.size % 8 = 0
  /-- Every slot in use is inside both arrays. -/
  hdr_cap : m.next ≤ capW s.hdr
  fld_cap : m.next * width K ≤ capW s.fld
  /-- The free list threaded through the dead headers is the model's free list. -/
  chain : Chain s.hdr s.freeHead m.freeList

/-! ## Liveness

`aliveRawU` and `aliveRaw` give the same answer for a pointer that fits a word.
-/

theorem aliveRawU_eq {m : Model K} {s : Impl K} (R : Rel m s) {k : K} {r : UInt64}
    (hr : r.toNat < 2 ^ 63) :
    s.aliveRawU (kindIdx k) r = m.aliveRaw (kindIdx k) r.toNat := by
  have hslot : (Impl.slotU r).toNat = slotOf r.toNat := toNat_slotU r
  have hlt : (Impl.slotU r).toNat < 2 ^ 43 := by rw [hslot]; unfold slotOf; omega
  have hgen : (Impl.genU r).toNat < 1048576 := by rw [toNat_genU]; exact genOf_lt _
  have hmk : (mkHdrU (kindIdx k) (Impl.genU r)).toNat = mkHdr (kindIdx k) (genOf r.toNat) := by
    rw [toNat_mkHdrU (kindIdx_lt k) hgen, toNat_genU]
  have h1 : (Impl.slotU r < s.next) = (slotOf r.toNat < m.next) := by
    simp only [UInt64.lt_iff_toNat_lt, hslot, R.next]
  have h2 : (rdW s.hdr (Impl.slotU r) == mkHdrU (kindIdx k) (Impl.genU r)) =
      (m.hdr.read (slotOf r.toNat) == mkHdr (kindIdx k) (genOf r.toNat)) := by
    rcases Nat.mod_two_eq_zero_or_one (m.hdr.read (slotOf r.toNat)) with he | ho
    · -- A dead header is even on both sides, and a live header is odd.
      have hd := R.hdr_dead _ hlt (by rw [hslot]; exact he)
      have hl : (rdW s.hdr (Impl.slotU r) == mkHdrU (kindIdx k) (Impl.genU r)) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        have := congrArg UInt64.toNat (beq_iff_eq.mp e)
        rw [hmk] at this
        have := mkHdr_odd (kindIdx k) (genOf r.toNat)
        omega
      have hr : (m.hdr.read (slotOf r.toNat) == mkHdr (kindIdx k) (genOf r.toNat)) = false := by
        apply Bool.eq_false_iff.mpr; intro e; exact ne_mkHdr_of_even he _ _ (beq_iff_eq.mp e)
      rw [hl, hr]
    · have hread : (rdW s.hdr (Impl.slotU r)).toNat = m.hdr.read (slotOf r.toNat) := by
        rw [R.hdr_live _ hlt (by rw [hslot]; exact ho), hslot]
      rw [← hread, ← hmk, Bool.eq_iff_iff]
      simp [UInt64.toNat_inj]
  simp only [Impl.aliveRawU, Model.aliveRaw, h1, h2]

/-- A pointer whose raw value does not fit a word is dead in the model: its slot is past `next`,
which the relation bounds by `2^43`. -/
theorem dead_of_large {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k)
    (hp : ¬ p.raw < 2 ^ 63) : m.aliveRaw (kindIdx k) p.raw = false := by
  rcases Bool.eq_false_or_eq_true (m.aliveRaw (kindIdx k) p.raw) with h | h
  · have hslot := (Model.aliveRaw_iff.mp h).1
    have := R.limit
    unfold slotOf at hslot
    omega
  · exact h

/-- The two sides agree on liveness for every pointer, however it was built: one too large for a
word fails `Impl.fitsW`, and the model has it dead as well, because its slot is past `next`. -/
theorem alive_eq {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k) :
    s.alive p = m.alive p := by
  unfold Impl.alive Model.alive
  by_cases hp : p.raw < 2 ^ 63
  · have hf := Impl.fitsW_of_lt p hp
    have hraw := Impl.toNat_toUInt64 p hf
    rw [hf, Bool.true_and, aliveRawU_eq R (k := k) (r := p.raw.toUInt64) (by rw [hraw]; exact hp),
      hraw]
  · rw [Impl.fitsW_eq_false p hp, Bool.false_and, dead_of_large R p hp]

/-! ## Reading a field

A field word is read from the same place on both sides and decoded with the same codec, which is
where `FieldCodec.decW_eq` comes in.
-/

/-- The word index of word `i` of field `f` of a pointer that fits, as a `Nat`. -/
theorem toNat_offU_field {k : K} (p : Ptr k) (hp : p.raw < 2 ^ 63) (f : Field k) (i : Nat)
    (hi : index f + i ≤ width K) :
    (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64 + i.toUInt64).toNat =
      Model.off (K := K) p.raw (index f + i) ∧ Model.off (K := K) p.raw (index f + i) < 2 ^ 60 ∧
    (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat =
      Model.off (K := K) p.raw (index f) := by
  have hraw : (p.raw.toUInt64).toNat = p.raw := Impl.toNat_toUInt64 p (Impl.fitsW_of_lt p hp)
  have hw := width_lt (K := K)
  have hidx : ((index f).toUInt64).toNat = index f := by
    simp [Nat.mod_eq_of_lt (show index f < 2 ^ 64 by omega)]
  have hoff : (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat =
      Model.off (K := K) p.raw (index f) := by
    rw [toNat_offU (by rw [hraw]; exact hp) (by rw [hidx]; omega), hraw, hidx]
  have hlt : Model.off (K := K) p.raw (index f + i) < 2 ^ 60 := by
    unfold Model.off slotOf
    have hprod : p.raw / 1048576 * width K < 2 ^ 59 :=
      Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_lt (show p.raw / 1048576 < 2 ^ 43 by omega) hw) (by omega)
    omega
  refine ⟨?_, hlt, hoff⟩
  have hi64 : i < 2 ^ 64 := by omega
  have h64 : Model.off (K := K) p.raw (index f) + i < 2 ^ 64 := by rw [Model.off_add]; omega
  simp only [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi64, hoff,
    Model.off_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem get_eq {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k) (f : Field k) :
    s.get p f = m.get p f := by
  have halive : s.alive p = m.alive p := alive_eq R p
  by_cases hp : p.raw < 2 ^ 63
  case neg =>
    unfold Impl.get Model.get
    rw [halive]
    show (if Model.alive m p then _ else _) = _
    rw [show Model.alive m p = false from dead_of_large R p hp]
    simp
  have hwords : (fun i => (Impl.readF (K := K) s.fld p.raw.toUInt64 f i).toNat) =
      m.readF p.raw f := by
    funext i
    obtain ⟨he, hlt, -⟩ := toNat_offU_field p hp f i (Nat.le_of_lt (Model.index_add_lt f i))
    simp only [Impl.readF, Model.readF]
    rw [← he] at hlt
    rw [R.fld _ hlt, he]
  unfold Impl.get Model.get
  rw [halive]
  show (if Model.alive m p then _ else _) = _
  unfold Model.alive
  cases m.aliveRaw (kindIdx k) p.raw
  · simp
  · simp only [ite_true, FieldCodec.decW_eq, hwords]

/-! ## Writing a field

The write lands at the same word index on both sides. On the byte side the word must be in the
array, which the `fld_cap` part of the relation gives; the model's memory has no bound.
-/

/-- An empty byte array reads `0` at every word, which is what the model's empty memory reads. -/
theorem getElem!_byteArray_empty (j : Nat) : ByteArray.empty[j]! = 0 := by
  rw [getElem!_neg _ _ (by simp)]; rfl

theorem rdW_empty (i : UInt64) : rdW ByteArray.empty i = 0 := by
  simp only [rdW, read64, readN, getElem!_byteArray_empty]
  decide

theorem empty_rel : Rel (Model.empty (K := K)) (Impl.empty (K := K)) where
  next := rfl
  limit := by show 0 < 2 ^ 43; omega
  hdr_live i _ h := by
    rw [show (Model.empty (K := K)).hdr = ({} : NatMem) from rfl, NatMem.read_empty] at h
    exact absurd h (by decide)
  hdr_dead i _ _ := by
    rw [show (Impl.empty (K := K)).hdr = ByteArray.empty from rfl, rdW_empty]
    rfl
  fld o _ := by
    rw [show (Impl.empty (K := K)).fld = ByteArray.empty from rfl, rdW_empty,
      show (Model.empty (K := K)).fld = ({} : NatMem) from rfl, NatMem.read_empty]
    rfl
  hdr_whole := by rw [show (Impl.empty (K := K)).hdr = ByteArray.empty from rfl]; simp
  fld_whole := by rw [show (Impl.empty (K := K)).fld = ByteArray.empty from rfl]; simp
  hdr_cap := by show 0 ≤ _; omega
  fld_cap := by show 0 * width K ≤ _; omega
  chain := .nil

/-! ## Writing a field -/

theorem set_rel {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k) (f : Field k)
    (v : Ty f) (hv : ∀ i, (codec f).encN v i < 2 ^ 64) : Rel (m.set p f v) (s.set p f v) := by
  have halive : s.alive p = m.alive p := alive_eq R p
  by_cases hp : p.raw < 2 ^ 63
  case neg =>
    unfold Impl.set Model.set
    rw [halive]
    show Rel (if Model.alive m p then _ else _) (if Model.alive m p then _ else _)
    rw [show Model.alive m p = false from dead_of_large R p hp]
    simpa using R
  have hfit := index_fit (K := K) f
  obtain ⟨-, -, hoff0⟩ := toNat_offU_field p hp f 0 (by omega)
  unfold Impl.set Model.set
  rw [halive]
  show Rel (if Model.alive m p then _ else _) (if Model.alive m p then _ else _)
  unfold Model.alive
  cases hal : m.aliveRaw (kindIdx k) p.raw
  · simpa using R
  · -- Both sides write the same words at the same indices.
    simp only [ite_true]
    -- The written words are inside the array: the slot is in use, so its last word is too.
    have hslot : slotOf p.raw < m.next := (Model.aliveRaw_iff.mp hal).1
    have hcap : (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat + (codec f).words ≤
        capW s.fld := by
      have : (slotOf p.raw + 1) * width K ≤ m.next * width K :=
        Nat.mul_le_mul_right _ hslot
      rw [hoff0]
      unfold Model.off
      have := R.fld_cap
      rw [Nat.succ_mul] at *
      omega
    have hlim : (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat + (codec f).words <
        2 ^ 61 := by
      rw [hoff0]; unfold Model.off slotOf
      have hw := width_lt (K := K)
      have hprod : p.raw / 1048576 * width K < 2 ^ 59 :=
        Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_lt (show p.raw / 1048576 < 2 ^ 43 by omega) hw) (by omega)
      omega
    refine ⟨?_, R.limit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Impl.next_setW, Model.next_setW]; exact R.next
    · intro i hi; simp only [Impl.hdr_setW, Model.hdr_setW]; exact R.hdr_live i hi
    · intro i hi; simp only [Impl.hdr_setW, Model.hdr_setW]; exact R.hdr_dead i hi
    · intro o ho
      simp only [Impl.fld_setW, Model.fld_setW]
      rw [rdW_wrWs _ _ _ _ R.fld_whole hcap hlim o (by omega), NatMem.read_writeN]
      by_cases hin : (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat ≤ o.toNat ∧
          o.toNat < (Impl.offU (K := K) p.raw.toUInt64 (index f).toUInt64).toNat + (codec f).words
      · rw [dite_eq_left hin, dite_eq_left (by rw [← hoff0]; exact hin),
          (codec f).encW_eq v _ (hv _)]
        congr 1; apply Fin.ext; simp only [hoff0]
      · rw [dite_eq_right hin, dite_eq_right (by rw [← hoff0]; exact hin)]
        exact R.fld o ho
    · simp only [Impl.hdr_setW]; exact R.hdr_whole
    · simp only [Impl.fld_setW, size_wrWs]; exact R.fld_whole
    · simp only [Impl.hdr_setW, Model.next_setW]; exact R.hdr_cap
    · simp only [Impl.fld_setW, Model.next_setW, capW_wrWs]; exact R.fld_cap
    · simp only [Impl.hdr_setW, Impl.freeHead_setW, Model.freeList_setW]; exact R.chain

end Bytestore

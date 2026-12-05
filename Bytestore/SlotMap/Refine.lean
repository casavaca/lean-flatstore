import Bytestore.SlotMap.Model
import Bytestore.SlotMap.Impl

/-!
# The byte implementation agrees with the model

`Rel m s` says that the byte store `s` holds the same words as the model `m`, and that every table
is below the slot limit. Each theorem below says that one operation keeps `Rel`, or that one
observation is the same on both sides.

What the laws of `Spec.lean` state about a `SlotMap` therefore also describes the compiled program,
as long as every table stays below `2^43` slots — and reaching that bound means the address space is
exhausted, which `Impl.claim` turns into the same abort Lean's runtime raises for an array capacity
it cannot represent.

What is here: `empty` establishes `Rel`, `set` keeps it, and `alive` and `get` give the same answer
on both sides, for every pointer. `alloc` and `free` are not covered, so `Rel` is established only
for a store with no objects in it; the differential tests are what stands behind those two.
`DESIGN.md` lists this under what the library trusts.

The relation is stated per class: the table of class `c` holds the model's slots of class `c`,
whose model numbers are `i * 32 + c` for the table's slot `i`. Word `j` of slot `i` sits at
`i * width + j` in the table and at `i * 65536 + j` in the model, so the two sides use different
strides and `window` below is what turns one side's bounds into the other's. The relation also
ties each table's free list, threaded through its dead headers, to the model's free list for that
class, so that both sides hand out the same slot.
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

/-- A word of a slot is inside the window of `n` words from word `j'` of slot `i'` exactly when it
is a word of that slot in that range. Both sides of the refinement index words as
`slot * stride + word`, with their own stride, so this says the same thing on both. -/
theorem window {w : Nat} {i i' j j' n : Nat} (hj : j < w) (hj' : j' + n ≤ w) :
    (i' * w + j' ≤ i * w + j ∧ i * w + j < i' * w + j' + n) ↔ (i = i' ∧ j' ≤ j ∧ j < j' + n) := by
  constructor
  · intro h
    have hi : i = i' := by
      rcases Nat.lt_trichotomy i i' with hl | he | hl
      · have h2 : (i + 1) * w ≤ i' * w := Nat.mul_le_mul_right _ hl
        rw [Nat.succ_mul] at h2; omega
      · exact he
      · have h2 : (i' + 1) * w ≤ i * w := Nat.mul_le_mul_right _ hl
        rw [Nat.succ_mul] at h2; omega
    subst hi
    exact ⟨rfl, by omega, by omega⟩
  · intro h
    obtain ⟨hi, h1, h2⟩ := h
    subst hi
    exact ⟨by omega, by omega⟩

/-- The word index of field word `j` of the slot of `r` in a table of slot width `w`. -/
theorem toNat_offU {w r j : UInt64} (hr : r.toNat < 2 ^ 63) (hw : w.toNat < 2 ^ 16)
    (hj : j.toNat ≤ w.toNat) :
    (Impl.offU w r j).toNat = r.toNat / 1048576 * w.toNat + j.toNat := by
  have hprod : r.toNat / 1048576 * w.toNat < 2 ^ 59 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (show r.toNat / 1048576 < 2 ^ 43 by omega) hw)
      (by omega)
  unfold Impl.offU
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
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

/-- The free list as a table keeps it: `head` is one more than the first slot, and the dead header
of each slot on the list links to the next. The model's list holds model numbers, so each entry is
`i * 32 + c` for the table's class `c`. -/
inductive Chain (hdr : ByteArray) (c : Nat) : UInt64 → List Nat → Prop
  | nil : Chain hdr c 0 []
  | cons {i : UInt64} {rest : List Nat} (hi : i.toNat < 2 ^ 43 - 1) :
      Chain hdr c (linkOfU (rdW hdr i)) rest → Chain hdr c (i + 1) ((i.toNat * 32 + c) :: rest)

/-- Writing a header word that is not on the free list leaves the list as it was. The slots on the
list are exactly those in `l`, so the hypothesis is about `l`. -/
theorem Chain.write_other {hdr : ByteArray} {c : Nat} {hd : UInt64} {l : List Nat}
    (h : Chain hdr c hd l) (i : UInt64) (w : UInt64) (hw : hdr.size % 8 = 0)
    (hi : i.toNat < 2 ^ 43) (hnot : i.toNat * 32 + c ∉ l) : Chain (wrW hdr i w) c hd l := by
  induction h with
  | nil => exact .nil
  | @cons j rest hj hch ih =>
    have hne : i ≠ j := by
      intro e
      exact hnot (by rw [e]; exact List.mem_cons_self)
    have hread : rdW (wrW hdr i w) j = rdW hdr j := by
      rw [rdW_wrW _ _ hw (by omega) (by omega)]
      exact ite_eq_right (fun e => hne e.1)
    refine .cons hj ?_
    rw [hread]
    exact ih (fun hm => hnot (List.mem_cons_of_mem _ hm))

/-- Growing an array keeps its size a multiple of eight: it grows by whole words. -/
theorem size_growW (b : ByteArray) (n : Nat) (h : b.size % 8 = 0) :
    (growW b n).size % 8 = 0 := by
  unfold growW
  split
  · exact h
  · simp only [ByteArray.markLinear_eq, size_extendZeros]
    have hle : b.size ≤ 8 * max n (capW b + 512) := by
      unfold capW
      have h1 := Nat.div_mul_le_self b.size 8
      have h2 : b.size < b.size / 8 * 8 + 8 := Nat.lt_div_mul_add (by omega)
      omega
    omega

/-- Growing the header array leaves the free list as it was. -/
theorem Chain.grow {hdr : ByteArray} {c : Nat} {hd : UInt64} {l : List Nat}
    (h : Chain hdr c hd l) (n : Nat) : Chain (growW hdr n) c hd l := by
  induction h with
  | nil => exact .nil
  | @cons j rest hj hch ih =>
    refine .cons hj ?_
    rw [rdW_growW]
    exact ih

/-- The table of class `c` holds the model's words for the slots of that class. -/
structure RelTab (m : Model K) (t : Table) (c : Nat) (w : Nat) : Prop where
  next : t.next.toNat = m.next.read c
  limit : m.next.read c < 2 ^ 43
  width_lt : w < 2 ^ 16
  /-- A live header word agrees exactly. -/
  hdr_live : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read (i.toNat * 32 + c) % 2 = 1 →
    (rdW t.hdr i).toNat = m.hdr.read (i.toNat * 32 + c)
  /-- A dead header word keeps a free-list link in its spare bits on the byte side, so only its
  parity is related: it is even on both sides, and therefore never a live header. -/
  hdr_dead : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read (i.toNat * 32 + c) % 2 = 0 →
    (rdW t.hdr i).toNat % 2 = 0
  /-- Every field word in range agrees: word `j` of slot `i`. -/
  fld : ∀ (i : UInt64) (j : Nat), i.toNat < 2 ^ 43 → j < w →
    (rdW t.fld ((i.toNat * w + j).toUInt64)).toNat =
      m.fld.read ((i.toNat * 32 + c) * 65536 + j)
  /-- The arrays hold whole words, which `empty` and `growW` both give. -/
  hdr_whole : t.hdr.size % 8 = 0
  fld_whole : t.fld.size % 8 = 0
  /-- Every slot in use is inside both arrays. -/
  hdr_cap : m.next.read c ≤ capW t.hdr
  fld_cap : m.next.read c * w ≤ capW t.fld
  /-- The free list threaded through the dead headers is the model's free list of this class. -/
  chain : Chain t.hdr c t.freeHead (m.freeL.get c)

/-- The byte store `s` holds the words of the model `m`: one table per class, each of the slot
width of the kinds of its class. -/
structure Rel (m : Model K) (s : Impl K) : Prop where
  tabs : ∀ k : K, RelTab m (s.tab (cls k)) (cls k) (slotWidth k)

/-! ## Liveness

`aliveRawU` on a class's table and `aliveRaw` on the model give the same answer for a pointer that
fits a word.
-/

theorem aliveRawU_eq {m : Model K} {s : Impl K} (R : Rel m s) {k : K} {r : UInt64}
    (hr : r.toNat < 2 ^ 63) :
    Impl.aliveRawU (s.tab (cls k)) (kindIdx k) r =
      m.aliveRaw (kindIdx k) (graw (cls k) r.toNat) := by
  have hc := cls_lt k
  have Rt := R.tabs k
  have hslot : (Impl.slotU r).toNat = slotOf r.toNat := toNat_slotU r
  have hlt : (Impl.slotU r).toNat < 2 ^ 43 := by rw [hslot]; exact slotOf_lt hr
  have hgen : (Impl.genU r).toNat < 1048576 := by rw [toNat_genU]; exact genOf_lt _
  have hgsl : slotOf (graw (cls k) r.toNat) = slotOf r.toNat * 32 + cls k := slotOf_graw _ _
  have hggen : genOf (graw (cls k) r.toNat) = genOf r.toNat := genOf_graw _ _
  have hmk : (mkHdrU (kindIdx k) (Impl.genU r)).toNat =
      mkHdr (kindIdx k) (genOf (graw (cls k) r.toNat)) := by
    rw [toNat_mkHdrU (kindIdx_lt k) hgen, toNat_genU, hggen]
  have h1 : (Impl.slotU r < (s.tab (cls k)).next) =
      (slotOf (graw (cls k) r.toNat) / 32 < m.next.read (slotOf (graw (cls k) r.toNat) % 32)) := by
    have e1 : slotOf (graw (cls k) r.toNat) / 32 = slotOf r.toNat := by rw [hgsl]; omega
    have e2 : slotOf (graw (cls k) r.toNat) % 32 = cls k := by rw [hgsl]; omega
    rw [e1, e2, ← Rt.next]
    simp only [UInt64.lt_iff_toNat_lt, hslot]
  have h2 : (rdW (s.tab (cls k)).hdr (Impl.slotU r) == mkHdrU (kindIdx k) (Impl.genU r)) =
      (m.hdr.read (slotOf (graw (cls k) r.toNat)) ==
        mkHdr (kindIdx k) (genOf (graw (cls k) r.toNat))) := by
    have hgs : slotOf (graw (cls k) r.toNat) = (Impl.slotU r).toNat * 32 + cls k := by
      rw [hgsl, hslot]
    rcases Nat.mod_two_eq_zero_or_one (m.hdr.read ((Impl.slotU r).toNat * 32 + cls k)) with he | ho
    · have hl : (rdW (s.tab (cls k)).hdr (Impl.slotU r) == mkHdrU (kindIdx k) (Impl.genU r)) =
          false := by
        have hd := Rt.hdr_dead _ hlt he
        apply Bool.eq_false_iff.mpr; intro e
        have h3 := congrArg UInt64.toNat (beq_iff_eq.mp e)
        rw [hmk] at h3
        have hodd := mkHdr_odd (kindIdx k) (genOf (graw (cls k) r.toNat))
        omega
      have hr2 : (m.hdr.read ((Impl.slotU r).toNat * 32 + cls k) ==
          mkHdr (kindIdx k) (genOf (graw (cls k) r.toNat))) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        exact ne_mkHdr_of_even he _ _ (beq_iff_eq.mp e)
      rw [hgs, hl, hr2]
    · have hread : (rdW (s.tab (cls k)).hdr (Impl.slotU r)).toNat =
          m.hdr.read ((Impl.slotU r).toNat * 32 + cls k) := Rt.hdr_live _ hlt ho
      rw [hgs, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← hread, ← hmk]
      simp [UInt64.toNat_inj]
  simp only [Impl.aliveRawU, Model.aliveRaw, h1, h2]

/-- A pointer whose raw value does not fit a word is dead in the model: its slot is past the
`next` of its class, which the relation bounds by `2^43`. -/
theorem dead_of_large {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k)
    (hp : ¬ p.raw < 2 ^ 63) : m.aliveRaw (kindIdx k) (Model.gr p) = false := by
  have hc := cls_lt k
  have Rt := R.tabs k
  rcases Bool.eq_false_or_eq_true (m.aliveRaw (kindIdx k) (Model.gr p)) with h | h
  · have hslot := (Model.aliveRaw_iff.mp h).1
    have hgsl : slotOf (Model.gr p) = slotOf p.raw * 32 + cls k := slotOf_graw _ _
    have hlim := Rt.limit
    rw [hgsl, show (slotOf p.raw * 32 + cls k) / 32 = slotOf p.raw from by omega,
      show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega] at hslot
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
    rw [hf, Bool.true_and,
      aliveRawU_eq R (k := k) (r := p.raw.toUInt64) (by rw [hraw]; exact hp), hraw]
    rfl
  · rw [Impl.fitsW_eq_false p hp, Bool.false_and, dead_of_large R p hp]

/-! ## Where a field's words sit -/

section Words
variable {m : Model K} {s : Impl K} {k : K}

/-- The slot width of a kind as a word. -/
theorem toNat_widthU (k : K) : (Impl.widthU k).toNat = slotWidth k := by
  have := slotWidth_lt k
  unfold Impl.widthU
  simp [Nat.mod_eq_of_lt (show slotWidth k < 2 ^ 64 by omega)]

/-- The word index, in `k`'s table, of word `i` of field `f` of the object `p`. -/
theorem toNat_offU_field (p : Ptr k) (hp : p.raw < 2 ^ 63) (f : Field k) (i : Nat)
    (hi : index f + i ≤ slotWidth k) :
    (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64 + i.toUInt64).toNat =
      slotOf p.raw * slotWidth k + (index f + i) := by
  have hwlt := slotWidth_lt k
  have hraw : (p.raw.toUInt64).toNat = p.raw := Impl.toNat_toUInt64 p (Impl.fitsW_of_lt p hp)
  have hwu := toNat_widthU k
  have hidx : ((index f).toUInt64).toNat = index f := by
    simp [Nat.mod_eq_of_lt (show index f < 2 ^ 64 by omega)]
  have hiu : (i.toUInt64).toNat = i := by
    simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  have hprod : slotOf p.raw * slotWidth k < 2 ^ 59 :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_lt (slotOf_lt hp) hwlt)
      (by omega)
  have hoff : (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64).toNat =
      slotOf p.raw * slotWidth k + index f := by
    rw [toNat_offU (by rw [hraw]; exact hp) (by rw [hwu]; omega) (by rw [hwu, hidx]; omega),
      hraw, hwu, hidx]
    rfl
  have hb : slotOf p.raw * slotWidth k + index f + i < 2 ^ 64 := by omega
  simp only [UInt64.toNat_add, hoff, hiu]
  rw [Nat.mod_eq_of_lt hb]
  omega

/-- The model's index of word `i` of field `f` of `p`. -/
theorem off_field (p : Ptr k) (f : Field k) (i : Nat) :
    Model.off (Model.gr p) (index f + i) =
      (slotOf p.raw * 32 + cls k) * 65536 + (index f + i) := by
  unfold Model.gr Model.off
  rw [slotOf_graw]

end Words

/-! ## Reading a field -/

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
  have Rt := R.tabs k
  have hwords :
      (fun i => (Impl.readF (s.tab (cls k)).fld (Impl.widthU k) p.raw.toUInt64 f i).toNat)
      = m.readF (Model.gr p) f := by
    funext i
    have hi : index f + i.val ≤ slotWidth k := by have := index_fit (K := K) f; omega
    have he := toNat_offU_field p hp f i.val hi
    have hsl : ((slotOf p.raw).toUInt64).toNat = slotOf p.raw := by
      have := slotOf_lt hp
      simp [Nat.mod_eq_of_lt (show slotOf p.raw < 2 ^ 64 by omega)]
    have hrt := Rt.fld ((slotOf p.raw).toUInt64) (index f + i.val)
      (by rw [hsl]; exact slotOf_lt hp) (by have := index_fit (K := K) f; omega)
    rw [hsl] at hrt
    simp only [Impl.readF, Model.readF]
    have hprod : slotOf p.raw * slotWidth k < 2 ^ 59 :=
      Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_lt (slotOf_lt hp) (slotWidth_lt k)) (by omega)
    have hfitf := index_fit (K := K) f
    have hwk := slotWidth_lt k
    have hi2 := i.isLt
    have hb : slotOf p.raw * slotWidth k + (index f + i.val) < 2 ^ 64 := by omega
    rw [show (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64 + i.val.toUInt64) =
        (slotOf p.raw * slotWidth k + (index f + i.val)).toUInt64 from
      UInt64.toNat_inj.mp (by
        rw [he, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]), hrt, off_field]
  unfold Impl.get Model.get
  rw [halive]
  show (if Model.alive m p then _ else _) = _
  unfold Model.alive
  cases m.aliveRaw (kindIdx k) (Model.gr p)
  · simp
  · simp only [ite_true, FieldCodec.decW_eq, hwords]

/-! ## The empty store -/

/-- An empty byte array reads `0` at every word, which is what the model's empty memory reads. -/
theorem getElem!_byteArray_empty (j : Nat) : ByteArray.empty[j]! = 0 := by
  rw [getElem!_neg _ _ (by simp)]; rfl

theorem rdW_empty (i : UInt64) : rdW ByteArray.empty i = 0 := by
  simp only [rdW, read64, readN, getElem!_byteArray_empty]
  decide

theorem tab_empty (c : Nat) (hc : c < numCls) :
    (Impl.empty (K := K)).tab c = Impl.emptyTable := by
  unfold Impl.empty Impl.tab
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
    ite_eq_left hc]
  rfl

theorem empty_rel : Rel (Model.empty (K := K)) (Impl.empty (K := K)) := by
  refine ⟨fun k => ?_⟩
  have hc := cls_lt k
  have htab := tab_empty (K := K) (cls k) (by unfold numCls; omega)
  have hnext : (Model.empty (K := K)).next.read (cls k) = 0 := by
    rw [show (Model.empty (K := K)).next = ({} : NatMem) from rfl, NatMem.read_empty]
  refine ⟨by rw [htab, hnext]; rfl, by rw [hnext]; omega, slotWidth_lt k, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ h
    rw [show (Model.empty (K := K)).hdr = ({} : NatMem) from rfl, NatMem.read_empty] at h
    exact absurd h (by decide)
  · intro i _ _
    rw [htab, show (Impl.emptyTable).hdr = ByteArray.empty from rfl, rdW_empty]
    rfl
  · intro i j _ _
    rw [htab, show (Impl.emptyTable).fld = ByteArray.empty from rfl, rdW_empty,
      show (Model.empty (K := K)).fld = ({} : NatMem) from rfl, NatMem.read_empty]
    rfl
  · rw [htab]; show ByteArray.empty.size % 8 = 0; simp
  · rw [htab]; show ByteArray.empty.size % 8 = 0; simp
  · rw [hnext]; omega
  · rw [hnext]; omega
  · rw [htab]
    show Chain ByteArray.empty (cls k) 0 ((Model.empty (K := K)).freeL.get (cls k))
    rw [show (Model.empty (K := K)).freeL = ({} : ListMem) from rfl, ListMem.get_empty]
    exact .nil

/-! ## Writing a field -/

/-- Reading the table of class `c` back after `modifyTab c`. -/
theorem tab_modifyTab_self (s : Impl K) (c : Nat) (hc : c < s.tabs.size) (f : Table → Table) :
    (s.modifyTab c f).tab c = f (s.tab c) := by
  unfold Impl.modifyTab Impl.tab
  cases s with
  | mk tabs =>
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_left rfl,
      Array.getElem?_eq_getElem hc]
    rfl

/-- Reading the table of another class back after `modifyTab`. -/
theorem tab_modifyTab_other (s : Impl K) (c c' : Nat) (hne : c ≠ c') (f : Table → Table) :
    (s.modifyTab c f).tab c' = s.tab c' := by
  unfold Impl.modifyTab Impl.tab
  cases s with
  | mk tabs =>
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right hne]

theorem set_rel {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k) (f : Field k)
    (v : Ty f) (hv : ∀ i, (codec f).encN v i < 2 ^ 64)
    (hsize : cls k < s.tabs.size) : Rel (m.set p f v) (s.set p f v) := by
  have halive : s.alive p = m.alive p := alive_eq R p
  have hck := cls_lt k
  have hfit := index_fit (K := K) f
  by_cases hp : p.raw < 2 ^ 63
  case neg =>
    unfold Impl.set Model.set
    rw [halive]
    show Rel (if Model.alive m p then _ else _) (if Model.alive m p then _ else _)
    rw [show Model.alive m p = false from dead_of_large R p hp]
    simpa using R
  unfold Impl.set Model.set
  rw [halive]
  show Rel (if Model.alive m p then _ else _) (if Model.alive m p then _ else _)
  unfold Model.alive
  cases hal : m.aliveRaw (kindIdx k) (Model.gr p)
  · simpa using R
  · simp only [ite_true]
    -- The written word index, on each side.
    have hoff0 : (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64).toNat =
        slotOf p.raw * slotWidth k + index f := by
      have h := toNat_offU_field p hp f 0 (by omega)
      simpa using h
    have hoffm : Model.off (Model.gr p) (index f) =
        (slotOf p.raw * 32 + cls k) * 65536 + index f := by
      have h := off_field p f 0
      simpa using h
    refine ⟨fun k' => ?_⟩
    have Rt := R.tabs k'
    by_cases hcc : cls k' = cls k
    case neg =>
      -- Another class: its table and the model's words for it are untouched.
      rw [tab_modifyTab_other s (cls k) (cls k') (fun e => hcc e.symm) _]
      refine ⟨Rt.next, Rt.limit, Rt.width_lt, Rt.hdr_live, Rt.hdr_dead, ?_, Rt.hdr_whole,
        Rt.fld_whole, Rt.hdr_cap, Rt.fld_cap, Rt.chain⟩
      intro i j hi hj
      rw [Rt.fld i j hi hj]
      simp only [Model.fld_setW, NatMem.read_writeN]
      rw [dite_eq_right]
      intro cc
      -- A word of another class has another model index: `window` on the model's stride gives
      -- the model slots equal, and a model slot determines the class.
      rw [hoffm] at cc
      have hwin := window (w := 65536) (i := i.toNat * 32 + cls k')
        (i' := slotOf p.raw * 32 + cls k) (j := j) (j' := index f) (n := (codec f).words)
        (by have := Rt.width_lt; omega) (by have := slotWidth_lt k; omega)
      have hck' := cls_lt k'
      obtain ⟨he, -, -⟩ := hwin.mp ⟨by omega, by omega⟩
      exact hcc (by omega)
    case pos =>
      -- The written class. Both sides write the same words at the same slot.
      have hw : slotWidth k' = slotWidth k := slotWidth_cls hcc
      rw [hcc, hw] at Rt ⊢
      rw [tab_modifyTab_self s (cls k) hsize _]
      have hslot : slotOf p.raw < m.next.read (cls k) := by
        have h1 := (Model.aliveRaw_iff.mp hal).1
        rw [show slotOf (Model.gr p) = slotOf p.raw * 32 + cls k from slotOf_graw _ _,
          show (slotOf p.raw * 32 + cls k) / 32 = slotOf p.raw from by omega,
          show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega] at h1
        exact h1
      have hcap : (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64).toNat +
          (codec f).words ≤ capW (s.tab (cls k)).fld := by
        have h2 : (slotOf p.raw + 1) * slotWidth k ≤ m.next.read (cls k) * slotWidth k :=
          Nat.mul_le_mul_right _ hslot
        have h3 := Rt.fld_cap
        rw [Nat.succ_mul] at h2
        rw [hoff0]
        omega
      have hlim : (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64).toNat +
          (codec f).words < 2 ^ 61 := by
        have hprod : slotOf p.raw * slotWidth k < 2 ^ 59 :=
          Nat.lt_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_lt (slotOf_lt hp)
              (slotWidth_lt k)) (by omega)
        rw [hoff0]
        have h1 := index_fit (K := K) f
        have h2 := slotWidth_lt k
        omega
      refine ⟨by rw [Impl.next_setW]; exact Rt.next, Rt.limit, Rt.width_lt, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · intro i hi; rw [Impl.hdr_setW]; exact Rt.hdr_live i hi
      · intro i hi; rw [Impl.hdr_setW]; exact Rt.hdr_dead i hi
      · intro i j hi hj
        have hwlt : slotWidth k < 2 ^ 16 := slotWidth_lt k
        have hfitf := index_fit (K := K) f
        have hckk := cls_lt k
        have hprod : i.toNat * slotWidth k < 2 ^ 59 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hi hwlt) (by omega)
        have htoNat : ((i.toNat * slotWidth k + j).toUInt64).toNat =
            i.toNat * slotWidth k + j := by
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [Impl.fld_setW, rdW_wrWs _ _ _ _ Rt.fld_whole hcap hlim _ (by rw [htoNat]; omega),
          Model.fld_setW, NatMem.read_writeN]
        simp only [htoNat]
        -- The window of the write is the same word range on both sides.
        have hwin1 := window (w := slotWidth k) (i := i.toNat) (i' := slotOf p.raw) (j := j)
          (j' := index f) (n := (codec f).words) hj (by omega)
        have hwin2 := window (w := 65536) (i := i.toNat * 32 + cls k)
          (i' := slotOf p.raw * 32 + cls k) (j := j) (j' := index f) (n := (codec f).words)
          (by omega) (by omega)
        have hslots : (i.toNat * 32 + cls k = slotOf p.raw * 32 + cls k) ↔
            i.toNat = slotOf p.raw := by
          constructor <;> intro e <;> omega
        by_cases hin : i.toNat = slotOf p.raw ∧ index f ≤ j ∧ j < index f + (codec f).words
        · rw [dite_eq_left (by rw [hoff0]; exact hwin1.mpr hin),
            dite_eq_left (by
              rw [hoffm]; exact hwin2.mpr ⟨hslots.mpr hin.1, hin.2.1, hin.2.2⟩),
            (codec f).encW_eq v _ (hv _)]
          congr 1
          apply Fin.ext
          obtain ⟨he, h1, h2⟩ := hin
          simp only [hoff0, hoffm, he]
          omega
        · rw [dite_eq_right (fun c => hin (hwin1.mp (by rw [← hoff0]; exact c))),
            dite_eq_right (fun c => hin (by
              obtain ⟨e, h1, h2⟩ := hwin2.mp (by rw [← hoffm]; exact c)
              exact ⟨hslots.mp e, h1, h2⟩))]
          exact Rt.fld i j hi hj
      · rw [Impl.hdr_setW]; exact Rt.hdr_whole
      · rw [Impl.fld_setW, size_wrWs]; exact Rt.fld_whole
      · rw [Impl.hdr_setW]; exact Rt.hdr_cap
      · rw [Impl.fld_setW, capW_wrWs]; exact Rt.fld_cap
      · rw [Impl.hdr_setW, Impl.freeHead_setW]; exact Rt.chain


/-! ## Freeing

`free` writes one header word and pushes its slot on the class's free list. The slot was live, so
it is not on the list already, which is what keeps the chain: `Chain.write_other` says writing a
word that is not on the list leaves the list alone, and `linkOfU_deadHdrU` says the new head's
dead header links to the old one.
-/

/-- The slot of a live object is on no class's free list: a slot on a list is dead. -/
theorem slot_not_free {m : Model K} {k : K} (p : Ptr k) (h : m.alive p) (c : Nat) :
    slotOf (Model.gr p) ∉ m.freeL.get c := by
  intro hm
  have hdead := (m.inv.free_ok c _ hm).2.2.1
  have hlive := (Model.aliveRaw_iff.mp h).2
  rw [hlive, mkHdr_odd] at hdead
  exact absurd hdead (by decide)

theorem free_rel {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k)
    (hsize : cls k < s.tabs.size) : Rel (m.free p) (s.free p) := by
  have halive : s.alive p = m.alive p := alive_eq R p
  have hck := cls_lt k
  unfold Impl.free Model.free
  rw [halive]
  unfold Model.alive
  by_cases hal : m.aliveRaw (kindIdx k) (Model.gr p) = true
  case neg =>
    rw [dite_eq_right hal]
    rw [ite_eq_right hal]
    exact R
  case pos =>
    rw [dite_eq_left hal, ite_eq_left hal]
    -- Where the freed slot is, on each side.
    have hp : p.raw < 2 ^ 63 := by
      rcases Nat.lt_or_ge p.raw (2 ^ 63) with h | h
      · exact h
      · rw [dead_of_large R p (by omega)] at hal
        exact absurd hal (by decide)
    have hraw : (p.raw.toUInt64).toNat = p.raw := Impl.toNat_toUInt64 p (Impl.fitsW_of_lt p hp)
    have hslotU : (Impl.slotU p.raw.toUInt64).toNat = slotOf p.raw := by
      rw [toNat_slotU, hraw]
    have hgsl : slotOf (Model.gr p) = slotOf p.raw * 32 + cls k := slotOf_graw _ _
    have hgen : genOf (Model.gr p) = genOf p.raw := genOf_graw _ _
    have hgenU : (Impl.genU p.raw.toUInt64).toNat = genOf p.raw := by rw [toNat_genU, hraw]
    have hslt : slotOf p.raw < 2 ^ 43 := slotOf_lt hp
    refine ⟨fun k' => ?_⟩
    have Rt := R.tabs k'
    by_cases hcc : cls k' = cls k
    case neg =>
      -- Another class: its table and its free list are untouched.
      have hck' := cls_lt k'
      have hclsne : cls k' ≠ cls k := hcc
      rw [tab_modifyTab_other s (cls k) (cls k') (fun e => hcc e.symm) _]
      refine ⟨Rt.next, Rt.limit, Rt.width_lt, ?_, ?_, ?_, Rt.hdr_whole, Rt.fld_whole,
        Rt.hdr_cap, Rt.fld_cap, ?_⟩
      · intro i hi hodd
        rw [Rt.hdr_live i hi]
        · simp only [Model.hdr_freeAt, NatMem.read_write] at hodd ⊢
          rw [ite_eq_right (by rw [hgsl]; omega)]
        · simp only [Model.hdr_freeAt, NatMem.read_write] at hodd
          rwa [ite_eq_right (by rw [hgsl]; omega)] at hodd
      · intro i hi heven
        refine Rt.hdr_dead i hi ?_
        simp only [Model.hdr_freeAt, NatMem.read_write] at heven
        rwa [ite_eq_right (by rw [hgsl]; omega)] at heven
      · intro i j hi hj
        rw [Rt.fld i j hi hj, Model.fld_freeAt]
      · simp only [Model.freeL_freeAt, hgsl]
        rw [show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega]
        split
        · rw [ListMem.get_set, ite_eq_right (fun e => hcc e.symm)]
          exact Rt.chain
        · exact Rt.chain
    case pos =>
      -- The freed class. The header of the slot changes, and the list gains it.
      have hw : slotWidth k' = slotWidth k := slotWidth_cls hcc
      rw [hcc, hw] at Rt ⊢
      rw [tab_modifyTab_self s (cls k) hsize _]
      have hnotmem : slotOf (Model.gr p) ∉ m.freeL.get (cls k) :=
        slot_not_free p hal (cls k)
      have hgenlt : (Impl.genU p.raw.toUInt64 < Impl.maxGenU) = (genOf p.raw < maxGen) := by
        simp only [UInt64.lt_iff_toNat_lt, hgenU, Impl.maxGenU, maxGen]
        rfl
      -- Each side writes the dead header of the same slot; the byte side's carries the link.
      -- What the model's header reads after the free, at any slot of this class.
      have hread : ∀ i : UInt64, (m.freeAt hal).hdr.read (i.toNat * 32 + cls k) =
          if i.toNat = slotOf p.raw then deadHdr (genOf p.raw)
          else m.hdr.read (i.toNat * 32 + cls k) := by
        intro i
        rw [Model.hdr_freeAt, NatMem.read_write, hgsl, hgen]
        by_cases he : i.toNat = slotOf p.raw
        · rw [ite_eq_left (by rw [he]), ite_eq_left he]
        · rw [ite_eq_right (by omega), ite_eq_right he]
      -- A live header after the free is not the freed slot's.
      have hhdr : ∀ i : UInt64, (m.freeAt hal).hdr.read (i.toNat * 32 + cls k) % 2 = 1 →
          i.toNat ≠ slotOf p.raw := by
        intro i hodd he
        rw [hread i, ite_eq_left he, deadHdr_even] at hodd
        exact absurd hodd (by decide)
      -- The freed slot is in use, so it is inside the header array, and the old free-list head
      -- is a slot number plus one, so it is below the limit.
      have hslot : slotOf p.raw < m.next.read (cls k) := by
        have h1 := (Model.aliveRaw_iff.mp hal).1
        rw [hgsl, show (slotOf p.raw * 32 + cls k) / 32 = slotOf p.raw from by omega,
          show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega] at h1
        exact h1
      have hcap : slotOf p.raw < capW (s.tab (cls k)).hdr := by
        have := Rt.hdr_cap; omega
      have hheadlt : ∀ (hdr : ByteArray) (c : Nat) (hd : UInt64) (l : List Nat),
          Chain hdr c hd l → hd.toNat < 2 ^ 43 := by
        intro hdr c hd l hch
        cases hch with
        | nil => simp
        | cons hj _ =>
          rename_i j _ _
          have he : (j + 1).toNat = j.toNat + 1 := by u64_omega
          omega
      have hheadlt' : ((s.tab (cls k)).freeHead).toNat < 2 ^ 43 :=
        hheadlt _ _ _ _ Rt.chain
      refine ⟨by simp only [Impl.freeAt]; split <;> exact Rt.next, Rt.limit, Rt.width_lt,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- A live header, so a slot other than the freed one: untouched on both sides.
        intro i hi hodd
        have hne : i.toNat ≠ slotOf p.raw := hhdr i hodd
        rw [hread i, ite_eq_right hne] at hodd ⊢
        simp only [Impl.freeAt]
        split <;>
          (rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by omega),
            ite_eq_right (fun e => hne (by rw [← hslotU, e.1]))]
           exact Rt.hdr_live i hi hodd)
      · -- A dead header: the freed slot's is even on the byte side too.
        intro i hi heven
        rw [hread i] at heven
        by_cases hsame : i.toNat = slotOf p.raw
        · have hiu : i = Impl.slotU p.raw.toUInt64 := by
            apply UInt64.toNat_inj.mp; rw [hslotU, hsame]
          simp only [Impl.freeAt, hiu]
          split
          · rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by rw [hslotU]; omega),
              ite_eq_left ⟨rfl, by rw [hslotU]; exact hcap⟩]
            exact deadHdrU_link_even (by rw [hgenU]; exact genOf_lt _) hheadlt'
          · rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by rw [hslotU]; omega),
              ite_eq_left ⟨rfl, by rw [hslotU]; exact hcap⟩]
            rw [toNat_deadHdrU (by rw [hgenU]; exact genOf_lt _)]
            exact deadHdr_even _
        · rw [ite_eq_right hsame] at heven
          simp only [Impl.freeAt]
          split <;>
            (rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by omega),
              ite_eq_right (fun e => hsame (by rw [← hslotU, e.1]))]
             exact Rt.hdr_dead i hi heven)
      · intro i j hi hj
        simp only [Impl.freeAt, Model.fld_freeAt]
        split <;> exact Rt.fld i j hi hj
      · simp only [Impl.freeAt]; split <;> (rw [size_wrW]; exact Rt.hdr_whole)
      · simp only [Impl.freeAt]; split <;> exact Rt.fld_whole
      · simp only [Impl.freeAt, Model.next_freeAt]
        split <;> (rw [capW_wrW]; exact Rt.hdr_cap)
      · simp only [Impl.freeAt, Model.next_freeAt]; split <;> exact Rt.fld_cap
      · -- The free list: the freed slot goes on the front, or the slot is retired.
        simp only [Impl.freeAt, Model.freeL_freeAt, hgsl, hgen,
          show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega]
        by_cases hlt : Impl.genU p.raw.toUInt64 < Impl.maxGenU
        case pos =>
          rw [ite_eq_left hlt, ite_eq_left (show genOf p.raw < maxGen by rw [← hgenlt]; exact hlt),
            ListMem.get_set, ite_eq_left rfl]
          rw [show slotOf p.raw = (Impl.slotU p.raw.toUInt64).toNat from hslotU.symm]
          refine Chain.cons (i := Impl.slotU p.raw.toUInt64)
            (by rw [hslotU]; have := Rt.limit; omega) ?_
          rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by rw [hslotU]; omega),
            ite_eq_left ⟨rfl, by rw [hslotU]; exact hcap⟩,
            linkOfU_deadHdrU (by rw [hgenU]; exact genOf_lt _) hheadlt']
          exact Rt.chain.write_other _ _ Rt.hdr_whole (by rw [hslotU]; omega)
            (by rw [hslotU, ← hgsl]; exact hnotmem)
        case neg =>
          rw [ite_eq_right hlt,
            ite_eq_right (show ¬ genOf p.raw < maxGen by rw [← hgenlt]; exact hlt)]
          exact Rt.chain.write_other _ _ Rt.hdr_whole (by rw [hslotU]; omega)
            (by rw [hslotU, ← hgsl]; exact hnotmem)


/-! ## Allocating

`alloc` is **not** covered, and the reason is in `Rel` itself: `hdr_dead` records only that a dead
slot's header is even on both sides. The byte side's dead header also carries the free-list link,
and `claim` reads the slot's generation out of it (`genHU`), so relating the generation a reused
slot gets would need `hdr_dead` to record the header's shape — that it is
`deadHdrU g + linkBitsU l` with `g` the model's generation and `l` the chain's link — rather than
its parity. That strengthening threads through `empty_rel`, `set_rel`, `free_rel` and `Chain`, and
is the work left to do. What is here is the groundwork it will need: the two lemmas below, which
say that growing the arrays changes nothing the relation talks about.
-/

/-- Growing an array keeps every word it had, and only adds capacity. -/
theorem relTab_growW {m : Model K} {t : Table} {c w : Nat} (R : RelTab m t c w) (nh nf : Nat) :
    RelTab m ⟨growW t.hdr nh, growW t.fld nf, t.next, t.freeHead⟩ c w := by
  refine ⟨R.next, R.limit, R.width_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hodd; rw [rdW_growW]; exact R.hdr_live i hi hodd
  · intro i hi heven; rw [rdW_growW]; exact R.hdr_dead i hi heven
  · intro i j hi hj; rw [rdW_growW]; exact R.fld i j hi hj
  · exact size_growW _ _ R.hdr_whole
  · exact size_growW _ _ R.fld_whole
  · exact Nat.le_trans R.hdr_cap (capW_le_growW _ _)
  · exact Nat.le_trans R.fld_cap (capW_le_growW _ _)
  · exact R.chain.grow _

end Bytestore

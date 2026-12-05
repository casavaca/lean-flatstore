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

/-- A free list with something on it has a non-zero head: a head is a slot number plus one. -/
theorem Chain.head_ne_zero {hdr : ByteArray} {c : Nat} {hd : UInt64} {l : List Nat}
    (h : Chain hdr c hd l) (hl : l ≠ []) : hd ≠ 0 := by
  cases h with
  | nil => exact absurd rfl hl
  | cons hi _ => rename_i j _ _; intro e; apply Nat.ne_of_lt hi; u64_omega

/-- An empty list has a zero head. -/
theorem Chain.head_zero_of_nil {hdr : ByteArray} {c : Nat} {hd : UInt64}
    (h : Chain hdr c hd []) : hd = 0 := by
  cases h with
  | nil => rfl

/-- A zero head means an empty list. -/
theorem Chain.nil_of_head_zero {hdr : ByteArray} {c : Nat} {l : List Nat}
    (h : Chain hdr c 0 l) : l = [] := by
  rcases l with _ | ⟨g, rest⟩
  · rfl
  · exact absurd rfl (h.head_ne_zero (by simp))

/-- What a non-empty free list says about its head: the head is the first slot plus one, and the
rest of the list hangs off that slot's dead header. -/
theorem Chain.cons_inv {hdr : ByteArray} {c : Nat} {hd : UInt64} {g : Nat} {rest : List Nat}
    (h : Chain hdr c hd (g :: rest)) :
    (hd - 1).toNat < 2 ^ 43 - 1 ∧ hd.toNat = (hd - 1).toNat + 1 ∧ g = (hd - 1).toNat * 32 + c ∧
      Chain hdr c (linkOfU (rdW hdr (hd - 1))) rest := by
  cases h with
  | cons hi hch =>
    rename_i j
    have hb : j.toNat + 1 < 2 ^ 64 := by omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by u64_omega
    have he : j + 1 - 1 = j := UInt64.add_sub_cancel j 1
    rw [he]
    exact ⟨hi, hj1, rfl, hch⟩

/-- The table of class `c` holds the model's words for the slots of that class. -/
structure RelTab (m : Model K) (t : Table) (c : Nat) (w : Nat) : Prop where
  next : t.next.toNat = m.next.read c
  limit : m.next.read c < 2 ^ 43
  width_lt : w < 2 ^ 16
  /-- A live header word agrees exactly. -/
  hdr_live : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read (i.toNat * 32 + c) % 2 = 1 →
    (rdW t.hdr i).toNat = m.hdr.read (i.toNat * 32 + c)
  /-- A dead header word keeps a free-list link in its spare bits on the byte side, so it is not
  the model's word; what is related is its parity, which makes it never a live header, and its
  generation, which is what `claim` reads when it reuses the slot. -/
  hdr_dead : ∀ i : UInt64, i.toNat < 2 ^ 43 → m.hdr.read (i.toNat * 32 + c) % 2 = 0 →
    (rdW t.hdr i).toNat % 2 = 0 ∧
      (Impl.genHU (rdW t.hdr i)).toNat = genH (m.hdr.read (i.toNat * 32 + c))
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
    rw [htab, show (Impl.emptyTable).hdr = ByteArray.empty from rfl, rdW_empty,
      show (Model.empty (K := K)).hdr = ({} : NatMem) from rfl, NatMem.read_empty,
      Impl.genHU_zero]
    exact ⟨rfl, rfl⟩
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
@[simp] theorem size_modifyTab (s : Impl K) (c : Nat) (f : Table → Table) :
    (s.modifyTab c f).tabs.size = s.tabs.size := by
  cases s with | mk tabs => simp [Impl.modifyTab]

theorem tab_set_self (tabs : Array Table) (c : Nat) (hc : c < tabs.size) (X : Table) :
    (⟨tabs.set! c X⟩ : Impl K).tab c = X := by
  unfold Impl.tab
  simp only
  rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  simp [hc]

theorem tab_set_other (tabs : Array Table) (c c' : Nat) (hne : c' ≠ c) (X : Table) :
    (⟨tabs.set! c X⟩ : Impl K).tab c' = (⟨tabs⟩ : Impl K).tab c' := by
  unfold Impl.tab
  simp only
  rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    ite_eq_right (fun e => hne e.symm)]

/-- The table `alloc` leaves behind: the claimed table with the new object's fields written. -/
def allocTab (t : Table) (k : K) (init : (f : Field k) → Ty f) : Table :=
  ⟨(Impl.claim t (kindIdx k) (slotWidth k)).2.hdr,
    Impl.initFields (K := K) (Impl.claim t (kindIdx k) (slotWidth k)).2.fld (Impl.widthU k)
      (Impl.claim t (kindIdx k) (slotWidth k)).1 init (fields k),
    (Impl.claim t (kindIdx k) (slotWidth k)).2.next,
    (Impl.claim t (kindIdx k) (slotWidth k)).2.freeHead⟩

/-- Reading past a write at another index. -/
theorem getElem!_set_ne (a : Array Table) (i j : Nat) (v : Table) (h : i < a.size) (hne : j ≠ i) :
    (a.set i v h)[j]! = a[j]! := by
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?, Array.getElem?_set_ne (ne := fun e => hne e.symm)]

theorem fst_alloc (s : Impl K) (k : K) (init : (f : Field k) → Ty f)
    (hc : cls k < s.tabs.size) :
    ((s.alloc k init).1).raw = (Impl.claim (s.tab (cls k)) (kindIdx k) (slotWidth k)).1.toNat := by
  cases s with
  | mk tabs =>
    have hc' : cls k < tabs.size := hc
    unfold Impl.alloc Impl.tab
    simp only [Array.swapAt!, Array.swapAt, dite_eq_left hc', Array.getElem!_eq_getD]
    rfl

theorem tab_alloc (s : Impl K) (k : K) (init : (f : Field k) → Ty f)
    (hc : cls k < s.tabs.size) (c' : Nat) :
    (s.alloc k init).2.tab c' =
      if c' = cls k then allocTab (s.tab (cls k)) k init else s.tab c' := by
  cases s with
  | mk tabs =>
    have hc' : cls k < tabs.size := hc
    have hgi : (⟨tabs⟩ : Impl K).tab (cls k) = tabs[cls k] := by
      unfold Impl.tab
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hc']
      rfl
    have halloc : ((⟨tabs⟩ : Impl K).alloc k init).2 =
        ⟨(tabs.set (cls k) Impl.emptyTable hc').set! (cls k)
          (allocTab ((⟨tabs⟩ : Impl K).tab (cls k)) k init)⟩ := by
      unfold Impl.alloc allocTab
      simp only [Array.swapAt!, Array.swapAt, dite_eq_left hc', hgi]
    rw [halloc]
    by_cases e : c' = cls k
    · rw [ite_eq_left e, e,
        tab_set_self (tabs.set (cls k) Impl.emptyTable hc') (cls k) (by simp [hc'])]
    · rw [ite_eq_right e,
        tab_set_other (tabs.set (cls k) Impl.emptyTable hc') (cls k) c' e]
      unfold Impl.tab
      simp only
      exact getElem!_set_ne tabs (cls k) c' Impl.emptyTable hc' e

theorem tab_modifyTab_other (s : Impl K) (c c' : Nat) (hne : c ≠ c') (f : Table → Table) :
    (s.modifyTab c f).tab c' = s.tab c' := by
  unfold Impl.modifyTab Impl.tab
  cases s with
  | mk tabs =>
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right hne]

/-- One matched field write: the model writes the words `ws` at the field's model index, the byte
side writes words that agree with them at the field's byte offset, and the rest of both sides is
left alone. The store after the write is given by its tables, so that a run of writes can be
composed without any algebra on `modifyTab`. -/
theorem write_rel {m : Model K} {s s' : Impl K} (R : Rel m s) {k : K} (p : Ptr k)
    (hp : p.raw < 2 ^ 63) (hslot : slotOf p.raw < m.next.read (cls k)) (f : Field k)
    (ws : Fin (codec f).words → Nat) (us : Fin (codec f).words → UInt64)
    (hmatch : ∀ i, (us i).toNat = ws i)
    (hself : s'.tab (cls k) = ⟨(s.tab (cls k)).hdr,
      wrWs (s.tab (cls k)).fld (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64)
        (codec f).words us, (s.tab (cls k)).next, (s.tab (cls k)).freeHead⟩)
    (hother : ∀ c, c ≠ cls k → s'.tab c = s.tab c) :
    Rel (m.setW (Model.off (Model.gr p) (index f)) (codec f).words ws) s' := by
  have hck := cls_lt k
  have hfit := index_fit (K := K) f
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
    rw [hother (cls k') hcc]
    refine ⟨Rt.next, Rt.limit, Rt.width_lt, Rt.hdr_live, Rt.hdr_dead, ?_, Rt.hdr_whole,
      Rt.fld_whole, Rt.hdr_cap, Rt.fld_cap, Rt.chain⟩
    intro i j hi hj
    rw [Rt.fld i j hi hj]
    simp only [Model.fld_setW, NatMem.read_writeN]
    rw [dite_eq_right]
    intro cc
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
    rw [hself]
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
          (Nat.mul_lt_mul_of_lt_of_lt (slotOf_lt hp) (slotWidth_lt k)) (by omega)
      rw [hoff0]
      have h2 := slotWidth_lt k
      omega
    refine ⟨Rt.next, Rt.limit, Rt.width_lt, Rt.hdr_live, Rt.hdr_dead, ?_, Rt.hdr_whole,
      ?_, Rt.hdr_cap, ?_, Rt.chain⟩
    · intro i j hi hj
      have hwlt : slotWidth k < 2 ^ 16 := slotWidth_lt k
      have hprod : i.toNat * slotWidth k < 2 ^ 59 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hi hwlt) (by omega)
      have htoNat : ((i.toNat * slotWidth k + j).toUInt64).toNat =
          i.toNat * slotWidth k + j := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp only
      rw [rdW_wrWs _ _ _ _ Rt.fld_whole hcap hlim _ (by rw [htoNat]; omega),
        Model.fld_setW, NatMem.read_writeN]
      simp only [htoNat]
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
          hmatch]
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
    · simp only; rw [size_wrWs]; exact Rt.fld_whole
    · simp only; rw [capW_wrWs]; exact Rt.fld_cap

theorem set_rel {m : Model K} {s : Impl K} (R : Rel m s) {k : K} (p : Ptr k) (f : Field k)
    (v : Ty f) (hv : ∀ i, (codec f).encN v i < 2 ^ 64)
    (hsize : cls k < s.tabs.size) : Rel (m.set p f v) (s.set p f v) := by
  have halive : s.alive p = m.alive p := alive_eq R p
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
    -- A live object's slot is in use, which is what the write needs.
    have hslot : slotOf p.raw < m.next.read (cls k) := by
      have hck := cls_lt k
      have h1 := (Model.aliveRaw_iff.mp hal).1
      rw [show slotOf (Model.gr p) = slotOf p.raw * 32 + cls k from slotOf_graw _ _,
        show (slotOf p.raw * 32 + cls k) / 32 = slotOf p.raw from by omega,
        show (slotOf p.raw * 32 + cls k) % 32 = cls k from by omega] at h1
      exact h1
    refine write_rel R p hp hslot f ((codec f).encN v) ((codec f).encW v)
      (fun i => (codec f).encW_eq v i (hv i)) ?_ ?_
    · rw [tab_modifyTab_self s (cls k) hsize _]
      cases s.tab (cls k) <;> rfl
    · intro c hne
      exact tab_modifyTab_other s (cls k) c (fun e => hne e.symm) _

/-- The word a field is written as agrees with the model's number for it, as long as it fits a
word: `ptrWord` is `toUInt64` in the logic, and aborts at run time instead of truncating. -/
theorem toNat_word {k : K} (f : Field k) {n : Nat} (hn : n < 2 ^ 64) :
    (Impl.word f n).toNat = n := by
  unfold Impl.word ptrWord
  split <;> rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- A run of matched field writes: `initFields` on both sides. The store is given by its tables,
so each step feeds the next without any algebra on `modifyTab`. -/
theorem initFields_rel {m : Model K} {s s' : Impl K} {k : K} (p : Ptr k)
    (hp : p.raw < 2 ^ 63) (init : (f : Field k) → Ty f)
    (hinit : ∀ (f : Field k) (i : Fin (codec f).words), (codec f).encN (init f) i < 2 ^ 64)
    (fs : List (Field k)) (R : Rel m s) (hslot : slotOf p.raw < m.next.read (cls k))
    (hsize : cls k < s.tabs.size)
    (hself : s'.tab (cls k) = ⟨(s.tab (cls k)).hdr,
      Impl.initFields (K := K) (s.tab (cls k)).fld (Impl.widthU k) p.raw.toUInt64 init fs,
      (s.tab (cls k)).next, (s.tab (cls k)).freeHead⟩)
    (hother : ∀ c, c ≠ cls k → s'.tab c = s.tab c) :
    Rel (m.initFields (Model.gr p) init fs) s' := by
  induction fs generalizing m s with
  | nil =>
    -- Nothing written: the tables of `s'` are those of `s`.
    refine ⟨fun k' => ?_⟩
    by_cases hcc : cls k' = cls k
    · have hw : slotWidth k' = slotWidth k := slotWidth_cls hcc
      have Rt := R.tabs k'
      rw [hcc, hw] at Rt ⊢
      rw [hself]
      show RelTab m ⟨(s.tab (cls k)).hdr, (s.tab (cls k)).fld, (s.tab (cls k)).next,
        (s.tab (cls k)).freeHead⟩ (cls k) (slotWidth k)
      cases h : s.tab (cls k) with
      | mk hdr fld next head => rw [h] at Rt; exact Rt
    · rw [hother (cls k') hcc]; exact R.tabs k'
  | cons f fs ih =>
    -- The head field, then the rest.
    have hself1 : (s.modifyTab (cls k) fun t => Impl.setW t
        (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64) (codec f).words
        (fun i => Impl.word f ((codec f).encN (init f) i))).tab (cls k) =
        ⟨(s.tab (cls k)).hdr,
          wrWs (s.tab (cls k)).fld
            (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64) (codec f).words
            (fun i => Impl.word f ((codec f).encN (init f) i)),
          (s.tab (cls k)).next, (s.tab (cls k)).freeHead⟩ := by
      rw [tab_modifyTab_self s (cls k) hsize _]
      cases s.tab (cls k) <;> rfl
    have hother1 : ∀ c, c ≠ cls k → (s.modifyTab (cls k) fun t => Impl.setW t
        (Impl.offU (Impl.widthU k) p.raw.toUInt64 (index f).toUInt64) (codec f).words
        (fun i => Impl.word f ((codec f).encN (init f) i))).tab c = s.tab c :=
      fun c hne => tab_modifyTab_other s (cls k) c (fun e => hne e.symm) _
    have hone := write_rel R p hp hslot f ((codec f).encN (init f))
      (fun i => Impl.word f ((codec f).encN (init f) i))
      (fun i => toNat_word f (hinit f i)) hself1 hother1
    refine ih hone (by rw [Model.next_setW]; exact hslot)
      (by rw [size_modifyTab]; exact hsize) ?_ ?_
    · rw [hself1, hself]
      cases s.tab (cls k) <;> rfl
    · intro c hne
      rw [hother1 c hne]
      exact hother c hne

/-- `claim` reusing the first slot on the free list. -/
theorem claim_reuse (t : Table) (kd w : Nat) (h : t.freeHead ≠ 0) :
    Impl.claim t kd w =
      (Impl.mkRawU (t.freeHead - 1) (Impl.genHU (rdW t.hdr (t.freeHead - 1)) + 1),
        ⟨wrW t.hdr (t.freeHead - 1)
            (mkHdrU kd (Impl.genHU (rdW t.hdr (t.freeHead - 1)) + 1)),
          t.fld, t.next, linkOfU (rdW t.hdr (t.freeHead - 1))⟩) := by
  cases t with
  | mk hdr fld next head =>
    unfold Impl.claim
    simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]

/-- `claim` taking the next never-used slot, which grows both arrays. -/
theorem claim_bump (t : Table) (kd w : Nat) (h0 : t.freeHead = 0)
    (hl : ¬ (Impl.slotLimitU ≤ t.next)) :
    Impl.claim t kd w =
      (Impl.mkRawU t.next (Impl.genHU (rdW t.hdr t.next) + 1),
        ⟨wrW (growW t.hdr (t.next.toNat + 1)) t.next
            (mkHdrU kd (Impl.genHU (rdW t.hdr t.next) + 1)),
          growW t.fld ((t.next.toNat + 1) * w), t.next + 1, 0⟩) := by
  cases t with
  | mk hdr fld next head =>
    have h0' : head = 0 := h0
    have hl' : ¬ (Impl.slotLimitU ≤ next) := hl
    subst h0'
    unfold Impl.claim
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ge_iff_le, hl', rdW_growW]

/-! ## Claiming a slot

Both sides take the first slot on the class's free list, or, with the list empty, the next
never-used slot. The free list is where the two sides are least alike — the byte side threads it
through the dead headers — so this is where `Chain` and the generation half of `hdr_dead` are
used: the slot each side picks is the same, and so is the generation it hands out.
-/

/-- The byte side's claim, in pieces: the slot, and the table it leaves. -/
theorem claim_rel {m : Model K} {s s' : Impl K} (R : Rel m s) (k : K)
    (hroom : m.next.read (cls k) + 1 < 2 ^ 43)
    (hself : s'.tab (cls k) = (Impl.claim (s.tab (cls k)) (kindIdx k) (slotWidth k)).2)
    (hother : ∀ c, c ≠ cls k → s'.tab c = s.tab c) :
    ((Impl.claim (s.tab (cls k)) (kindIdx k) (slotWidth k)).1).toNat = lraw (m.claim k).1 ∧
      lraw (m.claim k).1 < 2 ^ 63 ∧
      slotOf (lraw (m.claim k).1) < (m.claim k).2.next.read (cls k) ∧
      graw (cls k) (lraw (m.claim k).1) = (m.claim k).1 ∧
      Rel (m.claim k).2 s' := by
  have hck := cls_lt k
  have hkd := kindIdx_lt k
  have Rt := R.tabs k
  -- The slot and generation the model picks.
  have hslotmod : m.claimSlot k % 32 = cls k := by
    unfold Model.claimSlot
    by_cases h1 : m.freeL.get (cls k) = []
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      obtain ⟨g, rest, hc⟩ := List.exists_cons_of_ne_nil h1
      rw [hc]
      show g % 32 = cls k
      exact (m.inv.free_ok (cls k) g (by rw [hc]; exact List.mem_cons_self)).1
  -- The model's header after the claim, at the claimed slot and elsewhere.
  have hself_m : (m.claim k).2.hdr.read (m.claimSlot k) =
      mkHdr (kindIdx k) (m.claimGen k) := by
    rw [Model.hdr_claim, NatMem.read_write, ite_eq_left rfl]
  have hother_m : ∀ j : Nat, j ≠ m.claimSlot k →
      (m.claim k).2.hdr.read j = m.hdr.read j := by
    intro j hj
    rw [Model.hdr_claim, NatMem.read_write, ite_eq_right (fun e => hj e.symm)]
  have hfld_m : (m.claim k).2.fld = m.fld := Model.fld_claim m k
  -- A slot of another class is not the claimed slot.
  have hne_cls : ∀ (c' : Nat) (i : UInt64), c' < 32 → c' ≠ cls k →
      i.toNat * 32 + c' ≠ m.claimSlot k := by
    intro c' i hc' hne e
    exact hne (by omega)
  -- The generation handed out fits the field, whichever slot it comes from.
  have hgenlt : m.claimGen k < 1048576 := by
    unfold Model.claimGen
    by_cases h1 : m.freeL.get (cls k) = []
    · have hslotm : m.claimSlot k = m.next.read (cls k) * 32 + cls k := by
        unfold Model.claimSlot; rw [ite_eq_left h1]
      have hzero : m.hdr.read (m.claimSlot k) = 0 := by
        rw [hslotm]
        refine m.inv.above _ ?_
        rw [show (m.next.read (cls k) * 32 + cls k) % 32 = cls k from by omega,
          show (m.next.read (cls k) * 32 + cls k) / 32 = m.next.read (cls k) from by omega]
        exact Nat.le_refl _
      rw [hzero]
      unfold genH
      omega
    · obtain ⟨g, rest, hc⟩ := List.exists_cons_of_ne_nil h1
      have hslotm : m.claimSlot k = g := by
        unfold Model.claimSlot; rw [ite_eq_right h1, hc]; exact rfl
      have := (m.inv.free_ok (cls k) g (by rw [hc]; exact List.mem_cons_self)).2.2.2
      unfold maxGen at this
      rw [hslotm]
      omega
  have hgr : graw (cls k) (lraw (m.claim k).1) = (m.claim k).1 :=
    graw_lraw (by rw [Model.fst_claim, slotOf_mkRaw _ hgenlt]; exact hslotmod)
  by_cases h1 : m.freeL.get (cls k) = []
  case pos =>
    -- No free slot: both sides take the next never-used one, generation one.
    have hslotm : m.claimSlot k = m.next.read (cls k) * 32 + cls k := by
      unfold Model.claimSlot; rw [ite_eq_left h1]
    have hzero : m.hdr.read (m.claimSlot k) = 0 := by
      rw [hslotm]
      refine m.inv.above _ ?_
      rw [show (m.next.read (cls k) * 32 + cls k) % 32 = cls k from by omega,
        show (m.next.read (cls k) * 32 + cls k) / 32 = m.next.read (cls k) from by omega]
      exact Nat.le_refl _
    have hgenm : m.claimGen k = 1 := by
      unfold Model.claimGen; rw [hzero]; rfl
    have hnexts : ((s.tab (cls k)).next).toNat = m.next.read (cls k) := Rt.next
    have hhead : (s.tab (cls k)).freeHead = 0 :=
      Chain.head_zero_of_nil (by rw [← h1]; exact Rt.chain)
    have hlimU : (Impl.slotLimitU).toNat = 2 ^ 43 - 1 := by decide +kernel
    have hl' : ¬ (Impl.slotLimitU ≤ (s.tab (cls k)).next) := by
      rw [UInt64.le_iff_toNat_le, hlimU, hnexts]
      omega
    -- The generation the byte side reads out of the never-used header.
    have hgenU : (Impl.genHU (rdW (s.tab (cls k)).hdr (s.tab (cls k)).next)).toNat = 0 := by
      have h := (Rt.hdr_dead (s.tab (cls k)).next (by rw [hnexts]; omega)
        (by rw [hnexts, ← hslotm, hzero])).2
      rw [h, hnexts, ← hslotm, hzero]
      rfl
    have hgplus : (Impl.genHU (rdW (s.tab (cls k)).hdr (s.tab (cls k)).next) + 1).toNat = 1 := by
      have := hgenU
      u64_omega
    rw [claim_bump _ _ _ hhead hl'] at hself ⊢
    -- The claimed slot's number and generation, on each side.
    have hslotU : ((s.tab (cls k)).next).toNat < 2 ^ 43 := by rw [hnexts]; omega
    have hone : (1 : Nat) < 1048576 := by omega
    have hlrawval : lraw (m.claim k).1 = mkRaw (m.next.read (cls k)) 1 := by
      rw [Model.fst_claim, hslotm, hgenm]
      unfold lraw
      rw [slotOf_mkRaw _ hone, genOf_mkRaw _ hone,
        show (m.next.read (cls k) * 32 + cls k) / 32 = m.next.read (cls k) from by omega]
    have hptr : (Impl.mkRawU (s.tab (cls k)).next
        (Impl.genHU (rdW (s.tab (cls k)).hdr (s.tab (cls k)).next) + 1)).toNat =
        lraw (m.claim k).1 := by
      rw [toNat_mkRawU hslotU (by rw [hgplus]; omega), hgplus, hlrawval, hnexts]
    have hlrawlt : lraw (m.claim k).1 < 2 ^ 63 := by
      rw [hlrawval]; unfold mkRaw; omega
    have hslotlraw : slotOf (lraw (m.claim k).1) = m.next.read (cls k) := by
      rw [hlrawval, slotOf_mkRaw _ hone]
    have hnextm : (m.claim k).2.next.read (cls k) = m.next.read (cls k) + 1 := by
      rw [Model.next_claim, ite_eq_left h1, NatMem.read_write, ite_eq_left rfl]
    refine ⟨hptr, hlrawlt, by rw [hslotlraw, hnextm]; omega, hgr, ⟨fun k' => ?_⟩⟩
    have Rt' := R.tabs k'
    have hck' := cls_lt k'
    by_cases hcc : cls k' = cls k
    case neg =>
      -- Another class: nothing of it changed on either side.
      rw [hother (cls k') hcc]
      have hnx : (m.claim k).2.next.read (cls k') = m.next.read (cls k') := by
        rw [Model.next_claim, ite_eq_left h1, NatMem.read_write,
          ite_eq_right (fun e => hcc e.symm)]
      refine ⟨by rw [hnx]; exact Rt'.next, by rw [hnx]; exact Rt'.limit,
        Rt'.width_lt, ?_, ?_, ?_, Rt'.hdr_whole, Rt'.fld_whole, ?_, ?_, ?_⟩
      · intro i hi hodd
        rw [hother_m _ (hne_cls (cls k') i hck' hcc)] at hodd ⊢
        exact Rt'.hdr_live i hi hodd
      · intro i hi heven
        rw [hother_m _ (hne_cls (cls k') i hck' hcc)] at heven ⊢
        exact Rt'.hdr_dead i hi heven
      · intro i j hi hj; rw [hfld_m]; exact Rt'.fld i j hi hj
      · rw [hnx]; exact Rt'.hdr_cap
      · rw [hnx]; exact Rt'.fld_cap
      · rw [Model.freeL_claim, ite_eq_left h1]; exact Rt'.chain
    case pos =>
      -- The claimed class.
      have hw : slotWidth k' = slotWidth k := slotWidth_cls hcc
      rw [hcc, hw] at Rt' ⊢
      rw [hself]
      simp only
      have hhw := Rt.hdr_whole
      have hgw : (growW (s.tab (cls k)).hdr ((s.tab (cls k)).next.toNat + 1)).size % 8 = 0 :=
        size_growW _ _ hhw
      have hgcap : (s.tab (cls k)).next.toNat + 1 ≤
          capW (growW (s.tab (cls k)).hdr ((s.tab (cls k)).next.toNat + 1)) :=
        capW_growW _ _
      have hmkhdr : (mkHdrU (kindIdx k)
          (Impl.genHU (rdW (s.tab (cls k)).hdr (s.tab (cls k)).next) + 1)).toNat =
          mkHdr (kindIdx k) 1 := by
        rw [toNat_mkHdrU hkd (by rw [hgplus]; omega), hgplus]
      -- A slot other than the claimed one is not the model's claimed slot either.
      have hframe : ∀ i : UInt64, i ≠ (s.tab (cls k)).next →
          i.toNat * 32 + cls k ≠ m.claimSlot k := by
        intro i hne e
        rw [hslotm] at e
        exact hne (UInt64.toNat_inj.mp (by rw [hnexts]; omega))
      refine ⟨?_, by rw [hnextm]; omega, Rt.width_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hnextm]
        have hadd : ((s.tab (cls k)).next + 1).toNat = (s.tab (cls k)).next.toNat + 1 := by
          have := hslotU; u64_omega
        rw [hadd, hnexts]
      · -- A live header: the claimed slot, or one that neither side touched.
        intro i hi hodd
        by_cases hsame : i = (s.tab (cls k)).next
        · rw [hsame, rdW_wrW _ _ hgw (by omega) (by omega), ite_eq_left ⟨rfl, by omega⟩, hmkhdr,
            hnexts, ← hslotm, hself_m, hgenm]
        · rw [rdW_wrW _ _ hgw (by omega) (by omega), ite_eq_right (fun e => hsame e.1.symm),
            rdW_growW]
          rw [hother_m _ (hframe i hsame)] at hodd ⊢
          exact Rt.hdr_live i hi hodd
      · -- A dead header is not the claimed slot's, which is live on both sides now.
        intro i hi heven
        have hsame : i ≠ (s.tab (cls k)).next := by
          intro e
          rw [e, hnexts, ← hslotm, hself_m, mkHdr_odd] at heven
          exact absurd heven (by decide)
        rw [rdW_wrW _ _ hgw (by omega) (by omega), ite_eq_right (fun e => hsame e.1.symm),
          rdW_growW]
        rw [hother_m _ (hframe i hsame)] at heven ⊢
        exact Rt.hdr_dead i hi heven
      · intro i j hi hj; rw [rdW_growW, hfld_m]; exact Rt.fld i j hi hj
      · rw [size_wrW]; exact hgw
      · exact size_growW _ _ Rt.fld_whole
      · rw [hnextm, capW_wrW, ← hnexts]; exact hgcap
      · rw [hnextm, ← hnexts]; exact capW_growW _ _
      · rw [Model.freeL_claim, ite_eq_left h1, h1]
        exact .nil
  case neg =>
    -- A free slot: both sides take the one the list's head names, with the next generation.
    obtain ⟨g, rest, hc⟩ := List.exists_cons_of_ne_nil h1
    have hslotm : m.claimSlot k = g := by
      unfold Model.claimSlot
      rw [ite_eq_right h1, hc]
      exact rfl
    have hfree := m.inv.free_ok (cls k) g (by rw [hc]; exact List.mem_cons_self)
    have hnodup : g ∉ rest := by
      have := m.inv.nodup (cls k); rw [hc] at this; exact (List.nodup_cons.mp this).1
    -- What the chain says about the byte side's head.
    obtain ⟨hi, hfh, hgi, hch⟩ := Chain.cons_inv (by rw [← hc]; exact Rt.chain)
    have hhead : (s.tab (cls k)).freeHead ≠ 0 := by
      intro e; rw [e] at hfh; simp at hfh
    have hslotlt : ((s.tab (cls k)).freeHead - 1).toNat < 2 ^ 43 := by omega
    -- The generation each side hands out.
    have hgenU : (Impl.genHU (rdW (s.tab (cls k)).hdr ((s.tab (cls k)).freeHead - 1))).toNat =
        genH (m.hdr.read g) := by
      have h := (Rt.hdr_dead ((s.tab (cls k)).freeHead - 1) hslotlt
        (by rw [← hgi]; exact hfree.2.2.1)).2
      rw [h, ← hgi]
    have hgenm : m.claimGen k = genH (m.hdr.read g) + 1 := by
      unfold Model.claimGen; rw [hslotm]
    have hgplus : (Impl.genHU (rdW (s.tab (cls k)).hdr ((s.tab (cls k)).freeHead - 1)) + 1).toNat =
        m.claimGen k := by
      have h1' := hgenU
      have h2' := hgenlt
      rw [hgenm] at h2' ⊢
      u64_omega
    rw [claim_reuse _ _ _ hhead] at hself ⊢
    have hlrawval : lraw (m.claim k).1 =
        mkRaw ((s.tab (cls k)).freeHead - 1).toNat (m.claimGen k) := by
      rw [Model.fst_claim, hslotm]
      unfold lraw
      rw [slotOf_mkRaw _ hgenlt, genOf_mkRaw _ hgenlt, hgi,
        show (((s.tab (cls k)).freeHead - 1).toNat * 32 + cls k) / 32 =
          ((s.tab (cls k)).freeHead - 1).toNat from by omega]
    have hptr : (Impl.mkRawU ((s.tab (cls k)).freeHead - 1)
        (Impl.genHU (rdW (s.tab (cls k)).hdr ((s.tab (cls k)).freeHead - 1)) + 1)).toNat =
        lraw (m.claim k).1 := by
      rw [toNat_mkRawU hslotlt (by rw [hgplus]; exact hgenlt), hgplus, hlrawval]
    have hlrawlt : lraw (m.claim k).1 < 2 ^ 63 := by
      rw [hlrawval]; unfold mkRaw; omega
    have hslotlraw : slotOf (lraw (m.claim k).1) = ((s.tab (cls k)).freeHead - 1).toNat := by
      rw [hlrawval, slotOf_mkRaw _ hgenlt]
    have hnextm : ∀ c : Nat, (m.claim k).2.next.read c = m.next.read c := by
      intro c; rw [Model.next_claim, ite_eq_right h1]
    refine ⟨hptr, hlrawlt, ?_, hgr, ⟨fun k' => ?_⟩⟩
    · rw [hslotlraw, hnextm]
      have := hfree.2.1
      rw [hgi, show (((s.tab (cls k)).freeHead - 1).toNat * 32 + cls k) / 32 =
        ((s.tab (cls k)).freeHead - 1).toNat from by omega] at this
      exact this
    have Rt' := R.tabs k'
    have hck' := cls_lt k'
    by_cases hcc : cls k' = cls k
    case neg =>
      -- Another class: nothing of it changed on either side.
      rw [hother (cls k') hcc]
      refine ⟨by rw [hnextm]; exact Rt'.next, by rw [hnextm]; exact Rt'.limit,
        Rt'.width_lt, ?_, ?_, ?_, Rt'.hdr_whole, Rt'.fld_whole,
        by rw [hnextm]; exact Rt'.hdr_cap, by rw [hnextm]; exact Rt'.fld_cap, ?_⟩
      · intro i hi' hodd
        rw [hother_m _ (hne_cls (cls k') i hck' hcc)] at hodd ⊢
        exact Rt'.hdr_live i hi' hodd
      · intro i hi' heven
        rw [hother_m _ (hne_cls (cls k') i hck' hcc)] at heven ⊢
        exact Rt'.hdr_dead i hi' heven
      · intro i j hi' hj; rw [hfld_m]; exact Rt'.fld i j hi' hj
      · rw [Model.freeL_claim, ite_eq_right h1, ListMem.get_set,
          ite_eq_right (fun e => hcc e.symm)]
        exact Rt'.chain
    case pos =>
      -- The claimed class.
      have hw : slotWidth k' = slotWidth k := slotWidth_cls hcc
      rw [hcc, hw] at Rt' ⊢
      rw [hself]
      simp only
      have hhw := Rt.hdr_whole
      have hcap : ((s.tab (cls k)).freeHead - 1).toNat < capW (s.tab (cls k)).hdr := by
        have h2 := Rt.hdr_cap
        have h3 := hfree.2.1
        rw [hgi, show (((s.tab (cls k)).freeHead - 1).toNat * 32 + cls k) / 32 =
          ((s.tab (cls k)).freeHead - 1).toNat from by omega] at h3
        omega
      have hmkhdr : (mkHdrU (kindIdx k)
          (Impl.genHU (rdW (s.tab (cls k)).hdr ((s.tab (cls k)).freeHead - 1)) + 1)).toNat =
          mkHdr (kindIdx k) (m.claimGen k) := by
        rw [toNat_mkHdrU hkd (by rw [hgplus]; exact hgenlt), hgplus]
      have hframe : ∀ i : UInt64, i ≠ (s.tab (cls k)).freeHead - 1 →
          i.toNat * 32 + cls k ≠ m.claimSlot k := by
        intro i hne e
        rw [hslotm, hgi] at e
        exact hne (UInt64.toNat_inj.mp (by omega))
      refine ⟨by rw [hnextm]; exact Rt.next, by rw [hnextm]; exact Rt.limit, Rt.width_lt,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- A live header: the claimed slot, or one that neither side touched.
        intro i hi' hodd
        by_cases hsame : i = (s.tab (cls k)).freeHead - 1
        · rw [hsame, rdW_wrW _ _ hhw (by omega) (by omega), ite_eq_left ⟨rfl, hcap⟩, hmkhdr,
            ← hgi, ← hslotm, hself_m]
        · rw [rdW_wrW _ _ hhw (by omega) (by omega), ite_eq_right (fun e => hsame e.1.symm)]
          rw [hother_m _ (hframe i hsame)] at hodd ⊢
          exact Rt.hdr_live i hi' hodd
      · -- A dead header is not the claimed slot's.
        intro i hi' heven
        have hsame : i ≠ (s.tab (cls k)).freeHead - 1 := by
          intro e
          rw [e, ← hgi, ← hslotm, hself_m, mkHdr_odd] at heven
          exact absurd heven (by decide)
        rw [rdW_wrW _ _ hhw (by omega) (by omega), ite_eq_right (fun e => hsame e.1.symm)]
        rw [hother_m _ (hframe i hsame)] at heven ⊢
        exact Rt.hdr_dead i hi' heven
      · intro i j hi' hj; rw [hfld_m]; exact Rt.fld i j hi' hj
      · rw [size_wrW]; exact hhw
      · exact Rt.fld_whole
      · rw [hnextm, capW_wrW]; exact Rt.hdr_cap
      · rw [hnextm]; exact Rt.fld_cap
      · -- The list loses its head, and the rest of it survives the header write.
        rw [Model.freeL_claim, ite_eq_right h1, ListMem.get_set, ite_eq_left rfl, hc]
        show Chain _ (cls k) (linkOfU (rdW (s.tab (cls k)).hdr ((s.tab (cls k)).freeHead - 1)))
          (List.tail (g :: rest))
        rw [List.tail_cons]
        exact hch.write_other _ _ hhw hslotlt (by rw [← hgi]; exact hnodup)

/-- `alloc` on both sides: the same pointer, and the relation again. The store must have room for
another slot of the class, which is also what the byte side's slot limit allows, and the initial
field words must fit a word, as `set` asks. -/
theorem alloc_rel {m : Model K} {s : Impl K} (R : Rel m s) (k : K)
    (init : (f : Field k) → Ty f)
    (hinit : ∀ (f : Field k) (i : Fin (codec f).words), (codec f).encN (init f) i < 2 ^ 64)
    (hsize : cls k < s.tabs.size) (hroom : m.next.read (cls k) + 1 < 2 ^ 43) :
    ((s.alloc k init).1).raw = ((m.alloc k init).1).raw ∧
      Rel (m.alloc k init).2 (s.alloc k init).2 := by
  -- The store right after the slot is claimed, before any field is written.
  let s1 : Impl K := s.modifyTab (cls k) fun t => (Impl.claim t (kindIdx k) (slotWidth k)).2
  have hs1 : s1.tab (cls k) = (Impl.claim (s.tab (cls k)) (kindIdx k) (slotWidth k)).2 :=
    tab_modifyTab_self s (cls k) hsize _
  have hs1' : ∀ c, c ≠ cls k → s1.tab c = s.tab c :=
    fun c hne => tab_modifyTab_other s (cls k) c (fun e => hne e.symm) _
  obtain ⟨hptr, hlt, hslot, hgr, R1⟩ := claim_rel R k hroom hs1 hs1'
  -- The pointer both sides return.
  have hfst : ((s.alloc k init).1).raw = lraw (m.claim k).1 := by
    rw [fst_alloc s k init hsize, hptr]
  have hmfst : ((m.alloc k init).1).raw = lraw (m.claim k).1 := rfl
  -- The claimed pointer, as a pointer of kind `k`.
  have hword : (lraw (m.claim k).1).toUInt64 =
      (Impl.claim (s.tab (cls k)) (kindIdx k) (slotWidth k)).1 := by
    apply UInt64.toNat_inj.mp
    rw [hptr] at *
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hfst, hmfst], ?_⟩
  -- The field writes, on the claimed store.
  have hmodel : (m.alloc k init).2 =
      (m.claim k).2.initFields (Model.gr (⟨lraw (m.claim k).1⟩ : Ptr k)) init (fields k) := by
    show (m.claim k).2.initFields (m.claim k).1 init (fields k) = _
    rw [show Model.gr (⟨lraw (m.claim k).1⟩ : Ptr k) = (m.claim k).1 from hgr]
  rw [hmodel]
  refine initFields_rel (⟨lraw (m.claim k).1⟩ : Ptr k) hlt init hinit (fields k) R1 hslot
    (by rw [size_modifyTab]; exact hsize) ?_ ?_
  · rw [tab_alloc s k init hsize, ite_eq_left rfl, hs1]
    unfold allocTab
    rw [hword]
  · intro c hne
    rw [tab_alloc s k init hsize, ite_eq_right hne, hs1' c hne]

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
      -- The model's header words of another class are untouched.
      have hread' : ∀ i : UInt64, (m.freeAt hal).hdr.read (i.toNat * 32 + cls k') =
          m.hdr.read (i.toNat * 32 + cls k') := by
        intro i
        simp only [Model.hdr_freeAt, NatMem.read_write]
        rw [ite_eq_right (by rw [hgsl]; omega)]
      refine ⟨Rt.next, Rt.limit, Rt.width_lt, ?_, ?_, ?_, Rt.hdr_whole, Rt.fld_whole,
        Rt.hdr_cap, Rt.fld_cap, ?_⟩
      · intro i hi hodd
        rw [hread'] at hodd ⊢
        exact Rt.hdr_live i hi hodd
      · intro i hi heven
        rw [hread'] at heven ⊢
        exact Rt.hdr_dead i hi heven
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
          -- The freed slot: a dead header on both sides, with the same generation.
          have hmod : (m.freeAt hal).hdr.read (i.toNat * 32 + cls k) = deadHdr (genOf p.raw) := by
            rw [hread i, ite_eq_left hsame]
          have hgl : (Impl.genU p.raw.toUInt64).toNat < 1048576 := by
            rw [hgenU]; exact genOf_lt _
          simp only [Impl.freeAt, hiu]
          split
          · rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by rw [hslotU]; omega),
              ite_eq_left ⟨rfl, by rw [hslotU]; exact hcap⟩]
            refine ⟨deadHdrU_link_even hgl hheadlt', ?_⟩
            rw [hiu] at hmod
            rw [hmod, genH_deadHdr, Impl.genHU_deadLink hgl hheadlt', hgenU]
          · rw [rdW_wrW _ _ Rt.hdr_whole (by rw [hslotU]; omega) (by rw [hslotU]; omega),
              ite_eq_left ⟨rfl, by rw [hslotU]; exact hcap⟩]
            rw [hiu] at hmod
            refine ⟨?_, ?_⟩
            · rw [toNat_deadHdrU hgl]; exact deadHdr_even _
            · rw [hmod, genH_deadHdr, Impl.genHU_deadHdrU hgl, hgenU]
        · rw [ite_eq_right hsame] at heven
          have hmod : (m.freeAt hal).hdr.read (i.toNat * 32 + cls k) =
              m.hdr.read (i.toNat * 32 + cls k) := by rw [hread i, ite_eq_right hsame]
          rw [hmod]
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

import FlatStore.MemPrim.Store

/-!
# The laws

The laws of the slot map, proved about the definitions of `Store.lean` — the ones that run. There
is no model and no refinement: each law is about the memory the machine writes.

Every law is unconditional. Nothing here bounds the number of slots, the size of a pointer or the
value of a field: the memory is unbounded in the logic, and at run time it is an array, which runs
out of memory the way any `Array` does.
-/

namespace FlatStore
namespace MemPrim
open Schema

variable {K : Type} [Schema K]

/-! ## A run of writes

The writes are the memory's own, so these say what a field write reads back and what it leaves
alone.
-/

theorem writeOne_eq (m : Mem) (a : Nat) (v : Nat) (wide : Bool) :
    writeOne m a v wide = if wide then m.write a v else m.writeU64 a v.toUInt64 := by
  unfold writeOne
  split <;> simp

theorem read_writeRange (o : Nat) (w : Nat → Nat) (wide : Bool) (j : Nat) :
    ∀ (cnt : Nat), (∀ i, i < cnt → wide = true ∨ w i < 2 ^ 64) → ∀ (m : Mem),
      (writeRange m o w wide cnt).read j =
        if o ≤ j ∧ j < o + cnt then w (j - o) else m.read j := by
  intro cnt
  induction cnt with
  | zero =>
    intro _ m
    rw [ite_eq_right (by omega)]
    rfl
  | succ n' ih =>
    intro hw m
    -- The last word, then the rest.
    show (writeRange (writeOne m (o + n') (w n') wide) o w wide n').read j = _
    rw [ih (fun i hi => hw i (by omega)) _, writeOne_eq]
    have hself : (if wide then m.write (o + n') (w n')
        else m.writeU64 (o + n') (w n').toUInt64).read (o + n') = w n' := by
      by_cases hd : wide = true
      · rw [ite_eq_left hd, Mem.read_write_self]
      · rw [ite_eq_right (by simpa using hd), Mem.read_writeU64, ite_eq_left rfl, Nat.toUInt64_eq, UInt64.toNat_ofNat']
        rcases hw n' (by omega) with hd' | hlt
        · exact absurd hd' hd
        · exact Nat.mod_eq_of_lt hlt
    have hother : ∀ a, a ≠ o + n' → (if wide then m.write (o + n') (w n')
        else m.writeU64 (o + n') (w n').toUInt64).read a = m.read a := by
      intro a ha
      by_cases hd : wide = true
      · rw [ite_eq_left hd]; exact Mem.read_write_of_ne _ _ ha
      · rw [ite_eq_right (by simpa using hd)]; exact Mem.read_writeU64_of_ne _ _ ha
    by_cases hin : o ≤ j ∧ j < o + n'
    · rw [ite_eq_left hin, ite_eq_left (show o ≤ j ∧ j < o + (n' + 1) from ⟨hin.1, by omega⟩)]
    · rw [ite_eq_right hin]
      by_cases hj : j = o + n'
      · subst hj
        rw [ite_eq_left (show o ≤ o + n' ∧ o + n' < o + (n' + 1) from ⟨by omega, by omega⟩), show o + n' - o = n' from by omega, hself]
      · have hne : ¬ (o ≤ j ∧ j < o + (n' + 1)) := by
          intro ⟨ha, hb⟩
          exact hin ⟨ha, by omega⟩
        rw [ite_eq_right hne, hother j hj]

/-- The one-word fast path writes what the loop writes. -/
theorem writeField_eq (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f) :
    writeField m o f v = writeRange m o (wordsOf f v) (codec f).wide (codec f).words := by
  unfold writeField
  by_cases hw : (codec f).words = 1
  · rw [dite_eq_left hw]
    -- The scalar fast path writes the word the codec gives, which is the `Nat` it stores.
    have hfast : (if _hd : (codec f).wide = false then
          m.writeU64 (o + 0) ((codec f).encW v ⟨0, by omega⟩)
        else writeOne m (o + 0) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide) =
        writeOne m (o + 0) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide := by
      by_cases hd : (codec f).wide = false
      · rw [dite_eq_left hd]
        unfold writeOne
        rw [ite_eq_right (by simpa using hd)]
        congr 1
        apply UInt64.toNat_inj.mp
        rw [(codec f).encW_eq v _ ((codec f).encN_lt hd v _)]
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
        exact (Nat.mod_eq_of_lt ((codec f).encN_lt hd v ⟨0, by omega⟩)).symm
      · rw [dite_eq_right hd]
    rw [hfast]
    -- One word: the loop is that one write.
    have hl : ∀ c : Nat, c = 1 →
        writeRange m o (wordsOf f v) (codec f).wide c =
        writeOne m (o + 0) (wordsOf f v 0) (codec f).wide := by
      intro c hc1
      subst hc1
      rfl
    rw [hl _ hw]
    unfold wordsOf
    rw [dite_eq_left (show 0 < (codec f).words from by omega)]
  · rw [dite_eq_right hw]

/-- Every word of a field reads back what was written. -/
theorem read_writeField_self (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    {j : Nat} (h1 : o ≤ j) (h2 : j < o + (codec f).words) :
    (writeField m o f v).read j = (codec f).encN v ⟨j - o, by omega⟩ := by
  rw [writeField_eq, read_writeRange o _ _ j _ (fun i hi => ?_) m, ite_eq_left ⟨h1, h2⟩]
  · unfold wordsOf
    rw [dite_eq_left (show j - o < (codec f).words by omega)]
  · unfold wordsOf
    rw [dite_eq_left hi]
    by_cases hd : (codec f).wide = true
    · exact Or.inl hd
    · exact Or.inr ((codec f).encN_lt (by simpa using hd) v _)

theorem read_writeField_other (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f) {j : Nat}
    (h : ¬ (o ≤ j ∧ j < o + (codec f).words)) :
    (writeField m o f v).read j = m.read j := by
  rw [writeField_eq, read_writeRange o _ _ j _ (fun i hi => ?_) m, ite_eq_right h]
  unfold wordsOf
  rw [dite_eq_left hi]
  by_cases hd : (codec f).wide = true
  · exact Or.inl hd
  · exact Or.inr ((codec f).encN_lt (by simpa using hd) v _)

/-! ## Which addresses a field touches

A slot's words are `w` addresses apart, and a field's words sit inside one slot, so a word of one
slot is a word of another only if the slots are the same.
-/

theorem slot_eq_of_mem {w s a s' b n : Nat} (ha : a < w) (hbn : b + n ≤ w)
    (h1 : s' * w + b ≤ s * w + a) (h2 : s * w + a < s' * w + b + n) :
    s = s' ∧ b ≤ a ∧ a < b + n := by
  have hs : s = s' := by
    rcases Nat.lt_trichotomy s s' with h | h | h
    · have hle : (s + 1) * w ≤ s' * w := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hle
      omega
    · exact h
    · have hle : (s' + 1) * w ≤ s * w := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hle
      omega
  subst hs
  omega

/-- Word `j` of the slot of `x` lies in the window of `n` words at word `b` of the slot of `p`,
and the two kinds are in one class: then the two pointers are in one slot and the two offsets
meet.

Every frame step that holds a read against a write comes down to this, and they differ only in
which word of `x`'s slot is being read — a data field's `index g + i`, or an own field's
`oindex o` — and in how wide the window is. Stated on the pointers and their kinds, so the step
that matches the two slot widths happens here, once, instead of at each use. -/
theorem slot_eq_of_window {ka kb : K} (hc : cls ka = cls kb) {x : Ptr ka} {p : Ptr kb}
    {j b n : Nat} (hj : j < slotWidth ka) (hbn : b + n ≤ slotWidth kb)
    (h1 : off (slotWidth kb) p.raw b ≤ off (slotWidth ka) x.raw j)
    (h2 : off (slotWidth ka) x.raw j < off (slotWidth kb) p.raw b + n) :
    slotOf x.raw = slotOf p.raw ∧ b ≤ j ∧ j < b + n := by
  have hw : slotWidth ka = slotWidth kb := slotWidth_cls hc
  unfold off at h1 h2
  simp only [slotBase_eq, hw] at h1 h2
  exact slot_eq_of_mem (w := slotWidth kb) (by omega) hbn h1 h2

/-- The same with the whole slot of `p` as the window: a word of `x`'s slot that lands anywhere in
a slot of the same class is in that slot. -/
theorem slot_eq_of_in_slot {ka kb : K} (hc : cls ka = cls kb) {x : Ptr ka} {p : Ptr kb} {j : Nat}
    (hj : j < slotWidth ka)
    (h1 : slotBase (slotWidth kb) p.raw ≤ off (slotWidth ka) x.raw j)
    (h2 : off (slotWidth ka) x.raw j < slotEnd (slotWidth kb) p.raw) :
    slotOf x.raw = slotOf p.raw :=
  (slot_eq_of_window hc hj (b := 0) (n := slotWidth kb) (by omega)
    (by simpa [off] using h1) (by simpa [off, slotEnd] using h2)).1

/-! ## The memories of a store

`Store.tab` and `Store.heapTab` are views of the memories. This section says what each way of
writing the memories does to them. -/

/-- `swapAt` reads the element and writes the new one. -/
theorem swapAt_eq {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) (h : i < n) :
    xs.swapAt i x h = (xs[i], xs.set i x h) := rfl

/-- Two stores with the same memory for every class and for the heap are one. -/
theorem Store.ext_mem {st st' : Store K} (h : ∀ c, st'.hmem c = st.hmem c)
    (f : ∀ c, st'.fmem c = st.fmem c) (hh : st'.heapHdr = st.heapHdr)
    (hm : st'.heapMem = st.heapMem) : st' = st := by
  refine Store.mems_inj (Vector.ext fun i hi => ?_)
  by_cases hc : i < 2 * numCls
  · have hd : i / 2 < numCls := by omega
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have := h ⟨i / 2, hd⟩
      unfold Store.hmem at this
      simpa only [show 2 * (i / 2) = i by omega] using this
    · have := f ⟨i / 2, hd⟩
      unfold Store.fmem at this
      simpa only [show 2 * (i / 2) + 1 = i by omega] using this
  · rcases (show i = 2 * numCls ∨ i = 2 * numCls + 1 by omega) with e | e
    · subst e; exact hh
    · subst e; exact hm

theorem Store.tab_of_mem {st st' : Store K} {c : Fin numCls} (h : st'.hmem c = st.hmem c)
    (f : st'.fmem c = st.fmem c) : st'.tab c = st.tab c := by
  simp only [Store.tab, h, f]

theorem Store.heapTab_of_mem {st st' : Store K} (h : st'.heapHdr = st.heapHdr)
    (f : st'.heapMem = st.heapMem) : st'.heapTab = st.heapTab := by
  simp only [Store.heapTab, h, f]

/-! ### A write to a field memory -/

/-- A write of a field memory that leaves word `0`, where `next` is, alone: it keeps the word and
does not depend on it. -/
def Safe (g : Mem → Mem) : Prop :=
  ∀ m : Mem, (g m).read 0 = m.read 0 ∧ ∀ v, g (m.write 0 v) = (g m).write 0 v

theorem safe_write {a : Nat} (ha : a ≠ 0) (v : Nat) : Safe fun m => m.write a v := fun _ =>
  ⟨Mem.read_write_of_ne _ _ (Ne.symm ha), fun _ => Mem.write_comm _ (Ne.symm ha) _ _⟩

theorem Safe.comp {g h : Mem → Mem} (hg : Safe g) (hh : Safe h) : Safe fun m => h (g m) :=
  fun m => ⟨by rw [(hh _).1, (hg _).1], fun v => by
    dsimp only; rw [(hg m).2, (hh _).2]⟩

theorem safe_id : Safe fun m => m := fun _ => ⟨rfl, fun _ => rfl⟩

theorem hmem_modifyFld (st : Store K) (c c' : Fin numCls) (g : Mem → Mem) :
    (st.modifyFld c g).hmem c' = st.hmem c' := by
  unfold Store.modifyFld Store.hmem
  rw [Vector.getElem_set_ne (fldIx c) (hdrIx c') (by omega),
    Vector.getElem_set_ne (fldIx c) (hdrIx c') (by omega)]

theorem fmem_modifyFld_self (st : Store K) (c : Fin numCls) (g : Mem → Mem) :
    (st.modifyFld c g).fmem c = g (st.fmem c) := by
  unfold Store.modifyFld Store.fmem
  rw [Vector.getElem_set_self]

theorem fmem_modifyFld_other (st : Store K) (c c' : Fin numCls) (hne : c ≠ c') (g : Mem → Mem) :
    (st.modifyFld c g).fmem c' = st.fmem c' := by
  have : c.val ≠ c'.val := fun e => hne (Fin.ext e)
  unfold Store.modifyFld Store.fmem
  rw [Vector.getElem_set_ne (fldIx c) (fldIx c') (by omega),
    Vector.getElem_set_ne (fldIx c) (fldIx c') (by omega)]

theorem heapHdr_modifyFld (st : Store K) (c : Fin numCls) (g : Mem → Mem) :
    (st.modifyFld c g).heapHdr = st.heapHdr := by
  have := c.isLt
  unfold Store.modifyFld Store.heapHdr
  rw [Vector.getElem_set_ne (fldIx c) heapHdrIx (by omega),
    Vector.getElem_set_ne (fldIx c) heapHdrIx (by omega)]

theorem heapMem_modifyFld (st : Store K) (c : Fin numCls) (g : Mem → Mem) :
    (st.modifyFld c g).heapMem = st.heapMem := by
  have := c.isLt
  unfold Store.modifyFld Store.heapMem
  rw [Vector.getElem_set_ne (fldIx c) heapFldIx (by omega),
    Vector.getElem_set_ne (fldIx c) heapFldIx (by omega)]

theorem tab_modifyFld_other (st : Store K) (c c' : Fin numCls) (hne : c ≠ c') (g : Mem → Mem) :
    (st.modifyFld c g).tab c' = st.tab c' :=
  Store.tab_of_mem (hmem_modifyFld st c c' g) (fmem_modifyFld_other st c c' hne g)

theorem heapTab_modifyFld (st : Store K) (c : Fin numCls) (g : Mem → Mem) :
    (st.modifyFld c g).heapTab = st.heapTab :=
  Store.heapTab_of_mem (heapHdr_modifyFld st c g) (heapMem_modifyFld st c g)

/-- A field write changes no header. -/
theorem hdr_modifyFld (st : Store K) (c c' : Fin numCls) (g : Mem → Mem) :
    ((st.modifyFld c g).tab c').hdr = (st.tab c').hdr := by
  simp only [Store.tab, hmem_modifyFld]

theorem freeHead_modifyFld (st : Store K) (c c' : Fin numCls) (g : Mem → Mem) :
    ((st.modifyFld c g).tab c').freeHead = (st.tab c').freeHead := by
  simp only [Store.tab, hmem_modifyFld]

theorem fld_modifyFld_self (st : Store K) (c : Fin numCls) (g : Mem → Mem) :
    ((st.modifyFld c g).tab c).fld = (g (st.fmem c)).write 0 0 := by
  simp only [Store.tab, fmem_modifyFld_self]

/-- A field memory's words after `0` are the view's. -/
theorem read_fld_tab (st : Store K) (c : Fin numCls) {j : Nat} (hj : j ≠ 0) :
    (st.tab c).fld.read j = (st.fmem c).read j :=
  Mem.read_write_of_ne _ _ hj

theorem tab_modifyFld_self (st : Store K) (c : Fin numCls) {g : Mem → Mem} (hg : Safe g) :
    (st.modifyFld c g).tab c =
      ⟨(st.tab c).hdr, g (st.tab c).fld, (st.tab c).next, (st.tab c).freeHead⟩ := by
  simp only [Store.tab, hmem_modifyFld, fmem_modifyFld_self, (hg (st.fmem c)).1,
    (hg (st.fmem c)).2]

/-- Two writes to one field memory are one write. -/
theorem modifyFld_modifyFld_self (st : Store K) (c : Fin numCls) (g g' : Mem → Mem) :
    (st.modifyFld c g).modifyFld c g' = st.modifyFld c (fun m => g' (g m)) := by
  refine Store.ext_mem (fun d => ?_) (fun d => ?_) ?_ ?_
  · simp only [hmem_modifyFld]
  · by_cases e : c = d
    · subst e; simp only [fmem_modifyFld_self]
    · simp only [fmem_modifyFld_other _ _ _ e]
  · simp only [heapHdr_modifyFld]
  · simp only [heapMem_modifyFld]

/-- Writes to two classes' field memories commute. -/
theorem modifyFld_modifyFld_comm (st : Store K) (c c' : Fin numCls) (hne : c ≠ c')
    (g g' : Mem → Mem) :
    (st.modifyFld c g).modifyFld c' g' = (st.modifyFld c' g').modifyFld c g := by
  refine Store.ext_mem (fun d => ?_) (fun d => ?_) ?_ ?_
  · simp only [hmem_modifyFld]
  · by_cases e : c = d
    · subst e
      rw [fmem_modifyFld_self, fmem_modifyFld_other _ _ _ hne.symm, fmem_modifyFld_self,
        fmem_modifyFld_other _ _ _ hne.symm]
    by_cases e' : c' = d
    · subst e'
      rw [fmem_modifyFld_self, fmem_modifyFld_other _ _ _ hne, fmem_modifyFld_other _ _ _ hne,
        fmem_modifyFld_self]
    · simp only [fmem_modifyFld_other _ _ _ e, fmem_modifyFld_other _ _ _ e']
  · simp only [heapHdr_modifyFld]
  · simp only [heapMem_modifyFld]

/-- A write that leaves the field memory as it was changes nothing. -/
theorem modifyFld_id_of (st : Store K) (c : Fin numCls) (g : Mem → Mem)
    (h : g (st.fmem c) = st.fmem c) : st.modifyFld c g = st := by
  refine Store.ext_mem (fun d => hmem_modifyFld _ _ _ _) (fun d => ?_) (heapHdr_modifyFld _ _ _)
    (heapMem_modifyFld _ _ _)
  by_cases e : c = d
  · subst e; rw [fmem_modifyFld_self, h]
  · rw [fmem_modifyFld_other _ _ _ e]

/-! ### The writes of fields are safe away from `0` -/

theorem safe_writeField (o : Nat) {k : K} (f : Field k) (v : Ty f)
    (h : ¬ (o ≤ 0 ∧ 0 < o + (codec f).words)) : Safe fun m => writeField m o f v := by
  intro m
  refine ⟨read_writeField_other m o f v h, fun u => Mem.ext fun j => ?_⟩
  rw [Mem.read_write]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, read_writeField_other _ o f v h, Mem.read_write_self]
  rw [ite_eq_right hj]
  by_cases hin : o ≤ j ∧ j < o + (codec f).words
  · have e : j = o + (j - o) := by omega
    rw [e, read_writeField_self _ o f v (by omega) (by omega),
      read_writeField_self _ o f v (by omega) (by omega)]
  · rw [read_writeField_other _ o f v hin, read_writeField_other _ o f v hin,
      Mem.read_write_of_ne _ _ hj]

/-- A field of a slot after `0` is away from `0`. -/
theorem safe_writeField_slot {k : K} {r : Nat} (hr : slotOf r ≠ 0) (f : Field k) (v : Ty f) :
    Safe fun m => writeField m (slotBase (slotWidth k) r + index f) f v := by
  refine safe_writeField _ f v fun ⟨h1, h2⟩ => ?_
  have hfit := index_fit (K := K) f
  exact field_addr_ne_zero (k := k) hr (show index f < slotWidth k by omega) (by omega)

theorem safe_initFields {k : K} (base : Nat) (init : (f : Field k) → Ty f) :
    ∀ (fs : List (Field k)),
      (∀ f ∈ fs, ¬ (base + index f ≤ 0 ∧ 0 < base + index f + (codec f).words)) →
      Safe fun m => initFields (K := K) m base init fs
  | [], _ => safe_id
  | f :: fs, h =>
    (safe_writeField (base + index f) f (init f) (h f List.mem_cons_self)).comp
      (safe_initFields base init fs fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem safe_initFields_slot {k : K} {s : Nat} (hs : s ≠ 0) (init : (f : Field k) → Ty f)
    (fs : List (Field k)) :
    Safe fun m => initFields (K := K) m (baseOf (slotWidth k) s) init fs := by
  refine safe_initFields _ init fs fun f _ ⟨h1, h2⟩ => ?_
  have hfit := index_fit (K := K) f
  unfold baseOf at h1 h2
  have : 0 < s * slotWidth k := Nat.mul_pos (Nat.pos_of_ne_zero hs) (by omega)
  omega

/-! ## Reading and writing a field

`alive` is one read and one comparison, so a write that leaves the header alone leaves liveness
alone, and a write to one field's words leaves every other field's reads alone.
-/

theorem alive_iff (st : Store K) {k : K} (p : Ptr k) :
    st.alive p = true ↔
      (st.tab (cls k)).hdr.read (slotOf p.raw) = mkHdr (kindIdx k) (genOf p.raw) := by
  rw [Store.alive_def, aliveRaw_eq]
  exact beq_iff_eq

/-- Two live objects of one class at one slot are the same object of the same kind. -/
theorem eq_of_alive_same_slot {st : Store K} {k k' : K} {p : Ptr k} {q : Ptr k'}
    (hc : cls k' = cls k) (hp : st.alive p) (hq : st.alive q)
    (hs : slotOf q.raw = slotOf p.raw) : kindIdx k = kindIdx k' ∧ p.raw = q.raw := by
  have h1 := (alive_iff st p).mp hp
  have h2 := (alive_iff st q).mp hq
  rw [hc, hs, h1] at h2
  obtain ⟨hk, hg⟩ := mkHdr_inj (genOf_le _) (genOf_le _) h2
  exact ⟨hk, raw_eq hs.symm hg⟩

/-- A field write leaves every header alone. -/
theorem hdr_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (c : Fin numCls) :
    ((st.set p f v).tab c).hdr = (st.tab c).hdr := by
  simp only [Store.set_eq]
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  case pos => rw [ite_eq_left hp, hdr_modifyFld]

/-- Writing a field does not change which objects are alive: the header is a memory of its own. -/
theorem alive_set (st : Store K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (st.set p f v).alive q = st.alive q := by
  simp only [Store.alive_def, aliveRaw_eq, hdr_set]

/-- A dead pointer reads the default value. -/
theorem get_dead (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p = false) :
    st.get p f = dflt f := by
  simp only [Store.get_eq]
  rw [ite_eq_right (by simpa using h)]

/-- A write through a dead pointer changes nothing: not the field it names, and not any other
word of the store either. Both paths of `set` answer the store itself when the liveness check
fails, and this is that, as an equality of stores. -/
theorem set_dead (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p = false) : st.set p f v = st := by
  simp only [Store.set_eq]
  rw [ite_eq_right (by simpa using h)]

/-- `getA` reads what `get` reads. -/
theorem getA_eq_get (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = st.get p f :=
  Store.getA_eq_get' st p f h

/-- Writing a field of a live object, then reading it, gives the written value. -/
theorem get_set_self (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) : (st.set p f v).get p f = v := by
  have halive : (st.set p f v).alive p = true := by rw [alive_set st p f v p]; exact h
  simp only [Store.get_eq]
  rw [ite_eq_left halive]
  have hfit := index_fit (K := K) f
  have htab : ((st.set p f v).tab (cls k)).fld =
      writeField (st.tab (cls k)).fld (slotBase (slotWidth k) p.raw + index f) f v := by
    rw [Store.set_eq, ite_eq_left h,
      tab_modifyFld_self st _ (safe_writeField_slot (Store.slot_ne_zero_of_alive h) f v)]
  -- A field's words sit at the field's address and on from it.
  have hoff : ∀ i : Nat, slotBase (slotWidth k) p.raw + (index f + i) =
      slotBase (slotWidth k) p.raw + index f + i := by
    intro i; omega
  have hread : readF ((st.set p f v).tab (cls k)) (slotBase (slotWidth k) p.raw) f =
      (codec f).encN v := by
    funext i
    unfold readF
    rw [htab, hoff i.val]
    rw [read_writeField_self (st.tab (cls k)).fld
      (slotBase (slotWidth k) p.raw + index f) f v (by omega) (by have := i.isLt; omega)]
    congr 1
    apply Fin.ext
    simp
  rw [hread, (codec f).decN_encN]

/-- What a data write leaves alone, as a read of the field memory: every address outside the
field's own words, in any class. The ownership layer frames its own words on this. -/
theorem read_fld_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (c : Fin numCls) (j : Nat)
    (hj : c ≠ cls k ∨ ¬ (off (slotWidth k) p.raw (index f) ≤ j ∧
      j < off (slotWidth k) p.raw (index f) + (codec f).words)) :
    ((st.set p f v).tab c).fld.read j = (st.tab c).fld.read j := by
  rw [Store.set_eq]
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  rw [ite_eq_left hp]
  by_cases hc : c = cls k
  case neg => rw [tab_modifyFld_other st (cls k) c (fun e => hc e.symm)]
  subst hc
  have hjj : ¬ (off (slotWidth k) p.raw (index f) ≤ j ∧
      j < off (slotWidth k) p.raw (index f) + (codec f).words) :=
    hj.resolve_left (fun h => h rfl)
  by_cases h0 : j = 0
  · subst h0
    simp only [Store.tab, Mem.read_write_self]
  rw [read_fld_tab _ _ h0, read_fld_tab _ _ h0, fmem_modifyFld_self,
    read_writeField_other _ (slotBase (slotWidth k) p.raw + index f) f v hjj]

/-- Writing one location leaves every other location unchanged.

A location is a kind, a pointer and a field index, as `Schema.loc` says. The two accesses touch
one address only if they are in one class at one slot, and then both objects are live at that
slot, so they are the same object of the same kind and the fields differ — and the words of two
fields of a kind do not overlap.
-/
theorem get_set_other (st : Store K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) :
    (st.set p f v).get q g = st.get q g := by
  have hq : (st.set p f v).alive q = st.alive q := alive_set st p f v q
  simp only [Store.get_eq]
  rw [hq]
  by_cases hqa : st.alive q = true
  case neg => rw [ite_eq_right hqa, ite_eq_right hqa]
  case pos =>
  rw [ite_eq_left hqa, ite_eq_left hqa]
  -- The words the read touches are the same words.
  have hreadeq : readF ((st.set p f v).tab (cls k')) (slotBase (slotWidth k') q.raw) g =
      readF (st.tab (cls k')) (slotBase (slotWidth k') q.raw) g := by
    by_cases hp : st.alive p = true
    case neg => rw [set_dead st p f v (by simpa using hp)]
    case pos =>
    by_cases hc : cls k' = cls k
    case neg =>
      have hst : (st.set p f v).tab (cls k') = st.tab (cls k') := by
        rw [Store.set_eq, ite_eq_left hp]
        exact tab_modifyFld_other st (cls k) (cls k') (fun e => hc e.symm) _
      rw [hst]
    case pos =>
    have htab : ((st.set p f v).tab (cls k')).fld =
        writeField (st.tab (cls k)).fld
          (slotBase (slotWidth k) p.raw + index f) f v := by
      rw [Store.set_eq, ite_eq_left hp, hc,
        tab_modifyFld_self st _ (safe_writeField_slot (Store.slot_ne_zero_of_alive hp) f v)]
    have hfld : (st.tab (cls k')).fld = (st.tab (cls k)).fld := by rw [hc]
    funext i
    unfold readF
    rw [htab, hfld]
    rw [read_writeField_other (st.tab (cls k)).fld
      (slotBase (slotWidth k) p.raw + index f) f v ?_]
    intro ⟨h1, h2⟩
    -- The two addresses are in one slot's window, so the slots and the offsets meet.
    have hfitg := index_fit (K := K) g
    have hi := i.isLt
    obtain ⟨hs, hb1, hb2⟩ :=
      slot_eq_of_window (x := q) (p := p) hc (by omega) (index_fit (K := K) f) h1 h2
    -- One slot, both live: one object, one kind, so the fields differ.
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot hc hp hqa hs
    have hkk : k = k' := kindIdx_inj hk
    subst hkk
    have hfg : f ≠ g := by
      intro e
      exact hne (by unfold loc; rw [hraw, e])
    rcases index_disj (K := K) hfg with h | h <;> omega

  rw [hreadeq]

omit [Schema K] in
/-- A live pointer is not the default pointer `⟨0⟩`: a live slot's generation is at least one,
which `Wf` below keeps. -/
theorem raw_ne_zero_of_gen {k : K} (p : Ptr k) (hg : 1 ≤ genOf p.raw) : p.raw ≠ 0 := by
  intro e
  rw [e] at hg
  simp only [genOf_eq] at hg
  omega

/-! ## What a store keeps true

The free list lives in the headers of the slots that are on it, so what a store keeps true has to
say what that list is. It is said with an existential: there is a list of slots that the headers
thread, and every slot on it is dead, below `next`, and able to take another generation.

Slot `0` is retired, so it is never on the list and the head of a list is never `0`: a head of `0`
is the empty list and nothing else, with no offset to undo.

Nothing here bounds the number of slots, the size of a pointer or a field's value.
-/

/-- The free list the headers thread, from a head of `s` (or `0` for the empty list). -/
inductive FreeList (hdr : Mem) : Nat → List Nat → Prop
  | nil : FreeList hdr 0 []
  | cons {s : Nat} {rest : List Nat} (hs : s ≠ 0) :
      FreeList hdr (linkOf (hdr.read s)) rest → FreeList hdr s (s :: rest)

/-- Writing a header that is not on the free list leaves the list as it was. -/
theorem FreeList.write_other {hdr : Mem} {hd : Nat} {l : List Nat} (h : FreeList hdr hd l)
    (i v : Nat) (hi : i ∉ l) : FreeList (hdr.write i v) hd l := by
  induction h with
  | nil => exact .nil
  | @cons s rest hs hch ih =>
    refine .cons hs ?_
    rw [Mem.read_write_of_ne _ v (fun e => hi (by rw [e]; exact List.mem_cons_self))]
    exact ih (fun hm => hi (List.mem_cons_of_mem _ hm))

/-- A list is threaded by any memory that agrees with this one at the slots on it. This is
`write_other` for a whole run of writes: what a run has to leave alone is the headers of the slots
on the list, and nothing else. -/
theorem FreeList.of_read_eq {hdr hdr' : Mem} {hd : Nat} {l : List Nat} (h : FreeList hdr hd l)
    (he : ∀ s ∈ l, hdr'.read s = hdr.read s) : FreeList hdr' hd l := by
  induction h with
  | nil => exact .nil
  | @cons s rest hs _ ih =>
    refine .cons hs ?_
    rw [he s List.mem_cons_self]
    exact ih (fun t ht => he t (List.mem_cons_of_mem _ ht))

/-- An empty list has a zero head, and a zero head an empty list. -/
theorem FreeList.head_zero_iff {hdr : Mem} {hd : Nat} {l : List Nat} (h : FreeList hdr hd l) :
    hd = 0 ↔ l = [] := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons hs _ => exact ⟨fun e => absurd e hs, fun e => by simp at e⟩

/-- What a non-empty free list says about its head. -/
theorem FreeList.head_eq {hdr : Mem} {hd s : Nat} {rest : List Nat}
    (h : FreeList hdr hd (s :: rest)) :
    hd = s ∧ s ≠ 0 ∧ FreeList hdr (linkOf (hdr.read s)) rest := by
  cases h with
  | cons hs hch => exact ⟨rfl, hs, hch⟩

/-- What one class's table keeps true. -/
structure TabWf (t : Table) : Prop where
  /-- The headers thread a list of dead slots below `next`, each able to take another generation,
  and no slot is on it twice. -/
  free : ∃ l, FreeList t.hdr t.freeHead l ∧ l.Nodup ∧
    ∀ s ∈ l, s < t.next ∧ hdrAlive (t.hdr.read s) = false ∧ genOfH (t.hdr.read s) < maxGen
  /-- A slot never used holds a zero header. -/
  above : ∀ s, t.next ≤ s → t.hdr.read s = 0
  /-- A live slot's generation is at least one, so no live pointer is `0`. -/
  live_gen : ∀ s, hdrAlive (t.hdr.read s) = true → 1 ≤ genOfH (t.hdr.read s)
  /-- Slot `0` is retired: the header `freeAt` writes to retire a slot, so slot `0` is dead at its
  last generation. It is therefore never alive and never on the free list, which is what makes `0`
  name no usable slot — and it is an ordinary retired slot, not a case of its own. -/
  zero : t.hdr.read 0 = deadHdr 0 maxGen

/-- What a store keeps true: every one of its tables is well formed. There is nothing to say
about how many tables there are — the type fixes that. -/
structure Wf (st : Store K) : Prop where
  tabs : ∀ c, TabWf (st.tab c)

theorem tabWf_empty : TabWf Table.empty := by
  have hhdr : Table.empty.hdr = Mem.empty.write 0 (deadHdr 0 maxGen) := rfl
  have hnext : Table.empty.next = 1 := rfl
  have hfree : Table.empty.freeHead = 0 := rfl
  have h0 : Table.empty.hdr.read 0 = deadHdr 0 maxGen := by
    rw [hhdr]; exact Mem.read_write_self _ _ _
  have hz : ∀ s, s ≠ 0 → Table.empty.hdr.read s = 0 := by
    intro s hs
    rw [hhdr, Mem.read_write_of_ne _ _ hs]
    exact Mem.read_empty s
  have hdead : ∀ s, hdrAlive (Table.empty.hdr.read s) = false := by
    intro s
    by_cases hs : s = 0
    · rw [hs, h0]
      exact deadHdr_not_alive 0 (Nat.le_refl _)
    · rw [hz s hs]
      exact zero_not_alive
  refine ⟨⟨[], ?_, List.nodup_nil, by simp⟩, ?_, ?_, h0⟩
  · rw [hfree]; exact .nil
  · intro s hs
    rw [hnext] at hs
    exact hz s (by omega)
  · intro s h
    rw [hdead s] at h
    exact absurd h (by simp)

theorem hmem_empty (c : Fin numCls) :
    (Store.empty (K := K)).hmem c = Mem.empty.write 0 (deadHdr 0 maxGen) := by
  have := c.isLt
  unfold Store.hmem Store.empty
  dsimp only
  rw [Vector.getElem_ofFn]
  dsimp only
  rw [ite_eq_left (show 2 * c.val < 2 * numCls by omega),
    ite_eq_left (show 2 * c.val % 2 = 0 by omega)]

theorem fmem_empty (c : Fin numCls) : (Store.empty (K := K)).fmem c = Mem.empty.write 0 1 := by
  have := c.isLt
  unfold Store.fmem Store.empty
  dsimp only
  rw [Vector.getElem_ofFn]
  dsimp only
  rw [ite_eq_left (show 2 * c.val + 1 < 2 * numCls by omega),
    ite_eq_right (show ¬ (2 * c.val + 1) % 2 = 0 by omega)]

theorem heapHdr_empty : (Store.empty (K := K)).heapHdr = Mem.empty.write 0 1 := by
  unfold Store.heapHdr Store.empty
  dsimp only
  rw [Vector.getElem_ofFn]
  dsimp only
  rw [ite_eq_right (show ¬ 2 * numCls < 2 * numCls by omega), ite_eq_left rfl]

theorem heapMem_empty : (Store.empty (K := K)).heapMem = Mem.empty := by
  unfold Store.heapMem Store.empty
  dsimp only
  rw [Vector.getElem_ofFn]
  dsimp only
  rw [ite_eq_right (show ¬ 2 * numCls + 1 < 2 * numCls by omega),
    ite_eq_right (show ¬ 2 * numCls + 1 = 2 * numCls by omega)]

/-- Writing `0` to the one word of an otherwise empty memory leaves the empty memory. -/
private theorem write_zero_of_empty (v : Nat) : (Mem.empty.write 0 v).write 0 0 = Mem.empty := by
  rw [Mem.write_write_self]
  exact Mem.write_eq_self _ (Mem.read_empty 0)

/-- Every class of the empty store has the empty table. -/
theorem tab_empty (c : Fin numCls) : (Store.empty (K := K)).tab c = Table.empty := by
  simp only [Store.tab, Table.empty, hmem_empty, fmem_empty, Mem.write_write_self,
    Mem.read_write_self, linkOf_deadHdr (l := 0) (Nat.le_refl maxGen),
    Mem.write_eq_self _ (Mem.read_empty 0)]

/-- The empty store's heap has no block and no free list. -/
theorem heapTab_empty : (Store.empty (K := K)).heapTab = Table.heapEmpty := by
  simp only [Store.heapTab, Table.heapEmpty, heapHdr_empty, heapMem_empty, write_zero_of_empty,
    Mem.read_write_self]

theorem wf_empty : Wf (Store.empty (K := K)) := by
  refine ⟨fun c => ?_⟩
  rw [tab_empty c]
  exact tabWf_empty

/-- Nothing is alive in the empty store. -/
theorem alive_empty {k : K} (x : Ptr k) : (Store.empty (K := K)).alive x = false := by
  rw [← Bool.not_eq_true]
  intro ha
  rw [alive_iff, tab_empty (cls k)] at ha
  have hhdr : Table.empty.hdr = Mem.empty.write 0 (deadHdr 0 maxGen) := rfl
  by_cases hs : slotOf x.raw = 0
  · rw [hs, hhdr, Mem.read_write_self] at ha
    exact mkHdr_ne_deadHdr (kindIdx k) 0 (genOf_le _) (Nat.le_refl _) ha.symm
  · rw [hhdr, Mem.read_write_of_ne _ _ hs, Mem.read_empty] at ha
    exact absurd ha.symm (by unfold mkHdr; omega)

/-- Slot `0` is dead, because it is retired. -/
theorem zero_dead {t : Table} (h : TabWf t) : hdrAlive (t.hdr.read 0) = false := by
  rw [h.zero]
  exact deadHdr_not_alive 0 (Nat.le_refl _)

/-- A table has slot `0` in it, so `next` is at least one. The retired header is not zero, and
`above` would make slot `0` read zero if `next` were. -/
theorem next_pos {t : Table} (h : TabWf t) : 1 ≤ t.next := by
  rcases Nat.eq_zero_or_pos t.next with hz | hp
  · have hr := h.above 0 (by omega)
    rw [h.zero] at hr
    unfold deadHdr maxGen at hr
    omega
  · exact hp

/-- A live slot is never slot `0`: slot `0` is retired. This is what makes `0` not the number of
any slot a pointer or a link can name. -/
theorem slot_pos {t : Table} (h : TabWf t) {kd r : Nat} (ha : aliveRaw t kd r = true) :
    1 ≤ slotOf r := by
  rcases Nat.eq_zero_or_pos (slotOf r) with hz | hp
  · rw [aliveRaw_eq, beq_iff_eq, hz, h.zero] at ha
    exact absurd ha.symm (mkHdr_ne_deadHdr kd 0 (genOf_le r) (Nat.le_refl _))
  · exact hp

/-- A live slot is a slot in use: a slot never used holds a zero header, which is not alive. -/
theorem slot_lt_next {t : Table} (h : TabWf t) {kd r : Nat} (ha : aliveRaw t kd r = true) :
    slotOf r < t.next := by
  rcases Nat.lt_or_ge (slotOf r) t.next with hlt | hge
  · exact hlt
  · rw [aliveRaw_eq, beq_iff_eq, h.above _ hge] at ha
    exact absurd ha.symm (by simp [mkHdr])

/-! ## Freeing -/

theorem tabWf_freeAt {t : Table} (h : TabWf t) {kd r : Nat} (ha : aliveRaw t kd r = true) :
    TabWf (freeAt t r) := by
  have hgen := genOf_le r
  have hslot : slotOf r < t.next := slot_lt_next h ha
  -- The freed slot is not slot `0`, which is retired, so retiring or linking it leaves slot `0`.
  have hz : (0 : Nat) ≠ slotOf r := by have := slot_pos h ha; omega
  have hodd : hdrAlive (t.hdr.read (slotOf r)) = true := by
    rw [aliveRaw_eq, beq_iff_eq] at ha
    rw [ha]
    exact mkHdr_alive _ (genOf_le _)
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  -- The freed slot is on no free list: every slot on one is dead.
  have hnotmem : slotOf r ∉ l := by
    intro hm
    have hd := (hmem _ hm).2.1
    rw [hodd] at hd
    exact absurd hd (by simp)
  by_cases hret : genOf r < maxGen
  case pos =>
    -- The slot goes on the front of the list.
    have hf : freeAt t r =
        ⟨t.hdr.write (slotOf r) (deadHdr t.freeHead (genOf r)), t.fld, t.next, slotOf r⟩ := by
      unfold freeAt
      cases t
      dsimp only
      rw [ite_eq_left hret]
    rw [hf]
    refine ⟨⟨slotOf r :: l, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only
      refine .cons (by omega) ?_
      rw [Mem.read_write_self, linkOf_deadHdr hgen]
      exact hl.write_other _ _ hnotmem
    · exact List.nodup_cons.mpr ⟨hnotmem, hnd⟩
    · intro s hs
      dsimp only
      rcases List.mem_cons.mp hs with hs' | hs'
      · subst hs'
        rw [Mem.read_write_self]
        exact ⟨hslot, deadHdr_not_alive _ (genOf_le _), by rw [genOfH_deadHdr hgen]; omega⟩
      · have hne : s ≠ slotOf r := fun e => hnotmem (by rw [← e]; exact hs')
        rw [Mem.read_write_of_ne _ _ hne]
        exact hmem s hs'
    · intro s hsn
      dsimp only at hsn ⊢
      have hne : s ≠ slotOf r := by omega
      rw [Mem.read_write_of_ne _ _ hne]
      exact h.above s hsn
    · intro s hs
      dsimp only at hs ⊢
      by_cases hsame : s = slotOf r
      · rw [hsame, Mem.read_write_self, deadHdr_not_alive _ (genOf_le _)] at hs
        exact absurd hs (by simp)
      · rw [Mem.read_write_of_ne _ _ hsame] at hs ⊢
        exact h.live_gen s hs
    · dsimp only
      rw [Mem.read_write_of_ne _ _ hz]
      exact h.zero
  case neg =>
    -- The slot is retired: the list does not change.
    have hf : freeAt t r =
        ⟨t.hdr.write (slotOf r) (deadHdr 0 (genOf r)), t.fld, t.next, t.freeHead⟩ := by
      unfold freeAt
      cases t
      dsimp only
      rw [ite_eq_right hret]
    rw [hf]
    refine ⟨⟨l, ?_, hnd, ?_⟩, ?_, ?_, ?_⟩
    · exact hl.write_other _ _ hnotmem
    · intro s hs
      dsimp only
      have hne : s ≠ slotOf r := fun e => hnotmem (by rw [← e]; exact hs)
      rw [Mem.read_write_of_ne _ _ hne]
      exact hmem s hs
    · intro s hsn
      dsimp only at hsn ⊢
      have hne : s ≠ slotOf r := by omega
      rw [Mem.read_write_of_ne _ _ hne]
      exact h.above s hsn
    · intro s hs
      dsimp only at hs ⊢
      by_cases hsame : s = slotOf r
      · rw [hsame, Mem.read_write_self, deadHdr_not_alive _ (genOf_le _)] at hs
        exact absurd hs (by simp)
      · rw [Mem.read_write_of_ne _ _ hsame] at hs ⊢
        exact h.live_gen s hs
    · dsimp only
      rw [Mem.read_write_of_ne _ _ hz]
      exact h.zero

/-- After a single table update, only the updated table needs a new invariant proof. -/
theorem wf_modifyFld {st : Store K} (h : Wf st) (c : Fin numCls) {g : Mem → Mem} (hg : Safe g) :
    Wf (st.modifyFld c g) := by
  refine ⟨fun d => ?_⟩
  by_cases hd : c = d
  · subst d
    rw [tab_modifyFld_self _ _ hg]
    obtain ⟨l, hl, hnd, hmem⟩ := (h.tabs c).free
    exact ⟨⟨l, hl, hnd, hmem⟩, (h.tabs c).above, (h.tabs c).live_gen, (h.tabs c).zero⟩
  · rw [tab_modifyFld_other st c d hd]
    exact h.tabs d

theorem free_of_not_alive (st : Store K) {k : K} (p : Ptr k) (h : ¬ st.alive p = true) :
    st.free p = st := by
  unfold Store.free; rw [dite_eq_right h]

theorem hmem_free_self (st : Store K) {k : K} (p : Ptr k) (h : st.alive p) :
    (st.free p).hmem (cls k) = freeM (st.hmem (cls k)) p.raw := by
  unfold Store.free
  rw [dite_eq_left h]
  unfold Store.modifyHdr Store.hmem
  dsimp only
  rw [Vector.getElem_set_self]

theorem hmem_free_other (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) (hc : cls k ≠ c) :
    (st.free p).hmem c = st.hmem c := by
  have : (cls k).val ≠ c.val := fun e => hc (Fin.ext e)
  unfold Store.free
  split
  · unfold Store.modifyHdr Store.hmem
    dsimp only
    rw [Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega)]
  · rfl

/-- `free` writes a header memory and nothing else. -/
theorem fmem_free (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) :
    (st.free p).fmem c = st.fmem c := by
  unfold Store.free
  split
  · unfold Store.modifyHdr Store.fmem
    dsimp only
    rw [Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega)]
  · rfl

theorem heapHdr_free (st : Store K) {k : K} (p : Ptr k) : (st.free p).heapHdr = st.heapHdr := by
  have := (cls k).isLt
  unfold Store.free
  split
  · unfold Store.modifyHdr Store.heapHdr
    dsimp only
    rw [Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega)]
  · rfl

theorem heapMem_free (st : Store K) {k : K} (p : Ptr k) : (st.free p).heapMem = st.heapMem := by
  have := (cls k).isLt
  unfold Store.free
  split
  · unfold Store.modifyHdr Store.heapMem
    dsimp only
    rw [Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega)]
  · rfl

theorem tab_free_other (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) (hc : cls k ≠ c) :
    (st.free p).tab c = st.tab c :=
  Store.tab_of_mem (hmem_free_other st p c hc) (fmem_free st p c)

/-- On the view, `free` of a live object is `freeAt` on its class's table. -/
theorem tab_free_self (st : Store K) {k : K} (p : Ptr k) (h : st.alive p) :
    (st.free p).tab (cls k) = freeAt (st.tab (cls k)) p.raw := by
  have hs : (0 : Nat) ≠ slotOf p.raw := Ne.symm (Store.slot_ne_zero_of_alive h)
  unfold Store.tab freeAt
  rw [hmem_free_self st p h, fmem_free]
  dsimp only
  unfold freeM
  split
  · rw [Table.mk.injEq]
    refine ⟨?_, rfl, rfl, ?_⟩
    · rw [Mem.write_write_self, Mem.write_comm _ (Ne.symm hs)]
    · rw [Mem.read_write_self, linkOf_deadHdr (Nat.le_refl _)]
  · rw [Table.mk.injEq]
    refine ⟨Mem.write_comm _ (Ne.symm hs) _ _, rfl, rfl, ?_⟩
    rw [Mem.read_write_of_ne _ _ hs]

theorem wf_free {st : Store K} (h : Wf st) {k : K} (p : Ptr k) : Wf (st.free p) := by
  by_cases hp : st.alive p = true
  case neg => rw [free_of_not_alive st p hp]; exact h
  refine ⟨fun d => ?_⟩
  by_cases hd : cls k = d
  · subst d
    rw [tab_free_self st p hp]
    exact tabWf_freeAt (h.tabs (cls k)) (by rwa [Store.alive_def] at hp)
  · rw [tab_free_other st p d hd]
    exact h.tabs d

/-- Liveness and reads only look at the class's table, so an untouched table says nothing
changed, and a pointer dead on both sides reads the default on both sides. -/
theorem same_of_tab_eq {st st' : Store K} {k' : K} (q : Ptr k')
    (ht : st'.tab (cls k') = st.tab (cls k')) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by simp only [Store.alive_def]; rw [ht], fun g => ?_⟩
  simp only [Store.get_eq, Store.alive_def, ht]

theorem same_of_dead {st st' : Store K} {k' : K} (q : Ptr k')
    (h1 : st'.alive q = false) (h2 : st.alive q = false) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by rw [h1, h2], fun g => ?_⟩
  simp only [Store.get_eq]
  rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]

/-- `free` writes no field word. -/
theorem fld_free (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) :
    ((st.free p).tab c).fld = (st.tab c).fld := by
  simp only [Store.tab, fmem_free]

private theorem hdr_free (st : Store K) {k : K} (p : Ptr k) (hp : st.alive p) :
    ((st.free p).tab (cls k)).hdr = (st.tab (cls k)).hdr.write (slotOf p.raw)
      (deadHdr (if genOf p.raw < maxGen then (st.tab (cls k)).freeHead else 0) (genOf p.raw)) := by
  rw [tab_free_self st p hp]
  cases st.tab (cls k)
  simp only [freeAt]
  split <;> rfl

private theorem changed_free (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) (s : Nat)
    (h : ((st.free p).tab c).hdr.read s ≠ (st.tab c).hdr.read s) :
    st.alive p ∧ c = cls k ∧ s = slotOf p.raw := by
  by_cases hp : st.alive p
  · by_cases hc : c = cls k
    · refine ⟨hp, hc, Decidable.byContradiction fun hs => h ?_⟩
      rw [hc, hdr_free st p hp, Mem.read_write_of_ne _ _ hs]
    · rw [tab_free_other st p c (Ne.symm hc)] at h
      exact absurd rfl h
  · rw [free_of_not_alive st p hp] at h
    exact absurd rfl h

/-- A free changes one header at most: the one of the freed object's slot. -/
theorem hdr_free_read (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) (s : Nat)
    (h : ((st.free p).tab c).hdr.read s ≠ (st.tab c).hdr.read s) :
    c = cls k ∧ s = slotOf p.raw :=
  (changed_free st p c s h).2

/-- After `free`, the pointer is dead and every other object is as it was. -/
theorem free_dead {st : Store K} {k : K} (p : Ptr k) :
    (st.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (st.free p).alive q = st.alive q ∧
        ∀ g : Field k', (st.free p).get q g = st.get q g := by
  have hdead : ∀ {k' : K} (q : Ptr k'), st.alive p → cls k' = cls k →
      slotOf q.raw = slotOf p.raw → (st.free p).alive q = false := by
    intro k' q hp hc hs
    rw [← Bool.not_eq_true, alive_iff, hc, hs, hdr_free st p hp, Mem.read_write_self]
    exact Ne.symm (mkHdr_ne_deadHdr _ _ (genOf_le _) (genOf_le _))
  constructor
  · by_cases hp : st.alive p
    · exact hdead p hp rfl rfl
    · rw [free_of_not_alive st p hp, ← Bool.not_eq_true]
      exact hp
  intro k' q hne
  by_cases he : ((st.free p).tab (cls k')).hdr.read (slotOf q.raw) =
      (st.tab (cls k')).hdr.read (slotOf q.raw)
  · refine ⟨by simp only [Store.alive_def, aliveRaw_eq, he], fun g => ?_⟩
    simp only [Store.get_eq, Store.alive_def, aliveRaw_eq, he]
    unfold readF
    rw [fld_free]
  obtain ⟨hp, hc, hs⟩ := changed_free st p _ _ he
  refine same_of_dead q (hdead q hp hc hs) ?_
  rw [← Bool.not_eq_true]
  intro hq
  obtain ⟨hk, hr⟩ := eq_of_alive_same_slot hc hp hq hs
  exact hne.elim (· hk.symm) (· hr.symm)

/-! ## Allocating

`claim` takes the first slot on the free list, or the next never-used one. Either way the slot it
takes was dead, and the generation it gives is one more than the one the slot's header holds, so
the pointer it returns was dead before and is alive after.
-/

/-- The slot `claim` takes. The free list's head is the slot itself, so there is nothing to
subtract. -/
@[inline] def claimSlot (t : Table) : Nat :=
  if t.freeHead == 0 then t.next else t.freeHead

/-- The generation `claim` gives it. -/
@[inline] def claimGen (t : Table) : Nat := genOfH (t.hdr.read (claimSlot t)) + 1

/-- What `claim` is, in the pieces above. The never-used path takes the generation `1` without
reading the slot's header, so what makes it the generation the header asks for is that the header
is zero: `TabWf.above` says it is, and that is the hypothesis here. -/
theorem claim_eq {t : Table} (h : TabWf t) (kd : Nat) :
    claim t kd = (mkRaw (claimSlot t) (claimGen t), claimSlot t,
      ⟨t.hdr.write (claimSlot t) (mkHdr kd (claimGen t)), t.fld,
        if t.freeHead == 0 then t.next + 1 else t.next,
        if t.freeHead == 0 then 0 else linkOf (t.hdr.read (claimSlot t))⟩) := by
  have hz : t.hdr.read t.next = 0 := h.above t.next (Nat.le_refl _)
  cases t with
  | mk hdr fld next head =>
    by_cases hh : (head == 0) = true
    · have hs : claimSlot ⟨hdr, fld, next, head⟩ = next := by
        unfold claimSlot; exact ite_eq_left hh
      have hg : claimGen ⟨hdr, fld, next, head⟩ = 1 := by
        unfold claimGen; rw [hs]; dsimp only; rw [hz, genOfH_zero]
      rw [hs, hg]
      simp only [claim, hh, ite_true]
    · simp only [claim, claimSlot, claimGen, hh, Bool.false_eq_true, ite_false]

/-- The slot `claim` takes was dead and can take one more generation, and it is in use after. -/
theorem claim_slot_dead {t : Table} (h : TabWf t) :
    hdrAlive (t.hdr.read (claimSlot t)) = false ∧ genOfH (t.hdr.read (claimSlot t)) < maxGen ∧
      claimSlot t < (if t.freeHead == 0 then t.next + 1 else t.next) := by
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  unfold claimSlot
  by_cases hh : (t.freeHead == 0) = true
  · -- The next never-used slot: its header is zero.
    rw [ite_eq_left hh, ite_eq_left hh, h.above _ (Nat.le_refl _)]
    exact ⟨zero_not_alive, by rw [genOfH_zero]; unfold maxGen; omega, by omega⟩
  · -- The first slot on the free list.
    rw [ite_eq_right hh, ite_eq_right hh]
    have hne : t.freeHead ≠ 0 := by simpa using hh
    have hl' : l ≠ [] := fun e => hne ((hl.head_zero_iff).mpr e)
    obtain ⟨s, rest, hc⟩ := List.exists_cons_of_ne_nil hl'
    -- The head of the list is the head of the chain minus one.
    rw [hc] at hl
    have hs : t.freeHead = s := (FreeList.head_eq hl).1
    have hmem' := hmem s (by rw [hc]; exact List.mem_cons_self)
    rw [hs]
    exact ⟨hmem'.2.1, hmem'.2.2, hmem'.1⟩

/-- The address `claim` hands out with the slot is the address of the pointer's slot. -/
theorem baseOf_claimSlot {t : Table} (h : TabWf t) (w : Nat) :
    baseOf w (claimSlot t) = slotBase w (mkRaw (claimSlot t) (claimGen t)) := by
  obtain ⟨-, hgen, -⟩ := claim_slot_dead h
  rw [slotBase_eq, slotOf_mkRaw _ (by unfold claimGen; omega)]
  rfl

/-- Claiming a slot keeps the invariant: the slot leaves the free list, or `next` moves past it,
and the header it gets is a live one with a generation the slot has not had. -/
theorem tabWf_claim {t : Table} (h : TabWf t) (kd : Nat) : TabWf (claim t kd).2.2 := by
  obtain ⟨hdead, hgen, hlt⟩ := claim_slot_dead h
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  have hgle : claimGen t ≤ maxGen := by unfold claimGen; omega
  -- The slot claimed is never slot `0`: the free list skips it, and `next` is past it.
  have hz : (0 : Nat) ≠ claimSlot t := by
    unfold claimSlot
    by_cases hh : (t.freeHead == 0) = true
    · rw [ite_eq_left hh]; have := next_pos h; omega
    · rw [ite_eq_right hh]; have : t.freeHead ≠ 0 := by simpa using hh
      omega
  rw [claim_eq h kd]
  by_cases hh : (t.freeHead == 0) = true
  · -- The never-used slot: the list does not change, and `next` moves past the slot.
    have hslot : claimSlot t = t.next := by unfold claimSlot; rw [ite_eq_left hh]
    -- A zero head means the list was empty, and it stays empty.
    have hnil : l = [] := (hl.head_zero_iff).mp (by simpa using hh)
    refine ⟨⟨[], ?_, List.nodup_nil, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only
      rw [ite_eq_left hh]
      exact .nil
    · intro s hs
      exact absurd hs (by simp)
    · intro s hsn
      dsimp only at hsn ⊢
      rw [ite_eq_left hh] at hsn
      have hne : s ≠ claimSlot t := by rw [hslot]; omega
      rw [Mem.read_write_of_ne _ _ hne]
      exact h.above s (by omega)
    · intro s hs
      dsimp only at hs ⊢
      by_cases hsame : s = claimSlot t
      · rw [hsame, Mem.read_write_self, genOfH_mkHdr hgle]
        unfold claimGen
        omega
      · rw [Mem.read_write_of_ne _ _ hsame] at hs ⊢
        exact h.live_gen s hs
    · dsimp only
      rw [Mem.read_write_of_ne _ _ hz]
      exact h.zero
  · -- The first slot on the list: the list loses its head.
    have hne : t.freeHead ≠ 0 := by simpa using hh
    have hl' : l ≠ [] := fun e => hne ((hl.head_zero_iff).mpr e)
    obtain ⟨sh, rest, hc⟩ := List.exists_cons_of_ne_nil hl'
    rw [hc] at hl
    have hs : t.freeHead = sh := (FreeList.head_eq hl).1
    have hslot : claimSlot t = sh := by
      unfold claimSlot
      rw [ite_eq_right hh, hs]
    have hltn : claimSlot t < t.next := by rw [ite_eq_right hh] at hlt; exact hlt
    have hrest : FreeList t.hdr (linkOf (t.hdr.read sh)) rest := (FreeList.head_eq hl).2.2
    have hndrest : sh ∉ rest ∧ rest.Nodup := by
      rw [hc] at hnd
      exact List.nodup_cons.mp hnd
    refine ⟨⟨rest, ?_, hndrest.2, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only
      rw [ite_eq_right hh, hslot]
      refine hrest.write_other _ _ hndrest.1
    · intro s hsm
      dsimp only
      rw [ite_eq_right hh]
      have hne' : s ≠ claimSlot t := by
        rw [hslot]
        intro e
        exact hndrest.1 (by rw [← e]; exact hsm)
      rw [Mem.read_write_of_ne _ _ hne']
      exact hmem s (by rw [hc]; exact List.mem_cons_of_mem _ hsm)
    · intro s hsn
      dsimp only at hsn ⊢
      rw [ite_eq_right hh] at hsn
      have hne' : s ≠ claimSlot t := by omega
      rw [Mem.read_write_of_ne _ _ hne']
      exact h.above s hsn
    · intro s hsm
      dsimp only at hsm ⊢
      by_cases hsame : s = claimSlot t
      · rw [hsame, Mem.read_write_self, genOfH_mkHdr hgle]
        unfold claimGen
        omega
      · rw [Mem.read_write_of_ne _ _ hsame] at hsm ⊢
        exact h.live_gen s hsm
    · dsimp only
      rw [Mem.read_write_of_ne _ _ hz]
      exact h.zero

/-! ### `alloc`, as a claim and a run of field writes

What an allocation does to the memories, and that on the view it is `claim` and the writes on the
table of its class.
-/

/-- The table `alloc` leaves for the class it allocated in. -/
def allocTab (t : Table) (k : K) (init : (f : Field k) → Ty f) : Table :=
  match claim t (kindIdx k) with
  | (_, s, ⟨hdr, fld, next, head⟩) =>
    ⟨hdr, initFields (K := K) fld (baseOf (slotWidth k) s) init (fields k), next, head⟩

/-- The table `allocW` leaves for the class it allocated in: `allocTab` with the run of writes
written out rather than read off the field list. -/
def allocTabW (t : Table) (k : K) (wr : Mem → Nat → Mem) : Table :=
  match claim t (kindIdx k) with
  | (_, s, ⟨hdr, fld, next, head⟩) => ⟨hdr, wr fld (baseOf (slotWidth k) s), next, head⟩

/-! #### What `allocW` does to the memories -/

theorem fst_allocW_raw (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).1 = ⟨(claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).1⟩ := by
  unfold Store.allocW
  dsimp only
  rw [claimK_eq]
  rfl

/-- The memories `allocW` leaves. -/
private theorem allocW_mems (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.mems =
      (((st.mems.set (2 * (cls k).val) Mem.empty (hdrIx _)).set (2 * (cls k).val + 1) Mem.empty
        (fldIx _)).set (2 * (cls k).val)
          (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.2.1 (hdrIx _)).set
        (2 * (cls k).val + 1)
          (wr (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.2.2
            (baseOf (slotWidth k)
              (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.1)) (fldIx _) := by
  unfold Store.allocW
  dsimp only
  rw [claimK_eq]
  rfl

/-- The handle an allocation hands out does not depend on the writes it is given. -/
theorem fst_allocW_congr (st : Store K) (k : K) (wr wr' : Mem → Nat → Mem) :
    (st.allocW k wr).1 = (st.allocW k wr').1 := by
  rw [fst_allocW_raw, fst_allocW_raw]

theorem hmem_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) (c : Fin numCls) :
    (st.allocW k wr).2.hmem c =
      if cls k = c then (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.2.1
      else st.hmem c := by
  have hm := allocW_mems st k wr
  unfold Store.hmem at hm ⊢
  rw [hm]
  split
  · rename_i e; subst e
    rw [Vector.getElem_set_ne (fldIx _) (hdrIx _) (by omega), Vector.getElem_set_self]
  · rename_i e
    have : (cls k).val ≠ c.val := fun h => e (Fin.ext h)
    rw [Vector.getElem_set_ne (fldIx _) (hdrIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega),
      Vector.getElem_set_ne (fldIx _) (hdrIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega)]

theorem fmem_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) (c : Fin numCls) :
    (st.allocW k wr).2.fmem c =
      if cls k = c then
        wr (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.2.2
          (baseOf (slotWidth k) (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.1)
      else st.fmem c := by
  have hm := allocW_mems st k wr
  unfold Store.fmem at hm ⊢
  rw [hm]
  split
  · rename_i e; subst e
    rw [Vector.getElem_set_self]
  · rename_i e
    have : (cls k).val ≠ c.val := fun h => e (Fin.ext h)
    rw [Vector.getElem_set_ne (fldIx _) (fldIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega),
      Vector.getElem_set_ne (fldIx _) (fldIx c) (by omega),
      Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega)]

theorem heapHdr_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.heapHdr = st.heapHdr := by
  have := (cls k).isLt
  have hm := allocW_mems st k wr
  unfold Store.heapHdr
  rw [hm, Vector.getElem_set_ne (fldIx _) heapHdrIx (by omega),
    Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega),
    Vector.getElem_set_ne (fldIx _) heapHdrIx (by omega),
    Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega)]

theorem heapMem_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.heapMem = st.heapMem := by
  have := (cls k).isLt
  have hm := allocW_mems st k wr
  unfold Store.heapMem
  rw [hm, Vector.getElem_set_ne (fldIx _) heapFldIx (by omega),
    Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega),
    Vector.getElem_set_ne (fldIx _) heapFldIx (by omega),
    Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega)]

theorem tab_allocW_other (st : Store K) (k : K) (wr : Mem → Nat → Mem) (c : Fin numCls)
    (hc : cls k ≠ c) : (st.allocW k wr).2.tab c = st.tab c :=
  Store.tab_of_mem (by rw [hmem_allocW, ite_eq_right hc]) (by rw [fmem_allocW, ite_eq_right hc])

/-! #### `claimM` is `claim` on the view -/

/-- What `claimM` leaves, seen through the view, is what `claim` leaves. -/
theorem claimM_eq (st : Store K) (c : Fin numCls) (hn : (st.tab c).next ≠ 0) (kd : Nat) :
    claim (st.tab c) kd =
      ((claimM (st.hmem c) (st.fmem c) kd).1, (claimM (st.hmem c) (st.fmem c) kd).2.1,
        ⟨(claimM (st.hmem c) (st.fmem c) kd).2.2.1.write 0 (deadHdr 0 maxGen),
          (claimM (st.hmem c) (st.fmem c) kd).2.2.2.write 0 0,
          (claimM (st.hmem c) (st.fmem c) kd).2.2.2.read 0,
          linkOf ((claimM (st.hmem c) (st.fmem c) kd).2.2.1.read 0)⟩) := by
  change (st.fmem c).read 0 ≠ 0 at hn
  unfold claim claimM Store.tab
  dsimp only
  by_cases hh : (linkOf ((st.hmem c).read 0) == 0) = true
  · have hh0 := beq_iff_eq.mp hh
    rw [ite_eq_left hh, ite_eq_left hh, ite_eq_right hn]
    have h0 : (0 : Nat) ≠ (st.fmem c).read 0 := Ne.symm hn
    dsimp only
    rw [Mem.read_write_of_ne _ _ h0, hh0, Mem.write_write_self, Mem.read_write_self,
      Mem.write_comm _ h0]
  · have h0 : (0 : Nat) ≠ linkOf ((st.hmem c).read 0) := fun e => hh (by rw [← e]; rfl)
    rw [ite_eq_right hh, ite_eq_right hh]
    dsimp only
    rw [Mem.read_write_of_ne _ _ (Ne.symm h0), Mem.read_write_of_ne _ _ h0, Mem.read_write_self,
      linkOf_deadHdr (Nat.le_refl _)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [Table.mk.injEq]
    refine ⟨Mem.ext fun j => ?_, rfl, rfl, rfl⟩
    by_cases h1 : j = 0
    · subst h1
      rw [Mem.read_write_of_ne _ _ h0, Mem.read_write_self, Mem.read_write_self]
    by_cases h2 : j = linkOf ((st.hmem c).read 0)
    · subst h2
      rw [Mem.read_write_self, Mem.read_write_of_ne _ _ h1, Mem.read_write_self]
    · rw [Mem.read_write_of_ne _ _ h2, Mem.read_write_of_ne _ _ h1, Mem.read_write_of_ne _ _ h1,
        Mem.read_write_of_ne _ _ h2, Mem.read_write_of_ne _ _ h1]

theorem fst_allocW {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem) :
    ((st.allocW k wr).1).raw = (claim (st.tab (cls k)) (kindIdx k)).1 := by
  have hn : (st.tab (cls k)).next ≠ 0 := by
    have := next_pos (hw.tabs (cls k)); omega
  rw [fst_allocW_raw, claimM_eq st _ hn]

/-- `allocW` on the view: the claim, and the writes on the table the claim left. -/
theorem tab_allocW {st : Store K} (hw : Wf st) (k : K) {wr : Mem → Nat → Mem}
    (hwr : Safe fun m => wr m (baseOf (slotWidth k) (claimSlot (st.tab (cls k)))))
    (c : Fin numCls) :
    (st.allocW k wr).2.tab c =
      if c = cls k then allocTabW (st.tab (cls k)) k wr else st.tab c := by
  by_cases e : c = cls k
  case neg => rw [ite_eq_right e, tab_allocW_other st k wr c (Ne.symm e)]
  subst e
  have hn : (st.tab (cls k)).next ≠ 0 := by
    have := next_pos (hw.tabs (cls k)); omega
  have hs : (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.1
      = claimSlot (st.tab (cls k)) := by
    have := congrArg (fun q => q.2.1) (claimM_eq st _ hn (kindIdx k))
    rw [claim_eq (hw.tabs (cls k))] at this
    exact this.symm
  rw [ite_eq_left rfl]
  unfold allocTabW
  rw [claimM_eq st _ hn]
  dsimp only
  unfold Store.tab
  rw [hmem_allocW, fmem_allocW, ite_eq_left rfl, ite_eq_left rfl, hs,
    (hwr _).1, ← (hwr _).2]

/-! #### The batch loop -/

/-- The batch loop is the sequence of `allocW`s, on the two memories of one class. -/
private theorem allocSeqW_mems (k : K) (wr : Nat → Mem → Nat → Mem) :
    ∀ (m i : Nat) (st : Store K) (out : Array (Ptr k)),
      let q := (allocLoopW k wr m i (st.hmem (cls k)) (st.dead0 (cls k)) (st.fmem (cls k)) out).val
      let r := st.allocSeqW k wr m i out
      r.1 = q.2.2 ∧ r.2.hmem (cls k) = q.1 ∧ r.2.fmem (cls k) = q.2.1 ∧
        (∀ c, cls k ≠ c → r.2.hmem c = st.hmem c ∧ r.2.fmem c = st.fmem c) ∧
        r.2.heapHdr = st.heapHdr ∧ r.2.heapMem = st.heapMem
  | 0, _, _, _ => ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  | m + 1, i, st, out => by
    have ih := allocSeqW_mems k wr m (i + 1) (st.allocW k (wr i)).2
      (out.push (st.allocW k (wr i)).1)
    -- The loop's arguments after one step are those of the store after one `allocW`.
    have step : ∀ (h1 h2 : Mem) (f1 f2 : Mem) (d1 : hdrAlive (h1.read 0) = false)
        (d2 : hdrAlive (h2.read 0) = false) (o1 o2 : Array (Ptr k)), h1 = h2 → f1 = f2 → o1 = o2 →
        allocLoopW k wr m (i + 1) h1 d1 f1 o1 = allocLoopW k wr m (i + 1) h2 d2 f2 o2 := by
      intro h1 h2 f1 f2 d1 d2 o1 o2 e1 e2 e3; subst e1 e2 e3; rfl
    have e := allocLoopW_succ k wr m i (st.hmem (cls k)) (st.dead0 (cls k)) (st.fmem (cls k)) out
    rw [step _ ((st.allocW k (wr i)).2.hmem (cls k)) _ ((st.allocW k (wr i)).2.fmem (cls k)) _
      ((st.allocW k (wr i)).2.dead0 (cls k)) _ (out.push (st.allocW k (wr i)).1)
      (by rw [hmem_allocW, ite_eq_left rfl]) (by rw [fmem_allocW, ite_eq_left rfl])
      (by rw [fst_allocW_raw])] at e
    dsimp only
    rw [e]
    dsimp only at ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [heapHdr_allocW, heapMem_allocW] at *
    refine ⟨h1, h2, h3, fun c hc => ?_, h5, h6⟩
    have := h4 c hc
    rw [hmem_allocW, fmem_allocW, ite_eq_right hc, ite_eq_right hc] at this
    exact this

theorem allocBatchW_eq (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem) (m : Nat)
    (out : Array (Ptr k)) : st.allocBatchW k wr m out = st.allocSeqW k wr m 0 out := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := allocSeqW_mems k wr m 0 st out
  have key : (st.allocBatchW k wr m out).1
        = (allocLoopW k wr m 0 (st.hmem (cls k)) (st.dead0 (cls k)) (st.fmem (cls k)) out).val.2.2 ∧
      (st.allocBatchW k wr m out).2.mems =
        (((st.mems.set (2 * (cls k).val) Mem.empty (hdrIx _)).set (2 * (cls k).val + 1) Mem.empty
          (fldIx _)).set (2 * (cls k).val)
            (allocLoopW k wr m 0 (st.hmem (cls k)) (st.dead0 (cls k)) (st.fmem (cls k)) out).val.1 (hdrIx _)).set
          (2 * (cls k).val + 1)
            (allocLoopW k wr m 0 (st.hmem (cls k)) (st.dead0 (cls k)) (st.fmem (cls k)) out).val.2.1 (fldIx _) := by
    exact ⟨rfl, rfl⟩
  obtain ⟨k1, k2⟩ := key
  refine Prod.ext (k1.trans h1.symm) (Store.ext_mem (fun c => ?_) (fun c => ?_) ?_ ?_)
  · unfold Store.hmem at h2 h4 ⊢
    rw [k2]
    by_cases hc : cls k = c
    · subst hc
      rw [Vector.getElem_set_ne (fldIx _) (hdrIx _) (by omega), Vector.getElem_set_self]
      exact h2.symm
    · have : (cls k).val ≠ c.val := fun h => hc (Fin.ext h)
      rw [Vector.getElem_set_ne (fldIx _) (hdrIx c) (by omega),
        Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega),
        Vector.getElem_set_ne (fldIx _) (hdrIx c) (by omega),
        Vector.getElem_set_ne (hdrIx _) (hdrIx c) (by omega)]
      exact ((h4 c hc).1).symm
  · unfold Store.fmem at h3 h4 ⊢
    rw [k2]
    by_cases hc : cls k = c
    · subst hc
      rw [Vector.getElem_set_self]
      exact h3.symm
    · have : (cls k).val ≠ c.val := fun h => hc (Fin.ext h)
      rw [Vector.getElem_set_ne (fldIx _) (fldIx c) (by omega),
        Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega),
        Vector.getElem_set_ne (fldIx _) (fldIx c) (by omega),
        Vector.getElem_set_ne (hdrIx _) (fldIx c) (by omega)]
      exact ((h4 c hc).2).symm
  · have := (cls k).isLt
    rw [h5]
    unfold Store.heapHdr
    rw [k2, Vector.getElem_set_ne (fldIx _) heapHdrIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega),
      Vector.getElem_set_ne (fldIx _) heapHdrIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapHdrIx (by omega)]
  · have := (cls k).isLt
    rw [h6]
    unfold Store.heapMem
    rw [k2, Vector.getElem_set_ne (fldIx _) heapFldIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega),
      Vector.getElem_set_ne (fldIx _) heapFldIx (by omega),
      Vector.getElem_set_ne (hdrIx _) heapFldIx (by omega)]

/-- More writes at the end of an allocation's run of writes are those writes on the memory the
allocation left: the address the run is handed is the address of the new object's slot, which is
`baseOf_claimSlot`. This is what lets words of a new object be written in the one pass that writes
its fields rather than by taking its memory out again. -/
theorem allocW_then (st : Store K) (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    (g : Nat → Mem → Mem) :
    st.allocW k (fun m base => g base (wr m base)) =
      ((st.allocW k wr).1,
        (st.allocW k wr).2.modifyFld (cls k)
          (g (slotBase (slotWidth k) (st.allocW k wr).1.raw))) := by
  have hn : (st.tab (cls k)).next ≠ 0 := by
    have := next_pos (hw.tabs (cls k)); omega
  have hs : (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.1
      = claimSlot (st.tab (cls k)) := by
    have := congrArg (fun q => q.2.1) (claimM_eq st _ hn (kindIdx k))
    rw [claim_eq (hw.tabs (cls k))] at this
    exact this.symm
  have hr : (st.allocW k wr).1.raw = mkRaw (claimSlot (st.tab (cls k)))
      (claimGen (st.tab (cls k))) := by
    rw [fst_allocW hw, claim_eq (hw.tabs (cls k))]
  have hb : slotBase (slotWidth k) (st.allocW k wr).1.raw
      = baseOf (slotWidth k) (claimSlot (st.tab (cls k))) := by
    rw [hr, baseOf_claimSlot (hw.tabs (cls k))]
  refine Prod.ext (by rw [fst_allocW_raw, fst_allocW_raw]) ?_
  refine Store.ext_mem (fun c => ?_) (fun c => ?_) ?_ ?_
  · rw [hmem_modifyFld, hmem_allocW, hmem_allocW]
  · by_cases hc : cls k = c
    · subst hc
      rw [fmem_modifyFld_self, fmem_allocW, fmem_allocW, ite_eq_left rfl, ite_eq_left rfl, hs, hb]
    · rw [fmem_modifyFld_other _ _ _ hc, fmem_allocW, fmem_allocW, ite_eq_right hc,
        ite_eq_right hc]
  · rw [heapHdr_modifyFld, heapHdr_allocW, heapHdr_allocW]
  · rw [heapMem_modifyFld, heapMem_allocW, heapMem_allocW]

/-- One more write at the end of an allocation's run of writes is that write on the memory the
allocation left. -/
theorem allocW_post (st : Store K) (hw : Wf st) (k : K) (wr : Mem → Nat → Mem) (j v : Nat) :
    st.allocW k (fun m base => (wr m base).write (base + j) v) =
      ((st.allocW k wr).1,
        (st.allocW k wr).2.modifyFld (cls k) fun m =>
          m.write (slotBase (slotWidth k) (st.allocW k wr).1.raw + j) v) :=
  allocW_then st hw k wr fun base m => m.write (base + j) v

theorem fst_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    ((st.alloc k init).1).raw = (claim (st.tab (cls k)) (kindIdx k)).1 :=
  fst_allocW hw k _

theorem tab_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (c : Fin numCls) :
    (st.alloc k init).2.tab c =
      if c = cls k then allocTab (st.tab (cls k)) k init else st.tab c := by
  have hs : claimSlot (st.tab (cls k)) ≠ 0 := by
    have h := hw.tabs (cls k)
    have := next_pos h
    unfold claimSlot
    split
    · omega
    · rename_i hh; simpa using hh
  unfold Store.alloc
  rw [tab_allocW hw k (safe_initFields_slot hs init _)]
  rfl

/-- What a table keeps true depends on its header, `next` and free-list head, not on its fields. -/
theorem tabWf_of_hdr {t t' : Table} (h : TabWf t) (hh : t'.hdr = t.hdr) (hn : t'.next = t.next)
    (hf : t'.freeHead = t.freeHead) : TabWf t' := by
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  refine ⟨⟨l, ?_, hnd, ?_⟩, ?_, ?_, ?_⟩
  · rw [hh, hf]; exact hl
  · intro s hs; rw [hh, hn]; exact hmem s hs
  · intro s hs; rw [hh]; rw [hn] at hs; exact h.above s hs
  · intro s hs; rw [hh] at hs ⊢; exact h.live_gen s hs
  · rw [hh]; exact h.zero

/-- A run of field writes leaves the header, `next` and the free list alone, so it keeps the
invariant. -/
theorem tabWf_fld {t : Table} (h : TabWf t) (fld : Mem) :
    TabWf ⟨t.hdr, fld, t.next, t.freeHead⟩ := by
  exact tabWf_of_hdr h rfl rfl rfl

theorem tabWf_allocTab {t : Table} (h : TabWf t) (k : K) (init : (f : Field k) → Ty f) :
    TabWf (allocTab t k init) := by
  have hcl := tabWf_claim h (kindIdx k)
  unfold allocTab
  rw [claim_eq h (kindIdx k)] at hcl ⊢
  exact tabWf_fld hcl _

theorem wf_alloc {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    Wf (st.alloc k init).2 := by
  refine ⟨fun c => ?_⟩
  rw [tab_alloc h k init c]
  by_cases e : c = cls k
  · rw [ite_eq_left e]
    exact tabWf_allocTab (h.tabs (cls k)) k init
  · rw [ite_eq_right e]
    exact h.tabs c

/-- A run of writes that writes a new object's fields keeps the invariant: it is `alloc`. -/
theorem wf_allocW {st : Store K} (h : Wf st) (k : K) (wr : Mem → Nat → Mem)
    (hwr : WritesFields k wr) : Wf (st.allocW k wr).2 := by
  obtain ⟨init, hi⟩ := hwr
  rw [Store.allocW_eq st k init wr hi]
  exact wf_alloc h k init

theorem wf_allocSeqW (k : K) (wr : Nat → Mem → Nat → Mem) (hwr : ∀ i, WritesFields k (wr i)) :
    ∀ (m i : Nat) (st : Store K) (out : Array (Ptr k)), Wf st → Wf (st.allocSeqW k wr m i out).2
  | 0, _, _, _, h => h
  | m + 1, i, st, out, h => by
    rw [Store.allocSeqW]
    exact wf_allocSeqW k wr hwr m (i + 1) _ _ (wf_allocW h k (wr i) (hwr i))

/-! ### What a run of field writes reads back -/

/-- Two fields of a kind write different words of a slot. -/
theorem window_disj {w r : Nat} {k : K} {f g : Field k} (hfg : f ≠ g) :
    off w r (index f) + (codec f).words ≤ off w r (index g) ∨
      off w r (index g) + (codec g).words ≤ off w r (index f) := by
  have h1 := index_fit (K := K) f
  have h2 := index_fit (K := K) g
  unfold off
  rcases index_disj (K := K) hfg with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A run of field writes leaves alone every address outside the fields it writes. -/
theorem read_initFields_other (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (j : Nat)
    (hj : ∀ f ∈ fs, ¬ (off w r (index f) ≤ j ∧ j < off w r (index f) + (codec f).words))
    (m : Mem) :
    (initFields (K := K) m (slotBase w r) init fs).read j = m.read j := by
  induction fs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    show (initFields (K := K) (writeField m (off w r (index g)) g (init g))
      (slotBase w r) init gs).read j = _
    rw [ih (fun f hf => hj f (List.mem_cons_of_mem _ hf))]
    rw [read_writeField_other m (off w r (index g)) g (init g) (hj g List.mem_cons_self)]

/-- A run of field writes reads back what it wrote, for every field in the list. -/
theorem read_initFields (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) {f : Field k}
    (hf : f ∈ fs) (i : Fin (codec f).words) (m : Mem) :
    (initFields (K := K) m (slotBase w r) init fs).read (off w r (index f + i.val)) =
      (codec f).encN (init f) i := by
  have hoff : ∀ (h : Field k) (j : Nat), off w r (index h + j) = off w r (index h) + j := by
    intro h j; unfold off; omega
  induction fs generalizing m with
  | nil => exact absurd hf (by simp)
  | cons g gs ih =>
    show (initFields (K := K) (writeField m (off w r (index g)) g (init g))
      (slotBase w r) init gs).read _ = _
    by_cases hin : f ∈ gs
    · exact ih hin _
    · -- The last write of this field: the rest of the run writes other fields only.
      have he : f = g := by
        rcases List.mem_cons.mp hf with he | hm
        · exact he
        · exact absurd hm hin
      subst he
      rw [read_initFields_other w r init gs _ (fun f' hf' => ?_) _, hoff f i.val]
      rw [read_writeField_self m (off w r (index f)) f (init f)
        (by omega) (by have := i.isLt; omega)]
      · congr 1
        apply Fin.ext
        simp
      · -- Another field of the kind: its words are not this field's words.
        have hne : f' ≠ f := fun e => hin (by rw [← e]; exact hf')
        have hd := window_disj (w := w) (r := r) hne
        rw [hoff f i.val]
        have := i.isLt
        omega

/-! ### `alloc_fresh` -/

private theorem hdr_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    ((st.alloc k init).2.tab (cls k)).hdr =
      (st.tab (cls k)).hdr.write (claimSlot (st.tab (cls k)))
        (mkHdr (kindIdx k) (claimGen (st.tab (cls k)))) := by
  rw [tab_alloc hw, ite_eq_left rfl]
  unfold allocTab
  rw [claim_eq (hw.tabs (cls k))]

private theorem fld_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    ((st.alloc k init).2.tab (cls k)).fld =
      initFields (K := K) (st.tab (cls k)).fld
        (slotBase (slotWidth k) (st.alloc k init).1.raw) init (fields k) := by
  rw [tab_alloc hw, ite_eq_left rfl, fst_alloc hw]
  unfold allocTab
  rw [claim_eq (hw.tabs (cls k))]
  dsimp only
  rw [baseOf_claimSlot (hw.tabs (cls k))]

/-- `alloc` writes only inside the slot it claimed. -/
theorem read_fld_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (c : Fin numCls) (j : Nat)
    (hj : c ≠ cls k ∨ ¬ (slotBase (slotWidth k) ((st.alloc k init).1).raw ≤ j ∧
      j < slotEnd (slotWidth k) ((st.alloc k init).1).raw)) :
    (((st.alloc k init).2).tab c).fld.read j = (st.tab c).fld.read j := by
  by_cases hc : c = cls k
  · subst c
    rw [fld_alloc hw k init]
    apply read_initFields_other (slotWidth k) (st.alloc k init).1.raw
    intro f _ hf
    apply hj.resolve_left (fun h => h rfl)
    have hfit := index_fit (K := K) f
    unfold off at hf
    unfold slotEnd
    omega
  · rw [tab_alloc hw, ite_eq_right hc]

/-- `alloc` returns a pointer that was dead and is now alive with the given fields, and leaves
every other object as it was. -/
theorem alloc_fresh {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.alive (st.alloc k init).1 ∧ st.alive (st.alloc k init).1 = false ∧
    (∀ f, (st.alloc k init).2.get (st.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (st.alloc k init).1.raw) →
      (st.alloc k init).2.alive q = st.alive q ∧
        ∀ g : Field k', (st.alloc k init).2.get q g = st.get q g := by
  have hT := h.tabs (cls k)
  obtain ⟨hdead, hgen, -⟩ := claim_slot_dead hT
  -- The pointer, its slot and its generation.
  have hgle : claimGen (st.tab (cls k)) ≤ maxGen := by unfold claimGen; omega
  have hraw : ((st.alloc k init).1).raw = mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k))) := by
    rw [fst_alloc h k init, claim_eq hT (kindIdx k)]
  have hslot : slotOf ((st.alloc k init).1).raw = claimSlot (st.tab (cls k)) := by
    rw [hraw, slotOf_mkRaw _ hgle]
  have hgenp : genOf ((st.alloc k init).1).raw = claimGen (st.tab (cls k)) := by
    rw [hraw, genOf_mkRaw _ hgle]
  -- Alive after, dead before.
  have halive : (st.alloc k init).2.alive (st.alloc k init).1 = true := by
    rw [alive_iff, hdr_alloc h k init, hslot, hgenp, Mem.read_write_self]
  have hbefore : st.alive (st.alloc k init).1 = false := by
    rw [← Bool.not_eq_true]
    intro ha
    rw [alive_iff, hslot, hgenp] at ha
    rw [ha, mkHdr_alive _ hgle] at hdead
    exact absurd hdead (by simp)
  refine ⟨halive, hbefore, fun f => ?_, fun {k'} q hne => ?_⟩
  · -- The fields read what `init` says.
    simp only [Store.get_eq]
    rw [ite_eq_left halive]
    have hread : readF ((st.alloc k init).2.tab (cls k)) (slotBase (slotWidth k) ((st.alloc k init).1).raw) f = (codec f).encN (init f) := by
      funext i
      unfold readF
      rw [fld_alloc h k init]
      exact read_initFields _ _ init (fields k) (mem_fields f) i _
    rw [hread, (codec f).decN_encN]
  by_cases hc : cls k' = cls k
  case neg => exact same_of_tab_eq q (by rw [tab_alloc h, ite_eq_right hc])
  by_cases hs : slotOf q.raw = claimSlot (st.tab (cls k))
  · -- Only the new pointer can be alive at the claimed slot.
    refine same_of_dead q ?_ ?_
    · rw [← Bool.not_eq_true]
      intro ha
      obtain ⟨hk, hr⟩ := eq_of_alive_same_slot hc halive ha (hs.trans hslot.symm)
      exact hne.elim (· hk.symm) (· hr.symm)
    · rw [← Bool.not_eq_true, alive_iff, hc, hs]
      intro ha
      rw [ha, mkHdr_alive _ (genOf_le _)] at hdead
      contradiction
  have hq : (st.alloc k init).2.alive q = st.alive q := by
    simp only [Store.alive_def, aliveRaw_eq, hc, hdr_alloc h k init, Mem.read_write_of_ne _ _ hs]
  refine ⟨hq, fun g => ?_⟩
  simp only [Store.get_eq, hq]
  have hreadeq : readF ((st.alloc k init).2.tab (cls k')) (slotBase (slotWidth k') q.raw) g =
      readF (st.tab (cls k')) (slotBase (slotWidth k') q.raw) g := by
    funext i
    apply read_fld_alloc h k init
    refine Or.inr fun ⟨h1, h2⟩ => hs ?_
    have hfit := index_fit (K := K) g
    have hi := i.isLt
    exact (slot_eq_of_in_slot (x := q) (p := (st.alloc k init).1) hc
      (by omega) h1 h2).trans hslot
  rw [hreadeq]

/-- `alloc` leaves every other object's liveness alone. Stated without a field, so that it holds
of a kind that has none. -/
theorem alive_alloc_other {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw) :
    ((st.alloc k init).2).alive q = st.alive q :=
  ((alloc_fresh hw k init).2.2.2 q hne).1

/-- `free` leaves every other object's liveness alone. -/
theorem alive_free_other {st : Store K} {k : K} (p : Ptr k)
    {k' : K} (q : Ptr k') (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.free p).alive q = st.alive q := ((free_dead p).2 q hne).1

/-! ### Moving a field write across an allocation -/

private theorem read_writeField (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f) (j : Nat) :
    (writeField m o f v).read j =
      if h : o ≤ j ∧ j < o + (codec f).words then (codec f).encN v ⟨j - o, by omega⟩
      else m.read j := by
  split
  · rename_i h; exact read_writeField_self m o f v h.1 h.2
  · rename_i h; exact read_writeField_other m o f v h

/-- Initializing a different slot leaves a field write free to move across the initializer. -/
private theorem initFields_writeField {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (init : (g : Field k') → Ty g) (s : Nat) (hc : cls k = cls k')
    (hs : slotOf p.raw ≠ s) (fs : List (Field k')) (m : Mem) :
    initFields (K := K) (writeField m (off (slotWidth k) p.raw (index f)) f v)
      (baseOf (slotWidth k') s) init fs =
    writeField (initFields (K := K) m (baseOf (slotWidth k') s) init fs)
      (off (slotWidth k) p.raw (index f)) f v := by
  induction fs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [initFields, ← ih]
    congr 1
    apply Mem.ext
    intro j
    simp only [read_writeField]
    split <;> split <;> try rfl
    -- A word touched by both fields would put the pointers in the same slot.
    rename_i hg hf
    have hw := slotWidth_cls hc
    have fit := index_fit (K := K) f
    unfold off slotBase at hf
    unfold baseOf at hg
    rw [hw] at hf fit
    exact absurd (slot_eq_of_mem (s := slotOf p.raw) (s' := s)
      (a := j - slotOf p.raw * slotWidth k') (by omega)
      (index_fit (K := K) g) (by omega) (by omega)).1 hs

/-- A later write to the same field replaces the earlier one, also for multiword fields. -/
theorem set_set_self (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v w : Ty f) :
    (st.set p f v).set p f w = st.set p f w := by
  rw [Store.set_eq, alive_set]
  by_cases hp : st.alive p = true
  · simp only [Store.set_eq, hp, ite_true]
    rw [modifyFld_modifyFld_self]
    refine Store.modifyFld_congr st _ ?_
    apply Mem.ext
    intro j
    simp only [read_writeField]
    split <;> rfl
  · simp only [Store.set_eq, ite_eq_right hp]

/-- A claim reads word `0` of the field memory and writes it, so it goes past a write that keeps
away from that word. -/
theorem claimM_safe (hdr fld : Mem) (kd : Nat) {g : Mem → Mem} (hg : Safe g) :
    claimM hdr (g fld) kd =
      ((claimM hdr fld kd).1, (claimM hdr fld kd).2.1, (claimM hdr fld kd).2.2.1,
        g (claimM hdr fld kd).2.2.2) := by
  unfold claimM
  dsimp only
  split
  · simp only [(hg fld).1, (hg fld).2]
  · rfl

/-- An allocation and a write of a field memory commute, when the write keeps away from word `0`
and commutes with the writes of the new object. -/
theorem allocW_modifyFld (st : Store K) (c : Fin numCls) (k' : K) (wr : Mem → Nat → Mem)
    {g : Mem → Mem} (hg : Safe g)
    (h : c = cls k' → ∀ m : Mem,
      wr (g m) (baseOf (slotWidth k') (claimM (st.hmem c) (st.fmem c) (kindIdx k')).2.1)
        = g (wr m (baseOf (slotWidth k') (claimM (st.hmem c) (st.fmem c) (kindIdx k')).2.1))) :
    (st.modifyFld c g).allocW k' wr
      = ((st.allocW k' wr).1, (st.allocW k' wr).2.modifyFld c g) := by
  have hcl : cls k' = c →
      claimM ((st.modifyFld c g).hmem (cls k')) ((st.modifyFld c g).fmem (cls k')) (kindIdx k')
      = ((claimM (st.hmem c) (st.fmem c) (kindIdx k')).1,
          (claimM (st.hmem c) (st.fmem c) (kindIdx k')).2.1,
          (claimM (st.hmem c) (st.fmem c) (kindIdx k')).2.2.1,
          g (claimM (st.hmem c) (st.fmem c) (kindIdx k')).2.2.2) := by
    intro e; subst e
    rw [hmem_modifyFld, fmem_modifyFld_self, claimM_safe _ _ _ hg]
  have hne : cls k' ≠ c →
      claimM ((st.modifyFld c g).hmem (cls k')) ((st.modifyFld c g).fmem (cls k')) (kindIdx k')
      = claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k') := by
    intro e
    rw [hmem_modifyFld, fmem_modifyFld_other _ _ _ (Ne.symm e)]
  refine Prod.ext ?_ (Store.ext_mem (fun d => ?_) (fun d => ?_) ?_ ?_)
  · dsimp only
    rw [fst_allocW_raw, fst_allocW_raw]
    by_cases e : cls k' = c
    · subst e
      simp only [hmem_modifyFld, fmem_modifyFld_self, claimM_safe _ _ _ hg]
    · simp only [hmem_modifyFld, fmem_modifyFld_other _ _ _ (Ne.symm e)]
  · dsimp only
    rw [hmem_modifyFld, hmem_allocW, hmem_allocW]
    by_cases e : cls k' = c
    · subst e
      simp only [hmem_modifyFld, fmem_modifyFld_self, claimM_safe _ _ _ hg]
    · simp only [hmem_modifyFld, fmem_modifyFld_other _ _ _ (Ne.symm e)]
  · dsimp only
    by_cases ed : cls k' = d
    · subst ed
      rw [fmem_allocW, ite_eq_left rfl]
      by_cases e : cls k' = c
      · subst e
        rw [hcl rfl, fmem_modifyFld_self, fmem_allocW, ite_eq_left rfl]
        exact h rfl _
      · rw [hne e, fmem_modifyFld_other _ _ _ (Ne.symm e), fmem_allocW, ite_eq_left rfl]
    · rw [fmem_allocW, ite_eq_right ed]
      by_cases ec : c = d
      · subst ec
        rw [fmem_modifyFld_self, fmem_modifyFld_self, fmem_allocW, ite_eq_right ed]
      · rw [fmem_modifyFld_other _ _ _ ec, fmem_modifyFld_other _ _ _ ec, fmem_allocW,
          ite_eq_right ed]
  · dsimp only
    rw [heapHdr_modifyFld, heapHdr_allocW, heapHdr_allocW, heapHdr_modifyFld]
  · dsimp only
    rw [heapMem_modifyFld, heapMem_allocW, heapMem_allocW, heapMem_modifyFld]

/-- The slot a claim takes in the class of a live object is not that object's. -/
theorem claimM_slot_ne {st : Store K} (hw : Wf st) {k k' : K} (p : Ptr k) (hp : st.alive p)
    (hc : cls k = cls k') :
    slotOf p.raw ≠ (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1 ∧
      (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1 ≠ 0 := by
  have ht := hw.tabs (cls k')
  have hn : (st.tab (cls k')).next ≠ 0 := by have := next_pos ht; omega
  have hs : (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1
      = claimSlot (st.tab (cls k')) := by
    have := congrArg (fun q => q.2.1) (claimM_eq st _ hn (kindIdx k'))
    rw [claim_eq ht] at this
    exact this.symm
  rw [hs]
  constructor
  · intro h
    have hd := (claim_slot_dead ht).1
    have hl := (alive_iff st p).mp hp
    rw [hc, h] at hl
    rw [hl, mkHdr_alive _ (genOf_le _)] at hd
    contradiction
  · unfold claimSlot
    split
    · exact hn
    · rename_i hh; simpa using hh

/-- Allocation and a write to a live object commute. The handle returned is unchanged too. -/
theorem alloc_set {st : Store K} (hw : Wf st) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (hp : st.alive p) (k' : K) (init : (g : Field k') → Ty g) :
    (st.set p f v).alloc k' init =
      ((st.alloc k' init).1, (st.alloc k' init).2.set p f v) := by
  have ha : (st.alloc k' init).2.alive p := by
    rw [alive_alloc_other hw k' init p ?_]
    · exact hp
    by_cases hk : kindIdx k = kindIdx k'
    · have e := kindIdx_inj hk
      subst k'
      right
      intro he
      have he' : p = (st.alloc k init).1 := by cases p; exact congrArg Ptr.mk he
      rw [he', (alloc_fresh hw k init).2.1] at hp
      contradiction
    · exact Or.inl hk
  have hr := Store.slot_ne_zero_of_alive hp
  rw [Store.set_eq (st.alloc k' init).2, ite_eq_left ha, Store.set_eq, ite_eq_left hp]
  refine allocW_modifyFld st _ k' _ (safe_writeField_slot hr f v) fun hc m => ?_
  rw [hc]
  exact initFields_writeField p f v init _ hc (claimM_slot_ne hw p hp hc).1 (fields k') m

/-! ## A freed pointer stays dead

`free` establishes `Freed`, every operation preserves it, and it implies the pointer is dead. So a
pointer that has been freed reads as dead in every store reached from there, however many
operations later: generations are not reused, because a slot is retired when its last generation
is freed.
-/

/-- `p` has been freed: its slot has moved past `p`'s generation, or is dead at it. -/
def Freed (st : Store K) {k : K} (p : Ptr k) : Prop :=
  genOf p.raw < genOfH ((st.tab (cls k)).hdr.read (slotOf p.raw)) ∨
    (genOfH ((st.tab (cls k)).hdr.read (slotOf p.raw)) = genOf p.raw ∧
      hdrAlive ((st.tab (cls k)).hdr.read (slotOf p.raw)) = false)

theorem not_alive_of_freed {st : Store K} {k : K} (p : Ptr k) (h : Freed st p) :
    st.alive p = false := by
  rw [← Bool.not_eq_true]
  intro ha
  rw [alive_iff] at ha
  rcases h with h | ⟨h1, h2⟩
  · rw [ha, genOfH_mkHdr (genOf_le _)] at h
    omega
  · rw [ha, mkHdr_alive _ (genOf_le _)] at h2
    exact absurd h2 (by simp)

/-- Freeing a live pointer freezes it: the slot is dead at that generation, or has moved past it
when the slot was at its last generation and got retired. -/
theorem freed_free_self {st : Store K} {k : K} (p : Ptr k) (h : st.alive p) :
    Freed (st.free p) p := by
  unfold Freed
  rw [hdr_free st p h, Mem.read_write_self, genOfH_deadHdr (genOf_le _),
    deadHdr_not_alive _ (genOf_le _)]
  exact Or.inr ⟨rfl, rfl⟩

/-- Writing a field leaves every header alone, so it leaves `Freed` alone. -/
theorem freed_set {st : Store K} {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : Freed st p) : Freed (st.set q f v) p := by
  unfold Freed
  rw [hdr_set]
  exact h

/-- Freeing anything leaves `Freed` standing: a slot's generation never goes down. -/
theorem freed_free {st : Store K} {k k' : K} (p : Ptr k) (q : Ptr k') (h : Freed st p) :
    Freed (st.free q) p := by
  unfold Freed at h ⊢
  by_cases he : ((st.free q).tab (cls k)).hdr.read (slotOf p.raw) =
      (st.tab (cls k)).hdr.read (slotOf p.raw)
  · rw [he]
    exact h
  obtain ⟨hq, hc, hs⟩ := changed_free st q _ _ he
  -- The slot was live, so it must already have passed the freed generation.
  rw [hc, hs, (alive_iff st q).mp hq, genOfH_mkHdr (genOf_le _),
    mkHdr_alive _ (genOf_le _)] at h
  rw [hc, hs, hdr_free st q hq, Mem.read_write_self, genOfH_deadHdr (genOf_le _)]
  exact Or.inl (h.resolve_right fun ⟨_, hd⟩ => Bool.noConfusion hd)

/-- Allocating leaves `Freed` standing: claiming `p`'s slot gives it a generation past `p`'s. -/
theorem freed_alloc {st : Store K} (hwf : Wf st) {k : K} (p : Ptr k) (k' : K)
    (init : (f : Field k') → Ty f) (h : Freed st p) : Freed (st.alloc k' init).2 p := by
  unfold Freed at h ⊢
  by_cases hc : cls k = cls k'
  case neg =>
    rw [tab_alloc hwf, ite_eq_right hc]
    exact h
  rw [hc] at h
  rw [hc, hdr_alloc hwf k' init]
  by_cases hs : slotOf p.raw = claimSlot (st.tab (cls k'))
  · rw [hs] at h ⊢
    have hgen := (claim_slot_dead (hwf.tabs (cls k'))).2.1
    rw [Mem.read_write_self, genOfH_mkHdr (by unfold claimGen; omega)]
    apply Or.inl
    unfold claimGen
    omega
  · rw [Mem.read_write_of_ne _ _ hs]
    exact h

/-- A live pointer is not the default pointer `⟨0⟩`. -/
theorem raw_ne_zero {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (ha : st.alive p) :
    p.raw ≠ 0 := by
  refine raw_ne_zero_of_gen p ?_
  have hhdr := (alive_iff st p).mp ha
  have := (h.tabs (cls k)).live_gen (slotOf p.raw) (by rw [hhdr]; exact mkHdr_alive _ (genOf_le _))
  rw [hhdr, genOfH_mkHdr (genOf_le _)] at this
  exact this

/-- Writing a field leaves the headers, `next` and the free list alone. -/
theorem wf_set {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    Wf (st.set p f v) := by
  rw [Store.set_eq]
  split
  · rename_i hp
    exact wf_modifyFld h _ (safe_writeField_slot (Store.slot_ne_zero_of_alive hp) f v)
  · exact h

/-- `setA` is the field write of a live pointer, so it keeps the invariant. -/
theorem wf_setA {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (ha : st.alive p) : Wf (st.setA p f v ha) := by
  rw [Store.setA_eq]
  exact wf_set h p f v

/-- `modify` is a field write, so it keeps the invariant for the same reason. -/
theorem wf_modify {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : Wf (st.modify p f g) := by
  rw [Store.modify_eq]
  exact wf_set h p f _

/-! ### What an operation does to the headers

Stated by the slot, for the ownership layer: its invariant says a back-pointer of a slot that is
not in use is `0`, and these are how that crosses a field write, a free and an allocation.
-/

/-- An allocation makes one header alive and changes no other, so a slot that is not in use after
it was not in use before. -/
theorem hdr_alloc_dead {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (c : Fin numCls) (s : Nat)
    (h : hdrAlive (((st.alloc k init).2.tab c).hdr.read s) = false) :
    hdrAlive ((st.tab c).hdr.read s) = false := by
  by_cases e : c = cls k
  · subst e
    by_cases hs : s = claimSlot (st.tab (cls k))
    · subst s
      exact (claim_slot_dead (hw.tabs (cls k))).1
    · rw [hdr_alloc hw k init, Mem.read_write_of_ne _ _ hs] at h
      exact h
  · rw [tab_alloc hw, ite_eq_right e] at h
    exact h

/-- The header of a live object's slot is a live header. -/
theorem hdrAlive_of_alive {st : Store K} {k : K} {p : Ptr k} (h : st.alive p = true) :
    hdrAlive ((st.tab (cls k)).hdr.read (slotOf p.raw)) = true := by
  rw [(alive_iff st p).mp h]
  exact mkHdr_alive _ (genOf_le _)

/-! ## The heap

`Store.malloc` hands out blocks of the heap and nothing frees them: the top only grows, so a block
is disjoint from every block handed out before it. The laws are unconditional, as the slot map's
are: a write past the top, a block of any length, an address of any size.

The second allocator, `vmalloc` and `vfree` over size classes, is below, under "The size-class
allocator". Its blocks *are* reused, so its laws are not of that shape: which block it hands out
depends on the free lists, and what keeps the blocks apart is `VecWf`, not the top alone.

The heap has two memories of its own after the classes', so the two halves of this section — the
heap operations leave every class's table alone, and the slot-map operations leave the heap's table
alone — are statements about different memories of one array.
-/

/-- A change of the heap's table that does not read or write word `0` of its first memory, which is
where the top is kept, nor use the `freeHead` it has no word for. -/
def HeapSafe (f : Table → Table) : Prop :=
  ∀ (h d : Mem) (n : Nat),
    f ⟨h.write 0 0, d, n, 0⟩ =
      ⟨(f ⟨h, d, n, 0⟩).hdr.write 0 0, (f ⟨h, d, n, 0⟩).fld, (f ⟨h, d, n, 0⟩).next, 0⟩

/-- The blocks, the top and the heads, as the view holds them. -/
theorem heapRead_tab (st : Store K) (a : Nat) : st.heapRead a = st.heapTab.fld.read a := rfl

theorem heapTop_tab (st : Store K) : st.heapTop = st.heapTab.next := rfl

/-- A class's head is the word of the view one above its class number: word `0` is the top. -/
theorem heapHead_eq (st : Store K) (c : Nat) : st.heapHead c = st.heapTab.hdr.read (c + 1) :=
  (Mem.read_write_of_ne _ _ (Nat.succ_ne_zero c)).symm

/-! #### What running on the heap does to the memories -/

theorem hmem_withHeap {α : Type} (st : Store K) (f : Table → α × Table) (c : Fin numCls) :
    (st.withHeap f).2.hmem c = st.hmem c := by
  have := c.isLt
  unfold Store.withHeap Store.hmem
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx (hdrIx c) (by omega),
    Vector.getElem_set_ne heapHdrIx (hdrIx c) (by omega),
    Vector.getElem_set_ne heapFldIx (hdrIx c) (by omega),
    Vector.getElem_set_ne heapHdrIx (hdrIx c) (by omega)]

theorem fmem_withHeap {α : Type} (st : Store K) (f : Table → α × Table) (c : Fin numCls) :
    (st.withHeap f).2.fmem c = st.fmem c := by
  have := c.isLt
  unfold Store.withHeap Store.fmem
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx (fldIx c) (by omega),
    Vector.getElem_set_ne heapHdrIx (fldIx c) (by omega),
    Vector.getElem_set_ne heapFldIx (fldIx c) (by omega),
    Vector.getElem_set_ne heapHdrIx (fldIx c) (by omega)]

theorem withHeap_fst {α : Type} (st : Store K) (f : Table → α × Table) :
    (st.withHeap f).1 = (f ⟨st.heapHdr, st.heapMem, st.heapHdr.read 0, 0⟩).1 := rfl

theorem heapHdr_withHeap {α : Type} (st : Store K) (f : Table → α × Table) :
    (st.withHeap f).2.heapHdr =
      (f ⟨st.heapHdr, st.heapMem, st.heapHdr.read 0, 0⟩).2.hdr.write 0
        (f ⟨st.heapHdr, st.heapMem, st.heapHdr.read 0, 0⟩).2.next := by
  change (st.withHeap f).2.mems[2 * numCls]'heapHdrIx = _
  unfold Store.withHeap
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx heapHdrIx (by omega), Vector.getElem_set_self]
  rfl

theorem heapMem_withHeap {α : Type} (st : Store K) (f : Table → α × Table) :
    (st.withHeap f).2.heapMem =
      (f ⟨st.heapHdr, st.heapMem, st.heapHdr.read 0, 0⟩).2.fld := by
  change (st.withHeap f).2.mems[2 * numCls + 1]'heapFldIx = _
  unfold Store.withHeap
  dsimp only
  rw [Vector.getElem_set_self]
  rfl

/-- A heap operation changes no class's table. -/
theorem tab_modifyHeap (st : Store K) (f : Table → Table) (c : Fin numCls) :
    (st.modifyHeap f).tab c = st.tab c :=
  Store.tab_of_mem (hmem_withHeap _ _ _) (fmem_withHeap _ _ _)

/-- The heap's table after a `modifyHeap`. -/
theorem heapTab_modifyHeap (st : Store K) {f : Table → Table} (hf : HeapSafe f) :
    (st.modifyHeap f).heapTab = f st.heapTab := by
  have e := hf st.heapHdr st.heapMem (st.heapHdr.read 0)
  unfold Store.modifyHeap Store.heapTab
  rw [heapHdr_withHeap, heapMem_withHeap, Mem.write_write_self, Mem.read_write_self, e]

theorem hmem_modifyHeapMem (st : Store K) (g : Mem → Mem) (c : Fin numCls) :
    (st.modifyHeapMem g).hmem c = st.hmem c := by
  have := c.isLt
  unfold Store.modifyHeapMem Store.hmem
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx (hdrIx c) (by omega),
    Vector.getElem_set_ne heapFldIx (hdrIx c) (by omega)]

theorem fmem_modifyHeapMem (st : Store K) (g : Mem → Mem) (c : Fin numCls) :
    (st.modifyHeapMem g).fmem c = st.fmem c := by
  have := c.isLt
  unfold Store.modifyHeapMem Store.fmem
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx (fldIx c) (by omega),
    Vector.getElem_set_ne heapFldIx (fldIx c) (by omega)]

theorem heapHdr_modifyHeapMem (st : Store K) (g : Mem → Mem) :
    (st.modifyHeapMem g).heapHdr = st.heapHdr := by
  change (st.modifyHeapMem g).mems[2 * numCls]'heapHdrIx = st.mems[2 * numCls]'heapHdrIx
  unfold Store.modifyHeapMem
  dsimp only
  rw [Vector.getElem_set_ne heapFldIx heapHdrIx (by omega),
    Vector.getElem_set_ne heapFldIx heapHdrIx (by omega)]

theorem heapMem_modifyHeapMem (st : Store K) (g : Mem → Mem) :
    (st.modifyHeapMem g).heapMem = g st.heapMem := by
  change (st.modifyHeapMem g).mems[2 * numCls + 1]'heapFldIx = _
  unfold Store.modifyHeapMem
  dsimp only
  rw [Vector.getElem_set_self]
  rfl

theorem tab_modifyHeapMem (st : Store K) (g : Mem → Mem) (c : Fin numCls) :
    (st.modifyHeapMem g).tab c = st.tab c :=
  Store.tab_of_mem (hmem_modifyHeapMem _ _ _) (fmem_modifyHeapMem _ _ _)

theorem heapTab_modifyHeapMem (st : Store K) (g : Mem → Mem) :
    (st.modifyHeapMem g).heapTab =
      ⟨st.heapTab.hdr, g st.heapTab.fld, st.heapTab.next, st.heapTab.freeHead⟩ := by
  simp only [Store.heapTab, heapHdr_modifyHeapMem, heapMem_modifyHeapMem]

/-- A write to a class's field memory leaves the heap's table alone. -/
theorem heapHead_modifyHeapMem (st : Store K) (g : Mem → Mem) (c : Nat) :
    (st.modifyHeapMem g).heapHead c = st.heapHead c := by
  simp only [Store.heapHead, heapHdr_modifyHeapMem]

/-! ### What a heap operation does to the heap -/

/-- The new top and the block's address: `malloc` hands out the old top. -/
theorem malloc_fst (st : Store K) (n : Nat) : (st.malloc n).1 = st.heapTop := by
  cases st; rfl

/-- `malloc` as a change to the heap's table: the top moves `n` words and nothing is written. -/
theorem malloc_eq (st : Store K) (n : Nat) :
    (st.malloc n).2 = st.modifyHeap fun t => ⟨t.hdr, t.fld, t.next + n, t.freeHead⟩ := rfl

theorem heapSafe_bump (g : Mem → Nat → Mem) (n : Nat) :
    HeapSafe fun t => ⟨t.hdr, g t.fld t.next, t.next + n, t.freeHead⟩ := fun _ _ _ => rfl

theorem heapTab_malloc_eq (st : Store K) (n : Nat) :
    (st.malloc n).2.heapTab =
      ⟨st.heapTab.hdr, st.heapTab.fld, st.heapTab.next + n, st.heapTab.freeHead⟩ := by
  rw [malloc_eq, heapTab_modifyHeap st (heapSafe_bump (fun m _ => m) n)]

theorem heapTop_malloc (st : Store K) (n : Nat) : (st.malloc n).2.heapTop = st.heapTop + n :=
  congrArg Table.next (heapTab_malloc_eq st n)

/-- `malloc` writes nothing: every address of the heap reads as before. -/
theorem heapRead_malloc (st : Store K) (n a : Nat) :
    (st.malloc n).2.heapRead a = st.heapRead a :=
  congrArg (fun t => t.fld.read a) (heapTab_malloc_eq st n)

theorem heapTab_heapWrite (st : Store K) (a v : Nat) :
    (st.heapWrite a v).heapTab =
      ⟨st.heapTab.hdr, st.heapTab.fld.write a v, st.heapTab.next, st.heapTab.freeHead⟩ :=
  heapTab_modifyHeapMem st _

theorem heapTop_heapWrite (st : Store K) (a v : Nat) : (st.heapWrite a v).heapTop = st.heapTop :=
  congrArg Table.next (heapTab_heapWrite st a v)

theorem heapRead_heapWrite (st : Store K) (a v j : Nat) :
    (st.heapWrite a v).heapRead j = if j = a then v else st.heapRead j := by
  have := congrArg (fun t => t.fld.read j) (heapTab_heapWrite st a v)
  exact this.trans (Mem.read_write _ _ _ _)

@[simp] theorem heapRead_heapWrite_self (st : Store K) (a v : Nat) :
    (st.heapWrite a v).heapRead a = v := by
  simp [heapRead_heapWrite]

theorem heapRead_heapWrite_of_ne (st : Store K) {a j : Nat} (v : Nat) (h : j ≠ a) :
    (st.heapWrite a v).heapRead j = st.heapRead j := by
  simp [heapRead_heapWrite, h]

theorem read_writeWordsAux (ws : Array Nat) (a j : Nat) :
    ∀ (n i : Nat) (m : Mem), (writeWordsAux ws a n i m).read j =
      if a + i ≤ j ∧ j < a + i + n then ws.getD (j - a) 0 else m.read j := by
  intro n
  induction n with
  | zero => intro i m; simp [writeWordsAux]; intro h1 h2; omega
  | succ n ih =>
    intro i m
    rw [writeWordsAux, ih, Mem.read_write]
    by_cases h1 : a + (i + 1) ≤ j ∧ j < a + (i + 1) + n
    · rw [ite_eq_left h1, ite_eq_left (show a + i ≤ j ∧ j < a + i + (n + 1) by omega)]
    · rw [ite_eq_right h1]
      by_cases hj : j = a + i
      · subst hj
        simp
      · rw [ite_eq_right hj, ite_eq_right (show ¬ (a + i ≤ j ∧ j < a + i + (n + 1)) by omega)]

/-- Every word of `ws` is where it was put, and no other address changed. -/
theorem read_writeWords (m : Mem) (a : Nat) (ws : Array Nat) (j : Nat) :
    (writeWords m a ws).read j = if a ≤ j ∧ j < a + ws.size then ws.getD (j - a) 0 else m.read j := by
  simp [writeWords, read_writeWordsAux]

theorem mallocWrite_fst (st : Store K) (ws : Array Nat) : (st.mallocWrite ws).1 = st.heapTop := by
  cases st; rfl

theorem mallocWrite_eq (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2 =
      st.modifyHeap fun t => ⟨t.hdr, writeWords t.fld t.next ws, t.next + ws.size, t.freeHead⟩ :=
  rfl

theorem heapTab_mallocWrite_eq (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2.heapTab =
      ⟨st.heapTab.hdr, writeWords st.heapTab.fld st.heapTab.next ws, st.heapTab.next + ws.size,
        st.heapTab.freeHead⟩ := by
  rw [mallocWrite_eq,
    heapTab_modifyHeap st (heapSafe_bump (fun m a => writeWords m a ws) ws.size)]

theorem heapTop_mallocWrite (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2.heapTop = st.heapTop + ws.size :=
  congrArg Table.next (heapTab_mallocWrite_eq st ws)

/-- A block that was allocated and written reads back its words at the block's addresses, and
everything else reads as it did: below the block that is every earlier block, untouched. -/
theorem heapRead_mallocWrite (st : Store K) (ws : Array Nat) (j : Nat) :
    (st.mallocWrite ws).2.heapRead j =
      if st.heapTop ≤ j ∧ j < st.heapTop + ws.size then ws.getD (j - st.heapTop) 0
      else st.heapRead j := by
  have := congrArg (fun t => t.fld.read j) (heapTab_mallocWrite_eq st ws)
  exact this.trans (read_writeWords _ _ _ _)

/-- Word `i` of a block that was allocated and written. -/
theorem heapRead_mallocWrite_block (st : Store K) (ws : Array Nat) {i : Nat} (h : i < ws.size) :
    (st.mallocWrite ws).2.heapRead (st.heapTop + i) = ws[i] := by
  rw [heapRead_mallocWrite, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

/-- A block written below the top of an earlier block is left as it was. -/
theorem heapRead_mallocWrite_of_lt (st : Store K) (ws : Array Nat) {j : Nat} (h : j < st.heapTop) :
    (st.mallocWrite ws).2.heapRead j = st.heapRead j := by
  rw [heapRead_mallocWrite, ite_eq_right (by omega)]

/-- `mallocWrite` is `malloc` and then the writes, so the one pass is not a new thing to reason
about: the words land where the block is, and the top is where `malloc` puts it. -/
theorem mallocWrite_eq_malloc (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2.heapTab = ⟨(st.malloc ws.size).2.heapTab.hdr,
      writeWords (st.malloc ws.size).2.heapTab.fld st.heapTop ws,
      (st.malloc ws.size).2.heapTab.next, (st.malloc ws.size).2.heapTab.freeHead⟩ := by
  rw [heapTab_mallocWrite_eq, heapTab_malloc_eq]
  rfl

/-! ### The size-class allocator

`vmalloc` either grows the heap at the top, when the class's free list is empty, or hands out the
list's first block, when it is not. The two cases are stated apart, each with everything it says
about the new store: the block's address, the new top, every class's list head and every word of
the memory. Nothing below reduces a `vmallocT` of its own — a goal about a structure a `rw` has
just put there is one `omega` cannot see through.
-/

/-- Every word of a run of writes is where it was put, and no other address changed. -/
theorem read_writeFnAux (w : Nat → Nat) (a j : Nat) :
    ∀ (n i : Nat) (m : Mem), (writeFnAux w a n i m).read j =
      if a + i ≤ j ∧ j < a + i + n then w (j - a) else m.read j := by
  intro n
  induction n with
  | zero => intro i m; simp [writeFnAux]; intro h1 h2; omega
  | succ n ih =>
    intro i m
    rw [writeFnAux, ih, Mem.read_write]
    by_cases h1 : a + (i + 1) ≤ j ∧ j < a + (i + 1) + n
    · rw [ite_eq_left h1, ite_eq_left (show a + i ≤ j ∧ j < a + i + (n + 1) by omega)]
    · rw [ite_eq_right h1]
      by_cases hj : j = a + i
      · subst hj
        simp
      · rw [ite_eq_right hj, ite_eq_right (show ¬ (a + i ≤ j ∧ j < a + i + (n + 1)) by omega)]

/-- A block of `n` words fits the room of its class. -/
theorem le_two_pow_szCls (n : Nat) : n ≤ 2 ^ szCls n := by
  unfold szCls
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

theorem two_pow_szCls_pos (n : Nat) : 0 < 2 ^ szCls n := Nat.two_pow_pos _

/-- `szCls n` is the **least** `c` whose room takes `n` words. `le_two_pow_szCls` is the half that
says the room is there; this is the half that says no smaller class has it, and together they are
what makes the class a function of the length alone. -/
theorem szCls_le_iff (n c : Nat) : szCls n ≤ c ↔ n ≤ 2 ^ c := by
  unfold szCls
  split
  · exact ⟨fun _ => Nat.le_trans (by omega) Nat.one_le_two_pow, fun _ => Nat.zero_le _⟩
  · rename_i h
    have hn : n - 1 ≠ 0 := by omega
    constructor
    · intro hc
      have := (Nat.log2_lt hn).mp (show Nat.log2 (n - 1) < c by omega)
      omega
    · intro hc
      have := (Nat.log2_lt hn).mpr (show n - 1 < 2 ^ c by omega)
      omega

theorem szCls_mono {m n : Nat} (h : m ≤ n) : szCls m ≤ szCls n :=
  (szCls_le_iff _ _).mpr (Nat.le_trans h (le_two_pow_szCls n))

/-- The push's test, in the form that runs. A block of `n` words has room for `d` more exactly when
the block of `n + d` words is of the same class, so `vpush` tests the inequality — one `Nat.log2`
— where the statements speak of the two classes being equal. -/
theorem szCls_add_eq_iff (n d : Nat) : szCls (n + d) = szCls n ↔ n + d ≤ 2 ^ szCls n :=
  ⟨fun h => h ▸ le_two_pow_szCls (n + d),
   fun h => Nat.le_antisymm ((szCls_le_iff _ _).mpr h) (szCls_mono (Nat.le_add_right _ _))⟩

/-- `modifyHeap` of nothing is nothing: the memories are put back where they were taken from. -/
theorem modifyHeap_id (st : Store K) : (st.modifyHeap fun t => t) = st := by
  refine Store.ext_mem (fun c => hmem_withHeap _ _ _) (fun c => fmem_withHeap _ _ _) ?_ ?_
  · unfold Store.modifyHeap
    rw [heapHdr_withHeap]
    exact Mem.write_eq_self _ rfl
  · unfold Store.modifyHeap
    rw [heapMem_withHeap]

theorem vmallocT_grow {t : Table} {n : Nat} (hc : t.hdr.read (szCls n + 1) = 0) :
    t.vmallocT n = (t.next, ⟨t.hdr, t.fld, t.next + 2 ^ szCls n, t.freeHead⟩) := by
  simp only [Table.vmallocT, hc, ite_true]

theorem vmallocT_reuse {t : Table} {n : Nat} (hc : t.hdr.read (szCls n + 1) ≠ 0) :
    t.vmallocT n = (t.hdr.read (szCls n + 1),
      ⟨t.hdr.write (szCls n + 1) (linkOf (t.fld.read (t.hdr.read (szCls n + 1)))), t.fld, t.next,
        t.freeHead⟩) := by
  simp only [Table.vmallocT, hc, ite_false]

/-- `vmallocT` reads the heads above word `0`, so it does not see the top that is kept there. -/
theorem vmallocT_write0 (h d : Mem) (top n : Nat) :
    (⟨h.write 0 0, d, top, 0⟩ : Table).vmallocT n =
      ((⟨h, d, top, 0⟩ : Table).vmallocT n |>.1,
        ⟨((⟨h, d, top, 0⟩ : Table).vmallocT n).2.hdr.write 0 0,
          ((⟨h, d, top, 0⟩ : Table).vmallocT n).2.fld,
          ((⟨h, d, top, 0⟩ : Table).vmallocT n).2.next, 0⟩) := by
  have hne : szCls n + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [Table.vmallocT, Mem.read_write_of_ne _ _ hne]
  split
  · rfl
  · rw [Mem.write_comm _ (Ne.symm hne)]

theorem heapSafe_vmallocFn (n : Nat) (w : Nat → Nat) :
    HeapSafe fun t => (t.vmallocFnT n w).2 := by
  intro h d top
  simp only [Table.vmallocFnT, vmallocT_write0]

theorem heapSafe_vfreeT (a n : Nat) : HeapSafe fun t => t.vfreeT a n := by
  intro h d top
  have hne : szCls n + 1 ≠ 0 := Nat.succ_ne_zero _
  unfold Table.vfreeT
  dsimp only
  split
  · rfl
  · dsimp only
    rw [Mem.read_write_of_ne _ _ hne, Mem.write_comm _ (Ne.symm hne)]

theorem vmallocFn_fst (st : Store K) (n : Nat) (w : Nat → Nat) :
    (st.vmallocFn n w).1 = (st.heapTab.vmallocT n).1 := by
  unfold Store.vmallocFn
  rw [withHeap_fst]
  simp only [Table.vmallocFnT, Store.heapTab, vmallocT_write0]

theorem vmallocFn_snd (st : Store K) (n : Nat) (w : Nat → Nat) :
    (st.vmallocFn n w).2 = st.modifyHeap fun t =>
      ⟨(t.vmallocT n).2.hdr, writeFnAux w (t.vmallocT n).1 n 0 (t.vmallocT n).2.fld,
        (t.vmallocT n).2.next, (t.vmallocT n).2.freeHead⟩ := rfl

theorem heapTab_vmallocFn (st : Store K) (n : Nat) (w : Nat → Nat) :
    (st.vmallocFn n w).2.heapTab =
      ⟨(st.heapTab.vmallocT n).2.hdr,
        writeFnAux w (st.heapTab.vmallocT n).1 n 0 (st.heapTab.vmallocT n).2.fld,
        (st.heapTab.vmallocT n).2.next, (st.heapTab.vmallocT n).2.freeHead⟩ := by
  rw [vmallocFn_snd]
  exact heapTab_modifyHeap st (heapSafe_vmallocFn n w)

/-- `vmallocFn` when the class's list is empty: the block is the old top. -/
theorem vmallocFn_grow (st : Store K) (n : Nat) (w : Nat → Nat)
    (hc : st.heapHead (szCls n) = 0) :
    (st.vmallocFn n w).1 = st.heapTop ∧
    (st.vmallocFn n w).2.heapTop = st.heapTop + 2 ^ szCls n ∧
    (∀ c, (st.vmallocFn n w).2.heapHead c = st.heapHead c) ∧
    (∀ j, (st.vmallocFn n w).2.heapRead j =
      if st.heapTop ≤ j ∧ j < st.heapTop + n then w (j - st.heapTop) else st.heapRead j) := by
  have hg : st.heapTab.vmallocT n =
      (st.heapTop, ⟨st.heapTab.hdr, st.heapTab.fld, st.heapTop + 2 ^ szCls n,
        st.heapTab.freeHead⟩) := vmallocT_grow (by rw [← heapHead_eq]; exact hc)
  refine ⟨by rw [vmallocFn_fst, hg], ?_, fun c => ?_, fun j => ?_⟩
  · exact congrArg Table.next (heapTab_vmallocFn st n w) |>.trans (by rw [hg])
  · simp only [heapHead_eq, heapTab_vmallocFn, hg]
  · have := congrArg (fun t => t.fld.read j) (heapTab_vmallocFn st n w)
    refine this.trans ?_
    simp only [hg, read_writeFnAux, Nat.add_zero]
    rfl

/-- `vmallocFn` when the class's list is not empty: the block is the list's first, and the head
becomes that block's link. -/
theorem vmallocFn_reuse (st : Store K) (n : Nat) (w : Nat → Nat)
    (hc : st.heapHead (szCls n) ≠ 0) :
    (st.vmallocFn n w).1 = st.heapHead (szCls n) ∧
    (st.vmallocFn n w).2.heapTop = st.heapTop ∧
    (∀ c, (st.vmallocFn n w).2.heapHead c =
      if c = szCls n then linkOf (st.heapRead (st.heapHead (szCls n))) else st.heapHead c) ∧
    (∀ j, (st.vmallocFn n w).2.heapRead j =
      if st.heapHead (szCls n) ≤ j ∧ j < st.heapHead (szCls n) + n then
        w (j - st.heapHead (szCls n))
      else st.heapRead j) := by
  have hg : st.heapTab.vmallocT n =
      (st.heapHead (szCls n),
        ⟨st.heapTab.hdr.write (szCls n + 1) (linkOf (st.heapRead (st.heapHead (szCls n)))),
          st.heapTab.fld, st.heapTop, st.heapTab.freeHead⟩) := by
    rw [heapHead_eq]
    exact vmallocT_reuse (by rw [← heapHead_eq]; exact hc)
  refine ⟨by rw [vmallocFn_fst, hg], ?_, fun c => ?_, fun j => ?_⟩
  · exact congrArg Table.next (heapTab_vmallocFn st n w) |>.trans (by rw [hg])
  · simp only [heapHead_eq st, heapHead_eq (st.vmallocFn n w).2, heapTab_vmallocFn, hg,
      Mem.read_write, Nat.add_right_cancel_iff]
  · have := congrArg (fun t => t.fld.read j) (heapTab_vmallocFn st n w)
    refine this.trans ?_
    simp only [hg, read_writeFnAux, Nat.add_zero]
    rfl

theorem vmallocWrite_eq (st : Store K) (ws : Array Nat) :
    st.vmallocWrite ws = st.vmallocFn ws.size (fun i => ws.getD i 0) := rfl

/-- Word `i` of a block that was allocated and written, in either branch. -/
theorem heapRead_vmallocFn_block (st : Store K) (n : Nat) (w : Nat → Nat) {i : Nat} (hi : i < n) :
    (st.vmallocFn n w).2.heapRead ((st.vmallocFn n w).1 + i) = w i := by
  by_cases hc : st.heapHead (szCls n) = 0
  · obtain ⟨ha, -, -, hrd⟩ := vmallocFn_grow st n w hc
    rw [ha, hrd, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · obtain ⟨ha, -, -, hrd⟩ := vmallocFn_reuse st n w hc
    rw [ha, hrd, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem heapRead_vmallocWrite_block (st : Store K) (ws : Array Nat) {i : Nat} (hi : i < ws.size) :
    (st.vmallocWrite ws).2.heapRead ((st.vmallocWrite ws).1 + i) = ws[i] := by
  rw [vmallocWrite_eq, heapRead_vmallocFn_block st ws.size _ hi,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  rfl

/-- `vfree` of no block changes nothing. -/
theorem vfree_zero (st : Store K) (n : Nat) : st.vfree 0 n = st := by
  show (st.modifyHeap fun t => t.vfreeT 0 n) = st
  simp only [Table.vfreeT, ite_true]
  exact modifyHeap_id st

/-- What `vfree` of a block does: the block goes to the front of its class's list, its first word
becomes the link, and nothing else moves. -/
theorem vfree_eq (st : Store K) {a : Nat} (n : Nat) (ha : a ≠ 0) :
    (st.vfree a n).heapTop = st.heapTop ∧
    (∀ c, (st.vfree a n).heapHead c = if c = szCls n then a else st.heapHead c) ∧
    (∀ j, (st.vfree a n).heapRead j =
      if j = a then deadHdr (st.heapHead (szCls n)) 0 else st.heapRead j) := by
  have hf : st.heapTab.vfreeT a n =
      ⟨st.heapTab.hdr.write (szCls n + 1) a,
        st.heapTab.fld.write a (deadHdr (st.heapHead (szCls n)) 0), st.heapTop,
        st.heapTab.freeHead⟩ := by
    simp only [Table.vfreeT, ha, ite_false, heapHead_eq]
    rfl
  have ht : (st.vfree a n).heapTab = st.heapTab.vfreeT a n :=
    heapTab_modifyHeap st (heapSafe_vfreeT a n)
  refine ⟨?_, fun c => ?_, fun j => ?_⟩
  · exact (congrArg Table.next ht).trans (by rw [hf])
  · simp only [heapHead_eq st, heapHead_eq (st.vfree a n), ht, hf, Mem.read_write,
      Nat.add_right_cancel_iff]
  · have := congrArg (fun t => t.fld.read j) ht
    refine this.trans ?_
    simp only [hf, Mem.read_write]
    rfl

/-! ### The top only grows, so blocks never overlap -/

theorem heapTop_le_malloc (st : Store K) (n : Nat) : st.heapTop ≤ (st.malloc n).2.heapTop := by
  rw [heapTop_malloc]; omega

theorem heapTop_le_mallocWrite (st : Store K) (ws : Array Nat) :
    st.heapTop ≤ (st.mallocWrite ws).2.heapTop := by
  rw [heapTop_mallocWrite]; omega

/-- A block ends at the new top. -/
theorem malloc_block_end (st : Store K) (n : Nat) :
    (st.malloc n).1 + n = (st.malloc n).2.heapTop := by
  rw [malloc_fst, heapTop_malloc]

/-- A block is disjoint from every block before it: if the store `st'` is any later state — the top
only grows — then a block taken from `st'` starts at or after where this one ends. -/
theorem malloc_disjoint (st st' : Store K) (n m : Nat)
    (h : (st.malloc n).2.heapTop ≤ st'.heapTop) :
    (st.malloc n).1 + n ≤ (st'.malloc m).1 := by
  rw [malloc_fst, malloc_fst]
  have := heapTop_malloc st n
  omega

theorem mallocWrite_disjoint (st st' : Store K) (ws vs : Array Nat)
    (h : (st.mallocWrite ws).2.heapTop ≤ st'.heapTop) :
    (st.mallocWrite ws).1 + ws.size ≤ (st'.mallocWrite vs).1 := by
  rw [mallocWrite_fst, mallocWrite_fst, ← heapTop_mallocWrite st ws]; exact h

/-- Heap operations never lower the top. -/
theorem heapTop_malloc_le_trans (st st' : Store K) (n : Nat) (h : st.heapTop ≤ st'.heapTop) :
    st.heapTop ≤ (st'.malloc n).2.heapTop := by
  rw [heapTop_malloc]; omega

/-! ### The heap's operations leave the slot map alone -/

theorem alive_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k) :
    st'.alive p = st.alive p := by
  simp only [Store.alive_def, h]

theorem get_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f : Field k) : st'.get p f = st.get p f := by
  simp only [Store.get_eq, Store.alive_def, h]

theorem getA_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f : Field k) (h1 : st'.alive p) (h2 : st.alive p) : st'.getA p f h1 = st.getA p f h2 := by
  rw [getA_eq_get, getA_eq_get, get_of_tabs h]

theorem get2_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f g : Field k) : st'.get2 p f g = st.get2 p f g := by
  rw [Store.get2_eq, Store.get2_eq, get_of_tabs h, get_of_tabs h]

theorem tab_heapWrite (st : Store K) (a v : Nat) (c : Fin numCls) :
    (st.heapWrite a v).tab c = st.tab c := tab_modifyHeapMem _ _ _

theorem tab_malloc (st : Store K) (n : Nat) (c : Fin numCls) :
    (st.malloc n).2.tab c = st.tab c := by
  rw [malloc_eq]; exact tab_modifyHeap _ _ _

theorem tab_mallocWrite (st : Store K) (ws : Array Nat) (c : Fin numCls) :
    (st.mallocWrite ws).2.tab c = st.tab c := by
  rw [mallocWrite_eq]; exact tab_modifyHeap _ _ _

theorem wf_modifyHeap {st : Store K} (h : Wf st) (f : Table → Table) : Wf (st.modifyHeap f) :=
  ⟨fun c => by rw [tab_modifyHeap]; exact h.tabs c⟩

theorem wf_heapWrite {st : Store K} (h : Wf st) (a v : Nat) : Wf (st.heapWrite a v) :=
  ⟨fun c => by rw [tab_heapWrite]; exact h.tabs c⟩

theorem wf_malloc {st : Store K} (h : Wf st) (n : Nat) : Wf (st.malloc n).2 := by
  rw [malloc_eq]; exact wf_modifyHeap h _

theorem wf_mallocWrite {st : Store K} (h : Wf st) (ws : Array Nat) : Wf (st.mallocWrite ws).2 := by
  rw [mallocWrite_eq]; exact wf_modifyHeap h _

/-- An operation of the size-class allocator changes no class's table either. -/
theorem tab_vmallocFn (st : Store K) (n : Nat) (w : Nat → Nat) (c : Fin numCls) :
    (st.vmallocFn n w).2.tab c = st.tab c := by
  rw [vmallocFn_snd]; exact tab_modifyHeap _ _ _

theorem tab_vfree (st : Store K) (a n : Nat) (c : Fin numCls) :
    (st.vfree a n).tab c = st.tab c := tab_modifyHeap _ _ _

theorem tab_vmallocWrite (st : Store K) (ws : Array Nat) (c : Fin numCls) :
    (st.vmallocWrite ws).2.tab c = st.tab c := tab_vmallocFn _ _ _ _

theorem wf_vmallocFn {st : Store K} (h : Wf st) (n : Nat) (w : Nat → Nat) :
    Wf (st.vmallocFn n w).2 := by
  rw [vmallocFn_snd]; exact wf_modifyHeap h _

theorem wf_vfree {st : Store K} (h : Wf st) (a n : Nat) : Wf (st.vfree a n) :=
  wf_modifyHeap h _

/-! ### The slot map's operations leave the heap alone -/

theorem heapTab_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.heapTab = st.heapTab :=
  Store.heapTab_of_mem (heapHdr_allocW _ _ _) (heapMem_allocW _ _ _)

theorem heapTab_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.heapTab = st.heapTab := heapTab_allocW _ _ _

theorem heapTab_allocBatchW (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem) (m : Nat)
    (out : Array (Ptr k)) : (st.allocBatchW k wr m out).2.heapTab = st.heapTab := by
  rw [allocBatchW_eq]
  obtain ⟨-, -, -, -, h5, h6⟩ := allocSeqW_mems k wr m 0 st out
  exact Store.heapTab_of_mem h5 h6

theorem heapTab_free (st : Store K) {k : K} (p : Ptr k) : (st.free p).heapTab = st.heapTab :=
  Store.heapTab_of_mem (heapHdr_free _ _) (heapMem_free _ _)

theorem heapTab_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (st.set p f v).heapTab = st.heapTab := by
  rw [Store.set_eq]
  split
  · exact heapTab_modifyFld _ _ _
  · rfl

theorem heapTab_modify (st : Store K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    (st.modify p f g).heapTab = st.heapTab := by
  rw [Store.modify_eq]; exact heapTab_set _ _ _ _

theorem heapTab_setA (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) : (st.setA p f v h).heapTab = st.heapTab := by
  rw [Store.setA_eq]; exact heapTab_set _ _ _ _

/-! ## Vector fields keep their blocks apart

`VecWf` is what a store keeps true of its vector fields (`VecSchema`): the blocks of the live
objects' vector fields lie below the heap's top and no two overlap. Every operation of the slot map
keeps it, and a vector field's word is written only by `vnew`, which makes a block of its own at
the top, so the laws about a vector field need no hypothesis about the store.
-/

section VecLaws
open VecSchema
set_option linter.unusedSectionVars false

variable [VecSchema K]

/-- A vector field's word as the view holds it: it is in a slot after `0`, where the view and the
field memory agree. -/
theorem vword_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    st.vword p v = if st.alive p then
      (st.tab (cls k)).fld.read (slotBase (slotWidth k) p.raw + vindex v) else 0 := by
  unfold Store.vword
  by_cases h : st.alive p = true
  · rw [ite_eq_left h, ite_eq_left h, read_fld_tab]
    exact field_addr_ne_zero (k := k) (Store.slot_ne_zero_of_alive h) (vindex_lt v)
  · rw [ite_eq_right h, ite_eq_right h]

theorem vword_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (v : Vec k) : st'.vword p v = st.vword p v := by
  simp only [vword_eq, Store.alive_def, h]

theorem vlen_of_heap {st st' : Store K} (hw : ∀ {k : K} (p : Ptr k) (v : Vec k),
      st'.vword p v = st.vword p v)
    (hr : ∀ a, st'.heapRead a = st.heapRead a) {k : K} (p : Ptr k) (v : Vec k) :
    st'.vlen p v = st.vlen p v := by
  simp only [Store.vlen, hw, hr]

/-- A data write leaves every vector word alone. -/
theorem vword_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (x : Ty f) {k' : K}
    (q : Ptr k') (w : Vec k') : (st.set p f x).vword q w = st.vword q w := by
  simp only [vword_eq]
  rw [alive_set st p f x q]
  by_cases hq : st.alive q = true
  case neg => rw [ite_eq_right hq, ite_eq_right hq]
  rw [ite_eq_left hq, ite_eq_left hq]
  by_cases hp : st.alive p = true
  case neg => rw [set_dead st p f x (by simpa using hp)]
  refine read_fld_set st p f x (cls k') _ ?_
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  refine Or.inr fun ⟨h1, h2⟩ => ?_
  have hw := vindex_lt w
  have hfit := index_fit (K := K) f
  obtain ⟨hs, hb1, hb2⟩ := slot_eq_of_window (x := q) (p := p) hc hw hfit
    (by simpa [off] using h1) (by simpa [off] using h2)
  obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot hc hp hq hs
  have hkk : k = k' := kindIdx_inj hk
  subst hkk
  exact vindex_ne f w (vindex w - index f) (by omega) (by omega)

theorem vword_setA (st : Store K) {k : K} (p : Ptr k) (f : Field k) (x : Ty f) (h : st.alive p)
    {k' : K} (q : Ptr k') (w : Vec k') : (st.setA p f x h).vword q w = st.vword q w := by
  rw [Store.setA_eq]; exact vword_set st p f x q w

theorem vword_modify (st : Store K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f)
    {k' : K} (q : Ptr k') (w : Vec k') : (st.modify p f g).vword q w = st.vword q w := by
  rw [Store.modify_eq]; exact vword_set st p f _ q w

/-- A free leaves the vector word of every object that is still alive. -/
theorem vword_free (st : Store K) {k : K} (p : Ptr k) {k' : K} (q : Ptr k') (w : Vec k')
    (h : (st.free p).vword q w ≠ 0) : st.vword q w = (st.free p).vword q w := by
  by_cases hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw
  · have ha := ((free_dead (st := st) p).2 q hne).1
    simp only [vword_eq] at h ⊢
    rw [ha] at h ⊢
    by_cases hq : st.alive q = true
    · rw [ite_eq_left hq, ite_eq_left hq]
      show _ = ((st.free p).tab (cls k')).fld.read _
      rw [fld_free]
    · exact absurd rfl (by rwa [ite_eq_right hq] at h)
  · exfalso
    have hk : kindIdx k' = kindIdx k := Decidable.byContradiction fun hh => hne (Or.inl hh)
    have hr : q.raw = p.raw := Decidable.byContradiction fun hh => hne (Or.inr hh)
    have hkk : k' = k := kindIdx_inj hk
    subst hkk
    have hqp : q = p := by cases q; cases p; simp_all
    subst hqp
    apply h
    simp only [vword_eq]
    rw [(free_dead (st := st) q).1]
    rfl

theorem vword_modifyHeap (st : Store K) (f : Table → Table) {k : K} (p : Ptr k) (v : Vec k) :
    (st.modifyHeap f).vword p v = st.vword p v :=
  vword_of_tabs (fun c => tab_modifyHeap st f c) p v

/-- What the heap's free lists are, for a witness `fl`: `fl c` is the list of blocks on the free
list of size class `c`, in order from the head.

A free block is as much a block as a live one — it has an address and a class, and `vmalloc` can
hand it out again — so the invariant has to keep the free blocks apart from the live ones and from
each other, not only the live ones from each other. One function `fl`, and not a list per class, so
that `apart` can say that the blocks of two *different* classes do not overlap either. -/
structure FreeWf (st : Store K) (fl : Nat → List Nat) : Prop where
  /-- The links in the blocks thread each class's list, from the class's head. -/
  list : ∀ c, FreeList st.heapTab.fld (st.heapHead c) (fl c)
  /-- No block is on a list twice. -/
  nodup : ∀ c, (fl c).Nodup
  /-- A free block is a block: not address `0`, and with its class's room below the top. -/
  mem : ∀ {c a : Nat}, a ∈ fl c → a ≠ 0 ∧ a + 2 ^ c ≤ st.heapTop
  /-- A free block does not overlap the block a vector field holds. -/
  live : ∀ {k : K} (p : Ptr k) (v : Vec k) {c a : Nat}, st.vword p v ≠ 0 → a ∈ fl c →
    st.vend p v ≤ a ∨ a + 2 ^ c ≤ st.vword p v
  /-- Two different free blocks, of one class or of two, do not overlap. -/
  apart : ∀ {c a c' a' : Nat}, a ∈ fl c → a' ∈ fl c' → (c, a) ≠ (c', a') →
    a + 2 ^ c ≤ a' ∨ a' + 2 ^ c' ≤ a

/-- What a vector field's words let two blocks do: nothing, or sit apart. -/
structure VecWf (st : Store K) : Prop where
  /-- The top is above address `0`, which is no block. -/
  pos : 1 ≤ st.heapTop
  /-- A block lies below the top. -/
  fit : ∀ {k : K} (p : Ptr k) (v : Vec k), st.vword p v ≠ 0 → st.vend p v ≤ st.heapTop
  /-- The blocks of two different vector fields of live objects do not overlap. -/
  disj : ∀ {k k' : K} (p : Ptr k) (q : Ptr k') (v : Vec k) (w : Vec k'),
    (kindIdx k, p.raw, vindex v) ≠ (kindIdx k', q.raw, vindex w) →
    st.vword p v ≠ 0 → st.vword q w ≠ 0 →
    st.vend p v ≤ st.vword q w ∨ st.vend q w ≤ st.vword p v
  /-- The heap's free lists are lists of blocks that are apart from the live ones and from each
  other. Which blocks those are is not a function of the store a caller can write down — it is the
  history of its `vfree`s — so it is an existential, and every step below carries the witness on. -/
  freeEx : ∃ fl, FreeWf st fl

theorem vecWf_empty : VecWf (Store.empty (K := K)) := by
  have hv : ∀ {k : K} (p : Ptr k) (v : Vec k), (Store.empty (K := K)).vword p v = 0 := by
    intro k p v
    simp [Store.vword, alive_empty]
  have hhd : ∀ c, (Store.empty (K := K)).heapHead c = 0 := by
    intro c
    rw [heapHead_eq, heapTab_empty]
    exact Mem.read_empty _
  refine ⟨?_, fun p v h => absurd (hv p v) h, fun p q v w _ h => absurd (hv p v) h,
    ⟨fun _ => [], ?_, fun _ => List.nodup_nil, ?_, ?_, ?_⟩⟩
  · rw [heapTop_tab, heapTab_empty]
    exact Nat.le_refl _
  · intro c; rw [hhd c]; exact .nil
  · intro c a hm; exact absurd hm (by simp)
  · intro k p v c a h0 _; exact absurd (hv p v) h0
  · intro c a c' a' hm _ _; exact absurd hm (by simp)

/-- The free lists survive a step that leaves the heap's list heads alone, only grows the top, and
leaves the word at every free block's address as it was. Those three are what a `FreeList` and the
bounds read, so nothing else about the step matters. -/
theorem FreeWf.stepE {st st' : Store K} {fl : Nat → List Nat} (h : FreeWf st fl)
    (hhdr : ∀ c, st'.heapHead c = st.heapHead c) (hTop : st.heapTop ≤ st'.heapTop)
    (hrd : ∀ {c a : Nat}, a ∈ fl c → st'.heapRead a = st.heapRead a)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (he : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vend p v = st.vend p v) :
    FreeWf st' fl := by
  refine ⟨fun c => ?_, h.nodup, fun hm => ⟨(h.mem hm).1, Nat.le_trans (h.mem hm).2 hTop⟩, ?_,
    h.apart⟩
  · rw [hhdr c]
    exact (h.list c).of_read_eq fun s hs => hrd hs
  intro k p v c a hv hm
  · have hv' : st.vword p v ≠ 0 := by rw [hw p v hv]; exact hv
    rw [he p v hv, ← hw p v hv]
    exact h.live p v hv' hm

/-- `FreeWf.stepE` for a step after which every field reads the length it read: then a block's end
is where it was, which is all the `live` clause asks. -/
theorem FreeWf.step {st st' : Store K} {fl : Nat → List Nat} (h : FreeWf st fl)
    (hhdr : ∀ c, st'.heapHead c = st.heapHead c) (hTop : st.heapTop ≤ st'.heapTop)
    (hrd : ∀ {c a : Nat}, a ∈ fl c → st'.heapRead a = st.heapRead a)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (hl : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vlen p v = st.vlen p v) :
    FreeWf st' fl :=
  h.stepE hhdr hTop hrd hw fun p v hv => by
    simp only [Store.vend, Store.vsize, hl p v hv, hw p v hv]

/-- `FreeWf.step` for a step that does not touch the heap's table at all. -/
theorem FreeWf.congr {st st' : Store K} {fl : Nat → List Nat} (h : FreeWf st fl)
    (hh : st'.heapTab = st.heapTab)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (hl : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vlen p v = st.vlen p v) :
    FreeWf st' fl :=
  h.step (fun c => by simp only [heapHead_eq, hh])
    (by simp only [heapTop_tab, hh]; exact Nat.le_refl _)
    (fun _ => by simp only [heapRead_tab, hh]) hw hl

/-- The invariant survives a step that moves no block and moves no block's end. `fit` and `disj`
read `vword` and `vend` and nothing else, so a field whose block holds one element more — which is
what a push in place leaves — is covered too, as long as the class's room still ends where it did.
-/
theorem VecWf.congrE {st st' : Store K} (h : VecWf st) (hTop : st.heapTop ≤ st'.heapTop)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (he : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vend p v = st.vend p v)
    (hfree : ∃ fl, FreeWf st' fl) : VecWf st' := by
  refine ⟨Nat.le_trans h.pos hTop, fun p v hv => ?_, fun p q v w hk hp hq => ?_, hfree⟩
  · rw [he p v hv]
    exact Nat.le_trans (h.fit p v (by rw [hw p v hv]; exact hv)) hTop
  · have := h.disj p q v w hk (by rw [hw p v hp]; exact hp) (by rw [hw q w hq]; exact hq)
    rw [he p v hp, he q w hq, ← hw p v hp, ← hw q w hq]
    exact this

/-- `congrE` for a step after which every field reads the length it read: then a block's end is
where it was, and this is the congruence most steps use. -/
theorem VecWf.congr {st st' : Store K} (h : VecWf st) (hTop : st.heapTop ≤ st'.heapTop)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (hl : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vlen p v = st.vlen p v)
    (hfree : ∃ fl, FreeWf st' fl) : VecWf st' :=
  h.congrE hTop hw (fun p v hv => by
    simp only [Store.vend, Store.vsize, hl p v hv, hw p v hv]) hfree

/-- `congr` for a step that does not touch the heap's table: the free lists come along with no
argument of their own. -/
theorem VecWf.congrHeap {st st' : Store K} (h : VecWf st) (hh : st'.heapTab = st.heapTab)
    (hw : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st.vword p v = st'.vword p v)
    (hl : ∀ {k : K} (p : Ptr k) (v : Vec k), st'.vword p v ≠ 0 → st'.vlen p v = st.vlen p v) :
    VecWf st' :=
  h.congr (by simp only [heapTop_tab, hh]; exact Nat.le_refl _) hw hl
    (h.freeEx.imp fun _ hf => hf.congr hh hw hl)

/-! ### Allocation with empty vectors -/

/-- The slot a claim takes is never `0`, in any store. -/
theorem claimM_slot_ne_zero (hdr fld : Mem) (kd : Nat) : (claimM hdr fld kd).2.1 ≠ 0 := by
  unfold claimM
  dsimp only
  split
  · dsimp only
    split <;> omega
  · rename_i hh
    simpa using hh

theorem fld_allocW {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    (hwr : Safe fun m => wr m (baseOf (slotWidth k) (claimSlot (st.tab (cls k))))) :
    ((st.allocW k wr).2.tab (cls k)).fld =
      wr (st.tab (cls k)).fld (slotBase (slotWidth k) (st.allocW k wr).1.raw) := by
  rw [tab_allocW hw k hwr, ite_eq_left rfl, fst_allocW hw]
  unfold allocTabW
  rw [claim_eq (hw.tabs (cls k))]
  dsimp only
  rw [baseOf_claimSlot (hw.tabs (cls k))]

/-- `zeroVecs` with its first step unfolded, so that for a list the compiler knows to be empty
(a schema with no vector fields) the call disappears: `zeroVecs` is recursive and is not inlined. -/
@[inline] def zeroVecsI {k : K} (m : Mem) (base : Nat) (vs : List (Vec k)) : Mem :=
  match vs with
  | [] => m
  | v :: vs => zeroVecs (m.write (base + vindex v) 0) base vs

theorem zeroVecsI_eq {k : K} (m : Mem) (base : Nat) (vs : List (Vec k)) :
    zeroVecsI m base vs = zeroVecs m base vs := by
  cases vs <;> rfl

/-- The writer of an allocation that also empties the vector fields. -/
@[inline] def zeroW (k : K) (wr : Mem → Nat → Mem) : Mem → Nat → Mem :=
  fun m b => zeroVecsI (wr m b) b (vecs k)

/-- A new object of kind `k` with fields `init` and every vector field empty. -/
@[inline] def Store.allocZ (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store K :=
  st.allocW k (zeroW k fun m base => initFields (K := K) m base init (fields k))

theorem allocZ_eq (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    st.allocZ k init =
      st.allocW k (zeroW k fun m base => initFields (K := K) m base init (fields k)) := rfl

theorem safe_zeroVecs {k : K} {s : Nat} (hs : s ≠ 0) :
    ∀ vs : List (Vec k), Safe fun m => zeroVecs m (baseOf (slotWidth k) s) vs
  | [] => safe_id
  | v :: vs => by
    have h : baseOf (slotWidth k) s + vindex v ≠ 0 := by
      have := vindex_lt v
      have : 0 < s * slotWidth k := Nat.mul_pos (Nat.pos_of_ne_zero hs) (by omega)
      unfold baseOf; omega
    exact (safe_write h 0).comp (safe_zeroVecs hs vs)

/-- The claimed slot of a well-formed table is not `0`. -/
theorem claimSlot_ne_zero {t : Table} (h : TabWf t) : claimSlot t ≠ 0 := by
  have := next_pos h
  unfold claimSlot
  split
  · omega
  · rename_i hh; simpa using hh

theorem safe_zeroW {k : K} {s : Nat} (hs : s ≠ 0) {wr : Mem → Nat → Mem}
    (hwr : Safe fun m => wr m (baseOf (slotWidth k) s)) :
    Safe fun m => zeroW k wr m (baseOf (slotWidth k) s) := by
  simp only [zeroW, zeroVecsI_eq]
  exact hwr.comp (safe_zeroVecs hs _)

theorem allocZ_hdr (st : Store K) (k : K) (init : (f : Field k) → Ty f) (c : Fin numCls) :
    ((st.allocZ k init).2.tab c).hdr = ((st.alloc k init).2.tab c).hdr ∧
    ((st.allocZ k init).2.tab c).next = ((st.alloc k init).2.tab c).next ∧
    ((st.allocZ k init).2.tab c).freeHead = ((st.alloc k init).2.tab c).freeHead := by
  unfold Store.allocZ Store.alloc
  have hh : ∀ wr : Mem → Nat → Mem, (st.allocW k wr).2.hmem c =
      if cls k = c then (claimM (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)).2.2.1
      else st.hmem c := fun wr => hmem_allocW st k wr c
  have hs := claimM_slot_ne_zero (st.hmem (cls k)) (st.fmem (cls k)) (kindIdx k)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Store.tab, hh]
  · simp only [Store.tab, fmem_allocW]
    split
    · simp only [zeroW, zeroVecsI_eq]
      exact (safe_zeroVecs hs _ _).1
    · rfl
  · simp only [Store.tab, hh]

theorem allocZ_fst (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    (st.allocZ k init).1 = (st.alloc k init).1 := by
  unfold Store.allocZ Store.alloc
  rw [fst_allocW_raw, fst_allocW_raw]

theorem alive_allocZ (st : Store K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (q : Ptr k') :
    (st.allocZ k init).2.alive q = (st.alloc k init).2.alive q := by
  simp only [Store.alive_def, aliveRaw_eq, (allocZ_hdr st k init _).1]

theorem wf_allocZ {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    Wf (st.allocZ k init).2 := by
  refine ⟨fun c => ?_⟩
  obtain ⟨h1, h2, h3⟩ := allocZ_hdr st k init c
  exact tabWf_of_hdr ((wf_alloc h k init).tabs c) h1 h2 h3

theorem read_zeroVecs_out {k : K} (m : Mem) (base : Nat) (vs : List (Vec k)) (j : Nat)
    (h : ∀ v ∈ vs, j ≠ base + vindex v) : (zeroVecs m base vs).read j = m.read j := by
  induction vs generalizing m with
  | nil => rfl
  | cons v vs ih =>
    show (zeroVecs (m.write (base + vindex v) 0) base vs).read j = _
    rw [ih _ (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    exact Mem.read_write_of_ne _ _ (h v List.mem_cons_self)

theorem read_zeroVecs_in {k : K} (m : Mem) (base : Nat) (vs : List (Vec k)) (v : Vec k)
    (hv : v ∈ vs) : (zeroVecs m base vs).read (base + vindex v) = 0 := by
  induction vs generalizing m with
  | nil => exact absurd hv (by simp)
  | cons u us ih =>
    show (zeroVecs (m.write (base + vindex u) 0) base us).read _ = 0
    by_cases hin : v ∈ us
    · exact ih _ hin
    · have he : v = u := by
        rcases List.mem_cons.mp hv with he | hm
        · exact he
        · exact absurd hm hin
      subst he
      rw [read_zeroVecs_out _ _ _ _ (fun w hw hj => ?_)]
      · exact Mem.read_write_self _ _ _
      · exact hin (by rw [vindex_inj (Nat.add_left_cancel hj)]; exact hw)

/-- The words `allocZ` leaves, outside the new slot, are the old ones. -/
theorem read_fld_allocZ {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (c : Fin numCls) (j : Nat)
    (hj : c ≠ cls k ∨ ¬ (slotBase (slotWidth k) ((st.alloc k init).1).raw ≤ j ∧
      j < slotEnd (slotWidth k) ((st.alloc k init).1).raw)) :
    (((st.allocZ k init).2).tab c).fld.read j = (st.tab c).fld.read j := by
  by_cases hc : c = cls k
  · subst c
    have hj' := hj.resolve_left (fun h => h rfl)
    rw [allocZ_eq, fld_allocW hw k _ (safe_zeroW (claimSlot_ne_zero (hw.tabs (cls k)))
      (safe_initFields_slot (claimSlot_ne_zero (hw.tabs (cls k))) init _)), ← allocZ_eq, allocZ_fst]
    simp only [zeroW, zeroVecsI_eq]
    show (zeroVecs _ _ (vecs k)).read j = _
    rw [read_zeroVecs_out _ _ _ _ (fun v _ e => hj' ⟨by omega, ?_⟩)]
    · exact read_initFields_other (slotWidth k) _ init (fields k) j (fun f _ ⟨h1, h2⟩ => hj' (by
        have hfit := index_fit (K := K) f
        unfold off at h1 h2
        unfold slotEnd
        exact ⟨by omega, by omega⟩)) _
    · have := vindex_lt (K := K) v
      unfold slotEnd; omega
  · rw [allocZ_eq, tab_allocW_other _ _ _ _ (Ne.symm hc)]

/-- A new object's vector words are `0`. -/
theorem vword_allocZ_new {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (w : Vec k) : (st.allocZ k init).2.vword (st.allocZ k init).1 w = 0 := by
  simp only [vword_eq]
  by_cases ha : (st.allocZ k init).2.alive (st.allocZ k init).1 = true
  · rw [ite_eq_left ha]
    rw [allocZ_eq, fld_allocW hw k _ (safe_zeroW (claimSlot_ne_zero (hw.tabs (cls k)))
      (safe_initFields_slot (claimSlot_ne_zero (hw.tabs (cls k))) init _)), ← allocZ_eq]
    simp only [zeroW, zeroVecsI_eq]
    show (zeroVecs _ _ (vecs k)).read _ = 0
    exact read_zeroVecs_in _ _ _ w (mem_vecs w)
  · rw [ite_eq_right ha]

theorem vword_allocZ_other {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw) :
    (st.allocZ k init).2.vword q w = st.vword q w := by
  have ha : (st.allocZ k init).2.alive q = st.alive q := by
    rw [alive_allocZ]; exact alive_alloc_other hw k init q hne
  simp only [vword_eq]
  rw [ha]
  by_cases hq : st.alive q = true
  case neg => rw [ite_eq_right hq, ite_eq_right hq]
  rw [ite_eq_left hq, ite_eq_left hq]
  apply read_fld_allocZ hw k init
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  refine Or.inr fun ⟨h1, h2⟩ => ?_
  have hnew := (alloc_fresh hw k init).1
  have hv := vindex_lt w
  have hs := slot_eq_of_in_slot (x := q) (p := (st.alloc k init).1) hc hv
    (by simpa [off] using h1) (by simpa [off] using h2)
  have hqa : (st.alloc k init).2.alive q = true := by
    rw [alive_alloc_other hw k init q hne]; exact hq
  obtain ⟨hk, hr⟩ := eq_of_alive_same_slot hc hnew hqa hs
  exact hne.elim (· hk.symm) (· hr.symm)

theorem VecWf.allocZ {st : Store K} (hw : Wf st) (h : VecWf st) (k : K)
    (init : (f : Field k) → Ty f) : VecWf (st.allocZ k init).2 := by
  have hh : (st.allocZ k init).2.heapTab = st.heapTab := heapTab_allocW _ _ _
  have hr : ∀ a, (st.allocZ k init).2.heapRead a = st.heapRead a := by
    intro a; simp only [heapRead_tab, hh]
  have hw' : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.allocZ k init).2.vword q w ≠ 0 →
      st.vword q w = (st.allocZ k init).2.vword q w := by
    intro k' q w hv
    by_cases hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw
    · exact (vword_allocZ_other hw k init q w hne).symm
    · exfalso
      have hk : kindIdx k' = kindIdx k := Decidable.byContradiction fun hh => hne (Or.inl hh)
      have hr : q.raw = ((st.alloc k init).1).raw :=
        Decidable.byContradiction fun hh => hne (Or.inr hh)
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hqp : q = (st.allocZ _ init).1 := by
        rw [allocZ_fst]; exact congrArg Ptr.mk hr
      subst hqp
      exact hv (vword_allocZ_new hw _ init w)
  refine h.congrHeap hh hw' ?_
  intro k' q w hv
  simp only [Store.vlen, ← hw' q w hv, hr]

/-! ### The heap operations keep the invariant -/

theorem heapTop_mallocWrite' (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2.heapTop = st.heapTop + ws.size := heapTop_mallocWrite st ws

theorem vword_mallocWrite (st : Store K) (ws : Array Nat) {k : K} (p : Ptr k) (v : Vec k) :
    (st.mallocWrite ws).2.vword p v = st.vword p v :=
  vword_of_tabs (tab_mallocWrite st ws) p v

theorem vword_malloc (st : Store K) (n : Nat) {k : K} (p : Ptr k) (v : Vec k) :
    (st.malloc n).2.vword p v = st.vword p v :=
  vword_of_tabs (tab_malloc st n) p v

theorem VecWf.vword_lt {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (hv : st.vword p v ≠ 0) : st.vword p v < st.heapTop := by
  have := h.fit p v hv
  have := two_pow_szCls_pos (st.vsize p v)
  simp only [Store.vend] at *
  omega

theorem VecWf.mallocWrite {st : Store K} (h : VecWf st) (ws : Array Nat) :
    VecWf (st.mallocWrite ws).2 := by
  have hw : ∀ {k : K} (p : Ptr k) (v : Vec k), (st.mallocWrite ws).2.vword p v ≠ 0 →
      st.vword p v = (st.mallocWrite ws).2.vword p v :=
    fun p v _ => (vword_mallocWrite st ws p v).symm
  have hl : ∀ {k : K} (p : Ptr k) (v : Vec k), (st.mallocWrite ws).2.vword p v ≠ 0 →
      (st.mallocWrite ws).2.vlen p v = st.vlen p v := by
    intro k p v hv
    rw [vword_mallocWrite] at hv
    simp only [Store.vlen, vword_mallocWrite]
    by_cases h0 : st.vword p v = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      exact heapRead_mallocWrite_of_lt st ws (h.vword_lt p v h0)
  refine h.congr (heapTop_le_mallocWrite st ws) hw hl (h.freeEx.imp fun fl hf => hf.step
    (fun c => by simp only [heapHead_eq, heapTab_mallocWrite_eq])
    (heapTop_le_mallocWrite st ws) (fun {c a} hm => ?_) hw hl)
  have h1 := (hf.mem hm).2
  have h2 : 0 < 2 ^ c := Nat.two_pow_pos c
  exact heapRead_mallocWrite_of_lt st ws (by omega)

theorem VecWf.malloc {st : Store K} (h : VecWf st) (n : Nat) : VecWf (st.malloc n).2 := by
  have hw : ∀ {k : K} (p : Ptr k) (v : Vec k), (st.malloc n).2.vword p v ≠ 0 →
      st.vword p v = (st.malloc n).2.vword p v :=
    fun p v _ => (vword_malloc st n p v).symm
  have hl : ∀ {k : K} (p : Ptr k) (v : Vec k), (st.malloc n).2.vword p v ≠ 0 →
      (st.malloc n).2.vlen p v = st.vlen p v := by
    intro k p v _
    simp only [Store.vlen, vword_malloc, heapRead_malloc]
  exact h.congr (heapTop_le_malloc st n) hw hl (h.freeEx.imp fun fl hf => hf.step
    (fun c => by simp only [heapHead_eq, heapTab_malloc_eq])
    (heapTop_le_malloc st n) (fun _ => heapRead_malloc st n _) hw hl)

/-! ### Writing the words of an element -/

theorem tab_vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (c : Fin numCls) : (st.vset p v i x).tab c = st.tab c := by
  unfold Store.vset
  split
  · exact tab_modifyHeapMem _ _ _
  · rfl

theorem vword_vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    {k' : K} (q : Ptr k') (w : Vec k') : (st.vset p v i x).vword q w = st.vword q w :=
  vword_of_tabs (tab_vset st p v i x) q w

theorem heapTop_vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v) :
    (st.vset p v i x).heapTop = st.heapTop := by
  unfold Store.vset
  split
  · simp only [heapTop_tab, heapTab_modifyHeapMem]
  · rfl

/-- `vset` writes to the heap's memory and never to its free lists' heads. -/
theorem heapHead_vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (c : Nat) : (st.vset p v i x).heapHead c = st.heapHead c := by
  unfold Store.vset
  split
  · simp only [heapHead_eq, heapTab_modifyHeapMem]
  · rfl

/-- What the heap reads after `vset`: the element's words inside its range, the old words
outside. -/
theorem heapRead_vset (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (hi : i < st.vlen p v) (j : Nat) :
    (st.vset p v i x).heapRead j =
      if st.vword p v + 1 + i * (vcodec v).words ≤ j ∧
          j < st.vword p v + 1 + i * (vcodec v).words + (vcodec v).words then
        (if h : j - (st.vword p v + 1 + i * (vcodec v).words) < (vcodec v).words then
          (vcodec v).encN x ⟨_, h⟩ else 0)
      else st.heapRead j := by
  unfold Store.vset
  rw [ite_eq_left hi]
  simp only [heapRead_tab, heapTab_modifyHeapMem, read_writeFnAux]
  simp

theorem vlen_pos_of_lt {st : Store K} {k : K} {p : Ptr k} {v : Vec k} {i : Nat}
    (hi : i < st.vlen p v) : st.vword p v ≠ 0 := by
  intro h0
  simp [Store.vlen, h0] at hi

/-- The words of different elements of one block are different words. -/
theorem elem_ne {i j n s t : Nat} (hij : i ≠ j) (hs : s < n) (ht : t < n) :
    i * n + s ≠ j * n + t := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := Nat.mul_le_mul_right n (show i + 1 ≤ j from h)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right n (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this
    omega

/-- Element `i` lies inside the block, below `vend`. -/
theorem elem_le {i len n : Nat} (hi : i < len) : i * n + n ≤ len * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ len from hi)
  rw [Nat.succ_mul] at this
  omega

/-- A block holds at least its length word, so a block's range is not empty. -/
theorem vword_lt_vend (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    st.vword p v < st.vend p v := by
  have := two_pow_szCls_pos (st.vsize p v)
  simp only [Store.vend]
  omega

/-- The words element `i` of a vector writes lie inside its block: the class's room holds the
length word and every element. -/
theorem elem_in_block {st : Store K} {k : K} {p : Ptr k} {v : Vec k} {i : Nat}
    (hi : i < st.vlen p v) :
    st.vword p v + 1 + i * (vcodec v).words + (vcodec v).words ≤ st.vend p v := by
  have h1 := elem_le (n := (vcodec v).words) hi
  have h2 := le_two_pow_szCls (st.vsize p v)
  simp only [Store.vend, Store.vsize] at *
  omega

/-- Two vector fields with one key have one block address, in every store. -/
theorem key_eq_vword {k k' : K} {p : Ptr k} {q : Ptr k'} {v : Vec k} {w : Vec k'}
    (h : (kindIdx k, p.raw, vindex v) = (kindIdx k', q.raw, vindex w)) (st : Store K) :
    st.vword p v = st.vword q w := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : k = k' := kindIdx_inj h1
  subst e
  have : p = q := by cases p; cases q; simp_all
  subst this
  have : v = w := vindex_inj h3
  subst this
  rfl

theorem VecWf.vset {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (i : Nat)
    (x : VecTy v) : VecWf (st.vset p v i x) := by
  by_cases hi : i < st.vlen p v
  case neg => unfold Store.vset; rw [ite_eq_right hi]; exact h
  have hpv := vlen_pos_of_lt hi
  have hbl : st.vend p v ≤ st.heapTop := h.fit p v hpv
  -- The element's words lie inside `p`'s block, which the invariant keeps apart from everything.
  have helem := elem_in_block hi
  have hwd : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vset p v i x).vword q w ≠ 0 →
      st.vword q w = (st.vset p v i x).vword q w :=
    fun q w _ => (vword_vset st p v i x q w).symm
  -- Outside the element's own words, nothing changed.
  have hout : ∀ j, (j < st.vword p v + 1 + i * (vcodec v).words ∨
      st.vword p v + 1 + i * (vcodec v).words + (vcodec v).words ≤ j) →
      (st.vset p v i x).heapRead j = st.heapRead j := by
    intro j hj
    rw [heapRead_vset st p v i x hi, ite_eq_right (by omega)]
  have hlen : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vset p v i x).vword q w ≠ 0 →
      (st.vset p v i x).vlen q w = st.vlen q w := by
    intro k' q w hq
    rw [vword_vset] at hq
    simp only [Store.vlen, vword_vset]
    by_cases h0 : st.vword q w = 0
    · simp [h0]
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hk : (kindIdx k, p.raw, vindex v) = (kindIdx k', q.raw, vindex w)
    · have he := key_eq_vword hk st
      exact hout _ (Or.inl (by omega))
    · rcases h.disj p q v w hk hpv h0 with hd | hd
      · exact hout _ (Or.inr (by omega))
      · have : st.vword q w < st.vend q w := by
          have := two_pow_szCls_pos (st.vsize q w)
          simp only [Store.vend]; omega
        exact hout _ (Or.inl (by omega))
  refine h.congr (by rw [heapTop_vset]; exact Nat.le_refl _) hwd hlen
    (h.freeEx.imp fun fl hf => hf.step
      (heapHead_vset st p v i x)
      (by rw [heapTop_vset]; exact Nat.le_refl _) (fun {c a} hm => ?_) hwd hlen)
  rcases hf.live p v hpv hm with hd | hd
  · exact hout _ (Or.inr (by omega))
  · have := Nat.two_pow_pos c
    exact hout _ (Or.inl (by omega))

/-! ### Writing a block address into a slot -/

theorem hdr_setVword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) (c : Fin numCls) :
    ((st.setVword p v a).tab c).hdr = (st.tab c).hdr := by
  unfold Store.setVword Store.setVwordU
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  rw [ite_eq_left hp, hdr_modifyFld]

theorem alive_setVword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) {k' : K}
    (q : Ptr k') : (st.setVword p v a).alive q = st.alive q := by
  simp only [Store.alive_def, aliveRaw_eq, hdr_setVword]

theorem tab_setVword_next (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) :
    (st.setVword p v a).heapTab = st.heapTab := by
  unfold Store.setVword Store.setVwordU
  split
  · exact heapTab_modifyFld _ _ _
  · rfl

/-- A write of a block address changes no other word of any slot. -/
theorem read_setVword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat)
    (hp : st.alive p) {k' : K} (q : Ptr k') (j : Nat) (hj : j < slotWidth k') (hq : st.alive q)
    (hne : (kindIdx k', q.raw, j) ≠ (kindIdx k, p.raw, vindex v)) :
    ((st.setVword p v a).tab (cls k')).fld.read (slotBase (slotWidth k') q.raw + j) =
      (st.tab (cls k')).fld.read (slotBase (slotWidth k') q.raw + j) := by
  unfold Store.setVword Store.setVwordU
  rw [ite_eq_left hp]
  by_cases hc : cls k' = cls k
  case neg => rw [tab_modifyFld_other st (cls k) (cls k') (fun e => hc e.symm) _]
  have h0 : slotBase (slotWidth k') q.raw + j ≠ 0 :=
    field_addr_ne_zero (k := k') (Store.slot_ne_zero_of_alive hq) hj
  rw [hc, read_fld_tab _ _ h0, read_fld_tab _ _ h0, fmem_modifyFld_self]
  apply Mem.read_write_of_ne
  intro e
  have hvl := vindex_lt v
  obtain ⟨hs, hb1, hb2⟩ := slot_eq_of_window (x := q) (p := p) hc hj (b := vindex v) (n := 1)
    (by omega) (by simp only [off]; omega) (by simp only [off]; omega)
  obtain ⟨hk, hr⟩ := eq_of_alive_same_slot hc hp hq hs
  have hj' : j = vindex v := by omega
  exact hne (by rw [← hk, ← hr, hj'])

theorem vword_setVword_other (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.setVword p v a).vword q w = st.vword q w := by
  simp only [vword_eq]
  rw [alive_setVword]
  by_cases hq : st.alive q = true
  case neg => rw [ite_eq_right hq, ite_eq_right hq]
  rw [ite_eq_left hq, ite_eq_left hq]
  by_cases hp : st.alive p = true
  case neg => unfold Store.setVword; rw [ite_eq_right hp]
  exact read_setVword st p v a hp q _ (vindex_lt w) hq hne

theorem vword_setVword_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat)
    (hp : st.alive p) : (st.setVword p v a).vword p v = a := by
  simp only [vword_eq]
  rw [alive_setVword, ite_eq_left hp]
  unfold Store.setVword Store.setVwordU
  rw [ite_eq_left hp, read_fld_tab _ _ (field_addr_ne_zero (k := k)
    (Store.slot_ne_zero_of_alive hp) (vindex_lt v)), fmem_modifyFld_self]
  exact Mem.read_write_self _ _ _

/-- A data field reads as before a block address is written. -/
theorem get_setVword (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) {k' : K}
    (q : Ptr k') (g : Field k') : (st.setVword p v a).get q g = st.get q g := by
  simp only [Store.get_eq, alive_setVword]
  by_cases hq : st.alive q = true
  case neg => rw [ite_eq_right hq, ite_eq_right hq]
  rw [ite_eq_left hq, ite_eq_left hq]
  by_cases hp : st.alive p = true
  case neg => unfold Store.setVword; rw [ite_eq_right hp]
  congr 1
  funext i
  unfold readF
  refine read_setVword st p v a hp q _ ?_ hq ?_
  · have := index_fit (K := K) g
    have := i.isLt
    omega
  · intro e
    simp only [Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have hkk : k' = k := kindIdx_inj h1
    subst hkk
    exact vindex_ne g v i.val i.isLt h3

/-! ### A block made at the top -/

theorem size_blockWords {α : Type} (c : FieldCodec α) (arr : Array α) :
    (blockWords c arr).size = 1 + arr.size * c.words := by
  simp [blockWords]

theorem blockWords_zero {α : Type} (c : FieldCodec α) (arr : Array α) (h : 0 < (blockWords c arr).size) :
    (blockWords c arr)[0]'h = arr.size := by
  simp [blockWords]

theorem blockWords_elem {α : Type} (c : FieldCodec α) (arr : Array α) {i t : Nat}
    (hi : i < arr.size) (ht : t < c.words)
    (h : 1 + i * c.words + t < (blockWords c arr).size) :
    (blockWords c arr)[1 + i * c.words + t]'h = c.encN arr[i] ⟨t, ht⟩ := by
  have hn : 0 < c.words := by omega
  have e1 : (1 + i * c.words + t - 1) = t + i * c.words := by omega
  have e2 : (t + i * c.words) / c.words = i := by
    rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ht]; omega
  have e3 : (t + i * c.words) % c.words = t := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [blockWords, Array.getElem_ofFn, e1, e2, e3]
  rw [dite_eq_left (by omega)]
  have : (1 + i * c.words + t) ≠ 0 := by omega
  simp only [this, ite_false]

theorem key_eq_vend {k k' : K} {p : Ptr k} {q : Ptr k'} {v : Vec k} {w : Vec k'}
    (h : (kindIdx k, p.raw, vindex v) = (kindIdx k', q.raw, vindex w)) (st : Store K) :
    st.vend p v = st.vend q w := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : k = k' := kindIdx_inj h1
  subst e
  have : p = q := by cases p; cases q; simp_all
  subst this
  have : v = w := vindex_inj h3
  subst this
  rfl

/-- What the invariant needs to know about a block the size-class allocator has just handed out:
where it is, that it has room below the new top, and that it is apart from every block a vector
field holds and from every block that is still free.

`st` is the store before and `st'` the store after, `a` is the block and `s` its class's room, and
`fl` is the free lists with the block taken off, when it came off one. Everything here is about the
state before the block's address is written into a slot, so no field mentions the field the block is
for.

The two cases of `vmalloc` meet here. A block grown at the top is apart from everything because
everything else — live or free — ends at or below the old top. A block reused from a free list is
apart from everything because it *was* a free block, and the invariant already said so; turning it
from free to live moves it between two buckets of one invariant and asks for no new argument. -/
structure Handout (st st' : Store K) (fl : Nat → List Nat) (a s : Nat) : Prop where
  /-- The block is a block: address `0` is none. -/
  ne_zero : a ≠ 0
  /-- Its class's room lies below the new top. -/
  room : a + s ≤ st'.heapTop
  /-- The top never falls. -/
  grows : st.heapTop ≤ st'.heapTop
  /-- The block is apart from the block of every vector field. -/
  live : ∀ {k : K} (q : Ptr k) (x : Vec k), st.vword q x ≠ 0 →
    a + s ≤ st.vword q x ∨ st.vend q x ≤ a
  /-- The block is apart from every block that is still free. -/
  free : ∀ {c a' : Nat}, a' ∈ fl c → a + s ≤ a' ∨ a' + 2 ^ c ≤ a
  /-- The lists the new store's heads thread are `fl`. -/
  list : ∀ c, FreeList st'.heapTab.fld (st'.heapHead c) (fl c)
  nodup : ∀ c, (fl c).Nodup
  mem : ∀ {c a' : Nat}, a' ∈ fl c → a' ≠ 0 ∧ a' + 2 ^ c ≤ st'.heapTop
  /-- A block still free is apart from the block of every vector field. -/
  freeLive : ∀ {k : K} (q : Ptr k) (x : Vec k) {c a' : Nat}, st.vword q x ≠ 0 → a' ∈ fl c →
    st.vend q x ≤ a' ∨ a' + 2 ^ c ≤ st.vword q x
  apart : ∀ {c a' c' a'' : Nat}, a' ∈ fl c → a'' ∈ fl c' → (c, a') ≠ (c', a'') →
    a' + 2 ^ c ≤ a'' ∨ a'' + 2 ^ c' ≤ a'
  /-- Outside the block, every word of the heap reads as it did. -/
  reads : ∀ j, (j < a ∨ a + s ≤ j) → st'.heapRead j = st.heapRead j

/-- A `Handout` says nothing about the slots, so writing the block's address into one keeps it. -/
theorem Handout.congr {st st' st'' : Store K} {fl : Nat → List Nat} {a s : Nat}
    (hd : Handout st st' fl a s) (hh : st''.heapTab = st'.heapTab) : Handout st st'' fl a s where
  ne_zero := hd.ne_zero
  room := by simp only [heapTop_tab, hh]; exact hd.room
  grows := by simp only [heapTop_tab, hh]; exact hd.grows
  live := hd.live
  free := hd.free
  list c := by simpa only [heapHead_eq, hh] using hd.list c
  nodup := hd.nodup
  mem hm := by simp only [heapTop_tab, hh]; exact hd.mem hm
  freeLive := hd.freeLive
  apart := hd.apart
  reads j hj := by simp only [heapRead_tab, hh]; exact hd.reads j hj

/-- Case (a): a block grown at the top. It is apart from everything because everything else — a
block a field holds, a block still free — ends at or below the old top, and the free lists are
untouched. -/
theorem handout_grow {st st' : Store K} {fl : Nat → List Nat} (h : VecWf st) (hf : FreeWf st fl)
    {a s : Nat} (ha : a = st.heapTop) (hsp : 0 < s) (htop : st'.heapTop = st.heapTop + s)
    (hhd : ∀ d, st'.heapHead d = st.heapHead d)
    (hrd : ∀ j, (j < a ∨ a + s ≤ j) → st'.heapRead j = st.heapRead j) :
    Handout st st' fl a s where
  ne_zero := by have := h.pos; omega
  room := by omega
  grows := by omega
  live q x hq := Or.inr (by rw [ha]; exact h.fit q x hq)
  free hm := Or.inr (by have := (hf.mem hm).2; omega)
  list d := by
    rw [hhd d]
    refine (hf.list d).of_read_eq fun t ht => hrd t (Or.inl ?_)
    have := (hf.mem ht).2
    have := Nat.two_pow_pos d
    omega
  nodup := hf.nodup
  mem hm := ⟨(hf.mem hm).1, by have := (hf.mem hm).2; omega⟩
  freeLive := hf.live
  apart := hf.apart
  reads := hrd

/-- Case (b): a block that comes off the free list of class `c`, where it was the first. It needs
no new disjointness argument at all — the invariant already said it was apart from every live block
and from every other free block; all that changes is which list it is on. -/
theorem handout_reuse {st st' : Store K} {fl : Nat → List Nat} (hf : FreeWf st fl)
    {c a s : Nat} {rest : List Nat} (hfc : fl c = a :: rest) (hs : s = 2 ^ c)
    (htop : st'.heapTop = st.heapTop)
    (hhd : ∀ d, st'.heapHead d = if d = c then linkOf (st.heapRead a) else st.heapHead d)
    (hrd : ∀ j, (j < a ∨ a + s ≤ j) → st'.heapRead j = st.heapRead j) :
    Handout st st' (fun d => if d = c then rest else fl d) a s := by
  have hmemc : a ∈ fl c := by rw [hfc]; exact List.mem_cons_self
  have hnd : a ∉ rest := (List.nodup_cons.mp (hfc ▸ hf.nodup c)).1
  -- A block on one of the new lists is on one of the old ones, and is not the block handed out.
  have hsub : ∀ {d a' : Nat}, a' ∈ (if d = c then rest else fl d) →
      a' ∈ fl d ∧ (d, a') ≠ (c, a) := by
    intro d a' hm
    by_cases hd : d = c
    · subst hd
      rw [ite_eq_left rfl] at hm
      refine ⟨by rw [hfc]; exact List.mem_cons_of_mem _ hm, fun e => hnd ?_⟩
      have : a' = a := congrArg (fun t => t.2) e
      rw [← this]; exact hm
    · rw [ite_eq_right hd] at hm
      exact ⟨hm, fun e => hd (congrArg Prod.fst e)⟩
  have hapart : ∀ {d a' : Nat}, a' ∈ (if d = c then rest else fl d) →
      a + s ≤ a' ∨ a' + 2 ^ d ≤ a := by
    intro d a' hm
    obtain ⟨hm', hne⟩ := hsub hm
    rw [hs]
    exact hf.apart hmemc hm' (fun e => hne e.symm)
  refine ⟨(hf.mem hmemc).1, ?_, by omega, fun q x hq => ?_, hapart, fun d => ?_, fun d => ?_,
    fun hm => ?_, ?_, fun hm1 hm2 hne => hf.apart (hsub hm1).1 (hsub hm2).1 hne, hrd⟩
  · have := (hf.mem hmemc).2; omega
  · rw [hs]; exact (hf.live q x hq hmemc).symm
  · rw [hhd d]
    by_cases hd : d = c
    · subst hd
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine (((hfc ▸ hf.list d).head_eq).2.2).of_read_eq fun t ht => hrd t ?_
      have := hapart (d := d) (a' := t) (by rw [ite_eq_left rfl]; exact ht)
      omega
    · rw [ite_eq_right hd, ite_eq_right hd]
      refine (hf.list d).of_read_eq fun t ht => hrd t ?_
      have := hf.apart hmemc ht (fun e => hd (congrArg Prod.fst e).symm)
      have := Nat.two_pow_pos d
      omega
  · by_cases hd : d = c
    · subst hd; rw [ite_eq_left rfl]; exact (List.nodup_cons.mp (hfc ▸ hf.nodup d)).2
    · rw [ite_eq_right hd]; exact hf.nodup d
  · exact ⟨(hf.mem (hsub hm).1).1, by have := (hf.mem (hsub hm).1).2; omega⟩
  · intro k q x d a' hq hm
    exact hf.live q x hq (hsub hm).1

/-- The one genuinely new lemma of the size-class allocator: whichever branch `vmallocFn` takes,
the block it hands out comes with a `Handout`. -/
theorem vmallocFn_handout {st : Store K} (h : VecWf st) {fl : Nat → List Nat} (hf : FreeWf st fl)
    (n : Nat) (w : Nat → Nat) :
    ∃ fl', Handout st (st.vmallocFn n w).2 fl' (st.vmallocFn n w).1 (2 ^ szCls n) := by
  have hn := le_two_pow_szCls n
  have hp := two_pow_szCls_pos n
  by_cases hc : st.heapHead (szCls n) = 0
  · obtain ⟨ha, htop, hhd, hrd⟩ := vmallocFn_grow st n w hc
    refine ⟨fl, handout_grow h hf ha hp (by omega) hhd (fun j hj => ?_)⟩
    rw [hrd j, ite_eq_right (by omega)]
  · obtain ⟨ha, htop, hhd, hrd⟩ := vmallocFn_reuse st n w hc
    obtain ⟨rest, hfc⟩ : ∃ rest, fl (szCls n) = st.heapHead (szCls n) :: rest := by
      cases hfl : fl (szCls n) with
      | nil => exact absurd ((hf.list (szCls n)).head_zero_iff.mpr hfl) hc
      | cons t rest =>
        have hh : FreeList st.heapTab.fld (st.heapHead (szCls n)) (t :: rest) :=
          hfl ▸ hf.list (szCls n)
        exact ⟨rest, by rw [hh.head_eq.1]⟩
    refine ⟨_, ha ▸ handout_reuse hf hfc rfl htop (fun d => by rw [hhd d]) (fun j hj => ?_)⟩
    rw [hrd j, ite_eq_right (by omega)]

/-- The invariant after a block `vmalloc` handed out has been written into a vector field's slot
word: `(p, v)` holds the new block and every other field holds what it held. -/
theorem VecWf.fresh {st st2 : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    {fl : Nat → List Nat} {a s : Nat} (hd : Handout st st2 fl a s)
    (hv2 : st2.vword p v = a) (hs : st2.vend p v = a + s)
    (hw : ∀ {k' : K} (q : Ptr k') (w : Vec k'),
      (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) →
      st2.vword q w = st.vword q w)
    (hl : ∀ {k' : K} (q : Ptr k') (w : Vec k'),
      (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) →
      st2.vlen q w = st.vlen q w) : VecWf st2 := by
  -- A pair other than `(p, v)` keeps its block, which ends below the old top.
  have hother : ∀ {k' : K} (q : Ptr k') (w : Vec k'),
      (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) →
      st2.vword q w ≠ 0 → st2.vend q w = st.vend q w ∧ st.vend q w ≤ st.heapTop ∧
        st.vword q w ≠ 0 := by
    intro k' q w hk h0
    have h0' : st.vword q w ≠ 0 := by rw [← hw q w hk]; exact h0
    exact ⟨by simp only [Store.vend, Store.vsize, hw q w hk, hl q w hk], h.fit q w h0', h0'⟩
  have hself : ∀ {k' : K} (q : Ptr k') (w : Vec k'),
      (kindIdx k', q.raw, vindex w) = (kindIdx k, p.raw, vindex v) →
      st2.vword q w = a ∧ st2.vend q w = a + s := by
    intro k' q w hk
    exact ⟨(key_eq_vword hk st2).trans hv2, (key_eq_vend hk st2).trans hs⟩
  refine ⟨Nat.le_trans h.pos hd.grows, fun {k'} q w hq => ?_,
    fun {k1 k2} q q' w w' hk h1 h2 => ?_, ⟨fl, fun c => hd.list c, hd.nodup, hd.mem,
      fun {k'} q w c a' hq hm => ?_, hd.apart⟩⟩
  · by_cases hk : (kindIdx k', q.raw, vindex w) = (kindIdx k, p.raw, vindex v)
    · rw [(hself q w hk).2]; exact hd.room
    · have := hother q w hk hq
      have := hd.grows
      omega
  · by_cases hk1 : (kindIdx k1, q.raw, vindex w) = (kindIdx k, p.raw, vindex v)
    · have e1 := hself q w hk1
      have hk2 : (kindIdx k2, q'.raw, vindex w') ≠ (kindIdx k, p.raw, vindex v) :=
        fun e2 => hk (hk1.trans e2.symm)
      have o2 := hother q' w' hk2 h2
      rcases hd.live q' w' o2.2.2 with hdj | hdj
      · left; rw [e1.2, hw q' w' hk2]; exact hdj
      · right; rw [e1.1, o2.1]; exact hdj
    · by_cases hk2 : (kindIdx k2, q'.raw, vindex w') = (kindIdx k, p.raw, vindex v)
      · have e2 := hself q' w' hk2
        have o1 := hother q w hk1 h1
        rcases hd.live q w o1.2.2 with hdj | hdj
        · right; rw [e2.2, hw q w hk1]; exact hdj
        · left; rw [e2.1, o1.1]; exact hdj
      · have o1 := hother q w hk1 h1
        have o2 := hother q' w' hk2 h2
        rw [o1.1, o2.1, hw q w hk1, hw q' w' hk2]
        exact h.disj q q' w w' hk o1.2.2 o2.2.2
  -- The free lists: the new block against them, and every other field's block against them.
  · by_cases hk : (kindIdx k', q.raw, vindex w) = (kindIdx k, p.raw, vindex v)
    · have e := hself q w hk
      rw [e.1, e.2]
      exact hd.free hm
    · have o := hother q w hk hq
      rw [o.1, hw q w hk]
      exact hd.freeLive q w o.2.2 hm

/-! ### Giving a block back, and taking a new one

`vclear` empties a vector field and gives its block back to the heap; `vnew` is `vclear` and then a
block of the size-class allocator, so a vector replaced by one of its own class keeps its place.
Both are classified the way the section above asks. `vclear` relabels a block the invariant already
tracked, from live to free, which asks for no new disjointness argument — only for the fact that the
block was not free already, which "a live block is apart from every free one" gives. `vnew`'s
allocation is the `Handout`.
-/

theorem vword_setVword_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.setVword p v 0).vword p v = 0 := by
  by_cases hp : st.alive p = true
  · exact vword_setVword_self st p v 0 hp
  · unfold Store.setVword Store.vword
    rw [ite_eq_right hp, ite_eq_right hp]

theorem heapTab_setVword_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.setVword p v 0).heapTab = st.heapTab := tab_setVword_next st p v 0

/-- A field that holds a block belongs to a live object: a dead object's `vword` is `0`. This is
what lets a caller that has just read a non-zero address write the slot with `setVwordU`. -/
theorem alive_of_vword_ne_zero {st : Store K} {k : K} {p : Ptr k} {v : Vec k}
    (h : st.vword p v ≠ 0) : st.alive p = true := by
  by_cases hp : st.alive p = true
  · exact hp
  · exact absurd (show st.vword p v = 0 by simp only [vword_eq]; exact ite_eq_right hp) h

/-- Writing a word the slot already holds changes nothing. -/
theorem setVwordU_of_read_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {a : Nat}
    (h : (st.fmem (cls k)).read (slotBase (slotWidth k) p.raw + vindex v) = a) :
    st.setVwordU p v a = st :=
  modifyFld_id_of st (cls k) _ (Mem.write_eq_self _ h)

/-- Zeroing the word of a field that has no block changes nothing. -/
theorem setVword_of_vword_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k)
    (h : st.vword p v = 0) : st.setVword p v 0 = st := by
  unfold Store.setVword
  by_cases hp : st.alive p = true
  · rw [ite_eq_left hp]
    refine setVwordU_of_read_eq st p v ?_
    unfold Store.vword at h
    rwa [ite_eq_left hp] at h
  · exact ite_eq_right hp

/-- A field that still has a block after another's word was zeroed had the same one before. -/
theorem setVword_zero_vword_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k')
    (w : Vec k') (hq : (st.setVword p v 0).vword q w ≠ 0) :
    st.vword q w = (st.setVword p v 0).vword q w := by
  by_cases hk : (kindIdx k', q.raw, vindex w) = (kindIdx k, p.raw, vindex v)
  · exact absurd ((key_eq_vword hk (st.setVword p v 0)).trans (vword_setVword_zero st p v)) hq
  · exact (vword_setVword_other st p v 0 q w hk).symm

theorem setVword_zero_vlen_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k')
    (w : Vec k') (hq : (st.setVword p v 0).vword q w ≠ 0) :
    (st.setVword p v 0).vlen q w = st.vlen q w := by
  simp only [Store.vlen, ← setVword_zero_vword_eq st p v q w hq, heapRead_tab,
    heapTab_setVword_zero]

theorem FreeWf.setVword_zero {st : Store K} {fl : Nat → List Nat} (hf : FreeWf st fl) {k : K}
    (p : Ptr k) (v : Vec k) : FreeWf (st.setVword p v 0) fl :=
  hf.congr (heapTab_setVword_zero st p v) (setVword_zero_vword_eq st p v)
    (setVword_zero_vlen_eq st p v)

/-- Emptying a vector field keeps the invariant: nothing but that field's word changes, and it
becomes `0`, which is no block. -/
theorem VecWf.setVword_zero {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) :
    VecWf (st.setVword p v 0) :=
  h.congrHeap (heapTab_setVword_zero st p v) (setVword_zero_vword_eq st p v)
    (setVword_zero_vlen_eq st p v)

/-- Where `vfree` puts a block: at the front of its class's list, with the old head as its link.
The block must not be on a list already — for a block a vector field holds, that is what the
invariant's `live` clause gives. -/
theorem freeList_vfree {st : Store K} {fl : Nat → List Nat}
    (hl : ∀ c, FreeList st.heapTab.fld (st.heapHead c) (fl c)) {a n : Nat} (ha : a ≠ 0)
    (hnotin : ∀ c, a ∉ fl c) (c : Nat) :
    FreeList (st.vfree a n).heapTab.fld ((st.vfree a n).heapHead c)
      (if c = szCls n then a :: fl c else fl c) := by
  have he : (st.vfree a n).heapTab =
      ⟨st.heapTab.hdr.write (szCls n + 1) a,
        st.heapTab.fld.write a (deadHdr (st.heapHead (szCls n)) 0), st.heapTab.next,
        st.heapTab.freeHead⟩ := by
    refine (heapTab_modifyHeap st (heapSafe_vfreeT a n)).trans ?_
    simp only [Table.vfreeT, ha, ite_false, heapHead_eq]
  have hhd : (st.vfree a n).heapHead c = if c = szCls n then a else st.heapHead c := by
    simp only [heapHead_eq st, heapHead_eq (st.vfree a n), he, Mem.read_write,
      Nat.add_right_cancel_iff]
  have hfld : (st.vfree a n).heapTab.fld =
      st.heapTab.fld.write a (deadHdr (st.heapHead (szCls n)) 0) := by rw [he]
  have hw := (hl c).write_other a (deadHdr (st.heapHead (szCls n)) 0) (hnotin c)
  rw [hhd, hfld]
  by_cases hc : c = szCls n
  · subst hc
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine .cons ha ?_
    rw [Mem.read_write_self, linkOf_deadHdr (by omega)]
    exact hw
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact hw

/-- Membership in the free lists with one block pushed on class `C`'s. -/
theorem mem_pushList {fl : Nat → List Nat} {C a d a' : Nat}
    (hm : a' ∈ (if d = C then a :: fl d else fl d)) : (d = C ∧ a' = a) ∨ a' ∈ fl d := by
  by_cases hd : d = C
  · rw [ite_eq_left hd] at hm
    rcases List.mem_cons.mp hm with e | e
    · exact Or.inl ⟨hd, e⟩
    · exact Or.inr e
  · rw [ite_eq_right hd] at hm
    exact Or.inr hm

/-- `vclear`, as every law below reads it: zero the slot word, and give the block the field held
back to the heap. The definition that runs is the two branches of this — a field with no block is
left where it is, and one with a block has a live object, so neither reads the slot a second time —
and this is where the two are tied together. -/
theorem vclear_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    st.vclear p v = (st.setVword p v 0).vfree (st.vword p v) (st.vsize p v) := by
  show (if st.vword p v = 0 then st
      else (st.setVwordU p v 0).vfree (st.vword p v)
        (1 + (if st.vword p v = 0 then 0 else st.heapRead (st.vword p v)) * (vcodec v).words)) = _
  by_cases ha : st.vword p v = 0
  · rw [ite_eq_left ha, ha, vfree_zero, setVword_of_vword_zero st p v ha]
  rw [ite_eq_right ha]
  congr 1
  show _ = (if st.alive p then _ else st)
  rw [ite_eq_left (alive_of_vword_ne_zero ha)]

theorem tab_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (c : Fin numCls) :
    (st.vclear p v).tab c = (st.setVword p v 0).tab c := by
  rw [vclear_eq]; exact tab_vfree _ _ _ _

theorem alive_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k') :
    (st.vclear p v).alive q = st.alive q :=
  (alive_of_tabs (fun c => tab_vclear st p v c) q).trans (alive_setVword st p v 0 q)

theorem get_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k')
    (g : Field k') : (st.vclear p v).get q g = st.get q g :=
  (get_of_tabs (fun c => tab_vclear st p v c) q g).trans (get_setVword st p v 0 q g)

theorem vword_vclear_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.vclear p v).vword p v = 0 :=
  (vword_of_tabs (fun c => tab_vclear st p v c) p v).trans (vword_setVword_zero st p v)

theorem vword_vclear_other (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k')
    (w : Vec k') (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vclear p v).vword q w = st.vword q w :=
  (vword_of_tabs (fun c => tab_vclear st p v c) q w).trans
    (vword_setVword_other st p v 0 q w hne)

/-- `vclear` does not move the top. -/
theorem heapTop_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.vclear p v).heapTop = st.heapTop := by
  rw [vclear_eq]
  by_cases ha : st.vword p v = 0
  · rw [ha, vfree_zero]
    simp only [heapTop_tab, heapTab_setVword_zero]
  · rw [(vfree_eq (st.setVword p v 0) (st.vsize p v) ha).1]
    simp only [heapTop_tab, heapTab_setVword_zero]

/-- `vclear` writes one word, the link, and that word is the first of the block it gives back. -/
theorem heapRead_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {j : Nat}
    (hj : j ≠ st.vword p v) : (st.vclear p v).heapRead j = st.heapRead j := by
  rw [vclear_eq]
  by_cases ha : st.vword p v = 0
  · rw [ha, vfree_zero]
    simp only [heapRead_tab, heapTab_setVword_zero]
  · rw [(vfree_eq (st.setVword p v 0) (st.vsize p v) ha).2.2 j, ite_eq_right hj]
    simp only [heapRead_tab, heapTab_setVword_zero]

/-- A field other than the one cleared keeps its block, so it keeps its length. -/
theorem vlen_vclear_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vclear p v).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_vclear_other st p v q w hne]
  by_cases h0 : st.vword q w = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  refine heapRead_vclear st p v ?_
  by_cases hpv : st.vword p v = 0
  · rw [hpv]; exact h0
  have h1 := two_pow_szCls_pos (st.vsize p v)
  have h2 := two_pow_szCls_pos (st.vsize q w)
  have := h.disj p q v w (fun e => hne e.symm) hpv h0
  simp only [Store.vend] at this
  omega

/-- A field with a block after a `vclear` is not the field cleared, which had its word set to
`0`. -/
theorem vclear_key_ne {st : Store K} {k : K} (p : Ptr k) (v : Vec k) {k' : K} (q : Ptr k')
    (w : Vec k') (hq : (st.vclear p v).vword q w ≠ 0) :
    (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) := by
  intro hk
  exact hq ((key_eq_vword hk (st.vclear p v)).trans (vword_vclear_self st p v))

/-- Every field that has a block after a `vclear` had the same one before it. -/
theorem vclear_vword_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) {k' : K}
    (q : Ptr k') (w : Vec k') (hq : (st.vclear p v).vword q w ≠ 0) :
    st.vword q w = (st.vclear p v).vword q w :=
  (vword_vclear_other st p v q w (vclear_key_ne p v q w hq)).symm

/-- A block a vector field holds is on no free list: the invariant keeps a live block apart from
every free one, and a block does not sit apart from itself. -/
theorem FreeWf.not_mem {st : Store K} {fl : Nat → List Nat} (hf : FreeWf st fl) {k : K}
    (p : Ptr k) (v : Vec k) (ha : st.vword p v ≠ 0) (c : Nat) : st.vword p v ∉ fl c := by
  intro hm
  have h1 := Nat.two_pow_pos c
  have h2 := two_pow_szCls_pos (st.vsize p v)
  have h3 := hf.live p v ha hm
  simp only [Store.vend] at h3
  omega

/-- The free lists after a `vclear` that gives a block back: the block at the front of its class's
list, and every other list as it was.

`VecWf.vclear` is this and the congruence. The witness is written out rather than left inside
`VecWf`'s existential because `vmove` has to know which lists the block it moves is *not* on, and
after a `vclear` of the field it moves to, that is this list and no other. -/
theorem FreeWf.vclear {st : Store K} {fl : Nat → List Nat} (h : VecWf st) (hf : FreeWf st fl)
    {k : K} (p : Ptr k) (v : Vec k) (ha : st.vword p v ≠ 0) :
    FreeWf (st.vclear p v)
      (fun c => if c = szCls (st.vsize p v) then st.vword p v :: fl c else fl c) := by
  have hfit := h.fit p v ha
  have hpc := two_pow_szCls_pos (st.vsize p v)
  have hnotin : ∀ c, st.vword p v ∉ fl c := hf.not_mem p v ha
  have hw : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      st.vword q w = (st.vclear p v).vword q w := fun q w hq => vclear_vword_eq st p v q w hq
  have hkey : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) :=
    fun q w hq => vclear_key_ne p v q w hq
  have hl : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      (st.vclear p v).vlen q w = st.vlen q w :=
    fun q w hq => vlen_vclear_other h p v q w (hkey q w hq)
  have hend : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      (st.vclear p v).vend q w = st.vend q w := by
    intro k' q w hq
    simp only [Store.vend, Store.vsize, hl q w hq, ← hw q w hq]
  have hTop := heapTop_vclear st p v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The lists, with the block at the front of its class's.
    rw [vclear_eq]
    refine freeList_vfree (fun c => ?_) ha (fun c => hnotin c)
    simpa only [heapHead_eq, heapTab_setVword_zero] using hf.list c
  · intro c
    by_cases hc : c = szCls (st.vsize p v)
    · subst hc; rw [ite_eq_left rfl]; exact List.nodup_cons.mpr ⟨hnotin _, hf.nodup _⟩
    · rw [ite_eq_right hc]; exact hf.nodup c
  · intro c a hm
    rw [hTop]
    rcases mem_pushList hm with ⟨hc, he⟩ | hm'
    · subst hc; subst he; exact ⟨ha, by simp only [Store.vend] at hfit; omega⟩
    · exact ⟨(hf.mem hm').1, (hf.mem hm').2⟩
  · intro k' q w c a hq hm
    have h0 : st.vword q w ≠ 0 := by rw [hw q w hq]; exact hq
    rw [hend q w hq, ← hw q w hq]
    rcases mem_pushList hm with ⟨hc, he⟩ | hm'
    · subst hc; subst he
      have := h.disj p q v w (fun e => hkey q w hq e.symm) ha h0
      simp only [Store.vend] at this ⊢
      omega
    · exact hf.live q w h0 hm'
  · intro c a c' a' hm hm' hcc
    rcases mem_pushList hm with ⟨hc, he⟩ | hm1 <;> rcases mem_pushList hm' with ⟨hd, hg⟩ | hm2
    · exact absurd (by rw [hc, he, hd, hg]) hcc
    · subst hc; subst he
      have := hf.live p v ha hm2
      simp only [Store.vend] at this ⊢
      omega
    · subst hd; subst hg
      have := hf.live p v ha hm1
      simp only [Store.vend] at this ⊢
      omega
    · exact hf.apart hm1 hm2 hcc

/-- The free lists after *any* `vclear`: the lists it had, and at most the block it gave back,
which is on the list of its own class. This is the form `vmove` reads, which needs no more than
"the block I am moving is on none of these". -/
theorem FreeWf.vclear' {st : Store K} {fl : Nat → List Nat} (h : VecWf st) (hf : FreeWf st fl)
    {k : K} (p : Ptr k) (v : Vec k) :
    ∃ fl', FreeWf (st.vclear p v) fl' ∧
      ∀ {c a : Nat}, a ∈ fl' c → a ∈ fl c ∨ (a = st.vword p v ∧ c = szCls (st.vsize p v)) := by
  by_cases ha : st.vword p v = 0
  · refine ⟨fl, ?_, fun hm => Or.inl hm⟩
    rw [vclear_eq, ha, vfree_zero]
    exact hf.setVword_zero p v
  · refine ⟨_, hf.vclear h p v ha, fun hm => ?_⟩
    rcases mem_pushList hm with ⟨hc, he⟩ | hm'
    · exact Or.inr ⟨he, hc⟩
    · exact Or.inl hm'

theorem VecWf.vclear {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) :
    VecWf (st.vclear p v) := by
  have h1 : VecWf (st.setVword p v 0) := h.setVword_zero p v
  by_cases ha : st.vword p v = 0
  case pos => rw [vclear_eq, ha, vfree_zero]; exact h1
  obtain ⟨fl, hf⟩ := h.freeEx
  have hw : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      st.vword q w = (st.vclear p v).vword q w := fun q w hq => vclear_vword_eq st p v q w hq
  have hkey : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vclear p v).vword q w ≠ 0 →
      (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) :=
    fun q w hq => vclear_key_ne p v q w hq
  have hTop := heapTop_vclear st p v
  exact h.congr (by omega) hw
    (fun q w hq => vlen_vclear_other h p v q w (hkey q w hq)) ⟨_, hf.vclear h p v ha⟩

/-! #### Every vector field of one object

`vclearList` is `vclear` over a list of fields, `vclearAll` is that over `vecs k` — every vector
field of a kind — and `freeObj` is what freeing an object does: the blocks back, then the slot.

Each fact is the `vclear` fact iterated, by induction over the list, with the invariant carried
along by `VecWf.vclear` where the step needs one. The list is not asked to be free of repeats: a
field cleared twice has `vword` `0` the second time, and `vclear` of no block changes nothing.
-/

theorem vclearList_nil (st : Store K) {k : K} (p : Ptr k) : st.vclearList p [] = st := rfl

theorem vclearList_cons (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (vs : List (Vec k)) :
    st.vclearList p (v :: vs) = (st.vclear p v).vclearList p vs := rfl

theorem vclearListI_eq (st : Store K) {k : K} (p : Ptr k) (vs : List (Vec k)) :
    st.vclearListI p vs = st.vclearList p vs := by
  cases vs <;> rfl

theorem vclearAll_eq (st : Store K) {k : K} (p : Ptr k) :
    st.vclearAll p = st.vclearList p (vecs k) := vclearListI_eq st p (vecs k)

theorem freeObj_eq (st : Store K) {k : K} (p : Ptr k) :
    st.freeObj p = (st.vclearList p (vecs k)).free p := by
  show (st.vclearAll p).free p = _
  rw [vclearAll_eq]

/-- Clearing a vector field leaves every header alone: it writes one slot word, a vector's, and one
heap word, the link. -/
theorem hdr_vclear (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (c : Fin numCls) :
    ((st.vclear p v).tab c).hdr = (st.tab c).hdr := by
  rw [tab_vclear]; exact hdr_setVword st p v 0 c

theorem hdr_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K) (c : Fin numCls),
      ((st.vclearList p vs).tab c).hdr = ((st.tab c)).hdr
  | [], _, _ => rfl
  | v :: vs, st, c => (hdr_vclearList p vs _ c).trans (hdr_vclear st p v c)

theorem alive_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K) {k' : K} (q : Ptr k'),
      (st.vclearList p vs).alive q = st.alive q
  | [], _, _, _ => rfl
  | v :: vs, st, _, q => (alive_vclearList p vs _ q).trans (alive_vclear st p v q)

theorem get_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K) {k' : K} (q : Ptr k') (g : Field k'),
      (st.vclearList p vs).get q g = st.get q g
  | [], _, _, _, _ => rfl
  | v :: vs, st, _, q, g => (get_vclearList p vs _ q g).trans (get_vclear st p v q g)

theorem freed_vclearList {k k' : K} (p : Ptr k) (q : Ptr k') (vs : List (Vec k)) {st : Store K}
    (h : Freed st q) : Freed (st.vclearList p vs) q := by
  unfold Freed at h ⊢
  rw [hdr_vclearList]
  exact h

theorem heapTop_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K), (st.vclearList p vs).heapTop = st.heapTop
  | [], _ => rfl
  | v :: vs, st => (heapTop_vclearList p vs _).trans (heapTop_vclear st p v)

theorem vword_vclearList_other {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K) {k' : K} (q : Ptr k') (w : Vec k'),
      (∀ v ∈ vs, (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) →
      (st.vclearList p vs).vword q w = st.vword q w
  | [], _, _, _, _, _ => rfl
  | v :: vs, st, _, q, w, hne =>
      (vword_vclearList_other p vs _ q w
        (fun u hu => hne u (List.mem_cons_of_mem _ hu))).trans
        (vword_vclear_other st p v q w (hne v List.mem_cons_self))

/-- `vclear` of a field with no block changes nothing at all. -/
theorem vclear_of_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (h : st.vword p v = 0) :
    st.vclear p v = st.setVword p v 0 := by
  rw [vclear_eq, h, vfree_zero]

/-- Every heap word but the first of each block `p` holds reads as it did: `vclear` writes one heap
word per block it gives back, the link, at the block's own address. -/
theorem heapRead_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) (st : Store K) {j : Nat},
      (∀ v ∈ vs, st.vword p v ≠ 0 → j ≠ st.vword p v) →
      (st.vclearList p vs).heapRead j = st.heapRead j
  | [], _, _, _ => rfl
  | v :: vs, st, j, hj => by
    have hstep : (st.vclear p v).heapRead j = st.heapRead j := by
      by_cases h0 : st.vword p v = 0
      · rw [vclear_of_zero st p v h0]
        simp only [heapRead_tab, heapTab_setVword_zero]
      · exact heapRead_vclear st p v (hj v List.mem_cons_self h0)
    rw [vclearList_cons, heapRead_vclearList p vs (st.vclear p v) (fun u hu h0 => ?_), hstep]
    by_cases hk : vindex u = vindex v
    · exact absurd ((key_eq_vword
        (show (kindIdx k, p.raw, vindex u) = (kindIdx k, p.raw, vindex v) by rw [hk])
        (st.vclear p v)).trans (vword_vclear_self st p v)) h0
    · rw [vword_vclear_other st p v p u (fun e => hk (congrArg (fun t => t.2.2) e))] at h0 ⊢
      exact hj u (List.mem_cons_of_mem _ hu) h0

theorem vclearList_singleton (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    st.vclearList p [v] = st.vclear p v := rfl

/-- A word inside another field's block reads as it did after a `vclear`: the invariant keeps the
block the link was written into apart from this one. -/
theorem heapRead_vclear_of_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hq : st.vword q w ≠ 0) {j : Nat} (hj1 : st.vword q w ≤ j) (hj2 : j < st.vend q w) :
    (st.vclear p v).heapRead j = st.heapRead j := by
  refine heapRead_vclear st p v ?_
  by_cases hpv : st.vword p v = 0
  · rw [hpv]; have := Nat.pos_of_ne_zero hq; omega
  · have hdj := h.disj p q v w (fun e => hne e.symm) hpv hq
    have := vword_lt_vend st p v
    omega

theorem heapRead_vclearList_of_other {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) {st : Store K}, VecWf st → ∀ {k' : K} (q : Ptr k') (w : Vec k'),
      (∀ v ∈ vs, (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) →
      st.vword q w ≠ 0 → ∀ {j : Nat}, st.vword q w ≤ j → j < st.vend q w →
      (st.vclearList p vs).heapRead j = st.heapRead j
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | v :: vs, st, h, _, q, w, hne, hq, j, hj1, hj2 => by
    have hkv := hne v List.mem_cons_self
    have hw : (st.vclear p v).vword q w = st.vword q w := vword_vclear_other st p v q w hkv
    have hl : (st.vclear p v).vlen q w = st.vlen q w := vlen_vclear_other h p v q w hkv
    have hend : (st.vclear p v).vend q w = st.vend q w := by
      simp only [Store.vend, Store.vsize, hw, hl]
    rw [vclearList_cons,
      heapRead_vclearList_of_other p vs (h.vclear p v) q w
        (fun u hu => hne u (List.mem_cons_of_mem _ hu)) (by rw [hw]; exact hq)
        (by rw [hw]; exact hj1) (by rw [hend]; exact hj2)]
    exact heapRead_vclear_of_other h p v q w hkv hq hj1 hj2

theorem vlen_vclearList_other {k : K} (p : Ptr k) (vs : List (Vec k)) {st : Store K} (h : VecWf st)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : ∀ v ∈ vs, (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vclearList p vs).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_vclearList_other p vs st q w hne]
  by_cases h0 : st.vword q w = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  exact heapRead_vclearList_of_other p vs h q w hne h0 (Nat.le_refl _) (vword_lt_vend st q w)

theorem vget_vclearList_other {k : K} (p : Ptr k) (vs : List (Vec k)) {st : Store K} (h : VecWf st)
    {k' : K} (q : Ptr k') (w : Vec k') (i : Nat) (hi : i < st.vlen q w)
    (hne : ∀ v ∈ vs, (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vclearList p vs).vget q w i = st.vget q w i := by
  unfold Store.vget
  rw [vword_vclearList_other p vs st q w hne]
  congr 1
  funext t
  have hqw := vlen_pos_of_lt hi
  have hel := elem_in_block (st := st) (p := q) (v := w) hi
  have := t.isLt
  exact heapRead_vclearList_of_other p vs h q w hne hqw (by omega) (by omega)

theorem vget_vclear_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    {k' : K} (q : Ptr k') (w : Vec k') (i : Nat) (hi : i < st.vlen q w)
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vclear p v).vget q w i = st.vget q w i := by
  rw [← vclearList_singleton st p v]
  exact vget_vclearList_other p [v] h q w i hi (fun u hu => by
    rw [List.mem_singleton.mp hu]; exact hne)

/-- Clearing every vector field of one object keeps the invariant: one `VecWf.vclear` per field. -/
theorem VecWf.vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) {st : Store K}, VecWf st → VecWf (st.vclearList p vs)
  | [], _, h => h
  | v :: vs, _, h => VecWf.vclearList p vs (h.vclear p v)

theorem VecWf.vclearAll {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) :
    VecWf (st.vclearAll p) := by
  rw [vclearAll_eq]; exact VecWf.vclearList p (vecs k) h

/-- Two vector fields of two different objects never have one key. -/
theorem vkey_ne_of_ptr_ne {k k' : K} {p : Ptr k} {q : Ptr k'} (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) (v : Vec k) :
    (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v) := by
  intro e
  simp only [Prod.mk.injEq] at e
  exact hne.elim (· e.1) (· e.2.1)

/-- `ws` are a block's words: the first is the length and the rest are exactly that many elements,
each `wd` words wide.

This is what ties the room a block is taken for — the class of `ws.size` — to the room `vend`
reads back, which is computed from the length word the block holds. Every law about `vnewWords`
that mentions `vend` asks for it, and `blockWords` and `vpush`'s `pushWords` both satisfy it. -/
def IsBlock (ws : Array Nat) (wd : Nat) : Prop := ws.size = 1 + ws.getD 0 0 * wd

theorem IsBlock.size_pos {ws : Array Nat} {wd : Nat} (h : IsBlock ws wd) : 0 < ws.size := by
  rw [h]; omega

theorem getD_zero {ws : Array Nat} (h : 0 < ws.size) : ws.getD 0 0 = ws[0]'h := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

theorem isBlock_blockWords {α : Type} (c : FieldCodec α) (arr : Array α) :
    IsBlock (blockWords c arr) c.words := by
  have h : 0 < (blockWords c arr).size := by rw [size_blockWords]; omega
  show (blockWords c arr).size = 1 + (blockWords c arr).getD 0 0 * c.words
  rw [getD_zero h, blockWords_zero c arr h, size_blockWords]

/-- The block `vnewWords` gives the field: `vclear` first, and then a block of the size-class
allocator, which may be the one `vclear` just gave back. -/
def vnewBlockW (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat) : Nat × Store K :=
  (st.vclear p v).vmallocWrite ws

/-- The block `vnew` gives the field: the one `vnewBlockW` gives for the words of `arr`. -/
def vnewBlock (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v)) :
    Nat × Store K :=
  vnewBlockW st p v (blockWords (vcodec v) arr)

theorem vnewWords_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)
    (hp : st.alive p) :
    st.vnewWords p v ws = (vnewBlockW st p v ws).2.setVword p v (vnewBlockW st p v ws).1 := by
  unfold Store.vnewWords vnewBlockW
  rw [ite_eq_left hp]

/-- `vnew` is `vnewWords` of the words of `arr`; `Store.lean` writes the body out for the
compiler's sake, and this is the equation that makes every law below a law about `vnewWords`. -/
theorem vnew_eq_vnewWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) : st.vnew p v arr = st.vnewWords p v (blockWords (vcodec v) arr) := rfl

theorem vnew_eq (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : st.alive p) :
    st.vnew p v arr = (vnewBlock st p v arr).2.setVword p v (vnewBlock st p v arr).1 :=
  vnewWords_eq st p v _ hp

section VnewFacts
variable {st : Store K} {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)

theorem alive_vnewWords {k' : K} (q : Ptr k') : (st.vnewWords p v ws).alive q = st.alive q := by
  by_cases hp : st.alive p = true
  · rw [vnewWords_eq st p v ws hp, alive_setVword]
    exact (alive_of_tabs (tab_vmallocWrite _ _) q).trans (alive_vclear st p v q)
  · unfold Store.vnewWords; rw [ite_eq_right hp]

theorem get_vnewWords {k' : K} (q : Ptr k') (g : Field k') :
    (st.vnewWords p v ws).get q g = st.get q g := by
  by_cases hp : st.alive p = true
  · rw [vnewWords_eq st p v ws hp, get_setVword]
    exact (get_of_tabs (tab_vmallocWrite _ _) q g).trans (get_vclear st p v q g)
  · unfold Store.vnewWords; rw [ite_eq_right hp]

theorem tab_vnewWords (c : Fin numCls) :
    (st.vnewWords p v ws).tab c = st.tab c ∨ st.alive p = true := by
  by_cases hp : st.alive p = true
  · exact Or.inr hp
  · left; unfold Store.vnewWords; rw [ite_eq_right hp]

end VnewFacts

section VnewFacts
variable {st : Store K} {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))

theorem alive_vnew {k' : K} (q : Ptr k') : (st.vnew p v arr).alive q = st.alive q :=
  alive_vnewWords p v _ q

theorem get_vnew {k' : K} (q : Ptr k') (g : Field k') :
    (st.vnew p v arr).get q g = st.get q g := get_vnewWords p v _ q g

theorem tab_vnew (c : Fin numCls) : (st.vnew p v arr).tab c = st.tab c ∨ st.alive p = true :=
  tab_vnewWords p v _ c

end VnewFacts

theorem heapTop_vnewWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)
    (hp : st.alive p) : (st.vnewWords p v ws).heapTop = (vnewBlockW st p v ws).2.heapTop := by
  rw [vnewWords_eq st p v ws hp]
  simp only [heapTop_tab, tab_setVword_next]

theorem heapRead_vnewWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)
    (hp : st.alive p) (j : Nat) :
    (st.vnewWords p v ws).heapRead j = (vnewBlockW st p v ws).2.heapRead j := by
  rw [vnewWords_eq st p v ws hp]
  simp only [heapRead_tab, tab_setVword_next]

theorem vword_vnewWords_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)
    (hp : st.alive p) : (st.vnewWords p v ws).vword p v = (vnewBlockW st p v ws).1 := by
  rw [vnewWords_eq st p v ws hp]
  refine vword_setVword_self _ p v _ ?_
  exact ((alive_of_tabs (tab_vmallocWrite _ _) p).trans (alive_vclear st p v p)).trans hp

theorem vword_vnewWords_other (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (ws : Array Nat)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vnewWords p v ws).vword q w = st.vword q w := by
  by_cases hp : st.alive p = true
  · rw [vnewWords_eq st p v ws hp, vword_setVword_other _ p v _ q w hne]
    exact (vword_of_tabs (tab_vmallocWrite _ _) q w).trans (vword_vclear_other st p v q w hne)
  · unfold Store.vnewWords; rw [ite_eq_right hp]

theorem heapTop_vnew (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : st.alive p) : (st.vnew p v arr).heapTop = (vnewBlock st p v arr).2.heapTop :=
  heapTop_vnewWords st p v _ hp

theorem heapRead_vnew (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : st.alive p) (j : Nat) :
    (st.vnew p v arr).heapRead j = (vnewBlock st p v arr).2.heapRead j :=
  heapRead_vnewWords st p v _ hp j

theorem vword_vnew_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : st.alive p) : (st.vnew p v arr).vword p v = (vnewBlock st p v arr).1 :=
  vword_vnewWords_self st p v _ hp

theorem vword_vnew_other (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vnew p v arr).vword q w = st.vword q w :=
  vword_vnewWords_other st p v _ q w hne

/-- The block a new vector is given, with everything the invariant says about it. The store it is
handed out from is `st.vclear p v` — the old block is already back on its list, which is what lets
a vector replaced by one of its own class land in the same place. -/
theorem vnewWords_handout {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) :
    ∃ fl, Handout (st.vclear p v) (vnewBlockW st p v ws).2 fl (vnewBlockW st p v ws).1
      (2 ^ szCls ws.size) :=
  (h.vclear p v).freeEx.elim fun _ hf => vmallocFn_handout (h.vclear p v) hf _ _

theorem vnew_handout {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) :
    ∃ fl, Handout (st.vclear p v) (vnewBlock st p v arr).2 fl (vnewBlock st p v arr).1
      (2 ^ szCls (blockWords (vcodec v) arr).size) :=
  vnewWords_handout h p v _

/-- Word `i` of the block the new vector was given. -/
theorem heapRead_vnewWords_block (st : Store K) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) {i : Nat} (hi : i < ws.size) :
    (st.vnewWords p v ws).heapRead ((vnewBlockW st p v ws).1 + i) = ws[i] := by
  rw [heapRead_vnewWords st p v ws hp]
  exact heapRead_vmallocWrite_block (st.vclear p v) ws hi

theorem heapRead_vnew_block (st : Store K) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) {i : Nat}
    (hi : i < (blockWords (vcodec v) arr).size) :
    (st.vnew p v arr).heapRead ((vnewBlock st p v arr).1 + i) =
      (blockWords (vcodec v) arr)[i] :=
  heapRead_vnewWords_block st p v _ hp hi

/-- The length a new vector reads back: the first of the words it was given. -/
theorem vlen_vnewWords_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) (hs : 0 < ws.size) :
    (st.vnewWords p v ws).vlen p v = ws[0]'hs := by
  obtain ⟨fl, hd⟩ := vnewWords_handout h p v ws
  have hr := heapRead_vnewWords_block st p v ws hp hs
  rw [Nat.add_zero] at hr
  simp only [Store.vlen, vword_vnewWords_self st p v ws hp, ite_eq_right hd.ne_zero]
  exact hr

theorem vlen_vnew_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) : (st.vnew p v arr).vlen p v = arr.size := by
  have hb : 0 < (blockWords (vcodec v) arr).size := by rw [size_blockWords]; omega
  rw [show st.vnew p v arr = st.vnewWords p v (blockWords (vcodec v) arr) from rfl,
    vlen_vnewWords_self h p v _ hp hb, blockWords_zero _ _ hb]

/-- A vector that has just been replaced has a block, whatever its length: the block holds the
length word even when there is no element. -/
theorem vword_vnewWords_ne_zero {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) : (st.vnewWords p v ws).vword p v ≠ 0 := by
  obtain ⟨_, hd⟩ := vnewWords_handout h p v ws
  rw [vword_vnewWords_self st p v ws hp]
  exact hd.ne_zero

theorem vword_vnew_ne_zero {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) : (st.vnew p v arr).vword p v ≠ 0 :=
  vword_vnewWords_ne_zero h p v _ hp

/-- The new block's room: the class of the words it holds, which is what `vend` computes — and
which is the same number only because `ws` is a block's words, length first. -/
theorem vend_vnewWords_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) (hb : IsBlock ws (vcodec v).words) :
    (st.vnewWords p v ws).vend p v = (vnewBlockW st p v ws).1 + 2 ^ szCls ws.size := by
  have hs := hb.size_pos
  simp only [Store.vend, Store.vsize, vlen_vnewWords_self h p v ws hp hs,
    vword_vnewWords_self st p v ws hp]
  rw [show 1 + ws[0]'hs * (vcodec v).words = ws.size by rw [hb, getD_zero hs]]

theorem vend_vnew_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) :
    (st.vnew p v arr).vend p v =
      (vnewBlock st p v arr).1 + 2 ^ szCls (blockWords (vcodec v) arr).size :=
  vend_vnewWords_self h p v _ hp (isBlock_blockWords _ _)

/-- A vector replaced by one of its own size class lands in the block it just gave back, so the
heap does not grow. This is what the order buys: `vclear` puts the old block at the front of its
class's list, and the `vmalloc` that follows asks that same list for a block.

`hc` is "the same size class"; `h0` is "the field had a block", which a field of a live object has
after any `new` or `setXs`, empty array included — an empty vector is a block of one word. -/
theorem heapTop_vnewWords_of_class_eq {st : Store K} {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) (h0 : st.vword p v ≠ 0)
    (hc : szCls ws.size = szCls (st.vsize p v)) :
    (st.vnewWords p v ws).heapTop = st.heapTop := by
  -- The class's list is not empty after `vclear`: its head *is* the block just given back.
  have hhd : (st.vclear p v).heapHead (szCls ws.size) ≠ 0 := by
    rw [vclear_eq, (vfree_eq (st.setVword p v 0) (st.vsize p v) h0).2.1, ite_eq_left hc]
    exact h0
  rw [heapTop_vnewWords st p v ws hp]
  show ((st.vclear p v).vmallocWrite ws).2.heapTop = st.heapTop
  rw [vmallocWrite_eq, (vmallocFn_reuse _ _ _ hhd).2.1, heapTop_vclear]

theorem heapTop_vnew_of_class_eq {st : Store K} {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) (h0 : st.vword p v ≠ 0)
    (hc : szCls (blockWords (vcodec v) arr).size = szCls (st.vsize p v)) :
    (st.vnew p v arr).heapTop = st.heapTop :=
  heapTop_vnewWords_of_class_eq p v _ hp h0 hc

theorem VecWf.vnewWords {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hb : IsBlock ws (vcodec v).words) : VecWf (st.vnewWords p v ws) := by
  by_cases hp : st.alive p = true
  case neg => unfold Store.vnewWords; rw [ite_eq_right hp]; exact h
  have hcl : VecWf (st.vclear p v) := h.vclear p v
  obtain ⟨fl, hf⟩ := hcl.freeEx
  obtain ⟨fl', hd⟩ := vmallocFn_handout hcl hf ws.size (fun i => ws.getD i 0)
  -- `vnewBlockW` is that `vmallocFn`, and writing its address into the slot leaves the heap alone.
  have hblk : vnewBlockW st p v ws =
      (st.vclear p v).vmallocFn ws.size (fun i => ws.getD i 0) := rfl
  rw [← hblk] at hd
  have hcong : (st.vnewWords p v ws).heapTab = (vnewBlockW st p v ws).2.heapTab := by
    rw [vnewWords_eq st p v ws hp]; exact tab_setVword_next _ _ _ _
  refine hcl.fresh p v (hd.congr hcong) (vword_vnewWords_self st p v ws hp)
    (vend_vnewWords_self h p v ws hp hb)
    (fun q w hne => (vword_vnewWords_other st p v ws q w hne).trans
      (vword_vclear_other st p v q w hne).symm)
    (fun {k'} q w hne => ?_)
  · -- Another field's vector reads as it did before the block was made.
    have h0 : (st.vclear p v).vword q w = (st.vnewWords p v ws).vword q w :=
      ((vword_vnewWords_other st p v ws q w hne).trans
        (vword_vclear_other st p v q w hne).symm).symm
    simp only [Store.vlen, h0]
    by_cases hz : (st.vnewWords p v ws).vword q w = 0
    · simp [hz]
    rw [ite_eq_right hz, ite_eq_right hz, heapRead_vnewWords st p v ws hp]
    refine hd.reads _ ?_
    have hv : (st.vclear p v).vword q w ≠ 0 := by rw [h0]; exact hz
    have hsp := two_pow_szCls_pos (st.vsize p v)
    have hqp := two_pow_szCls_pos ((st.vclear p v).vsize q w)
    have hdl := hd.live q w hv
    have hlt : (st.vclear p v).vword q w < (st.vclear p v).vend q w := by
      simp only [Store.vend]; omega
    simp only [Store.vend] at hdl hlt ⊢
    omega

theorem VecWf.vnew {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) : VecWf (st.vnew p v arr) :=
  h.vnewWords p v _ (isBlock_blockWords _ _)

/-! ### Appending one element

`vpush` is one of two steps, and `szCls (vsize + words) = szCls vsize` picks between them.

**In place** is case (c) of the classification — a write inside a range the invariant already
tracks — with one wrinkle: one of the words written is the **length**, so `vsize`, and with it
`vend`, is computed from a different number afterwards. That condition is exactly the statement
that `vend` comes out where it was (`vend_vpushIn_self`), so `fit` and `disj` read what they read
before and `VecWf.congrE` carries them over; both the length word and the element's words lie
inside `[vword, vend)`, which is what keeps every other block and every free block clear of them.

**Moving** is `vnewWords` of `pushWords` — the old block's words with the length one more and the
new element after the last — so it is `vclear` and then a `Handout`, both of them above. The old
words are read from the store before `vclear` gives the block back, which is what lets the block
the push gives back be a block the push itself takes.
-/

theorem tab_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (c : Fin numCls) :
    (st.vpushIn p v x).tab c = st.tab c := tab_modifyHeapMem _ _ _

theorem vword_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) {k' : K}
    (q : Ptr k') (w : Vec k') : (st.vpushIn p v x).vword q w = st.vword q w :=
  vword_of_tabs (tab_vpushIn st p v x) q w

theorem alive_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) {k' : K}
    (q : Ptr k') : (st.vpushIn p v x).alive q = st.alive q :=
  alive_of_tabs (tab_vpushIn st p v x) q

theorem get_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) {k' : K}
    (q : Ptr k') (g : Field k') : (st.vpushIn p v x).get q g = st.get q g :=
  get_of_tabs (tab_vpushIn st p v x) q g

/-- A push in place does not move the top: it writes inside a block that is already there. -/
theorem heapTop_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    (st.vpushIn p v x).heapTop = st.heapTop := by
  simp only [Store.vpushIn, Store.vpushInAt, heapTop_tab, heapTab_modifyHeapMem]

theorem heapHead_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (c : Nat) :
    (st.vpushIn p v x).heapHead c = st.heapHead c := by
  simp only [Store.vpushIn, Store.vpushInAt, heapHead_eq, heapTab_modifyHeapMem]

/-- What the heap reads after a push in place: `x`'s words after the last element, the new length
at the block's first word, and every other word as it was. -/
theorem heapRead_vpushIn (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (j : Nat) :
    (st.vpushIn p v x).heapRead j =
      if st.vword p v + st.vsize p v ≤ j ∧
          j < st.vword p v + st.vsize p v + (vcodec v).words then
        elemWord (vcodec v) x (j - (st.vword p v + st.vsize p v))
      else if j = st.vword p v then st.vlen p v + 1
      else st.heapRead j := by
  simp only [Store.vpushIn, Store.vpushInAt, heapRead_tab, Store.vsize, heapTab_modifyHeapMem,
    read_writeFnAux, Nat.add_zero, Mem.read_write]
  rfl

theorem heapRead_vpushIn_len (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    (st.vpushIn p v x).heapRead (st.vword p v) = st.vlen p v + 1 := by
  have hn : 0 < st.vsize p v := by simp only [Store.vsize]; omega
  rw [heapRead_vpushIn, ite_eq_right (by omega), ite_eq_left rfl]

theorem heapRead_vpushIn_elem (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    {t : Nat} (ht : t < (vcodec v).words) :
    (st.vpushIn p v x).heapRead (st.vword p v + st.vsize p v + t) =
      (vcodec v).encN x ⟨t, ht⟩ := by
  rw [heapRead_vpushIn, ite_eq_left ⟨by omega, by omega⟩]
  simp only [elemWord, Nat.add_sub_cancel_left, dite_eq_left ht]

/-- Outside the block's first word and the words of the element appended, nothing changed. -/
theorem heapRead_vpushIn_of_out (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    {j : Nat} (h1 : j ≠ st.vword p v)
    (h2 : j < st.vword p v + st.vsize p v ∨
      st.vword p v + st.vsize p v + (vcodec v).words ≤ j) :
    (st.vpushIn p v x).heapRead j = st.heapRead j := by
  rw [heapRead_vpushIn, ite_eq_right (by omega), ite_eq_right h1]

theorem vlen_vpushIn_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0) : (st.vpushIn p v x).vlen p v = st.vlen p v + 1 := by
  have he : (st.vpushIn p v x).vlen p v = (st.vpushIn p v x).heapRead (st.vword p v) := by
    simp only [Store.vlen, vword_vpushIn, ite_eq_right ha]
  rw [he, heapRead_vpushIn_len]

theorem vsize_vpushIn_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0) :
    (st.vpushIn p v x).vsize p v = st.vsize p v + (vcodec v).words := by
  simp only [Store.vsize, vlen_vpushIn_self st p v x ha, Nat.succ_mul]
  omega

/-- **The condition is that the block's end does not move.** `vend` is the class's room above the
block, and the class is read off the length word the push has just raised; the room is the same
room exactly when the class is the same class, which is the test `vpush` makes. -/
theorem vend_vpushIn_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) :
    (st.vpushIn p v x).vend p v = st.vend p v := by
  simp only [Store.vend, vword_vpushIn, vsize_vpushIn_self st p v x ha, hc]

/-- The words a push in place writes are inside the block's room: that is what `hc` buys. -/
theorem vpushIn_in_block {st : Store K} {k : K} {p : Ptr k} {v : Vec k}
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) :
    st.vword p v + st.vsize p v + (vcodec v).words ≤ st.vend p v := by
  have hr := le_two_pow_szCls (st.vsize p v + (vcodec v).words)
  rw [hc] at hr
  simp only [Store.vend]
  omega

theorem vlen_vpushIn_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (x : VecTy v) (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) {k' : K} (q : Ptr k')
    (w : Vec k') (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vpushIn p v x).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_vpushIn]
  by_cases h0 : st.vword q w = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  have hroom := vpushIn_in_block hc
  have hlt := vword_lt_vend st q w
  have hltp := vword_lt_vend st p v
  rcases h.disj p q v w (fun e => hne e.symm) ha h0 with hd | hd
  · exact heapRead_vpushIn_of_out st p v x (by omega) (Or.inr (by omega))
  · exact heapRead_vpushIn_of_out st p v x (by omega) (Or.inl (by omega))

theorem VecWf.vpushIn {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) :
    VecWf (st.vpushIn p v x) := by
  have hroom := vpushIn_in_block (st := st) (p := p) (v := v) hc
  have hlt := vword_lt_vend st p v
  -- Outside `p`'s own block nothing changed, which is every word a free block or another field
  -- can read.
  have hout : ∀ j, (j < st.vword p v ∨ st.vend p v ≤ j) →
      (st.vpushIn p v x).heapRead j = st.heapRead j := by
    intro j hj
    exact heapRead_vpushIn_of_out st p v x (by omega) (by omega)
  have hw : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vpushIn p v x).vword q w ≠ 0 →
      st.vword q w = (st.vpushIn p v x).vword q w := fun q w _ => (vword_vpushIn st p v x q w).symm
  have he : ∀ {k' : K} (q : Ptr k') (w : Vec k'), (st.vpushIn p v x).vword q w ≠ 0 →
      (st.vpushIn p v x).vend q w = st.vend q w := by
    intro k' q w _
    by_cases hk : (kindIdx k', q.raw, vindex w) = (kindIdx k, p.raw, vindex v)
    · rw [key_eq_vend hk (st.vpushIn p v x), key_eq_vend hk st]
      exact vend_vpushIn_self st p v x ha hc
    · simp only [Store.vend, Store.vsize, vword_vpushIn,
        vlen_vpushIn_other h p v x ha hc q w hk]
  refine h.congrE (by rw [heapTop_vpushIn]; exact Nat.le_refl _) hw he
    (h.freeEx.imp fun fl hf => hf.stepE (heapHead_vpushIn st p v x)
      (by rw [heapTop_vpushIn]; exact Nat.le_refl _) (fun {c a} hm => ?_) hw he)
  rcases hf.live p v ha hm with hd | hd
  · exact hout _ (Or.inr (by omega))
  · have := Nat.two_pow_pos c
    exact hout _ (Or.inl (by omega))

/-! #### The words of the block a moving push makes -/

theorem size_pushWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    (st.pushWords p v x).size = st.vsize p v + (vcodec v).words := by
  simp [Store.pushWords]

theorem pushWords_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (h : 0 < (st.pushWords p v x).size) : (st.pushWords p v x)[0]'h = st.vlen p v + 1 := by
  simp [Store.pushWords]

theorem isBlock_pushWords (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    IsBlock (st.pushWords p v x) (vcodec v).words := by
  have hs : 0 < (st.pushWords p v x).size := by
    rw [size_pushWords]; simp only [Store.vsize]; omega
  show (st.pushWords p v x).size = 1 + (st.pushWords p v x).getD 0 0 * (vcodec v).words
  rw [getD_zero hs, pushWords_zero st p v x hs, size_pushWords]
  simp only [Store.vsize, Nat.succ_mul]
  omega

/-- A word of the old block, at the place it had. -/
theorem pushWords_old (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) {i : Nat}
    (hi : 0 < i) (hi2 : i < st.vsize p v) (h : i < (st.pushWords p v x).size) :
    (st.pushWords p v x)[i]'h = st.heapRead (st.vword p v + i) := by
  simp only [Store.pushWords, Array.getElem_ofFn]
  rw [ite_eq_right (show ¬ (i = 0) by omega), ite_eq_left hi2]

/-- A word of the element appended, after the last of the old ones. -/
theorem pushWords_elem (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) {t : Nat}
    (ht : t < (vcodec v).words) (h : st.vsize p v + t < (st.pushWords p v x).size) :
    (st.pushWords p v x)[st.vsize p v + t]'h = (vcodec v).encN x ⟨t, ht⟩ := by
  have hn : 0 < st.vsize p v := by simp only [Store.vsize]; omega
  simp only [Store.pushWords, Array.getElem_ofFn]
  rw [ite_eq_right (show ¬ (st.vsize p v + t = 0) by omega),
    ite_eq_right (show ¬ (st.vsize p v + t < st.vsize p v) by omega)]
  simp only [elemWord, Nat.add_sub_cancel_left, dite_eq_left ht]

/-! #### The two branches

`vpush`'s body reads the slot word once and the length word once and tests the room as an
inequality, so these two equations are where that form is tied back to the two numbers the
statements are about: `vlen_of_vword_ne_zero` for the length and `szCls_add_eq_iff` for the test.
Everything below reads the branches only through them. -/

/-- With a block there, the length is the block's first word — which is what `vpush` reads. -/
theorem vlen_of_vword_ne_zero (st : Store K) {k : K} (p : Ptr k) (v : Vec k)
    (ha : st.vword p v ≠ 0) : st.vlen p v = st.heapRead (st.vword p v) := by
  simp only [Store.vlen, ite_eq_right ha]

theorem vpush_eq_in (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) :
    st.vpush p v x = st.vpushIn p v x := by
  have hl : st.heapRead (st.vword p v) = st.vlen p v := (vlen_of_vword_ne_zero st p v ha).symm
  have hs : 1 + st.vlen p v * (vcodec v).words = st.vsize p v := rfl
  simp only [Store.vpush, Store.vpushIn, ite_eq_right ha, hl, hs, Nat.one_shiftLeft,
    ite_eq_left ((szCls_add_eq_iff _ _).mp hc)]

theorem vpush_eq_move (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hn : ¬ (st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v))) :
    st.vpush p v x = st.vnewWords p v (st.pushWords p v x) := by
  simp only [Store.vpush]
  by_cases ha : st.vword p v = 0
  · rw [ite_eq_left ha]
  have hl : st.heapRead (st.vword p v) = st.vlen p v := (vlen_of_vword_ne_zero st p v ha).symm
  have hs : 1 + st.vlen p v * (vcodec v).words = st.vsize p v := rfl
  simp only [ite_eq_right ha, hl, hs, Nat.one_shiftLeft]
  rw [ite_eq_right fun h => hn ⟨ha, (szCls_add_eq_iff _ _).mpr h⟩]

theorem VecWf.vpush {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    VecWf (st.vpush p v x) := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact h.vpushIn p v x hb.1 hb.2
  · rw [vpush_eq_move st p v x hb]
    exact h.vnewWords p v _ (isBlock_pushWords st p v x)

/-! ### Moving a vector from one field to another

`vmove` allocates nothing: it is the relabel case twice. `vclear` of the field the vector arrives
at gives that field's own block back; the field the vector leaves has its word set to `0`; and then
the address goes into the arriving field's word.

That last write is the one place in the design where a block changes the field that owns it, and
`disj` is a statement per field, so it needs an argument of its own. It has one: between the two
writes the block belongs to **no** field — the field it left reads `0` and the field it arrives at
reads `0` too — so what is left to say about it is that it is apart from every block a field does
hold and from every block that is free, which is exactly `Handout`, and `VecWf.fresh` then writes
it into the slot. Nothing is handed out by an allocator here, so the `Handout` is from the middle
store to itself and its `reads` clause is `rfl`.

The one thing the middle store cannot be asked is *which* lists the block is not on: that is why
`FreeWf.vclear` writes its witness down.
-/

/-- The store `vmove` writes the moved address into: the arriving field's own block given back and
the leaving field's word zeroed. -/
abbrev vmoveMid (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k') :
    Store K := (st.vclear q w).setVword p v 0

theorem vmove_eq (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : VMovable st p v q w) :
    st.vmove p v q w = (vmoveMid st p v q w).setVword q w (st.vword p v) := by
  unfold Store.vmove vmoveMid
  rw [ite_eq_left h]

theorem vmove_of_not (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : ¬ VMovable st p v q w) : st.vmove p v q w = st := by
  unfold Store.vmove
  rw [ite_eq_right h]

section VmoveFacts
variable (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')

theorem heapTab_vmoveMid : (vmoveMid st p v q w).heapTab = (st.vclear q w).heapTab :=
  heapTab_setVword_zero (st.vclear q w) p v

theorem alive_vmoveMid {k'' : K} (x : Ptr k'') : (vmoveMid st p v q w).alive x = st.alive x :=
  (alive_setVword (st.vclear q w) p v 0 x).trans (alive_vclear st q w x)

theorem get_vmoveMid {k'' : K} (x : Ptr k'') (g : Field k'') :
    (vmoveMid st p v q w).get x g = st.get x g :=
  (get_setVword (st.vclear q w) p v 0 x g).trans (get_vclear st q w x g)

theorem heapTop_vmoveMid : (vmoveMid st p v q w).heapTop = st.heapTop := by
  simp only [heapTop_tab, heapTab_vmoveMid]
  exact heapTop_vclear st q w

theorem vword_vmoveMid_src : (vmoveMid st p v q w).vword p v = 0 :=
  vword_setVword_zero (st.vclear q w) p v

theorem vword_vmoveMid_tgt (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (vmoveMid st p v q w).vword q w = 0 :=
  (vword_setVword_other (st.vclear q w) p v 0 q w hne).trans (vword_vclear_self st q w)

theorem vword_vmoveMid_other {k'' : K} (x : Ptr k'') (y : Vec k'')
    (h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v))
    (h2 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k', q.raw, vindex w)) :
    (vmoveMid st p v q w).vword x y = st.vword x y :=
  (vword_setVword_other (st.vclear q w) p v 0 x y h1).trans (vword_vclear_other st q w x y h2)

end VmoveFacts

/-- A field that has a block in the middle store is neither of the two the move touches, so it
holds what it held, as much of the heap as it reads reads as it did, and its block ends where it
did. -/
theorem vmoveMid_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') {k'' : K} (x : Ptr k'') (y : Vec k'')
    (hx : (vmoveMid st p v q w).vword x y ≠ 0) :
    (vmoveMid st p v q w).vword x y = st.vword x y ∧
      (vmoveMid st p v q w).vlen x y = st.vlen x y ∧
      (vmoveMid st p v q w).vend x y = st.vend x y := by
  have h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v) := by
    intro e
    exact hx ((key_eq_vword e (vmoveMid st p v q w)).trans (vword_vmoveMid_src st p v q w))
  have h2 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k', q.raw, vindex w) := by
    intro e
    exact hx ((key_eq_vword e (vmoveMid st p v q w)).trans (vword_vmoveMid_tgt st p v q w
      (fun e2 => hx ((key_eq_vword (e.trans e2) (vmoveMid st p v q w)).trans
        (vword_vmoveMid_src st p v q w)))))
  have hwd := vword_vmoveMid_other st p v q w x y h1 h2
  have hl : (vmoveMid st p v q w).vlen x y = st.vlen x y := by
    refine (setVword_zero_vlen_eq (st.vclear q w) p v x y hx).trans ?_
    exact vlen_vclear_other h q w x y h2
  exact ⟨hwd, hl, by simp only [Store.vend, Store.vsize, hwd, hl]⟩

theorem VecWf.vmove_mid {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') : VecWf (vmoveMid st p v q w) := (h.vclear q w).setVword_zero p v

/-- A word inside the block being moved reads as it did. The only word a `vmove` writes to the
heap is the link into the block the arriving field gave back, and the invariant keeps that block
apart from the one that is moving. -/
theorem heapRead_vmoveMid_block {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k')
    (hkey : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (ha : st.vword p v ≠ 0) {j : Nat} (hj1 : st.vword p v ≤ j) (hj2 : j < st.vend p v) :
    (vmoveMid st p v q w).heapRead j = st.heapRead j := by
  have e1 : (vmoveMid st p v q w).heapRead j = (st.vclear q w).heapRead j := by
    simp only [heapRead_tab, heapTab_vmoveMid]
  rw [e1]
  refine heapRead_vclear st q w ?_
  by_cases hqw : st.vword q w = 0
  · rw [hqw]; have := Nat.pos_of_ne_zero ha; omega
  · have := h.disj p q v w (fun e => hkey e.symm) ha hqw
    have := vword_lt_vend st q w
    omega

theorem VecWf.vmove {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') : VecWf (st.vmove p v q w) := by
  by_cases hc : VMovable st p v q w
  case neg => rw [vmove_of_not st p v q w hc]; exact h
  obtain ⟨hp, hq, hwd, hkey⟩ := hc
  rw [vmove_eq st p v q w ⟨hp, hq, hwd, hkey⟩]
  have hm : VecWf (vmoveMid st p v q w) := h.vmove_mid p v q w
  by_cases ha : st.vword p v = 0
  · rw [ha]; exact hm.setVword_zero q w
  -- The block being moved, with everything the invariant says about it in the middle store.
  obtain ⟨fl, hf⟩ := h.freeEx
  obtain ⟨fl', hf', hsub⟩ := hf.vclear' h q w
  have hfm : FreeWf (vmoveMid st p v q w) fl' := hf'.setVword_zero p v
  have hfit := h.fit p v ha
  have hTop := heapTop_vmoveMid st p v q w
  have hqa : (vmoveMid st p v q w).alive q = true := (alive_vmoveMid st p v q w q).trans hq
  have hend : st.vend p v = st.vword p v + 2 ^ szCls (st.vsize p v) := rfl
  have hd : Handout (vmoveMid st p v q w) (vmoveMid st p v q w) fl' (st.vword p v)
      (2 ^ szCls (st.vsize p v)) := by
    refine ⟨ha, by omega, Nat.le_refl _, fun {k''} x y hx => ?_, fun {c a'} hm' => ?_,
      fun c => hfm.list c, hfm.nodup, hfm.mem, hfm.live, hfm.apart, fun _ _ => rfl⟩
    · -- Apart from every block a field holds: that field is neither of the two, so `disj` says it.
      obtain ⟨hw1, -, he1⟩ := vmoveMid_other h p v q w x y hx
      have h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v) := by
        intro e
        exact hx ((key_eq_vword e (vmoveMid st p v q w)).trans (vword_vmoveMid_src st p v q w))
      have h0 : st.vword x y ≠ 0 := by rw [← hw1]; exact hx
      rcases h.disj p x v y (fun e => h1 e.symm) ha h0 with hdj | hdj
      · left; rw [hw1]; simp only [Store.vend] at hdj; omega
      · right; rw [he1]; simp only [Store.vend] at hdj ⊢; omega
    · -- Apart from every block that is free: the lists it had, and the one `vclear` just gave back.
      rcases hsub hm' with hm0 | ⟨he, hcc⟩
      · rcases hf.live p v ha hm0 with hdj | hdj
        · left; simp only [Store.vend] at hdj; omega
        · right; omega
      · have hq0 : st.vword q w ≠ 0 := by rw [← he]; exact (hf'.mem hm').1
        subst he; subst hcc
        rcases h.disj p q v w (fun e => hkey e.symm) ha hq0 with hdj | hdj
        · left; simp only [Store.vend] at hdj; omega
        · right; simp only [Store.vend] at hdj; omega
  -- The length the arriving field reads is the one the leaving field read.
  have hrd : (vmoveMid st p v q w).heapRead (st.vword p v) = st.heapRead (st.vword p v) :=
    heapRead_vmoveMid_block h p v q w hkey ha (Nat.le_refl _) (vword_lt_vend st p v)
  have hlen : ((vmoveMid st p v q w).setVword q w (st.vword p v)).vlen q w = st.vlen p v := by
    have e2 : ((vmoveMid st p v q w).setVword q w (st.vword p v)).heapRead (st.vword p v) =
        (vmoveMid st p v q w).heapRead (st.vword p v) := by
      simp only [heapRead_tab, tab_setVword_next]
    simp only [Store.vlen, vword_setVword_self (vmoveMid st p v q w) q w _ hqa, ite_eq_right ha]
    rw [e2, hrd]
  refine hm.fresh q w (hd.congr (tab_setVword_next (vmoveMid st p v q w) q w _))
    (vword_setVword_self (vmoveMid st p v q w) q w _ hqa) ?_
    (fun x y hne => vword_setVword_other (vmoveMid st p v q w) q w _ x y hne) (fun x y hne => ?_)
  · -- The arriving field's block ends where the leaving field's did: the length word is the same
    -- one and an element is as wide in the one field as in the other.
    simp only [Store.vend, Store.vsize, hlen, hwd,
      vword_setVword_self (vmoveMid st p v q w) q w _ hqa]
  · simp only [Store.vlen, vword_setVword_other (vmoveMid st p v q w) q w _ x y hne,
      heapRead_tab, tab_setVword_next]

/-! ### The slot map's operations keep the invariant -/

theorem VecWf.set {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (f : Field k) (x : Ty f) :
    VecWf (st.set p f x) :=
  h.congrHeap (heapTab_set st p f x)
    (fun q w _ => (vword_set st p f x q w).symm)
    (fun q w _ => by simp only [Store.vlen, vword_set, heapRead_tab, heapTab_set])

theorem VecWf.setA {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (f : Field k) (x : Ty f)
    (ha : st.alive p) : VecWf (st.setA p f x ha) := by
  rw [Store.setA_eq]; exact h.set p f x

theorem VecWf.modify {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : VecWf (st.modify p f g) := by
  rw [Store.modify_eq]; exact h.set p f _

theorem VecWf.free {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) : VecWf (st.free p) :=
  h.congrHeap (heapTab_free st p)
    (fun q w hv => vword_free st p q w hv)
    (fun q w hv => by
      simp only [Store.vlen, ← vword_free st p q w hv, heapRead_tab, heapTab_free])

theorem allocW_zeroW (st : Store K) (k : K) (wr : Mem → Nat → Mem)
    (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    st.allocW k (zeroW k wr) = st.allocZ k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) := by
    funext m base; exact hi m base
  subst hwr; rfl

theorem allocSeqW_zeroW (k : K) (wr : Nat → Mem → Nat → Mem) (hwr : ∀ i, WritesFields k (wr i)) :
    ∀ (m i : Nat) (st : Store K) (out : Array (Ptr k)), Wf st → VecWf st →
      Wf (st.allocSeqW k (fun j => zeroW k (wr j)) m i out).2 ∧
      VecWf (st.allocSeqW k (fun j => zeroW k (wr j)) m i out).2
  | 0, _, _, _, h, hv => ⟨h, hv⟩
  | m + 1, i, st, out, h, hv => by
    obtain ⟨init, hi⟩ := hwr i
    rw [Store.allocSeqW, allocW_zeroW st k (wr i) init hi]
    exact allocSeqW_zeroW k wr hwr m (i + 1) _ _ (wf_allocZ h k init) (hv.allocZ h k init)

theorem wf_setVword {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k) (a : Nat) :
    Wf (st.setVword p v a) := by
  unfold Store.setVword Store.setVwordU
  split
  · rename_i hp
    exact wf_modifyFld h _ (safe_write (field_addr_ne_zero (k := k)
      (Store.slot_ne_zero_of_alive hp) (vindex_lt v)) a)
  · exact h

theorem wf_vmallocWrite {st : Store K} (h : Wf st) (ws : Array Nat) :
    Wf (st.vmallocWrite ws).2 := wf_vmallocFn h _ _

theorem wf_vclear {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k) :
    Wf (st.vclear p v) := by
  rw [vclear_eq]; exact wf_vfree (wf_setVword h p v 0) _ _

theorem wf_vnewWords {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) : Wf (st.vnewWords p v ws) := by
  by_cases hp : st.alive p = true
  · rw [vnewWords_eq st p v ws hp]
    exact wf_setVword (wf_vmallocWrite (wf_vclear h p v) _) p v _
  · unfold Store.vnewWords; rw [ite_eq_right hp]; exact h

theorem wf_vnew {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) : Wf (st.vnew p v arr) := wf_vnewWords h p v _

theorem wf_vpushIn {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    Wf (st.vpushIn p v x) := by
  exact ⟨fun c => by rw [tab_vpushIn]; exact h.tabs c⟩

theorem wf_vmove {st : Store K} (hw : Wf st) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') : Wf (st.vmove p v q w) := by
  by_cases hc : VMovable st p v q w
  · rw [vmove_eq st p v q w hc]
    exact wf_setVword (wf_setVword (wf_vclear hw q w) p v 0) q w _
  · rw [vmove_of_not st p v q w hc]; exact hw

theorem wf_vpush {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    Wf (st.vpush p v x) := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact wf_vpushIn h p v x
  · rw [vpush_eq_move st p v x hb]; exact wf_vnewWords h p v _

theorem wf_vset {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (v : Vec k) (i : Nat)
    (x : VecTy v) : Wf (st.vset p v i x) :=
  ⟨fun c => by rw [tab_vset]; exact h.tabs c⟩

theorem wf_vclearList {k : K} (p : Ptr k) :
    ∀ (vs : List (Vec k)) {st : Store K}, Wf st → Wf (st.vclearList p vs)
  | [], _, h => h
  | v :: vs, _, h => wf_vclearList p vs (wf_vclear h p v)

theorem wf_vclearAll {st : Store K} (h : Wf st) {k : K} (p : Ptr k) : Wf (st.vclearAll p) := by
  rw [vclearAll_eq]; exact wf_vclearList p (vecs k) h

theorem wf_freeObj {st : Store K} (h : Wf st) {k : K} (p : Ptr k) : Wf (st.freeObj p) :=
  wf_free (wf_vclearAll h p) p

theorem VecWf.freeObj {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) :
    VecWf (st.freeObj p) := (h.vclearAll p).free p

/-! ### `alloc` of the slot map: the same laws as `Store.alloc` has -/

private theorem read_writeField' (m : Mem) (o : Nat) {k : K} (f : Field k) (x : Ty f) (j : Nat) :
    (writeField m o f x).read j =
      if h : o ≤ j ∧ j < o + (codec f).words then (codec f).encN x ⟨j - o, by omega⟩
      else m.read j := by
  split
  · rename_i h; exact read_writeField_self m o f x h.1 h.2
  · rename_i h; exact read_writeField_other m o f x h

theorem zeroVecs_writeField {k k' : K} (p : Ptr k) (f : Field k) (x : Ty f) (s : Nat)
    (hc : cls k = cls k') (hs : slotOf p.raw ≠ s) (vs : List (Vec k')) (m : Mem) :
    zeroVecs (writeField m (off (slotWidth k) p.raw (index f)) f x) (baseOf (slotWidth k') s) vs =
    writeField (zeroVecs m (baseOf (slotWidth k') s) vs) (off (slotWidth k) p.raw (index f)) f x := by
  induction vs generalizing m with
  | nil => rfl
  | cons v vs ih =>
    simp only [zeroVecs, ← ih]
    congr 1
    apply Mem.ext
    intro j
    simp only [read_writeField', Mem.read_write]
    split <;> split <;> try rfl
    all_goals
      rename_i hg hf
      exfalso
      have hw := slotWidth_cls hc
      have fit := index_fit (K := K) f
      have hv := vindex_lt v
      unfold off slotBase at hf
      unfold baseOf at hg
      rw [hw] at hf fit
      exact absurd (slot_eq_of_mem (s := slotOf p.raw) (s' := s)
        (a := j - slotOf p.raw * slotWidth k') (w := slotWidth k') (b := vindex v) (n := 1) (by omega) (by omega) (by omega) (by omega)).1 hs

theorem get_allocZ {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (g : Field k') :
    (st.allocZ k init).2.get q g = (st.alloc k init).2.get q g := by
  simp only [Store.get_eq, alive_allocZ]
  by_cases hq : (st.alloc k init).2.alive q = true
  case neg => rw [ite_eq_right hq, ite_eq_right hq]
  rw [ite_eq_left hq, ite_eq_left hq]
  congr 1
  funext i
  unfold readF
  by_cases hc : cls k' = cls k
  case neg =>
    rw [allocZ_eq, tab_allocW_other _ _ _ _ (Ne.symm hc), tab_alloc hw, ite_eq_right hc]
  rw [hc, allocZ_eq, fld_allocW hw k _ (safe_zeroW (claimSlot_ne_zero (hw.tabs (cls k)))
    (safe_initFields_slot (claimSlot_ne_zero (hw.tabs (cls k))) init _)), ← allocZ_eq, allocZ_fst,
    fld_alloc hw k init]
  simp only [zeroW, zeroVecsI_eq]
  show (zeroVecs _ _ (vecs k)).read _ = _
  apply read_zeroVecs_out
  intro v _ e
  have hnew := (alloc_fresh hw k init).1
  have hfit := index_fit (K := K) g
  have hi := i.isLt
  have hvl := vindex_lt v
  obtain ⟨hs, _, _⟩ := slot_eq_of_window (x := q) (p := (st.alloc k init).1) (hc.trans rfl)
    (j := index g + i.val) (b := vindex v) (n := 1) (by omega) (by omega)
    (by simp only [off]; omega) (by simp only [off]; omega)
  obtain ⟨hk, hr⟩ := eq_of_alive_same_slot (hc.trans rfl) hnew hq hs
  have hkk : k = k' := kindIdx_inj hk
  subst hkk
  have hqp : q = (st.alloc k init).1 := by
    cases q; cases h : (st.alloc k init).1; simp_all
  subst hqp
  have : index g + i.val = vindex v := by simp only [slotBase] at e; omega
  exact vindex_ne g v i.val i.isLt this

theorem allocZ_fresh {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    (st.allocZ k init).2.alive (st.allocZ k init).1 ∧ st.alive (st.allocZ k init).1 = false ∧
    (∀ f, (st.allocZ k init).2.get (st.allocZ k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (st.allocZ k init).1.raw) →
      (st.allocZ k init).2.alive q = st.alive q ∧
        ∀ g : Field k', (st.allocZ k init).2.get q g = st.get q g := by
  obtain ⟨h1, h2, h3, h4⟩ := alloc_fresh h k init
  rw [allocZ_fst]
  refine ⟨by rw [alive_allocZ]; exact h1, h2, fun f => ?_, fun {k'} q hq => ?_⟩
  · rw [get_allocZ h]; exact h3 f
  · obtain ⟨a1, a2⟩ := h4 q hq
    exact ⟨by rw [alive_allocZ]; exact a1, fun g => by rw [get_allocZ h]; exact a2 g⟩

theorem freed_allocZ {st : Store K} {k : K} (p : Ptr k) (k' : K)
    (init : (f : Field k') → Ty f) (hf : Freed st p) (hwf : Wf st) : Freed (st.allocZ k' init).2 p := by
  have := freed_alloc hwf p k' init hf
  unfold Freed at this ⊢
  rw [(allocZ_hdr st k' init (cls k)).1]
  exact this

/-- Allocation and a write to a live object commute, for the allocation that empties the vector
fields too. -/
theorem allocZ_set {st : Store K} (hw : Wf st) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (hp : st.alive p) (k' : K) (init : (g : Field k') → Ty g) :
    (st.set p f v).allocZ k' init =
      ((st.allocZ k' init).1, (st.allocZ k' init).2.set p f v) := by
  have ha' : (st.alloc k' init).2.alive p := by
    rw [alive_alloc_other hw k' init p ?_]
    · exact hp
    by_cases hk : kindIdx k = kindIdx k'
    · have e := kindIdx_inj hk
      subst k'
      right
      intro he
      have he' : p = (st.alloc k init).1 := by cases p; exact congrArg Ptr.mk he
      rw [he', (alloc_fresh hw k init).2.1] at hp
      contradiction
    · exact Or.inl hk
  have ha : (st.allocZ k' init).2.alive p := by rw [alive_allocZ]; exact ha'
  have hr := Store.slot_ne_zero_of_alive hp
  rw [Store.set_eq (st.allocZ k' init).2, ite_eq_left ha, Store.set_eq, ite_eq_left hp]
  refine allocW_modifyFld st _ k' _ (safe_writeField_slot hr f v) fun hc m => ?_
  have hs := (claimM_slot_ne hw p hp hc).1
  rw [hc]
  have e1 : initFields (K := K) (writeField m (slotBase (slotWidth k) p.raw + index f) f v)
      (baseOf (slotWidth k')
        (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1) init (fields k')
      = writeField (initFields (K := K) m (baseOf (slotWidth k')
        (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1) init (fields k'))
        (slotBase (slotWidth k) p.raw + index f) f v :=
    initFields_writeField p f v init _ hc hs _ m
  have e2 : ∀ m' : Mem, zeroVecs (writeField m' (slotBase (slotWidth k) p.raw + index f) f v)
      (baseOf (slotWidth k')
        (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1) (vecs k')
      = writeField (zeroVecs m' (baseOf (slotWidth k')
        (claimM (st.hmem (cls k')) (st.fmem (cls k')) (kindIdx k')).2.1) (vecs k'))
        (slotBase (slotWidth k) p.raw + index f) f v := fun m' =>
    zeroVecs_writeField p f v _ hc hs _ m'
  simp only [zeroW, zeroVecsI_eq, e1, e2]

/-! ### What a vector field reads after each operation -/

theorem vlen_vset {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (i : Nat)
    (x : VecTy v) {k' : K} (q : Ptr k') (w : Vec k') :
    (st.vset p v i x).vlen q w = st.vlen q w := by
  by_cases hi : i < st.vlen p v
  case neg => unfold Store.vset; rw [ite_eq_right hi]
  simp only [Store.vlen, vword_vset]
  by_cases h0 : st.vword q w = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0, heapRead_vset st p v i x hi]
  have hpv := vlen_pos_of_lt hi
  have helem := elem_in_block hi
  by_cases hk : (kindIdx k, p.raw, vindex v) = (kindIdx k', q.raw, vindex w)
  · have he := key_eq_vword hk st
    rw [ite_eq_right]
    intro ⟨h1, _⟩
    omega
  · rcases h.disj p q v w hk hpv h0 with hd | hd
    · rw [ite_eq_right]
      intro ⟨_, h2⟩
      omega
    · rw [ite_eq_right]
      intro ⟨h1, _⟩
      have := vword_lt_vend st q w
      omega

/-- The words of element `j` of a block lie outside the range an element `i ≠ j` writes. -/
theorem elem_outside {A i j n t : Nat} (hij : i ≠ j) (ht : t < n) :
    ¬ (A + 1 + i * n ≤ A + 1 + j * n + t ∧ A + 1 + j * n + t < A + 1 + i * n + n) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := Nat.mul_le_mul_right n (show i + 1 ≤ j from h)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right n (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this
    omega

theorem vget_vset_self {st : Store K} {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (hi : i < st.vlen p v) : (st.vset p v i x).vget p v i = x := by
  unfold Store.vget
  rw [vword_vset]
  have : (fun j : Fin (vcodec v).words =>
      (st.vset p v i x).heapRead (st.vword p v + 1 + i * (vcodec v).words + j.val)) =
      (vcodec v).encN x := by
    funext j
    rw [heapRead_vset st p v i x hi, ite_eq_left ⟨by omega, by omega⟩,
      dite_eq_left (by have := j.isLt; omega)]
    congr 1
    exact Fin.ext (by simp)
  rw [this, (vcodec v).decN_encN]

theorem vget_vset_idx {st : Store K} {k : K} (p : Ptr k) (v : Vec k) (i j : Nat) (x : VecTy v)
    (hi : i < st.vlen p v) (hij : j ≠ i) :
    (st.vset p v i x).vget p v j = st.vget p v j := by
  unfold Store.vget
  rw [vword_vset]
  congr 1
  funext t
  rw [heapRead_vset st p v i x hi, ite_eq_right (elem_outside (Ne.symm hij) t.isLt)]

theorem vget_vset_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k) (i : Nat)
    (x : VecTy v) (hi : i < st.vlen p v) (q : Ptr k') (w : Vec k') (j : Nat)
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hj : j < st.vlen q w) : (st.vset p v i x).vget q w j = st.vget q w j := by
  unfold Store.vget
  rw [vword_vset]
  congr 1
  funext t
  rw [heapRead_vset st p v i x hi]
  have hpv := vlen_pos_of_lt hi
  have hqw := vlen_pos_of_lt hj
  have hel := elem_in_block (st := st) (p := q) (v := w) hj
  have htl := t.isLt
  have hd := h.disj q p w v hne hqw hpv
  have hn := elem_in_block (st := st) (p := p) (v := v) hi
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases hd with hd | hd
  · -- q's block ends before p's begins
    omega
  · omega

/-! #### Data writes, allocation and free leave a vector alone -/

theorem vlen_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (x : Ty f) {k' : K}
    (q : Ptr k') (w : Vec k') : (st.set p f x).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_set, heapRead_tab, heapTab_set]

theorem vget_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (x : Ty f) {k' : K}
    (q : Ptr k') (w : Vec k') (j : Nat) : (st.set p f x).vget q w j = st.vget q w j := by
  simp only [Store.vget, vword_set, heapRead_tab, heapTab_set]

theorem vlen_allocZ_self {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (w : Vec k) : (st.allocZ k init).2.vlen (st.allocZ k init).1 w = 0 := by
  simp [Store.vlen, vword_allocZ_new hw k init w]

theorem vlen_allocZ_other {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw) :
    (st.allocZ k init).2.vlen q w = st.vlen q w := by
  have hh : (st.allocZ k init).2.heapTab = st.heapTab := heapTab_allocW _ _ _
  simp only [Store.vlen, vword_allocZ_other hw k init q w hne, heapRead_tab, hh]

theorem vget_allocZ_other {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (w : Vec k') (j : Nat)
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw) :
    (st.allocZ k init).2.vget q w j = st.vget q w j := by
  have hh : (st.allocZ k init).2.heapTab = st.heapTab := heapTab_allocW _ _ _
  simp only [Store.vget, vword_allocZ_other hw k init q w hne, heapRead_tab, hh]

theorem vlen_free_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.free p).vlen p v = 0 := by
  have : (st.free p).vword p v = 0 := by
    simp only [vword_eq]
    by_cases hp : st.alive p = true
    · rw [(free_dead (st := st) p).1]; rfl
    · rw [free_of_not_alive st p hp, ite_eq_right hp]
  simp [Store.vlen, this]

theorem vword_free_other (st : Store K) {k : K} (p : Ptr k) {k' : K} (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (st.free p).vword q w = st.vword q w := by
  simp only [vword_eq]
  rw [((free_dead (st := st) p).2 q hne).1]
  by_cases hq : st.alive q = true
  · rw [ite_eq_left hq, ite_eq_left hq]
    show ((st.free p).tab (cls k')).fld.read _ = _
    rw [fld_free]
  · rw [ite_eq_right hq, ite_eq_right hq]

theorem vlen_free_other (st : Store K) {k : K} (p : Ptr k) {k' : K} (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (st.free p).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_free_other st p q w hne, heapRead_tab, heapTab_free]

theorem vget_free_other (st : Store K) {k : K} (p : Ptr k) {k' : K} (q : Ptr k') (w : Vec k')
    (j : Nat) (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.free p).vget q w j = st.vget q w j := by
  simp only [Store.vget, vword_free_other st p q w hne, heapRead_tab, heapTab_free]

/-! #### Freeing an object frees its blocks

`freeObj` is `vclearAll` and then `free`, so each of its facts is the matching fact of `free`,
applied to the store the clearing left, joined to the matching `vclearList` fact. Nothing a reader
of the slot map can see changes in the clearing — it writes vector words and heap words only — so
`alive`, `get` and `Freed` read exactly as they do after a bare `free`. What is new is the heap: one
word per block given back, the link, at the block's own address.
-/

/-- After `freeObj` the pointer is dead and every other object is as it was: `free_dead`, through
the clearing. -/
theorem freeObj_dead {st : Store K} {k : K} (p : Ptr k) :
    (st.freeObj p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (st.freeObj p).alive q = st.alive q ∧
        ∀ g : Field k', (st.freeObj p).get q g = st.get q g := by
  rw [freeObj_eq]
  refine ⟨(free_dead p).1, fun q hq => ⟨?_, fun g => ?_⟩⟩
  · exact ((free_dead p).2 q hq).1.trans (alive_vclearList p (vecs k) st q)
  · exact (((free_dead p).2 q hq).2 g).trans (get_vclearList p (vecs k) st q g)

theorem freed_freeObj_self {st : Store K} {k : K} (p : Ptr k) (h : st.alive p) :
    Freed (st.freeObj p) p := by
  rw [freeObj_eq]
  exact freed_free_self p (by rw [alive_vclearList]; exact h)

theorem freed_freeObj {st : Store K} {k k' : K} (p : Ptr k) (q : Ptr k') (h : Freed st p) :
    Freed (st.freeObj q) p := by
  rw [freeObj_eq]
  exact freed_free p q (freed_vclearList q p (vecs k') h)

/-- Freeing an object does not move the top: the blocks go on their classes' free lists, where a
later `vmalloc` of that class finds them. -/
theorem heapTop_freeObj (st : Store K) {k : K} (p : Ptr k) :
    (st.freeObj p).heapTop = st.heapTop := by
  rw [freeObj_eq]
  have h1 : ((st.vclearList p (vecs k)).free p).heapTab = (st.vclearList p (vecs k)).heapTab :=
    heapTab_free _ p
  simp only [heapTop_tab, h1]
  exact heapTop_vclearList p (vecs k) st

/-- Every heap word but the first of each block the object held reads as it did. -/
theorem heapRead_freeObj {st : Store K} {k : K} (p : Ptr k) {j : Nat}
    (hj : ∀ v : Vec k, st.vword p v ≠ 0 → j ≠ st.vword p v) :
    (st.freeObj p).heapRead j = st.heapRead j := by
  rw [freeObj_eq]
  have h1 : ((st.vclearList p (vecs k)).free p).heapTab = (st.vclearList p (vecs k)).heapTab :=
    heapTab_free _ p
  simp only [heapRead_tab, h1]
  exact heapRead_vclearList p (vecs k) st (fun v _ => hj v)

/-- A freed object's vectors are empty: its slot is dead, so every vector word reads `0`. The
blocks those words held are on their free lists, which `heapTop_freeObj` is the trace of. -/
theorem vlen_freeObj_self (st : Store K) {k : K} (p : Ptr k) (v : Vec k) :
    (st.freeObj p).vlen p v = 0 := by
  rw [freeObj_eq]; exact vlen_free_self _ p v

theorem vword_freeObj_other (st : Store K) {k : K} (p : Ptr k) {k' : K} (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.freeObj p).vword q w = st.vword q w := by
  rw [freeObj_eq, vword_free_other _ p q w hne]
  exact vword_vclearList_other p (vecs k) st q w (fun v _ => vkey_ne_of_ptr_ne w hne v)

theorem vlen_freeObj_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) {k' : K} (q : Ptr k')
    (w : Vec k') (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.freeObj p).vlen q w = st.vlen q w := by
  rw [freeObj_eq, vlen_free_other _ p q w hne]
  exact vlen_vclearList_other p (vecs k) h q w (fun v _ => vkey_ne_of_ptr_ne w hne v)

theorem vget_freeObj_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) {k' : K} (q : Ptr k')
    (w : Vec k') (i : Nat) (hi : i < st.vlen q w)
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.freeObj p).vget q w i = st.vget q w i := by
  rw [freeObj_eq, vget_free_other _ p q w i hne]
  exact vget_vclearList_other p (vecs k) h q w i hi (fun v _ => vkey_ne_of_ptr_ne w hne v)

/-! #### What a new vector reads

`vlen_vnew_self` and `vend_vnew_self` are above, with the invariant's proof. What is left is that
every *other* vector reads as it did, which needs the two writes `vnew` makes — the link into the
block it gave back, and the words of the block it took — to miss every other block. -/

/-- A word inside another field's block reads as it did: `vnew` writes the link into the block it
gave back and the words of the block it took, and the invariant keeps both apart from this one. -/
theorem heapRead_vnewWords_of_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hq : st.vword q w ≠ 0) {j : Nat} (hj1 : st.vword q w ≤ j) (hj2 : j < st.vend q w) :
    (st.vnewWords p v ws).heapRead j = st.heapRead j := by
  obtain ⟨fl, hd⟩ := vnewWords_handout h p v ws
  have hwq : (st.vclear p v).vword q w = st.vword q w := vword_vclear_other st p v q w hne
  have hlq : (st.vclear p v).vlen q w = st.vlen q w := vlen_vclear_other h p v q w hne
  have hvq : (st.vclear p v).vend q w = st.vend q w := by
    simp only [Store.vend, Store.vsize, hwq, hlq]
  have hv : (st.vclear p v).vword q w ≠ 0 := by rw [hwq]; exact hq
  have hr1 : j < (vnewBlockW st p v ws).1 ∨
      (vnewBlockW st p v ws).1 + 2 ^ szCls ws.size ≤ j := by
    have hl := hd.live q w hv
    rw [hwq, hvq] at hl
    omega
  have hr2 : j ≠ st.vword p v := by
    by_cases hpv : st.vword p v = 0
    · rw [hpv]; have := Nat.pos_of_ne_zero hq; omega
    · have hdj := h.disj p q v w (fun e => hne e.symm) hpv hq
      have := vword_lt_vend st p v
      omega
  rw [heapRead_vnewWords st p v ws hp, hd.reads j hr1, heapRead_vclear st p v hr2]

theorem heapRead_vnew_of_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) {k' : K} (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hq : st.vword q w ≠ 0) {j : Nat} (hj1 : st.vword q w ≤ j) (hj2 : j < st.vend q w) :
    (st.vnew p v arr).heapRead j = st.heapRead j :=
  heapRead_vnewWords_of_other h p v _ hp q w hne hq hj1 hj2

theorem vlen_vnewWords_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vnewWords p v ws).vlen q w = st.vlen q w := by
  simp only [Store.vlen, vword_vnewWords_other st p v ws q w hne]
  by_cases h0 : st.vword q w = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  exact heapRead_vnewWords_of_other h p v ws hp q w hne h0 (Nat.le_refl _) (vword_lt_vend st q w)

theorem vlen_vnew_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vnew p v arr).vlen q w = st.vlen q w :=
  vlen_vnewWords_other h p v _ hp q w hne

theorem vget_vnew_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) (i : Nat) (hi : i < arr.size) :
    (st.vnew p v arr).vget p v i = arr[i] := by
  unfold Store.vget
  rw [vword_vnew_self st p v arr hp]
  have he : (fun t : Fin (vcodec v).words =>
      (st.vnew p v arr).heapRead ((vnewBlock st p v arr).1 + 1 + i * (vcodec v).words + t.val)) =
      (vcodec v).encN arr[i] := by
    funext t
    have hlt : 1 + i * (vcodec v).words + t.val < (blockWords (vcodec v) arr).size := by
      rw [size_blockWords]
      have := elem_le (n := (vcodec v).words) hi
      have := t.isLt
      omega
    rw [show (vnewBlock st p v arr).1 + 1 + i * (vcodec v).words + t.val =
        (vnewBlock st p v arr).1 + (1 + i * (vcodec v).words + t.val) by omega,
      heapRead_vnew_block st p v arr hp hlt, blockWords_elem (vcodec v) arr hi t.isLt hlt]
  rw [he, (vcodec v).decN_encN]

theorem vget_vnewWords_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (ws : Array Nat) (hp : st.alive p) (q : Ptr k') (w : Vec k') (j : Nat)
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hj : j < st.vlen q w) : (st.vnewWords p v ws).vget q w j = st.vget q w j := by
  unfold Store.vget
  rw [vword_vnewWords_other st p v ws q w hne]
  congr 1
  funext t
  have hqw := vlen_pos_of_lt hj
  have hel := elem_in_block (st := st) (p := q) (v := w) hj
  have := t.isLt
  exact heapRead_vnewWords_of_other h p v ws hp q w hne hqw (by omega) (by omega)

theorem vget_vnew_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) (q : Ptr k') (w : Vec k') (j : Nat)
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hj : j < st.vlen q w) : (st.vnew p v arr).vget q w j = st.vget q w j :=
  vget_vnewWords_other h p v _ hp q w j hne hj

theorem vtoArray_vnew_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (hp : st.alive p) : (st.vnew p v arr).vtoArray p v = arr := by
  have hl := vlen_vnew_self h p v arr hp
  apply Array.ext
  · simp [Store.vtoArray, hl]
  · intro i h1 h2
    simp only [Store.vtoArray, Array.getElem_ofFn]
    exact vget_vnew_self h p v arr hp i h2

/-! #### What a pushed vector reads

Each law is the two branches joined: in place, the words of the element go after the last one and
every other word of the block is where it was; moving, the new block holds `pushWords`, which *is*
the old block's words with the new element after them. -/

/-- An element the push did not touch, in place. -/
theorem vget_vpushIn_old (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (i : Nat)
    (hi : i < st.vlen p v) : (st.vpushIn p v x).vget p v i = st.vget p v i := by
  unfold Store.vget
  rw [vword_vpushIn]
  congr 1
  funext t
  have hel := elem_le (n := (vcodec v).words) hi
  have ht := t.isLt
  refine heapRead_vpushIn_of_out st p v x (by omega) (Or.inl ?_)
  simp only [Store.vsize]
  omega

/-- The element the push appended, in place. -/
theorem vget_vpushIn_last (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) :
    (st.vpushIn p v x).vget p v (st.vlen p v) = x := by
  unfold Store.vget
  rw [vword_vpushIn]
  have he : (fun t : Fin (vcodec v).words =>
      (st.vpushIn p v x).heapRead
        (st.vword p v + 1 + st.vlen p v * (vcodec v).words + t.val)) = (vcodec v).encN x := by
    funext t
    rw [show st.vword p v + 1 + st.vlen p v * (vcodec v).words + t.val =
        st.vword p v + st.vsize p v + t.val by simp only [Store.vsize]; omega,
      heapRead_vpushIn_elem st p v x t.isLt]
  rw [he, (vcodec v).decN_encN]

/-- Another field's elements, in place. -/
theorem vget_vpushIn_other {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k)
    (x : VecTy v) (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) {k' : K} (q : Ptr k')
    (w : Vec k') (j : Nat) (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hj : j < st.vlen q w) : (st.vpushIn p v x).vget q w j = st.vget q w j := by
  unfold Store.vget
  rw [vword_vpushIn]
  congr 1
  funext t
  have hroom := vpushIn_in_block hc
  have hltp := vword_lt_vend st p v
  have hqw := vlen_pos_of_lt hj
  have hel := elem_in_block (st := st) (p := q) (v := w) hj
  have ht := t.isLt
  rcases h.disj p q v w (fun e => hne e.symm) ha hqw with hd | hd
  · exact heapRead_vpushIn_of_out st p v x (by omega) (Or.inr (by omega))
  · exact heapRead_vpushIn_of_out st p v x (by omega) (Or.inl (by omega))

/-- **The length is one more.** -/
theorem vlen_vpush_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : st.alive p) : (st.vpush p v x).vlen p v = st.vlen p v + 1 := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact vlen_vpushIn_self st p v x hb.1
  · rw [vpush_eq_move st p v x hb]
    have hs := (isBlock_pushWords st p v x).size_pos
    rw [vlen_vnewWords_self h p v _ hp hs, pushWords_zero st p v x hs]

/-- **The element appended reads back.** -/
theorem vget_vpush_last (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : st.alive p) : (st.vpush p v x).vget p v (st.vlen p v) = x := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact vget_vpushIn_last st p v x
  rw [vpush_eq_move st p v x hb]
  unfold Store.vget
  rw [vword_vnewWords_self st p v _ hp]
  have he : (fun t : Fin (vcodec v).words =>
      (st.vnewWords p v (st.pushWords p v x)).heapRead
        ((vnewBlockW st p v (st.pushWords p v x)).1 + 1 +
          st.vlen p v * (vcodec v).words + t.val)) = (vcodec v).encN x := by
    funext t
    have hsz : st.vsize p v + t.val < (st.pushWords p v x).size := by
      rw [size_pushWords]; have := t.isLt; omega
    rw [show (vnewBlockW st p v (st.pushWords p v x)).1 + 1 +
          st.vlen p v * (vcodec v).words + t.val =
        (vnewBlockW st p v (st.pushWords p v x)).1 + (st.vsize p v + t.val) by
      simp only [Store.vsize]; omega,
      heapRead_vnewWords_block st p v _ hp hsz, pushWords_elem st p v x t.isLt hsz]
  rw [he, (vcodec v).decN_encN]

/-- **An element the push did not touch reads back as it did.** -/
theorem vget_vpush_old (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : st.alive p) (i : Nat) (hi : i < st.vlen p v) :
    (st.vpush p v x).vget p v i = st.vget p v i := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact vget_vpushIn_old st p v x i hi
  rw [vpush_eq_move st p v x hb]
  unfold Store.vget
  rw [vword_vnewWords_self st p v _ hp]
  congr 1
  funext t
  have hel := elem_le (n := (vcodec v).words) hi
  have ht := t.isLt
  have hlt : 1 + i * (vcodec v).words + t.val < st.vsize p v := by
    simp only [Store.vsize]; omega
  have hsz : 1 + i * (vcodec v).words + t.val < (st.pushWords p v x).size := by
    rw [size_pushWords]; omega
  rw [show (vnewBlockW st p v (st.pushWords p v x)).1 + 1 + i * (vcodec v).words + t.val =
      (vnewBlockW st p v (st.pushWords p v x)).1 + (1 + i * (vcodec v).words + t.val) by omega,
    heapRead_vnewWords_block st p v _ hp hsz,
    pushWords_old st p v x (by omega) hlt hsz]
  congr 1
  omega

/-- **The whole vector is the old one with `x` at the end.** -/
theorem vtoArray_vpush {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : st.alive p) : (st.vpush p v x).vtoArray p v = (st.vtoArray p v).push x := by
  have hl := vlen_vpush_self h p v x hp
  apply Array.ext
  · simp [Store.vtoArray, hl]
  · intro i h1 h2
    have hi1 : i < st.vlen p v + 1 := by
      have h2' := h2
      simp only [Array.size_push, Store.vtoArray, Array.size_ofFn] at h2'
      exact h2'
    simp only [Store.vtoArray, Array.getElem_ofFn, Array.getElem_push, Array.size_ofFn]
    by_cases hi : i < st.vlen p v
    · rw [dite_eq_left hi]
      exact vget_vpush_old st p v x hp i hi
    · rw [dite_eq_right hi]
      have he : i = st.vlen p v := by omega
      subst he
      exact vget_vpush_last st p v x hp

/-- Another field — of this object or another — keeps its length. -/
theorem vlen_vpush_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (x : VecTy v) (hp : st.alive p) (q : Ptr k') (w : Vec k')
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)) :
    (st.vpush p v x).vlen q w = st.vlen q w := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]
    exact vlen_vpushIn_other h p v x hb.1 hb.2 q w hne
  · rw [vpush_eq_move st p v x hb]
    exact vlen_vnewWords_other h p v _ hp q w hne

/-- Another field keeps its elements. -/
theorem vget_vpush_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (x : VecTy v) (hp : st.alive p) (q : Ptr k') (w : Vec k') (j : Nat)
    (hne : (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v))
    (hj : j < st.vlen q w) : (st.vpush p v x).vget q w j = st.vget q w j := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]
    exact vget_vpushIn_other h p v x hb.1 hb.2 q w j hne hj
  · rw [vpush_eq_move st p v x hb]
    exact vget_vnewWords_other h p v _ hp q w j hne hj

theorem alive_vpush (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (q : Ptr k') :
    (st.vpush p v x).alive q = st.alive q := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact alive_vpushIn st p v x q
  · rw [vpush_eq_move st p v x hb]; exact alive_vnewWords p v _ q

theorem get_vpush (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (q : Ptr k')
    (g : Field k') : (st.vpush p v x).get q g = st.get q g := by
  by_cases hb : st.vword p v ≠ 0 ∧
      szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)
  · rw [vpush_eq_in st p v x hb.1 hb.2]; exact get_vpushIn st p v x q g
  · rw [vpush_eq_move st p v x hb]; exact get_vnewWords p v _ q g

/-- **A push into a block that has the room does not move the top.** The room is the size class's,
so a vector pushed to `n` elements has grown the heap a logarithmic number of times. -/
theorem heapTop_vpush_of_room (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (ha : st.vword p v ≠ 0)
    (hc : szCls (st.vsize p v + (vcodec v).words) = szCls (st.vsize p v)) :
    (st.vpush p v x).heapTop = st.heapTop := by
  rw [vpush_eq_in st p v x ha hc, heapTop_vpushIn]

/-! #### What a moved vector reads

The address moves, so the arriving field reads the block the leaving field read and the leaving
field reads none. What the elements come out as is a law about the **same** field of two objects:
the two fields' element types need only be the same width, not the same type, so there is no
equation to write between a `VecTy w` and a `VecTy v` in general. -/

theorem alive_vmove (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    {k'' : K} (x : Ptr k'') : (st.vmove p v q w).alive x = st.alive x := by
  by_cases hc : VMovable st p v q w
  · rw [vmove_eq st p v q w hc, alive_setVword]
    exact alive_vmoveMid st p v q w x
  · rw [vmove_of_not st p v q w hc]

theorem get_vmove (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    {k'' : K} (x : Ptr k'') (g : Field k'') : (st.vmove p v q w).get x g = st.get x g := by
  by_cases hc : VMovable st p v q w
  · rw [vmove_eq st p v q w hc, get_setVword]
    exact get_vmoveMid st p v q w x g
  · rw [vmove_of_not st p v q w hc]

/-- **A move does not move the top.** No block is made and none is given back but the one the
arriving field held. -/
theorem heapTop_vmove (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') : (st.vmove p v q w).heapTop = st.heapTop := by
  by_cases hc : VMovable st p v q w
  · rw [vmove_eq st p v q w hc]
    have e : ((vmoveMid st p v q w).setVword q w (st.vword p v)).heapTop =
        (vmoveMid st p v q w).heapTop := by simp only [heapTop_tab, tab_setVword_next]
    rw [e]
    exact heapTop_vmoveMid st p v q w
  · rw [vmove_of_not st p v q w hc]

theorem vword_vmove_src (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (hc : VMovable st p v q w) : (st.vmove p v q w).vword p v = 0 := by
  rw [vmove_eq st p v q w hc,
    vword_setVword_other (vmoveMid st p v q w) q w _ p v (fun e => hc.2.2.2 e.symm)]
  exact vword_vmoveMid_src st p v q w

theorem vword_vmove_tgt (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (hc : VMovable st p v q w) :
    (st.vmove p v q w).vword q w = st.vword p v := by
  rw [vmove_eq st p v q w hc]
  exact vword_setVword_self (vmoveMid st p v q w) q w _
    ((alive_vmoveMid st p v q w q).trans hc.2.1)

theorem vword_vmove_other (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') {k'' : K} (x : Ptr k'') (y : Vec k'')
    (h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v))
    (h2 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k', q.raw, vindex w)) :
    (st.vmove p v q w).vword x y = st.vword x y := by
  by_cases hc : VMovable st p v q w
  · rw [vmove_eq st p v q w hc, vword_setVword_other (vmoveMid st p v q w) q w _ x y h2]
    exact vword_vmoveMid_other st p v q w x y h1 h2
  · rw [vmove_of_not st p v q w hc]

/-- A word inside the block that moved reads as it did, wherever it is read from. -/
theorem heapRead_vmove_block {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') (hc : VMovable st p v q w) (ha : st.vword p v ≠ 0) {j : Nat}
    (hj1 : st.vword p v ≤ j) (hj2 : j < st.vend p v) :
    (st.vmove p v q w).heapRead j = st.heapRead j := by
  rw [vmove_eq st p v q w hc]
  have e : ((vmoveMid st p v q w).setVword q w (st.vword p v)).heapRead j =
      (vmoveMid st p v q w).heapRead j := by
    simp only [heapRead_tab, tab_setVword_next]
  rw [e]
  exact heapRead_vmoveMid_block h p v q w hc.2.2.2 ha hj1 hj2

/-- **The field the vector left is empty.** -/
theorem vlen_vmove_src (st : Store K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (hc : VMovable st p v q w) : (st.vmove p v q w).vlen p v = 0 := by
  simp [Store.vlen, vword_vmove_src st p v q w hc]

/-- **The field the vector arrived at is as long as the one it left was.** -/
theorem vlen_vmove_tgt {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') (hc : VMovable st p v q w) :
    (st.vmove p v q w).vlen q w = st.vlen p v := by
  simp only [Store.vlen, vword_vmove_tgt st p v q w hc]
  by_cases ha : st.vword p v = 0
  · simp [ha]
  rw [ite_eq_right ha, ite_eq_right ha]
  exact heapRead_vmove_block h p v q w hc ha (Nat.le_refl _) (vword_lt_vend st p v)

/-- Any other field keeps its length: the one heap word the move writes is the link into the block
the arriving field gave back, which the invariant keeps out of every other block. -/
theorem vlen_vmove_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') {k'' : K} (x : Ptr k'') (y : Vec k'')
    (h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v))
    (h2 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k', q.raw, vindex w)) :
    (st.vmove p v q w).vlen x y = st.vlen x y := by
  by_cases hc : VMovable st p v q w
  case neg => rw [vmove_of_not st p v q w hc]
  simp only [Store.vlen, vword_vmove_other st p v q w x y h1 h2]
  by_cases h0 : st.vword x y = 0
  · simp [h0]
  rw [ite_eq_right h0, ite_eq_right h0, vmove_eq st p v q w hc]
  have e : ((vmoveMid st p v q w).setVword q w (st.vword p v)).heapRead (st.vword x y) =
      (vmoveMid st p v q w).heapRead (st.vword x y) := by
    simp only [heapRead_tab, tab_setVword_next]
  rw [e]
  have hwd := vword_vmoveMid_other st p v q w x y h1 h2
  have hmo := (vmoveMid_other h p v q w x y (by rw [hwd]; exact h0)).2.1
  simp only [Store.vlen, hwd, ite_eq_right h0] at hmo
  rw [hmo]

/-- **The elements arrive where they left.** One field of two objects: there the element types are
one type, so this is the equation a caller wants, and the general case reads its words through
`heapRead_vmove_block`. -/
theorem vget_vmove_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (q : Ptr k) (v : Vec k)
    (hc : VMovable st p v q v) (i : Nat) (hi : i < st.vlen p v) :
    (st.vmove p v q v).vget q v i = st.vget p v i := by
  unfold Store.vget
  rw [vword_vmove_tgt st p v q v hc]
  congr 1
  funext t
  have ha := vlen_pos_of_lt hi
  have hel := elem_in_block (st := st) (p := p) (v := v) hi
  have ht := t.isLt
  exact heapRead_vmove_block h p v q v hc ha (by omega) (by omega)

/-- Any other field keeps its elements. -/
theorem vget_vmove_other {st : Store K} (h : VecWf st) {k k' : K} (p : Ptr k) (v : Vec k)
    (q : Ptr k') (w : Vec k') {k'' : K} (x : Ptr k'') (y : Vec k'') (j : Nat)
    (h1 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k, p.raw, vindex v))
    (h2 : (kindIdx k'', x.raw, vindex y) ≠ (kindIdx k', q.raw, vindex w))
    (hj : j < st.vlen x y) : (st.vmove p v q w).vget x y j = st.vget x y j := by
  by_cases hc : VMovable st p v q w
  case neg => rw [vmove_of_not st p v q w hc]
  unfold Store.vget
  rw [vword_vmove_other st p v q w x y h1 h2]
  congr 1
  funext t
  have hqw := vlen_pos_of_lt hj
  have hel := elem_in_block (st := st) (p := x) (v := y) hj
  have ht := t.isLt
  rw [vmove_eq st p v q w hc]
  have e : ((vmoveMid st p v q w).setVword q w (st.vword p v)).heapRead
      (st.vword x y + 1 + j * (vcodec y).words + t.val) =
      (vmoveMid st p v q w).heapRead (st.vword x y + 1 + j * (vcodec y).words + t.val) := by
    simp only [heapRead_tab, tab_setVword_next]
  rw [e]
  have e1 : (vmoveMid st p v q w).heapRead (st.vword x y + 1 + j * (vcodec y).words + t.val) =
      (st.vclear q w).heapRead (st.vword x y + 1 + j * (vcodec y).words + t.val) := by
    simp only [heapRead_tab, heapTab_vmoveMid]
  rw [e1]
  refine heapRead_vclear st q w ?_
  by_cases hqw0 : st.vword q w = 0
  · omega
  · have hdj := h.disj q x w y (fun e2 => h2 e2.symm) hqw0 hqw
    have hlt := vword_lt_vend st q w
    simp only [Store.vend] at hdj hlt hel
    omega

/-- **The whole vector arrives.** -/
theorem vtoArray_vmove_self {st : Store K} (h : VecWf st) {k : K} (p : Ptr k) (q : Ptr k)
    (v : Vec k) (hc : VMovable st p v q v) :
    (st.vmove p v q v).vtoArray q v = st.vtoArray p v := by
  apply Array.ext
  · simp [Store.vtoArray, vlen_vmove_tgt h p v q v hc]
  · intro i h1 h2
    simp only [Store.vtoArray, Array.getElem_ofFn]
    refine vget_vmove_self h p q v hc i ?_
    simpa [Store.vtoArray] using h2

/-- A push onto a dead object changes nothing: its `vword` is `0`, so the push takes the moving
branch, and that branch is a `vnewWords`, which a dead object's is itself. -/
theorem vpush_dead (st : Store K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : st.alive p = false) : st.vpush p v x = st := by
  have ha : st.vword p v = 0 := by simp only [Store.vword, hp]; rfl
  rw [vpush_eq_move st p v x (by simp [ha])]
  unfold Store.vnewWords
  rw [ite_eq_right (by simp [hp])]

end VecLaws

/-! ## The slot map a user works with

A store that keeps the invariant. There is no seal and no unsafe cast: the store **is** the
implementation, so the laws below are about the memory the machine writes, and each is the
corresponding law above with its hypotheses discharged by the invariant.
-/

structure MemMap (K : Type) [Schema K] [VecSchema K] where
  private mk ::
  private store : Store K
  private wf : Wf store
  /-- The blocks of the vector fields are apart and below the top of the heap. -/
  private vwf : VecWf store

namespace MemMap

open VecSchema
variable [VecSchema K]

/-- A slot map with no objects. -/
def empty : MemMap K := ⟨Store.empty, wf_empty, vecWf_empty⟩

instance : Inhabited (MemMap K) := ⟨empty⟩

/-- A slot map with no objects and room for the ones `caps` names: an entry `(k, n)` asks for room
for `n` objects of kind `k`'s size class, so that the first `n` of them are allocated without the
class's memories being reallocated and copied.

It **is** `empty` (`withCapacity_eq_empty`), and that is the whole of its specification: the laws
below are about a store this one is equal to, so none of them has anything to say about capacity
and no caller has to prove anything to use it. `Store.withCapacity` says what an entry means and
what two kinds of one size class do. -/
def withCapacity (caps : List (K × Nat)) : MemMap K :=
  ⟨Store.withCapacity caps, by rw [Store.withCapacity_eq_empty]; exact wf_empty,
    by rw [Store.withCapacity_eq_empty]; exact vecWf_empty⟩

private theorem eq_of_store_eq {a b : MemMap K} (h : a.store = b.store) : a = b := by
  cases a
  cases b
  congr 1

@[simp] theorem withCapacity_eq_empty (caps : List (K × Nat)) :
    withCapacity caps = (empty : MemMap K) :=
  eq_of_store_eq (Store.withCapacity_eq_empty caps)

/-- Whether `p` points at a live object. -/
@[inline] def alive (u : MemMap K) {k : K} (p : Ptr k) : Bool := u.store.alive p

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[inline] def get (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.store.get p f

/-- `get` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def getA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) : Ty f :=
  u.store.getA p f h

/-- Test whether `p` is alive and, if it is, read its data field `f`: `live` is given the proof and
the value, `dead` runs otherwise. It is `alive` and then `getA`, which `visit_eq` says, with the
address worked out once. -/
@[inline] def visit {β : Type} (u : MemMap K) {k : K} (p : Ptr k) (f : Field k)
    (live : u.alive p → Ty f → β) (dead : Unit → β) : β :=
  u.store.visit p f live dead

/-- Two fields of one object, read with one liveness check rather than one per field. It is the
pair of `get`s, which `get2_eq` says, so a dead pointer reads the two defaults. -/
@[inline] def get2 (u : MemMap K) {k : K} (p : Ptr k) (f g : Field k) : Ty f × Ty g :=
  u.store.get2 p f g

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing.

Each of the three operations below takes the store out of the record first. Projecting it while
the record still holds it leaves the memory shared, and then every write copies it — the record is
destructured so that the write is in place, which `lincheck` checks. -/
@[inline] def set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.set p f v, wf_set h p f v, hv.set p f v⟩

/-- `set` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def setA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : MemMap K :=
  match u with
  | ⟨st, hw, hv⟩ => ⟨st.setA p f v h, wf_setA hw p f v h, hv.setA p f v h⟩

/-- Change one field of an object: the read and the write share one liveness check. It is the
`set` of the `get`, which `modify_eq` says, so a dead pointer changes nothing. -/
@[inline] def modify (u : MemMap K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.modify p f g, wf_modify h p f g, hv.modify p f g⟩

/-- A new object of kind `k` with fields `init`: the object is `.ptr` and the store it is in is
`.store`. -/
@[inline] def alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    Alloced (Ptr k) (MemMap K) :=
  match u with
  | ⟨st, h, hv⟩ =>
    let r := st.allocZ k init
    ⟨r.1, ⟨r.2, wf_allocZ h k init, hv.allocZ h k init⟩⟩

/-- A new object of kind `k` whose field words `wr` writes, which `WritesFields` says is what
`alloc` writes. `slot_schema` passes a straight line of one write per field, so that a kind's `new`
holds no run over the schema's field list; `allocW_eq` says the object is `alloc`'s. -/
@[inline] def allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    Alloced (Ptr k) (MemMap K) :=
  match u with
  | ⟨st, hs, hv⟩ =>
    let r := st.allocW k (zeroW k wr)
    ⟨r.1, ⟨r.2, by
      obtain ⟨init, hi⟩ := h
      show Wf (st.allocW k (zeroW k wr)).2
      rw [allocW_zeroW st k wr init hi]; exact wf_allocZ hs k init, by
      obtain ⟨init, hi⟩ := h
      show VecWf (st.allocW k (zeroW k wr)).2
      rw [allocW_zeroW st k wr init hi]; exact hv.allocZ hs k init⟩⟩

theorem allocW_eq (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    u.allocW k wr h = u.alloc k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) := by
    funext m base; exact hi m base
  subst hwr; rfl

/-- `m` new objects of kind `k`, the `i`-th written by `wr i`, with their handles in order
appended to `out`. The size class's memories are taken out of the store once for all of them;
`allocBatchW_eq` and `allocSeqW` say it is `m` calls of `allocW`. -/
@[inline] def allocBatchW (u : MemMap K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (h : ∀ i, WritesFields k (wr i)) (m : Nat) (out : Array (Ptr k)) :
    Array (Ptr k) × MemMap K :=
  match u with
  | ⟨st, hs, hv⟩ =>
    let r := st.allocBatchW k (fun i => zeroW k (wr i)) m out
    ⟨r.1, ⟨r.2, by
      have e := allocBatchW_eq st k (fun i => zeroW k (wr i)) m out
      have := (allocSeqW_zeroW k wr h m 0 st out hs hv).1
      rw [← e] at this
      exact this, by
      have e := allocBatchW_eq st k (fun i => zeroW k (wr i)) m out
      have := (allocSeqW_zeroW k wr h m 0 st out hs hv).2
      rw [← e] at this
      exact this⟩⟩

/-- `m` allocations of kind `k` one after another, the `i`-th with the fields `init i`, their
handles in order appended to `out`.

This is the specification of `allocBatchW` with a per-index initializer: it is `alloc` repeated,
so every law about `alloc` holds of each of the objects, and nothing about the one table the batch
runs on is left in the statement. `allocBatchW_eq_allocSeq` says a batch whose `i`-th writer
writes the fields `init i` is this. It is not meant to run. -/
def allocSeq (u : MemMap K) (k : K) (init : Nat → (f : Field k) → Ty f) :
    Nat → Nat → Array (Ptr k) → Array (Ptr k) × MemMap K
  | 0, _, out => (out, u)
  | n + 1, i, out =>
    match u.alloc k (init i) with
    | ⟨p, u'⟩ => u'.allocSeq k init n (i + 1) (out.push p)

/-- No allocations leave the map and the handles as they were. -/
@[simp] theorem allocSeq_zero (u : MemMap K) (k : K) (init : Nat → (f : Field k) → Ty f)
    (i : Nat) (out : Array (Ptr k)) : u.allocSeq k init 0 i out = (out, u) := rfl

/-- One allocation more is `alloc` of `init i`, and the rest from the map it left with its handle
pushed. -/
theorem allocSeq_succ (u : MemMap K) (k : K) (init : Nat → (f : Field k) → Ty f)
    (n i : Nat) (out : Array (Ptr k)) :
    u.allocSeq k init (n + 1) i out =
      (u.alloc k (init i)).store.allocSeq k init n (i + 1)
        (out.push (u.alloc k (init i)).ptr) := rfl

/-- `allocSeq` is `Store.allocSeqW` of the writers that write those fields, on the store the map
holds: the handles are those handles and the store is that store. The two are proved as one pair,
because the induction has to carry the map the first `n` allocations left. -/
private theorem allocSeq_eq_allocSeqW (k : K) (init : Nat → (f : Field k) → Ty f) :
    ∀ (n i : Nat) (u : MemMap K) (out : Array (Ptr k)),
      ((u.allocSeq k init n i out).1, (u.allocSeq k init n i out).2.store) =
        u.store.allocSeqW k
          (fun j => zeroW k fun m base => initFields (K := K) m base (init j) (fields k)) n i out
  | 0, _, _, _ => rfl
  | n + 1, i, _, _ => allocSeq_eq_allocSeqW k init n (i + 1) _ _

/-- A batch of allocations whose `i`-th writer writes the fields `init i` is `m` calls of `alloc`,
the `i`-th with `init i`: `allocBatchW_eq` for a per-index initializer, lifted to the slot map.

`slot_schema` generates a `newBatch` whose writers are straight lines of `writeField`s over values
let-bound per index; this is what takes such a batch to the generic `alloc`, so that `alloc`'s
laws apply to the objects it made. -/
theorem allocBatchW_eq_allocSeq (u : MemMap K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (h : ∀ i, WritesFields k (wr i)) (init : Nat → (f : Field k) → Ty f) (m : Nat)
    (out : Array (Ptr k))
    (hi : ∀ (i : Nat) (mem : Mem) (base : Nat),
      wr i mem base = initFields (K := K) mem base (init i) (fields k)) :
    u.allocBatchW k wr h m out = u.allocSeq k init m 0 out := by
  have hwr : wr = fun j mem base => initFields (K := K) mem base (init j) (fields k) := by
    funext j mem base; exact hi j mem base
  subst hwr
  have hs := allocSeq_eq_allocSeqW k init m 0 u out
  rw [← allocBatchW_eq u.store k _ m out] at hs
  refine Prod.ext (congrArg Prod.fst hs).symm (eq_of_store_eq (congrArg Prod.snd hs).symm)

/-- Free the object `p`, the block of each of its vector fields first. Freeing a dead pointer
changes nothing.

A block is reached only through the one slot word that holds it — no operation hands that address
to a caller and none copies it into another slot — so a vector field is its block's sole owner and
freeing the object frees the blocks. They go on their classes' free lists, so the next vector of
one of those classes lands in one of them and the top does not move
(`heapTop_free`, `heapTop_vnew_vnew`). -/
@[inline] def free (u : MemMap K) {k : K} (p : Ptr k) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.freeObj p, wf_freeObj h p, hv.freeObj p⟩

/-- `p` has been freed from `u`: its slot has moved past `p`'s generation, or is dead at it. -/
def Freed (u : MemMap K) {k : K} (p : Ptr k) : Prop := MemPrim.Freed u.store p

/-! ### The laws -/

theorem get_set_self (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.set p f v).get p f = v :=
  MemPrim.get_set_self u.store p f v h

theorem get_set_other (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (u.set p f v).get q g = u.get q g :=
  MemPrim.get_set_other u.store p q f g v hne

/-- `get_set_other` for two fields of the same object. -/
theorem get_set_field (u : MemMap K) {k : K} (p : Ptr k) {f g : Field k} (v : Ty f)
    (h : f ≠ g) : (u.set p f v).get p g = u.get p g :=
  get_set_other u p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

theorem get_dead (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p = false) :
    u.get p f = dflt f :=
  MemPrim.get_dead u.store p f h

/-- A write through a dead pointer changes nothing. `get_dead`, `alive_set` and `get_set_other`
say this much of what a reader can see; this says it of the map itself, so a write through a
handle that has been freed can be rewritten away wherever the store appears. -/
theorem set_dead (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p = false) : u.set p f v = u :=
  eq_of_store_eq (MemPrim.set_dead u.store p f v h)

theorem getA_eq_get (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) :
    u.getA p f h = u.get p f :=
  MemPrim.getA_eq_get u.store p f h

/-- `visit` is the test and then the read. -/
theorem visit_eq {β : Type} (u : MemMap K) {k : K} (p : Ptr k) (f : Field k)
    (live : u.alive p → Ty f → β) (dead : Unit → β) :
    u.visit p f live dead = if h : u.alive p then live h (u.get p f) else dead () :=
  Store.visit_eq u.store p f live dead

/-- One liveness check for two fields reads what two `get`s read. -/
theorem get2_eq (u : MemMap K) {k : K} (p : Ptr k) (f g : Field k) :
    u.get2 p f g = (u.get p f, u.get p g) :=
  Store.get2_eq u.store p f g

/-- One liveness check for a read and a write does what `set` of `get` does. -/
theorem modify_eq (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    u.modify p f g = u.set p f (g (u.get p f)) :=
  eq_of_store_eq (Store.modify_eq u.store p f g)

theorem alive_set (u : MemMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).alive q = u.alive q :=
  MemPrim.alive_set u.store p f v q

/-- A write that skips the liveness check writes what `set` writes. -/
theorem setA_eq_set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : u.setA p f v h = u.set p f v :=
  eq_of_store_eq (Store.setA_eq u.store p f v h)

/-- A second write to a field supersedes the first. -/
theorem set_set_self (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v w : Ty f) :
    (u.set p f v).set p f w = u.set p f w :=
  eq_of_store_eq (MemPrim.set_set_self u.store p f v w)

/-- A generated allocation commutes with a field write on a live object, even when both
objects use the same size class. The initializer is held fixed across the write. -/
theorem allocW_set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (hp : u.alive p) (k' : K) (wr : Mem → Nat → Mem) (hw : WritesFields k' wr) :
    (u.set p f v).allocW k' wr hw =
      ⟨(u.allocW k' wr hw).ptr, (u.allocW k' wr hw).store.set p f v⟩ := by
  refine Exists.elim hw fun init hi => ?_
  rw [allocW_eq _ _ _ hw init hi, allocW_eq _ _ _ hw init hi]
  have h := allocZ_set u.wf p f v hp k' init
  change Alloced.mk _ _ = Alloced.mk _ _
  congr 1
  · have hptr := congrArg Prod.fst h
    exact hptr
  · exact eq_of_store_eq (congrArg Prod.snd h)

theorem raw_ne_zero (u : MemMap K) {k : K} (p : Ptr k) (h : u.alive p) : p.raw ≠ 0 :=
  MemPrim.raw_ne_zero u.wf p h

theorem alloc_fresh (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.alive (u.alloc k init).ptr ∧
    u.alive (u.alloc k init).ptr = false ∧
    (∀ f, (u.alloc k init).store.get (u.alloc k init).ptr f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (u.alloc k init).ptr.raw) →
      (u.alloc k init).store.alive q = u.alive q ∧
        ∀ g : Field k', (u.alloc k init).store.get q g = u.get q g :=
  allocZ_fresh u.wf k init

/-- Allocating an object of another kind leaves a pointer's liveness alone, with no condition on
the pointer: two kinds with different kind numbers never share a slot, so the new object cannot be
the one `p` names. It is `alloc_fresh`'s last clause with the left disjunct, and it is what carries
a liveness proof across an `alloc`, so that one check covers a read and a write with an allocation
between them. -/
theorem alive_alloc_kind_ne (u : MemMap K) (k' : K) (init : (f : Field k') → Ty f)
    {k : K} (p : Ptr k) (h : kindIdx k ≠ kindIdx k') :
    (u.alloc k' init).store.alive p = u.alive p :=
  ((alloc_fresh u k' init).2.2.2 p (Or.inl h)).1

/-- The same of `allocW`, which is what a generated `new` is: `WritesFields` says it allocates
what some `alloc` allocates (`allocW_eq`), and the kind numbers still differ. -/
theorem alive_allocW_kind_ne (u : MemMap K) (k' : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k' wr) {k : K} (p : Ptr k) (h : kindIdx k ≠ kindIdx k') :
    (u.allocW k' wr hw).store.alive p = u.alive p :=
  -- The field values stay inside the proof: naming them in the goal would make `hw` their
  -- `Exists.intro`, which is `WritesFields` only up to unfolding it.
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k' wr hw init hi]
    exact alive_alloc_kind_ne u k' init p h

theorem free_dead (u : MemMap K) {k : K} (p : Ptr k) :
    (u.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (u.free p).alive q = u.alive q ∧ ∀ g : Field k', (u.free p).get q g = u.get q g :=
  MemPrim.freeObj_dead p

theorem freed_free_self (u : MemMap K) {k : K} (p : Ptr k) (h : u.alive p) :
    (u.free p).Freed p :=
  MemPrim.freed_freeObj_self p h

theorem not_alive_of_freed (u : MemMap K) {k : K} (p : Ptr k) (h : u.Freed p) :
    u.alive p = false :=
  MemPrim.not_alive_of_freed p h

theorem freed_set (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : u.Freed p) : (u.set q f v).Freed p :=
  MemPrim.freed_set p q f v h

theorem freed_free (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : u.Freed p) :
    (u.free q).Freed p :=
  MemPrim.freed_freeObj p q h

theorem freed_alloc (u : MemMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : u.Freed p) : (u.alloc k' init).store.Freed p :=
  freed_allocZ p k' init h u.wf

/-! ### The heap, in the slot map

The heap is part of the slot map a user works with: `malloc` and `mallocWrite` give a block's
address in `.ptr`, and the slot map's own operations (`set`, `alloc`, `free`, …) leave every heap
word and the top as they were, as the heap's operations leave every slot-map read as it was. -/

/-- The first heap address neither allocator has handed out; it starts at `1`, so `0` is no block.
A vector field's block is reused and so does not always come from here, but the top is still above
every block of the heap. -/
@[inline] def heapTop (u : MemMap K) : Nat := u.store.heapTop

/-- The heap word at address `a`; `0` where nothing was written. -/
@[inline] def heapRead (u : MemMap K) (a : Nat) : Nat := u.store.heapRead a

/- There is no `heapWrite` here: a write to an arbitrary address could overwrite a block's length or
another vector's elements. The heap is written by `mallocWrite`, to the block it makes, and by the
operations on vector fields. -/

/-- A block of `n` words: `.ptr` is its address, the old top, and the top moves `n` on. It writes
nothing. -/
@[inline] def malloc (u : MemMap K) (n : Nat) : Alloced Nat (MemMap K) :=
  match u with
  | ⟨st, h, hv⟩ =>
    let r := st.malloc n
    ⟨r.1, ⟨r.2, wf_malloc h n, hv.malloc n⟩⟩

/-- A block that holds `ws`, allocated and written in one pass; `.ptr` is its address. -/
@[inline] def mallocWrite (u : MemMap K) (ws : Array Nat) : Alloced Nat (MemMap K) :=
  match u with
  | ⟨st, h, hv⟩ =>
    let r := st.mallocWrite ws
    ⟨r.1, ⟨r.2, wf_mallocWrite h ws, hv.mallocWrite ws⟩⟩

theorem malloc_ptr (u : MemMap K) (n : Nat) : (u.malloc n).ptr = u.heapTop := by
  cases u; exact MemPrim.malloc_fst _ n

theorem heapTop_malloc (u : MemMap K) (n : Nat) : (u.malloc n).store.heapTop = u.heapTop + n := by
  cases u; exact MemPrim.heapTop_malloc _ n

theorem heapRead_malloc (u : MemMap K) (n a : Nat) :
    (u.malloc n).store.heapRead a = u.heapRead a := by
  cases u; exact MemPrim.heapRead_malloc _ n a

theorem mallocWrite_ptr (u : MemMap K) (ws : Array Nat) : (u.mallocWrite ws).ptr = u.heapTop := by
  cases u; exact MemPrim.mallocWrite_fst _ ws

theorem heapTop_mallocWrite (u : MemMap K) (ws : Array Nat) :
    (u.mallocWrite ws).store.heapTop = u.heapTop + ws.size := by
  cases u; exact MemPrim.heapTop_mallocWrite _ ws

theorem heapRead_mallocWrite (u : MemMap K) (ws : Array Nat) (j : Nat) :
    (u.mallocWrite ws).store.heapRead j =
      if u.heapTop ≤ j ∧ j < u.heapTop + ws.size then ws.getD (j - u.heapTop) 0
      else u.heapRead j := by
  cases u; exact MemPrim.heapRead_mallocWrite _ ws j

theorem heapRead_mallocWrite_block (u : MemMap K) (ws : Array Nat) {i : Nat} (h : i < ws.size) :
    (u.mallocWrite ws).store.heapRead (u.heapTop + i) = ws[i] := by
  cases u; exact MemPrim.heapRead_mallocWrite_block _ ws h

theorem heapRead_mallocWrite_of_lt (u : MemMap K) (ws : Array Nat) {j : Nat} (h : j < u.heapTop) :
    (u.mallocWrite ws).store.heapRead j = u.heapRead j := by
  cases u; exact MemPrim.heapRead_mallocWrite_of_lt _ ws h

/-- A block is disjoint from every block before it: a block taken from any later map starts at
or after where this one ends. -/
theorem malloc_disjoint (u u' : MemMap K) (n m : Nat) (h : (u.malloc n).store.heapTop ≤ u'.heapTop) :
    (u.malloc n).ptr + n ≤ (u'.malloc m).ptr := by
  rw [malloc_ptr, malloc_ptr, heapTop_malloc] at *
  omega

theorem mallocWrite_disjoint (u u' : MemMap K) (ws vs : Array Nat)
    (h : (u.mallocWrite ws).store.heapTop ≤ u'.heapTop) :
    (u.mallocWrite ws).ptr + ws.size ≤ (u'.mallocWrite vs).ptr := by
  rw [mallocWrite_ptr, mallocWrite_ptr, heapTop_mallocWrite] at *
  omega

theorem alive_malloc (u : MemMap K) (n : Nat) {k : K} (p : Ptr k) :
    (u.malloc n).store.alive p = u.alive p :=
  alive_of_tabs (tab_malloc u.store n) p

theorem alive_mallocWrite (u : MemMap K) (ws : Array Nat) {k : K} (p : Ptr k) :
    (u.mallocWrite ws).store.alive p = u.alive p :=
  alive_of_tabs (tab_mallocWrite u.store ws) p

theorem get_malloc (u : MemMap K) (n : Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.malloc n).store.get p f = u.get p f :=
  get_of_tabs (tab_malloc u.store n) p f

theorem get_mallocWrite (u : MemMap K) (ws : Array Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.mallocWrite ws).store.get p f = u.get p f :=
  get_of_tabs (tab_mallocWrite u.store ws) p f

theorem get2_malloc (u : MemMap K) (n : Nat) {k : K} (p : Ptr k) (f g : Field k) :
    (u.malloc n).store.get2 p f g = u.get2 p f g :=
  get2_of_tabs (tab_malloc u.store n) p f g

theorem get2_mallocWrite (u : MemMap K) (ws : Array Nat) {k : K} (p : Ptr k) (f g : Field k) :
    (u.mallocWrite ws).store.get2 p f g = u.get2 p f g :=
  get2_of_tabs (tab_mallocWrite u.store ws) p f g

/-- The slot map's operations leave the heap alone: the top and every word. -/
theorem heapTop_set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_set _ p f v)

theorem heapRead_set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (a : Nat) :
    (u.set p f v).heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_set _ p f v)

theorem heapTop_setA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (h : u.alive p) :
    (u.setA p f v h).heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_setA _ p f v h)

theorem heapRead_setA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (h : u.alive p)
    (a : Nat) : (u.setA p f v h).heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_setA _ p f v h)

theorem heapTop_modify (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    (u.modify p f g).heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_modify _ p f g)

theorem heapRead_modify (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f)
    (a : Nat) : (u.modify p f g).heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_modify _ p f g)

theorem heapTop_alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_allocW _ k _)

theorem heapRead_alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) (a : Nat) :
    (u.alloc k init).store.heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_allocW _ k _)

theorem heapTop_allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    (u.allocW k wr h).store.heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_allocW _ k (zeroW k wr))

theorem heapRead_allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (a : Nat) : (u.allocW k wr h).store.heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_allocW _ k (zeroW k wr))

/-- Freeing an object does not move the top: the blocks of its vector fields go on their classes'
free lists, not past the top. -/
theorem heapTop_free (u : MemMap K) {k : K} (p : Ptr k) : (u.free p).heapTop = u.heapTop := by
  cases u; exact MemPrim.heapTop_freeObj _ p

/-- A free leaves every heap word alone but the first of each block the object held, which becomes
the free list's link. For a kind with no vector field — `Vec k` is then empty — the condition is
vacuous and this is the unconditional law it was.

A word of another object's block is covered without the condition: see `vget_free_other`. -/
theorem heapRead_free (u : MemMap K) {k : K} (p : Ptr k) (a : Nat)
    (h : ∀ v : Vec k, u.store.vword p v ≠ 0 → a ≠ u.store.vword p v) :
    (u.free p).heapRead a = u.heapRead a := by
  cases u; exact MemPrim.heapRead_freeObj p h


/-! ### Vector fields

`vlen`, `vget`, `vset`, `vnew` and `vtoArray` take the vector field `v : Vec k` of the object `p`
(`VecSchema`). The laws need no hypothesis about the store: `vwf` is part of every `MemMap`. -/

/-- The length of a vector field; `0` for a dead object and for a vector that was never set. -/
@[inline] def vlen (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) : Nat := u.store.vlen p v

/-- Element `i` of a vector field, for `i` below its length. -/
@[inline] def vget (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat)
    (_h : i < u.vlen p v) : VecTy v := u.store.vget p v i

/-- `vget` that tests the index. -/
@[inline] def vget? (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) : Option (VecTy v) :=
  if i < u.vlen p v then some (u.store.vget p v i) else none

/-- `vget` that panics outside the vector and answers the all-zero-words value. -/
@[inline] def vget! (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) : VecTy v :=
  if i < u.vlen p v then u.store.vget p v i
  else
    -- the panic answers `decN` of zero words, so no `Inhabited` is asked of the element type
    have : Inhabited (VecTy v) := ⟨(vcodec v).decN fun _ => 0⟩
    panic! "FlatStore.MemMap.vget!: index out of range"

/-- Element `i` of a vector field becomes `x`, in place. -/
@[inline] def vset (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (_h : i < u.vlen p v) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.vset p v i x, wf_vset h p v i x, hv.vset p v i x⟩

/-- `vset` that tests the index. -/
@[inline] def vset? (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v) :
    Option (MemMap K) :=
  if h : i < u.vlen p v then some (u.vset p v i x h) else none

/-- `vset` that panics outside the vector and leaves the store alone. -/
@[inline] def vset! (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v) :
    MemMap K :=
  if h : i < u.vlen p v then u.vset p v i x h
  else
    have : Inhabited (MemMap K) := ⟨u⟩
    panic! "FlatStore.MemMap.vset!: index out of range"

/-- The vector field of a live object becomes `arr`, in a block of its own; the old block, if there
was one, goes back to the heap first, so a vector replaced by one of the same size class keeps its
place. A dead object changes nothing. -/
@[inline] def vnew (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v)) :
    MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.vnew p v arr, wf_vnew h p v arr, hv.vnew p v arr⟩

/-- The vector field of a live object becomes empty and its block, if it had one, goes back to the
heap. A dead object changes nothing.

This is not `vnew p v #[]`: an empty vector made by `vnew` still has a block, of one word, the
length. `vclear` leaves the field with no block at all. -/
@[inline] def vclear (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.vclear p v, wf_vclear h p v, hv.vclear p v⟩

/-- Append `x` to a vector field of a live object.

The block has the room of its size class, `2 ^ szCls (1 + len * words)`, so the element often goes
in where the block is; where it does not, the vector moves to a block of the next class up — at
least double the room — and the old block goes back to the heap. A dead object changes nothing.

A block holds no capacity word: its class is read off the length word it already holds, so a pushed
vector reads back through `vlen`, `vget` and `vtoArray` exactly as any other does. -/
@[inline] def vpush (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.vpush p v x, wf_vpush h p v x, hv.vpush p v x⟩

/-- What a `vmove` asks for: two live objects, two fields that are not the same field, and
elements that are the same number of words wide in both. -/
abbrev Movable (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k') :
    Prop :=
  u.alive p ∧ u.alive q ∧ (vcodec w).words = (vcodec v).words ∧
    (kindIdx k', q.raw, vindex w) ≠ (kindIdx k, p.raw, vindex v)

/-- Move the vector of `p`'s field `v` into `q`'s field `w`: `q`'s own block, if it had one, goes
back to the heap, `q` comes to hold the address `p` held, and `p` holds none.

No block is made and no word of one is copied, so the top does not move and the cost does not
depend on the length. It is the one operation in which a block changes the field that owns it. -/
@[inline] def vmove (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (_h : u.Movable p v q w) : MemMap K :=
  match u with
  | ⟨st, h, hv⟩ => ⟨st.vmove p v q w, wf_vmove h p v q w, hv.vmove p v q w⟩

/-- `vmove` that tests what it asks for. -/
@[inline] def vmove? (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k') :
    Option (MemMap K) :=
  if h : u.Movable p v q w then some (u.vmove p v q w h) else none

/-- `vmove` that tests what it asks for and panics, leaving the store alone. -/
@[inline] def vmove! (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k') :
    MemMap K :=
  if h : u.Movable p v q w then u.vmove p v q w h
  else
    have : Inhabited (MemMap K) := ⟨u⟩
    panic! "FlatStore.MemMap.vmove!: a dead object, one field, or elements of two widths"

/-- The whole vector field as an array. -/
def vtoArray (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) : Array (VecTy v) :=
  u.store.vtoArray p v

/-- The keys of two vector fields differ: two fields of one object, or of two objects. -/
abbrev vkey {k : K} (p : Ptr k) (v : Vec k) : Nat × Nat × Nat := (kindIdx k, p.raw, vindex v)

theorem vlen_vset (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (h : i < u.vlen p v) (q : Ptr k') (w : Vec k') : (u.vset p v i x h).vlen q w = u.vlen q w := by
  cases u; exact MemPrim.vlen_vset ‹_› p v i x q w

theorem vget_vset_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (h : i < u.vlen p v) :
    (u.vset p v i x h).vget p v i (by rw [vlen_vset]; exact h) = x := by
  cases u; exact MemPrim.vget_vset_self p v i x h

theorem vget_vset_idx (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (i j : Nat) (x : VecTy v)
    (h : i < u.vlen p v) (hj : j < u.vlen p v) (hij : j ≠ i) :
    (u.vset p v i x h).vget p v j (by rw [vlen_vset]; exact hj) = u.vget p v j hj := by
  cases u; exact MemPrim.vget_vset_idx p v i j x h hij

/-- Another vector field — of another object, or another field of this one — reads as before. -/
theorem vget_vset_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (h : i < u.vlen p v) (q : Ptr k') (w : Vec k') (j : Nat) (hj : j < u.vlen q w)
    (hne : vkey q w ≠ vkey p v) :
    (u.vset p v i x h).vget q w j (by rw [vlen_vset]; exact hj) = u.vget q w j hj := by
  cases u; exact MemPrim.vget_vset_other ‹_› p v i x h q w j hne hj

theorem alive_vset (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (h : i < u.vlen p v) (q : Ptr k') : (u.vset p v i x h).alive q = u.alive q :=
  alive_of_tabs (tab_vset u.store p v i x) q

theorem get_vset (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (i : Nat) (x : VecTy v)
    (h : i < u.vlen p v) (q : Ptr k') (f : Field k') : (u.vset p v i x h).get q f = u.get q f :=
  get_of_tabs (tab_vset u.store p v i x) q f

theorem vlen_vnew_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : u.alive p) : (u.vnew p v arr).vlen p v = arr.size := by
  cases u; exact MemPrim.vlen_vnew_self ‹_› p v arr hp

theorem vget_vnew_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : u.alive p) (i : Nat) (hi : i < arr.size) :
    (u.vnew p v arr).vget p v i (by rw [vlen_vnew_self u p v arr hp]; exact hi) = arr[i] := by
  cases u; exact MemPrim.vget_vnew_self ‹_› p v arr hp i hi

theorem vtoArray_vnew_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : u.alive p) : (u.vnew p v arr).vtoArray p v = arr := by
  cases u; exact MemPrim.vtoArray_vnew_self ‹_› p v arr hp

/-! #### Appending one element -/

/-- **A push makes the vector one longer.** -/
theorem vlen_vpush_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : u.alive p) : (u.vpush p v x).vlen p v = u.vlen p v + 1 := by
  cases u; exact MemPrim.vlen_vpush_self ‹_› p v x hp

/-- **The element appended is the last one.** -/
theorem vget_vpush_last (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : u.alive p) :
    (u.vpush p v x).vget p v (u.vlen p v) (by rw [vlen_vpush_self u p v x hp]; omega) = x := by
  cases u; exact MemPrim.vget_vpush_last _ p v x hp

/-- **Every element that was there is where it was.** -/
theorem vget_vpush_old (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : u.alive p) (i : Nat) (hi : i < u.vlen p v) :
    (u.vpush p v x).vget p v i (by rw [vlen_vpush_self u p v x hp]; omega) = u.vget p v i hi := by
  cases u; exact MemPrim.vget_vpush_old _ p v x hp i hi

/-- **A push is the array with one more element.** -/
theorem vtoArray_vpush (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : u.alive p) : (u.vpush p v x).vtoArray p v = (u.vtoArray p v).push x := by
  cases u; exact MemPrim.vtoArray_vpush ‹_› p v x hp

/-- Pushing onto a dead object's vector changes nothing. -/
theorem vpush_dead (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (hp : u.alive p = false) : u.vpush p v x = u := by
  cases u
  exact eq_of_store_eq (MemPrim.vpush_dead _ p v x hp)

theorem vlen_vpush_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (q : Ptr k') (w : Vec k') (hne : vkey q w ≠ vkey p v) :
    (u.vpush p v x).vlen q w = u.vlen q w := by
  by_cases hp : u.alive p = true
  · cases u; exact MemPrim.vlen_vpush_other ‹_› p v x hp q w hne
  · have e : (u.vpush p v x).store = u.store := by
      rw [vpush_dead u p v x (by simpa using hp)]
    show (u.vpush p v x).store.vlen q w = u.store.vlen q w
    rw [e]

theorem vget_vpush_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v)
    (q : Ptr k') (w : Vec k') (j : Nat) (hj : j < u.vlen q w)
    (hne : vkey q w ≠ vkey p v) :
    (u.vpush p v x).vget q w j (by rw [vlen_vpush_other u p v x q w hne]; exact hj) =
      u.vget q w j hj := by
  by_cases hp : u.alive p = true
  · cases u; exact MemPrim.vget_vpush_other ‹_› p v x hp q w j hne hj
  · have e : (u.vpush p v x).store = u.store := by
      rw [vpush_dead u p v x (by simpa using hp)]
    show (u.vpush p v x).store.vget q w j = u.store.vget q w j
    rw [e]

theorem alive_vpush (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (q : Ptr k') :
    (u.vpush p v x).alive q = u.alive q := by
  cases u; exact MemPrim.alive_vpush _ p v x q

theorem get_vpush (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (x : VecTy v) (q : Ptr k')
    (g : Field k') : (u.vpush p v x).get q g = u.get q g := by
  cases u; exact MemPrim.get_vpush _ p v x q g

/-- **A push into a block that has the room does not move the top.** The room is the size class's,
so the `arr.size + 1` words of the pushed vector need a block of their own only when they cross the
class, which happens a logarithmic number of times as a vector is grown one element at a time.

The `vnew` is what gives the field a block; `hc` is "the length one more is of the same class". -/
theorem heapTop_vpush_of_class_eq (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k)
    (arr : Array (VecTy v)) (x : VecTy v) (hp : u.alive p)
    (hc : szCls (1 + (arr.size + 1) * (vcodec v).words) =
      szCls (1 + arr.size * (vcodec v).words)) :
    ((u.vnew p v arr).vpush p v x).heapTop = (u.vnew p v arr).heapTop := by
  obtain ⟨st, hw, hv⟩ := u
  have hp' : st.alive p := hp
  have h1 : (st.vnew p v arr).alive p := by rw [MemPrim.alive_vnew]; exact hp'
  have hs : (st.vnew p v arr).vsize p v = 1 + arr.size * (vcodec v).words := by
    simp only [Store.vsize, MemPrim.vlen_vnew_self hv p v arr hp']
  show ((st.vnew p v arr).vpush p v x).heapTop = (st.vnew p v arr).heapTop
  refine MemPrim.heapTop_vpush_of_room _ p v x (MemPrim.vword_vnew_ne_zero hv p v arr hp') ?_
  rw [hs, show 1 + arr.size * (vcodec v).words + (vcodec v).words =
    1 + (arr.size + 1) * (vcodec v).words by rw [Nat.succ_mul]; omega]
  exact hc

/-! #### Moving a vector from one field to another -/

/-- **The field the vector arrived at is as long as the one it left was.** -/
theorem vlen_vmove_tgt (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : u.Movable p v q w) : (u.vmove p v q w h).vlen q w = u.vlen p v := by
  cases u; exact MemPrim.vlen_vmove_tgt ‹_› p v q w h

/-- **The field the vector left is empty.** -/
theorem vlen_vmove_src (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : u.Movable p v q w) : (u.vmove p v q w h).vlen p v = 0 := by
  cases u; exact MemPrim.vlen_vmove_src _ p v q w h

/-- Any other field — of either object or of a third — keeps its length. -/
theorem vlen_vmove_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (h : u.Movable p v q w) {k'' : K} (x : Ptr k'') (y : Vec k'')
    (h1 : vkey x y ≠ vkey p v) (h2 : vkey x y ≠ vkey q w) :
    (u.vmove p v q w h).vlen x y = u.vlen x y := by
  cases u; exact MemPrim.vlen_vmove_other ‹_› p v q w x y h1 h2

/-- **The elements arrive where they left**, for one field of two objects, which is where the two
element types are one type. -/
theorem vget_vmove_self (u : MemMap K) {k : K} (p q : Ptr k) (v : Vec k)
    (h : u.Movable p v q v) (i : Nat) (hi : i < u.vlen p v) :
    (u.vmove p v q v h).vget q v i (by rw [vlen_vmove_tgt u p v q v h]; exact hi) =
      u.vget p v i hi := by
  cases u; exact MemPrim.vget_vmove_self ‹_› p q v h i hi

/-- **The whole vector arrives.** -/
theorem vtoArray_vmove_self (u : MemMap K) {k : K} (p q : Ptr k) (v : Vec k)
    (h : u.Movable p v q v) : (u.vmove p v q v h).vtoArray q v = u.vtoArray p v := by
  cases u; exact MemPrim.vtoArray_vmove_self ‹_› p q v h

theorem vget_vmove_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (h : u.Movable p v q w) {k'' : K} (x : Ptr k'') (y : Vec k'') (j : Nat)
    (hj : j < u.vlen x y) (h1 : vkey x y ≠ vkey p v) (h2 : vkey x y ≠ vkey q w) :
    (u.vmove p v q w h).vget x y j
        (by rw [vlen_vmove_other u p v q w h x y h1 h2]; exact hj) = u.vget x y j hj := by
  cases u; exact MemPrim.vget_vmove_other ‹_› p v q w x y j h1 h2 hj

theorem alive_vmove (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : u.Movable p v q w) {k'' : K} (x : Ptr k'') :
    (u.vmove p v q w h).alive x = u.alive x := by
  cases u; exact MemPrim.alive_vmove _ p v q w x

theorem get_vmove (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : u.Movable p v q w) {k'' : K} (x : Ptr k'') (g : Field k'') :
    (u.vmove p v q w h).get x g = u.get x g := by
  cases u; exact MemPrim.get_vmove _ p v q w x g

/-- **A move does not move the top.** No block is made; the only one given back is the block the
arriving field held. -/
theorem heapTop_vmove (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (w : Vec k')
    (h : u.Movable p v q w) : (u.vmove p v q w h).heapTop = u.heapTop := by
  cases u; exact MemPrim.heapTop_vmove _ p v q w

/-! #### Emptying a vector field, and replacing one in its own block -/

theorem vlen_vclear_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) :
    (u.vclear p v).vlen p v = 0 := by
  cases u
  show (Store.vclear _ p v).vlen p v = 0
  simp [Store.vlen, MemPrim.vword_vclear_self]

theorem vlen_vclear_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (hne : vkey q w ≠ vkey p v) : (u.vclear p v).vlen q w = u.vlen q w := by
  cases u; exact MemPrim.vlen_vclear_other ‹_› p v q w hne

theorem vget_vclear_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k')
    (w : Vec k') (i : Nat) (hi : i < u.vlen q w) (hne : vkey q w ≠ vkey p v) :
    (u.vclear p v).vget q w i (by rw [vlen_vclear_other u p v q w hne]; exact hi) =
      u.vget q w i hi := by
  cases u; exact MemPrim.vget_vclear_other ‹_› p v q w i hi hne

theorem alive_vclear (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') :
    (u.vclear p v).alive q = u.alive q := by
  cases u; exact MemPrim.alive_vclear _ p v q

theorem get_vclear (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (q : Ptr k') (g : Field k') :
    (u.vclear p v).get q g = u.get q g := by
  cases u; exact MemPrim.get_vclear _ p v q g

/-- Emptying a vector field does not move the top: the block goes on its class's list. -/
theorem heapTop_vclear (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) :
    (u.vclear p v).heapTop = u.heapTop := by
  cases u; exact MemPrim.heapTop_vclear _ p v

/-- **A vector replaced by one of its own size class keeps its place.** `vnew` gives the old block
back to its class's free list before it asks for a new one, and that list hands the same block out
again, so the heap does not grow however many times a vector is replaced.

The first `vnew` is what gives the field a block to reuse; a field of a live object has one after
any `vnew` or any generated `new`/`setXs`, the empty array included. -/
theorem heapTop_vnew_vnew (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k)
    (arr brr : Array (VecTy v)) (hp : u.alive p)
    (hc : szCls (1 + brr.size * (vcodec v).words) = szCls (1 + arr.size * (vcodec v).words)) :
    ((u.vnew p v arr).vnew p v brr).heapTop = (u.vnew p v arr).heapTop := by
  obtain ⟨st, hw, hv⟩ := u
  have hp' : st.alive p := hp
  have h1 : (st.vnew p v arr).alive p := by rw [MemPrim.alive_vnew]; exact hp'
  have hs : (st.vnew p v arr).vsize p v = 1 + arr.size * (vcodec v).words := by
    simp only [Store.vsize, MemPrim.vlen_vnew_self hv p v arr hp']
  show ((st.vnew p v arr).vnew p v brr).heapTop = (st.vnew p v arr).heapTop
  exact MemPrim.heapTop_vnew_of_class_eq p v brr h1
    (MemPrim.vword_vnew_ne_zero hv p v arr hp')
    (by rw [size_blockWords, hs]; exact hc)

/-- Replacing a dead object's vector changes nothing. -/
theorem vnew_dead (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (hp : u.alive p = false) : u.vnew p v arr = u := by
  cases u
  simp only [alive] at hp
  simp only [vnew, Store.vnew, hp]
  simp

theorem vlen_vnew_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (q : Ptr k') (w : Vec k') (hne : vkey q w ≠ vkey p v) :
    (u.vnew p v arr).vlen q w = u.vlen q w := by
  by_cases hp : u.alive p = true
  · cases u; exact MemPrim.vlen_vnew_other ‹_› p v arr hp q w hne
  · have e : (u.vnew p v arr).store = u.store := by
      rw [vnew_dead u p v arr (by simpa using hp)]
    show (u.vnew p v arr).store.vlen q w = u.store.vlen q w
    rw [e]

theorem vget_vnew_other (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (q : Ptr k') (w : Vec k') (j : Nat) (hj : j < u.vlen q w) (hne : vkey q w ≠ vkey p v) :
    (u.vnew p v arr).vget q w j (by rw [vlen_vnew_other u p v arr q w hne]; exact hj) =
      u.vget q w j hj := by
  by_cases hp : u.alive p = true
  · cases u; exact MemPrim.vget_vnew_other ‹_› p v arr hp q w j hne hj
  · have e : (u.vnew p v arr).store = u.store := by
      rw [vnew_dead u p v arr (by simpa using hp)]
    show (u.vnew p v arr).store.vget q w j = u.store.vget q w j
    rw [e]

theorem alive_vnew (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (q : Ptr k') : (u.vnew p v arr).alive q = u.alive q := by
  cases u; exact MemPrim.alive_vnew p v arr q

theorem get_vnew (u : MemMap K) {k k' : K} (p : Ptr k) (v : Vec k) (arr : Array (VecTy v))
    (q : Ptr k') (f : Field k') : (u.vnew p v arr).get q f = u.get q f := by
  cases u; exact MemPrim.get_vnew p v arr q f

/-- A data write leaves every vector field alone. -/
theorem vlen_set (u : MemMap K) {k k' : K} (p : Ptr k) (f : Field k) (x : Ty f) (q : Ptr k')
    (w : Vec k') : (u.set p f x).vlen q w = u.vlen q w := by
  cases u; exact MemPrim.vlen_set _ p f x q w

theorem vget_set (u : MemMap K) {k k' : K} (p : Ptr k) (f : Field k) (x : Ty f) (q : Ptr k')
    (w : Vec k') (j : Nat) (hj : j < u.vlen q w) :
    (u.set p f x).vget q w j (by rw [vlen_set]; exact hj) = u.vget q w j hj := by
  cases u; exact MemPrim.vget_set _ p f x q w j

/-- A new object's vector fields are empty. -/
theorem vlen_alloc_self (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) (w : Vec k) :
    (u.alloc k init).store.vlen (u.alloc k init).ptr w = 0 := by
  cases u; exact MemPrim.vlen_allocZ_self ‹_› k init w

/-- Allocation leaves every other object's vector fields alone. -/
theorem vlen_alloc_other (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (w : Vec k') (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (u.alloc k init).ptr.raw) :
    (u.alloc k init).store.vlen q w = u.vlen q w := by
  cases u; exact MemPrim.vlen_allocZ_other ‹_› k init q w (by rw [← MemPrim.allocZ_fst]; exact hne)

theorem vget_alloc_other (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (w : Vec k') (j : Nat) (hj : j < u.vlen q w)
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (u.alloc k init).ptr.raw) :
    (u.alloc k init).store.vget q w j (by rw [vlen_alloc_other u k init q w hne]; exact hj) =
      u.vget q w j hj := by
  cases u; exact MemPrim.vget_allocZ_other ‹_› k init q w j (by rw [← MemPrim.allocZ_fst]; exact hne)

/-- Freeing an object empties its vector fields — their blocks are back on the heap's free lists —
and leaves every other object's alone. -/
theorem vlen_free_self (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) :
    (u.free p).vlen p v = 0 := by
  cases u; exact MemPrim.vlen_freeObj_self _ p v

theorem vlen_free_other (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (w : Vec k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (u.free p).vlen q w = u.vlen q w := by
  cases u; exact MemPrim.vlen_freeObj_other ‹_› p q w hne

/-- Another object's elements read as they did: the links a free writes land in the freed object's
own blocks, which the invariant keeps apart from this one. -/
theorem vget_free_other (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (w : Vec k') (i : Nat)
    (hi : i < u.vlen q w) (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (u.free p).vget q w i (by rw [vlen_free_other u p q w hne]; exact hi) = u.vget q w i hi := by
  cases u; exact MemPrim.vget_freeObj_other ‹_› p q w i hi hne

/-- The blocks of two vector fields do not overlap, and lie in `[1, top)`: the invariant, as a
statement about a map. -/
theorem vblocks (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (v : Vec k) (w : Vec k')
    (hne : vkey p v ≠ vkey q w) (hp : 0 < u.vlen p v) (hq : 0 < u.vlen q w) :
    u.store.vend p v ≤ u.store.vword q w ∨ u.store.vend q w ≤ u.store.vword p v := by
  have h0p : u.store.vword p v ≠ 0 := vlen_pos_of_lt hp
  have h0q : u.store.vword q w ≠ 0 := vlen_pos_of_lt hq
  exact u.vwf.disj p q v w hne h0p h0q

theorem vblock_fit (u : MemMap K) {k : K} (p : Ptr k) (v : Vec k) (hp : 0 < u.vlen p v) :
    1 ≤ u.store.vword p v ∧ u.store.vend p v ≤ u.heapTop := by
  have h0 := vlen_pos_of_lt hp
  exact ⟨Nat.pos_of_ne_zero h0, u.vwf.fit p v h0⟩


/-- Another field of the same object keeps its vector when one is replaced. -/
theorem vlen_vnew_field (u : MemMap K) {k : K} (p : Ptr k) (v w : Vec k)
    (arr : Array (VecTy v)) (h : v ≠ w) : (u.vnew p v arr).vlen p w = u.vlen p w :=
  vlen_vnew_other u p v arr p w (fun e => h (vindex_inj (congrArg (fun t => t.2.2) e).symm))

theorem vget_vnew_field (u : MemMap K) {k : K} (p : Ptr k) (v w : Vec k)
    (arr : Array (VecTy v)) (h : v ≠ w) (j : Nat) (hj : j < u.vlen p w) :
    (u.vnew p v arr).vget p w j (by rw [vlen_vnew_field u p v w arr h]; exact hj) =
      u.vget p w j hj :=
  vget_vnew_other u p v arr p w j hj (fun e => h (vindex_inj (congrArg (fun t => t.2.2) e).symm))

theorem vlen_vset_field (u : MemMap K) {k : K} (p : Ptr k) (v w : Vec k) (i : Nat)
    (x : VecTy v) (h : i < u.vlen p v) : (u.vset p v i x h).vlen p w = u.vlen p w :=
  vlen_vset u p v i x h p w

theorem vlen_vpush_field (u : MemMap K) {k : K} (p : Ptr k) (v w : Vec k) (x : VecTy v)
    (h : v ≠ w) : (u.vpush p v x).vlen p w = u.vlen p w :=
  vlen_vpush_other u p v x p w (fun e => h (vindex_inj (congrArg (fun t => t.2.2) e).symm))

theorem vget_vpush_field (u : MemMap K) {k : K} (p : Ptr k) (v w : Vec k) (x : VecTy v)
    (h : v ≠ w) (j : Nat) (hj : j < u.vlen p w) :
    (u.vpush p v x).vget p w j (by rw [vlen_vpush_field u p v w x h]; exact hj) =
      u.vget p w j hj :=
  vget_vpush_other u p v x p w j hj (fun e => h (vindex_inj (congrArg (fun t => t.2.2) e).symm))

/-- A new object (`allocW`, which is what a generated `new` is) is alive. -/
theorem alive_allocW_self (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    (u.allocW k wr h).store.alive (u.allocW k wr h).ptr = true := by
  obtain ⟨init, hi⟩ := h
  rw [allocW_eq u k wr ⟨init, hi⟩ init hi]
  exact (alloc_fresh u k init).1


end MemMap

end MemPrim
end FlatStore

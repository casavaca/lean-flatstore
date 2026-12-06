import Bytestore.MemPrim.Store

/-!
# The laws

The laws of the slot map, proved about the definitions of `Store.lean` — the ones that run. There
is no model and no refinement: each law is about the memory the machine writes.

Every law is unconditional. Nothing here bounds the number of slots, the size of a pointer or the
value of a field: the memory is unbounded in the logic, and the run-time aborts of `Mem` stand for
out of memory the way `Array`'s do.
-/

namespace Bytestore
namespace MemPrim
open Schema

variable {K : Type} [Schema K]

/-! ## A run of writes -/

theorem read_writeRange (m : Mem) (o : Nat) (w : Nat → Nat) (wide : Bool) (n : Nat)
    (hw : ∀ i, i < n → wide = true ∨ w i < 2 ^ 64) (j : Nat) :
    (writeRange m o w wide n).read j = if o ≤ j ∧ j < o + n then w (j - o) else m.read j := by
  induction n with
  | zero =>
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    have ihn := ih (fun i hi => hw i (by omega))
    show (writeOne (writeRange m o w wide n) (o + n) (w n) wide).read j = _
    unfold writeOne
    by_cases hj : j = o + n
    · -- The word just written.
      subst hj
      rw [ite_eq_left (show o ≤ o + n ∧ o + n < o + (n + 1) from ⟨by omega, by omega⟩),
        show o + n - o = n from by omega]
      by_cases hd : wide = true
      · rw [ite_eq_left hd, Mem.read_write_self]
      · rw [ite_eq_right (by simpa using hd), Mem.read_writeU64, ite_eq_left rfl,
          Nat.toUInt64_eq, UInt64.toNat_ofNat']
        rcases hw n (by omega) with hd' | hlt
        · exact absurd hd' hd
        · exact Nat.mod_eq_of_lt hlt
    · -- Another address: the write leaves it, and the rest of the run gives it.
      have hother : (if wide then (writeRange m o w wide n).write (o + n) (w n)
          else (writeRange m o w wide n).writeU64 (o + n) (w n).toUInt64).read j =
          (writeRange m o w wide n).read j := by
        by_cases hd : wide = true
        · rw [ite_eq_left hd]; exact Mem.read_write_of_ne _ _ hj
        · rw [ite_eq_right (by simpa using hd)]; exact Mem.read_writeU64_of_ne _ _ hj
      rw [hother, ihn]
      by_cases hin : o ≤ j ∧ j < o + n
      · rw [ite_eq_left hin, ite_eq_left (show o ≤ j ∧ j < o + (n + 1) from ⟨hin.1, by omega⟩)]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]

/-- Every word of a field reads back what was written. -/
theorem read_writeField_self (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    {j : Nat} (h1 : o ≤ j) (h2 : j < o + (codec f).words) :
    (writeField m o f v).read j = (codec f).encN v ⟨j - o, by omega⟩ := by
  unfold writeField
  rw [read_writeRange m o _ _ _ (fun i hi => ?_) j, ite_eq_left ⟨h1, h2⟩]
  · unfold wordsOf
    rw [dite_eq_left (show j - o < (codec f).words by omega)]
  · unfold wordsOf
    rw [dite_eq_left hi]
    by_cases hd : (codec f).wide = true
    · exact Or.inl hd
    · exact Or.inr ((codec f).encN_lt (by simpa using hd) v _)

/-- Writing a field leaves every address outside it alone. -/
theorem read_writeField_other (m : Mem) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    {j : Nat} (h : ¬ (o ≤ j ∧ j < o + (codec f).words)) :
    (writeField m o f v).read j = m.read j := by
  unfold writeField
  rw [read_writeRange m o _ _ _ (fun i hi => ?_) j, ite_eq_right h]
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

/-! ## The tables of a store -/

theorem tab_modifyTab_self (st : Store K) (c : Nat) (hc : c < st.tabs.size) (g : Table → Table) :
    (st.modifyTab c g).tab c = g (st.tab c) := by
  unfold Store.modifyTab Store.tab
  cases st with
  | mk tabs =>
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_left rfl,
      Array.getElem?_eq_getElem hc]
    rfl

theorem tab_modifyTab_other (st : Store K) (c c' : Nat) (hne : c ≠ c') (g : Table → Table) :
    (st.modifyTab c g).tab c' = st.tab c' := by
  unfold Store.modifyTab Store.tab
  cases st with
  | mk tabs =>
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right hne]

@[simp] theorem size_modifyTab (st : Store K) (c : Nat) (g : Table → Table) :
    (st.modifyTab c g).tabs.size = st.tabs.size := by
  cases st with | mk tabs => simp [Store.modifyTab]

/-! ## Reading and writing a field

`alive` is one read and one comparison, so a write that leaves the header alone leaves liveness
alone, and a write to one field's words leaves every other field's reads alone.
-/

theorem alive_iff (st : Store K) {k : K} (p : Ptr k) :
    st.alive p = true ↔
      (st.tab (cls k)).hdr.read (slotOf p.raw) = mkHdr (kindIdx k) (genOf p.raw) := by
  unfold Store.alive aliveRaw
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

/-- Writing a field does not change which objects are alive: the header is a memory of its own. -/
theorem alive_set (st : Store K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k')
    (hsize : cls k < st.tabs.size) : (st.set p f v).alive q = st.alive q := by
  unfold Store.set
  by_cases hp : st.alive p
  case neg => rw [ite_eq_right (by simpa using hp)]
  case pos =>
    rw [ite_eq_left hp]
    unfold Store.alive aliveRaw
    by_cases hc : cls k' = cls k
    · rw [hc, tab_modifyTab_self st (cls k) hsize _]
    · rw [tab_modifyTab_other st (cls k) (cls k') (fun e => hc e.symm) _]

/-- A dead pointer reads the default value. -/
theorem get_dead (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p = false) :
    st.get p f = dflt f := by
  unfold Store.get
  rw [ite_eq_right (by simpa using h)]

/-- `getA` reads what `get` reads. -/
theorem getA_eq_get (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = st.get p f := by
  unfold Store.get Store.getA
  rw [ite_eq_left h]

/-- Writing a field of a live object, then reading it, gives the written value. -/
theorem get_set_self (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) (hsize : cls k < st.tabs.size) : (st.set p f v).get p f = v := by
  have halive : (st.set p f v).alive p = true := by rw [alive_set st p f v p hsize]; exact h
  unfold Store.get
  rw [ite_eq_left halive]
  have hfit := index_fit (K := K) f
  have htab : ((st.set p f v).tab (cls k)).fld =
      writeField (st.tab (cls k)).fld (off (slotWidth k) p.raw (index f)) f v := by
    unfold Store.set
    rw [ite_eq_left h, tab_modifyTab_self st (cls k) hsize _]
  -- A field's words sit at the field's address and on from it.
  have hoff : ∀ i : Nat, off (slotWidth k) p.raw (index f + i) =
      off (slotWidth k) p.raw (index f) + i := by
    intro i; unfold off; omega
  have hread : readF ((st.set p f v).tab (cls k)) (slotWidth k) p.raw f =
      (codec f).encN v := by
    funext i
    unfold readF
    rw [htab, hoff i.val,
      read_writeField_self _ _ f v (by omega) (by have := i.isLt; omega)]
    congr 1
    apply Fin.ext
    simp
  rw [hread, (codec f).decN_encN]

/-- Writing one location leaves every other location unchanged.

A location is a kind, a pointer and a field index, as `Schema.loc` says. The two accesses touch
one address only if they are in one class at one slot, and then both objects are live at that
slot, so they are the same object of the same kind and the fields differ — and the words of two
fields of a kind do not overlap.
-/
theorem get_set_other (st : Store K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g)
    (hsize : cls k < st.tabs.size) : (st.set p f v).get q g = st.get q g := by
  have hq : (st.set p f v).alive q = st.alive q := alive_set st p f v q hsize
  unfold Store.get
  rw [hq]
  by_cases hqa : st.alive q = true
  case neg => rw [ite_eq_right hqa, ite_eq_right hqa]
  case pos =>
  rw [ite_eq_left hqa, ite_eq_left hqa]
  -- The words the read touches are the same words.
  have hreadeq : readF ((st.set p f v).tab (cls k')) (slotWidth k') q.raw g =
      readF (st.tab (cls k')) (slotWidth k') q.raw g := by
    by_cases hp : st.alive p = true
    case neg =>
      have hst : st.set p f v = st := by
        unfold Store.set
        rw [ite_eq_right hp]
      rw [hst]
    case pos =>
    by_cases hc : cls k' = cls k
    case neg =>
      have hst : (st.set p f v).tab (cls k') = st.tab (cls k') := by
        unfold Store.set
        rw [ite_eq_left hp]
        exact tab_modifyTab_other st (cls k) (cls k') (fun e => hc e.symm) _
      rw [hst]
    case pos =>
    have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
    have htab : ((st.set p f v).tab (cls k')).fld =
        writeField (st.tab (cls k)).fld (off (slotWidth k) p.raw (index f)) f v := by
      unfold Store.set
      rw [ite_eq_left hp, hc, tab_modifyTab_self st (cls k) hsize _]
    have hfld : (st.tab (cls k')).fld = (st.tab (cls k)).fld := by rw [hc]
    funext i
    unfold readF
    rw [htab, hfld]
    refine read_writeField_other _ _ f v ?_
    intro ⟨h1, h2⟩
    -- The two addresses are in one slot's window, so the slots and the offsets meet.
    have hfitf := index_fit (K := K) f
    have hfitg := index_fit (K := K) g
    have hwlt : index g + i.val < slotWidth k := by
      have h3 := i.isLt
      have h4 : index g + (codec g).words ≤ slotWidth k := by rw [← hw]; exact hfitg
      omega
    have hj : off (slotWidth k') q.raw (index g + i.val) =
        slotOf q.raw * slotWidth k + (index g + i.val) := by
      unfold off; rw [hw]
    rw [hj] at h1 h2
    unfold off at h1 h2
    obtain ⟨hs, hb1, hb2⟩ :=
      slot_eq_of_mem (w := slotWidth k) (s := slotOf q.raw) (a := index g + i.val)
        (s' := slotOf p.raw) (b := index f) (n := (codec f).words) hwlt hfitf h1 h2
    -- One slot, both live: one object, one kind, so the fields differ.
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot hc hp hqa hs
    have hkk : k = k' := kindIdx_inj hk
    subst hkk
    have hfg : f ≠ g := by
      intro e
      exact hne (by unfold loc; rw [hraw, e])
    rcases index_disj (K := K) hfg with h | h <;> omega

  rw [hreadeq]

/-- A live pointer is not the default pointer `⟨0⟩`: a live slot's generation is at least one,
which `Wf` below keeps. -/
theorem raw_ne_zero_of_gen {k : K} (p : Ptr k) (hg : 1 ≤ genOf p.raw) : p.raw ≠ 0 := by
  intro e
  rw [e] at hg
  unfold genOf at hg
  omega

/-! ## What a store keeps true

The free list lives in the headers of the slots that are on it, so what a store keeps true has to
say what that list is. It is said with an existential: there is a list of slots that the headers
thread, and every slot on it is dead, below `next`, and able to take another generation.

Nothing here bounds the number of slots, the size of a pointer or a field's value.
-/

/-- The free list the headers thread, from a head of `s + 1` (or `0` for the empty list). -/
inductive FreeList (hdr : Mem) : Nat → List Nat → Prop
  | nil : FreeList hdr 0 []
  | cons {s : Nat} {rest : List Nat} :
      FreeList hdr (linkOf (hdr.read s)) rest → FreeList hdr (s + 1) (s :: rest)

/-- Writing a header that is not on the free list leaves the list as it was. -/
theorem FreeList.write_other {hdr : Mem} {hd : Nat} {l : List Nat} (h : FreeList hdr hd l)
    (i v : Nat) (hi : i ∉ l) : FreeList (hdr.write i v) hd l := by
  induction h with
  | nil => exact .nil
  | @cons s rest hch ih =>
    refine .cons ?_
    rw [Mem.read_write_of_ne _ v (fun e => hi (by rw [e]; exact List.mem_cons_self))]
    exact ih (fun hm => hi (List.mem_cons_of_mem _ hm))

/-- An empty list has a zero head, and a zero head an empty list. -/
theorem FreeList.head_zero_iff {hdr : Mem} {hd : Nat} {l : List Nat} (h : FreeList hdr hd l) :
    hd = 0 ↔ l = [] := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ => exact ⟨fun e => by omega, fun e => by simp at e⟩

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

/-- What a store keeps true: one table per class, each of them well formed. -/
structure Wf (st : Store K) : Prop where
  size : st.tabs.size = numCls
  tabs : ∀ c, TabWf (st.tab c)

theorem tabWf_empty : TabWf Table.empty :=
  ⟨⟨[], .nil, List.nodup_nil, by simp⟩, fun _ _ => rfl, fun s h => by
    rw [show Table.empty.hdr.read s = 0 from rfl] at h
    exact absurd h (by simp)⟩

theorem wf_empty : Wf (Store.empty (K := K)) := by
  refine ⟨by simp [Store.empty, numCls], fun c => ?_⟩
  unfold Store.tab Store.empty
  by_cases hc : c < numCls
  · simp only
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hc), Array.getElem_replicate]
    exact tabWf_empty
  · simp only
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by simp; omega)]
    exact tabWf_empty

/-- A live slot is a slot in use: a slot never used holds a zero header, which is not alive. -/
theorem slot_lt_next {t : Table} (h : TabWf t) {kd r : Nat} (ha : aliveRaw t kd r = true) :
    slotOf r < t.next := by
  rcases Nat.lt_or_ge (slotOf r) t.next with hlt | hge
  · exact hlt
  · rw [aliveRaw, beq_iff_eq, h.above _ hge] at ha
    exact absurd ha.symm (by simp [mkHdr])

/-! ## Freeing -/

theorem tabWf_freeAt {t : Table} (h : TabWf t) {kd r : Nat} (ha : aliveRaw t kd r = true) :
    TabWf (freeAt t r) := by
  have hgen := genOf_le r
  have hslot : slotOf r < t.next := slot_lt_next h ha
  have hodd : hdrAlive (t.hdr.read (slotOf r)) = true := by
    rw [aliveRaw, beq_iff_eq] at ha
    rw [ha]
    exact mkHdr_alive _ _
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
        ⟨t.hdr.write (slotOf r) (deadHdr t.freeHead (genOf r)), t.fld, t.next, slotOf r + 1⟩ := by
      unfold freeAt
      cases t
      dsimp only
      rw [ite_eq_left hret]
    rw [hf]
    refine ⟨⟨slotOf r :: l, ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      refine .cons ?_
      rw [Mem.read_write_self, linkOf_deadHdr hgen]
      exact hl.write_other _ _ hnotmem
    · exact List.nodup_cons.mpr ⟨hnotmem, hnd⟩
    · intro s hs
      dsimp only
      rcases List.mem_cons.mp hs with hs' | hs'
      · subst hs'
        rw [Mem.read_write_self]
        exact ⟨hslot, deadHdr_not_alive _ _, by rw [genOfH_deadHdr hgen]; omega⟩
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
      · rw [hsame, Mem.read_write_self, deadHdr_not_alive] at hs
        exact absurd hs (by simp)
      · rw [Mem.read_write_of_ne _ _ hsame] at hs ⊢
        exact h.live_gen s hs
  case neg =>
    -- The slot is retired: the list does not change.
    have hf : freeAt t r =
        ⟨t.hdr.write (slotOf r) (deadHdr 0 (genOf r)), t.fld, t.next, t.freeHead⟩ := by
      unfold freeAt
      cases t
      dsimp only
      rw [ite_eq_right hret]
    rw [hf]
    refine ⟨⟨l, ?_, hnd, ?_⟩, ?_, ?_⟩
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
      · rw [hsame, Mem.read_write_self, deadHdr_not_alive] at hs
        exact absurd hs (by simp)
      · rw [Mem.read_write_of_ne _ _ hsame] at hs ⊢
        exact h.live_gen s hs

theorem wf_free {st : Store K} (h : Wf st) {k : K} (p : Ptr k) : Wf (st.free p) := by
  unfold Store.free
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]; exact h
  case pos =>
    rw [ite_eq_left hp]
    refine ⟨by rw [size_modifyTab]; exact h.size, fun c => ?_⟩
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) (by rw [h.size]; exact cls_lt k) _]
      exact tabWf_freeAt (h.tabs (cls k)) hp
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
      exact h.tabs c

/-- Liveness and reads only look at the class's table, so an untouched table says nothing
changed, and a pointer dead on both sides reads the default on both sides. -/
theorem same_of_tab_eq {st st' : Store K} {k' : K} (q : Ptr k') (g : Field k')
    (ht : st'.tab (cls k') = st.tab (cls k')) :
    st'.alive q = st.alive q ∧ st'.get q g = st.get q g := by
  refine ⟨by unfold Store.alive aliveRaw; rw [ht], ?_⟩
  unfold Store.get Store.alive aliveRaw readF
  rw [ht]

theorem same_of_dead {st st' : Store K} {k' : K} (q : Ptr k') (g : Field k')
    (h1 : st'.alive q = false) (h2 : st.alive q = false) :
    st'.alive q = st.alive q ∧ st'.get q g = st.get q g := by
  refine ⟨by rw [h1, h2], ?_⟩
  unfold Store.get
  rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]

/-- After `free`, the pointer is dead and every other object is as it was. -/
theorem free_dead {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (hsize : cls k < st.tabs.size) :
    (st.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (st.free p).alive q = st.alive q ∧ (st.free p).get q g = st.get q g := by
  have hgen := genOf_le p.raw
  by_cases hp : st.alive p = true
  case neg =>
    -- Freeing a dead pointer changes nothing.
    have hst : st.free p = st := by unfold Store.free; rw [ite_eq_right hp]
    rw [hst]
    exact ⟨by simpa using hp, fun q g _ => ⟨rfl, rfl⟩⟩
  case pos =>
  -- The tables after the free.
  have htab : (st.free p).tab (cls k) = freeAt (st.tab (cls k)) p.raw := by
    unfold Store.free
    rw [ite_eq_left hp, tab_modifyTab_self st (cls k) hsize _]
  have hother : ∀ c, c ≠ cls k → (st.free p).tab c = st.tab c := by
    intro c hc
    unfold Store.free
    rw [ite_eq_left hp]
    exact tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _
  have hfld : (freeAt (st.tab (cls k)) p.raw).fld = (st.tab (cls k)).fld := by
    unfold freeAt
    cases st.tab (cls k)
    dsimp only
    split <;> rfl
  have hhdr : ∀ s, s ≠ slotOf p.raw →
      (freeAt (st.tab (cls k)) p.raw).hdr.read s = (st.tab (cls k)).hdr.read s := by
    intro s hs
    unfold freeAt
    cases st.tab (cls k)
    dsimp only
    split <;> exact Mem.read_write_of_ne _ _ hs
  have hhdr_self : (freeAt (st.tab (cls k)) p.raw).hdr.read (slotOf p.raw) =
      deadHdr (if genOf p.raw < maxGen then (st.tab (cls k)).freeHead else 0) (genOf p.raw) := by
    unfold freeAt
    cases st.tab (cls k)
    dsimp only
    split <;> rw [Mem.read_write_self]
  -- A pointer at the freed slot is dead afterwards, whatever its kind: the header is dead.
  have hdead : ∀ {k' : K} (q : Ptr k'), cls k' = cls k → slotOf q.raw = slotOf p.raw →
      (st.free p).alive q = false := by
    intro k' q hc hs
    rw [← Bool.not_eq_true]
    intro ha
    rw [alive_iff, hc, htab, hs, hhdr_self] at ha
    exact mkHdr_ne_deadHdr (kindIdx k') (genOf q.raw) _ _ ha.symm
  refine ⟨hdead p rfl rfl, fun {k'} q g hne => ?_⟩
  by_cases hc : cls k' = cls k
  case neg => exact same_of_tab_eq q g (hother (cls k') hc)
  case pos =>
  by_cases hs : slotOf q.raw = slotOf p.raw
  · -- The freed slot: `q` was dead there already, since `p` was the live object.
    refine same_of_dead q g (hdead q hc hs) ?_
    rw [← Bool.not_eq_true]
    intro hqa
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot hc hp hqa hs
    rcases hne with hne | hne
    · exact hne hk.symm
    · exact hne hraw.symm
  · -- Another slot: its header and its words are untouched.
    refine ⟨?_, ?_⟩
    · unfold Store.alive aliveRaw
      rw [hc, htab, hhdr _ hs]
    · unfold Store.get Store.alive aliveRaw readF
      rw [hc, htab, hhdr _ hs, hfld]

end MemPrim
end Bytestore

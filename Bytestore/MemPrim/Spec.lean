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

omit [Schema K] in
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

/-- What a non-empty free list says about its head. -/
theorem FreeList.head_eq {hdr : Mem} {hd s : Nat} {rest : List Nat}
    (h : FreeList hdr hd (s :: rest)) :
    hd = s + 1 ∧ FreeList hdr (linkOf (hdr.read s)) rest := by
  cases h with
  | cons hch => exact ⟨rfl, hch⟩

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
theorem free_dead {st : Store K} {k : K} (p : Ptr k) (hsize : cls k < st.tabs.size) :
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

/-! ## Allocating

`claim` takes the first slot on the free list, or the next never-used one. Either way the slot it
takes was dead, and the generation it gives is one more than the one the slot's header holds, so
the pointer it returns was dead before and is alive after.
-/

/-- The slot `claim` takes. -/
@[inline] def claimSlot (t : Table) : Nat :=
  if t.freeHead == 0 then t.next else t.freeHead - 1

/-- The generation `claim` gives it. -/
@[inline] def claimGen (t : Table) : Nat := genOfH (t.hdr.read (claimSlot t)) + 1

theorem claim_eq (t : Table) (kd : Nat) :
    claim t kd = (mkRaw (claimSlot t) (claimGen t),
      ⟨t.hdr.write (claimSlot t) (mkHdr kd (claimGen t)), t.fld,
        if t.freeHead == 0 then t.next + 1 else t.next,
        if t.freeHead == 0 then 0 else linkOf (t.hdr.read (claimSlot t))⟩) := by
  cases t with
  | mk hdr fld next head =>
    by_cases hh : (head == 0) = true
    · simp only [claim, claimSlot, claimGen, hh, ite_true]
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
    have hs : t.freeHead = s + 1 := (FreeList.head_eq hl).1
    have hmem' := hmem s (by rw [hc]; exact List.mem_cons_self)
    rw [hs]
    simpa using ⟨hmem'.2.1, hmem'.2.2, hmem'.1⟩

/-- Claiming a slot keeps the invariant: the slot leaves the free list, or `next` moves past it,
and the header it gets is a live one with a generation the slot has not had. -/
theorem tabWf_claim {t : Table} (h : TabWf t) (kd : Nat) : TabWf (claim t kd).2 := by
  obtain ⟨hdead, hgen, hlt⟩ := claim_slot_dead h
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  have hgle : claimGen t ≤ maxGen := by unfold claimGen; omega
  rw [claim_eq t kd]
  by_cases hh : (t.freeHead == 0) = true
  · -- The never-used slot: the list does not change, and `next` moves past the slot.
    have hslot : claimSlot t = t.next := by unfold claimSlot; rw [ite_eq_left hh]
    -- A zero head means the list was empty, and it stays empty.
    have hnil : l = [] := (hl.head_zero_iff).mp (by simpa using hh)
    refine ⟨⟨[], ?_, List.nodup_nil, ?_⟩, ?_, ?_⟩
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
  · -- The first slot on the list: the list loses its head.
    have hne : t.freeHead ≠ 0 := by simpa using hh
    have hl' : l ≠ [] := fun e => hne ((hl.head_zero_iff).mpr e)
    obtain ⟨sh, rest, hc⟩ := List.exists_cons_of_ne_nil hl'
    rw [hc] at hl
    have hs : t.freeHead = sh + 1 := (FreeList.head_eq hl).1
    have hslot : claimSlot t = sh := by
      unfold claimSlot
      rw [ite_eq_right hh, hs]
      omega
    have hltn : claimSlot t < t.next := by rw [ite_eq_right hh] at hlt; exact hlt
    have hrest : FreeList t.hdr (linkOf (t.hdr.read sh)) rest := (FreeList.head_eq hl).2
    have hndrest : sh ∉ rest ∧ rest.Nodup := by
      rw [hc] at hnd
      exact List.nodup_cons.mp hnd
    refine ⟨⟨rest, ?_, hndrest.2, ?_⟩, ?_, ?_⟩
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

/-! ### `alloc`, as a claim and a run of field writes

`alloc` takes the table out of the array before it writes, so that nothing is shared; these two
say what it leaves behind, by the table of each class.
-/

/-- The table `alloc` leaves for the class it allocated in. -/
def allocTab (t : Table) (k : K) (init : (f : Field k) → Ty f) : Table :=
  match claim t (kindIdx k) with
  | (r, t') => ⟨t'.hdr, initFields (K := K) t'.fld (slotWidth k) r init (fields k), t'.next,
      t'.freeHead⟩

theorem fst_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f)
    (hc : cls k < st.tabs.size) :
    ((st.alloc k init).1).raw = (claim (st.tab (cls k)) (kindIdx k)).1 := by
  cases st with
  | mk tabs =>
    have hc' : cls k < tabs.size := hc
    unfold Store.alloc Store.tab
    simp only [Array.swapAt!, Array.swapAt, dite_eq_left hc', Array.getElem!_eq_getD]
    rfl

theorem tab_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f)
    (hc : cls k < st.tabs.size) (c : Nat) :
    (st.alloc k init).2.tab c =
      if c = cls k then allocTab (st.tab (cls k)) k init else st.tab c := by
  cases st with
  | mk tabs =>
    have hc' : cls k < tabs.size := hc
    have hgi : (⟨tabs⟩ : Store K).tab (cls k) = tabs[cls k] := by
      unfold Store.tab
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hc']
      rfl
    have halloc : ((⟨tabs⟩ : Store K).alloc k init).2 =
        ⟨(tabs.set (cls k) Table.empty hc').set! (cls k)
          (allocTab ((⟨tabs⟩ : Store K).tab (cls k)) k init)⟩ := by
      unfold Store.alloc allocTab
      simp only [Array.swapAt!, Array.swapAt, dite_eq_left hc', hgi]
    rw [halloc]
    by_cases e : c = cls k
    · rw [ite_eq_left e, e]
      unfold Store.tab
      simp only
      rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds]
      simp [hc']
    · rw [ite_eq_right e]
      unfold Store.tab
      simp only
      rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getElem!_eq_getD,
        Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
        ite_eq_right (fun x => e x.symm), Array.getElem?_set_ne (ne := fun x => e x.symm),
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

@[simp] theorem size_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.tabs.size = st.tabs.size := by
  cases st with
  | mk tabs =>
    unfold Store.alloc
    by_cases hc' : cls k < tabs.size
    · simp [Array.swapAt!, Array.swapAt, dite_eq_left hc', Array.set!_eq_setIfInBounds]
    · simp [Array.swapAt!, Array.swapAt, Array.set!_eq_setIfInBounds, dite_eq_right hc']

/-- A run of field writes leaves the header, `next` and the free list alone, so it keeps the
invariant. -/
theorem tabWf_initFields {t : Table} (h : TabWf t) (w r : Nat) {k : K}
    (init : (f : Field k) → Ty f) (fs : List (Field k)) :
    TabWf ⟨t.hdr, initFields (K := K) t.fld w r init fs, t.next, t.freeHead⟩ := by
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  exact ⟨⟨l, hl, hnd, hmem⟩, h.above, h.live_gen⟩

theorem tabWf_allocTab {t : Table} (h : TabWf t) (k : K) (init : (f : Field k) → Ty f) :
    TabWf (allocTab t k init) := by
  have hcl := tabWf_claim h (kindIdx k)
  unfold allocTab
  rw [claim_eq t (kindIdx k)] at hcl ⊢
  exact tabWf_initFields hcl _ _ init (fields k)

theorem wf_alloc {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    Wf (st.alloc k init).2 := by
  have hc : cls k < st.tabs.size := by rw [h.size]; exact cls_lt k
  refine ⟨by rw [size_alloc]; exact h.size, fun c => ?_⟩
  rw [tab_alloc st k init hc c]
  by_cases e : c = cls k
  · rw [ite_eq_left e]
    exact tabWf_allocTab (h.tabs (cls k)) k init
  · rw [ite_eq_right e]
    exact h.tabs c

/-! ### What a run of field writes reads back -/

/-- Two fields of a kind write different words of a slot. -/
theorem window_disj {w r : Nat} {k : K} {f g : Field k} (hfg : f ≠ g) (hw : slotWidth k ≤ w) :
    off w r (index f) + (codec f).words ≤ off w r (index g) ∨
      off w r (index g) + (codec g).words ≤ off w r (index f) := by
  have h1 := index_fit (K := K) f
  have h2 := index_fit (K := K) g
  unfold off
  rcases index_disj (K := K) hfg with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A run of field writes leaves alone every address outside the fields it writes. -/
theorem read_initFields_other {m : Mem} (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (j : Nat)
    (hj : ∀ f ∈ fs, ¬ (off w r (index f) ≤ j ∧ j < off w r (index f) + (codec f).words)) :
    (initFields (K := K) m w r init fs).read j = m.read j := by
  induction fs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    show (initFields (K := K) (writeField m (off w r (index g)) g (init g)) w r init gs).read j = _
    rw [ih (fun f hf => hj f (List.mem_cons_of_mem _ hf)),
      read_writeField_other _ _ g (init g) (hj g List.mem_cons_self)]

/-- A run of field writes reads back what it wrote, for every field in the list. -/
theorem read_initFields {m : Mem} (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (hw : slotWidth k ≤ w) (fs : List (Field k)) {f : Field k} (hf : f ∈ fs)
    (i : Fin (codec f).words) :
    (initFields (K := K) m w r init fs).read (off w r (index f + i.val)) =
      (codec f).encN (init f) i := by
  have hoff : ∀ (h : Field k) (j : Nat), off w r (index h + j) = off w r (index h) + j := by
    intro h j; unfold off; omega
  induction fs generalizing m with
  | nil => exact absurd hf (by simp)
  | cons g gs ih =>
    show (initFields (K := K) (writeField m (off w r (index g)) g (init g)) w r init gs).read _ = _
    by_cases hin : f ∈ gs
    · exact ih hin
    · -- The last write of this field: the rest of the run writes other fields only.
      have he : f = g := by
        rcases List.mem_cons.mp hf with he | hm
        · exact he
        · exact absurd hm hin
      subst he
      rw [read_initFields_other w r init gs _ (fun f' hf' => ?_),
        hoff f i.val, read_writeField_self _ _ f (init f) (by omega) (by have := i.isLt; omega)]
      · congr 1
        apply Fin.ext
        simp
      · -- Another field of the kind: its words are not this field's words.
        have hne : f' ≠ f := fun e => hin (by rw [← e]; exact hf')
        have hd := window_disj (w := w) (r := r) hne hw
        rw [hoff f i.val]
        have := i.isLt
        omega

/-! ### `alloc_fresh` -/

/-- `alloc` returns a pointer that was dead and is now alive with the given fields, and leaves
every other object as it was. -/
theorem alloc_fresh {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.alive (st.alloc k init).1 ∧ st.alive (st.alloc k init).1 = false ∧
    (∀ f, (st.alloc k init).2.get (st.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (st.alloc k init).1.raw) →
      (st.alloc k init).2.alive q = st.alive q ∧ (st.alloc k init).2.get q g = st.get q g := by
  have hsize : cls k < st.tabs.size := by rw [h.size]; exact cls_lt k
  have hT := h.tabs (cls k)
  obtain ⟨hdead, hgen, hlt⟩ := claim_slot_dead hT
  -- The pointer, its slot and its generation.
  have hgle : claimGen (st.tab (cls k)) ≤ maxGen := by unfold claimGen; omega
  have hraw : ((st.alloc k init).1).raw = mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k))) := by
    rw [fst_alloc st k init hsize, claim_eq (st.tab (cls k)) (kindIdx k)]
  have hslot : slotOf ((st.alloc k init).1).raw = claimSlot (st.tab (cls k)) := by
    rw [hraw, slotOf_mkRaw _ hgle]
  have hgenp : genOf ((st.alloc k init).1).raw = claimGen (st.tab (cls k)) := by
    rw [hraw, genOf_mkRaw _ hgle]
  -- The table after the allocation.
  have htab : (st.alloc k init).2.tab (cls k) = allocTab (st.tab (cls k)) k init := by
    rw [tab_alloc st k init hsize, ite_eq_left rfl]
  have hother : ∀ c, c ≠ cls k → (st.alloc k init).2.tab c = st.tab c := by
    intro c hc
    rw [tab_alloc st k init hsize, ite_eq_right hc]
  have hahdr : (allocTab (st.tab (cls k)) k init).hdr =
      (st.tab (cls k)).hdr.write (claimSlot (st.tab (cls k))) (mkHdr (kindIdx k) (claimGen (st.tab (cls k)))) := by
    unfold allocTab
    rw [claim_eq (st.tab (cls k)) (kindIdx k)]
  have hafld : (allocTab (st.tab (cls k)) k init).fld =
      initFields (K := K) (st.tab (cls k)).fld (slotWidth k) (mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k)))) init (fields k) := by
    unfold allocTab
    rw [claim_eq (st.tab (cls k)) (kindIdx k)]
  -- Alive after, dead before.
  have halive : (st.alloc k init).2.alive (st.alloc k init).1 = true := by
    rw [alive_iff, htab, hahdr, hslot, hgenp, Mem.read_write_self]
  have hbefore : st.alive (st.alloc k init).1 = false := by
    rw [← Bool.not_eq_true]
    intro ha
    rw [alive_iff, hslot, hgenp] at ha
    rw [ha, mkHdr_alive] at hdead
    exact absurd hdead (by simp)
  refine ⟨halive, hbefore, fun f => ?_, fun {k'} q g hne => ?_⟩
  · -- The fields read what `init` says.
    unfold Store.get
    rw [ite_eq_left halive]
    have hread : readF ((st.alloc k init).2.tab (cls k)) (slotWidth k)
        ((st.alloc k init).1).raw f = (codec f).encN (init f) := by
      funext i
      unfold readF
      rw [htab, hafld, hraw]
      exact read_initFields _ _ init (Nat.le_refl _) (fields k) (mem_fields f) i
    rw [hread, (codec f).decN_encN]
  -- Every other object is as it was.
  by_cases hc : cls k' = cls k
  case neg => exact same_of_tab_eq q g (hother (cls k') hc)
  case pos =>
  have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
  by_cases hs : slotOf q.raw = claimSlot (st.tab (cls k))
  · -- The claimed slot: `q` was dead there, and is still dead, since it is not this pointer.
    have hqbefore : st.alive q = false := by
      rw [← Bool.not_eq_true]
      intro ha
      rw [alive_iff, hc, hs] at ha
      rw [ha, mkHdr_alive] at hdead
      exact absurd hdead (by simp)
    have hqafter : (st.alloc k init).2.alive q = false := by
      rw [← Bool.not_eq_true]
      intro ha
      rw [alive_iff, hc, htab, hahdr, hs, Mem.read_write_self] at ha
      obtain ⟨hk, hg⟩ := mkHdr_inj hgle (genOf_le _) ha
      rcases hne with hx | hx
      · exact hx hk.symm
      · exact hx (raw_eq (by rw [hs, hslot]) (by rw [← hg, hgenp]))
    exact same_of_dead q g hqafter hqbefore
  · -- Another slot: its header and its words are untouched.
    have hhdr : ((st.alloc k init).2.tab (cls k')).hdr.read (slotOf q.raw) =
        (st.tab (cls k')).hdr.read (slotOf q.raw) := by
      rw [hc, htab, hahdr]
      exact Mem.read_write_of_ne _ _ hs
    refine ⟨by unfold Store.alive aliveRaw; rw [hhdr], ?_⟩
    unfold Store.get Store.alive aliveRaw
    rw [hhdr]
    have hreadeq : readF ((st.alloc k init).2.tab (cls k')) (slotWidth k') q.raw g =
        readF (st.tab (cls k')) (slotWidth k') q.raw g := by
      funext i
      unfold readF
      rw [hc, htab, hafld]
      refine read_initFields_other _ _ init (fields k) _ (fun f' hf' => ?_)
      -- A word of another slot is not a word of this one.
      intro ⟨h1, h2⟩
      have hfitf := index_fit (K := K) f'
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
      rw [slotOf_mkRaw _ hgle] at h1 h2
      obtain ⟨he, -, -⟩ :=
        slot_eq_of_mem (w := slotWidth k) (s := slotOf q.raw) (a := index g + i.val)
          (s' := claimSlot (st.tab (cls k))) (b := index f') (n := (codec f').words) hwlt hfitf h1 h2
      exact hs he
    rw [hreadeq]

end MemPrim
end Bytestore

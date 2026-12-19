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

/-! ## The tables of a store -/

/-- `swapAt` reads the element and writes the new one. -/
theorem swapAt_eq {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) (h : i < n) :
    xs.swapAt i x h = (xs[i], xs.set i x h) := rfl

/-- Taking the table out and putting the changed one back is a single `set`: the first write is
the one `clearTab` does, and the second overwrites it. -/
theorem modifyTab_eq (st : Store K) (c : Fin numCls) (g : Table → Table) :
    st.modifyTab c g = ⟨st.tabs.set c.val (g st.tabs[c.val]) (ixLt c)⟩ := by
  cases st with
  | mk tabs => simp [Store.modifyTab, clearTab_eq, Vector.set_set]

theorem tab_modifyTab_self (st : Store K) (c : Fin numCls) (g : Table → Table) :
    (st.modifyTab c g).tab c = g (st.tab c) := by
  rw [modifyTab_eq]
  exact Vector.getElem_set_self (ixLt c)

theorem tab_modifyTab_other (st : Store K) (c c' : Fin numCls) (hne : c ≠ c') (g : Table → Table) :
    (st.modifyTab c g).tab c' = st.tab c' := by
  rw [modifyTab_eq]
  exact Vector.getElem_set_ne (ixLt c) (ixLt c') (fun e => hne (Fin.ext e))

/-- Two writes to one class's table are one write: the vector is `set` twice at one index. -/
theorem modifyTab_modifyTab_self (st : Store K) (c : Fin numCls) (g g' : Table → Table) :
    (st.modifyTab c g).modifyTab c g' = st.modifyTab c (fun t => g' (g t)) := by
  rw [modifyTab_eq, modifyTab_eq, modifyTab_eq]
  show (⟨_⟩ : Store K) = ⟨_⟩
  congr 1
  rw [show (⟨st.tabs.set c.val (g st.tabs[c.val]) (ixLt c)⟩ : Store K).tabs
        = st.tabs.set c.val (g st.tabs[c.val]) (ixLt c) from rfl,
    Vector.getElem_set_self (ixLt c), Vector.set_set]

/-- Writes to two classes' tables commute. -/
theorem modifyTab_modifyTab_comm (st : Store K) (c c' : Fin numCls) (hne : c ≠ c')
    (g g' : Table → Table) :
    (st.modifyTab c g).modifyTab c' g' = (st.modifyTab c' g').modifyTab c g := by
  rw [modifyTab_eq, modifyTab_eq, modifyTab_eq, modifyTab_eq]
  show (⟨_⟩ : Store K) = ⟨_⟩
  congr 1
  have h1 : (⟨st.tabs.set c.val (g st.tabs[c.val]) (ixLt c)⟩ : Store K).tabs
      = st.tabs.set c.val (g st.tabs[c.val]) (ixLt c) := rfl
  have h2 : (⟨st.tabs.set c'.val (g' st.tabs[c'.val]) (ixLt c')⟩ : Store K).tabs
      = st.tabs.set c'.val (g' st.tabs[c'.val]) (ixLt c') := rfl
  rw [h1, h2, Vector.getElem_set_ne (ixLt c) (ixLt c') (fun e => hne (Fin.ext e)),
    Vector.getElem_set_ne (ixLt c') (ixLt c) (fun e => hne (Fin.ext e.symm)),
    Vector.set_comm]
  exact fun e => hne (Fin.ext e)

/-! ## Reading and writing a field

`alive` is one read and one comparison, so a write that leaves the header alone leaves liveness
alone, and a write to one field's words leaves every other field's reads alone.
-/

theorem alive_iff (st : Store K) {k : K} (p : Ptr k) :
    st.alive p = true ↔
      (st.tab (cls k)).hdr.read (slotOf p.raw) = mkHdr (kindIdx k) (genOf p.raw) := by
  unfold Store.alive
  simp only [aliveRaw_eq]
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
  case pos =>
    rw [ite_eq_left hp]
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) _]
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]

/-- Writing a field does not change which objects are alive: the header is a memory of its own. -/
theorem alive_set (st : Store K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (st.set p f v).alive q = st.alive q := by
  simp only [Store.alive, aliveRaw_eq, hdr_set]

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
    simp only [Store.set_eq]
    rw [ite_eq_left h, tab_modifyTab_self st (cls k) _]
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
  simp only [Store.set_eq]
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  case pos =>
    rw [ite_eq_left hp]
    by_cases hc : c = cls k
    case neg => rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
    case pos =>
      subst hc
      rw [tab_modifyTab_self st (cls k) _]
      have hjj : ¬ (off (slotWidth k) p.raw (index f) ≤ j ∧
          j < off (slotWidth k) p.raw (index f) + (codec f).words) := by
        rcases hj with h | h
        · exact absurd rfl h
        · exact h
      show (writeField (st.tab (cls k)).fld
        (slotBase (slotWidth k) p.raw + index f) f v).read j = _
      rw [read_writeField_other (st.tab (cls k)).fld
        (slotBase (slotWidth k) p.raw + index f) f v hjj]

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
        simp only [Store.set_eq]
        rw [ite_eq_left hp]
        exact tab_modifyTab_other st (cls k) (cls k') (fun e => hc e.symm) _
      rw [hst]
    case pos =>
    have htab : ((st.set p f v).tab (cls k')).fld =
        writeField (st.tab (cls k)).fld
          (slotBase (slotWidth k) p.raw + index f) f v := by
      simp only [Store.set_eq]
      rw [ite_eq_left hp, hc, tab_modifyTab_self st (cls k) _]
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

/-- Every class of the empty store has the empty table. -/
theorem tab_empty (c : Fin numCls) : (Store.empty (K := K)).tab c = Table.empty := by
  show (Vector.replicate (numCls + 1) Table.empty)[c.val]'(ixLt c) = Table.empty
  rw [Vector.getElem_replicate]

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
theorem wf_modifyTab {st : Store K} (h : Wf st) (c : Fin numCls) (g : Table → Table)
    (hg : TabWf (g (st.tab c))) : Wf (st.modifyTab c g) := by
  refine ⟨fun d => ?_⟩
  by_cases hd : c = d
  · subst d
    rw [tab_modifyTab_self]
    exact hg
  · rw [tab_modifyTab_other st c d hd]
    exact h.tabs d

theorem wf_free {st : Store K} (h : Wf st) {k : K} (p : Ptr k) : Wf (st.free p) := by
  unfold Store.free
  split
  · rename_i hp
    exact wf_modifyTab h _ _ (tabWf_freeAt (h.tabs (cls k)) hp)
  · exact h

/-- Liveness and reads only look at the class's table, so an untouched table says nothing
changed, and a pointer dead on both sides reads the default on both sides. -/
theorem same_of_tab_eq {st st' : Store K} {k' : K} (q : Ptr k')
    (ht : st'.tab (cls k') = st.tab (cls k')) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by unfold Store.alive;simp only [aliveRaw_eq]; rw [ht], fun g => ?_⟩
  simp only [Store.get_eq]; unfold Store.alive readF
  simp only [aliveRaw_eq]
  rw [ht]

theorem same_of_dead {st st' : Store K} {k' : K} (q : Ptr k')
    (h1 : st'.alive q = false) (h2 : st.alive q = false) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by rw [h1, h2], fun g => ?_⟩
  simp only [Store.get_eq]
  rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]

/-- `free` writes no field word. -/
theorem fld_free (st : Store K) {k : K} (p : Ptr k) (c : Fin numCls) :
    ((st.free p).tab c).fld = (st.tab c).fld := by
  unfold Store.free
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  case pos =>
    rw [ite_eq_left hp]
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) _]
      unfold freeAt
      cases st.tab (cls k)
      dsimp only
      split <;> rfl
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]

private theorem hdr_free (st : Store K) {k : K} (p : Ptr k) (hp : st.alive p) :
    ((st.free p).tab (cls k)).hdr = (st.tab (cls k)).hdr.write (slotOf p.raw)
      (deadHdr (if genOf p.raw < maxGen then (st.tab (cls k)).freeHead else 0) (genOf p.raw)) := by
  unfold Store.free
  rw [ite_eq_left hp, tab_modifyTab_self]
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
    · unfold Store.free at h
      rw [ite_eq_left hp, tab_modifyTab_other st _ _ (Ne.symm hc)] at h
      exact absurd rfl h
  · unfold Store.free at h
    rw [ite_eq_right hp] at h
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
    · unfold Store.free
      rw [ite_eq_right hp, ← Bool.not_eq_true]
      exact hp
  intro k' q hne
  by_cases he : ((st.free p).tab (cls k')).hdr.read (slotOf q.raw) =
      (st.tab (cls k')).hdr.read (slotOf q.raw)
  · refine ⟨by simp only [Store.alive, aliveRaw_eq, he], fun g => ?_⟩
    simp only [Store.get_eq, Store.alive, aliveRaw_eq, he]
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

/-- What `claim` is, in the pieces above. The never-used path writes the generation `1` without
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
    · have hg : claimGen ⟨hdr, fld, next, head⟩ = 1 := by
        show genOfH (hdr.read (claimSlot ⟨hdr, fld, next, head⟩)) + 1 = 1
        rw [show claimSlot ⟨hdr, fld, next, head⟩ = next from by
          unfold claimSlot; exact ite_eq_left hh]
        rw [hz, genOfH_zero]
      simp only [claim, claimSlot, claimGen, hh, ite_true, mkRawGen1_eq, writeHdrGen1_eq]
      rw [show genOfH (hdr.read next) + 1 = 1 from by rw [hz, genOfH_zero]]
    · simp only [claim, claimSlot, claimGen, hh, Bool.false_eq_true, ite_false, mkRawFast_eq,
        writeHdr_eq]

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

`alloc` takes the table out of the vector before it writes, so that nothing is shared; these two
say what it leaves behind, by the table of each class.
-/

/-- The table `alloc` leaves for the class it allocated in. -/
def allocTab (t : Table) (k : K) (init : (f : Field k) → Ty f) : Table :=
  match claim t (kindIdx k) with
  | (_, s, ⟨hdr, fld, next, head⟩) =>
    ⟨hdr, initFields (K := K) fld (baseOf (slotWidth k) s) init (fields k), next, head⟩

/-- `alloc` swaps the table out, claims a slot in it and puts the changed table back: the two
writes to the vector collapse into one `set`. -/
theorem alloc_eq (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    st.alloc k init =
      (⟨(claim (st.tab (cls k)) (kindIdx k)).1⟩,
        ⟨st.tabs.set (cls k).val (allocTab (st.tab (cls k)) k init) (ixLt (cls k))⟩) := by
  cases st with
  | mk tabs =>
    simp only [Store.alloc, Store.allocW, Store.tab, allocTab, clearTab_eq, Vector.set_set]

theorem fst_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    ((st.alloc k init).1).raw = (claim (st.tab (cls k)) (kindIdx k)).1 := by
  rw [alloc_eq]

/-- The table `allocW` leaves for the class it allocated in: `allocTab` with the run of writes
written out rather than read off the field list. -/
def allocTabW (t : Table) (k : K) (wr : Mem → Nat → Mem) : Table :=
  match claim t (kindIdx k) with
  | (_, s, ⟨hdr, fld, next, head⟩) => ⟨hdr, wr fld (baseOf (slotWidth k) s), next, head⟩

/-- `alloc_eq` for a run of writes: the claim, and the writes on the table the claim left. -/
theorem allocW_eq' (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    st.allocW k wr =
      (⟨(claim (st.tab (cls k)) (kindIdx k)).1⟩,
        ⟨st.tabs.set (cls k).val (allocTabW (st.tab (cls k)) k wr) (ixLt (cls k))⟩) := by
  cases st with
  | mk tabs => simp only [Store.allocW, Store.tab, allocTabW, clearTab_eq, Vector.set_set]

/-- The batch loop is the sequence of `allocW`s, on the one table. -/
theorem allocSeqW_eq (k : K) (wr : Nat → Mem → Nat → Mem) :
    ∀ (m i : Nat) (st : Store K) (out : Array (Ptr k)),
      st.allocSeqW k wr m i out =
        ((allocLoopW k wr m i (st.tab (cls k)) out).2,
          ⟨st.tabs.set (cls k).val (allocLoopW k wr m i (st.tab (cls k)) out).1 (ixLt (cls k))⟩)
  | 0, i, st, out => by
    cases st with
    | mk tabs =>
      simp [Store.allocSeqW, allocLoopW, Store.tab]
  | m + 1, i, st, out => by
    rw [Store.allocSeqW, allocW_eq' st k (wr i)]
    simp only
    rw [allocSeqW_eq k wr m (i + 1)]
    simp only [Store.tab, Vector.getElem_set_self, Vector.set_set, allocLoopW, allocTabW]

theorem allocBatchW_eq (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem) (m : Nat)
    (out : Array (Ptr k)) : st.allocBatchW k wr m out = st.allocSeqW k wr m 0 out := by
  rw [allocSeqW_eq]
  cases st with
  | mk tabs => simp only [Store.allocBatchW, clearTab_eq, Vector.set_set, Store.tab]

theorem allocTabW_post (t : Table) (ht : TabWf t) (k : K) (wr : Mem → Nat → Mem) (j v : Nat) :
    allocTabW t k (fun m base => (wr m base).write (base + j) v) =
      (match allocTabW t k wr with
       | ⟨hdr, fld, next, head⟩ =>
         ⟨hdr, fld.write (slotBase (slotWidth k) (claim t (kindIdx k)).1 + j) v, next, head⟩) := by
  unfold allocTabW
  rw [claim_eq ht (kindIdx k)]
  simp only
  rw [baseOf_claimSlot ht (slotWidth k)]

/-- One more write at the end of an allocation's run of writes is that write on the table the
allocation left: the address the run is handed is the address of the new object's slot, which is
`baseOf_claimSlot`. This is what lets a word of a new object be written in the one pass that
writes its fields rather than by taking its table out again. -/
theorem allocW_post (st : Store K) (hw : Wf st) (k : K) (wr : Mem → Nat → Mem) (j v : Nat) :
    st.allocW k (fun m base => (wr m base).write (base + j) v) =
      ((st.allocW k wr).1,
        (st.allocW k wr).2.modifyTab (cls k) fun t =>
          match t with
          | ⟨hdr, fld, next, head⟩ =>
            ⟨hdr, fld.write (slotBase (slotWidth k) (st.allocW k wr).1.raw + j) v, next,
              head⟩) := by
  rw [allocW_eq' st k (fun m base => (wr m base).write (base + j) v), allocW_eq' st k wr]
  simp only
  rw [Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [modifyTab_eq]
  congr 1
  rw [show (⟨st.tabs.set (cls k).val (allocTabW (st.tab (cls k)) k wr) (ixLt (cls k))⟩
        : Store K).tabs = st.tabs.set (cls k).val (allocTabW (st.tab (cls k)) k wr) (ixLt (cls k))
      from rfl, Vector.getElem_set_self (ixLt (cls k)), Vector.set_set]
  exact congrArg (fun T => st.tabs.set (cls k).val T (ixLt (cls k)))
    (allocTabW_post (st.tab (cls k)) (hw.tabs (cls k)) k wr j v)

theorem tab_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) (c : Fin numCls) :
    (st.alloc k init).2.tab c =
      if c = cls k then allocTab (st.tab (cls k)) k init else st.tab c := by
  rw [alloc_eq]
  show (st.tabs.set (cls k).val
    (allocTab (st.tab (cls k)) k init) (ixLt (cls k)))[c.val] = _
  by_cases e : c = cls k
  · rw [ite_eq_left e, e, Vector.getElem_set_self]
  · rw [ite_eq_right e,
      Vector.getElem_set_ne (ixLt (cls k)) (ixLt c) (fun ee => e (Fin.ext ee.symm))]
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
  rw [tab_alloc st k init c]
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
  rw [tab_alloc, ite_eq_left rfl]
  unfold allocTab
  rw [claim_eq (hw.tabs (cls k))]

private theorem fld_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    ((st.alloc k init).2.tab (cls k)).fld =
      initFields (K := K) (st.tab (cls k)).fld
        (slotBase (slotWidth k) (st.alloc k init).1.raw) init (fields k) := by
  rw [tab_alloc, ite_eq_left rfl, fst_alloc]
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
  · rw [tab_alloc, ite_eq_right hc]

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
    rw [fst_alloc st k init, claim_eq hT (kindIdx k)]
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
  case neg => exact same_of_tab_eq q (by rw [tab_alloc, ite_eq_right hc])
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
    unfold Store.alive
    simp only [aliveRaw_eq, hc, hdr_alloc h k init, Mem.read_write_of_ne _ _ hs]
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
  · simp only [Store.set_eq, hp, ite_true, modifyTab_modifyTab_self]
    congr 1
    funext t
    cases t
    congr 1
    apply Mem.ext
    intro j
    simp only [read_writeField]
    split <;> rfl
  · simp only [Store.set_eq, ite_eq_right hp]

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
  let upd := fun t : Table =>
    { t with fld := writeField t.fld (off (slotWidth k) p.raw (index f)) f v }
  have eq (u : Store K) : u.alloc k' init =
      (⟨(claim (u.tab (cls k')) (kindIdx k')).1⟩,
        u.modifyTab (cls k') (fun t => allocTab t k' init)) := by
    rw [alloc_eq, modifyTab_eq]; rfl
  rw [Store.set_eq (st.alloc k' init).2, ite_eq_left ha, Store.set_eq, ite_eq_left hp]
  change (st.modifyTab (cls k) upd).alloc k' init =
    ((st.alloc k' init).1, (st.alloc k' init).2.modifyTab (cls k) upd)
  rw [eq, eq st]
  by_cases hc : cls k = cls k'
  · rw [hc, tab_modifyTab_self, modifyTab_modifyTab_self, modifyTab_modifyTab_self]
    -- A live slot cannot be the dead slot at the free-list head or the next unused slot.
    have ht := hw.tabs (cls k')
    have hs : slotOf p.raw ≠ claimSlot (st.tab (cls k')) := by
      intro h
      have hd := (claim_slot_dead ht).1
      have hl := (alive_iff st p).mp hp
      rw [hc, h] at hl
      rw [hl, mkHdr_alive _ (genOf_le _)] at hd
      contradiction
    have hu : TabWf (upd (st.tab (cls k'))) := tabWf_fld ht _
    have proj : st.tabs[(cls k').val] = st.tab (cls k') := rfl
    have slot : claimSlot (upd (st.tab (cls k'))) = claimSlot (st.tab (cls k')) := rfl
    simp only [modifyTab_eq, proj, allocTab, claim_eq ht, claim_eq hu, slot]
    simp only [upd, initFields_writeField p f v init _ hc hs]
    rfl
  · rw [tab_modifyTab_other _ _ _ hc, modifyTab_modifyTab_comm _ _ _ hc]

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
    rw [tab_alloc, ite_eq_right hc]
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
  · exact wf_modifyTab h _ _ (tabWf_fld (h.tabs (cls k)) _)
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
  · rw [tab_alloc, ite_eq_right e] at h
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

The heap is an entry of the vector next to the classes' tables, and no class is that entry, so the
two halves of this section — the heap operations leave every class's table alone, and the slot-map
operations leave the heap's table alone — are statements about two different indices of one vector.
-/

theorem Store.heapIx_ne (c : Fin numCls) : c.val ≠ Store.heapIx := Nat.ne_of_lt c.isLt

/-- The heap's table after a `modifyHeap`. -/
theorem heapTab_modifyHeap (st : Store K) (f : Table → Table) :
    (st.modifyHeap f).heapTab = f st.heapTab := by
  cases st with
  | mk tabs =>
    simp only [Store.modifyHeap, clearTab_eq, Vector.set_set, Store.heapTab]
    exact Vector.getElem_set_self _

/-- A heap operation changes no class's table. -/
theorem tab_modifyHeap (st : Store K) (f : Table → Table) (c : Fin numCls) :
    (st.modifyHeap f).tab c = st.tab c := by
  cases st with
  | mk tabs =>
    simp only [Store.modifyHeap, clearTab_eq, Vector.set_set, Store.tab]
    exact Vector.getElem_set_ne _ _ (fun e => Store.heapIx_ne c e.symm)

/-- A write to a class's table leaves the heap's table alone. -/
theorem heapTab_modifyTab (st : Store K) (c : Fin numCls) (g : Table → Table) :
    (st.modifyTab c g).heapTab = st.heapTab := by
  rw [modifyTab_eq]
  exact Vector.getElem_set_ne (ixLt c) Store.heapIx_lt (fun e => Store.heapIx_ne c e)

/-! ### What a heap operation does to the heap -/

/-- The new top and the block's address: `malloc` hands out the old top. -/
theorem malloc_fst (st : Store K) (n : Nat) : (st.malloc n).1 = st.heapTop := by
  cases st; rfl

/-- `malloc` as a change to the heap's table: the top moves `n` words and nothing is written. -/
theorem malloc_eq (st : Store K) (n : Nat) :
    (st.malloc n).2 = st.modifyHeap fun t => ⟨t.hdr, t.fld, t.next + n, t.freeHead⟩ := by
  cases st with
  | mk tabs => simp [Store.malloc, Store.modifyHeap, clearTab_eq, Vector.set_set]

theorem heapTop_malloc (st : Store K) (n : Nat) : (st.malloc n).2.heapTop = st.heapTop + n := by
  rw [malloc_eq]; simp only [Store.heapTop, heapTab_modifyHeap]

/-- `malloc` writes nothing: every address of the heap reads as before. -/
theorem heapRead_malloc (st : Store K) (n a : Nat) :
    (st.malloc n).2.heapRead a = st.heapRead a := by
  rw [malloc_eq]; simp only [Store.heapRead, heapTab_modifyHeap]

theorem heapTop_heapWrite (st : Store K) (a v : Nat) : (st.heapWrite a v).heapTop = st.heapTop := by
  simp only [Store.heapWrite, Store.heapTop, heapTab_modifyHeap]

theorem heapRead_heapWrite (st : Store K) (a v j : Nat) :
    (st.heapWrite a v).heapRead j = if j = a then v else st.heapRead j := by
  simp only [Store.heapWrite, Store.heapRead, heapTab_modifyHeap, Mem.read_write]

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
      st.modifyHeap fun t => ⟨t.hdr, writeWords t.fld t.next ws, t.next + ws.size, t.freeHead⟩ := by
  cases st with
  | mk tabs => simp [Store.mallocWrite, Store.modifyHeap, clearTab_eq, Vector.set_set]

theorem heapTop_mallocWrite (st : Store K) (ws : Array Nat) :
    (st.mallocWrite ws).2.heapTop = st.heapTop + ws.size := by
  rw [mallocWrite_eq]; simp only [Store.heapTop, heapTab_modifyHeap]

/-- A block that was allocated and written reads back its words at the block's addresses, and
everything else reads as it did: below the block that is every earlier block, untouched. -/
theorem heapRead_mallocWrite (st : Store K) (ws : Array Nat) (j : Nat) :
    (st.mallocWrite ws).2.heapRead j =
      if st.heapTop ≤ j ∧ j < st.heapTop + ws.size then ws.getD (j - st.heapTop) 0
      else st.heapRead j := by
  rw [mallocWrite_eq]
  simp only [Store.heapRead, Store.heapTop, heapTab_modifyHeap, read_writeWords]
  rfl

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
  rw [mallocWrite_eq, malloc_eq, heapTab_modifyHeap, heapTab_modifyHeap]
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
  simp only [Store.alive, h]

theorem get_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f : Field k) : st'.get p f = st.get p f := by
  simp only [Store.get_eq, Store.alive, h]
  rfl

theorem getA_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f : Field k) (h1 : st'.alive p) (h2 : st.alive p) : st'.getA p f h1 = st.getA p f h2 := by
  rw [getA_eq_get, getA_eq_get, get_of_tabs h]

theorem get2_of_tabs {st st' : Store K} (h : ∀ c, st'.tab c = st.tab c) {k : K} (p : Ptr k)
    (f g : Field k) : st'.get2 p f g = st.get2 p f g := by
  rw [Store.get2_eq, Store.get2_eq, get_of_tabs h, get_of_tabs h]

theorem tab_heapWrite (st : Store K) (a v : Nat) (c : Fin numCls) :
    (st.heapWrite a v).tab c = st.tab c := tab_modifyHeap _ _ _

theorem tab_malloc (st : Store K) (n : Nat) (c : Fin numCls) :
    (st.malloc n).2.tab c = st.tab c := by
  rw [malloc_eq]; exact tab_modifyHeap _ _ _

theorem tab_mallocWrite (st : Store K) (ws : Array Nat) (c : Fin numCls) :
    (st.mallocWrite ws).2.tab c = st.tab c := by
  rw [mallocWrite_eq]; exact tab_modifyHeap _ _ _

theorem wf_modifyHeap {st : Store K} (h : Wf st) (f : Table → Table) : Wf (st.modifyHeap f) :=
  ⟨fun c => by rw [tab_modifyHeap]; exact h.tabs c⟩

theorem wf_heapWrite {st : Store K} (h : Wf st) (a v : Nat) : Wf (st.heapWrite a v) :=
  wf_modifyHeap h _

theorem wf_malloc {st : Store K} (h : Wf st) (n : Nat) : Wf (st.malloc n).2 := by
  rw [malloc_eq]; exact wf_modifyHeap h _

theorem wf_mallocWrite {st : Store K} (h : Wf st) (ws : Array Nat) : Wf (st.mallocWrite ws).2 := by
  rw [mallocWrite_eq]; exact wf_modifyHeap h _

/-! ### The slot map's operations leave the heap alone -/

theorem heapTab_allocW (st : Store K) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.heapTab = st.heapTab := by
  rw [allocW_eq']
  exact Vector.getElem_set_ne (ixLt (cls k)) Store.heapIx_lt (fun e => Store.heapIx_ne (cls k) e)

theorem heapTab_alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.heapTab = st.heapTab := by
  rw [alloc_eq]
  exact Vector.getElem_set_ne (ixLt (cls k)) Store.heapIx_lt (fun e => Store.heapIx_ne (cls k) e)

theorem heapTab_allocBatchW (st : Store K) (k : K) (wr : Nat → Mem → Nat → Mem) (m : Nat)
    (out : Array (Ptr k)) : (st.allocBatchW k wr m out).2.heapTab = st.heapTab := by
  rw [allocBatchW_eq, allocSeqW_eq]
  exact Vector.getElem_set_ne (ixLt (cls k)) Store.heapIx_lt (fun e => Store.heapIx_ne (cls k) e)

theorem heapTab_free (st : Store K) {k : K} (p : Ptr k) : (st.free p).heapTab = st.heapTab := by
  unfold Store.free
  split
  · exact heapTab_modifyTab _ _ _
  · rfl

theorem heapTab_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (st.set p f v).heapTab = st.heapTab := by
  rw [Store.set_eq]
  split
  · exact heapTab_modifyTab _ _ _
  · rfl

theorem heapTab_modify (st : Store K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    (st.modify p f g).heapTab = st.heapTab := by
  rw [Store.modify_eq]; exact heapTab_set _ _ _ _

theorem heapTab_setA (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : st.alive p) : (st.setA p f v h).heapTab = st.heapTab := by
  rw [Store.setA_eq]; exact heapTab_set _ _ _ _

/-! ## The slot map a user works with

A store that keeps the invariant. There is no seal and no unsafe cast: the store **is** the
implementation, so the laws below are about the memory the machine writes, and each is the
corresponding law above with its hypotheses discharged by the invariant.
-/

structure MemMap (K : Type) [Schema K] where
  private mk ::
  private store : Store K
  private wf : Wf store

namespace MemMap

/-- A slot map with no objects. -/
def empty : MemMap K := ⟨Store.empty, wf_empty⟩

instance : Inhabited (MemMap K) := ⟨empty⟩

/-- A slot map with no objects and room for the ones `caps` names: an entry `(k, n)` asks for room
for `n` objects of kind `k`'s size class, so that the first `n` of them are allocated without the
class's memories being reallocated and copied.

It **is** `empty` (`withCapacity_eq_empty`), and that is the whole of its specification: the laws
below are about a store this one is equal to, so none of them has anything to say about capacity
and no caller has to prove anything to use it. `Store.withCapacity` says what an entry means and
what two kinds of one size class do. -/
def withCapacity (caps : List (K × Nat)) : MemMap K :=
  ⟨Store.withCapacity caps, by rw [Store.withCapacity_eq_empty]; exact wf_empty⟩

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
  | ⟨st, h⟩ => ⟨st.set p f v, wf_set h p f v⟩

/-- `set` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def setA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : MemMap K :=
  match u with
  | ⟨st, hw⟩ => ⟨st.setA p f v h, wf_setA hw p f v h⟩

/-- Change one field of an object: the read and the write share one liveness check. It is the
`set` of the `get`, which `modify_eq` says, so a dead pointer changes nothing. -/
@[inline] def modify (u : MemMap K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : MemMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.modify p f g, wf_modify h p f g⟩

/-- A new object of kind `k` with fields `init`: the object is `.ptr` and the store it is in is
`.store`. -/
@[inline] def alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    Alloced (Ptr k) (MemMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.alloc k init
    ⟨r.1, ⟨r.2, wf_alloc h k init⟩⟩

/-- A new object of kind `k` whose field words `wr` writes, which `WritesFields` says is what
`alloc` writes. `slot_schema` passes a straight line of one write per field, so that a kind's `new`
holds no run over the schema's field list; `allocW_eq` says the object is `alloc`'s. -/
@[inline] def allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    Alloced (Ptr k) (MemMap K) :=
  match u with
  | ⟨st, hs⟩ =>
    let r := st.allocW k wr
    ⟨r.1, ⟨r.2, wf_allocW hs k wr h⟩⟩

theorem allocW_eq (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    u.allocW k wr h = u.alloc k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) := by
    funext m base; exact hi m base
  subst hwr; rfl

/-- `m` new objects of kind `k`, the `i`-th written by `wr i`, with their handles in order
appended to `out`. The size class's table is taken out of the store once for all of them;
`allocBatchW_eq` and `allocSeqW` say it is `m` calls of `allocW`. -/
@[inline] def allocBatchW (u : MemMap K) (k : K) (wr : Nat → Mem → Nat → Mem)
    (h : ∀ i, WritesFields k (wr i)) (m : Nat) (out : Array (Ptr k)) :
    Array (Ptr k) × MemMap K :=
  match u with
  | ⟨st, hs⟩ =>
    let r := st.allocBatchW k wr m out
    ⟨r.1, ⟨r.2, by
      have e := allocBatchW_eq st k wr m out
      have := wf_allocSeqW k wr h m 0 st out hs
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
        u.store.allocSeqW k (fun j m base => initFields (K := K) m base (init j) (fields k))
          n i out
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

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def free (u : MemMap K) {k : K} (p : Ptr k) : MemMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.free p, wf_free h p⟩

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
  have h := MemPrim.alloc_set u.wf p f v hp k' init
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
  MemPrim.alloc_fresh u.wf k init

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
  MemPrim.free_dead p

theorem freed_free_self (u : MemMap K) {k : K} (p : Ptr k) (h : u.alive p) :
    (u.free p).Freed p :=
  MemPrim.freed_free_self p h

theorem not_alive_of_freed (u : MemMap K) {k : K} (p : Ptr k) (h : u.Freed p) :
    u.alive p = false :=
  MemPrim.not_alive_of_freed p h

theorem freed_set (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : u.Freed p) : (u.set q f v).Freed p :=
  MemPrim.freed_set p q f v h

theorem freed_free (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : u.Freed p) :
    (u.free q).Freed p :=
  MemPrim.freed_free p q h

theorem freed_alloc (u : MemMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : u.Freed p) : (u.alloc k' init).store.Freed p :=
  MemPrim.freed_alloc u.wf p k' init h

/-! ### The heap, in the slot map

The heap is part of the slot map a user works with: `malloc` and `mallocWrite` give a block's
address in `.ptr`, and the slot map's own operations (`set`, `alloc`, `free`, …) leave every heap
word and the top as they were, as the heap's operations leave every slot-map read as it was. -/

/-- The first heap address no `malloc` has handed out; it starts at `1`, so `0` is no block. -/
@[inline] def heapTop (u : MemMap K) : Nat := u.store.heapTop

/-- The heap word at address `a`; `0` where nothing was written. -/
@[inline] def heapRead (u : MemMap K) (a : Nat) : Nat := u.store.heapRead a

/-- The heap with `v` at address `a`. -/
@[inline] def heapWrite (u : MemMap K) (a v : Nat) : MemMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.heapWrite a v, wf_heapWrite h a v⟩

/-- A block of `n` words: `.ptr` is its address, the old top, and the top moves `n` on. It writes
nothing. -/
@[inline] def malloc (u : MemMap K) (n : Nat) : Alloced Nat (MemMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.malloc n
    ⟨r.1, ⟨r.2, wf_malloc h n⟩⟩

/-- A block that holds `ws`, allocated and written in one pass; `.ptr` is its address. -/
@[inline] def mallocWrite (u : MemMap K) (ws : Array Nat) : Alloced Nat (MemMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.mallocWrite ws
    ⟨r.1, ⟨r.2, wf_mallocWrite h ws⟩⟩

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

theorem heapTop_heapWrite (u : MemMap K) (a v : Nat) : (u.heapWrite a v).heapTop = u.heapTop := by
  cases u; exact MemPrim.heapTop_heapWrite _ a v

theorem heapRead_heapWrite (u : MemMap K) (a v j : Nat) :
    (u.heapWrite a v).heapRead j = if j = a then v else u.heapRead j := by
  cases u; exact MemPrim.heapRead_heapWrite _ a v j

theorem heapRead_heapWrite_self (u : MemMap K) (a v : Nat) : (u.heapWrite a v).heapRead a = v := by
  cases u; exact MemPrim.heapRead_heapWrite_self _ a v

theorem heapRead_heapWrite_of_ne (u : MemMap K) {a j : Nat} (v : Nat) (h : j ≠ a) :
    (u.heapWrite a v).heapRead j = u.heapRead j := by
  cases u; exact MemPrim.heapRead_heapWrite_of_ne _ v h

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

/-- The heap's operations leave every slot-map read alone. -/
theorem alive_heapWrite (u : MemMap K) (a v : Nat) {k : K} (p : Ptr k) :
    (u.heapWrite a v).alive p = u.alive p :=
  alive_of_tabs (tab_heapWrite u.store a v) p

theorem alive_malloc (u : MemMap K) (n : Nat) {k : K} (p : Ptr k) :
    (u.malloc n).store.alive p = u.alive p :=
  alive_of_tabs (tab_malloc u.store n) p

theorem alive_mallocWrite (u : MemMap K) (ws : Array Nat) {k : K} (p : Ptr k) :
    (u.mallocWrite ws).store.alive p = u.alive p :=
  alive_of_tabs (tab_mallocWrite u.store ws) p

theorem get_heapWrite (u : MemMap K) (a v : Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.heapWrite a v).get p f = u.get p f :=
  get_of_tabs (tab_heapWrite u.store a v) p f

theorem get_malloc (u : MemMap K) (n : Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.malloc n).store.get p f = u.get p f :=
  get_of_tabs (tab_malloc u.store n) p f

theorem get_mallocWrite (u : MemMap K) (ws : Array Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.mallocWrite ws).store.get p f = u.get p f :=
  get_of_tabs (tab_mallocWrite u.store ws) p f

theorem get2_heapWrite (u : MemMap K) (a v : Nat) {k : K} (p : Ptr k) (f g : Field k) :
    (u.heapWrite a v).get2 p f g = u.get2 p f g :=
  get2_of_tabs (tab_heapWrite u.store a v) p f g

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
  cases u; exact congrArg Table.next (heapTab_alloc _ k init)

theorem heapRead_alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) (a : Nat) :
    (u.alloc k init).store.heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_alloc _ k init)

theorem heapTop_allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    (u.allocW k wr h).store.heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_allocW _ k wr)

theorem heapRead_allocW (u : MemMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (a : Nat) : (u.allocW k wr h).store.heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_allocW _ k wr)

theorem heapTop_free (u : MemMap K) {k : K} (p : Ptr k) : (u.free p).heapTop = u.heapTop := by
  cases u; exact congrArg Table.next (heapTab_free _ p)

theorem heapRead_free (u : MemMap K) {k : K} (p : Ptr k) (a : Nat) :
    (u.free p).heapRead a = u.heapRead a := by
  cases u; exact congrArg (fun t => t.fld.read a) (heapTab_free _ p)


end MemMap

end MemPrim
end FlatStore

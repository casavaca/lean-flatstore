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
open Mem (Res)

variable {K : Type} [Schema K]

/-! ## A run of writes

The writes go into a block `reserve` made room for, so what the laws talk about is the memory the
block gives back: `Mem.Res.release_writeIn` and its two companions say that is the memory, written.
-/

theorem release_writeOneIn {n : Nat} (r : Res n) (a : Nat) (h : a < n) (v : Nat) (wide : Bool) :
    (writeOneIn r a h v wide).release =
      if wide then r.release.write a v else r.release.writeU64 a v.toUInt64 := by
  unfold writeOneIn
  split <;> simp

theorem read_writeRangeIn {n : Nat} (o : Nat) (w : Nat → Nat) (wide : Bool) (j : Nat) :
    ∀ (cnt : Nat), (∀ i, i < cnt → wide = true ∨ w i < 2 ^ 64) → ∀ (r : Res n) (h : o + cnt ≤ n),
      ((writeRangeIn r o w wide cnt h).release).read j =
        if o ≤ j ∧ j < o + cnt then w (j - o) else r.release.read j := by
  intro cnt
  induction cnt with
  | zero =>
    intro _ r _
    rw [ite_eq_right (by omega)]
    rfl
  | succ n' ih =>
    intro hw r h
    -- The last word, then the rest.
    show ((writeRangeIn (writeOneIn r (o + n') _ (w n') wide) o w wide n' _).release).read j = _
    rw [ih (fun i hi => hw i (by omega)) _ (by omega), release_writeOneIn]
    have hself : (if wide then r.release.write (o + n') (w n')
        else r.release.writeU64 (o + n') (w n').toUInt64).read (o + n') = w n' := by
      by_cases hd : wide = true
      · rw [ite_eq_left hd, Mem.read_write_self]
      · rw [ite_eq_right (by simpa using hd), Mem.read_writeU64, ite_eq_left rfl,
          Nat.toUInt64_eq, UInt64.toNat_ofNat']
        rcases hw n' (by omega) with hd' | hlt
        · exact absurd hd' hd
        · exact Nat.mod_eq_of_lt hlt
    have hother : ∀ a, a ≠ o + n' → (if wide then r.release.write (o + n') (w n')
        else r.release.writeU64 (o + n') (w n').toUInt64).read a = r.release.read a := by
      intro a ha
      by_cases hd : wide = true
      · rw [ite_eq_left hd]; exact Mem.read_write_of_ne _ _ ha
      · rw [ite_eq_right (by simpa using hd)]; exact Mem.read_writeU64_of_ne _ _ ha
    by_cases hin : o ≤ j ∧ j < o + n'
    · rw [ite_eq_left hin, ite_eq_left (show o ≤ j ∧ j < o + (n' + 1) from ⟨hin.1, by omega⟩)]
    · rw [ite_eq_right hin]
      by_cases hj : j = o + n'
      · subst hj
        rw [ite_eq_left (show o ≤ o + n' ∧ o + n' < o + (n' + 1) from ⟨by omega, by omega⟩),
          show o + n' - o = n' from by omega, hself]
      · have hne : ¬ (o ≤ j ∧ j < o + (n' + 1)) := by
          intro ⟨ha, hb⟩
          exact hin ⟨ha, by omega⟩
        rw [ite_eq_right hne, hother j hj]

/-- The one-word fast path writes what the loop writes. -/
theorem writeFieldIn_eq {n : Nat} (r : Res n) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    (h : o + (codec f).words ≤ n) :
    writeFieldIn r o f v h = writeRangeIn r o (wordsOf f v) (codec f).wide (codec f).words h := by
  unfold writeFieldIn
  by_cases hw : (codec f).words = 1
  · rw [dite_eq_left hw]
    -- One word: the loop is that one write.
    have hl : ∀ (c : Nat) (hc : o + c ≤ n), c = 1 →
        writeRangeIn r o (wordsOf f v) (codec f).wide c hc =
        writeOneIn r (o + 0) (by omega) (wordsOf f v 0) (codec f).wide := by
      intro c hc hc1
      subst hc1
      rfl
    rw [hl _ h hw]
    unfold wordsOf
    rw [dite_eq_left (show 0 < (codec f).words from by omega)]
  · rw [dite_eq_right hw]

/-- Every word of a field reads back what was written. -/
theorem read_writeFieldIn_self {n : Nat} (r : Res n) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    (hn : o + (codec f).words ≤ n) {j : Nat} (h1 : o ≤ j) (h2 : j < o + (codec f).words) :
    ((writeFieldIn r o f v hn).release).read j = (codec f).encN v ⟨j - o, by omega⟩ := by
  rw [writeFieldIn_eq, read_writeRangeIn o _ _ j _ (fun i hi => ?_) r hn, ite_eq_left ⟨h1, h2⟩]
  · unfold wordsOf
    rw [dite_eq_left (show j - o < (codec f).words by omega)]
  · unfold wordsOf
    rw [dite_eq_left hi]
    by_cases hd : (codec f).wide = true
    · exact Or.inl hd
    · exact Or.inr ((codec f).encN_lt (by simpa using hd) v _)

/-- Writing a field leaves every address outside it alone. -/
theorem read_writeFieldIn_other {n : Nat} (r : Res n) (o : Nat) {k : K} (f : Field k) (v : Ty f)
    (hn : o + (codec f).words ≤ n) {j : Nat}
    (h : ¬ (o ≤ j ∧ j < o + (codec f).words)) :
    ((writeFieldIn r o f v hn).release).read j = r.release.read j := by
  rw [writeFieldIn_eq, read_writeRangeIn o _ _ j _ (fun i hi => ?_) r hn, ite_eq_right h]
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
      (writeFieldIn (Res.reserve (st.tab (cls k)).fld (slotEnd (slotWidth k) p.raw))
        (slotBase (slotWidth k) p.raw + index f) f v
        (fit_of_index f (Nat.le_refl _))).release := by
    unfold Store.set
    rw [ite_eq_left h, tab_modifyTab_self st (cls k) hsize _]
  -- A field's words sit at the field's address and on from it.
  have hoff : ∀ i : Nat, slotBase (slotWidth k) p.raw + (index f + i) =
      slotBase (slotWidth k) p.raw + index f + i := by
    intro i; omega
  have hread : readF ((st.set p f v).tab (cls k)) (slotBase (slotWidth k) p.raw) f =
      (codec f).encN v := by
    funext i
    unfold readF
    rw [htab, hoff i.val]
    rw [read_writeFieldIn_self (Res.reserve (st.tab (cls k)).fld (slotEnd (slotWidth k) p.raw))
      (slotBase (slotWidth k) p.raw + index f) f v (fit_of_index f (Nat.le_refl _))
      (by omega) (by have := i.isLt; omega)]
    congr 1
    apply Fin.ext
    simp
  rw [hread, (codec f).decN_encN]

/-- What a data write leaves alone, as a read of the field memory: every address outside the
field's own words, in any class. The ownership layer frames its own words on this. -/
theorem read_fld_set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (c j : Nat)
    (hsize : cls k < st.tabs.size)
    (hj : c ≠ cls k ∨ ¬ (off (slotWidth k) p.raw (index f) ≤ j ∧
      j < off (slotWidth k) p.raw (index f) + (codec f).words)) :
    ((st.set p f v).tab c).fld.read j = (st.tab c).fld.read j := by
  unfold Store.set
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  case pos =>
    rw [ite_eq_left hp]
    by_cases hc : c = cls k
    case neg => rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
    case pos =>
      subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
      have hjj : ¬ (off (slotWidth k) p.raw (index f) ≤ j ∧
          j < off (slotWidth k) p.raw (index f) + (codec f).words) := by
        rcases hj with h | h
        · exact absurd rfl h
        · exact h
      show ((writeFieldIn (Res.reserve (st.tab (cls k)).fld (slotEnd (slotWidth k) p.raw))
        (slotBase (slotWidth k) p.raw + index f) f v _).release).read j = _
      rw [read_writeFieldIn_other (Res.reserve (st.tab (cls k)).fld
        (slotEnd (slotWidth k) p.raw)) (slotBase (slotWidth k) p.raw + index f) f v
        (fit_of_index f (Nat.le_refl _)) hjj, Mem.Res.release_reserve]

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
  have hreadeq : readF ((st.set p f v).tab (cls k')) (slotBase (slotWidth k') q.raw) g =
      readF (st.tab (cls k')) (slotBase (slotWidth k') q.raw) g := by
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
        (writeFieldIn (Res.reserve (st.tab (cls k)).fld (slotEnd (slotWidth k) p.raw))
          (slotBase (slotWidth k) p.raw + index f) f v
          (fit_of_index f (Nat.le_refl _))).release := by
      unfold Store.set
      rw [ite_eq_left hp, hc, tab_modifyTab_self st (cls k) hsize _]
    have hfld : (st.tab (cls k')).fld = (st.tab (cls k)).fld := by rw [hc]
    funext i
    unfold readF
    rw [htab, hfld]
    rw [read_writeFieldIn_other (Res.reserve (st.tab (cls k)).fld (slotEnd (slotWidth k) p.raw))
      (slotBase (slotWidth k) p.raw + index f) f v (fit_of_index f (Nat.le_refl _)) ?_,
      Mem.Res.release_reserve]
    intro ⟨h1, h2⟩
    -- The two addresses are in one slot's window, so the slots and the offsets meet.
    have hfitf := index_fit (K := K) f
    have hfitg := index_fit (K := K) g
    have hwlt : index g + i.val < slotWidth k := by
      have h3 := i.isLt
      have h4 : index g + (codec g).words ≤ slotWidth k := by rw [← hw]; exact hfitg
      omega
    have hj : slotBase (slotWidth k') q.raw + (index g + i.val) =
        slotOf q.raw * slotWidth k + (index g + i.val) := by
      unfold slotBase; rw [hw]
    rw [hj] at h1 h2
    unfold slotBase at h1 h2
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

theorem tabWf_empty : TabWf Table.empty := by
  have hz : ∀ s, Table.empty.hdr.read s = 0 := by
    intro s
    show Mem.empty.read s = 0
    exact Mem.read_empty s
  refine ⟨⟨[], .nil, List.nodup_nil, by simp⟩, fun s _ => hz s, fun s h => ?_⟩
  rw [hz s] at h
  exact absurd h (by simp)

/-- Every class of the empty store has the empty table. -/
theorem tab_empty (c : Nat) : (Store.empty (K := K)).tab c = Table.empty := by
  unfold Store.tab Store.empty
  by_cases hc : c < numCls
  · simp only
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hc), Array.getElem_replicate]
    rfl
  · simp only
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by simp; omega)]
    rfl

theorem wf_empty : Wf (Store.empty (K := K)) := by
  refine ⟨by simp [Store.empty, numCls], fun c => ?_⟩
  rw [tab_empty c]
  exact tabWf_empty

/-- Nothing is alive in the empty store. -/
theorem alive_empty {k : K} (x : Ptr k) : (Store.empty (K := K)).alive x = false := by
  rw [← Bool.not_eq_true]
  intro ha
  rw [alive_iff, tab_empty (cls k),
    show Table.empty.hdr.read (slotOf x.raw) = 0 from Mem.read_empty _] at ha
  exact absurd ha.symm (by unfold mkHdr; omega)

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
theorem same_of_tab_eq {st st' : Store K} {k' : K} (q : Ptr k')
    (ht : st'.tab (cls k') = st.tab (cls k')) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by unfold Store.alive aliveRaw; rw [ht], fun g => ?_⟩
  unfold Store.get Store.alive aliveRaw readF
  rw [ht]

theorem same_of_dead {st st' : Store K} {k' : K} (q : Ptr k')
    (h1 : st'.alive q = false) (h2 : st.alive q = false) :
    st'.alive q = st.alive q ∧ ∀ g : Field k', st'.get q g = st.get q g := by
  refine ⟨by rw [h1, h2], fun g => ?_⟩
  unfold Store.get
  rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]

/-- After `free`, the pointer is dead and every other object is as it was. -/
theorem free_dead {st : Store K} {k : K} (p : Ptr k) (hsize : cls k < st.tabs.size) :
    (st.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (st.free p).alive q = st.alive q ∧
        ∀ g : Field k', (st.free p).get q g = st.get q g := by
  have hgen := genOf_le p.raw
  by_cases hp : st.alive p = true
  case neg =>
    -- Freeing a dead pointer changes nothing.
    have hst : st.free p = st := by unfold Store.free; rw [ite_eq_right hp]
    rw [hst]
    exact ⟨by simpa using hp, fun q _ => ⟨rfl, fun _ => rfl⟩⟩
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
  refine ⟨hdead p rfl rfl, fun {k'} q hne => ?_⟩
  by_cases hc : cls k' = cls k
  case neg => exact same_of_tab_eq q (hother (cls k') hc)
  case pos =>
  by_cases hs : slotOf q.raw = slotOf p.raw
  · -- The freed slot: `q` was dead there already, since `p` was the live object.
    refine same_of_dead q (hdead q hc hs) ?_
    rw [← Bool.not_eq_true]
    intro hqa
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot hc hp hqa hs
    rcases hne with hne | hne
    · exact hne hk.symm
    · exact hne hraw.symm
  · -- Another slot: its header and its words are untouched.
    refine ⟨?_, fun g => ?_⟩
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
  | (r, ⟨hdr, fld, next, head⟩) =>
    ⟨hdr, (initFieldsIn (K := K) (Res.reserve fld (slotEnd (slotWidth k) r))
      (slotBase (slotWidth k) r) (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _)
      (fields k)).release, next, head⟩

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
    -- The pair is rewritten as a whole, so that the size the block is reserved with — a type
    -- index — is rewritten with it.
    have hsw : tabs.swapAt! (cls k) Table.empty =
        (tabs[cls k], tabs.set (cls k) Table.empty hc') := by
      simp only [Array.swapAt!, Array.swapAt, dite_eq_left hc']
    have halloc : ((⟨tabs⟩ : Store K).alloc k init).2 =
        ⟨(tabs.set (cls k) Table.empty hc').set! (cls k)
          (allocTab ((⟨tabs⟩ : Store K).tab (cls k)) k init)⟩ := by
      unfold Store.alloc allocTab
      dsimp only
      rw [hsw, hgi]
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

/-- What a table keeps true depends on its header, `next` and free-list head, not on its fields. -/
theorem tabWf_of_hdr {t t' : Table} (h : TabWf t) (hh : t'.hdr = t.hdr) (hn : t'.next = t.next)
    (hf : t'.freeHead = t.freeHead) : TabWf t' := by
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  refine ⟨⟨l, ?_, hnd, ?_⟩, ?_, ?_⟩
  · rw [hh, hf]; exact hl
  · intro s hs; rw [hh, hn]; exact hmem s hs
  · intro s hs; rw [hh]; rw [hn] at hs; exact h.above s hs
  · intro s hs; rw [hh] at hs ⊢; exact h.live_gen s hs

/-- A run of field writes leaves the header, `next` and the free list alone, so it keeps the
invariant. -/
theorem tabWf_fld {t : Table} (h : TabWf t) (fld : Mem) :
    TabWf ⟨t.hdr, fld, t.next, t.freeHead⟩ := by
  obtain ⟨l, hl, hnd, hmem⟩ := h.free
  exact ⟨⟨l, hl, hnd, hmem⟩, h.above, h.live_gen⟩

theorem tabWf_allocTab {t : Table} (h : TabWf t) (k : K) (init : (f : Field k) → Ty f) :
    TabWf (allocTab t k init) := by
  have hcl := tabWf_claim h (kindIdx k)
  unfold allocTab
  rw [claim_eq t (kindIdx k)] at hcl ⊢
  exact tabWf_fld hcl _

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
theorem read_initFieldsIn_other {n : Nat} (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (hw : slotWidth k ≤ w) (hn : slotEnd w r ≤ n) (fs : List (Field k)) (j : Nat)
    (hj : ∀ f ∈ fs, ¬ (off w r (index f) ≤ j ∧ j < off w r (index f) + (codec f).words))
    (res : Res n) :
    ((initFieldsIn (K := K) res (slotBase w r) w init hw hn fs).release).read j = res.release.read j := by
  induction fs generalizing res with
  | nil => rfl
  | cons g gs ih =>
    show ((initFieldsIn (K := K) (writeFieldIn res (off w r (index g)) g (init g) _)
      (slotBase w r) w init hw hn gs).release).read j = _
    rw [ih (fun f hf => hj f (List.mem_cons_of_mem _ hf))]
    rw [read_writeFieldIn_other res (off w r (index g)) g (init g)
      (Nat.le_trans (fit_of_index g hw) hn) (hj g List.mem_cons_self)]

/-- A run of field writes reads back what it wrote, for every field in the list. -/
theorem read_initFieldsIn {n : Nat} (w r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (hw : slotWidth k ≤ w) (hn : slotEnd w r ≤ n) (fs : List (Field k)) {f : Field k}
    (hf : f ∈ fs) (i : Fin (codec f).words) (res : Res n) :
    ((initFieldsIn (K := K) res (slotBase w r) w init hw hn fs).release).read (off w r (index f + i.val)) =
      (codec f).encN (init f) i := by
  have hoff : ∀ (h : Field k) (j : Nat), off w r (index h + j) = off w r (index h) + j := by
    intro h j; unfold off; omega
  induction fs generalizing res with
  | nil => exact absurd hf (by simp)
  | cons g gs ih =>
    show ((initFieldsIn (K := K) (writeFieldIn res (off w r (index g)) g (init g) _)
      (slotBase w r) w init hw hn gs).release).read _ = _
    by_cases hin : f ∈ gs
    · exact ih hin _
    · -- The last write of this field: the rest of the run writes other fields only.
      have he : f = g := by
        rcases List.mem_cons.mp hf with he | hm
        · exact he
        · exact absurd hm hin
      subst he
      rw [read_initFieldsIn_other w r init hw hn gs _ (fun f' hf' => ?_) _, hoff f i.val]
      rw [read_writeFieldIn_self res (off w r (index f)) f (init f)
        (Nat.le_trans (fit_of_index f hw) hn) (by omega) (by have := i.isLt; omega)]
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

/-- `alloc` leaves every other object's liveness alone. Stated without a field, so that it holds
of a kind that has none. -/
theorem alive_alloc_other {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ ((st.alloc k init).1).raw) :
    ((st.alloc k init).2).alive q = st.alive q := by
  have hsize : cls k < st.tabs.size := by rw [hw.size]; exact cls_lt k
  obtain ⟨hdead, hgen, hlt⟩ := claim_slot_dead (hw.tabs (cls k))
  have hgle : claimGen (st.tab (cls k)) ≤ maxGen := by unfold claimGen; omega
  have hraw : ((st.alloc k init).1).raw =
      mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k))) := by
    rw [fst_alloc st k init hsize, claim_eq (st.tab (cls k)) (kindIdx k)]
  have hslot : slotOf ((st.alloc k init).1).raw = claimSlot (st.tab (cls k)) := by
    rw [hraw, slotOf_mkRaw _ hgle]
  have hgenp : genOf ((st.alloc k init).1).raw = claimGen (st.tab (cls k)) := by
    rw [hraw, genOf_mkRaw _ hgle]
  have htab : (st.alloc k init).2.tab (cls k) = allocTab (st.tab (cls k)) k init := by
    rw [tab_alloc st k init hsize, ite_eq_left rfl]
  have hahdr : (allocTab (st.tab (cls k)) k init).hdr =
      (st.tab (cls k)).hdr.write (claimSlot (st.tab (cls k)))
        (mkHdr (kindIdx k) (claimGen (st.tab (cls k)))) := by
    unfold allocTab
    rw [claim_eq (st.tab (cls k)) (kindIdx k)]
  unfold Store.alive aliveRaw
  by_cases hc : cls k' = cls k
  case neg => rw [tab_alloc st k init hsize (cls k'), ite_eq_right hc]
  case pos =>
    rw [hc, htab, hahdr]
    by_cases hs : slotOf q.raw = claimSlot (st.tab (cls k))
    · -- The claimed slot: `q` is not the new pointer, so its generation differs.
      rw [hs, Mem.read_write_self]
      have hqd : ¬ (mkHdr (kindIdx k) (claimGen (st.tab (cls k))) =
          mkHdr (kindIdx k') (genOf q.raw)) := by
        intro e
        obtain ⟨hk, hg⟩ := mkHdr_inj hgle (genOf_le _) e
        rcases hne with hx | hx
        · exact hx hk.symm
        · exact hx (raw_eq (by rw [hs, hslot]) (by rw [← hg, hgenp]))
      have hqd' : ¬ ((st.tab (cls k)).hdr.read (claimSlot (st.tab (cls k))) =
          mkHdr (kindIdx k') (genOf q.raw)) := by
        intro e
        rw [e, mkHdr_alive] at hdead
        exact absurd hdead (by simp)
      rw [show ((mkHdr (kindIdx k) (claimGen (st.tab (cls k)))) ==
          mkHdr (kindIdx k') (genOf q.raw)) = false from by simpa using hqd,
        show (((st.tab (cls k)).hdr.read (claimSlot (st.tab (cls k)))) ==
          mkHdr (kindIdx k') (genOf q.raw)) = false from by simpa using hqd']
    · rw [Mem.read_write_of_ne _ _ hs]



/-- `alloc` returns a pointer that was dead and is now alive with the given fields, and leaves
every other object as it was. -/
theorem alloc_fresh {st : Store K} (h : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    (st.alloc k init).2.alive (st.alloc k init).1 ∧ st.alive (st.alloc k init).1 = false ∧
    (∀ f, (st.alloc k init).2.get (st.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (st.alloc k init).1.raw) →
      (st.alloc k init).2.alive q = st.alive q ∧
        ∀ g : Field k', (st.alloc k init).2.get q g = st.get q g := by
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
      (initFieldsIn (K := K)
        (Res.reserve (st.tab (cls k)).fld
          (slotEnd (slotWidth k) (mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k))))))
        (slotBase (slotWidth k) (mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k)))))
        (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _) (fields k)).release := by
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
  refine ⟨halive, hbefore, fun f => ?_, fun {k'} q hne => ?_⟩
  · -- The fields read what `init` says.
    unfold Store.get
    rw [ite_eq_left halive]
    have hread : readF ((st.alloc k init).2.tab (cls k)) (slotBase (slotWidth k) ((st.alloc k init).1).raw) f = (codec f).encN (init f) := by
      funext i
      unfold readF
      rw [htab, hafld, hraw]
      exact read_initFieldsIn _ _ init _ _ (fields k) (mem_fields f) i _
    rw [hread, (codec f).decN_encN]
  -- Every other object is as it was.
  by_cases hc : cls k' = cls k
  case neg => exact same_of_tab_eq q (hother (cls k') hc)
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
    exact same_of_dead q hqafter hqbefore
  · -- Another slot: its header and its words are untouched.
    have hhdr : ((st.alloc k init).2.tab (cls k')).hdr.read (slotOf q.raw) =
        (st.tab (cls k')).hdr.read (slotOf q.raw) := by
      rw [hc, htab, hahdr]
      exact Mem.read_write_of_ne _ _ hs
    refine ⟨by unfold Store.alive aliveRaw; rw [hhdr], fun g => ?_⟩
    unfold Store.get Store.alive aliveRaw
    rw [hhdr]
    have hreadeq : readF ((st.alloc k init).2.tab (cls k')) (slotBase (slotWidth k') q.raw) g =
        readF (st.tab (cls k')) (slotBase (slotWidth k') q.raw) g := by
      funext i
      unfold readF
      rw [hc, htab, hafld]
      refine read_initFieldsIn_other _ _ init _ _ (fields k) _ (fun f' hf' => ?_) _
      -- A word of another slot is not a word of this one.
      intro ⟨h1, h2⟩
      have hfitf := index_fit (K := K) f'
      have hfitg := index_fit (K := K) g
      have hwlt : index g + i.val < slotWidth k := by
        have h3 := i.isLt
        have h4 : index g + (codec g).words ≤ slotWidth k := by rw [← hw]; exact hfitg
        omega
      have hj : slotBase (slotWidth k') q.raw + (index g + i.val) =
          slotOf q.raw * slotWidth k + (index g + i.val) := by
        unfold slotBase; rw [hw]
      rw [hj] at h1 h2
      unfold off slotBase at h1 h2
      rw [slotOf_mkRaw _ hgle] at h1 h2
      obtain ⟨he, -, -⟩ :=
        slot_eq_of_mem (w := slotWidth k) (s := slotOf q.raw) (a := index g + i.val)
          (s' := claimSlot (st.tab (cls k))) (b := index f') (n := (codec f').words) hwlt hfitf h1 h2
      exact hs he
    rw [hreadeq]

/-! ## What `alloc` and `free` leave alone, word by word

The ownership layer frames its own words on these: `alloc` writes inside the slot it claimed,
`free` writes a header and nothing else.
-/

/-- `free` writes no field word. -/
theorem fld_free (st : Store K) {k : K} (p : Ptr k) (c : Nat)
    (hsize : cls k < st.tabs.size) : ((st.free p).tab c).fld = (st.tab c).fld := by
  unfold Store.free
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]
  case pos =>
    rw [ite_eq_left hp]
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
      unfold freeAt
      cases st.tab (cls k)
      dsimp only
      split <;> rfl
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]

/-- `alloc` writes only inside the slot it claimed. -/
theorem read_fld_alloc {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    (c j : Nat)
    (hj : c ≠ cls k ∨ ¬ (slotBase (slotWidth k) ((st.alloc k init).1).raw ≤ j ∧
      j < slotEnd (slotWidth k) ((st.alloc k init).1).raw)) :
    (((st.alloc k init).2).tab c).fld.read j = (st.tab c).fld.read j := by
  have hsize : cls k < st.tabs.size := by rw [hw.size]; exact cls_lt k
  rw [tab_alloc st k init hsize c]
  by_cases hc : c = cls k
  case neg => rw [ite_eq_right hc]
  case pos =>
    subst hc
    rw [ite_eq_left rfl]
    have hjj : ¬ (slotBase (slotWidth k) ((st.alloc k init).1).raw ≤ j ∧
        j < slotEnd (slotWidth k) ((st.alloc k init).1).raw) := by
      rcases hj with h | h
      · exact absurd rfl h
      · exact h
    have hraw : ((st.alloc k init).1).raw =
        mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k))) := by
      rw [fst_alloc st k init hsize, claim_eq (st.tab (cls k)) (kindIdx k)]
    obtain ⟨-, hgen, -⟩ := claim_slot_dead (hw.tabs (cls k))
    have hgle : claimGen (st.tab (cls k)) ≤ maxGen := by unfold claimGen; omega
    rw [hraw, slotBase, slotEnd, slotBase, slotOf_mkRaw _ hgle] at hjj
    unfold allocTab
    rw [claim_eq (st.tab (cls k)) (kindIdx k)]
    rw [read_initFieldsIn_other (slotWidth k)
      (mkRaw (claimSlot (st.tab (cls k))) (claimGen (st.tab (cls k)))) init (Nat.le_refl _)
      (Nat.le_refl _) (fields k) j (fun f hf => ?_) _, Mem.Res.release_reserve]
    -- A field of the claimed slot is inside that slot, which `j` is outside.
    intro ⟨h1, h2⟩
    have hfit := index_fit (K := K) f
    unfold off slotBase at h1 h2
    rw [slotOf_mkRaw _ hgle] at h1 h2
    omega

/-- `free` leaves every other object's liveness alone. -/
theorem alive_free_other {st : Store K} {k : K} (p : Ptr k) (hsize : cls k < st.tabs.size)
    {k' : K} (q : Ptr k') (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) :
    (st.free p).alive q = st.alive q := ((free_dead p hsize).2 q hne).1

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
  · rw [ha, mkHdr_alive] at h2
    exact absurd h2 (by simp)

/-- Freeing a live pointer freezes it: the slot is dead at that generation, or has moved past it
when the slot was at its last generation and got retired. -/
theorem freed_free_self {st : Store K} {k : K} (p : Ptr k) (h : st.alive p)
    (hsize : cls k < st.tabs.size) : Freed (st.free p) p := by
  have hgen := genOf_le p.raw
  have htab : (st.free p).tab (cls k) = freeAt (st.tab (cls k)) p.raw := by
    unfold Store.free
    rw [ite_eq_left h, tab_modifyTab_self st (cls k) hsize _]
  have hhdr : (freeAt (st.tab (cls k)) p.raw).hdr.read (slotOf p.raw) =
      deadHdr (if genOf p.raw < maxGen then (st.tab (cls k)).freeHead else 0) (genOf p.raw) := by
    unfold freeAt
    cases st.tab (cls k)
    dsimp only
    split <;> rw [Mem.read_write_self]
  refine Or.inr ⟨?_, ?_⟩
  · rw [htab, hhdr, genOfH_deadHdr hgen]
  · rw [htab, hhdr, deadHdr_not_alive]

/-- Writing a field leaves every header alone, so it leaves `Freed` alone. -/
theorem freed_set {st : Store K} {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : Freed st p) (hsize : cls k' < st.tabs.size) : Freed (st.set q f v) p := by
  have hhdr : ((st.set q f v).tab (cls k)).hdr = (st.tab (cls k)).hdr := by
    unfold Store.set
    by_cases hq : st.alive q = true
    · rw [ite_eq_left hq]
      by_cases hc : cls k = cls k'
      · rw [hc, tab_modifyTab_self st (cls k') hsize _]
      · rw [tab_modifyTab_other st (cls k') (cls k) (fun e => hc e.symm) _]
    · rw [ite_eq_right hq]
  unfold Freed
  rw [hhdr]
  exact h

/-- Freeing anything leaves `Freed` standing: a slot's generation never goes down. -/
theorem freed_free {st : Store K} {k k' : K} (p : Ptr k) (q : Ptr k') (h : Freed st p)
    (hsize : cls k' < st.tabs.size) : Freed (st.free q) p := by
  by_cases hq : st.alive q = true
  case neg =>
    have hst : st.free q = st := by unfold Store.free; rw [ite_eq_right hq]
    rw [hst]
    exact h
  case pos =>
  have htab : (st.free q).tab (cls k') = freeAt (st.tab (cls k')) q.raw := by
    unfold Store.free
    rw [ite_eq_left hq, tab_modifyTab_self st (cls k') hsize _]
  by_cases hc : cls k = cls k'
  case neg =>
    have ht : (st.free q).tab (cls k) = st.tab (cls k) := by
      unfold Store.free
      rw [ite_eq_left hq]
      exact tab_modifyTab_other st (cls k') (cls k) (fun e => hc e.symm) _
    unfold Freed
    rw [ht]
    exact h
  case pos =>
  by_cases hs : slotOf p.raw = slotOf q.raw
  · -- The freed slot: it is dead at `q`'s generation, which is at least `p`'s.
    have hqgen : genOf p.raw ≤ genOf q.raw := by
      rcases h with h | ⟨h1, h2⟩
      · -- `p`'s slot has moved past `p`, and `q` is live there now.
        have hqa := (alive_iff st q).mp hq
        rw [hc, hs] at h
        rw [hqa, genOfH_mkHdr (genOf_le _)] at h
        omega
      · have hqa := (alive_iff st q).mp hq
        rw [hc, hs] at h1
        rw [hqa, genOfH_mkHdr (genOf_le _)] at h1
        omega
    have hhdr : ((st.free q).tab (cls k)).hdr.read (slotOf p.raw) =
        deadHdr (if genOf q.raw < maxGen then (st.tab (cls k')).freeHead else 0) (genOf q.raw) := by
      rw [hc, htab, hs]
      unfold freeAt
      cases st.tab (cls k')
      dsimp only
      split <;> rw [Mem.read_write_self]
    unfold Freed
    rw [hhdr, genOfH_deadHdr (genOf_le _), deadHdr_not_alive]
    rcases Nat.lt_or_ge (genOf p.raw) (genOf q.raw) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨by omega, rfl⟩
  · -- Another slot: its header is untouched.
    have hhdr : ((st.free q).tab (cls k)).hdr.read (slotOf p.raw) =
        (st.tab (cls k)).hdr.read (slotOf p.raw) := by
      rw [hc, htab]
      unfold freeAt
      cases st.tab (cls k')
      dsimp only
      split <;> exact Mem.read_write_of_ne _ _ hs
    unfold Freed
    rw [hhdr]
    exact h

/-- Allocating leaves `Freed` standing: claiming `p`'s slot gives it a generation past `p`'s. -/
theorem freed_alloc {st : Store K} (hwf : Wf st) {k : K} (p : Ptr k) (k' : K)
    (init : (f : Field k') → Ty f) (h : Freed st p) : Freed (st.alloc k' init).2 p := by
  have hsize : cls k' < st.tabs.size := by rw [hwf.size]; exact cls_lt k'
  obtain ⟨hdead, hgen, hlt⟩ := claim_slot_dead (hwf.tabs (cls k'))
  have hgle : claimGen (st.tab (cls k')) ≤ maxGen := by unfold claimGen; omega
  by_cases hc : cls k = cls k'
  case neg =>
    have ht : (st.alloc k' init).2.tab (cls k) = st.tab (cls k) := by
      rw [tab_alloc st k' init hsize, ite_eq_right hc]
    unfold Freed
    rw [ht]
    exact h
  case pos =>
  have htab : (st.alloc k' init).2.tab (cls k) = allocTab (st.tab (cls k')) k' init := by
    rw [hc, tab_alloc st k' init hsize, ite_eq_left rfl]
  have hahdr : (allocTab (st.tab (cls k')) k' init).hdr =
      (st.tab (cls k')).hdr.write (claimSlot (st.tab (cls k')))
        (mkHdr (kindIdx k') (claimGen (st.tab (cls k')))) := by
    unfold allocTab
    rw [claim_eq (st.tab (cls k')) (kindIdx k')]
  by_cases hs : slotOf p.raw = claimSlot (st.tab (cls k'))
  · -- `p`'s slot was claimed: its generation went up by one, past `p`'s.
    have hpgen : genOf p.raw ≤ genOfH ((st.tab (cls k')).hdr.read (slotOf p.raw)) := by
      rcases h with h | ⟨h1, h2⟩
      · rw [hc] at h; omega
      · rw [hc] at h1; omega
    unfold Freed
    rw [htab, hahdr, hs, Mem.read_write_self, genOfH_mkHdr hgle]
    refine Or.inl ?_
    unfold claimGen
    rw [hs] at hpgen
    omega
  · -- Another slot: its header is untouched.
    unfold Freed
    rw [htab, hahdr, Mem.read_write_of_ne _ _ hs, ← hc] at *
    exact h

/-- A live pointer is not the default pointer `⟨0⟩`. -/
theorem raw_ne_zero {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (ha : st.alive p) :
    p.raw ≠ 0 := by
  refine raw_ne_zero_of_gen p ?_
  have hhdr := (alive_iff st p).mp ha
  have := (h.tabs (cls k)).live_gen (slotOf p.raw) (by rw [hhdr]; exact mkHdr_alive _ _)
  rw [hhdr, genOfH_mkHdr (genOf_le _)] at this
  exact this

/-- Writing a field leaves the headers, `next` and the free list alone. -/
theorem wf_set {st : Store K} (h : Wf st) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    Wf (st.set p f v) := by
  have hsize : cls k < st.tabs.size := by rw [h.size]; exact cls_lt k
  unfold Store.set
  by_cases hp : st.alive p = true
  case neg => rw [ite_eq_right hp]; exact h
  case pos =>
    rw [ite_eq_left hp]
    refine ⟨by rw [size_modifyTab]; exact h.size, fun c => ?_⟩
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
      obtain ⟨l, hl, hnd, hmem⟩ := (h.tabs (cls k)).free
      exact ⟨⟨l, hl, hnd, hmem⟩, (h.tabs (cls k)).above, (h.tabs (cls k)).live_gen⟩
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
      exact h.tabs c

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

/-- Whether `p` points at a live object. -/
@[inline] def alive (u : MemMap K) {k : K} (p : Ptr k) : Bool := u.store.alive p

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[inline] def get (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.store.get p f

/-- `get` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def getA (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) : Ty f :=
  u.store.getA p f h

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing.

Each of the three operations below takes the store out of the record first. Projecting it while
the record still holds it leaves the memory shared, and then every write copies it — the record is
destructured so that the write is in place, which `LEAN_ABORT_ON_NONLINEAR=1` checks. -/
@[inline] def set (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : MemMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.set p f v, wf_set h p f v⟩

/-- A new object of kind `k` with fields `init`. -/
@[inline] def alloc (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × MemMap K :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.alloc k init
    (r.1, ⟨r.2, wf_alloc h k init⟩)

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def free (u : MemMap K) {k : K} (p : Ptr k) : MemMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.free p, wf_free h p⟩

/-- `p` has been freed from `u`: its slot has moved past `p`'s generation, or is dead at it. -/
def Freed (u : MemMap K) {k : K} (p : Ptr k) : Prop := MemPrim.Freed u.store p

/-! ### The laws -/

private theorem size (u : MemMap K) (k : K) : cls k < u.store.tabs.size := by
  rw [u.wf.size]; exact cls_lt k

theorem get_set_self (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.set p f v).get p f = v :=
  MemPrim.get_set_self u.store p f v h (u.size k)

theorem get_set_other (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (u.set p f v).get q g = u.get q g :=
  MemPrim.get_set_other u.store p q f g v hne (u.size k)

/-- `get_set_other` for two fields of the same object. -/
theorem get_set_field (u : MemMap K) {k : K} (p : Ptr k) {f g : Field k} (v : Ty f)
    (h : f ≠ g) : (u.set p f v).get p g = u.get p g :=
  get_set_other u p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

theorem get_dead (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p = false) :
    u.get p f = dflt f :=
  MemPrim.get_dead u.store p f h

theorem getA_eq_get (u : MemMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) :
    u.getA p f h = u.get p f :=
  MemPrim.getA_eq_get u.store p f h

theorem alive_set (u : MemMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).alive q = u.alive q :=
  MemPrim.alive_set u.store p f v q (u.size k)

theorem raw_ne_zero (u : MemMap K) {k : K} (p : Ptr k) (h : u.alive p) : p.raw ≠ 0 :=
  MemPrim.raw_ne_zero u.wf p h

theorem alloc_fresh (u : MemMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.alive (u.alloc k init).1 ∧ u.alive (u.alloc k init).1 = false ∧
    (∀ f, (u.alloc k init).2.get (u.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (u.alloc k init).1.raw) →
      (u.alloc k init).2.alive q = u.alive q ∧
        ∀ g : Field k', (u.alloc k init).2.get q g = u.get q g :=
  MemPrim.alloc_fresh u.wf k init

theorem free_dead (u : MemMap K) {k : K} (p : Ptr k) :
    (u.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (u.free p).alive q = u.alive q ∧ ∀ g : Field k', (u.free p).get q g = u.get q g :=
  MemPrim.free_dead p (u.size k)

theorem freed_free_self (u : MemMap K) {k : K} (p : Ptr k) (h : u.alive p) :
    (u.free p).Freed p :=
  MemPrim.freed_free_self p h (u.size k)

theorem not_alive_of_freed (u : MemMap K) {k : K} (p : Ptr k) (h : u.Freed p) :
    u.alive p = false :=
  MemPrim.not_alive_of_freed p h

theorem freed_set (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : u.Freed p) : (u.set q f v).Freed p :=
  MemPrim.freed_set p q f v h (u.size k')

theorem freed_free (u : MemMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : u.Freed p) :
    (u.free q).Freed p :=
  MemPrim.freed_free p q h (u.size k')

theorem freed_alloc (u : MemMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : u.Freed p) : (u.alloc k' init).2.Freed p :=
  MemPrim.freed_alloc u.wf p k' init h

end MemMap

end MemPrim
end Bytestore

import Bytestore.Mem
import Bytestore.SlotMap.Schema

/-!
# The model

The model is the slot map with unbounded numbers: one header word per slot and `width` field words
per slot, all `Nat`, kept in `NatMem`s. Slots are handed out from a free list first, then by
bumping `next`, which has no bound. The invariant `Inv` lives in the structure, so the laws hold
for every model without preconditions.

The laws at the end of this file are the ones `Spec.lean` states for `SlotMap`.
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

structure Inv (hdr : NatMem) (next : Nat) (free : List Nat) : Prop where
  free_lt : ∀ i ∈ free, i < next
  /-- A slot on the free list is dead and can take another generation. -/
  free_ok : ∀ i ∈ free, hdr.read i % 2 = 0 ∧ genH (hdr.read i) < maxGen
  nodup : free.Nodup
  /-- Slots from `next` on have never been used. -/
  above : ∀ i, next ≤ i → hdr.read i = 0
  /-- A live slot's generation is at least `1`, so no live pointer is `0`. -/
  live_gen : ∀ i, hdr.read i % 2 = 1 → 1 ≤ genH (hdr.read i)

structure Model (K : Type) [Schema K] where
  hdr : NatMem
  fld : NatMem
  next : Nat
  freeList : List Nat
  inv : Inv hdr next freeList

namespace Model

/-! ## Operations

Every operation that returns a model takes its argument apart first, so that the memories are not
shared with the old model while they are written.
-/

/-- The field word `j` of the slot of pointer `r`. -/
@[inline] def off (r j : Nat) : Nat := slotOf r * width K + j

@[inline] def aliveRaw (m : Model K) (kd r : Nat) : Bool :=
  decide (slotOf r < m.next) && m.hdr.read (slotOf r) == mkHdr kd (genOf r)

def empty : Model K :=
  ⟨{}, {}, 0, [], ⟨by simp, by simp, .nil, by simp, by simp⟩⟩

@[inline] def alive (m : Model K) {k : K} (p : Ptr k) : Bool := m.aliveRaw (kindIdx k) p.raw

/-- The words of field `f` of the object at `r`. -/
@[inline] def readF (m : Model K) (r : Nat) {k : K} (f : Field k) : Fin (codec f).words → Nat :=
  fun i => m.fld.read (off (K := K) r (index f + i))

@[inline] def get (m : Model K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if m.alive p then (codec f).decN (m.readF p.raw f) else dflt f

/-- `get` for a pointer known to be alive. -/
@[inline] def getA (m : Model K) {k : K} (p : Ptr k) (f : Field k) (_ : m.alive p) : Ty f :=
  (codec f).decN (m.readF p.raw f)

/-- Write `n` words from word `o` on. -/
@[inline] def setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) : Model K :=
  match m with
  | ⟨hdr, fld, next, free, inv⟩ => ⟨hdr, fld.writeN o n ws, next, free, inv⟩

@[inline] def set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Model K :=
  if m.alive p then m.setW (off (K := K) p.raw (index f)) (codec f).words ((codec f).encN v)
  else m

theorem inv_reuse {hdr : NatMem} {next i : Nat} {rest : List Nat} (I : Inv hdr next (i :: rest))
    {kd : Nat} (hk : kd < 2 ^ 31) :
    Inv (hdr.write i (mkHdr kd (genH (hdr.read i) + 1))) next rest := by
  have hi := I.free_lt i List.mem_cons_self
  have hnd := List.nodup_cons.mp I.nodup
  refine ⟨fun j hj => I.free_lt j (List.mem_cons_of_mem _ hj), fun j hj => ?_, hnd.2,
    fun j hj => ?_, fun j hj => ?_⟩
  · have hji : i ≠ j := fun e => hnd.1 (e ▸ hj)
    rw [NatMem.read_write, ite_eq_right hji]
    exact I.free_ok j (List.mem_cons_of_mem _ hj)
  · rw [NatMem.read_write, ite_eq_right (by omega)]; exact I.above j hj
  · rw [NatMem.read_write] at hj ⊢
    split
    · rw [genH_mkHdr _ hk]; omega
    · rename_i h; rw [ite_eq_right h] at hj; exact I.live_gen j hj

theorem inv_bump {hdr : NatMem} {next : Nat} (I : Inv hdr next []) {kd : Nat} (hk : kd < 2 ^ 31) :
    Inv (hdr.write next (mkHdr kd (genH (hdr.read next) + 1))) (next + 1) [] := by
  refine ⟨by simp, by simp, .nil, fun j hj => ?_, fun j hj => ?_⟩
  · rw [NatMem.read_write, ite_eq_right (by omega)]; exact I.above j (by omega)
  · rw [NatMem.read_write] at hj ⊢
    split
    · rw [genH_mkHdr _ hk]; omega
    · rename_i h; rw [ite_eq_right h] at hj; exact I.live_gen j hj

/-- Take a slot for an object of kind `k`, mark it live under a new generation, and return its
pointer. -/
@[inline] def claim (m : Model K) (k : K) : Nat × Model K :=
  match m with
  | ⟨hdr, fld, next, free, inv⟩ =>
    match free, inv with
    | i :: rest, inv =>
      let g := genH (hdr.read i) + 1
      (mkRaw i g, ⟨hdr.write i (mkHdr (kindIdx k) g), fld, next, rest, inv_reuse inv (kindIdx_lt k)⟩)
    | [], inv =>
      let g := genH (hdr.read next) + 1
      (mkRaw next g, ⟨hdr.write next (mkHdr (kindIdx k) g), fld, next + 1, [],
        inv_bump inv (kindIdx_lt k)⟩)

/-- Write every field in `fs` of the object at `r`. -/
def initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f) :
    List (Field k) → Model K
  | [] => m
  | f :: fs =>
    (m.setW (off (K := K) r (index f)) (codec f).words ((codec f).encN (init f))).initFields r
      init fs

@[inline] def alloc (m : Model K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Model K :=
  let (r, m') := m.claim k
  (⟨r⟩, m'.initFields r init (fields k))

theorem aliveRaw_iff {m : Model K} {kd r : Nat} :
    m.aliveRaw kd r = true ↔ slotOf r < m.next ∧ m.hdr.read (slotOf r) = mkHdr kd (genOf r) := by
  simp [aliveRaw]

theorem inv_free {hdr : NatMem} {next : Nat} {free : List Nat} (I : Inv hdr next free) {kd r : Nat}
    (hs : slotOf r < next) (hh : hdr.read (slotOf r) = mkHdr kd (genOf r)) :
    Inv (hdr.write (slotOf r) (deadHdr (genOf r))) next
      (if genOf r < maxGen then slotOf r :: free else free) := by
  have notin : slotOf r ∉ free := fun hm => by
    have := (I.free_ok _ hm).1; rw [hh, mkHdr_odd] at this; exact absurd this (by decide)
  have other : ∀ j ∈ free, (hdr.write (slotOf r) (deadHdr (genOf r))).read j = hdr.read j := by
    intro j hj; rw [NatMem.read_write, ite_eq_right (fun (e : slotOf r = j) => notin (e ▸ hj))]
  have base : ∀ j, next ≤ j → (hdr.write (slotOf r) (deadHdr (genOf r))).read j = 0 := by
    intro j hj; rw [NatMem.read_write, ite_eq_right (by omega)]; exact I.above j hj
  have live : ∀ j, (hdr.write (slotOf r) (deadHdr (genOf r))).read j % 2 = 1 →
      1 ≤ genH ((hdr.write (slotOf r) (deadHdr (genOf r))).read j) := by
    intro j hj; rw [NatMem.read_write] at hj ⊢
    split
    · rename_i h; rw [ite_eq_left h, deadHdr_even] at hj; exact absurd hj (by decide)
    · rename_i h; rw [ite_eq_right h] at hj; exact I.live_gen j hj
  split
  · rename_i hg
    refine ⟨fun j hj => ?_, fun j hj => ?_, List.nodup_cons.mpr ⟨notin, I.nodup⟩, base, live⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact hs
      · exact I.free_lt j hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · rw [NatMem.read_write, ite_eq_left rfl, genH_deadHdr]; exact ⟨deadHdr_even _, hg⟩
      · rw [other j hj]; exact I.free_ok j hj
  · exact ⟨I.free_lt, fun j hj => by rw [other j hj]; exact I.free_ok j hj, I.nodup, base, live⟩

/-- Mark the slot of the live pointer `r` dead; return it to the free list unless its generation
is the last one, which retires it. -/
@[inline] def freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) : Model K :=
  match m, h with
  | ⟨hdr, fld, next, free, inv⟩, h =>
    ⟨hdr.write (slotOf r) (deadHdr (genOf r)), fld, next,
      if genOf r < maxGen then slotOf r :: free else free,
      inv_free inv (aliveRaw_iff.mp h).1 (aliveRaw_iff.mp h).2⟩

@[inline] def free (m : Model K) {k : K} (p : Ptr k) : Model K :=
  if h : m.aliveRaw (kindIdx k) p.raw then m.freeAt h else m

/-- The pointer `r` was freed: its slot has moved on to a later generation, or is dead at the
pointer's own generation. -/
def Freed (m : Model K) (r : Nat) : Prop :=
  slotOf r < m.next ∧
    (genOf r < genH (m.hdr.read (slotOf r)) ∨
      (genOf r = genH (m.hdr.read (slotOf r)) ∧ m.hdr.read (slotOf r) % 2 = 0))

/-! ## Lemmas -/

@[simp] theorem hdr_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) : (m.setW o n ws).hdr = m.hdr :=
  by cases m; rfl
@[simp] theorem next_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).next = m.next := by cases m; rfl
@[simp] theorem fld_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).fld = m.fld.writeN o n ws := by cases m; rfl
@[simp] theorem freeList_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).freeList = m.freeList := by cases m; rfl

@[simp] theorem aliveRaw_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) (kd r : Nat) :
    (m.setW o n ws).aliveRaw kd r = m.aliveRaw kd r := by simp [aliveRaw]

/-- Write one word. -/
@[inline] def setW1 (m : Model K) (o w : Nat) : Model K :=
  match m with
  | ⟨hdr, fld, next, free, inv⟩ => ⟨hdr, fld.write o w, next, free, inv⟩

@[simp] theorem hdr_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).hdr = m.hdr := by cases m; rfl
@[simp] theorem next_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).next = m.next := by
  cases m; rfl
@[simp] theorem fld_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).fld = m.fld.write o w := by
  cases m; rfl
@[simp] theorem freeList_setW1 (m : Model K) (o w : Nat) :
    (m.setW1 o w).freeList = m.freeList := by cases m; rfl
@[simp] theorem aliveRaw_setW1 (m : Model K) (o w kd r : Nat) :
    (m.setW1 o w).aliveRaw kd r = m.aliveRaw kd r := by simp [aliveRaw]

theorem off_add (r j i : Nat) : off (K := K) r j + i = off (K := K) r (j + i) := by
  unfold off; omega

/-- A word of a field is a word of the slot. -/
theorem index_add_lt {k : K} (f : Field k) (i : Fin (codec f).words) : index f + i < width K := by
  have := index_fit f; omega

/-- Two words of two fields of one object coincide only if they are the same word of the same
field. -/
theorem word_eq {k : K} {f g : Field k} {i j : Nat} (hi : i < (codec f).words)
    (hj : j < (codec g).words) (h : index f + i = index g + j) : f = g ∧ i = j := by
  by_cases hfg : f = g
  · subst hfg; exact ⟨rfl, by omega⟩
  · rcases index_disj hfg with e | e <;> omega

@[simp] theorem hdr_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) : (m.initFields r init fs).hdr = m.hdr := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih => simp [initFields, ih]

@[simp] theorem next_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) : (m.initFields r init fs).next = m.next := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih => simp [initFields, ih]

@[simp] theorem aliveRaw_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (kd r' : Nat) :
    (m.initFields r init fs).aliveRaw kd r' = m.aliveRaw kd r' := by
  simp [aliveRaw]

theorem off_inj {r r' j j' : Nat} (hj : j < width K) (hj' : j' < width K)
    (h : off (K := K) r j = off (K := K) r' j') : slotOf r = slotOf r' ∧ j = j' := by
  unfold off at h
  rcases Nat.lt_trichotomy (slotOf r) (slotOf r') with hl | he | hl
  · have : (slotOf r + 1) * width K ≤ slotOf r' * width K := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega
  · rw [he] at h; exact ⟨he, by omega⟩
  · have : (slotOf r' + 1) * width K ≤ slotOf r * width K := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega

theorem read_initFields_other (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (o : Nat)
    (h : ∀ f ∈ fs, ∀ i < (codec f).words, off (K := K) r (index f + i) ≠ o) :
    (m.initFields r init fs).fld.read o = m.fld.read o := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    simp only [initFields]
    rw [ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg)), fld_setW, NatMem.read_writeN,
      dite_eq_right]
    intro c
    exact h f List.mem_cons_self (o - off (K := K) r (index f)) (by omega)
      (by rw [← off_add]; omega)

theorem read_initFields_self (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (f : Field k) (hf : f ∈ fs) (i : Fin (codec f).words) :
    (m.initFields r init fs).fld.read (off (K := K) r (index f + i)) =
      (codec f).encN (init f) i := by
  induction fs generalizing m with
  | nil => simp at hf
  | cons g fs ih =>
    simp only [initFields]
    by_cases hm : f ∈ fs
    · exact ih _ hm
    · have hgf : g = f := by
        rcases List.mem_cons.mp hf with e | e
        · exact e.symm
        · exact absurd e hm
      subst hgf
      rw [read_initFields_other _ _ _ _ _ (fun f' hf' j hj e => hm (by
        have := (off_inj (K := K) (index_add_lt f' ⟨j, hj⟩) (index_add_lt g i) e).2
        exact (word_eq hj i.isLt this).1 ▸ hf'))]
      rw [fld_setW, NatMem.read_writeN, dite_eq_left (by rw [← off_add]; omega)]
      congr 1; apply Fin.ext; simp only; unfold off; omega

/-- Two live pointers to the same slot are the same pointer, of the same kind. -/
theorem alive_unique {m : Model K} {kd kd' r r' : Nat} (hk : kd < 2 ^ 31) (hk' : kd' < 2 ^ 31)
    (h : m.aliveRaw kd r = true) (h' : m.aliveRaw kd' r' = true) (hs : slotOf r = slotOf r') :
    kd = kd' ∧ r = r' := by
  rw [aliveRaw_iff] at h h'
  rw [hs] at h
  obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' (h.2.symm.trans h'.2)
  exact ⟨e1, raw_eq hs e2⟩

/-- What `claim` does: the new pointer is live, was dead, and nothing else changes liveness or
fields. -/
theorem claim_spec (m : Model K) (k : K) :
    (m.claim k).2.aliveRaw (kindIdx k) (m.claim k).1 = true ∧
    (∀ kd', m.aliveRaw kd' (m.claim k).1 = false) ∧
    (∀ kd' r', kd' < 2 ^ 31 → (kd' ≠ kindIdx k ∨ r' ≠ (m.claim k).1) →
      (m.claim k).2.aliveRaw kd' r' = m.aliveRaw kd' r') ∧
    (m.claim k).2.fld = m.fld := by
  obtain ⟨hdr, fld, next, free, I⟩ := m
  have hk := kindIdx_lt k
  cases free with
  | cons i rest =>
    simp only [claim]
    have hi : i < next := I.free_lt i List.mem_cons_self
    have hdead := (I.free_ok i List.mem_cons_self)
    have hg : genH (hdr.read i) + 1 < 1048576 := by have := hdead.2; unfold maxGen at this; omega
    have hs := slotOf_mkRaw i hg
    have hgn := genOf_mkRaw i hg
    refine ⟨?_, ?_, ?_, trivial⟩
    · rw [aliveRaw_iff, hs, hgn]; exact ⟨hi, by simp [NatMem.read_write]⟩
    · intro kd'; apply Bool.eq_false_iff.mpr; intro e
      rw [aliveRaw_iff, hs] at e; exact absurd e.2 (ne_mkHdr_of_even hdead.1 _ _)
    · intro kd' r' hk' hne
      by_cases hsl : slotOf r' = i
      · have before : aliveRaw (K := K) ⟨hdr, fld, next, i :: rest, I⟩ kd' r' = false := by
          apply Bool.eq_false_iff.mpr; intro e
          rw [aliveRaw_iff, hsl] at e; exact absurd e.2 (ne_mkHdr_of_even hdead.1 _ _)
        rw [before]
        apply Bool.eq_false_iff.mpr; intro e
        rw [aliveRaw_iff] at e
        simp only [hsl, NatMem.read_write, ite_true] at e
        obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' e.2
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hgn, e2]))
      · simp only [aliveRaw, NatMem.read_write, Ne.symm hsl, ite_false]
  | nil =>
    simp only [claim]
    have h0 : hdr.read next = 0 := I.above next (Nat.le_refl _)
    have hg : genH (hdr.read next) + 1 < 1048576 := by rw [h0]; decide
    have hs := slotOf_mkRaw next hg
    have hgn := genOf_mkRaw next hg
    refine ⟨?_, ?_, ?_, trivial⟩
    · rw [aliveRaw_iff, hs, hgn]; exact ⟨Nat.lt_succ_self _, by simp [NatMem.read_write]⟩
    · intro kd'; apply Bool.eq_false_iff.mpr; intro e
      rw [aliveRaw_iff, hs] at e; exact absurd e.1 (Nat.lt_irrefl _)
    · intro kd' r' hk' hne
      by_cases hsl : slotOf r' = next
      · have before : aliveRaw (K := K) ⟨hdr, fld, next, [], I⟩ kd' r' = false := by
          apply Bool.eq_false_iff.mpr; intro e
          rw [aliveRaw_iff, hsl] at e; exact absurd e.1 (Nat.lt_irrefl _)
        rw [before]
        apply Bool.eq_false_iff.mpr; intro e
        rw [aliveRaw_iff] at e
        simp only [hsl, NatMem.read_write, ite_true] at e
        obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' e.2
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hgn, e2]))
      · have : (slotOf r' < next + 1) = (slotOf r' < next) := by apply propext; omega
        simp only [aliveRaw, NatMem.read_write, Ne.symm hsl, ite_false, this]

/-! ## The laws -/

theorem get_set_self (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : m.alive p = true) : (m.set p f v).get p f = v := by
  simp only [alive] at h
  simp only [get, set, alive, h, ite_true, aliveRaw_setW]
  have : (m.setW (off (K := K) p.raw (index f)) (codec f).words ((codec f).encN v)).readF p.raw f =
      (codec f).encN v := by
    funext i
    simp only [readF, fld_setW, NatMem.read_writeN]
    rw [dite_eq_left (by rw [← off_add]; omega)]
    congr 1; apply Fin.ext; simp only; unfold off; omega
  rw [this, (codec f).decN_encN]

theorem get_set_other (m : Model K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (m.set p f v).get q g = m.get q g := by
  unfold set
  by_cases hp : m.aliveRaw (kindIdx k) p.raw = true
  · simp only [alive, hp, ite_true]
    unfold get alive
    rw [aliveRaw_setW]
    by_cases hq : m.aliveRaw (kindIdx k') q.raw = true
    · rw [ite_eq_left hq, ite_eq_left hq]
      congr 1; funext j
      simp only [readF, fld_setW, NatMem.read_writeN]
      rw [dite_eq_right]
      intro c
      have e : off (K := K) p.raw (index f + (off (K := K) q.raw (index g + j) -
          off (K := K) p.raw (index f))) = off (K := K) q.raw (index g + j) := by
        rw [← off_add]; omega
      obtain ⟨hsl, hj⟩ := off_inj (K := K) (index_add_lt f ⟨_, by omega⟩) (index_add_lt g j) e
      obtain ⟨hkd, hr⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hp hq hsl
      have hk : k = k' := kindIdx_inj hkd
      subst hk
      have := (word_eq (by omega) j.isLt hj).1
      subst this
      exact hne (by simp [loc, hr])
    · simp only [hq, Bool.false_eq_true, ite_false]
  · simp only [alive, hp, Bool.false_eq_true, ite_false]

theorem get_dead (m : Model K) {k : K} (p : Ptr k) (f : Field k) (h : m.alive p = false) :
    m.get p f = dflt f := by
  simp [get, h]

theorem getA_eq_get (m : Model K) {k : K} (p : Ptr k) (f : Field k) (h : m.alive p = true) :
    m.getA p f h = m.get p f := by
  simp [getA, get, h]

theorem alive_set (m : Model K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (m.set p f v).alive q = m.alive q := by
  unfold set alive; split <;> simp

theorem alive_raw_ne_zero (m : Model K) {k : K} (p : Ptr k) (h : m.alive p = true) : p.raw ≠ 0 := by
  simp only [alive, aliveRaw_iff] at h
  apply raw_ne_zero
  have := m.inv.live_gen _ (by rw [h.2]; exact mkHdr_odd _ _)
  rwa [h.2, genH_mkHdr _ (kindIdx_lt k)] at this

theorem alloc_fresh (m : Model K) (k : K) (init : (f : Field k) → Ty f) :
    (m.alloc k init).2.alive (m.alloc k init).1 = true ∧ m.alive (m.alloc k init).1 = false ∧
    (∀ f, (m.alloc k init).2.get (m.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (m.alloc k init).1.raw) →
      (m.alloc k init).2.alive q = m.alive q ∧ (m.alloc k init).2.get q g = m.get q g := by
  obtain ⟨hnew, hold, hframe, hfld⟩ := claim_spec m k
  simp only [alloc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [alive, aliveRaw_initFields]; exact hnew
  · exact hold _
  · intro f
    simp only [get, alive, aliveRaw_initFields, hnew, ite_true]
    have : ((m.claim k).2.initFields (m.claim k).1 init (fields k)).readF (m.claim k).1 f =
        (codec f).encN (init f) := by
      funext i; exact read_initFields_self _ _ _ _ f (mem_fields f) i
    rw [this, (codec f).decN_encN]
  · intro k' q g hne
    have ha : (m.claim k).2.aliveRaw (kindIdx k') q.raw = m.aliveRaw (kindIdx k') q.raw :=
      hframe _ _ (kindIdx_lt k') hne
    refine ⟨by simp only [alive, aliveRaw_initFields]; exact ha, ?_⟩
    by_cases hq : m.aliveRaw (kindIdx k') q.raw = true
    · have hfldq : ((m.claim k).2.initFields (m.claim k).1 init (fields k)).readF q.raw g =
          m.readF q.raw g := by
        funext j
        simp only [readF]
        rw [read_initFields_other, hfld]
        intro f _ i hi e
        obtain ⟨hsl, -⟩ := off_inj (K := K) (index_add_lt f ⟨i, hi⟩) (index_add_lt g j) e
        obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hnew (ha.trans hq) hsl
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne e2.symm
      simp only [get, alive, aliveRaw_initFields, ha, hq, ite_true, hfldq]
    · simp only [Bool.not_eq_true] at hq
      simp only [get, alive, aliveRaw_initFields, ha, hq, Bool.false_eq_true, ite_false]

@[simp] theorem hdr_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).hdr = m.hdr.write (slotOf r) (deadHdr (genOf r)) := by
  cases m; rfl
@[simp] theorem fld_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).fld = m.fld := by cases m; rfl
@[simp] theorem next_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).next = m.next := by cases m; rfl

theorem free_dead (m : Model K) {k : K} (p : Ptr k) :
    (m.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (m.free p).alive q = m.alive q ∧ (m.free p).get q g = m.get q g := by
  unfold free
  split
  · rename_i h
    have dead : (m.freeAt h).aliveRaw (kindIdx k) p.raw = false := by
      cases e : (m.freeAt h).aliveRaw (kindIdx k) p.raw; · rfl
      rw [aliveRaw_iff] at e
      simp only [hdr_freeAt, NatMem.read_write, ite_true] at e
      exact absurd e.2 (ne_mkHdr_of_even (deadHdr_even _) _ _)
    have frame : ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
        (m.freeAt h).aliveRaw (kindIdx k') q.raw = m.aliveRaw (kindIdx k') q.raw := by
      intro k' q hne
      by_cases hsl : slotOf q.raw = slotOf p.raw
      · have before : m.aliveRaw (kindIdx k') q.raw = false := by
          cases e : m.aliveRaw (kindIdx k') q.raw; · rfl
          obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') h e hsl.symm
          rcases hne with hne | hne
          · exact absurd e1.symm hne
          · exact absurd e2.symm hne
        rw [before]
        cases e : (m.freeAt h).aliveRaw (kindIdx k') q.raw; · rfl
        rw [aliveRaw_iff] at e
        simp only [hdr_freeAt, hsl, NatMem.read_write, ite_true] at e
        exact absurd e.2 (ne_mkHdr_of_even (deadHdr_even _) _ _)
      · simp only [aliveRaw, hdr_freeAt, next_freeAt, NatMem.read_write, Ne.symm hsl, ite_false]
    refine ⟨dead, fun {k'} q g hne => ⟨frame q hne, ?_⟩⟩
    by_cases hq : m.aliveRaw (kindIdx k') q.raw = true
    · simp only [get, alive, frame q hne, hq, ite_true]
      rfl
    · simp only [Bool.not_eq_true] at hq
      simp only [get, alive, frame q hne, hq, Bool.false_eq_true, ite_false]
  · rename_i h
    simp only [Bool.not_eq_true] at h
    refine ⟨by simpa [alive] using h, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- `free p` leaves the liveness of every other pointer as it was. -/
theorem alive_free_other (m : Model K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (m.free p).alive q = m.alive q := by
  unfold free
  split
  · rename_i h
    simp only [alive]
    by_cases hsl : slotOf q.raw = slotOf p.raw
    · have before : m.aliveRaw (kindIdx k') q.raw = false := by
        cases e : m.aliveRaw (kindIdx k') q.raw; · rfl
        obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') h e hsl.symm
        rcases hne with hne | hne
        · exact absurd e1.symm hne
        · exact absurd e2.symm hne
      rw [before]
      cases e : (m.freeAt h).aliveRaw (kindIdx k') q.raw; · rfl
      rw [aliveRaw_iff] at e
      simp only [hdr_freeAt, hsl, NatMem.read_write, ite_true] at e
      exact absurd e.2 (ne_mkHdr_of_even (deadHdr_even _) _ _)
    · simp only [aliveRaw, hdr_freeAt, next_freeAt, NatMem.read_write, Ne.symm hsl, ite_false]
  · rfl

/-- `alloc` leaves the liveness of every pointer other than the new one as it was. -/
theorem alive_alloc_other (m : Model K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (m.alloc k init).1.raw) :
    (m.alloc k init).2.alive q = m.alive q := by
  obtain ⟨-, -, hframe, -⟩ := claim_spec m k
  simp only [alloc, alive, aliveRaw_initFields]
  exact hframe _ _ (kindIdx_lt k') hne

/-! ## Freed pointers stay dead -/

theorem not_alive_of_freed (m : Model K) {k : K} (p : Ptr k) (h : m.Freed p.raw) :
    m.alive p = false := by
  cases e : m.alive p; · rfl
  simp only [alive, aliveRaw_iff] at e
  have hg := genH_mkHdr (genOf p.raw) (kindIdx_lt k)
  rw [← e.2] at hg
  rcases h.2 with h2 | h2
  · omega
  · rw [e.2, mkHdr_odd] at h2; exact absurd h2.2 (by decide)

theorem freed_free_self (m : Model K) {k : K} (p : Ptr k) (h : m.alive p = true) :
    (m.free p).Freed p.raw := by
  simp only [alive] at h
  have hs := (aliveRaw_iff.mp h).1
  simp only [free, h, dite_true, Freed, next_freeAt, hdr_freeAt, NatMem.read_write, ite_true,
    genH_deadHdr]
  exact ⟨hs, Or.inr ⟨trivial, deadHdr_even _⟩⟩

theorem freed_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) {r : Nat} (h : m.Freed r) :
    (m.setW o n ws).Freed r := by simpa [Freed] using h

theorem freed_setW1 (m : Model K) (o w : Nat) {r : Nat} (h : m.Freed r) :
    (m.setW1 o w).Freed r := by simpa [Freed] using h

theorem freed_set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) {r : Nat}
    (h : m.Freed r) : (m.set p f v).Freed r := by
  unfold set; split
  · simpa [Freed] using h
  · exact h

theorem freed_free (m : Model K) {k : K} (p : Ptr k) {r : Nat} (h : m.Freed r) :
    (m.free p).Freed r := by
  unfold free; split
  · rename_i ha
    have hl := aliveRaw_iff.mp ha
    simp only [Freed, next_freeAt, hdr_freeAt, NatMem.read_write]
    refine ⟨h.1, ?_⟩
    split
    · rename_i e
      rw [genH_deadHdr]
      -- The freed slot was live under `p`'s generation, so `r` was already behind it.
      rcases h.2 with h2 | h2
      · rw [← e, hl.2, genH_mkHdr _ (kindIdx_lt k)] at h2; exact Or.inl h2
      · rw [← e, hl.2, mkHdr_odd] at h2; exact absurd h2.2 (by decide)
    · exact h.2
  · exact h

theorem freed_alloc (m : Model K) (k : K) (init : (f : Field k) → Ty f) {r : Nat}
    (h : m.Freed r) : (m.alloc k init).2.Freed r := by
  simp only [alloc]
  unfold Freed at h ⊢
  rw [hdr_initFields, next_initFields]
  obtain ⟨hdr, fld, next, free, I⟩ := m
  have hk := kindIdx_lt k
  cases free with
  | cons i rest =>
    simp only [claim] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [NatMem.read_write]
    by_cases hi : i = slotOf r
    · subst hi
      rw [ite_eq_left rfl, genH_mkHdr _ hk]
      rcases h.2 with h2 | h2 <;> omega
    · rw [ite_eq_right hi]; exact h.2
  | nil =>
    simp only [claim] at h ⊢
    have h1 := h.1
    refine ⟨by omega, ?_⟩
    rw [NatMem.read_write, ite_eq_right (by omega)]; exact h.2

end Model

end Bytestore

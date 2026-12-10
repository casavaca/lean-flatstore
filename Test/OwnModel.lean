import Test.Model

/-!
# Ownership: the model

An `OwnSchema` adds *own fields* to a schema: pointer fields that own their target. Every object
has at most one owner, so the own fields form trees, and an object is freed only when nothing owns
it. The store keeps, for every slot, a back-pointer to the own field that owns the object in it:
the word index of that field plus one, or `0` when the object has no owner.

`Wf` is the invariant the ownership operations keep: every own field of a live object is empty or
holds a live object of the field's target kind, and that object's back-pointer names the field.
Because of it, a pointer read out of an own field of a live object needs no liveness check.

Own fields are written only by `put` and `take`; `set` writes data fields. Weak pointers are
ordinary data fields of type `Ptr` or `Ptr?` and are checked on use, as in the plain slot map.
-/

namespace FlatStore
open Schema

open OwnSchema
open ModelBits

/-- The model slot of the object a stored own word names, read as a pointer of kind `k`. -/
@[inline] def gslot {K : Type} [OwnSchema K] (k : K) (w : Nat) : Nat := slotOf (graw (cls k) w)

theorem gslot_eq {K : Type} [OwnSchema K] (k : K) (w : Nat) :
    gslot k w = slotOf (Model.gr (⟨w⟩ : Ptr k)) := rfl

/-- The model's number for a pointer built from a word. -/
theorem gr_mk {K : Type} [Schema K] {k : K} (w : Nat) :
    Model.gr (⟨w⟩ : Ptr k) = graw (cls k) w := rfl

variable {K : Type} [OwnSchema K]

structure OwnModel (K : Type) [OwnSchema K] where
  m : Model K
  /-- The back-pointer of each slot: the word index of the owning field plus one, or `0`. -/
  par : NatMem

namespace Model

/-- The word of own field `o` of the object `x`. -/
@[inline] def ownW (m : Model K) {k : K} (x : Ptr k) (o : Own k) : Nat :=
  m.fld.read (off (gr x) (oindex o))

@[simp] theorem alive_setW (m : Model K) (o w : Nat) {k : K} (p : Ptr k) :
    (m.setW1 o w).alive p = m.alive p := by simp [alive]

theorem aliveRaw_set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (kd r : Nat) :
    (m.set p f v).aliveRaw kd r = m.aliveRaw kd r := by
  unfold set; split <;> simp

theorem fld_free (m : Model K) {k : K} (p : Ptr k) : (m.free p).fld = m.fld := by
  unfold free; split <;> simp

theorem hdr_set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (m.set p f v).hdr = m.hdr := by unfold set; split <;> simp

theorem next_set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (m.set p f v).next = m.next := by unfold set; split <;> simp

/-- A pointer alive after `free p` was alive before and is not `p`. -/
theorem alive_of_alive_free (m : Model K) {k k' : K} (p : Ptr k) (x : Ptr k')
    (h : (m.free p).alive x = true) :
    m.alive x = true ∧ (kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) := by
  obtain ⟨hdead, hframe⟩ := m.free_dead p
  have hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw := by
    by_cases e1 : kindIdx k' = kindIdx k
    · by_cases e2 : x.raw = p.raw
      · exfalso
        have hk : k = k' := kindIdx_inj e1.symm
        subst hk
        have : (m.free p).alive x = (m.free p).alive p := by
          simp only [alive, gr]
          rw [e2]
        rw [this, hdead] at h; exact absurd h (by decide)
      · exact Or.inr e2
    · exact Or.inl e1
  refine ⟨?_, hne⟩
  rw [← m.alive_free_other p x hne]; exact h

/-- A pointer alive before `claim` is not in the claimed slot. -/
theorem slot_ne_claim (m : Model K) (k : K) {k' : K} (x : Ptr k') (hx : m.alive x = true) :
    slotOf (gr x) ≠ slotOf (m.claim k).1 := by
  obtain ⟨hnew, hold, hframe, -, -⟩ := claim_spec m k
  have hne : kindIdx k' ≠ kindIdx k ∨ gr x ≠ (m.claim k).1 := by
    by_cases e1 : kindIdx k' = kindIdx k
    · by_cases e2 : gr x = (m.claim k).1
      · exfalso
        have := hold (kindIdx k)
        simp only [alive] at hx
        rw [← e1, ← e2, hx] at this
        exact absurd this (by decide)
      · exact Or.inr e2
    · exact Or.inl e1
  intro hs
  have hx' : (m.claim k).2.aliveRaw (kindIdx k') (gr x) = true := by
    rw [hframe _ _ (kindIdx_lt k') hne]; exact hx
  obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k') (kindIdx_lt k) hx' hnew hs
  rcases hne with h | h
  · exact h e1
  · exact h e2

/-- `alloc` writes only the new slot's words. -/
theorem alloc_fld_other (m : Model K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (x : Ptr k')
    (hx : m.alive x = true) {j : Nat} (hj : j < 2 ^ 16) :
    (m.alloc k init).2.fld.read (off (gr x) j) = m.fld.read (off (gr x) j) := by
  have hs := slot_ne_claim m k x hx
  simp only [alloc]
  rw [read_initFields_other, (claim_spec m k).2.2.2.1]
  intro f _ i hi e
  exact hs (off_inj (index_add_lt f ⟨i, hi⟩) hj e).1.symm

theorem alloc_alive_old (m : Model K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (x : Ptr k')
    (hx : m.alive x = true) : (m.alloc k init).2.alive x = true := by
  obtain ⟨-, hold, -, hframe⟩ := m.alloc_fresh k init
  have hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ (m.alloc k init).1.raw := by
    by_cases e1 : kindIdx k' = kindIdx k
    · by_cases e2 : x.raw = (m.alloc k init).1.raw
      · exfalso
        have hk : k = k' := kindIdx_inj e1.symm
        subst hk
        have : m.alive (m.alloc k init).1 = m.alive x := by
          simp only [alive, gr]
          rw [e2]
        rw [this, hx] at hold; exact absurd hold (by decide)
      · exact Or.inr e2
    · exact Or.inl e1
  rw [m.alive_alloc_other k init x hne]; exact hx

/-- The model number of the pointer `alloc` returns is the slot `claim` handed out. -/
theorem gr_alloc (m : Model K) (k : K) (init : (f : Field k) → Ty f) :
    gr (m.alloc k init).1 = (m.claim k).1 :=
  graw_lraw (claim_spec m k).2.2.2.2

end Model

namespace OwnModel

/-! ## Operations -/

def empty : OwnModel K := ⟨Model.empty, {}⟩

@[inline] def alive (s : OwnModel K) {k : K} (p : Ptr k) : Bool := s.m.alive p
@[inline] def get (s : OwnModel K) {k : K} (p : Ptr k) (f : Field k) : Ty f := s.m.get p f

/-- Write a data field. -/
@[inline] def set (s : OwnModel K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnModel K :=
  ⟨s.m.set p f v, s.par⟩

/-- Empty the own fields `os` of the slot of `r`. -/
def clearOwns (m : Model K) (r : Nat) {k : K} : List (Own k) → Model K
  | [] => m
  | o :: os => clearOwns (m.setW1 (Model.off r (oindex o)) 0) r os

/-- A new object with the given data fields, empty own fields and no owner. -/
def alloc (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × OwnModel K :=
  let pm := s.m.alloc k init
  (pm.1, ⟨clearOwns pm.2 (Model.gr pm.1) (owns k), s.par.write (slotOf (Model.gr pm.1)) 0⟩)

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
def child (s : OwnModel K) {k : K} (x : Ptr k) (o : Own k) : Ptr? (target o) :=
  if s.m.alive x then ⟨s.m.ownW x o⟩ else .nil

/-- Whether some own field holds `p`. -/
def owned (s : OwnModel K) {k : K} (p : Ptr k) : Bool := s.par.read (slotOf (Model.gr p)) != 0

/-- Put `c` in the own field `o` of `n`. Does nothing unless both are alive, `c` has no owner, and
the field is empty. -/
def put (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) : OwnModel K :=
  if s.m.alive n && s.m.alive c && s.par.read (slotOf (Model.gr c)) == 0 && s.m.ownW n o == 0 then
    ⟨s.m.setW1 (Model.off (Model.gr n) (oindex o)) c.raw,
      s.par.write (slotOf (Model.gr c)) (Model.off (Model.gr n) (oindex o) + 1)⟩
  else s

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
def take (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) : Ptr? (target o) × OwnModel K :=
  if s.m.alive n && s.m.ownW n o != 0 then
    (⟨s.m.ownW n o⟩, ⟨s.m.setW1 (Model.off (Model.gr n) (oindex o)) 0,
      s.par.write (gslot (target o) (s.m.ownW n o)) 0⟩)
  else (.nil, s)

/-- Clear the back-pointers of the objects held by the own fields `os` of the slot of `r`. -/
def clearPar (m : Model K) (par : NatMem) (r : Nat) {k : K} : List (Own k) → NatMem
  | [] => par
  | o :: os =>
    let w := m.fld.read (Model.off r (oindex o))
    clearPar m (if w = 0 then par else par.write (gslot (target o) w) 0) r os

/-- Free `p` if it is alive and has no owner; the objects its own fields hold stay alive and lose
their owner. Does nothing to an owned object. -/
def free (s : OwnModel K) {k : K} (p : Ptr k) : OwnModel K :=
  if s.m.alive p && s.par.read (slotOf (Model.gr p)) == 0 then
    ⟨s.m.free p, clearPar s.m s.par (Model.gr p) (owns k)⟩
  else s

/-- Free the object `q` names, if any. -/
@[inline] def freeOpt (s : OwnModel K) {k : K} (q : Ptr? k) : OwnModel K :=
  match q.toOption with
  | some c => s.free c
  | none => s

/-- Take the object out of own field `o` of `n` and free it. -/
def freeAt (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) : OwnModel K :=
  let r := s.take n o
  r.2.freeOpt r.1

/-- Allocate an object and put it in own field `o` of `n`. -/
def allocInto (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnModel K :=
  let r := s.alloc (target o) init
  (r.1, r.2.put n o r.1)

/-! ## What a data write leaves of the pair

The kernel compares `g (s.set p f v)` with `g s` by comparing the arguments first, and comparing
`s.set p f v` with `s` makes it evaluate `slotOf (graw c r)`, where it counts `2 ^ 20` out in
unary: half a minute, to learn that the two differ. So a proof rewrites with these two and with
`if_neg`, and leaves no step where a written store and the store it was written from are the
arguments of one function on the two sides of a `rfl`. -/

theorem par_mk (a : Model K) (b : NatMem) : (OwnModel.mk a b).par = b := rfl

/-- A data write leaves the back-pointers. A rewrite rule and not a definitional unfolding: see
above. -/
theorem par_set (s : OwnModel K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (s.set p f v).par = s.par := par_mk _ _

theorem m_set (s : OwnModel K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (s.set p f v).m = s.m.set p f v := rfl

/-! ## The invariant -/

/-- Every own field of a live object is empty or holds a live object of the field's target kind,
whose back-pointer names the field. -/
def Wf (s : OwnModel K) : Prop :=
  ∀ {k : K} (x : Ptr k) (o : Own k), s.m.alive x = true →
    s.m.ownW x o = 0 ∨
    (s.m.alive (⟨s.m.ownW x o⟩ : Ptr (target o)) = true ∧
      s.par.read (gslot (target o) (s.m.ownW x o)) =
        Model.off (Model.gr x) (oindex o) + 1)

/-! ## Lemmas about words -/

/-- Two own words of live objects at the same index belong to the same object and the same
field. -/
theorem same_own {m : Model K} {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k} {o' : Own k'}
    (hx : m.alive x = true) (hy : m.alive y = true)
    (h : Model.off (Model.gr x) (oindex o) = Model.off (Model.gr y) (oindex o')) :
    x.raw = y.raw ∧ kindIdx (target o) = kindIdx (target o') := by
  obtain ⟨hs, hj⟩ := Model.off_inj (oindex_lt' o) (oindex_lt' o') h
  obtain ⟨hk, hr⟩ := Model.alive_unique (kindIdx_lt k) (kindIdx_lt k') hx hy hs
  refine ⟨(Model.gr_inj hr).2, ?_⟩
  have := kindIdx_inj hk
  subst this
  rw [oindex_inj hj]

/-- A data word and an own word of live objects are different words. -/
theorem data_ne_own {m : Model K} {k k' : K} {p : Ptr k} {x : Ptr k'} (f : Field k) (o : Own k')
    (i : Fin (codec f).words) (hp : m.alive p = true) (hx : m.alive x = true) :
    Model.off (Model.gr p) (index f + i) ≠ Model.off (Model.gr x) (oindex o) := by
  intro h
  obtain ⟨hs, hj⟩ := Model.off_inj (Model.index_add_lt f i) (oindex_lt' o) h
  obtain ⟨hk, -⟩ := Model.alive_unique (kindIdx_lt k) (kindIdx_lt k') hp hx hs
  have := kindIdx_inj hk
  subst this
  exact oindex_ne f o i i.isLt hj

@[simp] theorem hdr_clearOwns (m : Model K) (r : Nat) {k : K} (os : List (Own k)) :
    (clearOwns m r os).hdr = m.hdr := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih => simp [clearOwns, ih]

@[simp] theorem next_clearOwns (m : Model K) (r : Nat) {k : K} (os : List (Own k)) :
    (clearOwns m r os).next = m.next := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih => simp [clearOwns, ih]

@[simp] theorem aliveRaw_clearOwns (m : Model K) (r : Nat) {k : K} (os : List (Own k)) (kd r' : Nat) :
    (clearOwns m r os).aliveRaw kd r' = m.aliveRaw kd r' := by
  simp [Model.aliveRaw]

@[simp] theorem alive_clearOwns (m : Model K) (r : Nat) {k : K} (os : List (Own k)) {k' : K}
    (p : Ptr k') : (clearOwns m r os).alive p = m.alive p := by
  simp [Model.alive]

theorem read_clearOwns (m : Model K) (r : Nat) {k : K} (os : List (Own k)) (i : Nat) :
    (clearOwns m r os).fld.read i =
      if os.any (fun o => Model.off r (oindex o) == i) then 0 else m.fld.read i := by
  induction os generalizing m with
  | nil => simp [clearOwns]
  | cons o os ih =>
    simp only [clearOwns, ih, Model.fld_setW1, NatMem.read_write, List.any_cons, Bool.or_eq_true,
      beq_iff_eq]
    by_cases h1 : Model.off r (oindex o) = i <;> by_cases h2 : (os.any fun o => Model.off r (oindex o) == i) = true <;> simp_all

theorem read_clearPar_other (m : Model K) (par : NatMem) (r : Nat) {k : K} (os : List (Own k))
    (i : Nat) (h : ∀ o ∈ os, m.fld.read (Model.off r (oindex o)) = 0 ∨
      gslot (target o) (m.fld.read (Model.off r (oindex o))) ≠ i) :
    (clearPar m par r os).read i = par.read i := by
  induction os generalizing par with
  | nil => rfl
  | cons o os ih =>
    simp only [clearPar]
    rw [ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    split
    · rfl
    · rename_i hw
      rw [NatMem.read_write]
      rcases h o List.mem_cons_self with h0 | hs
      · exact absurd h0 hw
      · rw [ite_eq_right hs]

theorem read_clearPar_self (m : Model K) (par : NatMem) (r : Nat) {k : K} (os : List (Own k))
    (o : Own k) (ho : o ∈ os) (hw : m.fld.read (Model.off r (oindex o)) ≠ 0) :
    (clearPar m par r os).read (gslot (target o) (m.fld.read (Model.off r (oindex o)))) = 0 := by
  induction os generalizing par with
  | nil => simp at ho
  | cons o' os ih =>
    simp only [clearPar]
    by_cases hm : o ∈ os
    · exact ih _ hm
    · have : o' = o := by
        rcases List.mem_cons.mp ho with e | e
        · exact e.symm
        · exact absurd e hm
      subst this
      -- Later fields may clear the same slot again; either way it reads `0`.
      generalize hpar : (if m.fld.read (Model.off r (oindex o')) = 0 then par
        else par.write (gslot (target o') (m.fld.read (Model.off r (oindex o')))) 0) = par'
      have h0 : par'.read (gslot (target o') (m.fld.read (Model.off r (oindex o')))) = 0 := by
        rw [← hpar, ite_eq_right hw, NatMem.read_write, ite_eq_left rfl]
      clear hpar ho hm ih
      induction os generalizing par' with
      | nil => exact h0
      | cons o'' os ih2 =>
        simp only [clearPar]
        apply ih2
        split
        · exact h0
        · rw [NatMem.read_write]
          split
          · rfl
          · exact h0

/-! ## Every operation keeps `Wf` -/

theorem wf_empty : (empty : OwnModel K).Wf := by
  intro k x o hx
  simp [empty, Model.alive, Model.aliveRaw, Model.empty] at hx

theorem wf_set {s : OwnModel K} (hs : s.Wf) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (s.set p f v).Wf := by
  intro k' x o hx
  simp only [m_set, par_set] at hx ⊢
  rw [Model.alive_set] at hx
  have key : (s.m.set p f v).ownW x o = s.m.ownW x o := by
    unfold Model.set; split
    · rename_i hp
      simp only [Model.ownW, Model.fld_setW, NatMem.read_writeN]
      rw [dite_eq_right]
      intro c
      apply data_ne_own f o ⟨Model.off (Model.gr x) (oindex o) -
        Model.off (Model.gr p) (index f), by
          have := index_fit (K := K) f
          have := oindex_lt' o
          unfold Model.off at c ⊢
          omega⟩ hp hx
      simp only
      rw [← Model.off_add]; omega
    · rfl
  rw [key, Model.alive_set]
  exact hs x o hx

theorem wf_put {s : OwnModel K} (hs : s.Wf) {k : K} (n : Ptr k) (o₀ : Own k) (c : Ptr (target o₀)) :
    (s.put n o₀ c).Wf := by
  unfold put
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hn, hcA⟩, hpc⟩, hw0⟩ := hc
    intro k' x o hx
    simp only [Model.alive_setW] at hx
    have hsx := hs x o hx
    simp only [Model.ownW, Model.fld_setW1, NatMem.read_write, Model.alive_setW] at hsx ⊢
    by_cases he : Model.off (Model.gr n) (oindex o₀) = Model.off (Model.gr x) (oindex o)
    · -- The written field.
      rw [ite_eq_left he]
      obtain ⟨-, hk⟩ := same_own hn hx he
      have hkk : target o₀ = target o := kindIdx_inj hk
      refine Or.inr ⟨?_, ?_⟩
      · show Model.alive s.m (⟨c.raw⟩ : Ptr (target o)) = true
        rw [← hkk]
        simpa only [Model.alive, gr_mk, Model.gr] using hcA
      · rw [gslot_eq, gr_mk, ← hkk, ← gr_mk, ite_eq_left rfl, he]
    · rw [ite_eq_right he]
      rcases hsx with h0 | ⟨ha, hpar⟩
      · exact Or.inl h0
      · refine Or.inr ⟨ha, ?_⟩
        rw [ite_eq_right]
        · exact hpar
        · -- `c` had no owner, so no live own field held it.
          intro hsl
          rw [← hsl, hpc] at hpar
          exact absurd hpar (by omega)
  · exact hs

theorem wf_take {s : OwnModel K} (hs : s.Wf) {k : K} (n : Ptr k) (o₀ : Own k) :
    (s.take n o₀).2.Wf := by
  unfold take
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨hn, hw0⟩ := hc
    obtain ⟨hcA, hpc⟩ := (hs n o₀ hn).resolve_left hw0
    intro k' x o hx
    simp only [Model.alive_setW] at hx
    have hsx := hs x o hx
    simp only [Model.ownW, Model.fld_setW1, NatMem.read_write, Model.alive_setW] at hsx hcA hpc ⊢
    by_cases he : Model.off (Model.gr n) (oindex o₀) = Model.off (Model.gr x) (oindex o)
    · rw [ite_eq_left he]; exact Or.inl rfl
    · rw [ite_eq_right he]
      rcases hsx with h0 | ⟨ha, hpar⟩
      · exact Or.inl h0
      · refine Or.inr ⟨ha, ?_⟩
        rw [ite_eq_right]
        · exact hpar
        · -- Two owners of one object would have the same back-pointer.
          intro hsl
          obtain ⟨-, hr⟩ := Model.alive_unique (kindIdx_lt _) (kindIdx_lt _) hcA ha hsl
          rw [gslot_eq] at hpc hpar
          rw [hr] at hpc
          rw [hpar] at hpc
          exact he (by omega)
  · exact hs

theorem wf_free {s : OwnModel K} (hs : s.Wf) {k : K} (p : Ptr k) : (s.free p).Wf := by
  unfold free
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hp, hpp⟩ := hc
    intro k' x o hx
    simp only at hx ⊢
    obtain ⟨hxm, hxne⟩ := Model.alive_of_alive_free s.m p x hx
    -- `x` is not `p`, and is not in `p`'s slot.
    have hxslot : slotOf (Model.gr x) ≠ slotOf (Model.gr p) := by
      intro hsl
      obtain ⟨e1, e2⟩ := Model.alive_unique (kindIdx_lt k') (kindIdx_lt k) hxm hp hsl
      rcases hxne with h | h
      · exact h e1
      · exact h (Model.gr_inj e2).2
    have hsx := hs x o hxm
    simp only [Model.ownW, Model.fld_free] at hsx ⊢
    rcases hsx with h0 | ⟨ha, hpar⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, ?_⟩
      · -- The held object is not `p`: `p` had no owner.
        have hne : kindIdx (target o) ≠ kindIdx k ∨
            s.m.fld.read (Model.off (Model.gr x) (oindex o)) ≠ p.raw := by
          by_cases e1 : kindIdx (target o) = kindIdx k
          · refine Or.inr fun e2 => ?_
            rw [e2] at hpar
            rw [gslot_eq, gr_mk] at hpar
            rw [show graw (cls (target o)) p.raw = Model.gr p from by
              rw [Model.gr]
              have : cls (target o) = cls k := by
                have hk : target o = k := kindIdx_inj e1
                rw [hk]
              rw [this]] at hpar
            rw [hpar] at hpp
            exact absurd hpp (by omega)
          · exact Or.inl e1
        have hfo := s.m.alive_free_other p
          (⟨s.m.fld.read (Model.off (Model.gr x) (oindex o))⟩ : Ptr (target o)) hne
        rw [hfo]; exact ha
      · rw [read_clearPar_other]
        · exact hpar
        · intro o' _
          by_cases hw : s.m.fld.read (Model.off (Model.gr p) (oindex o')) = 0
          · exact Or.inl hw
          · refine Or.inr fun hsl => ?_
            have hpo := (hs p o' hp).resolve_left hw
            simp only [Model.ownW] at hpo
            obtain ⟨hdA, hdpar⟩ := hpo
            obtain ⟨-, hr⟩ := Model.alive_unique (kindIdx_lt _) (kindIdx_lt _) hdA ha hsl
            rw [gslot_eq] at hdpar hpar
            rw [hr, hpar] at hdpar
            obtain ⟨hsl', -⟩ := Model.off_inj (r := Model.gr x) (r' := Model.gr p)
              (oindex_lt' o) (oindex_lt' o') (by omega)
            exact hxslot hsl'
  · exact hs

theorem wf_alloc {s : OwnModel K} (hs : s.Wf) (k : K) (init : (f : Field k) → Ty f) :
    (s.alloc k init).2.Wf := by
  intro k' x o hx
  simp only [alloc, alive_clearOwns] at hx ⊢
  have hnewA := (s.m.alloc_fresh k init).1
  by_cases hnew : kindIdx k' = kindIdx k ∧ x.raw = (s.m.alloc k init).1.raw
  · -- The new object: its own fields were just emptied.
    obtain ⟨e1, e2⟩ := hnew
    have := kindIdx_inj e1
    subst this
    refine Or.inl ?_
    simp only [Model.ownW, read_clearOwns]
    rw [ite_eq_left]
    rw [List.any_eq_true]
    exact ⟨o, mem_owns o, by
      have hgx : Model.gr (s.m.alloc k' init).1 = Model.gr x := by
        unfold Model.gr; rw [e2]
      rw [hgx]; simp⟩
  · -- An old object: nothing of it changed.
    have hxm : s.m.alive x = true := by
      have hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ (s.m.alloc k init).1.raw := by
        by_cases e1 : kindIdx k' = kindIdx k
        · exact Or.inr fun e2 => hnew ⟨e1, e2⟩
        · exact Or.inl e1
      rw [← s.m.alive_alloc_other k init x hne]; exact hx
    have hxslot : slotOf (Model.gr x) ≠ slotOf (Model.gr (s.m.alloc k init).1) := by
      rw [Model.gr_alloc]; exact Model.slot_ne_claim s.m k x hxm
    have hword : (clearOwns (s.m.alloc k init).2 (Model.gr (s.m.alloc k init).1) (owns k)).ownW x o
        = s.m.ownW x o := by
      simp only [Model.ownW, read_clearOwns]
      rw [ite_eq_right]
      · exact Model.alloc_fld_other s.m k init x hxm (oindex_lt' o)
      · simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
        intro o' _ e
        exact hxslot (Model.off_inj (oindex_lt' o') (oindex_lt' o) e).1.symm
    rw [hword]
    rcases hs x o hxm with h0 | ⟨ha, hpar⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, ?_⟩
      · exact Model.alloc_alive_old s.m k init (⟨s.m.ownW x o⟩ : Ptr (target o)) ha
      · rw [NatMem.read_write, ite_eq_right]
        · exact hpar
        · intro hsl
          rw [gslot_eq, Model.gr_alloc] at hsl
          exact Model.slot_ne_claim s.m k (⟨s.m.ownW x o⟩ : Ptr (target o)) ha hsl.symm

theorem wf_allocInto {s : OwnModel K} (hs : s.Wf) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : (s.allocInto n o init).2.Wf :=
  wf_put (wf_alloc hs _ init) n o _

theorem wf_freeOpt {s : OwnModel K} (hs : s.Wf) {k : K} (q : Ptr? k) : (s.freeOpt q).Wf := by
  unfold freeOpt
  split
  · exact wf_free hs _
  · exact hs

theorem wf_freeAt {s : OwnModel K} (hs : s.Wf) {k : K} (n : Ptr k) (o : Own k) :
    (s.freeAt n o).Wf := wf_freeOpt (wf_take hs n o) _

/-! ## Liveness

Every operation but `free` and `alloc` leaves liveness alone; `alloc` only adds to it. This is
what lets a pointer known to be alive be carried across an operation.
-/

@[simp] theorem alive_set (s : OwnModel K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (x : Ptr k') : (s.set p f v).alive x = s.alive x := Model.alive_set s.m p f v x

@[simp] theorem alive_put (s : OwnModel K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (x : Ptr k') : (s.put n o c).alive x = s.alive x := by
  unfold put alive; split <;> simp

@[simp] theorem alive_take (s : OwnModel K) {k k' : K} (n : Ptr k) (o : Own k) (x : Ptr k') :
    (s.take n o).2.alive x = s.alive x := by
  unfold take alive; split <;> simp

theorem alive_alloc (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (x : Ptr k')
    (hx : s.alive x = true) : (s.alloc k init).2.alive x = true := by
  simp only [alloc, alive, alive_clearOwns]
  exact Model.alloc_alive_old s.m k init x hx

theorem alive_free (s : OwnModel K) {k k' : K} (p : Ptr k) (x : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) : (s.free p).alive x = s.alive x := by
  unfold free alive; split
  · exact s.m.alive_free_other p x hne
  · rfl

theorem alive_freeOpt (s : OwnModel K) {k k' : K} (q : Ptr? k) (x : Ptr k')
    (hne : ∀ c : Ptr k, q.toOption = some c → kindIdx k' ≠ kindIdx k ∨ x.raw ≠ c.raw) :
    (s.freeOpt q).alive x = s.alive x := by
  unfold freeOpt
  split
  · rename_i c he; exact s.alive_free c x (hne c he)
  · rfl

/-! ## Reading an own field

`child` of a live object is live: that is what `Wf` says, and it is why a pointer read out of an
own field needs no liveness check.
-/

theorem alive_child {s : OwnModel K} (hs : s.Wf) {k : K} (x : Ptr k) (o : Own k)
    (hx : s.alive x = true) {c : Ptr (target o)} (hc : (s.child x o).toOption = some c) :
    s.alive c = true := by
  simp only [child, alive] at hx hc ⊢
  rw [ite_eq_left hx] at hc
  rcases hs x o hx with h0 | ⟨ha, -⟩
  · rw [h0] at hc; simp [Ptr?.toOption] at hc
  · have : c.raw = s.m.ownW x o := by
      unfold Ptr?.toOption at hc
      split at hc
      · simp at hc
      · rw [Option.some_inj] at hc; exact congrArg Ptr.raw hc.symm
    rw [show c = (⟨s.m.ownW x o⟩ : Ptr (target o)) from by
      cases c; simp only [Ptr.mk.injEq]; exact this]
    exact ha

theorem childA_eq_child (s : OwnModel K) {k : K} (x : Ptr k) (o : Own k) (h : s.alive x) :
    (⟨s.m.ownW x o⟩ : Ptr? (target o)) = s.child x o := by
  simp only [child, alive] at h ⊢; rw [ite_eq_left h]

/-! ## What the ownership operations do -/

/-- `put` into an empty own field of a live object, with an unowned live object, is read back by
`child`. -/
theorem child_put (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : s.alive n) (hc : s.alive c) (hco : s.owned c = false) (he : s.m.ownW n o = 0) :
    (s.put n o c).child n o = Ptr?.of c := by
  have hpc : s.par.read (slotOf (Model.gr c)) = 0 := by
    simpa [owned] using hco
  simp only [put, alive] at hn hc ⊢
  rw [ite_eq_left (by simp [hn, hc, hpc, he])]
  simp only [child, Model.alive_setW, ite_eq_left hn, Model.ownW, Model.fld_setW1,
    NatMem.read_write, Ptr?.of]
  simp

/-- `take` empties the field. -/
theorem ownW_take (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) (hn : s.alive n) :
    (s.take n o).2.m.ownW n o = 0 := by
  simp only [alive] at hn
  unfold take
  split
  · simp only [Model.ownW, Model.fld_setW1, NatMem.read_write]; simp
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, hn, true_implies,
      Decidable.not_not] at h
    exact h

/-- `take` returns what the field held. -/
theorem take_fst (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) (hn : s.alive n)
    (hw : s.m.ownW n o ≠ 0) : (s.take n o).1 = ⟨s.m.ownW n o⟩ := by
  simp only [take, alive] at hn ⊢
  rw [ite_eq_left (by simp [hn, hw])]

/-- The object `take` returns has no owner, so `free` accepts it. -/
theorem owned_take (s : OwnModel K) {k : K} (n : Ptr k) (o : Own k) (hn : s.alive n)
    (hw : s.m.ownW n o ≠ 0) :
    (s.take n o).2.owned (⟨s.m.ownW n o⟩ : Ptr (target o)) = false := by
  simp only [alive] at hn
  unfold take
  rw [ite_eq_left (by simp [hn, hw])]
  show (NatMem.read _ _ != 0) = false
  rw [NatMem.read_write, gslot_eq, ite_eq_left rfl]
  rfl

/-- `free` of an unowned live object makes it dead. -/
theorem free_dead (s : OwnModel K) {k : K} (p : Ptr k) (hp : s.alive p) (ho : s.owned p = false) :
    (s.free p).alive p = false := by
  have hpp : s.par.read (slotOf (Model.gr p)) = 0 := by simpa [owned] using ho
  simp only [free, alive] at hp ⊢
  rw [ite_eq_left (by simp [hp, hpp])]
  exact (s.m.free_dead p).1

/-- `free` of an owned object changes nothing. -/
theorem free_owned (s : OwnModel K) {k : K} (p : Ptr k) (ho : s.owned p = true) :
    s.free p = s := by
  have : ¬ (s.par.read (slotOf (Model.gr p)) = 0) := by simpa [owned] using ho
  unfold free
  rw [ite_eq_right (by simp [this])]

/-- A new object is alive, has no owner, has the given data fields and empty own fields. -/
theorem alloc_fresh (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) :
    (s.alloc k init).2.alive (s.alloc k init).1 ∧
    (s.alloc k init).2.owned (s.alloc k init).1 = false ∧
    (∀ o : Own k, (s.alloc k init).2.m.ownW (s.alloc k init).1 o = 0) := by
  obtain ⟨hnew, -, -, -⟩ := s.m.alloc_fresh k init
  refine ⟨by simpa [alloc, alive] using hnew, ?_, ?_⟩
  · simp only [alloc, owned, NatMem.read_write]
    simp
  · intro o
    simp only [alloc, Model.ownW, read_clearOwns]
    rw [ite_eq_left (by rw [List.any_eq_true]; exact ⟨o, mem_owns o, by simp⟩)]

/-! ## Frame laws

What an operation does *not* change. `alloc` gives the new object the fields it was given, and
leaves every other object's data fields alone; `put` and `take` write one own word, so they leave
every data field alone.
-/

/-- `alloc` gives the new object the fields it was given: clearing the own fields does not touch a
data word, because no own word is a data word. -/
theorem get_alloc_self (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) (f : Field k) :
    (s.alloc k init).2.get (s.alloc k init).1 f = init f := by
  obtain ⟨hnew, -, hget, -⟩ := s.m.alloc_fresh k init
  simp only [alloc, get, Model.get, Model.alive, aliveRaw_clearOwns]
  have halive : (s.m.alloc k init).2.aliveRaw (kindIdx k) (Model.gr (s.m.alloc k init).1) = true := by
    simpa [Model.alive] using hnew
  rw [ite_eq_left halive]
  have hword : ∀ i : Fin (codec f).words,
      (clearOwns (s.m.alloc k init).2 (Model.gr (s.m.alloc k init).1) (owns k)).fld.read
        (Model.off (Model.gr (s.m.alloc k init).1) (index f + i)) =
      (s.m.alloc k init).2.fld.read (Model.off (Model.gr (s.m.alloc k init).1) (index f + i)) := by
    intro i
    rw [read_clearOwns]
    rw [ite_eq_right]
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
    intro o _ e
    obtain ⟨-, hj⟩ := Model.off_inj (oindex_lt' o) (Model.index_add_lt f i) e
    exact oindex_ne f o i i.isLt hj.symm
  have hread : (clearOwns (s.m.alloc k init).2 (Model.gr (s.m.alloc k init).1) (owns k)).readF
      (Model.gr (s.m.alloc k init).1) f = (s.m.alloc k init).2.readF
      (Model.gr (s.m.alloc k init).1) f := by
    funext i; exact hword i
  rw [hread]
  have hg := hget f
  simp only [Model.get, Model.alive, halive, ite_true] at hg
  exact hg

/-- `put` writes one own word, so every data field reads as before. -/
theorem get_put (s : OwnModel K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (g : Field k') (hq : s.alive q) : (s.put n o c).get q g = s.get q g := by
  unfold put
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Model.get_setW1_other s.m _ _ q g fun i => data_ne_own g o i hq hc.1.1.1
  · rfl

/-- `take` writes one own word, so every data field reads as before. -/
theorem get_take (s : OwnModel K) {k k' : K} (n : Ptr k) (o : Own k)
    (q : Ptr k') (g : Field k') (hq : s.alive q) : (s.take n o).2.get q g = s.get q g := by
  unfold take
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact Model.get_setW1_other s.m _ _ q g fun i => data_ne_own g o i hq hc.1
  · rfl

/-! ### Own words and owner words

The frame of the own side: which own field holds what, and which object has an owner, changes only
where the operation says it does.
-/

/-- A data write touches no own word. -/
@[simp] theorem child_set (s : OwnModel K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (x : Ptr k') (o : Own k') (hp : s.alive p) :
    (s.set p f v).child x o = s.child x o := by
  simp only [child, m_set, Model.alive_set]
  cases hax : s.m.alive x
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, Model.ownW, Model.set]
    split
    · simp only [Model.fld_setW]
      rw [NatMem.read_writeN, dite_eq_right]
      intro c
      exact data_ne_own f o ⟨Model.off (Model.gr x) (oindex o) -
        Model.off (Model.gr p) (index f), by
          have := index_fit (K := K) f
          have := oindex_lt' o
          unfold Model.off at c ⊢
          omega⟩ hp hax (by simp only; rw [← Model.off_add]; omega)
    · rfl

/-- A data write touches no owner word. -/
@[simp] theorem owned_set (s : OwnModel K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (s.set p f v).owned q = s.owned q := by
  simp only [owned, par_set]

/-- `put` fills one own field; every other own field of a live object reads as before. -/
theorem child_put_other (s : OwnModel K) {k k' : K} (n : Ptr k) (o₀ : Own k)
    (c : Ptr (target o₀)) (x : Ptr k') (o : Own k')
    (hne : Model.off (Model.gr x) (oindex o) ≠ Model.off (Model.gr n) (oindex o₀)) :
    (s.put n o₀ c).child x o = s.child x o := by
  unfold put
  split
  · simp only [child, Model.alive_setW]
    cases hax : s.m.alive x
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Model.ownW, Model.fld_setW1]
      rw [NatMem.read_write, ite_eq_right (fun e => hne e.symm)]
  · rfl

/-- `put` gives one object an owner; every other object's owner word reads as before. -/
theorem owned_put_other (s : OwnModel K) {k k' : K} (n : Ptr k) (o₀ : Own k)
    (c : Ptr (target o₀)) (q : Ptr k') (hne : slotOf (Model.gr q) ≠ slotOf (Model.gr c)) :
    (s.put n o₀ c).owned q = s.owned q := by
  unfold put
  split
  · simp only [owned]
    rw [NatMem.read_write, ite_eq_right (fun e => hne e.symm)]
  · rfl

/-- `take` empties one own field; every other own field of a live object reads as before. -/
theorem child_take_other (s : OwnModel K) {k k' : K} (n : Ptr k) (o₀ : Own k)
    (x : Ptr k') (o : Own k')
    (hne : Model.off (Model.gr x) (oindex o) ≠ Model.off (Model.gr n) (oindex o₀)) :
    (s.take n o₀).2.child x o = s.child x o := by
  unfold take
  split
  · simp only [child, Model.alive_setW]
    cases hax : s.m.alive x
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Model.ownW, Model.fld_setW1]
      rw [NatMem.read_write, ite_eq_right (fun e => hne e.symm)]
  · rfl

/-- `take` clears one object's owner word; every other object's reads as before. -/
theorem owned_take_other (s : OwnModel K) {k k' : K} (n : Ptr k) (o₀ : Own k) (q : Ptr k')
    (hne : slotOf (Model.gr q) ≠ gslot (target o₀) (s.m.ownW n o₀)) :
    (s.take n o₀).2.owned q = s.owned q := by
  unfold take
  split
  · simp only [owned]
    rw [NatMem.read_write, ite_eq_right (fun e => hne e.symm)]
  · rfl

/-- `alloc` writes only the new object's own words and owner word; a live object's read as
before. -/
theorem child_alloc_other (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (x : Ptr k') (o : Own k') (hx : s.alive x) :
    (s.alloc k init).2.child x o = s.child x o := by
  have hxslot : slotOf (Model.gr x) ≠ slotOf (Model.gr (s.m.alloc k init).1) := by
    rw [Model.gr_alloc]; exact Model.slot_ne_claim s.m k x hx
  simp only [alloc, child, alive_clearOwns]
  cases hax : (s.m.alloc k init).2.alive x
  · rw [Model.alloc_alive_old s.m k init x hx] at hax; exact absurd hax (by simp)
  · simp only [ite_true]
    have halive : s.m.alive x = true := hx
    rw [halive] at *
    simp only [ite_true, Model.ownW, read_clearOwns]
    rw [ite_eq_right]
    · exact congrArg _ (Model.alloc_fld_other s.m k init x hx (oindex_lt' o))
    · simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
      intro o' _ e
      exact hxslot (Model.off_inj (oindex_lt' o') (oindex_lt' o) e).1.symm

theorem owned_alloc_other (s : OwnModel K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (hne : slotOf (Model.gr q) ≠ slotOf (Model.gr (s.alloc k init).1)) :
    (s.alloc k init).2.owned q = s.owned q := by
  simp only [alloc, owned] at hne ⊢
  rw [NatMem.read_write, ite_eq_right (fun e => hne e.symm)]

/-- `free` clears the owner words of what the freed object held, and nothing else: an object whose
owner is not the freed one keeps it. -/
theorem owned_free_other (s : OwnModel K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (h : ∀ o : Own k, s.m.fld.read (Model.off (Model.gr p) (oindex o)) = 0 ∨
      gslot (target o) (s.m.fld.read (Model.off (Model.gr p) (oindex o))) ≠ slotOf (Model.gr q)) :
    (s.free p).owned q = s.owned q := by
  unfold free
  split
  · simp only [owned]
    exact congrArg (· != 0) (read_clearPar_other s.m s.par (Model.gr p) (owns k) _
      fun o _ => h o)
  · rfl

/-! ## Freed pointers stay dead

`Model.Freed` survives every ownership operation, so a pointer that has been freed reads as dead
however many operations later, exactly as in the plain slot map.
-/

def Freed (s : OwnModel K) {k : K} (p : Ptr k) : Prop := s.m.Freed (Model.gr p)

theorem not_alive_of_freed (s : OwnModel K) {k : K} (p : Ptr k) (h : s.Freed p) :
    s.alive p = false := s.m.not_alive_of_freed p h

theorem freed_free_self (s : OwnModel K) {k : K} (p : Ptr k) (hp : s.alive p)
    (ho : s.owned p = false) : (s.free p).Freed p := by
  have hpp : s.par.read (slotOf (Model.gr p)) = 0 := by simpa [owned] using ho
  simp only [free, alive, Freed] at hp ⊢
  rw [ite_eq_left (by simp [hp, hpp])]
  exact s.m.freed_free_self p hp

theorem freed_set (s : OwnModel K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : s.Freed p) : (s.set q f v).Freed p := s.m.freed_set q f v h

theorem freed_put (s : OwnModel K) {k k' : K} (p : Ptr k) (n : Ptr k') (o : Own k')
    (c : Ptr (target o)) (h : s.Freed p) : (s.put n o c).Freed p := by
  unfold put Freed; split
  · exact s.m.freed_setW1 _ _ h
  · exact h

theorem freed_take (s : OwnModel K) {k k' : K} (p : Ptr k) (n : Ptr k') (o : Own k')
    (h : s.Freed p) : (s.take n o).2.Freed p := by
  unfold take Freed; split
  · exact s.m.freed_setW1 _ _ h
  · exact h

theorem freed_free (s : OwnModel K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : s.Freed p) :
    (s.free q).Freed p := by
  unfold free Freed; split
  · exact s.m.freed_free q h
  · exact h

theorem freed_alloc (s : OwnModel K) {k : K} (p : Ptr k) (k' : K)
    (init : (f : Field k') → Ty f) (h : s.Freed p) : (s.alloc k' init).2.Freed p := by
  simp only [alloc, Freed, Model.Freed, hdr_clearOwns, next_clearOwns]
  exact s.m.freed_alloc k' init h

end OwnModel

end FlatStore

import Bytestore.MemPrim.Spec
import Bytestore.SlotMap.OwnModel

/-!
# Ownership, written once

An owning slot map: the slot map of `Store.lean`, and one back-pointer memory per size class. A
back-pointer says which own field holds the object, or `0` when nothing holds it, and it is what
makes `free` refuse to free an object another one owns.

The operations are written once, in `Nat` arithmetic on `Mem`, and the laws of `Spec.lean` for them
are proved about these definitions.

## What a back-pointer holds

The code of the owning field: its address inside its class's field memory, times `32`, plus the
class. The class has to be in there. Without it two owners in different classes whose fields sit at
the same address inside their own tables would have the same code, and then `take` could not be
shown to leave every other owner's invariant standing — the step needs "the child's back-pointer
names this field, so no other field holds it". The two-level version stores the field's model
address, which carries the class because a model slot is `slot * 32 + class`; its byte
implementation stores the address inside the class's array, which does not, and nothing reads it
there, so nothing ever noticed.
-/

namespace Bytestore
namespace MemPrim
open Schema OwnSchema
open Mem (Res)

variable {K : Type} [OwnSchema K]

/-- A slot map with ownership: the slot map, and one back-pointer memory per class. One memory per
class rather than one for the whole store, so that a write reaches it as a borrowed projection. -/
structure OwnStore (K : Type) [OwnSchema K] where
  s : Store K
  pars : Array Mem

namespace OwnStore

/-- An owning slot map with no objects. -/
def empty : OwnStore K := ⟨Store.empty, Array.replicate numCls Mem.empty⟩

instance : Inhabited (OwnStore K) := ⟨empty⟩

@[inline] def par (u : OwnStore K) (c : Nat) : Mem := u.pars[c]!

/-- Replace the back-pointer memory of class `c`. -/
@[inline] def modifyPar (u : OwnStore K) (c : Nat) (g : Mem → Mem) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s, pars.modify c g⟩

/-! ## Reading -/

/-- The address of the own field `o` of `x` inside its class's field memory. -/
@[inline] def oaddr {k : K} (x : Ptr k) (o : Own k) : Nat :=
  slotBase (slotWidth k) x.raw + oindex o

/-- What a back-pointer holds for the own field `o` of `x`: the field's address and its class. -/
@[inline] def ownerCode {k : K} (x : Ptr k) (o : Own k) : Nat := oaddr x o * 32 + cls k

/-- The word in the own field `o` of `x`: the raw pointer of what it holds, `0` when empty. -/
@[inline] def ownW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) : Nat :=
  (u.s.tab (cls k)).fld.read (oaddr x o)

/-- The back-pointer of `p`. -/
@[inline] def parW (u : OwnStore K) {k : K} (p : Ptr k) : Nat :=
  (u.par (cls k)).read (slotOf p.raw)

/-- Whether some own field holds `p`. `free` does nothing to an owned object. -/
@[inline] def owned (u : OwnStore K) {k : K} (p : Ptr k) : Bool := u.parW p != 0

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) : PtrN (target o) :=
  if u.s.alive x then ⟨u.ownW x o⟩ else .nil

/-- `child` for a pointer known to be alive: it does not test liveness. -/
@[inline] def childA (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (_h : u.s.alive x) :
    PtrN (target o) := ⟨u.ownW x o⟩

/-! ## Writing an own word

An own field is a word of its object's slot, so a write to it goes into the same reserved block a
data field's does.
-/

/-- An own field's word is inside its slot. -/
theorem fit_of_oindex {base w : Nat} {k : K} (o : Own k) (hw : slotWidth k ≤ w) :
    base + oindex o < base + w := by
  have := oindex_lt o
  omega

/-- Write `v` into the own field `o` of `x`. -/
@[inline] def setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    ⟨s.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, ((Res.reserve fld (slotEnd (slotWidth k) x.raw)).writeIn
          (slotBase (slotWidth k) x.raw + oindex o)
          (fit_of_oindex o (Nat.le_refl _)) v).release, next, head⟩,
      pars⟩

/-- Empty the own fields `os` of the slot that starts at `base`, inside one reserved block. -/
@[specialize] def clearOwnsIn {n : Nat} (r : Res n) (base w : Nat) {k : K}
    (hw : slotWidth k ≤ w) (hn : base + w ≤ n) : List (Own k) → Res n
  | [] => r
  | o :: os =>
    clearOwnsIn (r.writeIn (base + oindex o)
      (Nat.lt_of_lt_of_le (fit_of_oindex o hw) hn) 0) base w hw hn os

/-- Empty every own field of the object `x`. -/
@[inline] def clearOwns (u : OwnStore K) {k : K} (x : Ptr k) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    ⟨s.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, (clearOwnsIn (Res.reserve fld (slotEnd (slotWidth k) x.raw))
          (slotBase (slotWidth k) x.raw) (slotWidth k) (Nat.le_refl _) (Nat.le_refl _)
          (owns k)).release, next, head⟩,
      pars⟩

/-- Set the back-pointer of the object whose raw pointer is `w`, of kind `k'`. -/
@[inline] def setPar (u : OwnStore K) (k' : K) (w v : Nat) : OwnStore K :=
  u.modifyPar (cls k') fun m => m.write (slotOf w) v

/-! ## The operations -/

/-- A new object with the given data fields, empty own fields and no owner. -/
@[inline] def alloc (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.alloc k init with
    | (p, s') => (p, (OwnStore.clearOwns ⟨s', pars⟩ p).setPar k p.raw 0)

/-- Put `c` in the own field `o` of `n`. Does nothing unless `n` and `c` are alive, `c` has no
owner and the field is empty. -/
@[inline] def put (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnStore K :=
  if u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0 then
    (u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCode n o + 1)
  else u

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
@[inline] def take (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnStore K :=
  if u.s.alive n && u.ownW n o != 0 then
    let w := u.ownW n o
    (⟨w⟩, (u.setOwnW n o 0).setPar (target o) w 0)
  else (.nil, u)

/-- Clear the back-pointers of what the own fields `os` of `x` hold. -/
@[specialize] def clearPars (u : OwnStore K) {k : K} (x : Ptr k) : List (Own k) → OwnStore K
  | [] => u
  | o :: os =>
    let w := u.ownW x o
    clearPars (if w == 0 then u else u.setPar (target o) w 0) x os

/-- Free the slot of `p`, leaving the back-pointers alone. -/
@[inline] def freeSlot (u : OwnStore K) {k : K} (p : Ptr k) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.free p, pars⟩

/-- Free `p`, unless it is dead or owned. What its own fields held stays alive and loses its
owner. -/
@[inline] def free (u : OwnStore K) {k : K} (p : Ptr k) : OwnStore K :=
  if u.s.alive p && u.parW p == 0 then (clearPars u p (owns k)).freeSlot p else u

/-- Free the object `q` names, if any. -/
@[inline] def freeOpt (u : OwnStore K) {k : K} (q : PtrN k) : OwnStore K :=
  match q.toOption with
  | some c => u.free c
  | none => u

/-- Take the object out of own field `o` of `n` and free it. -/
@[inline] def freeAt (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) : OwnStore K :=
  match u.take n o with
  | (q, u') => u'.freeOpt q

/-- Allocate an object and put it in own field `o` of `n`. -/
@[inline] def allocInto (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnStore K :=
  match u.alloc (target o) init with
  | (c, u') => (c, u'.put n o c)

/-! The slot map's own operations, on the owning store. -/

@[inline] def alive (u : OwnStore K) {k : K} (p : Ptr k) : Bool := u.s.alive p

@[inline] def get (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.s.get p f

@[inline] def getA (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) : Ty f :=
  u.s.getA p f h

@[inline] def set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.set p f v, pars⟩

/-! ## What an owning store keeps true -/

/-- Every own field of a live object is empty, or holds a live object of the field's target kind
whose back-pointer names the field. -/
structure OWf (u : OwnStore K) : Prop where
  store : Wf u.s
  size : u.pars.size = numCls
  own : ∀ {k : K} (x : Ptr k) (o : Own k), u.s.alive x = true →
    u.ownW x o = 0 ∨
      (u.s.alive (⟨u.ownW x o⟩ : Ptr (target o)) = true ∧
        u.parW (⟨u.ownW x o⟩ : Ptr (target o)) = ownerCode x o + 1)

/-! ### One code, one field

The argument every frame step rests on: two live objects whose own fields have the same code are
the same object, and the fields are the same field.
-/

theorem cls_of_ownerCode {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k} {o' : Own k'}
    (h : ownerCode x o = ownerCode y o') : cls k = cls k' ∧ oaddr x o = oaddr y o' := by
  have h1 := cls_lt k
  have h2 := cls_lt k'
  unfold ownerCode at h
  omega

theorem owner_unique {u : OwnStore K} {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k}
    {o' : Own k'} (hx : u.s.alive x = true) (hy : u.s.alive y = true)
    (h : ownerCode x o = ownerCode y o') :
    kindIdx k = kindIdx k' ∧ x.raw = y.raw ∧ oindex o = oindex o' := by
  obtain ⟨hc, ha⟩ := cls_of_ownerCode h
  have hw : slotWidth k' = slotWidth k := slotWidth_cls hc.symm
  have ho := oindex_lt o
  have ho' := oindex_lt o'
  -- One class, one window: the slots and the field indices meet.
  have ha' : slotOf x.raw * slotWidth k + oindex o = slotOf y.raw * slotWidth k + oindex o' := by
    unfold oaddr slotBase at ha
    rw [hw] at ha
    exact ha
  obtain ⟨hs, hb1, hb2⟩ :=
    slot_eq_of_mem (w := slotWidth k) (s := slotOf x.raw) (a := oindex o)
      (s' := slotOf y.raw) (b := oindex o') (n := 1) (by omega) (by omega)
      (by omega) (by omega)
  obtain ⟨hk, hraw⟩ :=
    eq_of_alive_same_slot (p := x) (q := y) hc.symm hx hy hs.symm
  exact ⟨hk, hraw, by omega⟩

/-- Two own fields of live objects are the same field when their codes agree. -/
theorem own_eq_of_code {u : OwnStore K} {k : K} {x y : Ptr k} {o o' : Own k}
    (hx : u.s.alive x = true) (hy : u.s.alive y = true) (h : ownerCode x o = ownerCode y o') :
    x.raw = y.raw ∧ o = o' := by
  obtain ⟨-, hraw, hidx⟩ := owner_unique hx hy h
  exact ⟨hraw, oindex_inj hidx⟩

/-! ### What each write touches

`setOwnW` writes one word of one class's field memory and nothing else; `setPar` writes one word
of one class's back-pointer memory and nothing else. Everything below is a frame step on one of
the two.
-/

theorem fld_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat)
    (hsize : cls k < u.s.tabs.size) :
    ((u.setOwnW x o v).s.tab (cls k)).fld = (u.s.tab (cls k)).fld.write (oaddr x o) v := by
  cases u with
  | mk s pars =>
    show ((s.modifyTab (cls k) _).tab (cls k)).fld = _
    rw [tab_modifyTab_self s (cls k) hsize _]
    cases s.tab (cls k)
    rfl

theorem tab_setOwnW_other (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) (c : Nat)
    (hc : c ≠ cls k) : (u.setOwnW x o v).s.tab c = u.s.tab c := by
  cases u with
  | mk s pars =>
    show (s.modifyTab (cls k) _).tab c = _
    exact tab_modifyTab_other s (cls k) c (fun e => hc e.symm) _

theorem hdr_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) (c : Nat)
    (hsize : cls k < u.s.tabs.size) :
    ((u.setOwnW x o v).s.tab c).hdr = (u.s.tab c).hdr := by
  cases u with
  | mk s pars =>
    show ((s.modifyTab (cls k) _).tab c).hdr = _
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self s (cls k) hsize _]
    · rw [tab_modifyTab_other s (cls k) c (fun e => hc e.symm) _]

@[simp] theorem pars_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).pars = u.pars := by cases u; rfl

@[simp] theorem size_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).s.tabs.size = u.s.tabs.size := by
  cases u with
  | mk s pars => exact size_modifyTab s (cls k) _

@[simp] theorem s_setPar (u : OwnStore K) (k' : K) (w v : Nat) : (u.setPar k' w v).s = u.s := by
  cases u; rfl

@[simp] theorem size_pars_setPar (u : OwnStore K) (k' : K) (w v : Nat) :
    (u.setPar k' w v).pars.size = u.pars.size := by
  cases u with
  | mk s pars => simp [setPar, modifyPar]

theorem par_setPar_self (u : OwnStore K) (k' : K) (w v : Nat)
    (hsize : cls k' < u.pars.size) :
    (u.setPar k' w v).par (cls k') = (u.par (cls k')).write (slotOf w) v := by
  cases u with
  | mk s pars =>
    unfold setPar modifyPar par
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_left rfl,
      Array.getElem?_eq_getElem (by simpa using hsize)]
    rfl

theorem par_setPar_other (u : OwnStore K) (k' : K) (w v : Nat) (c : Nat) (hc : c ≠ cls k') :
    (u.setPar k' w v).par c = u.par c := by
  cases u with
  | mk s pars =>
    unfold setPar modifyPar par
    simp only
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right (fun e => hc e.symm)]

/-! ### Reading after a write -/

theorem alive_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (q : Ptr k') (hsize : cls k < u.s.tabs.size) :
    (u.setOwnW x o v).s.alive q = u.s.alive q := by
  unfold Store.alive aliveRaw
  rw [hdr_setOwnW u x o v (cls k') hsize]

@[simp] theorem alive_setPar (u : OwnStore K) {k' : K} (k'' : K) (w v : Nat) (q : Ptr k') :
    (u.setPar k'' w v).s.alive q = u.s.alive q := by rw [s_setPar]

@[simp] theorem ownW_setPar (u : OwnStore K) {k : K} (k'' : K) (w v : Nat) (x : Ptr k)
    (o : Own k) : (u.setPar k'' w v).ownW x o = u.ownW x o := by
  unfold ownW
  rw [s_setPar]

@[simp] theorem parW_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (q : Ptr k') : (u.setOwnW x o v).parW q = u.parW q := by
  unfold parW par
  rw [pars_setOwnW]

theorem ownW_setOwnW_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat)
    (hsize : cls k < u.s.tabs.size) : (u.setOwnW x o v).ownW x o = v := by
  unfold ownW
  rw [fld_setOwnW u x o v hsize, Mem.read_write_self]

theorem ownW_setOwnW_other (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (y : Ptr k') (o' : Own k') (hsize : cls k < u.s.tabs.size)
    (hne : cls k' ≠ cls k ∨ oaddr y o' ≠ oaddr x o) :
    (u.setOwnW x o v).ownW y o' = u.ownW y o' := by
  unfold ownW
  by_cases hc : cls k' = cls k
  case neg => rw [tab_setOwnW_other u x o v (cls k') hc]
  case pos =>
    have ha : oaddr y o' ≠ oaddr x o := by
      rcases hne with h | h
      · exact absurd hc h
      · exact h
    rw [hc, fld_setOwnW u x o v hsize, Mem.read_write_of_ne _ _ ha]

theorem parW_setPar_self (u : OwnStore K) (k' : K) (q : Ptr k') (v : Nat)
    (hsize : cls k' < u.pars.size) : (u.setPar k' q.raw v).parW q = v := by
  unfold parW
  rw [par_setPar_self u k' q.raw v hsize, Mem.read_write_self]

theorem parW_setPar_other (u : OwnStore K) (k' k'' : K) (w v : Nat) (q : Ptr k'')
    (hsize : cls k' < u.pars.size)
    (hne : cls k'' ≠ cls k' ∨ slotOf q.raw ≠ slotOf w) :
    (u.setPar k' w v).parW q = u.parW q := by
  unfold parW
  rcases hne with hc | hs
  · rw [par_setPar_other u k' w v (cls k'') hc]
  · by_cases hc : cls k'' = cls k'
    · rw [hc, par_setPar_self u k' w v hsize, Mem.read_write_of_ne _ _ hs]
    · rw [par_setPar_other u k' w v (cls k'') hc]

/-! ### A data write touches no own word and no back-pointer -/

@[simp] theorem s_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).s = u.s.set p f v := by cases u; rfl

@[simp] theorem pars_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).pars = u.pars := by cases u; rfl

@[simp] theorem parW_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).parW q = u.parW q := by
  unfold parW par
  rw [pars_set]

theorem ownW_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (x : Ptr k')
    (o : Own k') (hx : u.s.alive x = true) (hsize : cls k < u.s.tabs.size) :
    (u.set p f v).ownW x o = u.ownW x o := by
  unfold ownW
  by_cases hp : u.s.alive p = true
  case neg =>
    -- A write through a dead pointer changes nothing.
    have hst : u.s.set p f v = u.s := by unfold Store.set; rw [ite_eq_right hp]
    rw [s_set, hst]
  case pos =>
  rw [s_set]
  refine read_fld_set u.s p f v (cls k') (oaddr x o) hsize ?_
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  case pos =>
  refine Or.inr ?_
  intro ⟨h1, h2⟩
  -- One class: either another slot, whose words are other words, or the same slot, where a data
  -- field's words are never an own field's word.
  have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
  have hfit := index_fit (K := K) f
  have ho := oindex_lt o
  have hoa : oaddr x o = slotOf x.raw * slotWidth k + oindex o := by
    unfold oaddr slotBase; rw [hw]
  rw [hoa] at h1 h2
  unfold off slotBase at h1 h2
  obtain ⟨hs, hb1, hb2⟩ :=
    slot_eq_of_mem (w := slotWidth k) (s := slotOf x.raw) (a := oindex o)
      (s' := slotOf p.raw) (b := index f) (n := (codec f).words) (by omega) hfit h1 h2
  -- One slot and both live: one object of one kind, where `oindex_ne` forbids the meeting.
  obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := p) (q := x) hc hp hx hs
  have hkk : k = k' := kindIdx_inj hk
  subst hkk
  exact oindex_ne (K := K) f o (oindex o - index f) (by omega) (by omega)

/-! ### The invariant is kept

Each step is the same shape: the write lands on one word, and every own field other than the one
written is framed by `owner_unique`.
-/

theorem owf_empty : OWf (empty : OwnStore K) := by
  refine ⟨wf_empty, by simp [empty, numCls], fun x o hx => ?_⟩
  rw [show (empty : OwnStore K).s = Store.empty from rfl, alive_empty x] at hx
  exact absurd hx (by simp)

theorem owf_set {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    OWf (u.set p f v) := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  refine ⟨by rw [s_set]; exact wf_set hw.store p f v, by rw [pars_set]; exact hw.size,
    fun x o hx => ?_⟩
  rw [s_set, alive_set _ p f v _ hsize] at hx
  rw [ownW_set u p f v x o hx hsize, parW_set, s_set, alive_set _ p f v _ hsize]
  exact hw.own x o hx

/-! ### `put` and `take`

Both write one own word and one back-pointer. The frame step for every *other* own field is
`owner_unique`: if that field's child were the one whose back-pointer moved, the two codes would
agree and the fields would be the same field.
-/

/-- Two own fields of live objects with the same address in the same class are the same field. -/
theorem code_eq_of_addr {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k}
    {o' : Own k'} (hc : cls k' = cls k) (ha : oaddr y o' = oaddr x o) :
    ownerCode y o' = ownerCode x o := by
  unfold ownerCode
  rw [ha, hc]

theorem put_eq {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} {c : Ptr (target o)}
    (h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0) :
    u.put n o c = (u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCode n o + 1) := by
  unfold put
  rw [ite_eq_left h]

theorem put_eq_self {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} {c : Ptr (target o)}
    (h : ¬ (u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0)) :
    u.put n o c = u := by
  unfold put
  rw [ite_eq_right h]

theorem owf_put {u : OwnStore K} (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) : OWf (u.put n o c) := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have hsizec : cls (target o) < u.pars.size := by rw [hw.size]; exact cls_lt (target o)
  by_cases h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0
  case neg => rw [put_eq_self h]; exact hw
  case pos =>
  obtain ⟨⟨⟨hn, hc⟩, hpc⟩, hno⟩ := by
    simpa [Bool.and_eq_true, beq_iff_eq] using h
  rw [put_eq h]
  -- Nothing about liveness or the tables' shape changed.
  have halive : ∀ {k' : K} (q : Ptr k'),
      ((u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCode n o + 1)).s.alive q =
        u.s.alive q := by
    intro k' q
    rw [alive_setPar, alive_setOwnW u n o c.raw q hsize]
  refine ⟨?_, ?_, fun {k'} x o' hx => ?_⟩
  · -- The slot map is untouched but for one field word, which `Wf` does not speak about.
    rw [s_setPar]
    cases u with
    | mk st pars =>
      refine ⟨by rw [size_setOwnW]; exact hw.store.size, fun cc => ?_⟩
      show TabWf ((OwnStore.setOwnW ⟨st, pars⟩ n o c.raw).s.tab cc)
      by_cases hcc : cc = cls k
      · subst hcc
        rw [show ((OwnStore.setOwnW ⟨st, pars⟩ n o c.raw).s.tab (cls k)) =
            ⟨(st.tab (cls k)).hdr, ((st.tab (cls k)).fld.write (oaddr n o) c.raw),
              (st.tab (cls k)).next, (st.tab (cls k)).freeHead⟩ from ?_]
        · exact tabWf_fld (hw.store.tabs (cls k)) _
        · show (st.modifyTab (cls k) _).tab (cls k) = _
          rw [tab_modifyTab_self st (cls k) hsize _]
          cases st.tab (cls k)
          rfl
      · rw [tab_setOwnW_other ⟨st, pars⟩ n o c.raw cc hcc]
        exact hw.store.tabs cc
  · rw [size_pars_setPar, pars_setOwnW]; exact hw.size
  · rw [halive] at hx
    -- The field that was written, or another one.
    by_cases hsame : cls k' = cls k ∧ oaddr x o' = oaddr n o
    · -- The written field: it holds `c`, which is alive and whose back-pointer names the field.
      obtain ⟨hcl, haddr⟩ := hsame
      have hcode : ownerCode x o' = ownerCode n o := code_eq_of_addr hcl haddr
      obtain ⟨hk, hraw, hidx⟩ := owner_unique hx hn hcode
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hoo : x = n := by
        cases x
        cases n
        simp only [Ptr.mk.injEq]
        exact hraw
      have hoo' : o' = o := oindex_inj hidx
      subst hoo
      subst hoo'
      have hsizec' : cls (target o') < (u.setOwnW x o' c.raw).pars.size := by
        rw [pars_setOwnW]; exact hsizec
      refine Or.inr ⟨?_, ?_⟩
      · rw [ownW_setPar, ownW_setOwnW_self u x o' c.raw hsize, halive]
        exact hc
      · rw [ownW_setPar, ownW_setOwnW_self u x o' c.raw hsize]
        exact parW_setPar_self (u.setOwnW x o' c.raw) (target o') c _ hsizec'
    · -- Another field: its word is untouched, and so is its child's back-pointer.
      have hne : cls k' ≠ cls k ∨ oaddr x o' ≠ oaddr n o := by
        by_cases hcl : cls k' = cls k
        · exact Or.inr (fun e => hsame ⟨hcl, e⟩)
        · exact Or.inl hcl
      rw [ownW_setPar, ownW_setOwnW_other u n o c.raw x o' hsize hne]
      rcases hw.own x o' hx with hz | ⟨hal, hpar⟩
      · exact Or.inl hz
      refine Or.inr ⟨by rw [halive]; exact hal, ?_⟩
      -- The child's back-pointer moved only for `c`, and `c` had none.
      have hsizec' : cls (target o) < (u.setOwnW n o c.raw).pars.size := by
        rw [pars_setOwnW]; exact hsizec
      have hne2 : cls (target o') ≠ cls (target o) ∨
          slotOf (⟨u.ownW x o'⟩ : Ptr (target o')).raw ≠ slotOf c.raw := by
        by_cases hcl : cls (target o') = cls (target o)
        case neg => exact Or.inl hcl
        case pos =>
          refine Or.inr (fun hs => ?_)
          have hsame' : u.parW c = u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
            unfold parW
            rw [hcl, hs]
          rw [hsame', hpar] at hpc
          exact absurd hpc (by omega)
      rw [parW_setPar_other (u.setOwnW n o c.raw) (target o) (target o') c.raw
        (ownerCode n o + 1) _ hsizec' hne2, parW_setOwnW]
      exact hpar

theorem take_eq {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k}
    (h : u.s.alive n && u.ownW n o != 0) :
    u.take n o = (⟨u.ownW n o⟩,
      (u.setOwnW n o 0).setPar (target o) (u.ownW n o) 0) := by
  unfold take
  rw [ite_eq_left h]

theorem take_eq_self {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k}
    (h : ¬ (u.s.alive n && u.ownW n o != 0)) : u.take n o = (.nil, u) := by
  unfold take
  rw [ite_eq_right h]

theorem owf_take {u : OwnStore K} (hw : OWf u) {k : K} (n : Ptr k) (o : Own k) :
    OWf (u.take n o).2 := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have hsizec : cls (target o) < u.pars.size := by rw [hw.size]; exact cls_lt (target o)
  by_cases h : u.s.alive n && u.ownW n o != 0
  case neg => rw [take_eq_self h]; exact hw
  case pos =>
  obtain ⟨hn, hwz⟩ := by simpa [Bool.and_eq_true, bne_iff_ne] using h
  -- What the taken field held is alive, and its back-pointer named the field.
  obtain ⟨hal, hpar⟩ : u.s.alive (⟨u.ownW n o⟩ : Ptr (target o)) = true ∧
      u.parW (⟨u.ownW n o⟩ : Ptr (target o)) = ownerCode n o + 1 := by
    rcases hw.own n o hn with hz | h'
    · exact absurd hz hwz
    · exact h'
  rw [take_eq h]
  simp only
  have halive : ∀ {k' : K} (q : Ptr k'),
      ((u.setOwnW n o 0).setPar (target o) (u.ownW n o) 0).s.alive q = u.s.alive q := by
    intro k' q
    rw [alive_setPar, alive_setOwnW u n o 0 q hsize]
  have hsizec' : cls (target o) < (u.setOwnW n o 0).pars.size := by
    rw [pars_setOwnW]; exact hsizec
  refine ⟨?_, ?_, fun {k'} x o' hx => ?_⟩
  · rw [s_setPar]
    cases u with
    | mk st pars =>
      refine ⟨by rw [size_setOwnW]; exact hw.store.size, fun cc => ?_⟩
      show TabWf ((OwnStore.setOwnW ⟨st, pars⟩ n o 0).s.tab cc)
      by_cases hcc : cc = cls k
      · subst hcc
        rw [show ((OwnStore.setOwnW ⟨st, pars⟩ n o 0).s.tab (cls k)) =
            ⟨(st.tab (cls k)).hdr, ((st.tab (cls k)).fld.write (oaddr n o) 0),
              (st.tab (cls k)).next, (st.tab (cls k)).freeHead⟩ from ?_]
        · exact tabWf_fld (hw.store.tabs (cls k)) _
        · show (st.modifyTab (cls k) _).tab (cls k) = _
          rw [tab_modifyTab_self st (cls k) hsize _]
          cases st.tab (cls k)
          rfl
      · rw [tab_setOwnW_other ⟨st, pars⟩ n o 0 cc hcc]
        exact hw.store.tabs cc
  · rw [size_pars_setPar, pars_setOwnW]; exact hw.size
  · rw [halive] at hx
    by_cases hsame : cls k' = cls k ∧ oaddr x o' = oaddr n o
    · -- The emptied field reads `0`.
      obtain ⟨hcl, haddr⟩ := hsame
      have hcode : ownerCode x o' = ownerCode n o := code_eq_of_addr hcl haddr
      obtain ⟨hk, hraw, hidx⟩ := owner_unique hx hn hcode
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hoo : x = n := by
        cases x
        cases n
        simp only [Ptr.mk.injEq]
        exact hraw
      have hoo' : o' = o := oindex_inj hidx
      subst hoo
      subst hoo'
      exact Or.inl (by rw [ownW_setPar, ownW_setOwnW_self u x o' 0 hsize])
    · -- Another field: its word stands, and its child's back-pointer is not the one cleared.
      have hne : cls k' ≠ cls k ∨ oaddr x o' ≠ oaddr n o := by
        by_cases hcl : cls k' = cls k
        · exact Or.inr (fun e => hsame ⟨hcl, e⟩)
        · exact Or.inl hcl
      rw [ownW_setPar, ownW_setOwnW_other u n o 0 x o' hsize hne]
      rcases hw.own x o' hx with hz | ⟨hal', hpar'⟩
      · exact Or.inl hz
      refine Or.inr ⟨by rw [halive]; exact hal', ?_⟩
      have hne2 : cls (target o') ≠ cls (target o) ∨
          slotOf (⟨u.ownW x o'⟩ : Ptr (target o')).raw ≠ slotOf (u.ownW n o) := by
        by_cases hcl : cls (target o') = cls (target o)
        case neg => exact Or.inl hcl
        case pos =>
          refine Or.inr (fun hs => ?_)
          -- Both children are live at one slot of one class, so they are one object, and then
          -- the two codes in its back-pointer agree, so the two fields are one field.
          have hsame' : u.parW (⟨u.ownW n o⟩ : Ptr (target o)) =
              u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
            unfold parW
            rw [hcl, hs]
          rw [hpar, hpar'] at hsame'
          have hcode : ownerCode n o = ownerCode x o' := by omega
          obtain ⟨hk, hraw, hidx⟩ := owner_unique hn hx hcode
          have hkk : k = k' := kindIdx_inj hk
          subst hkk
          exact hsame ⟨rfl, by unfold oaddr; rw [hraw, hidx]⟩
      rw [parW_setPar_other (u.setOwnW n o 0) (target o) (target o') (u.ownW n o) 0 _
        hsizec' hne2, parW_setOwnW]
      exact hpar'

/-! ### `alloc`

The new object's own fields are emptied and its back-pointer cleared. Everything else is in
another slot, because the slot the claim took was dead and every live object's is not.
-/

@[simp] theorem pars_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) :
    (u.clearOwns x).pars = u.pars := by cases u; rfl

@[simp] theorem parW_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k') :
    (u.clearOwns x).parW q = u.parW q := by
  unfold parW par
  rw [pars_clearOwns]

/-- Clearing own fields writes at those fields' addresses and nowhere else. -/
theorem read_fld_clearOwnsIn_other {n : Nat} (base w : Nat) {k : K} (hw : slotWidth k ≤ w)
    (hn : base + w ≤ n) (os : List (Own k)) (j : Nat) (hj : ∀ o' ∈ os, j ≠ base + oindex o')
    (r : Res n) : ((clearOwnsIn r base w hw hn os).release).read j = r.release.read j := by
  induction os generalizing r with
  | nil => rfl
  | cons o os ih =>
    show ((clearOwnsIn (r.writeIn (base + oindex o) _ 0) base w hw hn os).release).read j = _
    rw [ih (fun o' ho' => hj o' (List.mem_cons_of_mem _ ho')), Mem.Res.release_writeIn,
      Mem.read_write_of_ne _ _ (hj o List.mem_cons_self)]

/-- An own field that was cleared reads `0`. -/
theorem read_fld_clearOwnsIn_self {n : Nat} (base w : Nat) {k : K} (hw : slotWidth k ≤ w)
    (hn : base + w ≤ n) (os : List (Own k)) {o : Own k} (ho : o ∈ os) (r : Res n) :
    ((clearOwnsIn r base w hw hn os).release).read (base + oindex o) = 0 := by
  induction os generalizing r with
  | nil => exact absurd ho (by simp)
  | cons o' os ih =>
    show ((clearOwnsIn (r.writeIn (base + oindex o') _ 0) base w hw hn os).release).read _ = _
    by_cases hin : o ∈ os
    · exact ih hin _
    · have he : o = o' := by
        rcases List.mem_cons.mp ho with h | h
        · exact h
        · exact absurd h hin
      subst he
      rw [read_fld_clearOwnsIn_other base w hw hn os _ (fun o'' ho'' => ?_) _,
        Mem.Res.release_writeIn, Mem.read_write_self]
      -- A later field of the kind is a different word, since the indices are injective.
      intro he'
      exact hin (by
        have : oindex o'' = oindex o := by omega
        rw [← oindex_inj this]
        exact ho'')

theorem read_fld_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) (c j : Nat)
    (hsize : cls k < u.s.tabs.size)
    (hj : c ≠ cls k ∨ ¬ (slotBase (slotWidth k) x.raw ≤ j ∧ j < slotEnd (slotWidth k) x.raw)) :
    (((u.clearOwns x).s).tab c).fld.read j = (u.s.tab c).fld.read j := by
  cases u with
  | mk st pars =>
    show ((st.modifyTab (cls k) _).tab c).fld.read j = _
    by_cases hc : c = cls k
    case neg => rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
    case pos =>
      subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
      have hjj : ¬ (slotBase (slotWidth k) x.raw ≤ j ∧ j < slotEnd (slotWidth k) x.raw) := by
        rcases hj with h | h
        · exact absurd rfl h
        · exact h
      cases st.tab (cls k)
      exact read_fld_clearOwnsIn_other (slotBase (slotWidth k) x.raw) (slotWidth k) _ _
        (owns k) j (fun o' _ => by
          have := oindex_lt o'
          unfold slotEnd at hjj
          omega) _

@[simp] theorem hdr_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) (c : Nat)
    (hsize : cls k < u.s.tabs.size) :
    (((u.clearOwns x).s).tab c).hdr = (u.s.tab c).hdr := by
  cases u with
  | mk st pars =>
    show ((st.modifyTab (cls k) _).tab c).hdr = _
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]

theorem alive_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k')
    (hsize : cls k < u.s.tabs.size) : ((u.clearOwns x).s).alive q = u.s.alive q := by
  unfold Store.alive aliveRaw
  rw [hdr_clearOwns u x (cls k') hsize]

theorem ownW_clearOwns_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k)
    (hsize : cls k < u.s.tabs.size) : (u.clearOwns x).ownW x o = 0 := by
  unfold ownW
  cases u with
  | mk st pars =>
    show ((st.modifyTab (cls k) _).tab (cls k)).fld.read (oaddr x o) = 0
    rw [tab_modifyTab_self st (cls k) hsize _]
    cases st.tab (cls k)
    exact read_fld_clearOwnsIn_self (slotBase (slotWidth k) x.raw) (slotWidth k) _ _
      (owns k) (mem_owns o) _

/-- Clearing own fields leaves every own word of another slot, or another class, alone. -/
theorem ownW_clearOwns_other (u : OwnStore K) {k k' : K} (x : Ptr k) (y : Ptr k') (o' : Own k')
    (hsize : cls k < u.s.tabs.size)
    (hne : cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf x.raw) :
    (u.clearOwns x).ownW y o' = u.ownW y o' := by
  unfold ownW
  refine read_fld_clearOwns u x (cls k') (oaddr y o') hsize ?_
  rcases hne with hc | hs
  · exact Or.inl hc
  · by_cases hc : cls k' = cls k
    case neg => exact Or.inl hc
    case pos =>
      refine Or.inr (fun ⟨h1, h2⟩ => ?_)
      have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
      have ho := oindex_lt o'
      have hoa : oaddr y o' = slotOf y.raw * slotWidth k + oindex o' := by
        unfold oaddr slotBase; rw [hw]
      rw [hoa] at h1 h2
      unfold slotEnd at h2
      unfold slotBase at h1 h2
      obtain ⟨hs', -, -⟩ :=
        slot_eq_of_mem (w := slotWidth k) (s := slotOf y.raw) (a := oindex o')
          (s' := slotOf x.raw) (b := 0) (n := slotWidth k) (by omega) (by omega)
          (by omega) (by omega)
      exact hs hs'


theorem alloc_eq (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    u.alloc k init =
      ((u.s.alloc k init).1,
        ((OwnStore.clearOwns ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1).setPar k
          ((u.s.alloc k init).1).raw 0)) := by
  cases u with
  | mk st pars => rfl

/-- The store the ownership layer leaves differs from the slot map's only in field words, which
is not what `Wf` speaks about. -/
theorem wf_of_fld (st : Store K) (pars : Array Mem) {k : K} (x : Ptr k) (hw : Wf st)
    (hsize : cls k < st.tabs.size) : Wf ((OwnStore.clearOwns ⟨st, pars⟩ x).s) := by
  refine ⟨by
    show (st.modifyTab (cls k) _).tabs.size = numCls
    rw [size_modifyTab]
    exact hw.size, fun c => ?_⟩
  refine tabWf_of_hdr (hw.tabs c) ?_ ?_ ?_
  · exact hdr_clearOwns ⟨st, pars⟩ x c hsize
  · show ((st.modifyTab (cls k) _).tab c).next = _
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]
  · show ((st.modifyTab (cls k) _).tab c).freeHead = _
    by_cases hc : c = cls k
    · subst hc
      rw [tab_modifyTab_self st (cls k) hsize _]
    · rw [tab_modifyTab_other st (cls k) c (fun e => hc e.symm) _]

/-- `alloc` keeps the invariant. Stated about the claim's result, so that the proof does not carry
the whole of `alloc` around. -/
theorem owf_alloc_of {u : OwnStore K} (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    (p : Ptr k) (st' : Store K) (halloc : u.s.alloc k init = (p, st')) :
    OWf ((OwnStore.clearOwns ⟨st', u.pars⟩ p).setPar k p.raw 0) := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have hsizep : cls k < u.pars.size := by rw [hw.size]; exact cls_lt k
  obtain ⟨halivep, hdeadp, -, hframe⟩ := alloc_fresh hw.store k init
  have hwa : Wf st' := by rw [← show (u.s.alloc k init).2 = st' from by rw [halloc]]
                          exact wf_alloc hw.store k init
  rw [show (u.s.alloc k init).1 = p from by rw [halloc],
    show (u.s.alloc k init).2 = st' from by rw [halloc]] at halivep
  rw [show (u.s.alloc k init).1 = p from by rw [halloc]] at hdeadp
  rw [show (u.s.alloc k init).1 = p from by rw [halloc],
    show (u.s.alloc k init).2 = st' from by rw [halloc]] at hframe
  have hsize' : cls k < st'.tabs.size := by rw [hwa.size]; exact cls_lt k
  -- The slot the claim took was dead, so no live object is in it.
  have hslot0 : slotOf p.raw = claimSlot (u.s.tab (cls k)) := by
    rw [show p = (u.s.alloc k init).1 from by rw [halloc], fst_alloc u.s k init hsize,
      claim_eq (u.s.tab (cls k)) (kindIdx k)]
    obtain ⟨-, hgen, -⟩ := claim_slot_dead (hw.store.tabs (cls k))
    exact slotOf_mkRaw _ (by unfold claimGen; omega)
  have hdead0 : hdrAlive ((u.s.tab (cls k)).hdr.read (claimSlot (u.s.tab (cls k)))) = false :=
    (claim_slot_dead (hw.store.tabs (cls k))).1
  have hother : ∀ {k' : K} (y : Ptr k'), u.s.alive y = true →
      cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf p.raw := by
    intro k' y hy
    by_cases hc : cls k' = cls k
    case neg => exact Or.inl hc
    case pos =>
      refine Or.inr (fun hs => ?_)
      have h1 := (alive_iff u.s y).mp hy
      rw [hc, hs, hslot0] at h1
      rw [h1, mkHdr_alive] at hdead0
      exact absurd hdead0 (by simp)
  have hne_of_alive : ∀ {k' : K} (y : Ptr k'), u.s.alive y = true →
      kindIdx k' ≠ kindIdx k ∨ y.raw ≠ p.raw := by
    intro k' y hy
    rcases hother y hy with hc | hs
    · exact Or.inl (fun e => hc (by rw [kindIdx_inj e]))
    · exact Or.inr (fun e => hs (by rw [e]))
  have halive : ∀ {k' : K} (q : Ptr k'),
      (((OwnStore.clearOwns ⟨st', u.pars⟩ p).setPar k p.raw 0).s).alive q = st'.alive q := by
    intro k' q
    rw [alive_setPar]
    exact alive_clearOwns ⟨st', u.pars⟩ p q hsize'
  refine ⟨?_, ?_, fun {k'} x o' hx => ?_⟩
  · rw [s_setPar]
    exact wf_of_fld st' u.pars p hwa hsize'
  · rw [size_pars_setPar, pars_clearOwns]; exact hw.size
  · rw [halive] at hx
    by_cases hnew : kindIdx k' = kindIdx k ∧ x.raw = p.raw
    · -- The new object: every own field of it was just emptied.
      obtain ⟨hk, hraw⟩ := hnew
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hxx : x = p := by
        cases x
        cases p
        simp only [Ptr.mk.injEq]
        exact hraw
      subst hxx
      refine Or.inl ?_
      rw [ownW_setPar]
      exact ownW_clearOwns_self ⟨st', u.pars⟩ x o' hsize'
    · -- An old object: it is in another slot, so its own words and its child stand.
      have hnex : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw := by
        by_cases hk : kindIdx k' = kindIdx k
        · exact Or.inr (fun e => hnew ⟨hk, e⟩)
        · exact Or.inl hk
      have hxold : u.s.alive x = true := by
        rw [← (hframe x hnex).1]
        exact hx
      have hne : cls k' ≠ cls k ∨ slotOf x.raw ≠ slotOf p.raw := hother x hxold
      have haddr : cls k' ≠ cls k ∨
          ¬ (slotBase (slotWidth k) p.raw ≤ oaddr x o' ∧
            oaddr x o' < slotEnd (slotWidth k) p.raw) := by
        rcases hne with hc | hs
        · exact Or.inl hc
        · by_cases hc : cls k' = cls k
          case neg => exact Or.inl hc
          case pos =>
            refine Or.inr (fun ⟨h1, h2⟩ => ?_)
            have hw' : slotWidth k' = slotWidth k := slotWidth_cls hc
            have ho := oindex_lt o'
            have hoa : oaddr x o' = slotOf x.raw * slotWidth k + oindex o' := by
              unfold oaddr slotBase; rw [hw']
            rw [hoa] at h1 h2
            unfold slotEnd at h2
            unfold slotBase at h1 h2
            obtain ⟨hs', -, -⟩ :=
              slot_eq_of_mem (w := slotWidth k) (s := slotOf x.raw) (a := oindex o')
                (s' := slotOf p.raw) (b := 0) (n := slotWidth k)
                (by omega) (by omega) (by omega) (by omega)
            exact hs hs'
      have hownW : (((OwnStore.clearOwns ⟨st', u.pars⟩ p).setPar k p.raw 0)).ownW x o' =
          u.ownW x o' := by
        rw [ownW_setPar,
          ownW_clearOwns_other ⟨st', u.pars⟩ p x o' hsize' (by
            rcases hne with hc | hs
            · exact Or.inl hc
            · exact Or.inr hs)]
        show (st'.tab (cls k')).fld.read (oaddr x o') = _
        rw [← show (u.s.alloc k init).2 = st' from by rw [halloc]]
        exact read_fld_alloc hw.store k init (cls k') (oaddr x o') (by
          rw [show (u.s.alloc k init).1 = p from by rw [halloc]]
          exact haddr)
      rw [hownW]
      rcases hw.own x o' hxold with hz | ⟨hal, hpar⟩
      · exact Or.inl hz
      refine Or.inr ⟨?_, ?_⟩
      · rw [halive, (hframe (⟨u.ownW x o'⟩ : Ptr (target o')) (hne_of_alive _ hal)).1]
        exact hal
      · -- The only back-pointer written is the new object's, which nothing owned.
        rw [parW_setPar_other _ k (target o') p.raw 0 _
          (by rw [pars_clearOwns]; exact hsizep) ?_, parW_clearOwns]
        · exact hpar
        · by_cases hc : cls (target o') = cls k
          case neg => exact Or.inl hc
          case pos =>
            refine Or.inr (fun hs => ?_)
            rcases hother (⟨u.ownW x o'⟩ : Ptr (target o')) hal with hc' | hs'
            · exact hc' hc
            · exact hs' hs

theorem owf_alloc {u : OwnStore K} (hw : OWf u) (k : K) (init : (f : Field k) → Ty f) :
    OWf (u.alloc k init).2 := by
  rw [alloc_eq]
  exact owf_alloc_of hw k init (u.s.alloc k init).1 (u.s.alloc k init).2 rfl

/-! ### `free`

The back-pointers of what the freed object held are cleared, and then its slot is freed. Every
other live object's child keeps its back-pointer, because if it were one of these the two codes
would agree and the owners would be the same object.
-/

@[simp] theorem s_clearPars (u : OwnStore K) {k : K} (x : Ptr k) (os : List (Own k)) :
    (clearPars u x os).s = u.s := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    show (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) x os).s = _
    rw [ih]
    split
    · rfl
    · rw [s_setPar]

@[simp] theorem size_pars_clearPars (u : OwnStore K) {k : K} (x : Ptr k) (os : List (Own k)) :
    (clearPars u x os).pars.size = u.pars.size := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    show (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) x os).pars.size = _
    rw [ih]
    split
    · rfl
    · rw [size_pars_setPar]

theorem ownW_clearPars (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k)) (y : Ptr k')
    (o' : Own k') : (clearPars u x os).ownW y o' = u.ownW y o' := by
  unfold ownW
  rw [s_clearPars]

theorem alive_clearPars (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k)) (q : Ptr k') :
    ((clearPars u x os).s).alive q = u.s.alive q := by rw [s_clearPars]

/-- Clearing the back-pointers of what one object holds leaves every other back-pointer alone. -/
theorem parW_clearPars_other (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k))
    (q : Ptr k') (hsize : ∀ o : Own k, cls (target o) < u.pars.size)
    (hne : ∀ o ∈ os, u.ownW x o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW x o))) :
    (clearPars u x os).parW q = u.parW q := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    show (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0)
      x os).parW q = _
    by_cases hz : u.ownW x o = 0
    · rw [show (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) = u from by
        rw [ite_eq_left (by simpa using hz)]]
      exact ih u hsize (fun o' ho' => hne o' (List.mem_cons_of_mem _ ho'))
    · rw [show (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) =
        u.setPar (target o) (u.ownW x o) 0 from by rw [ite_eq_right (by simpa using hz)]]
      rw [ih (u.setPar (target o) (u.ownW x o) 0)
        (by intro o''; rw [size_pars_setPar]; exact hsize o'')
        (fun o' ho' => by
          rw [ownW_setPar]
          exact hne o' (List.mem_cons_of_mem _ ho')),
        parW_setPar_other u (target o) k' (u.ownW x o) 0 q (hsize o)
          (hne o List.mem_cons_self hz)]

@[simp] theorem s_freeSlot (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.freeSlot p).s = u.s.free p := by cases u; rfl

@[simp] theorem pars_freeSlot (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.freeSlot p).pars = u.pars := by cases u; rfl

@[simp] theorem parW_freeSlot (u : OwnStore K) {k k' : K} (p : Ptr k) (q : Ptr k') :
    (u.freeSlot p).parW q = u.parW q := by
  unfold parW par
  rw [pars_freeSlot]

theorem ownW_freeSlot (u : OwnStore K) {k k' : K} (p : Ptr k) (x : Ptr k') (o' : Own k')
    (hsize : cls k < u.s.tabs.size) : (u.freeSlot p).ownW x o' = u.ownW x o' := by
  unfold ownW
  rw [s_freeSlot, fld_free u.s p (cls k') hsize]

theorem free_eq {u : OwnStore K} {k : K} {p : Ptr k} (h : u.s.alive p && u.parW p == 0) :
    u.free p = (clearPars u p (owns k)).freeSlot p := by
  unfold free
  rw [ite_eq_left h]

theorem free_eq_self {u : OwnStore K} {k : K} {p : Ptr k}
    (h : ¬ (u.s.alive p && u.parW p == 0)) : u.free p = u := by
  unfold free
  rw [ite_eq_right h]

theorem owf_free {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) : OWf (u.free p) := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  by_cases h : u.s.alive p && u.parW p == 0
  case neg => rw [free_eq_self h]; exact hw
  case pos =>
  obtain ⟨hp, hpar0⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using h
  rw [free_eq h]
  have hpars : ∀ (o : Own k), cls (target o) < u.pars.size := fun o => by
    rw [hw.size]; exact cls_lt (target o)
  have hsizec : cls k < (clearPars u p (owns k)).s.tabs.size := by rw [s_clearPars]; exact hsize
  -- Liveness: only `p` dies.
  have halive : ∀ {k' : K} (q : Ptr k'), kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw →
      ((clearPars u p (owns k)).freeSlot p).s.alive q = u.s.alive q := by
    intro k' q hne
    rw [s_freeSlot, alive_free_other p hsizec q hne, s_clearPars]
  have hdeadp : ((clearPars u p (owns k)).freeSlot p).s.alive p = false := by
    rw [s_freeSlot]
    exact (free_dead p hsizec).1
  refine ⟨?_, ?_, fun {k'} x o' hx => ?_⟩
  · rw [s_freeSlot, s_clearPars]
    exact wf_free hw.store p
  · rw [pars_freeSlot, size_pars_clearPars]
    exact hw.size
  · -- A live object after the free is not `p`, so its own word and its child stand.
    have hxne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw := by
      by_cases hk : kindIdx k' = kindIdx k
      case neg => exact Or.inl hk
      case pos =>
        refine Or.inr (fun e => ?_)
        have hkk : k' = k := kindIdx_inj hk
        subst hkk
        have hxp : x = p := by
          cases x
          cases p
          simp only [Ptr.mk.injEq]
          exact e
        subst hxp
        rw [hdeadp] at hx
        exact absurd hx (by simp)
    have hxold : u.s.alive x = true := by rw [← halive x hxne]; exact hx
    rw [ownW_freeSlot _ p x o' hsizec, ownW_clearPars]
    rcases hw.own x o' hxold with hz | ⟨hal, hparx⟩
    · exact Or.inl hz
    refine Or.inr ⟨?_, ?_⟩
    · -- The child is alive: it is not `p`, since `p` had no owner and the child has one.
      rw [halive]
      · exact hal
      · by_cases hk : kindIdx (target o') = kindIdx k
        case neg => exact Or.inl hk
        case pos =>
          refine Or.inr (fun e => ?_)
          rw [show u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) = u.parW p from by
            unfold parW
            rw [show cls (target o') = cls k from by rw [kindIdx_inj hk], e]] at hparx
          rw [hpar0] at hparx
          exact absurd hparx (by omega)
    · -- Its back-pointer was not one of those cleared, by the same uniqueness.
      rw [parW_freeSlot, parW_clearPars_other u p (owns k) _ hpars (fun o ho hzo => ?_)]
      · exact hparx
      -- If it were, the child's back-pointer would name both fields.
      by_cases hc : cls (target o') = cls (target o)
      case neg => exact Or.inl hc
      case pos =>
        refine Or.inr (fun hs => ?_)
        rcases hw.own p o hp with hz | ⟨halo, hparo⟩
        · exact absurd hz hzo
        have hsame : u.parW (⟨u.ownW p o⟩ : Ptr (target o)) =
            u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
          unfold parW
          rw [hc, hs]
        rw [hparo, hparx] at hsame
        have hcode : ownerCode p o = ownerCode x o' := by omega
        obtain ⟨hk, hraw, -⟩ := owner_unique hp hxold hcode
        rcases hxne with hx' | hx'
        · exact hx' hk.symm
        · exact hx' hraw.symm

/-- Clearing own fields leaves every data field of a live object alone. -/
theorem get_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k') (f : Field k')
    (hq : u.s.alive q = true) (hx : u.s.alive x = true) (hsize : cls k < u.s.tabs.size) :
    ((u.clearOwns x).s).get q f = u.s.get q f := by
  unfold Store.get
  rw [alive_clearOwns u x q hsize, ite_eq_left hq, ite_eq_left hq]
  congr 1
  funext i
  unfold readF
  by_cases hc : cls k' = cls k
  case neg =>
    cases u with
    | mk st pars =>
      show ((st.modifyTab (cls k) _).tab (cls k')).fld.read _ = _
      rw [tab_modifyTab_other st (cls k) (cls k') (fun e => hc e.symm) _]
  case pos =>
    have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
    have hfit := index_fit (K := K) f
    have hi := i.isLt
    cases u with
    | mk st pars =>
      show ((st.modifyTab (cls k) _).tab (cls k')).fld.read _ = _
      rw [hc, tab_modifyTab_self st (cls k) hsize _]
      cases st.tab (cls k)
      refine read_fld_clearOwnsIn_other (slotBase (slotWidth k) x.raw) (slotWidth k) _ _
        (owns k) _ (fun o _ => ?_) _
      -- One class: another slot, or the same slot, where the indices cannot meet.
      intro he
      have ho := oindex_lt o
      have he' : slotOf q.raw * slotWidth k + (index f + i.val) =
          slotOf x.raw * slotWidth k + oindex o := by
        unfold slotBase at he
        rw [hw] at he
        exact he
      obtain ⟨hs, hb1, hb2⟩ :=
        slot_eq_of_mem (w := slotWidth k) (s := slotOf q.raw) (a := index f + i.val)
          (s' := slotOf x.raw) (b := oindex o) (n := 1) (by
            have h4 : index f + (codec f).words ≤ slotWidth k := by rw [← hw]; exact hfit
            omega) (by omega) (by omega) (by omega)
      obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := x) (q := q) hc hx hq hs
      have hkk : k = k' := kindIdx_inj hk
      subst hkk
      exact oindex_ne (K := K) f o i.val hi (by omega)

/-- A live object is not the object a claim is about to hand out: the claimed slot was dead. -/
theorem ne_alloc_of_alive (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (y : Ptr k') (hy : u.s.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ ((u.s.alloc k init).1).raw := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have hslot0 : slotOf ((u.s.alloc k init).1).raw = claimSlot (u.s.tab (cls k)) := by
    rw [fst_alloc u.s k init hsize, claim_eq (u.s.tab (cls k)) (kindIdx k)]
    obtain ⟨-, hgen, -⟩ := claim_slot_dead (hw.store.tabs (cls k))
    exact slotOf_mkRaw _ (by unfold claimGen; omega)
  have hdead0 : hdrAlive ((u.s.tab (cls k)).hdr.read (claimSlot (u.s.tab (cls k)))) = false :=
    (claim_slot_dead (hw.store.tabs (cls k))).1
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl (fun e => hc (by rw [kindIdx_inj e]))
  case pos =>
    refine Or.inr (fun e => ?_)
    have h1 := (alive_iff u.s y).mp hy
    rw [hc, show slotOf y.raw = claimSlot (u.s.tab (cls k)) from by rw [e, hslot0]] at h1
    rw [h1, mkHdr_alive] at hdead0
    exact absurd hdead0 (by simp)

/-- `free` leaves every other object alive. -/
theorem alive_free (u : OwnStore K) {k k' : K} (q : Ptr k') (p : Ptr k)
    (hne : kindIdx k ≠ kindIdx k' ∨ p.raw ≠ q.raw) (hsize : cls k' < u.s.tabs.size) :
    (u.free q).s.alive p = u.s.alive p := by
  by_cases h : u.s.alive q && u.parW q == 0
  case neg => rw [free_eq_self h]
  case pos =>
    rw [free_eq h, s_freeSlot,
      alive_free_other q (by rw [s_clearPars]; exact hsize) p hne, s_clearPars]

/-! ## The laws

What a user is told. Each one is about the definitions above, which are the ones that run.
-/

/-- An own-word write leaves every data field of a live object alone: a data field's words are
never an own field's word. -/
theorem get_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat) (q : Ptr k')
    (f : Field k') (hq : u.s.alive q = true) (hx : u.s.alive x = true)
    (hsize : cls k < u.s.tabs.size) : (u.setOwnW x o v).s.get q f = u.s.get q f := by
  unfold Store.get
  rw [alive_setOwnW u x o v q hsize]
  by_cases hqa : u.s.alive q = true
  case neg => rw [ite_eq_right hqa, ite_eq_right hqa]
  case pos =>
  rw [ite_eq_left hqa, ite_eq_left hqa]
  congr 1
  funext i
  unfold readF
  by_cases hc : cls k' = cls k
  case neg => rw [tab_setOwnW_other u x o v (cls k') hc]
  case pos =>
    rw [hc, fld_setOwnW u x o v hsize, Mem.read_write_of_ne]
    -- One class: another slot, or the same slot, where the indices cannot meet.
    have hw : slotWidth k' = slotWidth k := slotWidth_cls hc
    have hfit := index_fit (K := K) f
    have ho := oindex_lt o
    have hi := i.isLt
    intro he
    have he' : slotOf q.raw * slotWidth k + (index f + i.val) =
        slotOf x.raw * slotWidth k + oindex o := by
      unfold oaddr slotBase at he
      rw [hw] at he
      exact he
    obtain ⟨hs, hb1, hb2⟩ :=
      slot_eq_of_mem (w := slotWidth k) (s := slotOf q.raw) (a := index f + i.val)
        (s' := slotOf x.raw) (b := oindex o) (n := 1) (by
          have h4 : index f + (codec f).words ≤ slotWidth k := by rw [← hw]; exact hfit
          omega) (by omega) (by omega) (by omega)
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := x) (q := q) hc hx hqa hs
    have hkk : k = k' := kindIdx_inj hk
    subst hkk
    exact oindex_ne (K := K) f o i.val hi (by omega)

/-- A data write touches no own field. -/
theorem child_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (x : Ptr k')
    (o : Own k') (hsize : cls k < u.s.tabs.size) : (u.set p f v).child x o = u.child x o := by
  unfold child
  rw [s_set, alive_set u.s p f v x hsize]
  by_cases hx : u.s.alive x = true
  case neg => rw [ite_eq_right hx, ite_eq_right hx]
  case pos =>
    rw [ite_eq_left hx, ite_eq_left hx, ownW_set u p f v x o hx hsize]

/-- A data write touches no owner word. -/
theorem owned_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).owned q = u.owned q := by
  unfold owned
  rw [parW_set]

/-- `put` fills the field it names, and that field reads the object back. -/
theorem child_put (u : OwnStore K) (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn : u.s.alive n) (hc : u.s.alive c) (hpc : u.parW c = 0)
    (hno : u.ownW n o = 0) : (u.put n o c).child n o = .of c := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0 := by
    simp [hn, hc, hpc, hno]
  rw [put_eq h]
  unfold child
  rw [alive_setPar, alive_setOwnW u n o c.raw n hsize, ite_eq_left hn, ownW_setPar,
    ownW_setOwnW_self u n o c.raw hsize]
  rfl

/-- After `take`, the field is empty. -/
theorem child_take (u : OwnStore K) (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.s.alive n) : (u.take n o).2.child n o = .nil := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  by_cases hz : u.ownW n o = 0
  · -- The field was already empty, so `take` did nothing.
    rw [take_eq_self (by simp [hz])]
    unfold child
    rw [ite_eq_left hn, hz]
    rfl
  · rw [take_eq (by simp [hn, hz])]
    unfold child
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 n hsize, ite_eq_left hn, ownW_setPar,
      ownW_setOwnW_self u n o 0 hsize]
    rfl

/-- What a non-empty own field of a live object holds is alive: this is the invariant. -/
theorem alive_child (u : OwnStore K) (hw : OWf u) {k : K} (x : Ptr k) (o : Own k)
    (hx : u.s.alive x) (hz : u.ownW x o ≠ 0) :
    u.s.alive (⟨u.ownW x o⟩ : Ptr (target o)) = true := by
  rcases hw.own x o hx with h | ⟨h, -⟩
  · exact absurd h hz
  · exact h

/-! ### What `put` and `take` leave alone -/

/-- `put` does not change which objects are alive. -/
theorem alive_put (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (hsize : cls k < u.s.tabs.size) : (u.put n o c).s.alive q = u.s.alive q := by
  by_cases h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0
  case neg => rw [put_eq_self h]
  case pos => rw [put_eq h, alive_setPar, alive_setOwnW u n o c.raw q hsize]

/-- `take` does not change which objects are alive. -/
theorem alive_take (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k')
    (hsize : cls k < u.s.tabs.size) : (u.take n o).2.s.alive q = u.s.alive q := by
  by_cases h : u.s.alive n && u.ownW n o != 0
  case neg => rw [take_eq_self h]
  case pos =>
    rw [take_eq h]
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 q hsize]

/-- `put` writes one own word, so every live object's data fields read as before. -/
theorem get_put (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (f : Field k') (hq : u.s.alive q) (hsize : cls k < u.s.tabs.size) :
    (u.put n o c).s.get q f = u.s.get q f := by
  by_cases h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0
  case neg => rw [put_eq_self h]
  case pos =>
    obtain ⟨⟨⟨hn, hc⟩, -⟩, -⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using h
    rw [put_eq h, s_setPar]
    exact get_setOwnW u n o c.raw q f hq hn hsize

/-- `take` writes one own word, so every live object's data fields read as before. -/
theorem get_take (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') (f : Field k')
    (hq : u.s.alive q) (hsize : cls k < u.s.tabs.size) :
    (u.take n o).2.s.get q f = u.s.get q f := by
  by_cases h : u.s.alive n && u.ownW n o != 0
  case neg => rw [take_eq_self h]
  case pos =>
    obtain ⟨hn, -⟩ := by simpa [Bool.and_eq_true, bne_iff_ne] using h
    rw [take_eq h]
    simp only
    rw [s_setPar]
    exact get_setOwnW u n o 0 q f hq hn hsize

/-- Two own fields of live objects are the same field, or their words are different words. -/
theorem own_ne (u : OwnStore K) {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k} {o' : Own k'}
    (hx : u.s.alive x = true) (hy : u.s.alive y = true)
    (hne : kindIdx k' ≠ kindIdx k ∨ y.raw ≠ x.raw ∨ oindex o' ≠ oindex o) :
    cls k' ≠ cls k ∨ oaddr y o' ≠ oaddr x o := by
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  case pos =>
    refine Or.inr (fun ha => ?_)
    obtain ⟨hk, hraw, hidx⟩ := owner_unique hy hx (code_eq_of_addr (K := K) hc ha)
    rcases hne with h | h | h
    · exact h hk
    · exact h hraw
    · exact h hidx

/-- `put` fills one own field; every other own field of a live object reads as before. -/
theorem child_put_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (x : Ptr k') (o' : Own k') (hx : u.s.alive x) (hsize : cls k < u.s.tabs.size)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.put n o c).child x o' = u.child x o' := by
  by_cases h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0
  case neg => rw [put_eq_self h]
  case pos =>
    obtain ⟨⟨⟨hn, -⟩, -⟩, -⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using h
    rw [put_eq h]
    unfold child
    rw [alive_setPar, alive_setOwnW u n o c.raw x hsize, ite_eq_left hx, ite_eq_left hx,
      ownW_setPar, ownW_setOwnW_other u n o c.raw x o' hsize (own_ne u hn hx hne)]

/-- `take` empties one own field; every other own field of a live object reads as before. -/
theorem child_take_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (x : Ptr k')
    (o' : Own k') (hx : u.s.alive x) (hsize : cls k < u.s.tabs.size)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.take n o).2.child x o' = u.child x o' := by
  by_cases h : u.s.alive n && u.ownW n o != 0
  case neg => rw [take_eq_self h]
  case pos =>
    obtain ⟨hn, -⟩ := by simpa [Bool.and_eq_true, bne_iff_ne] using h
    rw [take_eq h]
    unfold child
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 x hsize, ite_eq_left hx, ite_eq_left hx,
      ownW_setPar, ownW_setOwnW_other u n o 0 x o' hsize (own_ne u hn hx hne)]

/-- `put` gives one object an owner; every other object's owner word reads as before. -/
theorem owned_put_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (hsizep : cls (target o) < u.pars.size)
    (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf c.raw) :
    (u.put n o c).owned q = u.owned q := by
  unfold owned
  by_cases h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0
  case neg => rw [put_eq_self h]
  case pos =>
    rw [put_eq h, parW_setPar_other (u.setOwnW n o c.raw) (target o) k' c.raw _ q
      (by rw [pars_setOwnW]; exact hsizep) hne, parW_setOwnW]

/-- `take` takes one object's owner away; every other object's owner word reads as before. -/
theorem owned_take_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k')
    (hsizep : cls (target o) < u.pars.size)
    (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW n o)) :
    (u.take n o).2.owned q = u.owned q := by
  unfold owned
  by_cases h : u.s.alive n && u.ownW n o != 0
  case neg => rw [take_eq_self h]
  case pos =>
    rw [take_eq h]
    simp only
    rw [parW_setPar_other (u.setOwnW n o 0) (target o) k' (u.ownW n o) _ q
      (by rw [pars_setOwnW]; exact hsizep) hne, parW_setOwnW]

/-- `put` gives `c` an owner. -/
theorem owned_put_self (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hsizep : cls (target o) < u.pars.size) (hn : u.s.alive n) (hc : u.s.alive c)
    (hpc : u.parW c = 0) (hno : u.ownW n o = 0) :
    (u.put n o c).owned c = true := by
  have h : u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0 := by
    simp [hn, hc, hpc, hno]
  unfold owned
  rw [put_eq h, parW_setPar_self (u.setOwnW n o c.raw) (target o) c _
    (by rw [pars_setOwnW]; exact hsizep)]
  simp [ownerCode]

/-- After `take`, what it held has no owner. -/
theorem owned_take_self (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (hsizep : cls (target o) < u.pars.size) (hn : u.s.alive n) (hz : u.ownW n o ≠ 0) :
    (u.take n o).2.owned (⟨u.ownW n o⟩ : Ptr (target o)) = false := by
  have h : u.s.alive n && u.ownW n o != 0 := by simp [hn, hz]
  unfold owned
  rw [take_eq h]
  simp only
  rw [parW_setPar_self (u.setOwnW n o 0) (target o) (⟨u.ownW n o⟩ : Ptr (target o)) _
    (by rw [pars_setOwnW]; exact hsizep)]
  simp

/-! ### What `alloc` and `free` leave alone -/

theorem alive_alloc (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') : (u.alloc k init).2.s.alive q = (u.s.alloc k init).2.alive q := by
  have hsize' : cls k < ((u.s.alloc k init).2).tabs.size := by
    rw [(wf_alloc hw.store k init).size]; exact cls_lt k
  rw [alloc_eq, alive_setPar]
  exact alive_clearOwns ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1 q hsize'

/-- The new object has no owner. -/
theorem owned_alloc_self (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.owned (u.alloc k init).1 = false := by
  have hsizep : cls k < u.pars.size := by rw [hw.size]; exact cls_lt k
  unfold owned
  rw [alloc_eq]
  simp only
  rw [parW_setPar_self _ k (u.s.alloc k init).1 0 (by rw [pars_clearOwns]; exact hsizep)]
  simp

/-- Every own field of the new object is empty. -/
theorem child_alloc_self (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    (o : Own k) : (u.alloc k init).2.child (u.alloc k init).1 o = .nil := by
  have hwa : Wf (u.s.alloc k init).2 := wf_alloc hw.store k init
  have hsize' : cls k < ((u.s.alloc k init).2).tabs.size := by rw [hwa.size]; exact cls_lt k
  unfold child
  rw [alloc_eq]
  simp only
  rw [ownW_setPar, ownW_clearOwns_self ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1 o
    hsize']
  split <;> rfl

/-- `alloc` writes the new object's own words and owner word only. -/
theorem child_alloc_other (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (x : Ptr k') (o' : Own k') (hx : u.s.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ ((u.s.alloc k init).1).raw) :
    (u.alloc k init).2.child x o' = u.child x o' := by
  have hwa : Wf (u.s.alloc k init).2 := wf_alloc hw.store k init
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  have hsize' : cls k < ((u.s.alloc k init).2).tabs.size := by rw [hwa.size]; exact cls_lt k
  obtain ⟨halivep, hdeadp, -, hframe⟩ := alloc_fresh hw.store k init
  -- The claimed slot was dead, so `x` is in another slot.
  have hslot0 : slotOf ((u.s.alloc k init).1).raw = claimSlot (u.s.tab (cls k)) := by
    rw [fst_alloc u.s k init hsize, claim_eq (u.s.tab (cls k)) (kindIdx k)]
    obtain ⟨-, hgen, -⟩ := claim_slot_dead (hw.store.tabs (cls k))
    exact slotOf_mkRaw _ (by unfold claimGen; omega)
  have hdead0 : hdrAlive ((u.s.tab (cls k)).hdr.read (claimSlot (u.s.tab (cls k)))) = false :=
    (claim_slot_dead (hw.store.tabs (cls k))).1
  have hother : cls k' ≠ cls k ∨ slotOf x.raw ≠ slotOf ((u.s.alloc k init).1).raw := by
    by_cases hc : cls k' = cls k
    case neg => exact Or.inl hc
    case pos =>
      refine Or.inr (fun hs => ?_)
      have h1 := (alive_iff u.s x).mp hx
      rw [hc, hs, hslot0] at h1
      rw [h1, mkHdr_alive] at hdead0
      exact absurd hdead0 (by simp)
  have haddr : cls k' ≠ cls k ∨
      ¬ (slotBase (slotWidth k) ((u.s.alloc k init).1).raw ≤ oaddr x o' ∧
        oaddr x o' < slotEnd (slotWidth k) ((u.s.alloc k init).1).raw) := by
    rcases hother with hc | hs
    · exact Or.inl hc
    · by_cases hc : cls k' = cls k
      case neg => exact Or.inl hc
      case pos =>
        refine Or.inr (fun ⟨h1, h2⟩ => ?_)
        have hw' : slotWidth k' = slotWidth k := slotWidth_cls hc
        have ho := oindex_lt o'
        have hoa : oaddr x o' = slotOf x.raw * slotWidth k + oindex o' := by
          unfold oaddr slotBase; rw [hw']
        rw [hoa] at h1 h2
        unfold slotEnd at h2
        unfold slotBase at h1 h2
        obtain ⟨hs', -, -⟩ :=
          slot_eq_of_mem (w := slotWidth k) (s := slotOf x.raw) (a := oindex o')
            (s' := slotOf ((u.s.alloc k init).1).raw) (b := 0) (n := slotWidth k)
            (by omega) (by omega) (by omega) (by omega)
        exact hs hs'
  have hword : (u.alloc k init).2.ownW x o' = u.ownW x o' := by
    rw [alloc_eq]
    simp only
    rw [ownW_setPar, ownW_clearOwns_other ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1 x o'
      hsize' hother]
    show (((u.s.alloc k init).2).tab (cls k')).fld.read (oaddr x o') = _
    exact read_fld_alloc hw.store k init (cls k') (oaddr x o') haddr
  unfold child
  rw [alive_alloc u hw k init x, (hframe x hne).1, ite_eq_left hx, ite_eq_left hx, hword]

/-- `alloc` clears the new object's owner word and no other. -/
theorem owned_alloc_other (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k')
    (hne : cls k' ≠ cls k ∨ slotOf q.raw ≠ slotOf ((u.s.alloc k init).1).raw) :
    (u.alloc k init).2.owned q = u.owned q := by
  have hsizep : cls k < u.pars.size := by rw [hw.size]; exact cls_lt k
  unfold owned
  rw [alloc_eq]
  simp only
  rw [parW_setPar_other _ k k' ((u.s.alloc k init).1).raw 0 q
    (by rw [pars_clearOwns]; exact hsizep) hne, parW_clearOwns]
  rfl

/-- `free` leaves every other object's own fields alone. -/
theorem child_free_other (u : OwnStore K) (hw : OWf u) {k k' : K} (p : Ptr k) (x : Ptr k')
    (o' : Own k') (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) :
    (u.free p).child x o' = u.child x o' := by
  have hsize : cls k < u.s.tabs.size := by rw [hw.store.size]; exact cls_lt k
  by_cases h : u.s.alive p && u.parW p == 0
  case neg => rw [free_eq_self h]
  case pos =>
    have hsizec : cls k < (clearPars u p (owns k)).s.tabs.size := by
      rw [s_clearPars]; exact hsize
    unfold child
    rw [free_eq h]
    rw [ownW_freeSlot _ p x o' hsizec, ownW_clearPars, s_freeSlot,
      alive_free_other p hsizec x hne, s_clearPars]

/-- `free` clears the owner words of what the freed object held, and no others. -/
theorem owned_free_other (u : OwnStore K) (hw : OWf u) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : ∀ o : Own k, u.ownW p o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW p o))) :
    (u.free p).owned q = u.owned q := by
  have hpars : ∀ (o : Own k), cls (target o) < u.pars.size := fun o => by
    rw [hw.size]; exact cls_lt (target o)
  unfold owned
  by_cases h : u.s.alive p && u.parW p == 0
  case neg => rw [free_eq_self h]
  case pos =>
    rw [free_eq h, parW_freeSlot,
      parW_clearPars_other u p (owns k) q hpars (fun o _ hz => hne o hz)]

end OwnStore

open OwnStore

/-! ## The owning slot map a user works with

An owning store that keeps the invariant. As for `MemMap`, there is no seal and no unsafe cast:
the store is the implementation, and each law below is the corresponding law above with its
hypotheses discharged by the invariant.
-/

structure OwnMap (K : Type) [OwnSchema K] where
  private mk ::
  private store : OwnStore K
  private wf : OWf store

namespace OwnMap

/-- An owning slot map with no objects. -/
def empty : OwnMap K := ⟨OwnStore.empty, owf_empty⟩

instance : Inhabited (OwnMap K) := ⟨empty⟩

/-- Whether `p` points at a live object. -/
@[inline] def alive (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.store.alive p

/-- A data field of `p`; a dead pointer reads `dflt f`. -/
@[inline] def get (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.store.get p f

/-- A data field of a pointer known to be alive: no liveness check at run time. -/
@[inline] def getA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) : Ty f :=
  u.store.getA p f h

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) : PtrN (target o) :=
  u.store.child x o

/-- `child` for a pointer known to be alive: it does not test liveness. -/
@[inline] def childA (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (h : u.alive x) :
    PtrN (target o) := u.store.childA x o h

/-- Whether some own field holds `p`. `free` does nothing to an owned object. -/
@[inline] def owned (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.store.owned p

/-- Write a data field. Writing through a dead pointer changes nothing.

Each operation below takes the store out of the record first, so that the write is in place. -/
@[inline] def set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.set p f v, owf_set h p f v⟩

/-- A new object with the given data fields, empty own fields and no owner. -/
@[inline] def alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × OwnMap K :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.alloc k init
    (r.1, ⟨r.2, owf_alloc h k init⟩)

/-- Put `c` in the own field `o` of `n`. Does nothing unless `n` and `c` are alive, `c` has no
owner and the field is empty. -/
@[inline] def put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.put n o c, owf_put h n o c⟩

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
@[inline] def take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnMap K :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.take n o
    (r.1, ⟨r.2, owf_take h n o⟩)

/-- Free `p`, unless it is dead or owned. What its own fields held stays alive and loses its
owner. -/
@[inline] def free (u : OwnMap K) {k : K} (p : Ptr k) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.free p, owf_free h p⟩

/-- Take the object out of own field `o` of `n` and free it. -/
@[inline] def freeAt (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) : OwnMap K :=
  match u.take n o with
  | (q, u') =>
    match q.toOption with
    | some c => u'.free c
    | none => u'

/-- Allocate an object and put it in own field `o` of `n`. -/
@[inline] def allocInto (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnMap K :=
  match u.alloc (target o) init with
  | (c, u') => (c, u'.put n o c)

/-! ### The laws -/

private theorem size (u : OwnMap K) (k : K) : cls k < u.store.s.tabs.size := by
  rw [u.wf.store.size]; exact cls_lt k

private theorem sizep (u : OwnMap K) (k : K) : cls k < u.store.pars.size := by
  rw [u.wf.size]; exact cls_lt k

/-! The slot map's laws, on the owning store. -/

theorem get_set_self (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.set p f v).get p f = v :=
  MemPrim.get_set_self u.store.s p f v h (u.size k)

theorem get_set_other (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) :
    (u.set p f v).get q g = u.get q g :=
  MemPrim.get_set_other u.store.s p q f g v hne (u.size k)

theorem get_dead (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p = false) :
    u.get p f = dflt f :=
  MemPrim.get_dead u.store.s p f h

theorem getA_eq_get (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) :
    u.getA p f h = u.get p f :=
  MemPrim.getA_eq_get u.store.s p f h

theorem alive_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).alive q = u.alive q :=
  MemPrim.alive_set u.store.s p f v q (u.size k)

theorem raw_ne_zero (u : OwnMap K) {k : K} (p : Ptr k) (h : u.alive p) : p.raw ≠ 0 :=
  MemPrim.raw_ne_zero u.wf.store p h

/-! Reading an own field. -/

theorem childA_eq_child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (h : u.alive x) :
    u.childA x o h = u.child x o := by
  unfold childA child OwnStore.childA OwnStore.child
  rw [ite_eq_left (show u.store.s.alive x = true from h)]

/-- What a non-empty own field of a live object holds is alive. -/
theorem alive_child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) {c : Ptr (target o)}
    (hx : u.alive x) (h : (u.child x o).toOption = some c) : u.alive c = true := by
  have hz : u.store.ownW x o ≠ 0 := by
    unfold child OwnStore.child at h
    rw [ite_eq_left (show u.store.s.alive x = true from hx)] at h
    unfold PtrN.toOption at h
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      intro e
      rw [e] at hne
      exact hne rfl
  have hal := OwnStore.alive_child u.store u.wf x o hx hz
  unfold child OwnStore.child at h
  rw [ite_eq_left (show u.store.s.alive x = true from hx)] at h
  unfold PtrN.toOption at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact hal

/-! What each operation leaves alone. -/

theorem child_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (x : Ptr k')
    (o : Own k') : (u.set p f v).child x o = u.child x o :=
  OwnStore.child_set u.store p f v x o (u.size k)

theorem owned_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).owned q = u.owned q :=
  OwnStore.owned_set u.store p f v q

theorem alive_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') : (u.put n o c).alive q = u.alive q :=
  OwnStore.alive_put u.store n o c q (u.size k)

theorem alive_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') :
    (u.take n o).2.alive q = u.alive q :=
  OwnStore.alive_take u.store n o q (u.size k)

theorem get_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (f : Field k') (hq : u.alive q) : (u.put n o c).get q f = u.get q f :=
  OwnStore.get_put u.store n o c q f hq (u.size k)

theorem get_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') (f : Field k')
    (hq : u.alive q) : (u.take n o).2.get q f = u.get q f :=
  OwnStore.get_take u.store n o q f hq (u.size k)

theorem child_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (x : Ptr k') (o' : Own k') (hx : u.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.put n o c).child x o' = u.child x o' :=
  OwnStore.child_put_other u.store n o c x o' hx (u.size k) hne

theorem child_take_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (x : Ptr k')
    (o' : Own k') (hx : u.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.take n o).2.child x o' = u.child x o' :=
  OwnStore.child_take_other u.store n o x o' hx (u.size k) hne

theorem owned_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf c.raw) :
    (u.put n o c).owned q = u.owned q :=
  OwnStore.owned_put_other u.store n o c q (u.sizep (target o)) hne

theorem owned_take_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k')
    (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.store.ownW n o)) :
    (u.take n o).2.owned q = u.owned q :=
  OwnStore.owned_take_other u.store n o q (u.sizep (target o)) hne

/-! `put` and `take` read back. -/

theorem child_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hpc : u.owned c = false)
    (he : (u.child n o).toOption = none) : (u.put n o c).child n o = .of c := by
  refine OwnStore.child_put u.store u.wf n o c hn hc ?_ ?_
  · unfold owned OwnStore.owned at hpc
    simpa using hpc
  · unfold child OwnStore.child at he
    rw [ite_eq_left (show u.store.s.alive n = true from hn)] at he
    unfold PtrN.toOption at he
    split at he
    · rename_i hz
      simpa using hz
    · exact absurd he (by simp)

theorem child_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    (u.take n o).2.child n o = .nil :=
  OwnStore.child_take u.store u.wf n o hn

theorem owned_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hpc : u.owned c = false)
    (he : (u.child n o).toOption = none) : (u.put n o c).owned c = true := by
  refine OwnStore.owned_put_self u.store n o c (u.sizep (target o)) hn hc ?_ ?_
  · unfold owned OwnStore.owned at hpc
    simpa using hpc
  · unfold child OwnStore.child at he
    rw [ite_eq_left (show u.store.s.alive n = true from hn)] at he
    unfold PtrN.toOption at he
    split at he
    · rename_i hz
      simpa using hz
    · exact absurd he (by simp)

/-! `alloc` and `free`. -/

theorem alloc_fresh (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.alive (u.alloc k init).1 ∧ u.alive (u.alloc k init).1 = false ∧
      (u.alloc k init).2.owned (u.alloc k init).1 = false ∧
      (∀ o : Own k, (u.alloc k init).2.child (u.alloc k init).1 o = .nil) ∧
      (∀ f, (u.alloc k init).2.get (u.alloc k init).1 f = init f) := by
  obtain ⟨halive, hbefore, hfields, -⟩ := MemPrim.alloc_fresh u.wf.store k init
  refine ⟨?_, hbefore, OwnStore.owned_alloc_self u.store u.wf k init,
    OwnStore.child_alloc_self u.store u.wf k init, ?_⟩
  · show (u.store.alloc k init).2.s.alive _ = true
    rw [OwnStore.alive_alloc u.store u.wf k init]
    exact halive
  · intro f
    have hwa : Wf (u.store.s.alloc k init).2 := wf_alloc u.wf.store k init
    have hsize' : cls k < ((u.store.s.alloc k init).2).tabs.size := by
      rw [hwa.size]; exact cls_lt k
    show (u.store.alloc k init).2.s.get _ f = init f
    rw [OwnStore.alloc_eq]
    rw [show (u.alloc k init).1 = (u.store.s.alloc k init).1 from by
        show (u.store.alloc k init).1 = _
        rw [OwnStore.alloc_eq], s_setPar,
      get_clearOwns ⟨(u.store.s.alloc k init).2, u.store.pars⟩ (u.store.s.alloc k init).1
        (u.store.s.alloc k init).1 f halive halive hsize']
    exact hfields f

theorem child_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (x : Ptr k') (o' : Own k') (hx : u.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ ((u.alloc k init).1).raw) :
    (u.alloc k init).2.child x o' = u.child x o' :=
  OwnStore.child_alloc_other u.store u.wf k init x o' hx hne

theorem owned_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (hne : cls k' ≠ cls k ∨ slotOf q.raw ≠ slotOf ((u.alloc k init).1).raw) :
    (u.alloc k init).2.owned q = u.owned q :=
  OwnStore.owned_alloc_other u.store u.wf k init q hne

theorem child_free_other (u : OwnMap K) {k k' : K} (p : Ptr k) (x : Ptr k') (o' : Own k')
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) :
    (u.free p).child x o' = u.child x o' :=
  OwnStore.child_free_other u.store u.wf p x o' hne

theorem owned_free_other (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : ∀ o : Own k, u.store.ownW p o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.store.ownW p o))) :
    (u.free p).owned q = u.owned q :=
  OwnStore.owned_free_other u.store u.wf p q hne

/-! ### A live pointer

A pointer together with the proof that it is alive. A walk down a chain of own fields through
these needs no liveness test at run time: the invariant says what a non-empty own field holds is
alive, and `childN` is `childA` with that proof.
-/

structure LivePtr (u : OwnMap K) (k : K) where
  ptr : Ptr k
  alive : u.alive ptr

namespace LivePtr

/-- Build one from a pointer whose liveness is known. -/
@[inline] def of {u : OwnMap K} {k : K} (p : Ptr k) (h : u.alive p) : LivePtr u k := ⟨p, h⟩

end LivePtr

/-- A data field of a live pointer: no liveness check at run time. -/
@[inline] def getL (u : OwnMap K) {k : K} (p : LivePtr u k) (f : Field k) : Ty f :=
  u.getA p.ptr f p.alive

/-- Write a data field of a live pointer. -/
@[inline] def setL (u : OwnMap K) {k : K} (p : LivePtr u k) (f : Field k) (v : Ty f) :
    OwnMap K := u.set p.ptr f v

/-- The object in own field `o` of a live pointer: no liveness check, because what the field
holds is alive whenever the field is not empty. -/
@[inline] def childN (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) : PtrN (target o) :=
  u.childA x.ptr o x.alive

theorem childN_eq_child (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    u.childN x o = u.child x.ptr o := childA_eq_child u x.ptr o x.alive

/-- What `childN` returns is alive when it is not `nil`: this is the invariant, and it is what
makes a walk down an own chain need no checks. -/
theorem alive_childN (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) {c : Ptr (target o)}
    (hc : (u.childN x o).toOption = some c) : u.alive c :=
  alive_child u x.ptr o x.alive (by rw [← childN_eq_child u x o]; exact hc)

/-- `alive_childN` without the `Option`, so that a walk down an own chain allocates nothing. -/
theorem alive_childN' (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k)
    (h : (u.childN x o).raw ≠ 0) :
    u.alive (⟨(u.childN x o).raw⟩ : Ptr (target o)) := by
  refine u.alive_childN x o (c := ⟨(u.childN x o).raw⟩) ?_
  unfold PtrN.toOption
  rw [ite_eq_right (by simpa using h)]

/-- The live pointer in own field `o` of `x`, given that the field is not empty. -/
@[inline] def live (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k)
    (h : (u.childN x o).raw ≠ 0) : LivePtr u (target o) :=
  ⟨⟨(u.childN x o).raw⟩, u.alive_childN' x o h⟩

/-- `childN` as an `Option` of a live pointer. Convenient, but it allocates for `some`; a hot walk
uses `childN` and `alive_childN`. -/
@[inline] def childL (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    Option (LivePtr u (target o)) :=
  match h : (u.childN x o).toOption with
  | none => none
  | some c => some ⟨c, u.alive_childN x o h⟩

/-! ### Carrying a live pointer across an operation

Every operation but `free` leaves a live pointer alive, so these move one to the new store at no
run-time cost: each is the identity on the pointer.
-/

namespace LivePtr
variable {u : OwnMap K} {k : K}

@[inline] def afterSet (p : LivePtr u k) {k' : K} (q : Ptr k') (f : Field k') (v : Ty f) :
    LivePtr (u.set q f v) k :=
  ⟨p.ptr, by rw [OwnMap.alive_set u q f v p.ptr]; exact p.alive⟩

@[inline] def afterPut (p : LivePtr u k) {k' : K} (n : Ptr k') (o : Own k') (c : Ptr (target o)) :
    LivePtr (u.put n o c) k :=
  ⟨p.ptr, by rw [OwnMap.alive_put u n o c p.ptr]; exact p.alive⟩

@[inline] def afterTake (p : LivePtr u k) {k' : K} (n : Ptr k') (o : Own k') :
    LivePtr (u.take n o).2 k :=
  ⟨p.ptr, by rw [OwnMap.alive_take u n o p.ptr]; exact p.alive⟩

@[inline] def afterAlloc (p : LivePtr u k) (k' : K) (init : (f : Field k') → Ty f) :
    LivePtr (u.alloc k' init).2 k :=
  ⟨p.ptr, by
    show (u.alloc k' init).2.store.s.alive p.ptr = true
    rw [show (u.alloc k' init).2.store = (u.store.alloc k' init).2 from rfl,
      OwnStore.alive_alloc u.store u.wf k' init p.ptr,
      alive_alloc_other u.wf.store k' init p.ptr
        (OwnStore.ne_alloc_of_alive u.store u.wf k' init p.ptr p.alive)]
    exact p.alive⟩

/-- Across `free`, only a pointer other than the freed one stays alive. -/
@[inline] def afterFree (p : LivePtr u k) {k' : K} (q : Ptr k')
    (hne : kindIdx k ≠ kindIdx k' ∨ p.ptr.raw ≠ q.raw) : LivePtr (u.free q) k :=
  ⟨p.ptr, by
    show (u.free q).store.s.alive p.ptr = true
    rw [show (u.free q).store = u.store.free q from rfl,
      OwnStore.alive_free u.store q p.ptr hne (u.size k')]
    exact p.alive⟩

end LivePtr

/-- The pointer `alloc` returns is alive. -/
@[inline] def allocL (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    LivePtr (u.alloc k init).2 k × OwnMap K :=
  (⟨(u.alloc k init).1, (u.alloc_fresh k init).1⟩, (u.alloc k init).2)

end OwnMap

end MemPrim
end Bytestore

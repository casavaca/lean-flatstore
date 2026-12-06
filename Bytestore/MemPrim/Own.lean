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

/-- Free `p`, unless it is dead or owned. What its own fields held stays alive and loses its
owner. -/
@[inline] def free (u : OwnStore K) {k : K} (p : Ptr k) : OwnStore K :=
  if u.s.alive p && u.parW p == 0 then
    match clearPars u p (owns k) with
    | ⟨s, pars⟩ => ⟨s.free p, pars⟩
  else u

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

end OwnStore

end MemPrim
end Bytestore

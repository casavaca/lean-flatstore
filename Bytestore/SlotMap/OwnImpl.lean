import Bytestore.SlotMap.Impl
import Bytestore.SlotMap.OwnModel

/-!
# Ownership: the byte implementation

`OwnImpl K` is the byte slot map with one more array: one word per slot holding the back-pointer
of the object in it, the word index of the own field that owns it plus one, or `0`.

Own fields are words of the slot like any other field, so reading one is a plain word read. What
the back-pointers buy is that `put` can tell whether an object already has an owner, and `free`
can tell whether the object it is given is owned.

Every operation takes the record apart before writing, so the arrays are not shared with the
record while they are written.
-/

namespace Bytestore
open Schema OwnSchema

variable {K : Type} [OwnSchema K]

structure OwnImpl (K : Type) [OwnSchema K] where
  s : Impl K
  /-- One word per slot: the owning field's word index plus one, or `0`. -/
  par : ByteArray
  deriving Inhabited

namespace OwnImpl

def empty : OwnImpl K := ⟨Impl.empty, .empty⟩

@[inline] def alive (t : OwnImpl K) {k : K} (p : Ptr k) : Bool := t.s.alive p

@[inline] def get (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) : Ty f := t.s.get p f

@[inline] def getA (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) (h : t.alive p) : Ty f :=
  t.s.getA p f h

@[inline] def set (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnImpl K :=
  match t with
  | ⟨s, par⟩ => ⟨s.set p f v, par⟩

/-- The word of own field `o` of `x`, with no liveness check. Every caller tests `alive` first,
which also tests that the pointer fits a word (`Impl.fitsW`). -/
@[inline] def ownW (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) : UInt64 :=
  rdW t.s.fld (Impl.offU (K := K) x.raw.toUInt64 (oindex o).toUInt64)

@[inline] def parW (t : OwnImpl K) {k : K} (p : Ptr k) : UInt64 :=
  rdW t.par (Impl.slotU p.raw.toUInt64)

@[inline] def owned (t : OwnImpl K) {k : K} (p : Ptr k) : Bool := t.parW p != 0

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) : PtrN (target o) :=
  if t.s.alive x then ⟨(t.ownW x o).toNat⟩ else .nil

/-- The object in own field `o` of a live `x`: no liveness check. -/
@[inline] def childA (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) (_ : t.alive x) :
    PtrN (target o) := ⟨(t.ownW x o).toNat⟩

/-- Empty the own fields `os` of the slot of `r` in the field array. -/
@[specialize] def clearOwnsA (fld : ByteArray) (r : UInt64) {k : K} : List (Own k) → ByteArray
  | [] => fld
  | o :: os => clearOwnsA (wrW fld (Impl.offU (K := K) r (oindex o).toUInt64) 0) r os

/-- Clear the back-pointers of the objects the own fields `os` of the slot of `r` hold. -/
@[specialize] def clearParA (fld : ByteArray) (par : ByteArray) (r : UInt64) {k : K} :
    List (Own k) → ByteArray
  | [] => par
  | o :: os =>
    let w := rdW fld (Impl.offU (K := K) r (oindex o).toUInt64)
    clearParA fld (if w == 0 then par else wrW par (Impl.slotU w) 0) r os

/-- A new object with the given data fields, empty own fields and no owner. -/
@[inline] def alloc (t : OwnImpl K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnImpl K :=
  match t with
  | ⟨s, par⟩ =>
    match Impl.alloc s k init with
    | (p, ⟨hdr, fld, next, head⟩) =>
      let r := p.raw.toUInt64
      let i := Impl.slotU r
      (p, ⟨⟨hdr, clearOwnsA (K := K) fld r (owns k), next, head⟩,
        wrW (growW par (i.toNat + 1)) i 0⟩)

/-- Put `c` in the own field `o` of `n`, unless both are not alive, `c` already has an owner, or
the field is not empty. -/
@[inline] def put (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnImpl K :=
  if t.s.alive n && t.s.alive c && t.parW c == 0 && t.ownW n o == 0 then
    -- The words are taken before the record, so that nothing branches between taking the arrays
    -- apart and writing them: a branch there holds a second reference and every write copies.
    let w := Impl.offU (K := K) n.raw.toUInt64 (oindex o).toUInt64
    let cw := c.raw.toUInt64
    match t with
    | ⟨⟨hdr, fld, next, head⟩, par⟩ =>
      ⟨⟨hdr, wrW fld w cw, next, head⟩, wrW par (Impl.slotU cw) (w + 1)⟩
  else t

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
@[inline] def take (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnImpl K :=
  if t.s.alive n && t.ownW n o != 0 then
    let c := t.ownW n o
    let w := Impl.offU (K := K) n.raw.toUInt64 (oindex o).toUInt64
    match t with
    | ⟨⟨hdr, fld, next, head⟩, par⟩ =>
      (⟨c.toNat⟩, ⟨⟨hdr, wrW fld w 0, next, head⟩, wrW par (Impl.slotU c) 0⟩)
  else (.nil, t)

/-- Free `p` if it is alive and has no owner; the objects its own fields hold stay alive and lose
their owner. -/
@[inline] def free (t : OwnImpl K) {k : K} (p : Ptr k) : OwnImpl K :=
  if t.s.alive p && t.parW p == 0 then
    let r := p.raw.toUInt64
    match t with
    | ⟨s, par⟩ =>
      let fld := s.fld
      ⟨s.free p, clearParA (K := K) fld par r (owns k)⟩
  else t

@[inline] def freeOpt (t : OwnImpl K) {k : K} (q : PtrN k) : OwnImpl K :=
  match q.toOption with
  | some c => t.free c
  | none => t

@[inline] def freeAt (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k) : OwnImpl K :=
  match t.take n o with
  | (q, t) => t.freeOpt q

@[inline] def allocInto (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnImpl K :=
  match t.alloc (target o) init with
  | (c, t) => (c, t.put n o c)

end OwnImpl

end Bytestore

import Bytestore.SlotMap.Impl
import Bytestore.SlotMap.OwnModel

/-!
# Ownership: the byte implementation

`OwnImpl K` is the byte slot map with one more array: one word per slot holding the back-pointer
of the object in it, the word index of the own field that owns it plus one, or `0`.

Each class has its own back-pointer array, indexed by the slot, as its table is. One array for
every class, indexed the way the model indexes its slots (`i * 32 + c`), would leave 31 words
unused per slot and touch 32 times the memory: measured on the ring workload, that cost 86% at
n = 10⁵.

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
  /-- One array per class, one word per slot of that class: the owning field's word index plus
  one, or `0`. -/
  pars : Array ByteArray
  deriving Inhabited

namespace OwnImpl

def empty : OwnImpl K := ⟨Impl.empty, Array.replicate numCls .empty⟩

/-- The back-pointer array of a class. -/
@[inline] def par (t : OwnImpl K) (c : Nat) : ByteArray := t.pars[c]!

/-- Replace the back-pointer array of class `c`; `Array.modify` takes it out of the array first,
so the write is in place. -/
@[inline] def modifyPar (t : OwnImpl K) (c : Nat) (f : ByteArray → ByteArray) : OwnImpl K :=
  match t with
  | ⟨s, pars⟩ => ⟨s, pars.modify c f⟩

@[inline] def alive (t : OwnImpl K) {k : K} (p : Ptr k) : Bool := t.s.alive p

@[inline] def get (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) : Ty f := t.s.get p f

@[inline] def getA (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) (h : t.alive p) : Ty f :=
  t.s.getA p f h

@[inline] def set (t : OwnImpl K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnImpl K :=
  match t with
  | ⟨s, pars⟩ => ⟨s.set p f v, pars⟩

/-- The word of own field `o` of `x`, with no liveness check. Every caller tests `alive` first,
which also tests that the pointer fits a word (`Impl.fitsW`). -/
@[inline] def ownW (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) : UInt64 :=
  rdW (t.s.tab (cls k)).fld (Impl.offU (Impl.widthU k) x.raw.toUInt64 (oindex o).toUInt64)

@[inline] def parW (t : OwnImpl K) {k : K} (p : Ptr k) : UInt64 :=
  rdW (t.par (cls k)) (Impl.slotU p.raw.toUInt64)

@[inline] def owned (t : OwnImpl K) {k : K} (p : Ptr k) : Bool := t.parW p != 0

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) : PtrN (target o) :=
  if t.s.alive x then ⟨(t.ownW x o).toNat⟩ else .nil

/-- The object in own field `o` of a live `x`: no liveness check. -/
@[inline] def childA (t : OwnImpl K) {k : K} (x : Ptr k) (o : Own k) (_ : t.alive x) :
    PtrN (target o) := ⟨(t.ownW x o).toNat⟩

/-- Empty the own fields `os` of the slot of `r` in the field array of their class. -/
@[specialize] def clearOwnsA (fld : ByteArray) (w : UInt64) (r : UInt64) {k : K} :
    List (Own k) → ByteArray
  | [] => fld
  | o :: os => clearOwnsA (wrW fld (Impl.offU w r (oindex o).toUInt64) 0) w r os

/-- Clear the back-pointers of the objects the own fields `os` of the slot of `r` hold. Each one
lives in the array of its own kind's class, so this works on the array of arrays. -/
@[specialize] def clearParA (fld : ByteArray) (pars : Array ByteArray) (w : UInt64) (r : UInt64)
    {k : K} : List (Own k) → Array ByteArray
  | [] => pars
  | o :: os =>
    let c := rdW fld (Impl.offU w r (oindex o).toUInt64)
    clearParA fld
      (if c == 0 then pars
        else pars.modify (cls (target o)) (fun b => wrW b (Impl.slotU c) 0)) w r os

/-- A new object with the given data fields, empty own fields and no owner. -/
@[inline] def alloc (t : OwnImpl K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnImpl K :=
  match t with
  | ⟨s, pars⟩ =>
    match Impl.alloc s k init with
    | (p, s) =>
      let r := p.raw.toUInt64
      let i := Impl.slotU r
      -- The table and the back-pointer array are taken out of their arrays before they are
      -- written, so neither is shared while the write runs.
      match s with
      | ⟨tabs⟩ =>
        match tabs.swapAt! (cls k) Impl.emptyTable with
        | (tb, tabs) =>
          match tb with
          | ⟨hdr, fld, next, head⟩ =>
            match pars.swapAt! (cls k) .empty with
            | (pb, pars) =>
              (p, ⟨⟨tabs.set! (cls k)
                  ⟨hdr, clearOwnsA (K := K) fld (Impl.widthU k) r (owns k), next, head⟩⟩,
                pars.set! (cls k) (wrW (growW pb (i.toNat + 1)) i 0)⟩)

/-- Put `c` in the own field `o` of `n`, unless both are not alive, `c` already has an owner, or
the field is not empty. -/
@[inline] def put (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnImpl K :=
  if t.s.alive n && t.s.alive c && t.parW c == 0 && t.ownW n o == 0 then
    -- The words are taken before the record, so that nothing branches between taking the arrays
    -- apart and writing them: a branch there holds a second reference and every write copies.
    let w := Impl.offU (Impl.widthU k) n.raw.toUInt64 (oindex o).toUInt64
    let ci := Impl.slotU c.raw.toUInt64
    let cw := c.raw.toUInt64
    match t with
    | ⟨s, pars⟩ =>
      (⟨s.modifyTab (cls k) (fun tb => Impl.setW tb w 1 (fun _ => cw)),
        pars.modify (cls (target o)) (fun b => wrW b ci (w + 1))⟩ : OwnImpl K)
  else t

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
@[inline] def take (t : OwnImpl K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnImpl K :=
  if t.s.alive n && t.ownW n o != 0 then
    let c := t.ownW n o
    let w := Impl.offU (Impl.widthU k) n.raw.toUInt64 (oindex o).toUInt64
    let ci := Impl.slotU c
    match t with
    | ⟨s, pars⟩ =>
      (⟨c.toNat⟩,
        (⟨s.modifyTab (cls k) (fun tb => Impl.setW tb w 1 (fun _ => 0)),
          pars.modify (cls (target o)) (fun b => wrW b ci 0)⟩ : OwnImpl K))
  else (.nil, t)

/-- Free `p` if it is alive and has no owner; the objects its own fields hold stay alive and lose
their owner. -/
@[inline] def free (t : OwnImpl K) {k : K} (p : Ptr k) : OwnImpl K :=
  if t.s.alive p && t.parW p == 0 then
    let r := p.raw.toUInt64
    match t with
    | ⟨s, pars⟩ =>
      let fld := (s.tab (cls k)).fld
      ⟨s.free p, clearParA (K := K) fld pars (Impl.widthU k) r (owns k)⟩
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

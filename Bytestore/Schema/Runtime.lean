import Bytestore.SlotMap.Spec

/-!
# What a generated store calls at run time

`slot_schema` emits a store whose byte arrays are record fields, one pair per size class, so that
an access is a projection the compiler borrows. The parts that do not depend on the schema are
here, so that the generated code is short: the liveness test, taking a slot, and freeing one, each
on one class's four components.

None of this needs a proof: it is the run-time side, reached only through the `implemented_by`
wrappers the macro emits, and what those wrappers stand for is stated and proved on `Model`.
`DESIGN.md` lists them under what the library trusts, with the differential tests behind them.
-/

namespace Bytestore.Runtime
open Bytestore Schema

/-- Whether the slot word `r` is live in a class's header array, under kind number `kd`. -/
@[inline] def aliveIn (hdr : ByteArray) (next : UInt64) (kd : Nat) (r : UInt64) : Bool :=
  Impl.slotU r < next && rdW hdr (Impl.slotU r) == mkHdrU kd (Impl.genU r)

/-- One class's four components: the header array, the field array, the first slot never used, and
one more than the head of the free list. -/
structure Cls where
  hdr : ByteArray
  fld : ByteArray
  next : UInt64
  head : UInt64
  deriving Inhabited

/-- Take a slot for an object of kind number `kd` in a class of slot width `w`: the free list
first, then the next fresh slot, growing both arrays. Returns the new object's word.

This aborts at the slot limit exactly as `Impl.claim` does, and for the same reason: reaching it
means the address space is exhausted. -/
@[inline] def claimIn (c : Cls) (kd : Nat) (w : Nat) : UInt64 × Cls :=
  match c with
  | ⟨hdr, fld, next, head⟩ =>
    if head != 0 then
      let i := head - 1
      let h := rdW hdr i
      let g := Impl.genHU h + 1
      (Impl.mkRawU i g, ⟨wrW hdr i (mkHdrU kd g), fld, next, linkOfU h⟩)
    else if next ≥ Impl.slotLimitU then abortOutOfMemory ()
    else
      let hdr := growW hdr (next.toNat + 1)
      let fld := growW fld ((next.toNat + 1) * w)
      let g := Impl.genHU (rdW hdr next) + 1
      (Impl.mkRawU next g, ⟨wrW hdr next (mkHdrU kd g), fld, next + 1, 0⟩)

/-- Mark the slot of `r` dead and push it on the class's free list; a slot at its last generation
is retired instead and stays off the list. -/
@[inline] def freeIn (c : Cls) (r : UInt64) : Cls :=
  match c with
  | ⟨hdr, fld, next, head⟩ =>
    if Impl.genU r < Impl.maxGenU then
      ⟨wrW hdr (Impl.slotU r) (deadHdrU (Impl.genU r) + linkBitsU head), fld, next,
        Impl.slotU r + 1⟩
    else ⟨wrW hdr (Impl.slotU r) (deadHdrU (Impl.genU r)), fld, next, head⟩

/-- The word index of word `i` of the field at `idx` of the slot of `r`, in a class of width `w`.
Every argument but `r` is a literal in the generated code, so this is a shift and an add. -/
@[inline] def offIn (w idx : Nat) (r : UInt64) (i : Nat) : UInt64 :=
  Impl.slotU r * w.toUInt64 + (idx + i).toUInt64

/-- One class's components in an owning store: the four of `Cls`, and one back-pointer word per
slot — the word index of the own field that owns the object in it, plus one, or `0`. -/
structure OCls where
  hdr : ByteArray
  fld : ByteArray
  par : ByteArray
  next : UInt64
  head : UInt64
  deriving Inhabited

/-- Take a slot in an owning store: the slot, then the back-pointer word cleared. The own fields
themselves are cleared by the generated code, which knows their offsets. -/
@[inline] def oclaimIn (c : OCls) (kd : Nat) (w : Nat) : UInt64 × OCls :=
  match c with
  | ⟨hdr, fld, par, next, head⟩ =>
    match claimIn ⟨hdr, fld, next, head⟩ kd w with
    | (r, ⟨hdr, fld, next, head⟩) =>
      let i := Impl.slotU r
      ⟨r, ⟨hdr, fld, wrW (growW par (i.toNat + 1)) i 0, next, head⟩⟩

/-- Whether the object at `r` has an owner. -/
@[inline] def ownedIn (par : ByteArray) (r : UInt64) : Bool := rdW par (Impl.slotU r) != 0

end Bytestore.Runtime

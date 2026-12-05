import Bytestore.Mem
import Bytestore.SlotMap.Schema

/-!
# The byte implementation

`Impl K` keeps the same words as the model, but in two byte arrays: one header word per slot, and
`width` field words per slot. Both grow through `growW`, which writes only the words it adds.
Slot numbers, generations and offsets are `UInt64`, so a field access is a shift and an add rather
than `Nat` arithmetic.

`alloc` aborts the process when the store would need slot `2^43`: a slot takes at least 16 bytes,
and a process has `2^47` bytes of address space, so that point is only reached when memory is
exhausted anyway. Lean's own runtime aborts the same way when an array capacity cannot be
represented.

Every operation takes its argument apart before writing, so the record does not hold a reference
to the array while the write runs: otherwise every write would copy the array.
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

structure Impl (K : Type) [Schema K] where
  hdr : ByteArray
  fld : ByteArray
  /-- The first slot never used. -/
  next : UInt64
  freeList : List UInt64
  deriving Inhabited

namespace Impl

/-- `2^43`, the number of slots a process can hold. -/
def slotLimitU : UInt64 := 8796093022208

/-- The last generation a slot is used under. -/
def maxGenU : UInt64 := 1048575

@[inline] def widthU : UInt64 := (width K).toUInt64

/-- The byte array index of field word `j` of the slot of pointer `r`.

The slot and generation are taken apart with `/` and `%` by `2^20`, and the header's generation
with `/ 2^32`, rather than with shifts and masks: the compiler emits the same shift and mask for
an unsigned division by a power of two, and `omega` can prove the lemmas `Refine.lean` needs. -/
@[inline] def offU (r : UInt64) (j : UInt64) : UInt64 := (r / 1048576) * widthU (K := K) + j

@[inline] def slotU (r : UInt64) : UInt64 := r / 1048576
@[inline] def genU (r : UInt64) : UInt64 := r % 1048576
@[inline] def mkRawU (s g : UInt64) : UInt64 := s * 1048576 + g
/-- The generation in a header word. -/
@[inline] def genHU (h : UInt64) : UInt64 := h / 4294967296

@[inline] def aliveRawU (s : Impl K) (kd : Nat) (r : UInt64) : Bool :=
  slotU r < s.next && rdW s.hdr (slotU r) == mkHdrU kd (genU r)

def empty : Impl K := ⟨.empty, .empty, 0, []⟩

@[inline] def alive (s : Impl K) {k : K} (p : Ptr k) : Bool :=
  s.aliveRawU (kindIdx k) p.raw.toUInt64

@[inline] def get (s : Impl K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if s.aliveRawU (kindIdx k) p.raw.toUInt64 then
    (codec f).decW (rdW s.fld (offU (K := K) p.raw.toUInt64 (index f).toUInt64))
  else dflt f

@[inline] def getA (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (_ : s.alive p) : Ty f :=
  (codec f).decW (rdW s.fld (offU (K := K) p.raw.toUInt64 (index f).toUInt64))

/-- Write the word at field index `o`. The record is taken apart first. -/
@[inline] def setW (s : Impl K) (o w : UInt64) : Impl K :=
  match s with
  | ⟨hdr, fld, next, freeList⟩ => ⟨hdr, wrW fld o w, next, freeList⟩

@[inline] def set (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Impl K :=
  if s.aliveRawU (kindIdx k) p.raw.toUInt64 then
    s.setW (offU (K := K) p.raw.toUInt64 (index f).toUInt64) ((codec f).encW v)
  else s

@[simp] theorem hdr_setW (s : Impl K) (o w : UInt64) : (s.setW o w).hdr = s.hdr := by cases s; rfl
@[simp] theorem fld_setW (s : Impl K) (o w : UInt64) : (s.setW o w).fld = wrW s.fld o w := by
  cases s; rfl
@[simp] theorem next_setW (s : Impl K) (o w : UInt64) : (s.setW o w).next = s.next := by cases s; rfl
@[simp] theorem freeList_setW (s : Impl K) (o w : UInt64) :
    (s.setW o w).freeList = s.freeList := by cases s; rfl

/-- Take a slot, mark it live under a new generation, and return its pointer. -/
@[inline] def claim (s : Impl K) (k : K) : UInt64 × Impl K :=
  match s with
  | ⟨hdr, fld, next, freeList⟩ =>
    match freeList with
    | i :: rest =>
      let g := genHU (rdW hdr i) + 1
      (mkRawU i g, ⟨wrW hdr i (mkHdrU (kindIdx k) g), fld, next, rest⟩)
    | [] =>
      if next ≥ slotLimitU then abortOutOfMemory ()
      else
        let hdr := growW hdr (next.toNat + 1)
        let fld := growW fld ((next.toNat + 1) * width K)
        let g := genHU (rdW hdr next) + 1
        (mkRawU next g, ⟨wrW hdr next (mkHdrU (kindIdx k) g), fld, next + 1, []⟩)

/-- Write the initial field words of the slot of `r` into the field array.

It works on the array rather than on the record, so that the record is not rebuilt once per
field. The field here is a loop variable, so its codec is called through the schema's dictionary;
it calls `enc`, whose `Nat` result is an unboxed scalar below `2^63`, rather than `encW`, whose
`UInt64` result would be allocated on the heap for every field. The two agree below `2^64`
(`Codec.encW_eq`). -/
@[specialize] def initFields (fld : ByteArray) (r : UInt64) {k : K} (init : (f : Field k) → Ty f) :
    List (Field k) → ByteArray
  | [] => fld
  | f :: fs =>
    initFields (wrW fld (offU (K := K) r (index f).toUInt64) ((codec f).enc (init f)).toUInt64)
      r init fs

@[inline] def alloc (s : Impl K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Impl K :=
  match s.claim k with
  | (r, ⟨hdr, fld, next, freeList⟩) =>
    (⟨r.toNat⟩, ⟨hdr, initFields (K := K) fld r init (fields k), next, freeList⟩)

/-- Mark the slot dead; return it to the free list unless this was its last generation. -/
@[inline] def freeAt (s : Impl K) (r : UInt64) : Impl K :=
  match s with
  | ⟨hdr, fld, next, freeList⟩ =>
    ⟨wrW hdr (slotU r) (deadHdrU (genU r)), fld, next,
      if genU r < maxGenU then slotU r :: freeList else freeList⟩

@[inline] def free (s : Impl K) {k : K} (p : Ptr k) : Impl K :=
  if s.aliveRawU (kindIdx k) p.raw.toUInt64 then s.freeAt p.raw.toUInt64 else s

end Impl

end Bytestore

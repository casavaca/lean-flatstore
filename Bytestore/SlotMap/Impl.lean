import Bytestore.Mem
import Bytestore.SlotMap.Schema

/-!
# The byte implementation

`Impl K` keeps the same words as the model, but in two byte arrays: one header word per slot, and
`width` field words per slot. Both grow through `growW`, which writes only the words it adds.
Slot numbers, generations and offsets are `UInt64`, so a field access is a shift and an add rather
than `Nat` arithmetic.

Freed slots form a list threaded through their dead headers: the store keeps the head, and each
dead header keeps the link to the next slot in the bits a live header uses for the kind. Freeing
and reusing a slot therefore allocates nothing.

`alloc` aborts the process when the store would need slot `2^43 - 1`: a slot takes at least 16
bytes, and a process has `2^47` bytes of address space, so that point is only reached when memory
is exhausted anyway. Lean's own runtime aborts the same way when an array capacity cannot be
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
  /-- One more than the first slot of the free list, or `0` when the list is empty. Each slot on
  the list keeps the link to the next one in its dead header (`linkBitsU`), so freeing and
  reusing a slot allocates nothing. -/
  freeHead : UInt64
  deriving Inhabited

namespace Impl

/-- `2^43 - 1`, the number of slots a store holds. A process has room for fewer than `2^43` slots
of a kind with at least one field — 16 bytes each in `2^47` bytes of address space — and one less
keeps every free-list link, a slot number plus one, below `2^43`. -/
def slotLimitU : UInt64 := 8796093022207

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
/-- The generation in a header word: bits 32 to 51. -/
@[inline] def genHU (h : UInt64) : UInt64 := h / 4294967296 % 1048576

/-- Whether `p.raw` fits a word, so that `p.raw.toUInt64` is `p.raw` itself. `Ptr` holds an
unbounded `Nat` and `Ptr.mk` is public, so a pointer larger than a word can be handed to any
operation; `alive` below tests this first, and every operation that uses a pointer's word tests
`alive` first, so a pointer that would be truncated is dead everywhere instead.

The bound is written `≤ 2^63 - 1` rather than `< 2^63`: `2^63 - 1` is the largest `Nat` the
runtime keeps as a scalar, so the comparison is a machine comparison, while `2^63` is a heap
number and comparing against it calls into GMP. -/
@[inline] def fitsW {k : K} (p : Ptr k) : Bool := p.raw ≤ 9223372036854775807

omit [Schema K] in
@[simp] theorem toNat_toUInt64 {k : K} (p : Ptr k) (h : fitsW p) : (p.raw.toUInt64).toNat = p.raw :=
  by
  have : p.raw < 2 ^ 64 := by
    have := (decide_eq_true_iff).mp h
    omega
  simpa using Nat.mod_eq_of_lt this

omit [Schema K] in
theorem fitsW_eq_false {k : K} (p : Ptr k) (h : ¬ p.raw < 2 ^ 63) : fitsW p = false := by
  simp only [fitsW, decide_eq_false_iff_not]
  omega

omit [Schema K] in
theorem fitsW_of_lt {k : K} (p : Ptr k) (h : p.raw < 2 ^ 63) : fitsW p := by
  simp only [fitsW, decide_eq_true_iff]
  omega

@[inline] def aliveRawU (s : Impl K) (kd : Nat) (r : UInt64) : Bool :=
  slotU r < s.next && rdW s.hdr (slotU r) == mkHdrU kd (genU r)

def empty : Impl K := ⟨.empty, .empty, 0, 0⟩

/-- Whether `p` points at a live object. A pointer too large for a word is dead. -/
@[inline] def alive (s : Impl K) {k : K} (p : Ptr k) : Bool :=
  fitsW p && s.aliveRawU (kindIdx k) p.raw.toUInt64

/-- The words of field `f` of the object whose word is `r`. -/
@[inline] def readF (fld : ByteArray) (r : UInt64) {k : K} (f : Field k) :
    Fin (codec f).words → UInt64 :=
  let o := offU (K := K) r (index f).toUInt64
  fun i => rdW fld (o + i.val.toUInt64)

@[inline] def get (s : Impl K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if s.alive p then (codec f).decW (readF (K := K) s.fld p.raw.toUInt64 f) else dflt f

/-- `get` for a pointer known to be alive. The word is `p.raw.toUInt64` with no test: `alive`
holds, so `p.raw` fits a word. -/
@[inline] def getA (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (_ : s.alive p) : Ty f :=
  (codec f).decW (readF (K := K) s.fld p.raw.toUInt64 f)

/-- Write `n` words from field index `o` on. The record is taken apart first. -/
@[inline] def setW (s : Impl K) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) : Impl K :=
  match s with
  | ⟨hdr, fld, next, head⟩ => ⟨hdr, wrWs fld o n ws, next, head⟩

@[inline] def set (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Impl K :=
  if s.alive p then
    s.setW (offU (K := K) p.raw.toUInt64 (index f).toUInt64) (codec f).words ((codec f).encW v)
  else s

@[simp] theorem hdr_setW (s : Impl K) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (s.setW o n ws).hdr = s.hdr := by cases s; rfl
@[simp] theorem fld_setW (s : Impl K) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (s.setW o n ws).fld = wrWs s.fld o n ws := by cases s; rfl
@[simp] theorem next_setW (s : Impl K) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (s.setW o n ws).next = s.next := by cases s; rfl
@[simp] theorem freeHead_setW (s : Impl K) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (s.setW o n ws).freeHead = s.freeHead := by cases s; rfl

/-- Take a slot, mark it live under a new generation, and return its pointer. A slot from the
free list carries the link to the rest of the list in its dead header. -/
@[inline] def claim (s : Impl K) (k : K) : UInt64 × Impl K :=
  match s with
  | ⟨hdr, fld, next, head⟩ =>
    if head != 0 then
      let i := head - 1
      let h := rdW hdr i
      let g := genHU h + 1
      (mkRawU i g, ⟨wrW hdr i (mkHdrU (kindIdx k) g), fld, next, linkOfU h⟩)
    else if next ≥ slotLimitU then abortOutOfMemory ()
    else
      let hdr := growW hdr (next.toNat + 1)
      let fld := growW fld ((next.toNat + 1) * width K)
      let g := genHU (rdW hdr next) + 1
      (mkRawU next g, ⟨wrW hdr next (mkHdrU (kindIdx k) g), fld, next + 1, 0⟩)

/-- The word of a field's `Nat` encoding: `ptrWord` for a pointer field, so that a pointer too
wide for a word aborts rather than being truncated. -/
@[inline] def word {k : K} (f : Field k) (n : Nat) : UInt64 :=
  if (codec f).wide then ptrWord n else n.toUInt64

/-- Write the initial field words of the slot of `r` into the field array.

It works on the array rather than on the record, so that the record is not rebuilt once per
field. It encodes with `encN`, the model's encoding, and converts: a `Nat` below `2^63` is an
unboxed scalar, whereas going through `encW` would box each word, because the codec is reached
through the schema's dictionary. The two encodings agree below `2^64` (`FieldCodec.encW_eq`), and
`word` aborts on a pointer at or above `2^63`. -/
@[specialize] def initFields (fld : ByteArray) (r : UInt64) {k : K} (init : (f : Field k) → Ty f) :
    List (Field k) → ByteArray
  | [] => fld
  | f :: fs =>
    initFields (wrWs fld (offU (K := K) r (index f).toUInt64) (codec f).words
      fun i => word f ((codec f).encN (init f) i)) r init fs

@[inline] def alloc (s : Impl K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Impl K :=
  match s.claim k with
  | (r, ⟨hdr, fld, next, head⟩) =>
    (⟨r.toNat⟩, ⟨hdr, initFields (K := K) fld r init (fields k), next, head⟩)

/-- Mark the slot dead and push it on the free list, linking the old head into its header;
a slot at its last generation is retired instead and stays off the list. -/
@[inline] def freeAt (s : Impl K) (r : UInt64) : Impl K :=
  match s with
  | ⟨hdr, fld, next, head⟩ =>
    if genU r < maxGenU then
      ⟨wrW hdr (slotU r) (deadHdrU (genU r) + linkBitsU head), fld, next, slotU r + 1⟩
    else ⟨wrW hdr (slotU r) (deadHdrU (genU r)), fld, next, head⟩

@[inline] def free (s : Impl K) {k : K} (p : Ptr k) : Impl K :=
  if s.alive p then s.freeAt p.raw.toUInt64 else s

end Impl

end Bytestore

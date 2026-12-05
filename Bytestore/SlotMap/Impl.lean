import Bytestore.Mem
import Bytestore.SlotMap.Schema

/-!
# The byte implementation

The slots of one size class live in one `Table`: a byte array of header words, one per slot, and a
byte array of field words, the class's slot width per slot. Both grow through `growW`, which writes
only the words it adds. Slot numbers, generations and offsets are `UInt64`, so a field access is a
shift and an add rather than `Nat` arithmetic.

`Impl K` holds one table per class, so a kind pays for its own fields and not for the widest
kind's. The class of a kind is a literal at every call site that `get` and `set` are inlined into,
so reaching the table is one load.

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

/-- The slots of one size class. -/
structure Table where
  hdr : ByteArray
  fld : ByteArray
  /-- The first slot never used. -/
  next : UInt64
  /-- One more than the first slot of the free list, or `0` when the list is empty. Each slot on
  the list keeps the link to the next one in its dead header (`linkBitsU`), so freeing and
  reusing a slot allocates nothing. -/
  freeHead : UInt64
  deriving Inhabited

/-- The number of size classes; `Schema.cls_lt` bounds every class by it. -/
def numCls : Nat := 32

structure Impl (K : Type) [Schema K] where
  /-- One table per class, `numCls` of them. -/
  tabs : Array Table
  deriving Inhabited

namespace Impl

/-- `2^43 - 1`, the number of slots a store holds. A process has room for fewer than `2^43` slots
of a kind with at least one field — 16 bytes each in `2^47` bytes of address space — and one less
keeps every free-list link, a slot number plus one, below `2^43`. -/
def slotLimitU : UInt64 := 8796093022207

/-- The last generation a slot is used under. -/
def maxGenU : UInt64 := 1048575

/-- The slot width of a kind's class, as a word. -/
@[inline] def widthU (k : K) : UInt64 := (slotWidth k).toUInt64

/-- The byte array index of field word `j` of the slot of pointer `r`.

The slot and generation are taken apart with `/` and `%` by `2^20`, and the header's generation
with `/ 2^32`, rather than with shifts and masks: the compiler emits the same shift and mask for
an unsigned division by a power of two, and `omega` can prove the lemmas `Refine.lean` needs. -/
@[inline] def offU (w : UInt64) (r : UInt64) (j : UInt64) : UInt64 := (r / 1048576) * w + j

@[inline] def slotU (r : UInt64) : UInt64 := r / 1048576
@[inline] def genU (r : UInt64) : UInt64 := r % 1048576
@[inline] def mkRawU (s g : UInt64) : UInt64 := s * 1048576 + g
/-- The generation in a header word: bits 32 to 51. -/
@[inline] def genHU (h : UInt64) : UInt64 := h / 4294967296 % 1048576

/-- The generation survives the link in a dead header: the link uses bits 1 to 31 and 52 to 63,
and the generation bits 32 to 51. -/
theorem genHU_deadLink {g l : UInt64} (hg : g.toNat < 1048576) (hl : l.toNat < 2 ^ 43) :
    genHU (deadHdrU g + linkBitsU l) = g := by
  have h := toNat_deadLink hg hl
  generalize deadHdrU g + linkBitsU l = x at h ⊢
  unfold genHU
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, h]
  omega

theorem genHU_deadHdrU {g : UInt64} (hg : g.toNat < 1048576) : genHU (deadHdrU g) = g := by
  have h : deadHdrU g = deadHdrU g + linkBitsU 0 := by
    have hz : linkBitsU 0 = 0 := by unfold linkBitsU; u64_omega
    rw [hz, UInt64.add_zero]
  rw [h, genHU_deadLink hg (by simp)]

@[simp] theorem genHU_zero : genHU 0 = 0 := by unfold genHU; u64_omega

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

@[inline] def aliveRawU (t : Table) (kd : Nat) (r : UInt64) : Bool :=
  slotU r < t.next && rdW t.hdr (slotU r) == mkHdrU kd (genU r)

def emptyTable : Table := ⟨.empty, .empty, 0, 0⟩

def empty : Impl K := ⟨Array.replicate numCls emptyTable⟩

/-- The table of class `c`. -/
@[inline] def tab (s : Impl K) (c : Nat) : Table := s.tabs[c]!

/-- Replace the table of class `c` by `f` applied to it. `Array.modify` takes the table out of the
array before `f` runs, so the byte arrays inside it are not shared and the write is in place. -/
@[inline] def modifyTab (s : Impl K) (c : Nat) (f : Table → Table) : Impl K :=
  match s with
  | ⟨tabs⟩ => ⟨tabs.modify c f⟩

/-- Whether `p` points at a live object. A pointer too large for a word is dead. -/
@[inline] def alive (s : Impl K) {k : K} (p : Ptr k) : Bool :=
  fitsW p && aliveRawU (s.tab (cls k)) (kindIdx k) p.raw.toUInt64

/-- The words of field `f` of the object whose word is `r`, in a table of slot width `w`. -/
@[inline] def readF (fld : ByteArray) (w : UInt64) (r : UInt64) {k : K} (f : Field k) :
    Fin (codec f).words → UInt64 :=
  let o := offU w r (index f).toUInt64
  fun i => rdW fld (o + i.val.toUInt64)

@[inline] def get (s : Impl K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if s.alive p then
    (codec f).decW (readF (s.tab (cls k)).fld (widthU k) p.raw.toUInt64 f)
  else dflt f

/-- `get` for a pointer known to be alive. The word is `p.raw.toUInt64` with no test: `alive`
holds, so `p.raw` fits a word. -/
@[inline] def getA (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (_ : s.alive p) : Ty f :=
  (codec f).decW (readF (s.tab (cls k)).fld (widthU k) p.raw.toUInt64 f)

/-- Write `n` words from field index `o` on. The record is taken apart first. -/
@[inline] def setW (t : Table) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) : Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ => ⟨hdr, wrWs fld o n ws, next, head⟩

@[inline] def set (s : Impl K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Impl K :=
  if s.alive p then
    s.modifyTab (cls k) fun t =>
      setW t (offU (widthU k) p.raw.toUInt64 (index f).toUInt64) (codec f).words ((codec f).encW v)
  else s

@[simp] theorem hdr_setW (t : Table) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (setW t o n ws).hdr = t.hdr := by cases t; rfl
@[simp] theorem fld_setW (t : Table) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (setW t o n ws).fld = wrWs t.fld o n ws := by cases t; rfl
@[simp] theorem next_setW (t : Table) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (setW t o n ws).next = t.next := by cases t; rfl
@[simp] theorem freeHead_setW (t : Table) (o : UInt64) (n : Nat) (ws : Fin n → UInt64) :
    (setW t o n ws).freeHead = t.freeHead := by cases t; rfl

/-- Take a slot, mark it live under a new generation, and return its pointer. A slot from the
free list carries the link to the rest of the list in its dead header. -/
@[inline] def claim (t : Table) (kd : Nat) (w : Nat) : UInt64 × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if head != 0 then
      let i := head - 1
      let h := rdW hdr i
      let g := genHU h + 1
      (mkRawU i g, ⟨wrW hdr i (mkHdrU kd g), fld, next, linkOfU h⟩)
    else if next ≥ slotLimitU then abortOutOfMemory ()
    else
      let hdr := growW hdr (next.toNat + 1)
      let fld := growW fld ((next.toNat + 1) * w)
      let g := genHU (rdW hdr next) + 1
      (mkRawU next g, ⟨wrW hdr next (mkHdrU kd g), fld, next + 1, 0⟩)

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
@[specialize] def initFields (fld : ByteArray) (w : UInt64) (r : UInt64) {k : K}
    (init : (f : Field k) → Ty f) : List (Field k) → ByteArray
  | [] => fld
  | f :: fs =>
    initFields (wrWs fld (offU w r (index f).toUInt64) (codec f).words
      fun i => word f ((codec f).encN (init f) i)) w r init fs

@[inline] def alloc (s : Impl K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Impl K :=
  match s with
  | ⟨tabs⟩ =>
    -- The table is taken out of the array before it is written, so nothing is shared.
    match tabs.swapAt! (cls k) emptyTable with
    | (t, tabs) =>
      match claim t (kindIdx k) (slotWidth k) with
      | (r, ⟨hdr, fld, next, head⟩) =>
        (⟨r.toNat⟩,
          ⟨tabs.set! (cls k)
            ⟨hdr, initFields (K := K) fld (widthU k) r init (fields k), next, head⟩⟩)

/-- Mark the slot dead and push it on the free list, linking the old head into its header;
a slot at its last generation is retired instead and stays off the list. -/
@[inline] def freeAt (t : Table) (r : UInt64) : Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if genU r < maxGenU then
      ⟨wrW hdr (slotU r) (deadHdrU (genU r) + linkBitsU head), fld, next, slotU r + 1⟩
    else ⟨wrW hdr (slotU r) (deadHdrU (genU r)), fld, next, head⟩

@[inline] def free (s : Impl K) {k : K} (p : Ptr k) : Impl K :=
  if s.alive p then s.modifyTab (cls k) (freeAt · p.raw.toUInt64) else s

end Impl

end Bytestore

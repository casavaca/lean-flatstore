import Bytestore.MemPrim.Bits
import Bytestore.Schema.Class

/-!
# The slot map, written once

One definition per operation, in `Nat` arithmetic on `Mem`, with the layout a machine uses: per
size class a header memory of one word per slot and a field memory of `slotWidth` words per slot,
slots contiguous. This is both what runs and what the laws of `Spec.lean` are proved about: there
is no second definition and no refinement.

The schema comes from `SlotMap/Schema.lean` unchanged — kinds, fields, field codecs, size classes
and slot widths are the same as the two-level version uses.
-/

namespace Bytestore
namespace MemPrim
open Schema

variable {K : Type} [Schema K]

/-- One class's table. `next` is the first slot never used; `freeHead` is the first free slot plus
one, or `0` when the free list is empty. -/
structure Table where
  hdr : Mem
  fld : Mem
  next : Nat
  freeHead : Nat

/-- A table with no slots. -/
def Table.empty : Table := ⟨Mem.empty, Mem.empty, 0, 0⟩

instance : Inhabited Table := ⟨Table.empty⟩

/-- How many size classes there are, as `Schema.cls` numbers them. -/
def numCls : Nat := 32

/-- The size class of `k` as an index into a store's tables. Every schema proves `cls k < 32`
(`Schema.cls_lt`), so the index carries its own bound and a table access needs neither a bounds
check at run time nor a hypothesis in a statement. -/
@[inline] def clsIdx (k : K) : Fin numCls := ⟨cls k, cls_lt k⟩

/-- Two kinds in one class have the same index, and conversely. -/
theorem clsIdx_of_cls {k k' : K} (h : cls k = cls k') : clsIdx k = clsIdx k' := Fin.ext h

theorem cls_of_clsIdx {k k' : K} (h : clsIdx k = clsIdx k') : cls k = cls k' :=
  congrArg Fin.val h

/-- `Schema.slotWidth_cls` on indices: one class, one slot width. -/
theorem slotWidth_clsIdx {k k' : K} (h : clsIdx k = clsIdx k') : slotWidth k = slotWidth k' :=
  slotWidth_cls (cls_of_clsIdx h)

/-- A slot map: one table per size class. The number of tables is in the type, so reading a class's
table is an array read with no bounds check and no panic branch. -/
structure Store (K : Type) [Schema K] where
  tabs : Vector Table numCls

/-- A slot map with no objects. -/
def Store.empty : Store K := ⟨Vector.replicate numCls Table.empty⟩

instance : Inhabited (Store K) := ⟨Store.empty⟩

@[inline] def Store.tab (st : Store K) (c : Fin numCls) : Table := st.tabs[c.val]

/-- Replace the table of class `c`. The table is swapped out of the vector before `f` runs, so the
memories inside it are not shared and the write is in place. -/
@[inline] def Store.modifyTab (st : Store K) (c : Fin numCls) (f : Table → Table) : Store K :=
  match st with
  | ⟨tabs⟩ =>
    match tabs.swapAt c.val Table.empty c.isLt with
    | (t, tabs) => ⟨tabs.set c.val (f t) c.isLt⟩

/-! ## Reading -/

/-- The header word a live slot of kind number `kd` at the generation of `r` holds.

Built in one machine word and converted once, which is what `hdrAt_eq` says. Both parts fit a
word whatever `r` is: `% 2 ^ 19` bounds the generation, and the kind number is below `2^31` — the
bound every schema proves as `kindIdx_lt` — which the guard tests. The guard is written as a shift
against a small power because a `Nat` constant of `2^31` or more is not a tagged constant but a
heap value with a once-check, which would cost more than it saves. -/
@[inline] def hdrAt (kd r : Nat) : Nat :=
  if kd >>> 20 < 2 ^ 11 then
    (1 + 2 * (r.toUInt64 % (2 ^ 19 : Nat).toUInt64) + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64).toNat
  else mkHdr kd (genOf r)

theorem hdrAt_eq (kd r : Nat) : hdrAt kd r = mkHdr kd (genOf r) := by
  unfold hdrAt
  split
  case isFalse => rfl
  case isTrue h =>
    have hkd : kd < 2 ^ 31 := by omega
    simp only [genOf_eq]; unfold mkHdr
    u64_omega

/-- Whether slot `slotOf r` of this table holds an object of kind number `kd` at `r`'s
generation. A pointer whose slot was never used reads a zero header, which is not alive. -/
@[inline] def aliveRaw (t : Table) (kd r : Nat) : Bool :=
  t.hdr.read (slotOf r) == hdrAt kd r

theorem aliveRaw_eq (t : Table) (kd r : Nat) :
    aliveRaw t kd r = (t.hdr.read (slotOf r) == mkHdr kd (genOf r)) := by
  unfold aliveRaw
  rw [hdrAt_eq]

/-- Whether `p` points at a live object. -/
@[inline] def Store.alive (st : Store K) {k : K} (p : Ptr k) : Bool :=
  aliveRaw (st.tab (clsIdx k)) (kindIdx k) p.raw

/-- The address of the first word of the slot of `r` in a table of slot width `w`.

Every address in that slot is this plus a field's index, so a run of field accesses computes it
once rather than once per field: that is a shift and a multiply saved per field. -/
@[inline] def slotBase (w r : Nat) : Nat := slotOf r * w

theorem slotBase_eq (w r : Nat) : slotBase w r = slotOf r * w := rfl

/-- The address of word `j` of the slot of `r`. -/
@[inline] def off (w r j : Nat) : Nat := slotBase w r + j

/-- The words of field `f` of the object `r`, as the memory holds them.

The words are the codec's `Nat` words, not its `UInt64` words: a pointer field holds a whole `Nat`
and so reads back the pointer that was written, whatever its size, which is what lets the laws
below hold with no bound on a field's value. -/
@[inline] def readF (t : Table) (base : Nat) {k : K} (f : Field k) : Fin (codec f).words → Nat :=
  fun i => t.fld.read (base + (index f + i))

/-- The words of field `f` of the object at `base`, as machine words.

A field whose type is not `wide` — every type but a pointer's — is read back from the low 64 bits
of its words alone, which `FieldCodec.decN_mod` states, so reading those words as words and
decoding with `decW` gives the same value as reading them as `Nat`s and decoding with `decN`.
`readFU_eq` is that equality. It holds for every memory, with no bound on what the words hold:
the two sides agree because `decN` of a non-wide codec factors through `% 2 ^ 64`. -/
@[inline] def readFU (t : Table) (base : Nat) {k : K} (f : Field k) :
    Fin (codec f).words → UInt64 :=
  fun i => t.fld.readU64 (base + (index f + i))

theorem readFU_eq (t : Table) (base : Nat) {k : K} (f : Field k)
    (hw : (codec f).wide = false) :
    (codec f).decW (readFU t base f) = (codec f).decN (readF t base f) := by
  rw [(codec f).decW_eq, (codec f).decN_mod hw (readF t base f)]
  congr 1

/-- The value of field `f` of the object at `base`: as words when the type is not `wide`, which
is every type but a pointer's, and as `Nat`s when it is. -/
@[inline] def valAt (t : Table) (base : Nat) {k : K} (f : Field k) : Ty f :=
  if _hw : (codec f).wide = false then (codec f).decW (readFU t base f)
  else (codec f).decN (readF t base f)

theorem valAt_eq (t : Table) (base : Nat) {k : K} (f : Field k) :
    valAt t base f = (codec f).decN (readF t base f) := by
  unfold valAt
  split
  case isTrue hw => exact readFU_eq t base f hw
  case isFalse => rfl

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[inline] def Store.get (st : Store K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if st.alive p then valAt (st.tab (clsIdx k)) (slotBase (slotWidth k) p.raw) f
  else dflt f

theorem Store.get_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) :
    st.get p f =
      if st.alive p then (codec f).decN (readF (st.tab (clsIdx k)) (slotBase (slotWidth k) p.raw) f)
      else dflt f := by
  unfold Store.get
  rw [valAt_eq]

/-- `get` for a pointer known to be alive: it does not test liveness. -/
@[inline] def Store.getA (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (_h : st.alive p) : Ty f :=
  valAt (st.tab (clsIdx k)) (slotBase (slotWidth k) p.raw) f

theorem Store.getA_eq (st : Store K) {k : K} (p : Ptr k) (f : Field k) (h : st.alive p) :
    st.getA p f h = (codec f).decN (readF (st.tab (clsIdx k)) (slotBase (slotWidth k) p.raw) f) := by
  unfold Store.getA
  rw [valAt_eq]

/-! ## Writing -/

/-- One word of a field.

A field whose words can reach `2^64` — only a pointer's can — goes in as a `Nat`, which is
stored as it is even when it no longer fits a word, rather than as a truncated pointer that reads
back as another one. Every other word goes in as the word itself, a `UInt64` that is the same
`Nat`. -/
@[inline] def writeOne (m : Mem) (a : Nat) (v : Nat) (wide : Bool) : Mem :=
  if wide then m.write a v else m.writeU64 a v.toUInt64

/-- Write `w i` at address `o + i` for every `i < cnt`, the last word first.

The memory goes into the recursive call through the write, not around it: a parameter that a
function only passes along and returns is compiled as borrowed, and then the caller still holds it
while the write happens, so every write copies the whole memory. -/
@[specialize] def writeRange (m : Mem) (o : Nat) (w : Nat → Nat) (wide : Bool) :
    (cnt : Nat) → Mem
  | 0 => m
  | cnt + 1 => writeRange (writeOne m (o + cnt) (w cnt) wide) o w wide cnt

/-- The words of `v` as a function on every `Nat`, so that a run of writes needs no index proof. -/
@[inline] def wordsOf {k : K} (f : Field k) (v : Ty f) : Nat → Nat :=
  fun i => if h : i < (codec f).words then (codec f).encN v ⟨i, h⟩ else 0

/-- Write the words of field `f` from address `o` on. A field of one word — most of them — is a
single write, with no loop and no closure. -/
@[inline, specialize] def writeField (m : Mem) (o : Nat) {k : K} (f : Field k)
    (v : Ty f) : Mem :=
  if hw : (codec f).words = 1 then
    if _hd : (codec f).wide = false then
      -- A field of one word whose type is not `wide`: the word the codec gives is the `Nat` it
      -- stores (`encW_eq`, whose side condition `encN_lt` discharges), so the value never becomes
      -- a `Nat` on the way in.
      m.writeU64 (o + 0) ((codec f).encW v ⟨0, by omega⟩)
    else writeOne m (o + 0) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide
  else writeRange m o (wordsOf f v) (codec f).wide (codec f).words

/-- The address of the word after the slot of `r` in a table of slot width `w`: the window a
write to any of that slot's fields stays inside. -/
@[inline] def slotEnd (w r : Nat) : Nat := slotBase w r + w

/-- Writing one field of a slot stays inside that slot, wherever the slot starts. -/
theorem fit_of_index {base w : Nat} {k : K} (f : Field k) (hw : slotWidth k ≤ w) :
    base + index f + (codec f).words ≤ base + w := by
  have h := index_fit (K := K) f
  omega

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing. -/
@[inline] def Store.set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store K :=
  if st.alive p then
    st.modifyTab (clsIdx k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, writeField fld (slotBase (slotWidth k) p.raw + index f) f v, next, head⟩
  else st

/-! ## Allocating and freeing -/

/-- Write the header of a live slot of kind number `kd` at generation `g`.

The word is built in registers and stored with `writeU64`, which is `write` of its `Nat` — so
this is `write i (mkHdr kd g)`, as `writeHdr_eq` says. Both parts fit a word: a kind number is
below `2^31` (`kindIdx_lt`) and a generation at most `maxGen`, and the guards test exactly that,
written as shifts against small powers. -/
@[inline] def writeHdr (m : Mem) (i kd g : Nat) : Mem :=
  if kd >>> 20 < 2 ^ 11 && g >>> 10 < 2 ^ 9 then
    m.writeU64 i (1 + 2 * g.toUInt64 + kd.toUInt64 * (2 ^ 20 : Nat).toUInt64)
  else m.write i (mkHdr kd g)

theorem writeHdr_eq (m : Mem) (i kd g : Nat) : writeHdr m i kd g = m.write i (mkHdr kd g) := by
  unfold writeHdr
  split
  case isFalse => rfl
  case isTrue h =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have hkd : kd < 2 ^ 31 := by
      have := of_decide_eq_true h1
      simp only [Nat.shiftRight_eq_div_pow] at this
      omega
    have hg : g < 2 ^ 19 := by
      have := of_decide_eq_true h2
      simp only [Nat.shiftRight_eq_div_pow] at this
      omega
    unfold Mem.writeU64 mkHdr
    congr 1
    u64_omega

/-- The pointer of slot `s` at generation `g`, in registers when both fit, which is what
`mkRawFast_eq` says: a slot number is below `2^44` before the memory runs out, and a generation is
at most `maxGen`. -/
@[inline] def mkRawFast (s g : Nat) : Nat :=
  if s >>> 22 < 2 ^ 22 && g >>> 10 < 2 ^ 9 then
    (s.toUInt64 * (2 ^ 19 : Nat).toUInt64 + g.toUInt64).toNat
  else mkRaw s g

theorem mkRawFast_eq (s g : Nat) : mkRawFast s g = mkRaw s g := by
  unfold mkRawFast
  split
  case isFalse => rfl
  case isTrue h =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have hs : s < 2 ^ 44 := by
      have := of_decide_eq_true h1
      simp only [Nat.shiftRight_eq_div_pow] at this
      omega
    have hg : g < 2 ^ 19 := by
      have := of_decide_eq_true h2
      simp only [Nat.shiftRight_eq_div_pow] at this
      omega
    unfold mkRaw
    u64_omega

/-- Take a slot and mark it live: the first on the free list, or the next never-used one. The
generation of the slot is one more than the one its header holds. -/
@[inline] def claim (t : Table) (kd : Nat) : Nat × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if head == 0 then
      let g := genOfH (hdr.read next) + 1
      (mkRawFast next g, ⟨writeHdr hdr next kd g, fld, next + 1, 0⟩)
    else
      let s := head - 1
      let h := hdr.read s
      let g := genOfH h + 1
      (mkRawFast s g, ⟨writeHdr hdr s kd g, fld, next, linkOf h⟩)

/-- Write the initial words of every field in `fs`.

`@[specialize]` is what keeps `init` from being reached through a closure: without it the compiler
passes the schema's dictionary along and calls `init` through `lean_apply_1`, boxing the value and
freeing it again once per field. It works on the memory rather than on the table, so the table is
not rebuilt once per field. -/
@[specialize] def initFields (m : Mem) (base : Nat) {k : K}
    (init : (f : Field k) → Ty f) : List (Field k) → Mem
  | [] => m
  | f :: fs => initFields (writeField m (base + index f) f (init f)) base init fs

/-- A new object of kind `k` with fields `init`. -/
@[inline] def Store.alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store K :=
  match st with
  | ⟨tabs⟩ =>
    -- The table is taken out of the vector before it is written, so nothing is shared.
    match tabs.swapAt (clsIdx k).val Table.empty (clsIdx k).isLt with
    | (t, tabs) =>
      match claim t (kindIdx k) with
      | (r, ⟨hdr, fld, next, head⟩) =>
        (⟨r⟩, ⟨tabs.set (clsIdx k).val
          ⟨hdr, initFields (K := K) fld (slotBase (slotWidth k) r) init (fields k),
            next, head⟩ (clsIdx k).isLt⟩)

/-- Mark the slot dead and push it on the free list, linking the old head into its header. A slot
at its last generation is retired instead and stays off the list. -/
@[inline] def freeAt (t : Table) (r : Nat) : Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if genOf r < maxGen then
      ⟨hdr.write (slotOf r) (deadHdr head (genOf r)), fld, next, slotOf r + 1⟩
    else ⟨hdr.write (slotOf r) (deadHdr 0 (genOf r)), fld, next, head⟩

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def Store.free (st : Store K) {k : K} (p : Ptr k) : Store K :=
  if st.alive p then st.modifyTab (clsIdx k) (freeAt · p.raw) else st

end MemPrim
end Bytestore

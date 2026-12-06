import Bytestore.MemPrim.Bits
import Bytestore.SlotMap.Schema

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
open Mem (Res)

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

/-- A slot map: one table per size class. -/
structure Store (K : Type) [Schema K] where
  tabs : Array Table

/-- A slot map with no objects. -/
def Store.empty : Store K := ⟨Array.replicate numCls Table.empty⟩

instance : Inhabited (Store K) := ⟨Store.empty⟩

@[inline] def Store.tab (st : Store K) (c : Nat) : Table := st.tabs[c]!

/-- Replace the table of class `c`. `Array.modify` takes the table out of the array before `f`
runs, so the memories inside it are not shared and the write is in place. -/
@[inline] def Store.modifyTab (st : Store K) (c : Nat) (f : Table → Table) : Store K :=
  match st with
  | ⟨tabs⟩ => ⟨tabs.modify c f⟩

/-! ## Reading -/

/-- Whether slot `slotOf r` of this table holds an object of kind number `kd` at `r`'s
generation. A pointer whose slot was never used reads a zero header, which is not alive. -/
@[inline] def aliveRaw (t : Table) (kd r : Nat) : Bool :=
  t.hdr.read (slotOf r) == mkHdr kd (genOf r)

/-- Whether `p` points at a live object. -/
@[inline] def Store.alive (st : Store K) {k : K} (p : Ptr k) : Bool :=
  aliveRaw (st.tab (cls k)) (kindIdx k) p.raw

/-- The address of the first word of the slot of `r` in a table of slot width `w`.

Every address in that slot is this plus a field's index, so a run of field accesses computes it
once rather than once per field: that is a shift and a multiply saved per field. -/
@[inline] def slotBase (w r : Nat) : Nat := slotOf r * w

/-- The address of word `j` of the slot of `r`. -/
@[inline] def off (w r j : Nat) : Nat := slotBase w r + j

/-- The words of field `f` of the object `r`, as the memory holds them.

The words are the codec's `Nat` words, not its `UInt64` words: a pointer field holds a whole `Nat`
and so reads back the pointer that was written, whatever its size, which is what lets the laws
below hold with no bound on a field's value. -/
@[inline] def readF (t : Table) (base : Nat) {k : K} (f : Field k) : Fin (codec f).words → Nat :=
  fun i => t.fld.read (base + (index f + i))

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[inline] def Store.get (st : Store K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if st.alive p then (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f)
  else dflt f

/-- `get` for a pointer known to be alive: it does not test liveness. -/
@[inline] def Store.getA (st : Store K) {k : K} (p : Ptr k) (f : Field k)
    (_h : st.alive p) : Ty f :=
  (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f)

/-! ## Writing -/

/-- One word of a field, into a block there is room for.

A field whose words can reach `2^64` — only a pointer's can — goes in as a `Nat`, which aborts at
run time if it no longer fits a word rather than storing a pointer that reads back as another one.
Every other word goes in as the word itself, which is the same `Nat` and never aborts. -/
@[inline] def writeOneIn {n : Nat} (r : Res n) (a : Nat) (h : a < n) (v : Nat) (wide : Bool) :
    Res n :=
  if wide then r.writeIn a h v else r.writeU64In a h v.toUInt64

/-- Write `w i` at address `o + i` for every `i < cnt`, the last word first.

The memory goes into the recursive call through the write, not around it: a parameter that a
function only passes along and returns is compiled as borrowed, and then the caller still holds it
while the write happens, so every write copies the whole memory. -/
@[specialize] def writeRangeIn {n : Nat} (r : Res n) (o : Nat) (w : Nat → Nat) (wide : Bool) :
    (cnt : Nat) → o + cnt ≤ n → Res n
  | 0, _ => r
  | cnt + 1, h =>
    writeRangeIn (writeOneIn r (o + cnt) (by omega) (w cnt) wide) o w wide cnt (by omega)

/-- The words of `v` as a function on every `Nat`, so that a run of writes needs no index proof. -/
@[inline] def wordsOf {k : K} (f : Field k) (v : Ty f) : Nat → Nat :=
  fun i => if h : i < (codec f).words then (codec f).encN v ⟨i, h⟩ else 0

/-- Write the words of field `f` from address `o` on. A field of one word — most of them — is a
single write, with no loop and no closure. -/
@[inline, specialize] def writeFieldIn {n : Nat} (r : Res n) (o : Nat) {k : K} (f : Field k)
    (v : Ty f) (h : o + (codec f).words ≤ n) : Res n :=
  if hw : (codec f).words = 1 then
    writeOneIn r (o + 0) (by omega) ((codec f).encN v ⟨0, by omega⟩) (codec f).wide
  else writeRangeIn r o (wordsOf f v) (codec f).wide (codec f).words h

/-- The address of the word after the slot of `r` in a table of slot width `w`: what a write to
any of that slot's fields needs room for. -/
@[inline] def slotEnd (w r : Nat) : Nat := slotBase w r + w

/-- Writing one field of a slot stays inside that slot, wherever the slot starts. -/
theorem fit_of_index {base w : Nat} {k : K} (f : Field k) (hw : slotWidth k ≤ w) :
    base + index f + (codec f).words ≤ base + w := by
  have h := index_fit (K := K) f
  omega

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing. -/
@[inline] def Store.set (st : Store K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store K :=
  if st.alive p then
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, (writeFieldIn (Res.reserve fld (slotEnd (slotWidth k) p.raw))
          (slotBase (slotWidth k) p.raw + index f) f v
          (fit_of_index f (Nat.le_refl _))).release, next, head⟩
  else st

/-! ## Allocating and freeing -/

/-- Take a slot and mark it live: the first on the free list, or the next never-used one. The
generation of the slot is one more than the one its header holds. -/
@[inline] def claim (t : Table) (kd : Nat) : Nat × Table :=
  match t with
  | ⟨hdr, fld, next, head⟩ =>
    if head == 0 then
      let g := genOfH (hdr.read next) + 1
      (mkRaw next g, ⟨hdr.write next (mkHdr kd g), fld, next + 1, 0⟩)
    else
      let s := head - 1
      let h := hdr.read s
      let g := genOfH h + 1
      (mkRaw s g, ⟨hdr.write s (mkHdr kd g), fld, next, linkOf h⟩)

/-- Write the initial words of every field in `fs`, into a block there is room for.

`@[specialize]` is what keeps `init` from being reached through a closure: without it the compiler
passes the schema's dictionary along and calls `init` through `lean_apply_1`, boxing the value and
freeing it again once per field. It works on the memory rather than on the table, so the table is
not rebuilt once per field, and on a reserved block, so the room for the slot is made once rather
than once per word. -/
@[specialize] def initFieldsIn {n : Nat} (r : Res n) (base w : Nat) {k : K}
    (init : (f : Field k) → Ty f) (hw : slotWidth k ≤ w) (hn : base + w ≤ n) :
    List (Field k) → Res n
  | [] => r
  | f :: fs =>
    initFieldsIn (writeFieldIn r (base + index f) f (init f)
      (Nat.le_trans (fit_of_index f hw) hn)) base w init hw hn fs

/-- A new object of kind `k` with fields `init`. -/
@[inline] def Store.alloc (st : Store K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store K :=
  match st with
  | ⟨tabs⟩ =>
    -- The table is taken out of the array before it is written, so nothing is shared.
    match tabs.swapAt! (cls k) Table.empty with
    | (t, tabs) =>
      match claim t (kindIdx k) with
      | (r, ⟨hdr, fld, next, head⟩) =>
        (⟨r⟩, ⟨tabs.set! (cls k)
          ⟨hdr, (initFieldsIn (K := K) (Res.reserve fld (slotEnd (slotWidth k) r))
            (slotBase (slotWidth k) r) (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _)
            (fields k)).release, next, head⟩⟩)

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
  if st.alive p then st.modifyTab (cls k) (freeAt · p.raw) else st

end MemPrim
end Bytestore

import Bytestore.MemPrim.Mem

/-!
# The header word, and how a pointer is packed

One header word per slot, contiguous:

```
bit 0        1 while the slot holds an object, 0 while it does not
bits 1-19    the generation, counted up every time the slot is taken (19 bits)
bits 20 up   the kind number of the object, or, while the slot is dead, the free list's
             link: the next free slot plus one, 0 at the end
```

The top field is **unbounded** in the logic, which is what keeps every law below unconditional:
nothing here says a store holds fewer than so many slots. At run time a link of a store that held
`2^43` slots would push the word to `2^63`, where `Mem.write` aborts — out of memory, as for
`Array`, and `64 TiB` of headers away.

A pointer packs the slot and the generation the same way round: `slot * 2^19 + gen`. A slot at its
last generation is retired rather than freed, which is what makes a freed pointer stay dead.
-/

namespace Bytestore
namespace MemPrim

/-- The largest generation a slot can reach. A slot that frees at this generation is retired. -/
def maxGen : Nat := 524287

/-- The header of a live slot of kind number `kd` at generation `g`. -/
@[inline] def mkHdr (kd g : Nat) : Nat := 1 + 2 * g + kd * 1048576

/-- The header of a dead slot at generation `g` whose free list link is `l` (`0` at the end). -/
@[inline] def deadHdr (l g : Nat) : Nat := 2 * g + l * 1048576

/-- Whether a header says the slot holds an object. -/
@[inline] def hdrAlive (h : Nat) : Bool := h % 2 == 1

/-- The kind number in a live header. -/
@[inline] def kindOf (h : Nat) : Nat := h / 1048576

/-- The link in a dead header. -/
@[inline] def linkOf (h : Nat) : Nat := h / 1048576

/-- The generation in a header. -/
@[inline] def genOfH (h : Nat) : Nat := h / 2 % 524288

/-- The pointer of slot `s` at generation `g`. -/
@[inline] def mkRaw (s g : Nat) : Nat := s * 524288 + g

/-- The slot a pointer names. -/
@[inline] def slotOf (r : Nat) : Nat := r / 524288

/-- The generation a pointer names. -/
@[inline] def genOf (r : Nat) : Nat := r % 524288

/-! ## What the layout gives

Each of these is arithmetic. The generation has to be at most `maxGen` for the fields not to
overlap; the kind or link above it is free.
-/

theorem genOf_le (r : Nat) : genOf r ≤ maxGen := by unfold genOf maxGen; omega

theorem slotOf_mkRaw (s : Nat) {g : Nat} (hg : g ≤ maxGen) : slotOf (mkRaw s g) = s := by
  unfold slotOf mkRaw maxGen at *; omega

theorem genOf_mkRaw (s : Nat) {g : Nat} (hg : g ≤ maxGen) : genOf (mkRaw s g) = g := by
  unfold genOf mkRaw maxGen at *; omega

/-- A pointer is its slot and its generation. -/
theorem raw_eq {r r' : Nat} (h1 : slotOf r = slotOf r') (h2 : genOf r = genOf r') : r = r' := by
  unfold slotOf genOf at *; omega

@[simp] theorem mkHdr_alive (kd g : Nat) : hdrAlive (mkHdr kd g) = true := by
  unfold hdrAlive mkHdr; simp; omega

@[simp] theorem deadHdr_not_alive (l g : Nat) : hdrAlive (deadHdr l g) = false := by
  unfold hdrAlive deadHdr; simp; omega

@[simp] theorem zero_not_alive : hdrAlive 0 = false := by decide

theorem kindOf_mkHdr {kd g : Nat} (hg : g ≤ maxGen) : kindOf (mkHdr kd g) = kd := by
  unfold kindOf mkHdr maxGen at *; omega

theorem genOfH_mkHdr {kd g : Nat} (hg : g ≤ maxGen) : genOfH (mkHdr kd g) = g := by
  unfold genOfH mkHdr maxGen at *; omega

theorem linkOf_deadHdr {l g : Nat} (hg : g ≤ maxGen) : linkOf (deadHdr l g) = l := by
  unfold linkOf deadHdr maxGen at *; omega

theorem genOfH_deadHdr {l g : Nat} (hg : g ≤ maxGen) : genOfH (deadHdr l g) = g := by
  unfold genOfH deadHdr maxGen at *; omega

@[simp] theorem genOfH_zero : genOfH 0 = 0 := by decide

/-- A live header is never a dead one, so a slot is live or dead and not both. -/
theorem mkHdr_ne_deadHdr (kd g l g' : Nat) : mkHdr kd g ≠ deadHdr l g' := by
  intro e
  have h1 := mkHdr_alive kd g
  rw [e, deadHdr_not_alive] at h1
  exact absurd h1 (by decide)

/-- Two live headers are the same only if their kind and generation are. -/
theorem mkHdr_inj {kd g kd' g' : Nat} (hg : g ≤ maxGen) (hg' : g' ≤ maxGen)
    (h : mkHdr kd g = mkHdr kd' g') : kd = kd' ∧ g = g' := by
  unfold mkHdr maxGen at *
  omega

/-- A live pointer is never `0`: a live slot's generation is at least one. -/
theorem mkRaw_ne_zero {s g : Nat} (hg : 1 ≤ g) : mkRaw s g ≠ 0 := by
  unfold mkRaw; omega

end MemPrim
end Bytestore

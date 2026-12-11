import FlatStore.MemPrim.Mem

/-!
# The header word, and how a pointer is packed

One header word per slot, contiguous:

```
bits 0-18    the generation, counted up every time the slot is taken (19 bits)
bit 19       1 while the slot holds an object, 0 while it does not
bits 20 up   the kind number of the object, or, while the slot is dead, the free list's
             link: the next free slot, 0 at the end
```

Slot 0 is retired before a table is used, so no slot that can be handed out is numbered 0 and a
link of 0 names no slot.

The top field is **unbounded** in the logic, which is what keeps every law below unconditional:
nothing here says a store holds fewer than so many slots. At run time a link of a store that held
`2^43` slots would push the word to `2^63`, where it stops being a scalar in the array and is
stored as a big number — `64 TiB` of headers away.

A pointer packs the generation in **the same bits**: `slot * 2^19 + gen`, so `genOfH` and `genOf`
are the one formula, `h % 2^19`, and a dead header is its generation plus its link shifted, with
nothing in between. A slot at its last generation is retired rather than freed, which is what
makes a freed pointer stay dead.

The live bit sits above the generation rather than below it, so it is the generation's bound that
keeps the two apart: `mkHdr_alive`, `deadHdr_not_alive` and `mkHdr_ne_deadHdr` hold for a
generation at most `maxGen`, as the four lemmas that read a field back always did.
-/

namespace FlatStore

/-- `omega` for goals about `UInt64` arithmetic: move everything to `Nat` first. -/
macro "u64_omega" : tactic =>
  `(tactic| (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
      UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
      Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod] at *; try omega))

namespace MemPrim

/-- The largest generation a slot can reach. A slot that frees at this generation is retired. -/
def maxGen : Nat := 2 ^ 19 - 1

/-- The header of a live slot of kind number `kd` at generation `g`. -/
@[inline] def mkHdr (kd g : Nat) : Nat := g + 2 ^ 19 + kd * 2 ^ 20

/-- The header of a dead slot at generation `g` whose free list link is `l` (`0` at the end). -/
@[inline] def deadHdr (l g : Nat) : Nat := g + l * 2 ^ 20

/-- Whether a header says the slot holds an object: bit 19 of the header. What runs is
`hdrAliveFast`, through `hdrAlive_eq_fast`. -/
def hdrAlive (h : Nat) : Bool := h / 2 ^ 19 % 2 == 1

/-- `hdrAlive` on a machine word. The bit is below bit 64, so it is `hdrAlive` for every header. -/
@[inline] def hdrAliveFast (h : Nat) : Bool := h.toUInt64 / (2 ^ 19 : Nat).toUInt64 % 2 == 1

theorem hdrAlive_eq (h : Nat) : hdrAlive h = (h / 2 ^ 19 % 2 == 1) := rfl

@[csimp] theorem hdrAlive_eq_fast : @hdrAlive = @hdrAliveFast := by
  funext h
  rw [hdrAlive]
  unfold hdrAliveFast
  have hmod : h.toUInt64.toNat = h % 2 ^ 64 := by u64_omega
  have hval : (h.toUInt64 / (2 ^ 19 : Nat).toUInt64 % 2).toNat = h / 2 ^ 19 % 2 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div, hmod]
    have : h % 2 ^ 64 / 2 ^ 19 % 2 = h / 2 ^ 19 % 2 := by omega
    simpa using this
  by_cases hp : h / 2 ^ 19 % 2 = 1
  · have hone : h.toUInt64 / (2 ^ 19 : Nat).toUInt64 % 2 = 1 := by
      apply UInt64.toNat_inj.mp
      rw [hval, hp]
      simp
    rw [hone, hp]
    rfl
  · have hne : h.toUInt64 / (2 ^ 19 : Nat).toUInt64 % 2 ≠ 1 := by
      intro he
      rw [← hval, he] at hp
      simp at hp
    simp only [Nat.toUInt64_eq] at hne
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hp]

/-- The link in a dead header. -/
@[inline] def linkOf (h : Nat) : Nat := h / 2 ^ 20

/-- The generation in a header: the low 19 bits, which is `genOf`'s own formula — a header and a
pointer keep the generation in the same bits.

What runs is `genOfHFast`, through `genOfH_eq_fast`. -/
def genOfH (h : Nat) : Nat := h % 2 ^ 19

/-- `genOfH` on a machine word. The bits it takes are below bit 64, so they are the same bits of
the word, and this is `genOfH` for **every** header, with no bound to test. -/
@[inline] def genOfHFast (h : Nat) : Nat := (h.toUInt64 % (2 ^ 19 : Nat).toUInt64).toNat

theorem genOfH_eq (h : Nat) : genOfH h = h % 2 ^ 19 := rfl

@[csimp] theorem genOfH_eq_fast : @genOfH = @genOfHFast := by
  funext h
  rw [genOfH]
  unfold genOfHFast
  have hmod : h.toUInt64.toNat = h % 2 ^ 64 := by u64_omega
  rw [UInt64.toNat_mod, hmod]
  exact (Nat.mod_mod_of_dvd h (by decide)).symm

/-- The pointer of slot `s` at generation `g`. -/
@[inline] def mkRaw (s g : Nat) : Nat := s * 2 ^ 19 + g

/-- The slot a pointer names. -/
@[inline] def slotOf (r : Nat) : Nat := r / 2 ^ 19

/-- The generation a pointer names. What runs is `genOfFast`, through `genOf_eq_fast`. -/
def genOf (r : Nat) : Nat := r % 2 ^ 19

/-- `genOf` on a machine word. The bits are below bit 64, so this is `genOf` for every pointer,
however large it is. -/
@[inline] def genOfFast (r : Nat) : Nat := (r.toUInt64 % (2 ^ 19 : Nat).toUInt64).toNat

theorem genOf_eq (r : Nat) : genOf r = r % 2 ^ 19 := rfl

@[csimp] theorem genOf_eq_fast : @genOf = @genOfFast := by
  funext r
  rw [genOf]
  unfold genOfFast
  have hmod : r.toUInt64.toNat = r % 2 ^ 64 := by u64_omega
  rw [UInt64.toNat_mod, hmod]
  exact (Nat.mod_mod_of_dvd r (by decide)).symm

/-! ## A pointer that is a machine word

A pointer handed out by a machine is a word, and a run of accesses through it wants its slot
number and its addresses in registers rather than as `Nat`s. The guard that buys that is one
comparison: `r.toUSize.toNat = r` says the word is the pointer, and under it `slotOfU` is
`slotOf`. A pointer that fails the guard -- one at or above `2 ^ 64`, which no memory can address
-- is read through the `Nat` path, so no law gains a hypothesis.

The guard is written this way rather than as a bound on `r` because `USize.size` is `2 ^ 32` on one
platform and `2 ^ 64` on the other, and this comparison is the same on both.
-/

/-- A `Nat` below `2 ^ 32` is the machine word it converts to, on either platform. -/
theorem toNat_toUSize_small (n : Nat) (h : n < 2 ^ 32) : n.toUSize.toNat = n := by
  have h1 := USize.le_size
  have h2 : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The slot the pointer `u` names, in a register. -/
@[inline] def slotOfU (u : USize) : USize := u / (2 ^ 19 : Nat).toUSize

theorem slotOfU_toNat {u : USize} {r : Nat} (h : u.toNat = r) : (slotOfU u).toNat = slotOf r := by
  unfold slotOfU slotOf
  rw [USize.toNat_div, h, toNat_toUSize_small _ (by omega)]

/-- A slot number times a slot width is at most an eighth of the pointer: a slot is at least
`2 ^ 19` apart from the next and a width is below `2 ^ 16`, so the product cannot leave the word
the pointer came from. -/
theorem slot_mul_lt {r w : Nat} (hw : w < 2 ^ 16) : slotOf r * w ≤ r / 2 ^ 3 := by
  unfold slotOf
  have e1 : r / 2 ^ 19 * w ≤ r / 2 ^ 19 * 2 ^ 16 := Nat.mul_le_mul_left _ (by omega)
  have e2 : r / 2 ^ 19 * 2 ^ 16 ≤ r / 2 ^ 3 := by
    have e3 : r / 2 ^ 19 = r / 2 ^ 3 / 2 ^ 16 := by rw [Nat.div_div_eq_div_mul]
    rw [e3]
    exact Nat.div_mul_le_self _ _
  omega

/-! ## What the layout gives

Each of these is arithmetic. The generation has to be at most `maxGen` for the fields not to
overlap — the live bit is the field directly above it, so that bound is what the liveness lemmas
rest on too; the kind or link above them is free.
-/

theorem genOf_le (r : Nat) : genOf r ≤ maxGen := by rw [genOf_eq]; unfold maxGen; omega

theorem slotOf_mkRaw (s : Nat) {g : Nat} (hg : g ≤ maxGen) : slotOf (mkRaw s g) = s := by
  unfold slotOf mkRaw maxGen at *; omega

theorem genOf_mkRaw (s : Nat) {g : Nat} (hg : g ≤ maxGen) : genOf (mkRaw s g) = g := by
  rw [genOf_eq]; unfold mkRaw maxGen at *; omega

/-- A pointer is its slot and its generation. -/
theorem raw_eq {r r' : Nat} (h1 : slotOf r = slotOf r') (h2 : genOf r = genOf r') : r = r' := by
  rw [genOf_eq, genOf_eq] at h2; unfold slotOf at *; omega

@[simp] theorem mkHdr_alive (kd : Nat) {g : Nat} (hg : g ≤ maxGen) :
    hdrAlive (mkHdr kd g) = true := by
  rw [hdrAlive_eq]; unfold mkHdr maxGen at *; simp; omega

@[simp] theorem deadHdr_not_alive (l : Nat) {g : Nat} (hg : g ≤ maxGen) :
    hdrAlive (deadHdr l g) = false := by
  rw [hdrAlive_eq]; unfold deadHdr maxGen at *; simp; omega

@[simp] theorem zero_not_alive : hdrAlive 0 = false := by decide

theorem genOfH_mkHdr {kd g : Nat} (hg : g ≤ maxGen) : genOfH (mkHdr kd g) = g := by
  rw [genOfH_eq]; unfold mkHdr maxGen at *; omega

theorem linkOf_deadHdr {l g : Nat} (hg : g ≤ maxGen) : linkOf (deadHdr l g) = l := by
  unfold linkOf deadHdr maxGen at *; omega

theorem genOfH_deadHdr {l g : Nat} (hg : g ≤ maxGen) : genOfH (deadHdr l g) = g := by
  rw [genOfH_eq]; unfold deadHdr maxGen at *; omega

@[simp] theorem genOfH_zero : genOfH 0 = 0 := by decide

/-- A live header is never a dead one, so a slot is live or dead and not both. -/
theorem mkHdr_ne_deadHdr (kd : Nat) {g : Nat} (l : Nat) {g' : Nat}
    (hg : g ≤ maxGen) (hg' : g' ≤ maxGen) : mkHdr kd g ≠ deadHdr l g' := by
  intro e
  have h1 := mkHdr_alive kd hg
  rw [e, deadHdr_not_alive l hg'] at h1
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
end FlatStore

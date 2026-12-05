/-!
# Pointer and header words

A pointer is one word: the slot number in the low 32 bits and the slot's generation in the high
32 bits. Every slot has a header word:

* live: `1 + 2 * kind + gen * 2^32`, with `kind < 2^31`;
* dead: `gen * 2^32`, keeping the generation so the next allocation of the slot can bump it.

A pointer is live when its slot's header is exactly the live header for its kind and generation.
Freeing a slot, or reusing it under a new generation, makes the old pointers dead.

The layouts are written with `+`, `*`, `/` and `%` by powers of two rather than bit operations:
the C compiler emits the same shifts and masks, and `omega` proves every lemma here, so the
proofs need no axiom beyond the standard three.
-/

namespace Bytestore

/-- `omega` for goals about `UInt64` arithmetic: move everything to `Nat` first. -/
macro "u64_omega" : tactic =>
  `(tactic| (simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod] at *; omega))

@[inline] def mkHdr (kd : Nat) (g : UInt64) : UInt64 := 1 + 2 * kd.toUInt64 + g * 4294967296
@[inline] def deadHdr (g : UInt64) : UInt64 := g * 4294967296
/-- The generation after the one stored in a header, wrapping at `2^32`. -/
@[inline] def nextGen (h : UInt64) : UInt64 := (h / 4294967296 + 1) % 4294967296

@[inline] def mkRaw (slot : Nat) (g : UInt64) : UInt64 := slot.toUInt64 + g * 4294967296
@[inline] def slotOf (r : UInt64) : Nat := (r % 4294967296).toNat
@[inline] def genOf (r : UInt64) : UInt64 := r / 4294967296

/-- Whether a header word is live. -/
@[inline] def isLive (h : UInt64) : Bool := h % 2 == 1

theorem nextGen_lt (h : UInt64) : nextGen h < 4294967296 := by unfold nextGen; u64_omega

theorem genOf_lt (r : UInt64) : genOf r < 4294967296 := by
  unfold genOf; have := r.toNat_lt; u64_omega

theorem slotOf_lt (r : UInt64) : slotOf r < 2 ^ 32 := by unfold slotOf; u64_omega

theorem mkHdr_inj {kd kd' : Nat} {g g' : UInt64} (hk : kd < 2 ^ 31) (hk' : kd' < 2 ^ 31)
    (hg : g < 4294967296) (hg' : g' < 4294967296) (h : mkHdr kd g = mkHdr kd' g') :
    kd = kd' ∧ g = g' := by
  unfold mkHdr at h
  have e : kd % 2 ^ 64 = kd' % 2 ^ 64 ∧ g = g' := by u64_omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact e

theorem mkHdr_live (kd : Nat) (g : UInt64) : mkHdr kd g % 2 = 1 := by
  unfold mkHdr; u64_omega

theorem deadHdr_dead (g : UInt64) : deadHdr g % 2 = 0 := by
  unfold deadHdr; u64_omega

theorem ne_mkHdr_of_dead {x : UInt64} (h : x % 2 = 0) (kd : Nat) (g : UInt64) : x ≠ mkHdr kd g := by
  intro e; have := mkHdr_live kd g; rw [← e, h] at this; exact absurd this (by decide)

theorem slotOf_mkRaw {s : Nat} (g : UInt64) (hs : s < 2 ^ 32) (hg : g < 4294967296) :
    slotOf (mkRaw s g) = s := by
  unfold slotOf mkRaw; u64_omega

theorem genOf_mkRaw {s : Nat} {g : UInt64} (hs : s < 2 ^ 32) (hg : g < 4294967296) :
    genOf (mkRaw s g) = g := by
  unfold genOf mkRaw; u64_omega

/-- A pointer is determined by its slot and generation. -/
theorem raw_eq {r r' : UInt64} (h1 : slotOf r = slotOf r') (h2 : genOf r = genOf r') : r = r' := by
  unfold slotOf genOf at *; u64_omega

end Bytestore

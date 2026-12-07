/-!
# Pointer and header words

A pointer is one number, `slot * 2^20 + gen`: the slot number and the slot's generation. Every
slot has a header word:

* never used: `0`;
* live: `1 + 2 * kind + gen * 2^32`, with `kind < 2^31`;
* dead: `gen * 2^32`, keeping the generation so that the next allocation of the slot bumps it.

A pointer is live when its slot's header is exactly the live header for its kind and generation.
Freeing a slot, or reusing it under a new generation, makes the old pointers dead.

Generations run from `1` to `maxGen = 2^20 - 1`; a slot freed at `maxGen` is retired. Headers are
below `2^52`, so they fit a 64-bit word; pointers are unbounded in the logic.

Everything is written with `+`, `*`, `/` and `%` by powers of two, so `omega` proves the lemmas
here. The `UInt64` versions used by the byte implementation compile to shifts and masks. Their
powers are written `(2 ^ k : Nat).toUInt64`: the compiler folds a `Nat` power and its conversion
to a word constant, but not a `UInt64` power, which it would compute at run time behind a
once-check.
-/

namespace Bytestore

/-- The last generation a slot is used under. -/
def maxGen : Nat := 2 ^ 20 - 1
/-- The number of slots the byte implementation can hold: `2^43`. -/
def slotLimit : Nat := 2 ^ 43

@[inline] def mkHdr (kd g : Nat) : Nat := 1 + 2 * kd + g * 2 ^ 32
@[inline] def deadHdr (g : Nat) : Nat := g * 2 ^ 32
/-- The generation recorded in a header. -/
@[inline] def genH (h : Nat) : Nat := h / 2 ^ 32

@[inline] def mkRaw (s g : Nat) : Nat := s * 2 ^ 20 + g
@[inline] def slotOf (r : Nat) : Nat := r / 2 ^ 20
@[inline] def genOf (r : Nat) : Nat := r % 2 ^ 20

theorem mkHdr_inj {kd kd' g g' : Nat} (hk : kd < 2 ^ 31) (hk' : kd' < 2 ^ 31)
    (h : mkHdr kd g = mkHdr kd' g') : kd = kd' ∧ g = g' := by
  unfold mkHdr at h; omega

theorem mkHdr_odd (kd g : Nat) : mkHdr kd g % 2 = 1 := by unfold mkHdr; omega
theorem deadHdr_even (g : Nat) : deadHdr g % 2 = 0 := by unfold deadHdr; omega

theorem genH_mkHdr {kd : Nat} (g : Nat) (hk : kd < 2 ^ 31) : genH (mkHdr kd g) = g := by
  unfold genH mkHdr; omega

theorem genH_deadHdr (g : Nat) : genH (deadHdr g) = g := by unfold genH deadHdr; omega

theorem ne_mkHdr_of_even {x : Nat} (h : x % 2 = 0) (kd g : Nat) : x ≠ mkHdr kd g := by
  intro e; have := mkHdr_odd kd g; omega

theorem slotOf_mkRaw (s : Nat) {g : Nat} (hg : g < 2 ^ 20) : slotOf (mkRaw s g) = s := by
  unfold slotOf mkRaw; omega

theorem genOf_mkRaw (s : Nat) {g : Nat} (hg : g < 2 ^ 20) : genOf (mkRaw s g) = g := by
  unfold genOf mkRaw; omega

/-- A pointer that fits a word has a slot below the slot limit. -/
theorem slotOf_lt {r : Nat} (h : r < 2 ^ 63) : slotOf r < 2 ^ 43 := by unfold slotOf; omega

theorem genOf_lt (r : Nat) : genOf r < 2 ^ 20 := by unfold genOf; omega

/-- A pointer is determined by its slot and generation. -/
theorem raw_eq {r r' : Nat} (h1 : slotOf r = slotOf r') (h2 : genOf r = genOf r') : r = r' := by
  unfold slotOf genOf at *; omega

/-- A pointer with a nonzero generation is not `0`. -/
theorem raw_ne_zero {r : Nat} (h : 1 ≤ genOf r) : r ≠ 0 := by unfold genOf at h; omega

/-! ## `UInt64` versions -/

/-- `omega` for goals about `UInt64` arithmetic: move everything to `Nat` first. -/
macro "u64_omega" : tactic =>
  `(tactic| (simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
      UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
      Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod] at *; try omega))

@[inline] def mkHdrU (kd : Nat) (g : UInt64) : UInt64 :=
  1 + 2 * kd.toUInt64 + g * (2 ^ 32 : Nat).toUInt64
@[inline] def deadHdrU (g : UInt64) : UInt64 := g * (2 ^ 32 : Nat).toUInt64

theorem toNat_mkHdrU {kd : Nat} {g : UInt64} (hk : kd < 2 ^ 31) (hg : g.toNat < 2 ^ 20) :
    (mkHdrU kd g).toNat = mkHdr kd g.toNat := by
  unfold mkHdrU mkHdr
  have : kd % 2 ^ 64 = kd := Nat.mod_eq_of_lt (by omega)
  u64_omega

/-- A free-list link `l < 2^43` in the spare bits of a dead header: the low 31 bits go to bits 1
to 31 (where a live header keeps the kind), the high 12 bits to bits 52 to 63. Bit 0 stays `0`
and bits 32 to 51 keep the generation. -/
@[inline] def linkBitsU (l : UInt64) : UInt64 :=
  l % (2 ^ 31 : Nat).toUInt64 * 2 + l / (2 ^ 31 : Nat).toUInt64 * (2 ^ 52 : Nat).toUInt64
/-- The link kept in a dead header. -/
@[inline] def linkOfU (h : UInt64) : UInt64 :=
  h / 2 % (2 ^ 31 : Nat).toUInt64 + h / (2 ^ 52 : Nat).toUInt64 * (2 ^ 31 : Nat).toUInt64

theorem toNat_deadLink {g l : UInt64} (hg : g.toNat < 2 ^ 20) (hl : l.toNat < 2 ^ 43) :
    (deadHdrU g + linkBitsU l).toNat =
      g.toNat * 2 ^ 32 + l.toNat % 2 ^ 31 * 2 + l.toNat / 2 ^ 31 * 2 ^ 52 := by
  unfold deadHdrU linkBitsU; u64_omega

theorem linkOfU_deadHdrU {g l : UInt64} (hg : g.toNat < 2 ^ 20) (hl : l.toNat < 2 ^ 43) :
    linkOfU (deadHdrU g + linkBitsU l) = l := by
  have h := toNat_deadLink hg hl
  generalize deadHdrU g + linkBitsU l = x at h ⊢
  unfold linkOfU
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod, h]
  omega

theorem deadHdrU_link_even {g l : UInt64} (hg : g.toNat < 2 ^ 20) (hl : l.toNat < 2 ^ 43) :
    (deadHdrU g + linkBitsU l).toNat % 2 = 0 := by
  rw [toNat_deadLink hg hl]; omega

theorem toNat_deadHdrU {g : UInt64} (hg : g.toNat < 2 ^ 20) :
    (deadHdrU g).toNat = deadHdr g.toNat := by
  unfold deadHdrU deadHdr; u64_omega

end Bytestore

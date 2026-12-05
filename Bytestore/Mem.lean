import Std.Data.HashMap
import Std.Tactic.BVDecide

/-!
# Word memories

A `Mem` is an array of 64-bit words with a capacity. Writes past the capacity do nothing;
`grow` raises the capacity without changing any word. Both store instances are built on top of
this interface, so the allocator and its proofs are written once.
-/

namespace Bytestore

class Mem (M : Type) where
  empty : M
  cap : M → Nat
  read : M → Nat → UInt64
  write : M → Nat → UInt64 → M
  /-- Raise the capacity to at least `n` words. -/
  grow : M → Nat → M
  cap_write : ∀ m i w, cap (write m i w) = cap m
  read_write : ∀ m i w j, read (write m i w) j = if i = j ∧ i < cap m then w else read m j
  cap_grow : ∀ m n, n ≤ cap (grow m n)
  cap_le_grow : ∀ m n, cap m ≤ cap (grow m n)
  read_grow : ∀ m n j, read (grow m n) j = read m j

attribute [simp] Mem.cap_write Mem.read_grow

/-! ## Bytes -/

/-- Little-endian 64-bit load; bytes past the end read as `0`. Written with `+` and `*` by
powers of two, which compile to the same shifts and ors, so that `omega` can prove the round trip. -/
@[inline] def read64 (b : ByteArray) (o : Nat) : UInt64 :=
  b[o]!.toUInt64 + b[o+1]!.toUInt64 * 256 + b[o+2]!.toUInt64 * 65536 +
  b[o+3]!.toUInt64 * 16777216 + b[o+4]!.toUInt64 * 4294967296 +
  b[o+5]!.toUInt64 * 1099511627776 + b[o+6]!.toUInt64 * 281474976710656 +
  b[o+7]!.toUInt64 * 72057594037927936

/-- Little-endian 64-bit store; bytes past the end are not written. -/
@[inline] def write64 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray :=
  (((((((b.set! o v.toUInt8).set! (o+1) (v / 256).toUInt8).set! (o+2) (v / 65536).toUInt8).set!
    (o+3) (v / 16777216).toUInt8).set! (o+4) (v / 4294967296).toUInt8).set!
    (o+5) (v / 1099511627776).toUInt8).set! (o+6) (v / 281474976710656).toUInt8).set!
    (o+7) (v / 72057594037927936).toUInt8

@[simp] theorem size_write64 (b : ByteArray) (o : Nat) (v : UInt64) :
    (write64 b o v).size = b.size := by
  simp [write64]

theorem bytes_roundtrip (v : UInt64) :
    v % 256 + v / 256 % 256 * 256 + v / 65536 % 256 * 65536 + v / 16777216 % 256 * 16777216 +
          v / 4294967296 % 256 * 4294967296 + v / 1099511627776 % 256 * 1099511627776 +
        v / 281474976710656 % 256 * 281474976710656 +
      v / 72057594037927936 % 256 * 72057594037927936 = v := by
  have := v.toNat_lt
  simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem getElem!_write64_out (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat)
    (h : j < o ∨ o + 8 ≤ j) : (write64 b o v)[j]! = b[j]! := by
  simp only [write64]
  repeat rw [ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]

theorem read64_write64_disjoint (b : ByteArray) (o o' : Nat) (v : UInt64)
    (h : o + 8 ≤ o' ∨ o' + 8 ≤ o) : read64 (write64 b o v) o' = read64 b o' := by
  simp only [read64]
  repeat rw [getElem!_write64_out _ _ _ _ (by omega)]

theorem getElem!_write64 (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : o + 8 ≤ b.size) :
    (write64 b o v)[j]! =
      if o + 7 = j then (v / 72057594037927936).toUInt8 else
      if o + 6 = j then (v / 281474976710656).toUInt8 else
      if o + 5 = j then (v / 1099511627776).toUInt8 else if o + 4 = j then (v / 4294967296).toUInt8 else
      if o + 3 = j then (v / 16777216).toUInt8 else if o + 2 = j then (v / 65536).toUInt8 else
      if o + 1 = j then (v / 256).toUInt8 else if o = j then v.toUInt8 else b[j]! := by
  simp only [write64]
  repeat rw [ByteArray.getElem!_set! _ _ _ _ (by first | omega | (simp only [ByteArray.size_set!]; omega))]

theorem read64_write64_self (b : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ b.size) :
    read64 (write64 b o v) o = v := by
  simp only [read64, getElem!_write64 _ _ _ _ h]
  simp
  exact bytes_roundtrip v

theorem getElem!_write64_of_size_le (b : ByteArray) (o : Nat) (v : UInt64) (h : b.size ≤ o)
    (j : Nat) : (write64 b o v)[j]! = b[j]! := by
  by_cases hj : j < o ∨ o + 8 ≤ j
  · exact getElem!_write64_out _ _ _ _ hj
  · have : o ≤ j := by omega
    rw [getElem!_neg (write64 b o v) j (by rw [size_write64]; omega),
      getElem!_neg b j (by omega)]

theorem read64_write64_out (b : ByteArray) (o : Nat) (v : UInt64) (h : b.size ≤ o) :
    read64 (write64 b o v) o = read64 b o := by
  simp only [read64, getElem!_write64_of_size_le _ _ _ h]

/-- Zero bytes appended to `b` until it has at least `n` bytes. -/
def pushZeros (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => pushZeros (b.push 0) k

theorem size_pushZeros (b : ByteArray) (k : Nat) : (pushZeros b k).size = b.size + k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [pushZeros, ih, ByteArray.size_push]; omega

theorem getElem!_pushZeros (b : ByteArray) (k j : Nat) : (pushZeros b k)[j]! = b[j]! := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [pushZeros, ih, ByteArray.getElem!_push]
    split
    · rename_i e; subst e; rw [getElem!_neg _ _ (by omega)]; rfl
    · rfl

/-! ## Bytes as a word memory

The memory is a bare `ByteArray`, with no wrapper structure: a wrapper would hold a reference to
the array while a write runs, and every write would copy the whole array.

Word `i` occupies bytes `[8i, 8i+8)`, and the capacity is `size / 8`, so `i < cap` already
implies the word is inside the array whatever the size is.
-/

namespace ByteMem

@[inline] def cap (b : ByteArray) : Nat := b.size / 8
@[inline] def read (b : ByteArray) (i : Nat) : UInt64 := read64 b (8 * i)
/-- Write word `i`; a word that does not fit entirely in the array is not written, so that the
laws hold whatever the size is. The guard is one comparison, and the arena's own bounds already
imply it. -/
@[inline] def write (b : ByteArray) (i : Nat) (w : UInt64) : ByteArray :=
  if 8 * i + 8 ≤ b.size then write64 b (8 * i) w else b

/-- Grow to at least `n` words, doubling so that growing one slot at a time is amortized
constant. The array is marked linear, so that a write that would copy it panics under
`LEAN_ABORT_ON_NONLINEAR=1` instead of silently costing a copy. -/
def grow (b : ByteArray) (n : Nat) : ByteArray :=
  if n ≤ cap b then b
  else (pushZeros b (8 * max n (2 * cap b) - b.size)).markLinear

/-- A word fits exactly when its index is below the capacity. -/
theorem fits_iff {b : ByteArray} {i : Nat} : 8 * i + 8 ≤ b.size ↔ i < cap b := by
  unfold cap
  have : b.size / 8 * 8 ≤ b.size := Nat.div_mul_le_self _ _
  have : b.size < b.size / 8 * 8 + 8 := Nat.lt_div_mul_add (by omega)
  omega

theorem cap_write (b : ByteArray) (i : Nat) (w : UInt64) : cap (write b i w) = cap b := by
  unfold write; split
  · simp only [cap, size_write64]
  · rfl

theorem cap_grow (b : ByteArray) (n : Nat) : n ≤ cap (grow b n) := by
  unfold grow; split
  · assumption
  · simp only [cap, ByteArray.markLinear_eq, size_pushZeros]; omega

theorem cap_le_grow (b : ByteArray) (n : Nat) : cap b ≤ cap (grow b n) := by
  unfold grow; split
  · exact Nat.le_refl _
  · simp only [cap, ByteArray.markLinear_eq, size_pushZeros]; omega

theorem read_grow (b : ByteArray) (n j : Nat) : read (grow b n) j = read b j := by
  unfold grow; split
  · rfl
  · simp only [read, ByteArray.markLinear_eq, read64, getElem!_pushZeros]

theorem read_write (b : ByteArray) (i : Nat) (w : UInt64) (j : Nat) :
    read (write b i w) j = if i = j ∧ i < cap b then w else read b j := by
  simp only [read, write]
  by_cases hi : i < cap b
  · rw [if_pos (fits_iff.mpr hi)]
    by_cases hij : i = j
    · subst hij
      simp only [hi, and_self, ite_true]
      exact read64_write64_self _ _ _ (fits_iff.mpr hi)
    · simp only [hij, false_and, ite_false]
      exact read64_write64_disjoint _ _ _ _ (by omega)
  · rw [if_neg (fun hf => hi (fits_iff.mp hf))]
    simp only [hi, and_false, ite_false]

end ByteMem

instance : Mem ByteArray where
  -- `ByteArray.empty` is a shared compile-time constant, so it is not marked; `grow` marks the
  -- array it allocates.
  empty := ByteArray.empty
  cap := ByteMem.cap
  read := ByteMem.read
  write := ByteMem.write
  grow := ByteMem.grow
  cap_write := ByteMem.cap_write
  read_write := ByteMem.read_write
  cap_grow := ByteMem.cap_grow
  cap_le_grow := ByteMem.cap_le_grow
  read_grow := ByteMem.read_grow

/-! ## Hash map -/

/-- Words in a hash map from index to word; missing words read as `0`. -/
structure HashMem where
  map : Std.HashMap Nat UInt64
  cap : Nat

namespace HashMem

@[inline] def read (m : HashMem) (i : Nat) : UInt64 := m.map.getD i 0
@[inline] def write (m : HashMem) (i : Nat) (w : UInt64) : HashMem :=
  if i < m.cap then ⟨m.map.insert i w, m.cap⟩ else m

theorem cap_write (m : HashMem) (i : Nat) (w : UInt64) : (m.write i w).cap = m.cap := by
  unfold write; split <;> rfl

theorem read_write (m : HashMem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.write i w).read j = if i = j ∧ i < m.cap then w else m.read j := by
  unfold write read
  by_cases hi : i < m.cap
  · simp only [hi, ite_true, Std.HashMap.getD_insert, beq_iff_eq, and_true]
  · simp only [hi, ite_false, and_false]

end HashMem

instance : Mem HashMem where
  empty := ⟨{}, 0⟩
  cap m := m.cap
  read := HashMem.read
  write := HashMem.write
  grow m n := ⟨m.map, max m.cap n⟩
  cap_write := HashMem.cap_write
  read_write := HashMem.read_write
  cap_grow m n := Nat.le_max_right _ _
  cap_le_grow m n := Nat.le_max_left _ _
  read_grow m n j := rfl

end Bytestore

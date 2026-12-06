import Std.Data.HashMap
import Bytestore.Bits

/-!
# Word memories

The byte implementation keeps 64-bit words in a `ByteArray`, word `i` at bytes `[8i, 8i+8)` in
little-endian order. `read64` and `write64` are defined here byte by byte, and every proof uses
these definitions; at run time `@[extern]` replaces them with the two functions in `c/mem.c`.

The model keeps unbounded words in a hash map, `NatMem`.
-/

namespace Bytestore

/-! ## Bytes -/

/-- Little-endian 64-bit load at byte offset `o`; bytes past the end read as `0`. Written with `+`
and `*` by powers of two so that `omega` can prove the round trip. -/
def readN (b : ByteArray) (o : Nat) : UInt64 :=
  b[o]!.toUInt64 + b[o+1]!.toUInt64 * 2^8 + b[o+2]!.toUInt64 * 2^16 +
  b[o+3]!.toUInt64 * 2^24 + b[o+4]!.toUInt64 * 2^32 +
  b[o+5]!.toUInt64 * 2^40 + b[o+6]!.toUInt64 * 2^48 +
  b[o+7]!.toUInt64 * 2^56

/-- The eight bytes of `v` written from `o` on. `set!` leaves an index past the end alone, so
this is used only where all eight are in range. -/
def writeBytes (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray :=
  (((((((b.set! o v.toUInt8).set! (o+1) (v / 2^8).toUInt8).set! (o+2) (v / 2^16).toUInt8).set!
    (o+3) (v / 2^24).toUInt8).set! (o+4) (v / 2^32).toUInt8).set!
    (o+5) (v / 2^40).toUInt8).set! (o+6) (v / 2^48).toUInt8).set!
    (o+7) (v / 2^56).toUInt8

/-- Little-endian 64-bit store at byte offset `o`. The word is written when all eight of its bytes
are in the array, and nothing is written otherwise: a partial write would leave a word that is
half old and half new, and the C in `c/mem.c` checks the bounds once for the whole word. -/
def writeN (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray :=
  if o + 8 ≤ b.size then writeBytes b o v else b

/-- `readN` at a `UInt64` offset. At run time this is one 64-bit load (`c/mem.c`). -/
@[extern "bytestore_read64"]
def read64 (b : @& ByteArray) (o : UInt64) : UInt64 := readN b o.toNat

/-- `writeN` at a `UInt64` offset. At run time this is one 64-bit store (`c/mem.c`). -/
@[extern "bytestore_write64"]
def write64 (b : ByteArray) (o : UInt64) (v : UInt64) : ByteArray := writeN b o.toNat v

/-- The slot limit has been reached: the address space is exhausted, so this aborts the process
the way Lean's own runtime does when an array capacity cannot be represented.

It asks for `Nonempty α` rather than `Inhabited α` on purpose. The call never returns, so a *value*
of the result type is not needed, and requiring one would mean every type an abort can occur in
needs a public way to produce an arbitrary value of itself — which for a type whose contents are a
property of the memory behind it is a value with the property missing. `Nonempty` is a proof, and a
proof cannot be run. -/
@[never_extract, extern "bytestore_panic_out_of_memory"]
opaque abortOutOfMemory {α : Type} [Nonempty α] (u : Unit) : α

@[simp] theorem size_writeBytes (b : ByteArray) (o : Nat) (v : UInt64) :
    (writeBytes b o v).size = b.size := by
  simp [writeBytes]

@[simp] theorem size_writeN (b : ByteArray) (o : Nat) (v : UInt64) :
    (writeN b o v).size = b.size := by
  unfold writeN; split <;> simp

theorem bytes_roundtrip (v : UInt64) :
    v % 256 + v / 2^8 % 256 * 2^8 + v / 2^16 % 256 * 2^16 + v / 2^24 % 256 * 2^24 +
          v / 2^32 % 256 * 2^32 + v / 2^40 % 256 * 2^40 +
        v / 2^48 % 256 * 2^48 +
      v / 2^56 % 256 * 2^56 = v := by
  have := v.toNat_lt
  have p8 : ((2 : UInt64) ^ 8).toNat = 2 ^ 8 := rfl
  have p16 : ((2 : UInt64) ^ 16).toNat = 2 ^ 16 := rfl
  have p24 : ((2 : UInt64) ^ 24).toNat = 2 ^ 24 := rfl
  have p32 : ((2 : UInt64) ^ 32).toNat = 2 ^ 32 := rfl
  have p40 : ((2 : UInt64) ^ 40).toNat = 2 ^ 40 := rfl
  have p48 : ((2 : UInt64) ^ 48).toNat = 2 ^ 48 := rfl
  have p56 : ((2 : UInt64) ^ 56).toNat = 2 ^ 56 := rfl
  simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_mod, UInt64.toNat_ofNat, p8, p16, p24, p32, p40, p48, p56,
    Nat.reducePow, Nat.reduceMod] at *
  omega

theorem getElem!_writeBytes_out (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat)
    (h : j < o ∨ o + 8 ≤ j) : (writeBytes b o v)[j]! = b[j]! := by
  simp only [writeBytes]
  repeat rw [ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]

theorem getElem!_writeN_out (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat)
    (h : j < o ∨ o + 8 ≤ j) : (writeN b o v)[j]! = b[j]! := by
  unfold writeN
  split
  · exact getElem!_writeBytes_out b o v j h
  · rfl

theorem readN_writeN_disjoint (b : ByteArray) (o o' : Nat) (v : UInt64)
    (h : o + 8 ≤ o' ∨ o' + 8 ≤ o) : readN (writeN b o v) o' = readN b o' := by
  simp only [readN]
  repeat rw [getElem!_writeN_out _ _ _ _ (by omega)]

theorem getElem!_writeN (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : o + 8 ≤ b.size) :
    (writeN b o v)[j]! =
      if o + 7 = j then (v / 2^56).toUInt8 else
      if o + 6 = j then (v / 2^48).toUInt8 else
      if o + 5 = j then (v / 2^40).toUInt8 else if o + 4 = j then (v / 2^32).toUInt8 else
      if o + 3 = j then (v / 2^24).toUInt8 else if o + 2 = j then (v / 2^16).toUInt8 else
      if o + 1 = j then (v / 2^8).toUInt8 else if o = j then v.toUInt8 else b[j]! := by
  simp only [writeN, ite_eq_left h, writeBytes]
  repeat rw [ByteArray.getElem!_set! _ _ _ _ (by first | omega | (simp only [ByteArray.size_set!]; omega))]

theorem readN_writeN_self (b : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ b.size) :
    readN (writeN b o v) o = v := by
  simp only [readN, getElem!_writeN _ _ _ _ h]
  simp
  exact bytes_roundtrip v

/-! ## Zero bytes and growing -/

/-- `n` zero bytes, built by doubling so that it costs a few `memcpy`s rather than `n` pushes. -/
def zeros (n : Nat) : ByteArray :=
  if _h : n = 0 then .empty
  else
    let half := zeros (n / 2)
    let d := half ++ half
    if n % 2 = 1 then d.push 0 else d
termination_by n
decreasing_by omega

theorem size_zeros (n : Nat) : (zeros n).size = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold zeros
    split
    · simp_all
    · have := ih (n / 2) (by omega)
      split <;> simp [ByteArray.size_append, ByteArray.size_push, this] <;> omega

theorem getElem!_eq (b : ByteArray) (i : Nat) : b[i]! = if h : i < b.size then b[i] else 0 := by
  split
  · rename_i h; exact getElem!_pos b i h
  · rename_i h; exact getElem!_neg b i h

theorem getElem!_zeros (n i : Nat) : (zeros n)[i]! = 0 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold zeros
    split
    · rfl
    · have hs := size_zeros (n / 2)
      have half : ∀ j : Nat, (zeros (n / 2) ++ zeros (n / 2))[j]! = 0 := by
        intro j
        rw [getElem!_eq]
        split
        · rename_i h2
          by_cases h1 : j < (zeros (n / 2)).size
          · rw [ByteArray.getElem_append_left h1]
            have := ih (n / 2) (by omega) j; rw [getElem!_eq, dite_eq_left h1] at this; exact this
          · rw [ByteArray.getElem_append_right (by omega)]
            have := ih (n / 2) (by omega) (j - (zeros (n / 2)).size)
            rw [getElem!_eq, dite_eq_left (by simp [ByteArray.size_append] at h2; omega)] at this
            exact this
        · rfl
      split
      · rw [ByteArray.getElem!_push]; split
        · rfl
        · exact half i
      · exact half i

/-- Appending bytes that all read as `0` does not change any byte, counting bytes past the end as
`0`. -/
theorem getElem!_append_of_zero (b z : ByteArray) (hz : ∀ j : Nat, z[j]! = 0) (i : Nat) :
    (b ++ z)[i]! = b[i]! := by
  rw [getElem!_eq, getElem!_eq]
  by_cases h1 : i < b.size
  · rw [dite_eq_left (by simp [ByteArray.size_append]; omega), dite_eq_left h1,
      ByteArray.getElem_append_left h1]
  · rw [dite_eq_right h1]
    split
    · rename_i h2
      rw [ByteArray.getElem_append_right (by omega)]
      have := hz (i - b.size)
      rw [getElem!_eq, dite_eq_left (by simp [ByteArray.size_append] at h2; omega)] at this
      exact this
    · rfl

theorem getElem!_append_zeros (b : ByteArray) (k i : Nat) : (b ++ zeros k)[i]! = b[i]! :=
  getElem!_append_of_zero b _ (getElem!_zeros k) i

/-- 4096 zero bytes, built once and shared by every growth. -/
def zeroPage : ByteArray := zeros 4096

/-- `b` followed by `k` zero bytes. Up to a page, the zeros are copied out of `zeroPage` into `b`
itself: `copySlice` with `exact := false` grows the capacity geometrically and writes only the
`k` new bytes, so the unused capacity is never touched. -/
@[inline] def extendZeros (b : ByteArray) (k : Nat) : ByteArray :=
  if k ≤ 4096 then zeroPage.copySlice 0 b b.size k false else b ++ zeros k

theorem extendZeros_eq (b : ByteArray) (k : Nat) :
    ∃ z : ByteArray, extendZeros b k = b ++ z ∧ z.size = k ∧ ∀ j : Nat, z[j]! = 0 := by
  unfold extendZeros
  split
  · rename_i hk
    have hp : zeroPage.size = 4096 := size_zeros 4096
    refine ⟨zeroPage.extract 0 k, ?_, ?_, ?_⟩
    · have h3 : b.extract (b.size + min k (zeroPage.data.size - 0)) b.data.size =
          ByteArray.empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
      rw [ByteArray.copySlice_eq_append, h3, ByteArray.append_empty, Nat.zero_add,
        ByteArray.extract_zero_size]
    · simp [hp]; omega
    · intro j
      rw [getElem!_eq]
      split
      · rename_i hj
        simp only [ByteArray.size_extract, hp] at hj
        rw [ByteArray.getElem_extract]
        simp only [Nat.zero_add]
        have := getElem!_zeros 4096 j
        rw [getElem!_eq, dite_eq_left (by rw [size_zeros]; omega)] at this
        exact this
      · rfl
  · exact ⟨zeros k, rfl, size_zeros k, getElem!_zeros k⟩

theorem size_extendZeros (b : ByteArray) (k : Nat) : (extendZeros b k).size = b.size + k := by
  obtain ⟨z, hz, hs, -⟩ := extendZeros_eq b k
  rw [hz, ByteArray.size_append, hs]

theorem getElem!_extendZeros (b : ByteArray) (k i : Nat) : (extendZeros b k)[i]! = b[i]! := by
  obtain ⟨z, hz, -, h0⟩ := extendZeros_eq b k
  rw [hz]; exact getElem!_append_of_zero b z h0 i

/-! ## Words

Word `i` occupies bytes `[8i, 8i+8)`. Indices are `UInt64`; every index used is below `2^61`, so
`8 * i` does not wrap.
-/

/-- The number of whole words in a byte array. -/
@[inline] def capW (b : ByteArray) : Nat := b.size / 8

@[inline] def rdW (b : @& ByteArray) (i : UInt64) : UInt64 := read64 b (i * 8)

/-- `readN` at a word index, which is where a load of word `i` goes.

The byte offset is `i * 8` as a `Nat`, so the definition is exact for every `i`; at run time
`c/mem.c` compares the index in words before scaling it, so neither the multiplication nor a
conversion can wrap. This is what a read of a `Mem` calls: the word index arrives as the `Nat` it
already is, and nothing is converted on the way. -/
@[extern "bytestore_read64n"]
def read64n (b : @& ByteArray) (i : @& Nat) : UInt64 := readN b (i * 8)
@[inline] def wrW (b : ByteArray) (i : UInt64) (w : UInt64) : ByteArray := write64 b (i * 8) w

/-- Grow to at least `n` words, in steps of at least 512 words (one `zeroPage`). Only the bytes of
the step are written; `extendZeros` leaves the geometric growth to the array's capacity, which the
runtime keeps and does not touch. Writing the whole doubled size at once would make the first run
of a program fault in about twice the memory it uses.

The array is marked linear, so that a write that would copy it aborts under
`LEAN_ABORT_ON_NONLINEAR=1` instead of silently costing a copy. -/
def growW (b : ByteArray) (n : Nat) : ByteArray :=
  if n ≤ capW b then b
  else (extendZeros b (8 * max n (capW b + 512) - b.size)).markLinear

theorem toNat_mul8 {i : UInt64} (h : i.toNat < 2 ^ 61) : (i * 8).toNat = i.toNat * 8 := by
  u64_omega

theorem fits_iff {b : ByteArray} {i : Nat} : i * 8 + 8 ≤ b.size ↔ i < capW b := by
  unfold capW
  have : b.size / 8 * 8 ≤ b.size := Nat.div_mul_le_self _ _
  have : b.size < b.size / 8 * 8 + 8 := Nat.lt_div_mul_add (by omega)
  omega

@[simp] 
theorem getElem!_writeN_of_size_le (b : ByteArray) (o : Nat) (v : UInt64) (h : b.size ≤ o)
    (j : Nat) : (writeN b o v)[j]! = b[j]! := by
  by_cases hj : j < o ∨ o + 8 ≤ j
  · exact getElem!_writeN_out _ _ _ _ hj
  · rw [getElem!_neg (writeN b o v) j (by rw [size_writeN]; omega), getElem!_neg b j (by omega)]

/-- Reading a word after writing one. The arrays here always hold whole words. -/
theorem rdW_wrW (b : ByteArray) {i j : UInt64} (w : UInt64) (hb : b.size % 8 = 0)
    (hi : i.toNat < 2 ^ 61) (hj : j.toNat < 2 ^ 61) :
    rdW (wrW b i w) j = if i = j ∧ i.toNat < capW b then w else rdW b j := by
  simp only [rdW, wrW, read64, write64, toNat_mul8 hi, toNat_mul8 hj]
  by_cases hc : i.toNat < capW b
  · by_cases hij : i = j
    · subst hij
      simp only [hc, and_self, ite_true]
      exact readN_writeN_self _ _ _ (fits_iff.mpr hc)
    · simp only [hij, false_and, ite_false]
      have : i.toNat ≠ j.toNat := fun e => hij (UInt64.toNat_inj.mp e)
      exact readN_writeN_disjoint _ _ _ _ (by omega)
  · simp only [hc, and_false, ite_false]
    have hsz : b.size ≤ i.toNat * 8 := by unfold capW at hc; omega
    simp only [readN, getElem!_writeN_of_size_le _ _ _ hsz]

@[simp] theorem rdW_growW (b : ByteArray) (n : Nat) (j : UInt64) : rdW (growW b n) j = rdW b j := by
  unfold growW; split
  · rfl
  · simp only [rdW, read64, readN, ByteArray.markLinear_eq, getElem!_extendZeros]

end Bytestore

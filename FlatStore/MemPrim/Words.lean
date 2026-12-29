/-!
# The bytes of a memory

What a `Mem` is at run time: a `ByteArray`, read in one of two ways according to its size.

* **Words** — the size is a multiple of 8. The bytes are little-endian 64-bit words, the word at
  address `i` is bytes `8 * i` to `8 * i + 7`, and an address past the end reads `0`. This is the
  form every memory is in until a value of `2 ^ 64` or more is written to it.
* **Encoded** — the size is not a multiple of 8. The bytes are an `Array Nat` written out as
  variable-length numbers (`encode`, `decode`). Every read decodes the whole array and every write
  decodes and encodes it, so this form is slow; it is here so that a value has no bound.

`cell b i` is what `b` holds at address `i`, in either form, and `put b i v` writes it. Both work
at `Nat` addresses and are correct for every `ByteArray`. The access by machine word, `fits` and
the lemmas after it, is what a read or write runs when the address is inside a memory of words.
-/

namespace FlatStore
namespace Bytes

/-! ## Words -/

/-- Byte `j`, zero past the end. -/
@[inline] def byte (b : ByteArray) (j : Nat) : UInt8 := if h : j < b.size then b[j] else 0

theorem byte_eq (b : ByteArray) (j : Nat) : byte b j = b.data.getD j 0 := by
  unfold byte
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    have h' : j < b.data.size := h
    rw [Array.getElem?_eq_getElem h']
    rfl
  · rename_i h
    have h' : b.data.size ≤ j := Nat.le_of_not_lt h
    rw [Array.getElem?_eq_none h']
    rfl

/-- Eight bytes as a little-endian word, in the shape `ByteArray.ugetUInt64LE` is defined in. -/
@[inline] def pack (f : Nat → UInt8) : UInt64 :=
  (f 0).toUInt64 |||
  (f 1).toUInt64 <<< 8 |||
  (f 2).toUInt64 <<< 16 |||
  (f 3).toUInt64 <<< 24 |||
  (f 4).toUInt64 <<< 32 |||
  (f 5).toUInt64 <<< 40 |||
  (f 6).toUInt64 <<< 48 |||
  (f 7).toUInt64 <<< 56

/-- Byte `t` of a word, the lowest first. -/
@[inline] def nth (w : UInt64) (t : Nat) : UInt8 := (w >>> (8 * t).toUInt64).toUInt8

/-- The word at address `k`. -/
def word (b : ByteArray) (k : Nat) : UInt64 := pack fun t => byte b (8 * k + t)

/-- Bit `j` of the low byte of `x`. -/
private theorem getElem_mod_byte (x : BitVec 64) (j : Nat) (h : j < 64) :
    (x % 256#64)[j] = (decide (j < 8) && x.getLsbD j) := by
  have e : (x % 256#64).toNat = x.toNat % 2 ^ 8 := by rw [BitVec.toNat_umod]; rfl
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, e, Nat.testBit_mod_two_pow]
  rfl

theorem pack_nth (w : UInt64) : pack (nth w) = w := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have key : ∀ i < 64, i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases key i hi with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) [pack, nth, getElem_mod_byte, decide_eq_true, decide_eq_false]

theorem pack_zero : pack (fun _ => 0) = 0 := by decide

/-- `b` with the word `w` at address `k`, byte by byte. Past the end it changes nothing. It is the
definition of `ByteArray.usetUInt64LE`, at a `Nat` address. -/
def setWord (b : ByteArray) (k : Nat) (w : UInt64) : ByteArray :=
  b.set! (8 * k) (nth w 0) |>.set! (8 * k + 1) (nth w 1)
    |>.set! (8 * k + 2) (nth w 2) |>.set! (8 * k + 3) (nth w 3)
    |>.set! (8 * k + 4) (nth w 4) |>.set! (8 * k + 5) (nth w 5)
    |>.set! (8 * k + 6) (nth w 6) |>.set! (8 * k + 7) (nth w 7)

theorem size_set! (b : ByteArray) (i : Nat) (x : UInt8) : (b.set! i x).size = b.size := by
  show (b.data.set! i x).size = b.data.size
  simp

theorem byte_set! (b : ByteArray) (i : Nat) (x : UInt8) (j : Nat) :
    byte (b.set! i x) j = if j = i ∧ i < b.size then x else byte b j := by
  rw [byte_eq, byte_eq]
  show (b.data.set! i x).getD j 0 = if j = i ∧ i < b.data.size then x else b.data.getD j 0
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases hi : i < b.data.size
    · simp only [hi, and_self, ite_true, Option.getD_some]
    · simp only [hi, and_false, ite_false, ite_true,
        Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · have h' : ¬ j = i := Ne.symm h
    simp only [ite_eq_right h, h', false_and, ite_false]

theorem size_setWord (b : ByteArray) (k : Nat) (w : UInt64) : (setWord b k w).size = b.size := by
  simp only [setWord, size_set!]

theorem word_setWord_self {b : ByteArray} {k : Nat} (w : UInt64) (h : 8 * k + 8 ≤ b.size) :
    word (setWord b k w) k = w := by
  have hb : ∀ t < 8, byte (setWord b k w) (8 * k + t) = nth w t := by
    intro t ht
    have key : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    have hlt : ∀ u < 8, 8 * k + u < b.size := fun u hu => by omega
    have h0 : 8 * k < b.size := by omega
    rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) [setWord, byte_set!, hlt, h0]
  refine Eq.trans ?_ (pack_nth w)
  simp only [word, pack, hb _ (by omega : 0 < 8), hb _ (by omega : 1 < 8),
    hb _ (by omega : 2 < 8), hb _ (by omega : 3 < 8), hb _ (by omega : 4 < 8),
    hb _ (by omega : 5 < 8), hb _ (by omega : 6 < 8), hb _ (by omega : 7 < 8)]

theorem word_setWord_of_ne (b : ByteArray) {k j : Nat} (w : UInt64) (h : j ≠ k) :
    word (setWord b k w) j = word b j := by
  have hb : ∀ t < 8, byte (setWord b k w) (8 * j + t) = byte b (8 * j + t) := by
    intro t ht
    have hne : ∀ u < 8, 8 * j + t ≠ 8 * k + u := fun u hu => by omega
    have h0 : 8 * j + t ≠ 8 * k := by omega
    simp only [setWord, byte_set!, size_set!, h0, hne 1 (by omega), hne 2 (by omega),
      hne 3 (by omega), hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
      false_and, ite_false]
  simp only [word, pack, hb _ (by omega : 0 < 8), hb _ (by omega : 1 < 8),
    hb _ (by omega : 2 < 8), hb _ (by omega : 3 < 8), hb _ (by omega : 4 < 8),
    hb _ (by omega : 5 < 8), hb _ (by omega : 6 < 8), hb _ (by omega : 7 < 8)]

theorem word_of_size_le {b : ByteArray} {k : Nat} (h : b.size ≤ 8 * k) : word b k = 0 := by
  have hb : ∀ t, byte b (8 * k + t) = 0 := fun t => by
    unfold byte
    rw [dite_eq_right (by omega)]
  simp only [word, hb]
  exact pack_zero

/-! ## Encoded numbers

A number is written in base 128, the lowest digit first, and the top bit of a byte says that the
number goes on. -/

def encNat (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (n % 128 + 128) :: encNat (n / 128)
termination_by n

def decStep (x : UInt8) (acc : List Nat) : List Nat :=
  if x.toNat < 128 then x.toNat :: acc
  else
    match acc with
    | [] => []
    | n :: ns => (x.toNat - 128 + 128 * n) :: ns

theorem foldr_encNat (n : Nat) (acc : List Nat) : (encNat n).foldr decStep acc = n :: acc := by
  induction n using encNat.induct with
  | case1 n h =>
    have : (UInt8.ofNat n).toNat = n := UInt8.toNat_ofNat_of_lt' (show n < 256 by omega)
    rw [encNat, dite_eq_left h]
    simp [decStep, this, h]
  | case2 n h ih =>
    have : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 :=
      UInt8.toNat_ofNat_of_lt' (show n % 128 + 128 < 256 by omega)
    rw [encNat, dite_eq_right h, List.foldr_cons, ih]
    have hge : ¬ n % 128 + 128 < 128 := by omega
    simp only [decStep, this, ite_eq_right hge]
    congr 1
    omega

theorem foldr_flatMap_encNat (l acc : List Nat) :
    (l.flatMap encNat).foldr decStep acc = l ++ acc := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.flatMap_cons, List.foldr_append, ih, foldr_encNat, List.cons_append]

/-- A byte that says a number goes on, with nothing after it, decodes to nothing: it is what pads
an encoding whose length would otherwise be a multiple of 8. -/
def pad (l : List UInt8) : List UInt8 := if l.length % 8 = 0 then l ++ [128] else l

theorem length_pad (l : List UInt8) : (pad l).length % 8 ≠ 0 := by
  unfold pad
  split
  · rw [List.length_append, List.length_singleton]; omega
  · assumption

def encode (a : Array Nat) : ByteArray := (pad (a.toList.flatMap encNat)).toByteArray

def decode (b : ByteArray) : Array Nat := (b.data.toList.foldr decStep []).toArray

theorem size_encode (a : Array Nat) : (encode a).size % 8 ≠ 0 := by
  rw [encode, List.size_toByteArray]
  exact length_pad _

theorem decode_encode (a : Array Nat) : decode (encode a) = a := by
  have h : (pad (a.toList.flatMap encNat)).foldr decStep [] = a.toList := by
    unfold pad
    split
    · rw [List.foldr_append, show [128].foldr decStep [] = ([] : List Nat) by decide,
        foldr_flatMap_encNat, List.append_nil]
    · rw [foldr_flatMap_encNat, List.append_nil]
  simp [decode, encode, List.data_toByteArray, h]

/-! ## A memory at a `Nat` address -/

/-- What `b` holds at address `i`. -/
def cell (b : ByteArray) (i : Nat) : Nat :=
  if b.size % 8 = 0 then (word b i).toNat else (decode b).getD i 0

theorem cell_words {b : ByteArray} (h : b.size % 8 = 0) (i : Nat) :
    cell b i = (word b i).toNat := by
  rw [cell, ite_eq_left h]

theorem cell_encode (a : Array Nat) (i : Nat) : cell (encode a) i = a.getD i 0 := by
  rw [cell, ite_eq_right (size_encode a), decode_encode]

/-- The words of a memory of words as an array: what it is encoded from. -/
def toArray (b : ByteArray) : Array Nat := Array.ofFn (n := b.size / 8) fun i => (word b i).toNat

theorem getD_toArray {b : ByteArray} (h : b.size % 8 = 0) (i : Nat) :
    (toArray b).getD i 0 = (word b i).toNat := by
  unfold toArray
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · rfl
  · rw [word_of_size_le (by omega)]
    rfl

theorem byte_append_zeros (b : ByteArray) (n j : Nat) :
    byte (b ++ ByteArray.replicate n 0) j = byte b j := by
  rw [byte_eq, byte_eq, ByteArray.data_append]
  show (b.data ++ Array.replicate n 0).getD j 0 = b.data.getD j 0
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
  split
  · rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    split <;> rfl

theorem size_zeros (n : Nat) : (ByteArray.replicate n 0).size = n := by
  show (Array.replicate n (0 : UInt8)).size = n
  simp

/-- `b`, which has no word `i`, extended with zeros so that it has: to at least twice its size, so
that a run of writes one past the end copies the memory a logarithmic number of times. -/
@[noinline] def extend (b : ByteArray) (i : Nat) : ByteArray :=
  b ++ ByteArray.replicate (8 * (max (i + 1) (2 * (b.size / 8)) - b.size / 8)) 0

theorem size_extend {b : ByteArray} (h : b.size % 8 = 0) (i : Nat) :
    (extend b i).size % 8 = 0 ∧ 8 * i + 8 ≤ (extend b i).size := by
  rw [extend, ByteArray.size_append, size_zeros]
  omega

theorem word_extend (b : ByteArray) (i j : Nat) : word (extend b i) j = word b j := by
  simp only [word, extend, byte_append_zeros]

/-- Write the word `w` at address `i` of a memory of words, extending it if need be. -/
def putWord (b : ByteArray) (i : Nat) (w : UInt64) : ByteArray :=
  setWord (if i < b.size / 8 then b else extend b i) i w

theorem cell_putWord {b : ByteArray} (h : b.size % 8 = 0) (i : Nat) (w : UInt64) (j : Nat) :
    cell (putWord b i w) j = if j = i then w.toNat else cell b j := by
  unfold putWord
  have hc : (if i < b.size / 8 then b else extend b i).size % 8 = 0 ∧
      8 * i + 8 ≤ (if i < b.size / 8 then b else extend b i).size ∧
      ∀ j, word (if i < b.size / 8 then b else extend b i) j = word b j := by
    split
    · exact ⟨h, by omega, fun _ => rfl⟩
    · exact ⟨(size_extend h i).1, (size_extend h i).2, word_extend b i⟩
  obtain ⟨h8, hi, hw⟩ := hc
  rw [cell_words (by rw [size_setWord]; exact h8), cell_words h]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, word_setWord_self w hi]
  · rw [ite_eq_right hj, word_setWord_of_ne _ w hj, hw]

end Bytes
end FlatStore

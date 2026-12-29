import FlatStore.MemPrim.Words

/-!
# A memory

`Mem` is an unbounded memory: an address is a `Nat`, a value is a `Nat`, and an address never
written reads `0`. There is no capacity and no limit, and the laws of everything built on it hold
unconditionally.

A memory is a `ByteArray` of little-endian 64-bit words, taken up to what it reads: two byte arrays
are the same memory when every address reads the same in both, so a memory and the same memory
with more zero words after it are one. In the logic that is a `Quotient`, and `read` and `write` are
defined with `Quotient.lift`. At run time a `Quotient` is its representative, so a memory is the
byte array itself: a read inside it is one load of eight bytes, a write inside it one store, in
place when the array is not shared, and a write past the end first extends the array with zeros to
at least twice its size.

A word holds 64 bits and a value has no bound. The first write of a value of `2 ^ 64` or more
turns the memory into the other form of `Words.lean`, an `Array Nat` encoded in bytes whose number
is not a multiple of 8, which every later access decodes. The quotient hides which form is in
use. A store does not reach the second form: a codec's words are `UInt64`, and a pointer reaches
`2 ^ 64` only past `2 ^ 44` slots. A read or a write tells the two forms apart with one test of the
size.

**What is trusted.** There is no `unsafeCast` here, no `@[implemented_by]`, no `@[extern]` of this
library's and no axiom beyond Lean's own. Core's `ByteArray` accessors are `@[extern]`, as
`Array.uget` is: the laws below are proved about their Lean definitions, and the compiled program
runs their C ones.

The `Array Nat` functions at the top, `put` and what it is made of, are what the encoded form is
written with.
-/

namespace FlatStore

namespace Mem

/-- `a` with `n` zeros appended. -/
def grow (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | n + 1 => grow (a.push 0) n

theorem size_grow (a : Array Nat) (n : Nat) : (grow a n).size = a.size + n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [grow, ih]; omega

theorem getD_grow (a : Array Nat) (n j : Nat) : (grow a n).getD j 0 = a.getD j 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [grow, ih, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · subst j
      simp
    · rfl

/-- Keep the padding loop out of the sequential write path. -/
@[noinline] private def putGap (a : Array Nat) (i v : Nat) : Array Nat :=
  (grow a (i + 1 - a.size)).setIfInBounds i v

/-- The growth case of `put`, used in its proof when `a.size ≤ i`. -/
@[noinline] def putGrow (a : Array Nat) (i v : Nat) : Array Nat :=
  if i = a.size then a.push v else putGap a i v

/-- Write `v` at `i`, padding any gap with zeros. A fresh slot usually writes consecutive
words, so test for append first. Each such word takes one comparison and a push. Updates
through `putAt` still go straight to `uset` when the address is in bounds. -/
@[inline] def put (a : Array Nat) (i v : Nat) : Array Nat :=
  if i = a.size then a.push v
  else if h : i < a.size then a.set i v h else putGap a i v

theorem getD_putGrow (a : Array Nat) (i v j : Nat) :
    (putGrow a i v).getD j 0 = if j = i then v else a.getD j 0 := by
  unfold putGrow
  split
  · rename_i hi
    subst hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split <;> rfl
  unfold putGap
  have hs : i < (grow a (i + 1 - a.size)).size := by rw [size_grow]; omega
  rw [← getD_grow a (i + 1 - a.size) j]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    ite_eq_left hs, eq_comm (a := i)]
  split <;> rfl

theorem getD_put (a : Array Nat) (i v j : Nat) :
    (put a i v).getD j 0 = if j = i then v else a.getD j 0 := by
  by_cases h : i < a.size
  · rw [put, ite_eq_right (Nat.ne_of_lt h), dite_eq_left h]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set, eq_comm (a := i)]
    split <;> rfl
  · simpa only [put, dite_eq_right h, putGrow] using getD_putGrow a i v j

end Mem

namespace Bytes

/-! ## Writing any value -/

/-- Write `v` at address `i`. A value that fits a word goes into a memory of words as it is; any
other write goes through the array of numbers and leaves the memory encoded. -/
@[noinline] def put (b : ByteArray) (i v : Nat) : ByteArray :=
  if b.size % 8 = 0 then
    if v.toUInt64.toNat = v then putWord b i v.toUInt64
    else encode (Mem.put (toArray b) i v)
  else encode (Mem.put (decode b) i v)

theorem cell_put (b : ByteArray) (i v j : Nat) :
    cell (put b i v) j = if j = i then v else cell b j := by
  unfold put
  by_cases h : b.size % 8 = 0
  · rw [ite_eq_left h]
    by_cases hv : v.toUInt64.toNat = v
    · rw [ite_eq_left hv, cell_putWord h, hv]
    · rw [ite_eq_right hv, cell_encode, Mem.getD_put, getD_toArray h, cell_words h]
  · rw [ite_eq_right h, cell_encode, Mem.getD_put, cell, ite_eq_right h]

/-! ## Access by machine word

The address inside a memory of words — which is nearly every access — is a machine compare against
the number of words, a test of the size, and a load or a store, with no `Nat` anywhere. The compare
comes first, so the address is multiplied by 8 only when the product is inside the array and
cannot wrap. Everything else falls back on `cell` and `put`, which are right for every byte array,
so no law below has a bound. -/

/-- What `a < b.usize >>> 3` and `b.usize &&& 7 = 0` say: `b` is a memory of words, and the eight
bytes of word `a` are inside it.

The size as a machine word is the size reduced modulo the word, and reducing only lowers it, so
this needs nothing about how large an array can be. -/
theorem of_fits {b : ByteArray} {a : USize} (h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0) :
    b.size % 8 = 0 ∧ (a <<< 3).toNat = 8 * a.toNat ∧ (a <<< 3).toNat + 8 ≤ b.size := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (3 : USize).toNat % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have h7 : (7 : USize).toNat = 2 ^ 3 - 1 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
  have hsz : b.usize.toNat = b.size % 2 ^ System.Platform.numBits := by
    simp [ByteArray.usize, Nat.toUSize_eq, USize.toNat_ofNat']
  have h8 : b.usize.toNat % 8 = 0 := by
    have := congrArg USize.toNat h2
    rwa [USize.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod, USize.toNat_zero] at this
  have hlt : a.toNat < b.usize.toNat / 8 := by
    have := USize.lt_iff_toNat_lt.mp h1
    rwa [USize.toNat_shiftRight, h3, Nat.shiftRight_eq_div_pow] at this
  have hb := b.usize.toNat_lt_two_pow_numBits
  have hshift : (a <<< 3).toNat = 8 * a.toNat := by
    rw [USize.toNat_shiftLeft, h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, hshift, ?_⟩
  · have hdvd : 8 ∣ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    rw [hsz, Nat.mod_mod_of_dvd _ hdvd] at h8
    exact h8
  · have : b.usize.toNat ≤ b.size := hsz ▸ Nat.mod_le _ _
    omega

theorem uget_eq_word (b : ByteArray) {o : USize} {k : Nat} (ho : o.toNat = 8 * k)
    (h : o.toNat + 8 ≤ b.size) : b.ugetUInt64LE o h = word b k := by
  have hb : ∀ t (ht : t < 8), byte b (8 * k + t) = b[o.toNat + t]'(by omega) := by
    intro t ht
    unfold byte
    rw [dite_eq_left (show 8 * k + t < b.size by omega)]
    simp only [ho]
  unfold ByteArray.ugetUInt64LE word pack
  simp only [hb _ (by omega : 0 < 8), hb _ (by omega : 1 < 8), hb _ (by omega : 2 < 8),
    hb _ (by omega : 3 < 8), hb _ (by omega : 4 < 8), hb _ (by omega : 5 < 8),
    hb _ (by omega : 6 < 8), hb _ (by omega : 7 < 8)]

theorem uset_eq_setWord (b : ByteArray) {o : USize} {k : Nat} (ho : o.toNat = 8 * k)
    (w : UInt64) (h : o.toNat + 8 ≤ b.size) : b.usetUInt64LE o w h = setWord b k w := by
  have h0 : nth w 0 = w.toUInt8 := by simp [nth]
  unfold ByteArray.usetUInt64LE setWord
  rw [h0, ho]
  rfl

/-- What `b` holds at the machine-word address `a`. -/
@[inline] def getAt (b : @& ByteArray) (a : USize) : Nat :=
  if h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0 then
    (b.ugetUInt64LE (a <<< 3) (of_fits h).2.2).toNat
  else cell b a.toNat

theorem getAt_eq (b : ByteArray) (a : USize) : getAt b a = cell b a.toNat := by
  unfold getAt
  split
  · rename_i h
    rw [uget_eq_word b (of_fits h).2.1, cell_words (of_fits h).1]
  · rfl

/-- The word at the machine-word address `a`, never a `Nat` when it is inside a memory of
words. -/
@[inline] def getWordAt (b : @& ByteArray) (a : USize) : UInt64 :=
  if h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0 then b.ugetUInt64LE (a <<< 3) (of_fits h).2.2
  else (cell b a.toNat).toUInt64

theorem getWordAt_eq (b : ByteArray) (a : USize) :
    getWordAt b a = (cell b a.toNat).toUInt64 := by
  unfold getWordAt
  split
  · rename_i h
    rw [uget_eq_word b (of_fits h).2.1, cell_words (of_fits h).1]
    simp
  · rfl

/-- What `b` holds at the machine-word address `a`, cut off at `2 ^ 64 - 1`: inside a memory of
words the word as it is. A result below `2 ^ 64 - 1` is therefore the value itself, which is what a
caller that wants to work on words and fall back on `Nat`s otherwise tests. -/
@[inline] def getSatAt (b : @& ByteArray) (a : USize) : UInt64 :=
  if h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0 then b.ugetUInt64LE (a <<< 3) (of_fits h).2.2
  else (min (cell b a.toNat) (2 ^ 64 - 1)).toUInt64

theorem toNat_getSatAt (b : ByteArray) (a : USize) :
    (getSatAt b a).toNat = min (cell b a.toNat) (2 ^ 64 - 1) := by
  unfold getSatAt
  split
  · rename_i h
    rw [uget_eq_word b (of_fits h).2.1, cell_words (of_fits h).1]
    have := (word b a.toNat).toNat_lt
    omega
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)

/-- Whether address `a` holds the word `w`. Inside a memory of words this is one compare of two
machine words, with no `Nat` made of either. -/
@[inline] def eqWordAt (b : @& ByteArray) (a : USize) (w : UInt64) : Bool :=
  if h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0 then b.ugetUInt64LE (a <<< 3) (of_fits h).2.2 == w
  else cell b a.toNat == w.toNat

theorem eqWordAt_eq (b : ByteArray) (a : USize) (w : UInt64) :
    eqWordAt b a w = (cell b a.toNat == w.toNat) := by
  unfold eqWordAt
  split
  · rename_i h
    rw [uget_eq_word b (of_fits h).2.1, cell_words (of_fits h).1, Bool.eq_iff_iff]
    simp [← UInt64.toNat_inj]
  · rfl

/-- `b` with `v` at the machine-word address `a`. `v` goes in as a word when converting it to one
and back gives `v`, which is when it is below `2 ^ 64`. -/
@[inline] def putAt (b : ByteArray) (a : USize) (v : Nat) : ByteArray :=
  if h : (a < b.usize >>> 3 ∧ b.usize &&& 7 = 0) ∧ v.toUInt64.toNat = v then
    b.usetUInt64LE (a <<< 3) v.toUInt64 (of_fits h.1).2.2
  else put b a.toNat v

theorem cell_putAt (b : ByteArray) (a : USize) (v j : Nat) :
    cell (putAt b a v) j = if j = a.toNat then v else cell b j := by
  unfold putAt
  split
  · rename_i h
    have hf := of_fits h.1
    have hsz : 8 * a.toNat + 8 ≤ b.size := hf.2.1 ▸ hf.2.2
    rw [uset_eq_setWord b hf.2.1, cell_words (by rw [size_setWord]; exact hf.1), cell_words hf.1]
    by_cases hj : j = a.toNat
    · subst j
      rw [ite_eq_left rfl, word_setWord_self _ hsz, h.2]
    · rw [ite_eq_right hj, word_setWord_of_ne _ _ hj]
  · exact cell_put b a.toNat v j

/-- `b` with the word `w` at the machine-word address `a`. -/
@[inline] def putWordAt (b : ByteArray) (a : USize) (w : UInt64) : ByteArray :=
  if h : a < b.usize >>> 3 ∧ b.usize &&& 7 = 0 then
    b.usetUInt64LE (a <<< 3) w (of_fits h).2.2
  else put b a.toNat w.toNat

theorem cell_putWordAt (b : ByteArray) (a : USize) (w : UInt64) (j : Nat) :
    cell (putWordAt b a w) j = if j = a.toNat then w.toNat else cell b j := by
  unfold putWordAt
  split
  · rename_i h
    have hf := of_fits h
    have hsz : 8 * a.toNat + 8 ≤ b.size := hf.2.1 ▸ hf.2.2
    rw [uset_eq_setWord b hf.2.1, cell_words (by rw [size_setWord]; exact hf.1), cell_words hf.1]
    by_cases hj : j = a.toNat
    · subst j
      rw [ite_eq_left rfl, word_setWord_self _ hsz]
    · rw [ite_eq_right hj, word_setWord_of_ne _ _ hj]
  · exact cell_put b a.toNat _ j

/-! ### A `Nat` address

An address that is a machine word goes the way above; `i.toUSize.toNat = i` is the test that it is
one. -/

@[inline] def get (b : @& ByteArray) (i : Nat) : Nat :=
  if i.toUSize.toNat = i then getAt b i.toUSize else cell b i

theorem get_eq (b : ByteArray) (i : Nat) : get b i = cell b i := by
  unfold get
  split
  · rename_i h
    rw [getAt_eq, h]
  · rfl

@[inline] def set (b : ByteArray) (i v : Nat) : ByteArray :=
  if i.toUSize.toNat = i then putAt b i.toUSize v else put b i v

theorem cell_set (b : ByteArray) (i v j : Nat) :
    cell (set b i v) j = if j = i then v else cell b j := by
  unfold set
  split
  · rename_i h
    rw [cell_putAt, h]
  · exact cell_put b i v j

@[inline] def setWordN (b : ByteArray) (i : Nat) (w : UInt64) : ByteArray :=
  if i.toUSize.toNat = i then putWordAt b i.toUSize w else put b i w.toNat

theorem cell_setWordN (b : ByteArray) (i : Nat) (w : UInt64) (j : Nat) :
    cell (setWordN b i w) j = if j = i then w.toNat else cell b j := by
  unfold setWordN
  split
  · rename_i h
    rw [cell_putWordAt, h]
  · exact cell_put b i _ j

/-! ## A run of words with one bounds check

`Win a n` is a byte array known to hold the words `a … a + n - 1`, so that each of them is stored
with no test of its own. The proofs are erased: at run time it is the byte array. -/

/-- A memory of words with room for the `n` words at `a`. -/
structure Win (a : USize) (n : Nat) where
  b : ByteArray
  words : b.usize &&& 7 = 0
  room : a.toNat + n ≤ (b.usize >>> 3).toNat
  small : n < 2 ^ 16

theorem Win.fits {a : USize} {n : Nat} (w : Win a n) {i : Nat} (hi : i < n) :
    (a + i.toUSize < w.b.usize >>> 3 ∧ w.b.usize &&& 7 = 0) ∧
      (a + i.toUSize).toNat = a.toNat + i := by
  have h32 : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> omega
  have hp : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h32
  have hsm := w.small
  have hc := (w.b.usize >>> 3).toNat_lt_two_pow_numBits
  have hroom := w.room
  have h3 : (w.b.usize >>> 3).toNat ≤ 2 ^ System.Platform.numBits / 8 := by
    have h3' : (3 : USize).toNat % System.Platform.numBits = 3 := by
      rcases System.Platform.numBits_eq with e | e <;> simp [e]
    rw [USize.toNat_shiftRight, h3', Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.le_of_lt w.b.usize.toNat_lt_two_pow_numBits)
  have hi' : i.toUSize.toNat = i := by
    rw [Nat.toUSize_eq, USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have e : (a + i.toUSize).toNat = a.toNat + i := by
    rw [USize.toNat_add, hi']
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨USize.lt_iff_toNat_lt.mpr (by omega), w.words⟩, e⟩

/-- Store `v` in the `i`-th word of the window. -/
@[inline] def Win.put {a : USize} {n : Nat} (w : Win a n) (i : Nat) (hi : i < n) (v : UInt64) :
    Win a n :=
  have h := (w.fits hi).1
  have e : (w.b.usetUInt64LE ((a + i.toUSize) <<< 3) v (of_fits h).2.2).usize = w.b.usize := by
    have hs : (w.b.usetUInt64LE ((a + i.toUSize) <<< 3) v (of_fits h).2.2).size = w.b.size := by
      rw [uset_eq_setWord w.b (of_fits h).2.1, size_setWord]
    unfold ByteArray.usize
    rw [hs]
  ⟨w.b.usetUInt64LE ((a + i.toUSize) <<< 3) v (of_fits h).2.2, by rw [e]; exact w.words,
    by rw [e]; exact w.room, w.small⟩

theorem cell_win_put {a : USize} {n : Nat} (w : Win a n) (i : Nat) (hi : i < n) (v : UInt64)
    (j : Nat) : cell (w.put i hi v).b j = if j = a.toNat + i then v.toNat else cell w.b j := by
  have h := (w.fits hi).1
  have e : (w.put i hi v).b = putWordAt w.b (a + i.toUSize) v := by
    unfold putWordAt
    rw [dite_eq_left h]
    rfl
  rw [e, cell_putWordAt, (w.fits hi).2]

/-! ## When two byte arrays are the same memory -/

/-- Two byte arrays are the same memory when every address reads the same. -/
instance setoid : Setoid ByteArray where
  r a b := ∀ i, cell a i = cell b i
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

/-- What `≈` says at one address. -/
theorem cell_of_equiv {a b : ByteArray} (h : a ≈ b) (i : Nat) : cell a i = cell b i :=
  (h : ∀ j, cell a j = cell b j) i

/-- A memory of `n` zero words reads `0` everywhere. -/
theorem cell_zeros (n i : Nat) : cell (ByteArray.replicate (8 * n) 0) i = 0 := by
  have h : ∀ j, byte (ByteArray.replicate (8 * n) 0) j = 0 := by
    intro j
    rw [byte_eq]
    show (Array.replicate (8 * n) (0 : UInt8)).getD j 0 = 0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  rw [cell_words (by rw [size_zeros]; omega)]
  simp only [word, h, pack_zero]
  rfl

/-! ## Closed to the elaborator

Everything above that reads or writes is used through its `cell` law and not by unfolding. A `rfl`
or a `decide` about a store would otherwise evaluate the byte array operations of every write the
store was built with, which is what `own_tactic` runs into when one of its steps does not apply. -/

attribute [irreducible] get getAt getWordAt getSatAt eqWordAt set putAt putWordAt setWordN

end Bytes

/-- An unbounded memory: `Nat` addresses, `Nat` values, zero everywhere it has not been written. -/
def Mem : Type := Quotient Bytes.setoid

namespace Mem

/-- Induction on a memory: every memory is a byte array. -/
@[elab_as_elim] theorem ind {motive : Mem → Prop} (h : ∀ a, motive (Quotient.mk _ a)) (m : Mem) :
    motive m := Quotient.ind h m

/-- The memory that is zero everywhere. -/
def empty : Mem := Quotient.mk _ ByteArray.empty

/-- The memory that is zero everywhere, with `c` words allocated already.

It **is** `empty` (`emptyWithCapacity_eq_empty`), and a capacity is not something a memory can be
asked about: the `c` words are zeros, which is what the addresses past the end read, so the
quotient takes the two to the same memory.

What it buys is at run time. A write past the end extends the array and copies it: filling a table
of `n` slots from `empty` therefore copies the whole memory about `log₂ n` times. Given the words
up front, those writes are stores into the block that is already there. -/
def emptyWithCapacity (c : Nat) : Mem := Quotient.mk _ (ByteArray.replicate (8 * c) 0)

instance : Inhabited Mem := ⟨empty⟩

/-- The value at address `i`. -/
def read (m : @& Mem) (i : Nat) : Nat :=
  Quotient.lift (fun b => Bytes.get b i)
    (fun _ _ h => by
      rw [Bytes.get_eq, Bytes.get_eq]; exact Bytes.cell_of_equiv h i) m

/-- The memory with `v` at address `i`. -/
@[inline] def write (m : Mem) (i v : Nat) : Mem :=
  Quotient.lift (fun b => Quotient.mk _ (Bytes.set b i v))
    (fun _ _ h => Quotient.sound fun j => by
      rw [Bytes.cell_set, Bytes.cell_set, Bytes.cell_of_equiv h j]) m

/-- The value at address `i` as a word. -/
def readU64 (m : @& Mem) (i : Nat) : UInt64 := (m.read i).toUInt64

/-- The memory with the word `w` at address `i`. It is `write` of `w.toNat` (`writeU64_eq`), and
the word does not become a `Nat` on the way in. -/
@[inline] def writeU64 (m : Mem) (i : Nat) (w : UInt64) : Mem :=
  Quotient.lift (fun b => Quotient.mk _ (Bytes.setWordN b i w))
    (fun _ _ h => Quotient.sound fun j => by
      rw [Bytes.cell_setWordN, Bytes.cell_setWordN, Bytes.cell_of_equiv h j]) m

/-- The value at the address `a`, which is a machine word.

The same read as `read`, with the address a machine word rather than a `Nat`, so that an address
computed above this one stays in a register: `readAt_eq` is the bridge, and no law is stated about
`readAt` itself. -/
@[inline] def readAt (m : @& Mem) (a : USize) : Nat :=
  Quotient.lift (fun b => Bytes.getAt b a) (fun _ _ h => by
    rw [Bytes.getAt_eq, Bytes.getAt_eq]; exact Bytes.cell_of_equiv h a.toNat) m

/-- The value at the machine-word address `a`, as a word. -/
@[inline] def readAtU64 (m : @& Mem) (a : USize) : UInt64 :=
  Quotient.lift (fun b => Bytes.getWordAt b a) (fun _ _ h => by
    rw [Bytes.getWordAt_eq, Bytes.getWordAt_eq, Bytes.cell_of_equiv h a.toNat]) m

/-- The value at the machine-word address `a`, cut off at `2 ^ 64 - 1`: see `Bytes.getSatAt`. -/
@[inline] def readSat (m : @& Mem) (a : USize) : UInt64 :=
  Quotient.lift (fun b => Bytes.getSatAt b a) (fun _ _ h => UInt64.toNat_inj.mp (by
    rw [Bytes.toNat_getSatAt, Bytes.toNat_getSatAt, Bytes.cell_of_equiv h a.toNat])) m

/-- Whether the machine-word address `a` holds the word `w`, compared as words. -/
@[inline] def eqAtU64 (m : @& Mem) (a : USize) (w : UInt64) : Bool :=
  Quotient.lift (fun b => Bytes.eqWordAt b a w) (fun _ _ h => by
    rw [Bytes.eqWordAt_eq, Bytes.eqWordAt_eq, Bytes.cell_of_equiv h a.toNat]) m

/-- The memory with `v` at the address `a`, which is a machine word.

The same write as `write`, with the address a machine word rather than a `Nat`, so that an address
computed above this one stays in a register and the bounds compare inside the write stays in
registers too: `writeAt_eq` is the bridge, and no law is stated about `writeAt` itself. -/
@[inline] def writeAt (m : Mem) (a : USize) (v : Nat) : Mem :=
  Quotient.lift (fun b => Quotient.mk _ (Bytes.putAt b a v))
    (fun _ _ h => Quotient.sound fun j => by
      rw [Bytes.cell_putAt, Bytes.cell_putAt, Bytes.cell_of_equiv h j]) m

/-- The memory with the word `w` at the machine-word address `a`. -/
@[inline] def writeAtU64 (m : Mem) (a : USize) (w : UInt64) : Mem :=
  Quotient.lift (fun b => Quotient.mk _ (Bytes.putWordAt b a w))
    (fun _ _ h => Quotient.sound fun j => by
      rw [Bytes.cell_putWordAt, Bytes.cell_putWordAt, Bytes.cell_of_equiv h j]) m

/-! ### A run of writes with one bounds check -/

/-- `fast`, a run of stores into a window of `n` words, writes what `slow` writes at the window's
address, whenever `ok` holds. -/
def BlockOk (n : Nat) (ok : Bool) (fast : (a : USize) → Bytes.Win a n → Bytes.Win a n)
    (slow : Mem → Nat → Mem) : Prop :=
  n < 2 ^ 16 ∧
    (ok = true → ∀ (a : USize) (w : Bytes.Win a n),
      (Quotient.mk _ (fast a w).b : Mem) = slow (Quotient.mk _ w.b) a.toNat)

/-- `slow m base`, run as `fast` with one bounds check for the `n` words at `base` when they are
inside a memory of words, and as `slow` when not. `block_eq` is that it is `slow m base`. -/
@[inline] def block (m : Mem) (base : Nat) {n : Nat} {ok : Bool}
    {fast : (a : USize) → Bytes.Win a n → Bytes.Win a n} {slow : Mem → Nat → Mem}
    (h : BlockOk n ok fast slow) : Mem :=
  Quotient.lift (fun b =>
    let u := base.toUSize
    let c := b.usize >>> (3 : USize)
    if hf : u.toNat = base ∧ ok = true ∧ b.usize &&& 7 = 0 ∧ u < c ∧ n.toUSize ≤ c - u then
      (Quotient.mk _ (fast u ⟨b, hf.2.2.1, by
        have h1 := USize.lt_iff_toNat_lt.mp hf.2.2.2.1
        have h2 := USize.le_iff_toNat_le.mp hf.2.2.2.2
        rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt hf.2.2.2.1)] at h2
        have hn : n.toUSize.toNat = n := by
          have h32 : 32 ≤ System.Platform.numBits := by
            rcases System.Platform.numBits_eq with e | e <;> omega
          have hp : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) h32
          have := h.1
          rw [Nat.toUSize_eq, USize.toNat_ofNat']
          exact Nat.mod_eq_of_lt (by omega)
        show u.toNat + n ≤ c.toNat
        omega, h.1⟩).b : Mem)
    else slow (Quotient.mk _ b) base)
    (fun b b' e => by
      have key : ∀ b : ByteArray,
          (let u := base.toUSize
           let c := b.usize >>> (3 : USize)
           if hf : u.toNat = base ∧ ok = true ∧ b.usize &&& 7 = 0 ∧ u < c ∧ n.toUSize ≤ c - u then
             (Quotient.mk _ (fast u ⟨b, hf.2.2.1, by
                have h1 := USize.lt_iff_toNat_lt.mp hf.2.2.2.1
                have h2 := USize.le_iff_toNat_le.mp hf.2.2.2.2
                rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt hf.2.2.2.1)] at h2
                have hn : n.toUSize.toNat = n := by
                  have h32 : 32 ≤ System.Platform.numBits := by
                    rcases System.Platform.numBits_eq with e | e <;> omega
                  have hp : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
                    Nat.pow_le_pow_right (by omega) h32
                  have := h.1
                  rw [Nat.toUSize_eq, USize.toNat_ofNat']
                  exact Nat.mod_eq_of_lt (by omega)
                show u.toNat + n ≤ c.toNat
                omega, h.1⟩).b : Mem)
           else slow (Quotient.mk _ b) base) = slow (Quotient.mk _ b) base := by
        intro b
        dsimp only
        by_cases hf : base.toUSize.toNat = base ∧ ok = true ∧ b.usize &&& 7 = 0 ∧
          base.toUSize < b.usize >>> 3 ∧ n.toUSize ≤ b.usize >>> 3 - base.toUSize
        · exact (dite_eq_left hf).trans ((h.2 hf.2.1 _ _).trans (congrArg _ hf.1))
        · exact dite_eq_right hf
      exact (key b).trans ((congrArg (fun m => slow m base) (Quotient.sound e)).trans
        (key b').symm)) m

theorem block_eq (m : Mem) (base : Nat) {n : Nat} {ok : Bool}
    {fast : (a : USize) → Bytes.Win a n → Bytes.Win a n} {slow : Mem → Nat → Mem}
    (h : BlockOk n ok fast slow) : m.block base h = slow m base := by
  induction m using Mem.ind with
  | _ b =>
    unfold block
    show (dite _ _ _) = _
    by_cases hf : base.toUSize.toNat = base ∧ ok = true ∧ b.usize &&& 7 = 0 ∧
          base.toUSize < b.usize >>> 3 ∧ n.toUSize ≤ b.usize >>> 3 - base.toUSize
    · exact (dite_eq_left hf).trans ((h.2 hf.2.1 _ _).trans (congrArg _ hf.1))
    · exact dite_eq_right hf

/-- No write is a run of writes. -/
theorem blockOk_nil (n : Nat) (hn : n < 2 ^ 16) :
    BlockOk n true (fun _ w => w) (fun m _ => m) :=
  ⟨hn, fun _ _ _ => rfl⟩

/-- A run of writes and one more word, at offset `i`. -/
theorem blockOk_snoc {n : Nat} {ok : Bool} {fast : (a : USize) → Bytes.Win a n → Bytes.Win a n}
    {slow : Mem → Nat → Mem} (h : BlockOk n ok fast slow) (i : Nat) (hi : i < n) (v : UInt64) :
    BlockOk n ok (fun a w => (fast a w).put i hi v)
      (fun m base => (slow m base).write (base + i) v.toNat) := by
  refine ⟨h.1, fun hok a w => ?_⟩
  dsimp only
  rw [← h.2 hok a w]
  exact Quotient.sound fun j => by
    rw [Bytes.cell_win_put]
    exact (Bytes.cell_set _ _ _ _).symm

/-! ## The laws of a memory -/

@[simp] theorem read_empty (i : Nat) : empty.read i = 0 := by
  show Bytes.get ByteArray.empty i = 0
  rw [Bytes.get_eq]
  exact Bytes.cell_zeros 0 i

/-- A memory asked for a capacity is the empty memory: its words are all zero. -/
@[simp] theorem emptyWithCapacity_eq_empty (c : Nat) : emptyWithCapacity c = empty :=
  Quotient.sound fun i => (Bytes.cell_zeros c i).trans (Bytes.cell_zeros 0 i).symm

@[simp] theorem read_write (m : Mem) (i v j : Nat) :
    (m.write i v).read j = if j = i then v else m.read j := by
  induction m using Mem.ind with
  | _ b =>
    show Bytes.get (Bytes.set b i v) j = if j = i then v else Bytes.get b j
    rw [Bytes.get_eq, Bytes.get_eq, Bytes.cell_set]

@[simp] theorem read_write_self (m : Mem) (i v : Nat) : (m.write i v).read i = v := by
  simp [read_write]

theorem read_write_of_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) :
    (m.write i v).read j = m.read j := by simp [read_write, h]

@[simp] theorem readU64_eq (m : Mem) (i : Nat) : m.readU64 i = (m.read i).toUInt64 := rfl

/-- A write of a word is the write of its `Nat`. -/
theorem writeU64_eq (m : Mem) (i : Nat) (w : UInt64) : m.writeU64 i w = m.write i w.toNat := by
  induction m using Mem.ind with
  | _ b => exact Quotient.sound fun j => by rw [Bytes.cell_setWordN, Bytes.cell_set]

/-- A read at a machine-word address is the read at the `Nat` it is. -/
@[simp] theorem readAt_eq (m : Mem) (a : USize) : m.readAt a = m.read a.toNat := by
  induction m using Mem.ind with
  | _ b =>
    show Bytes.getAt b a = Bytes.get b a.toNat
    rw [Bytes.getAt_eq, Bytes.get_eq]

/-- A cut-off read that is below the cut is the value. -/
theorem toNat_readSat (m : Mem) (a : USize) : (m.readSat a).toNat = min (m.read a.toNat) (2 ^ 64 - 1) := by
  induction m using Mem.ind with
  | _ b =>
    show (Bytes.getSatAt b a).toNat = min (Bytes.get b a.toNat) (2 ^ 64 - 1)
    rw [Bytes.toNat_getSatAt, Bytes.get_eq]

/-- Comparing words is comparing the `Nat`s, whatever the memory holds: a value too large for a
word is not equal to one. -/
theorem eqAtU64_eq (m : Mem) (a : USize) (w : UInt64) :
    m.eqAtU64 a w = (m.read a.toNat == w.toNat) := by
  induction m using Mem.ind with
  | _ b =>
    show Bytes.eqWordAt b a w = (Bytes.get b a.toNat == w.toNat)
    rw [Bytes.eqWordAt_eq, Bytes.get_eq]

@[simp] theorem readAtU64_eq (m : Mem) (a : USize) : m.readAtU64 a = m.readU64 a.toNat := by
  induction m using Mem.ind with
  | _ b =>
    show Bytes.getWordAt b a = (Bytes.get b a.toNat).toUInt64
    rw [Bytes.getWordAt_eq, Bytes.get_eq]

/-- A write at a machine-word address is the write at the `Nat` it is. -/
@[simp] theorem writeAt_eq (m : Mem) (a : USize) (v : Nat) : m.writeAt a v = m.write a.toNat v := by
  induction m using Mem.ind with
  | _ b => exact Quotient.sound fun j => by rw [Bytes.cell_putAt, Bytes.cell_set]

@[simp] theorem writeAtU64_eq (m : Mem) (a : USize) (w : UInt64) :
    m.writeAtU64 a w = m.writeU64 a.toNat w := by
  rw [writeU64_eq]
  induction m using Mem.ind with
  | _ b => exact Quotient.sound fun j => by rw [Bytes.cell_putWordAt, Bytes.cell_set]

@[simp] theorem read_writeU64 (m : Mem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.writeU64 i w).read j = if j = i then w.toNat else m.read j := by
  rw [writeU64_eq, read_write]

@[simp] theorem readU64_writeU64_self (m : Mem) (i : Nat) (w : UInt64) :
    (m.writeU64 i w).readU64 i = w := by
  simp [readU64, writeU64_eq]

theorem readU64_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).readU64 j = m.readU64 j := by
  simp [readU64, writeU64_eq, read_write, h]

/-- Writing a word leaves no other address changed, whatever is read there. -/
theorem read_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).read j = m.read j := by
  simp [read_writeU64, h]

/-- Two memories that read alike everywhere are equal. -/
theorem ext {m n : Mem} (h : ∀ i, m.read i = n.read i) : m = n := by
  revert h
  exact Quotient.inductionOn₂ m n fun a b h => Quotient.sound fun i => by
    have := h i
    change Bytes.get a i = Bytes.get b i at this
    rwa [Bytes.get_eq, Bytes.get_eq] at this

/-! ## Writes against writes

A memory is taken up to what it reads, so two runs of writes that read alike everywhere are the
same memory and `ext` is the whole proof of each of the three below. They are what lets a sequence
of writes to a store be sorted and collapsed: the words two operations both write are written once.
-/

/-- Writing an address twice is writing it once, with the second value. -/
theorem write_write_self (m : Mem) (i a b : Nat) : (m.write i a).write i b = m.write i b :=
  ext fun j => by rw [read_write, read_write, read_write]; split <;> rfl

/-- Writes at two addresses commute. -/
theorem write_comm (m : Mem) {i j : Nat} (h : i ≠ j) (a b : Nat) :
    (m.write i a).write j b = (m.write j b).write i a :=
  ext fun l => by
    by_cases hl : l = j
    · subst l
      rw [read_write_self, read_write_of_ne _ _ h.symm, read_write_self]
    · rw [read_write_of_ne _ _ hl, read_write, read_write, read_write_of_ne _ _ hl]

/-- Writing the value an address already holds changes nothing. -/
theorem write_eq_self (m : Mem) {i v : Nat} (h : m.read i = v) : m.write i v = m :=
  ext fun j => by rw [read_write]; split <;> simp_all

end Mem

end FlatStore

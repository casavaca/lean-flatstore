/-!
# A memory

`Mem` is an unbounded memory: an address is a `Nat`, a value is a `Nat`, and an address never
written reads `0`. There is no capacity and no limit, and the laws of everything built on it hold
unconditionally.

A memory is an `Array Nat`, taken up to what it reads: two arrays are the same memory when every
address reads the same in both, so `#[]`, `#[0]` and `#[0, 0]` are one memory. In the logic that is
a `Quotient`, and `read` and `write` are defined with `Quotient.lift`. At run time a `Quotient` is
its representative, so a memory is the array itself, `read` is `Array.getD`, and `write` grows the
array with zeros to reach the address and sets it, in place when the array is not shared.

**Nothing in this file is trusted.** There is no `unsafeCast`, no `@[implemented_by]`, no
`@[extern]` and no axiom beyond Lean's own: the compiled program runs the same definitions the
laws below are proved about. A small value is stored in the array as a tagged scalar, and one at or
above `2^63` as a Lean big number (the **bignum path**), so no value is out of range; an address is limited by the memory
of the machine and nothing else.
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

/-- Two arrays are the same memory when every address reads the same. -/
instance setoid : Setoid (Array Nat) where
  r a b := ∀ i, a.getD i 0 = b.getD i 0
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

/-- What `≈` says at one address. -/
theorem getD_of_equiv {a b : Array Nat} (h : a ≈ b) (i : Nat) : a.getD i 0 = b.getD i 0 :=
  (h : ∀ j, a.getD j 0 = b.getD j 0) i

/-- An address below the array's size as a machine word is an address inside the array.

The converse does not hold, and is not provable: whether an array's size fits a word is something
only the runtime knows — core reaches for `lcProof` where it needs that direction. This direction
is enough, because `Array.usize` is the size reduced modulo the word, and reducing only lowers it.
What it buys is the compare: `a < arr.usize` is two machine words, where `a.toNat < arr.size` is
a `Nat` built from the address and a `Nat` read off the array. -/
theorem lt_size_of_lt_usize {arr : Array Nat} {a : USize} (h : a < arr.usize) :
    a.toNat < arr.size := by
  have h1 : a.toNat < arr.usize.toNat := USize.lt_iff_toNat_lt.mp h
  rw [Array.usize, Nat.toUSize_eq, USize.toNat_ofNat'] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mod_le _ _)

/-- The cell at the machine-word address `a`, zero past the end.

The address inside the array — which is nearly every read — is a machine compare against the
array's size and a load, with no `Nat` anywhere: that is what `Array.usize` and `Array.uget` are.
An address the compare rejects falls back on `getD`, which is what makes `getAt_eq_getD` hold for
every array, the ones too long for a word included. -/
@[inline] def getAt (arr : Array Nat) (a : USize) : Nat :=
  if h : a < arr.usize then arr.uget a (lt_size_of_lt_usize h) else arr.getD a.toNat 0

theorem getAt_eq_getD (arr : Array Nat) (a : USize) : getAt arr a = arr.getD a.toNat 0 := by
  unfold getAt
  split
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, lt_size_of_lt_usize h]
  · rfl

/-- `arr` with `v` at the machine-word address `a`, grown with zeros to reach it if it does not.

The same shape as `getAt`: the address inside the array — which is nearly every write — is a
machine compare against the array's size and a store in place, with no `Nat` anywhere, and an
address the compare rejects falls back on `put`. The fallback is what makes `putAt_eq_put` an
equality of arrays for every array, so nothing below this is reproved and no law gains a bound. -/
@[inline] def putAt (arr : Array Nat) (a : USize) (v : Nat) : Array Nat :=
  if h : a < arr.usize then arr.uset a v (lt_size_of_lt_usize h) else put arr a.toNat v

theorem putAt_eq_put (arr : Array Nat) (a : USize) (v : Nat) :
    putAt arr a v = put arr a.toNat v := by
  unfold putAt put
  split
  · rename_i h
    rw [Array.uset_eq_set]
    simp [lt_size_of_lt_usize h, Nat.ne_of_lt (lt_size_of_lt_usize h)]
  · rfl

end Mem

/-- An unbounded memory: `Nat` addresses, `Nat` values, zero everywhere it has not been written. -/
def Mem : Type := Quotient Mem.setoid

namespace Mem

/-- Induction on a memory: every memory is an array. -/
@[elab_as_elim] theorem ind {motive : Mem → Prop} (h : ∀ a, motive (Quotient.mk _ a)) (m : Mem) :
    motive m := Quotient.ind h m

/-- The memory that is zero everywhere. -/
def empty : Mem := Quotient.mk _ #[]

/-- The memory that is zero everywhere, with room for `c` words allocated already.

It **is** `empty` — `emptyWithCapacity_eq_empty` below holds by `rfl` — and a capacity is not
something a memory can be asked about: `Array.emptyWithCapacity c` is `#[]`, with the storage of
`c` elements allocated, so the quotient takes the two to the same memory and every law of `empty`
is a law of this one with no proof at all.

What it buys is at run time. A write to an address the array does not reach takes one or more
`Array.push` calls, and a `push` past the capacity allocates a new block and
copies: filling a table of `n` slots from `empty` therefore copies the whole memory about `log₂ n`
times. Given the capacity up front, those pushes write into the block that is already there.
-/
def emptyWithCapacity (c : Nat) : Mem := Quotient.mk _ (Array.emptyWithCapacity c)

instance : Inhabited Mem := ⟨empty⟩

/-- The value at address `i`. -/
def read (m : @& Mem) (i : Nat) : Nat :=
  Quotient.lift (fun a => a.getD i 0) (fun _ _ h => getD_of_equiv h i) m

/-- The memory with `v` at address `i`. Inline the append and overwrite cases of `put`,
leaving only gap padding out of line. -/
@[inline] def write (m : Mem) (i v : Nat) : Mem :=
  Quotient.lift (fun a => Quotient.mk _ (put a i v))
    (fun _ _ h => Quotient.sound fun j => by
      rw [getD_put, getD_put, getD_of_equiv h j]) m

theorem write_at_size (a : Array Nat) (v : Nat) :
    write (Quotient.mk _ a) a.size v = Quotient.mk setoid (a.push v) := by
  change Quotient.mk setoid (put a a.size v) = _
  simp [put]

/-- Use `push` when the first write is exactly at the end of the array. Equivalent arrays
can have different lengths, so `push` must agree with `wr` at the end of *every* array. -/
@[inline] def writeBatch (m : Mem) (base : Nat) (push : Array Nat → Array Nat)
    (wr : Mem → Nat → Mem)
    (h : ∀ a, (Quotient.mk setoid (push a) : Mem) = wr (Quotient.mk _ a) a.size) : Mem :=
  Quotient.lift (fun a => if base = a.size then Quotient.mk setoid (push a)
    else wr (Quotient.mk _ a) base) (by
      intro a b hab
      simp only [h]
      split <;> split <;> simp_all only [Quotient.sound hab]) m

theorem writeBatch_eq (m : Mem) (base push wr h) :
    writeBatch m base push wr h = wr m base := by
  induction m using Mem.ind with
  | _ a =>
    change (if base = a.size then (Quotient.mk setoid (push a) : Mem)
      else wr (Quotient.mk _ a) base) = _
    by_cases he : base = a.size <;> simp [he, h] <;> rfl

/-- The value at address `i` as a word. -/
def readU64 (m : @& Mem) (i : Nat) : UInt64 := (m.read i).toUInt64

/-- The memory with the word `w` at address `i`. -/
@[inline] def writeU64 (m : Mem) (i : Nat) (w : UInt64) : Mem := m.write i w.toNat

/-- The value at the address `a`, which is a machine word.

The same read as `read`, with the address a machine word rather than a `Nat`, so that an address
computed above this one stays in a register: `readAt_eq` is the bridge, and no law is stated about
`readAt` itself. What it buys is the arithmetic, not the load -- the bounds compare still crosses
the tagged boundary once. -/
@[inline] def readAt (m : @& Mem) (a : USize) : Nat :=
  Quotient.lift (fun arr => getAt arr a) (fun _ _ h => by
    rw [getAt_eq_getD, getAt_eq_getD]; exact getD_of_equiv h a.toNat) m

/-- The value at the machine-word address `a`, as a word. -/
@[inline] def readAtU64 (m : @& Mem) (a : USize) : UInt64 := (m.readAt a).toUInt64

/-- The memory with `v` at the address `a`, which is a machine word.

The same write as `write`, with the address a machine word rather than a `Nat`, so that an address
computed above this one stays in a register and the bounds compare inside the write stays in
registers too: `writeAt_eq` is the bridge, and no law is stated about `writeAt` itself. -/
@[inline] def writeAt (m : Mem) (a : USize) (v : Nat) : Mem :=
  Quotient.lift (fun arr => Quotient.mk _ (putAt arr a v))
    (fun _ _ h => Quotient.sound fun j => by
      rw [putAt_eq_put, putAt_eq_put, getD_put, getD_put, getD_of_equiv h j]) m

/-- The memory with the word `w` at the machine-word address `a`. -/
@[inline] def writeAtU64 (m : Mem) (a : USize) (w : UInt64) : Mem := m.writeAt a w.toNat

/-! ## The laws of a memory -/

@[simp] theorem read_empty (i : Nat) : empty.read i = 0 := by
  show (#[] : Array Nat).getD i 0 = 0
  simp

/-- A memory asked for a capacity is the empty memory. The two arrays are the same array, so this
is `rfl` and not even a step in the quotient. -/
@[simp] theorem emptyWithCapacity_eq_empty (c : Nat) : emptyWithCapacity c = empty := rfl

@[simp] theorem read_write (m : Mem) (i v j : Nat) :
    (m.write i v).read j = if j = i then v else m.read j := by
  induction m using Mem.ind with
  | _ a => exact getD_put a i v j

@[simp] theorem read_write_self (m : Mem) (i v : Nat) : (m.write i v).read i = v := by
  simp [read_write]

theorem read_write_of_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) :
    (m.write i v).read j = m.read j := by simp [read_write, h]

@[simp] theorem readU64_eq (m : Mem) (i : Nat) : m.readU64 i = (m.read i).toUInt64 := rfl

/-- A read at a machine-word address is the read at the `Nat` it is. -/
@[simp] theorem readAt_eq (m : Mem) (a : USize) : m.readAt a = m.read a.toNat := by
  induction m using Mem.ind with
  | _ arr => exact getAt_eq_getD arr a

@[simp] theorem readAtU64_eq (m : Mem) (a : USize) : m.readAtU64 a = m.readU64 a.toNat := by
  simp [readAtU64, readU64]

/-- A write at a machine-word address is the write at the `Nat` it is. -/
@[simp] theorem writeAt_eq (m : Mem) (a : USize) (v : Nat) : m.writeAt a v = m.write a.toNat v := by
  induction m using Mem.ind with
  | _ arr => exact congrArg _ (putAt_eq_put arr a v)

@[simp] theorem writeAtU64_eq (m : Mem) (a : USize) (w : UInt64) :
    m.writeAtU64 a w = m.writeU64 a.toNat w := by
  simp [writeAtU64, writeU64]

@[simp] theorem read_writeU64 (m : Mem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.writeU64 i w).read j = if j = i then w.toNat else m.read j :=
  read_write m i w.toNat j

@[simp] theorem readU64_writeU64_self (m : Mem) (i : Nat) (w : UInt64) :
    (m.writeU64 i w).readU64 i = w := by
  simp [readU64, writeU64]

theorem readU64_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).readU64 j = m.readU64 j := by
  simp [readU64, writeU64, read_write, h]

/-- Writing a word leaves no other address changed, whatever is read there. -/
theorem read_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).read j = m.read j := by
  simp [read_writeU64, h]

/-- Two memories that read alike everywhere are equal. -/
theorem ext {m n : Mem} (h : ∀ i, m.read i = n.read i) : m = n := by
  revert h
  exact Quotient.inductionOn₂ m n fun _ _ h => Quotient.sound h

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

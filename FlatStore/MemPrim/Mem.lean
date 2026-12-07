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
above `2^63` as a Lean big number, so no value is out of range; an address is limited by the memory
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
    simp only [grow, ih]
    by_cases h : j < a.size
    · have hne : j ≠ a.size := by omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h, hne]
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split <;> simp_all

/-- `a` with `v` at index `i`, grown with zeros to reach it if it does not. -/
@[noinline] def putSlow (a : Array Nat) (i v : Nat) : Array Nat :=
  if i = a.size then a.push v else (grow a (i + 1 - a.size)).setIfInBounds i v

/-- `a` with `v` at index `i`, grown with zeros to reach it if it does not. The address that is
already in the array, which is nearly every write, is a bounds check and a store in place. -/
@[inline] def put (a : Array Nat) (i v : Nat) : Array Nat :=
  if h : i < a.size then a.set i v h else putSlow a i v

theorem getD_putSlow (a : Array Nat) (i v j : Nat) :
    (putSlow a i v).getD j 0 = if j = i then v else a.getD j 0 := by
  unfold putSlow
  split
  · rename_i hi
    subst hi
    by_cases h : j = a.size
    · simp [h, Array.getD_eq_getD_getElem?]
    · simp [h, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  have hs : i < (grow a (i + 1 - a.size)).size := by rw [size_grow]; omega
  rw [← getD_grow a (i + 1 - a.size) j]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; simp [hs]
  · simp [h, Ne.symm h]

theorem getD_put (a : Array Nat) (i v j : Nat) :
    (put a i v).getD j 0 = if j = i then v else a.getD j 0 := by
  unfold put
  split
  · rename_i h
    have := getD_putSlow a i v j
    have e : putSlow a i v = a.set i v h := by
      have hne : i ≠ a.size := by omega
      simp [putSlow, hne, Nat.sub_eq_zero_of_le (by omega : i + 1 ≤ a.size), grow,
        Array.setIfInBounds, h]
    rw [← e]; exact this
  · exact getD_putSlow a i v j

/-- Two arrays are the same memory when every address reads the same. -/
instance setoid : Setoid (Array Nat) where
  r a b := ∀ i, a.getD i 0 = b.getD i 0
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

/-- What `≈` says at one address. -/
theorem getD_of_equiv {a b : Array Nat} (h : a ≈ b) (i : Nat) : a.getD i 0 = b.getD i 0 :=
  (h : ∀ j, a.getD j 0 = b.getD j 0) i

end Mem

/-- An unbounded memory: `Nat` addresses, `Nat` values, zero everywhere it has not been written. -/
def Mem : Type := Quotient Mem.setoid

namespace Mem

/-- Induction on a memory: every memory is an array. -/
@[elab_as_elim] theorem ind {motive : Mem → Prop} (h : ∀ a, motive (Quotient.mk _ a)) (m : Mem) :
    motive m := Quotient.ind h m

/-- The memory that is zero everywhere. -/
def empty : Mem := Quotient.mk _ #[]

instance : Inhabited Mem := ⟨empty⟩

/-- The value at address `i`. -/
def read (m : @& Mem) (i : Nat) : Nat :=
  Quotient.lift (fun a => a.getD i 0) (fun _ _ h => getD_of_equiv h i) m

/-- The memory with `v` at address `i`. Inlined: the address that is already in the array, which
is nearly every write, becomes a bounds compare and a store where the write is made, and the
growing case stays one call to `putSlow`. -/
@[inline] def write (m : Mem) (i v : Nat) : Mem :=
  Quotient.lift (fun a => Quotient.mk _ (put a i v))
    (fun _ _ h => Quotient.sound fun j => by
      rw [getD_put, getD_put, getD_of_equiv h j]) m

/-- The value at address `i` as a word. -/
def readU64 (m : @& Mem) (i : Nat) : UInt64 := (m.read i).toUInt64

/-- The memory with the word `w` at address `i`. -/
@[inline] def writeU64 (m : Mem) (i : Nat) (w : UInt64) : Mem := m.write i w.toNat

/-! ## The laws of a memory -/

@[simp] theorem read_empty (i : Nat) : empty.read i = 0 := by
  show (#[] : Array Nat).getD i 0 = 0
  simp

@[simp] theorem read_write (m : Mem) (i v j : Nat) :
    (m.write i v).read j = if j = i then v else m.read j := by
  induction m using Mem.ind with
  | _ a => exact getD_put a i v j

@[simp] theorem read_write_self (m : Mem) (i v : Nat) : (m.write i v).read i = v := by
  simp [read_write]

theorem read_write_of_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) :
    (m.write i v).read j = m.read j := by simp [read_write, h]

@[simp] theorem readU64_eq (m : Mem) (i : Nat) : m.readU64 i = (m.read i).toUInt64 := rfl

@[simp] theorem read_writeU64 (m : Mem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.writeU64 i w).read j = if j = i then w.toNat else m.read j := by
  unfold writeU64
  rw [read_write]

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
  induction m using Mem.ind with
  | _ a =>
    induction n using Mem.ind with
    | _ b => exact Quotient.sound h

end Mem

end FlatStore

import Bytestore.Mem

/-!
# A memory, and the primitives it is trusted for

`Mem` is an unbounded memory: an address is a `Nat`, a value is a `Nat`, and an address never
written reads `0`. In the logic it is a function, so there is no capacity and no limit, and the
laws of everything built on it hold unconditionally.

At run time it is a growable `ByteArray` of 64-bit words, and the five functions below are the
only ones that know this. Everything above them is ordinary Lean code, the way `Array` is a `List`
in the logic with a handful of primitives under it.

## What is trusted

- `read` reads what `write` wrote, and `0` where nothing was written. At run time the memory holds
  one 64-bit word per address, zero-filled as it grows, so an address never written reads `0`
  whether or not the array reaches that far.
- `write` stores a value below `2^63`, and **aborts** on a value at or above it, which is the
  value that no longer fits a word. The abort plays the part that out-of-memory plays for `Array`:
  the logic has no such case, and a program that reaches it stops rather than storing something
  else. `writeU64` has no such case, since a `UInt64` always fits.
- `write` and `writeU64` abort on an address at or above `2^43`, which is `64 TiB` of words.
- `readU64 m i` is `read m i` as a word, and `writeU64 m i w` is `write m i w.toNat` — except
  that `writeU64` can store a word at or above `2^63`, which `read` then reads back as a `Nat`
  that no longer fits a word. This is how a field holds a `UInt64` without being tested.
-/

namespace Bytestore

/-- An unbounded memory: `Nat` addresses, `Nat` values, zero everywhere it has not been written.

A program cannot take one apart: the field is private and every function on it is one of the
primitives below, each of which runs as a `ByteArray` operation.

It is a structure rather than the function type itself because a definition whose result type is a
function gets an extra argument in compiled code, and the memory a primitive returns would then be
applied to it. -/
structure Mem where
  private ofFun ::
  private toFun : Nat → Nat

namespace Mem

/-- The largest address the words of a memory can have at run time: `2^43` words is `64 TiB`. -/
def addrLimit : Nat := 8796093022208

/-- The value at or above which a word can no longer hold the value. -/
def valLimit : Nat := 9223372036854775808

unsafe def emptyImpl : Mem := unsafeCast ByteArray.empty

/-- The memory that is zero everywhere. -/
@[implemented_by emptyImpl] def empty : Mem := ⟨fun _ => 0⟩

instance : Inhabited Mem := ⟨empty⟩

@[inline] unsafe def readImpl (m : Mem) (i : Nat) : Nat :=
  (rdW (unsafeCast m) i.toUInt64).toNat

/-- The value at address `i`. -/
@[implemented_by readImpl] def read (m : Mem) (i : Nat) : Nat := m.toFun i

@[inline] unsafe def writeImpl (m : Mem) (i v : Nat) : Mem :=
  if i ≥ addrLimit || v ≥ valLimit then abortOutOfMemory ()
  else unsafeCast (wrW (growW (unsafeCast m) (i + 1)) i.toUInt64 v.toUInt64)

/-- The memory with `v` at address `i`. At run time a value that no longer fits a word aborts. -/
@[implemented_by writeImpl] def write (m : Mem) (i v : Nat) : Mem :=
  ⟨fun j => if j = i then v else m.toFun j⟩

@[inline] unsafe def readU64Impl (m : Mem) (i : Nat) : UInt64 := rdW (unsafeCast m) i.toUInt64

/-- The value at address `i` as a word. -/
@[implemented_by readU64Impl] def readU64 (m : Mem) (i : Nat) : UInt64 := (m.toFun i).toUInt64

@[inline] unsafe def writeU64Impl (m : Mem) (i : Nat) (w : UInt64) : Mem :=
  if i ≥ addrLimit then abortOutOfMemory ()
  else unsafeCast (wrW (growW (unsafeCast m) (i + 1)) i.toUInt64 w)

/-- The memory with the word `w` at address `i`. -/
@[implemented_by writeU64Impl] def writeU64 (m : Mem) (i : Nat) (w : UInt64) : Mem :=
  m.write i w.toNat

/-! ## The laws of a memory

These five are proved, not assumed: the definitions above are plain functions. What is trusted is
that the run-time primitives compute them, which the list at the top of the file states.
-/

@[simp] theorem read_empty (i : Nat) : empty.read i = 0 := rfl

@[simp] theorem read_write (m : Mem) (i v j : Nat) :
    (m.write i v).read j = if j = i then v else m.read j := rfl

@[simp] theorem read_write_self (m : Mem) (i v : Nat) : (m.write i v).read i = v := by
  simp [read_write]

theorem read_write_of_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) :
    (m.write i v).read j = m.read j := by simp [read_write, h]

@[simp] theorem readU64_eq (m : Mem) (i : Nat) : m.readU64 i = (m.read i).toUInt64 := rfl

@[simp] theorem read_writeU64 (m : Mem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.writeU64 i w).read j = if j = i then w.toNat else m.read j := rfl

@[simp] theorem readU64_writeU64_self (m : Mem) (i : Nat) (w : UInt64) :
    (m.writeU64 i w).readU64 i = w := by
  unfold readU64 writeU64 write
  simp only
  exact UInt64.ofNat_toNat

theorem readU64_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).readU64 j = m.readU64 j := by
  unfold readU64 writeU64 write
  simp only [ite_eq_right h]

/-- Writing a word leaves no other address changed, whatever is read there. -/
theorem read_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).read j = m.read j := by
  unfold read writeU64 write
  simp only [ite_eq_right h]

end Mem

end Bytestore

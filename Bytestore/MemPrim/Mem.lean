import Bytestore.Mem
import Bytestore.Sealed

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

The function is **sealed**, so no program can take a memory apart: eliminating a `Sealed` gives a
predicate, a proof and a `Squash` of an opaque type, none of which a compiled program can read
(see `Sealed.lean`). Without the seal, `Mem.casesOn` reaches the field, and then a program and the
logic disagree about it: `Mem.casesOn m (fun f => f 0)` is `7` in the logic for a memory whose
address `0` holds `7`, while the compiled program reads the `ByteArray` as a closure and answers
`0`. `Test/Sealed.lean` keeps that attempt as one that no longer typechecks.

It is a structure rather than the function type itself because a definition whose result type is a
function gets an extra argument in compiled code, and the memory a primitive returns would then be
applied to it. -/
structure Mem where
  private mk ::
  private sealed : Sealed (Nat → Nat)

/-- The function a memory stands for. Noncomputable: a program cannot read it. -/
private noncomputable def Mem.toFun (m : Mem) : Nat → Nat := m.sealed.val

private noncomputable def Mem.ofFun (f : Nat → Nat) : Mem := ⟨Sealed.wrap f⟩

@[simp] private theorem Mem.toFun_ofFun (f : Nat → Nat) : (Mem.ofFun f).toFun = f := by
  unfold Mem.toFun Mem.ofFun
  simp

namespace Mem

/-- The largest address the words of a memory can have at run time: `2^43` words is `64 TiB`. -/
def addrLimit : Nat := 8796093022208

/-- The value at or above which a word can no longer hold the value. -/
def valLimit : Nat := 9223372036854775808

private unsafe def emptyImpl : Mem := unsafeCast ByteArray.empty

/-- The memory that is zero everywhere. -/
@[implemented_by emptyImpl] def empty : Mem := ofFun fun _ => 0

instance : Inhabited Mem := ⟨empty⟩

@[inline] private unsafe def readImpl (m : Mem) (i : Nat) : Nat :=
  (rdW (unsafeCast m) i.toUInt64).toNat

/-- The value at address `i`. -/
@[implemented_by readImpl] def read (m : Mem) (i : Nat) : Nat := m.toFun i

@[inline] private unsafe def writeImpl (m : Mem) (i v : Nat) : Mem :=
  if i ≥ addrLimit || v ≥ valLimit then abortOutOfMemory ()
  else unsafeCast (wrW (growW (unsafeCast m) (i + 1)) i.toUInt64 v.toUInt64)

/-- The memory with `v` at address `i`. At run time a value that no longer fits a word aborts. -/
@[implemented_by writeImpl] def write (m : Mem) (i v : Nat) : Mem :=
  ofFun fun j => if j = i then v else m.toFun j

@[inline] private unsafe def readU64Impl (m : Mem) (i : Nat) : UInt64 := rdW (unsafeCast m) i.toUInt64

/-- The value at address `i` as a word. -/
@[implemented_by readU64Impl] def readU64 (m : Mem) (i : Nat) : UInt64 := (m.toFun i).toUInt64

@[inline] private unsafe def writeU64Impl (m : Mem) (i : Nat) (w : UInt64) : Mem :=
  if i ≥ addrLimit then abortOutOfMemory ()
  else unsafeCast (wrW (growW (unsafeCast m) (i + 1)) i.toUInt64 w)

/-- The memory with the word `w` at address `i`. -/
@[implemented_by writeU64Impl] def writeU64 (m : Mem) (i : Nat) (w : UInt64) : Mem :=
  m.write i w.toNat

/-! ## Room for a run of writes

A write has to make room for the address it writes, which is a test per write. These four make
that test once for a block of addresses: `reserve` makes room for `n` words, and a write into the
result carries a proof that its address is below `n`, so it needs no test of its own.

What is trusted about them, beyond the list at the top of the file: `reserve m n` makes room for
the words below `n`, and a `Res n` keeps that room, so a write at an address the proof says is
below `n` lands in the memory rather than past its end. The proof is an argument of the write, so
nothing above these four has to be trusted for it.
-/

/-- A memory with room for the words below `n`. -/
structure Res (n : Nat) where
  private mk ::
  private mem : Mem

namespace Res

/-! ## No public way to get a `Res n`

The room is a property of the `ByteArray` underneath, and only `reserve` establishes it, so the
only ways to get a `Res n` are `reserve` and the writes, which keep it. `Res.mk` and the field are
private, and there is **no `Inhabited (Res n)`**: the instance below is `Nonempty`, which is a
proof rather than a value, and that is all the aborting writes need, since the call they make does
not return.

An `Inhabited` instance — even a private one, which instance resolution still finds from another
module — would hand a caller the room's proof obligation already discharged with nothing behind
it:

```lean
def bad : Nat := ((default : Mem.Res 10).writeU64In 5 (by decide) 7).release.read 5
theorem bad_eq : bad = 7 := by simp [bad]   -- checks in the logic
#eval bad                                   -- prints 0 in the compiled program
```
-/

instance {n : Nat} : Nonempty (Res n) := ⟨⟨empty⟩⟩

@[inline] private unsafe def reserveImpl (m : Mem) (n : Nat) : Res n :=
  if n ≥ addrLimit then abortOutOfMemory () else unsafeCast (growW (unsafeCast m) n)

/-- Make room for the words below `n`. -/
@[implemented_by reserveImpl] def reserve (m : Mem) (n : Nat) : Res n := ⟨m⟩

@[inline] private unsafe def releaseImpl {n : Nat} (r : Res n) : Mem := unsafeCast r

/-- The memory again. At run time this is the identity. -/
@[implemented_by releaseImpl] def release {n : Nat} (r : Res n) : Mem := r.mem

@[inline] private unsafe def writeU64InImpl {n : Nat} (r : Res n) (i : Nat) (_h : i < n) (w : UInt64) :
    Res n := unsafeCast (wrW (unsafeCast r) i.toUInt64 w)

/-- Write the word `w` at an address the proof says there is room for: no test, no growth. -/
@[implemented_by writeU64InImpl] def writeU64In {n : Nat} (r : Res n) (i : Nat) (h : i < n)
    (w : UInt64) : Res n := ⟨r.mem.writeU64 i w⟩

@[inline] private unsafe def writeInImpl {n : Nat} (r : Res n) (i : Nat) (_h : i < n) (v : Nat) : Res n :=
  if v ≥ valLimit then abortOutOfMemory ()
  else unsafeCast (wrW (unsafeCast r) i.toUInt64 v.toUInt64)

/-- `writeU64In` for a value that may not fit a word, which aborts at run time if it does not. -/
@[implemented_by writeInImpl] def writeIn {n : Nat} (r : Res n) (i : Nat) (h : i < n) (v : Nat) :
    Res n := ⟨r.mem.write i v⟩

/-! What these four are: the memory, written. Proved, since the definitions above are plain. -/

@[simp] theorem release_reserve (m : Mem) (n : Nat) : (reserve m n).release = m := rfl

@[simp] theorem release_writeIn {n : Nat} (r : Res n) (i : Nat) (h : i < n) (v : Nat) :
    (r.writeIn i h v).release = r.release.write i v := rfl

@[simp] theorem release_writeU64In {n : Nat} (r : Res n) (i : Nat) (h : i < n) (w : UInt64) :
    (r.writeU64In i h w).release = r.release.writeU64 i w := rfl

end Res

/-! ## The laws of a memory

These five are proved, not assumed: the definitions above are plain functions. What is trusted is
that the run-time primitives compute them, which the list at the top of the file states.
-/

@[simp] theorem read_empty (i : Nat) : empty.read i = 0 := by
  unfold read empty
  simp

@[simp] theorem read_write (m : Mem) (i v j : Nat) :
    (m.write i v).read j = if j = i then v else m.read j := by
  unfold read write
  simp

@[simp] theorem read_write_self (m : Mem) (i v : Nat) : (m.write i v).read i = v := by
  simp [read_write]

theorem read_write_of_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) :
    (m.write i v).read j = m.read j := by simp [read_write, h]

@[simp] theorem readU64_eq (m : Mem) (i : Nat) : m.readU64 i = (m.read i).toUInt64 := rfl

@[simp] theorem read_ofFun (f : Nat → Nat) (i : Nat) : (ofFun f).read i = f i := by
  unfold read
  simp

@[simp] theorem read_writeU64 (m : Mem) (i : Nat) (w : UInt64) (j : Nat) :
    (m.writeU64 i w).read j = if j = i then w.toNat else m.read j := by
  unfold writeU64
  rw [read_write]

@[simp] theorem readU64_writeU64_self (m : Mem) (i : Nat) (w : UInt64) :
    (m.writeU64 i w).readU64 i = w := by
  unfold readU64 writeU64 write
  rw [Mem.toFun_ofFun]
  simp only
  exact UInt64.ofNat_toNat

theorem readU64_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).readU64 j = m.readU64 j := by
  unfold readU64 writeU64 write
  rw [Mem.toFun_ofFun]
  simp only [ite_eq_right h]

/-- Writing a word leaves no other address changed, whatever is read there. -/
theorem read_writeU64_of_ne (m : Mem) {i j : Nat} (w : UInt64) (h : j ≠ i) :
    (m.writeU64 i w).read j = m.read j := by
  unfold read writeU64 write
  rw [Mem.toFun_ofFun]
  simp only [ite_eq_right h]

end Mem

end Bytestore

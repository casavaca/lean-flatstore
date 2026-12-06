import Test.Graph
import Bytestore.MemPrim.Spec

/-!
# A memory cannot be taken apart

The whole library is ordinary Lean over five memory primitives, so `Mem` is the one type that has
to hold its contents in a `Sealed`: a store is a transparent record of tables of `Mem`s, and
reading one goes through the primitives, where the logic and the run time agree by construction.

These are the attempts that must fail, spelled out in comments since a file cannot contain code
that does not compile, and the checks that the primitives behave the same in both.
-/

namespace Example
open Bytestore Bytestore.MemPrim

/-! ## A memory cannot be taken apart either

`MemPrim.Mem` holds its function in a `Sealed` for the same reason, and this is the attempt that
made it necessary. While the function was the structure's own field, this was accepted:

```lean
def peek (m : Mem) : Nat := Mem.casesOn (motive := fun _ => Nat) m (fun f => f 0)
theorem peek_eq : peek (Mem.empty.write 0 7) = 7 := rfl   -- checks
#eval peek (Mem.empty.write 0 7)                          -- prints 0
```

The logic read the written value out of the field while the compiled program read the `ByteArray`
as a closure and answered `0`: a proof and a program disagreeing about the same expression. With
the function sealed, `fun f => f 0` no longer typechecks — the field is a `Sealed (Nat → Nat)`,
which is not a function — and no `Nat`-valued function of a `Mem` can be written at all, since
eliminating a `Sealed` gives a predicate, a proof and a `Squash` of an opaque type.

What a program can do is read through the primitives, and there the logic and the run time agree.
-/

/-- The value written is the value read, as `Mem.read_write` says. -/
example : Mem.read (Mem.write Mem.empty 0 7) 0 = 7 := by simp

/-- And the compiled program reads the same value. -/
example : Mem.read (Mem.write Mem.empty 0 7) 0 = 7 := by native_decide

/-- A field written through the slot map reads back, in the compiled program. -/
example : (let (p, u) := MemPrim.MemMap.alloc (MemPrim.MemMap.empty : MemPrim.MemMap Kind)
             Kind.node (fun | NodeF.label => (7 : UInt32) | NodeF.firstEdge => .nil)
           MemPrim.MemMap.get u p NodeF.label) = (7 : UInt32) := by native_decide

/-! ## A reserved block cannot be conjured

`Mem.Res n` says there is room for `n` words, which is a property of the `ByteArray` behind it, so
only `Mem.reserve` can establish it. Any other way to produce one hands a caller the room's proof
obligation already discharged with nothing behind it. Neither of these compiles, and a file cannot
hold code that does not compile:

```lean
def bad : Nat := ((default : Mem.Res 10).writeU64In 5 (by decide) 7).release.read 5
theorem bad_eq : bad = 7 := by simp [bad]   -- checked in the logic, printed 0 when run
def worse : Mem.Res 10 := panic! "no room"  -- the same hole through `panic!`
def byHand : Mem.Res 10 := ⟨Mem.empty⟩      -- the constructor is private
```

`abortOutOfMemory` asks for `Nonempty α` rather than `Inhabited α` so that the aborting writes need
no such value — a `Nonempty` instance is a proof, and a proof cannot be run. A *private* `Inhabited`
instance would not do: instance resolution finds a private instance from another module, so the
first line above compiled while the instance existed at all.
-/

/-- A reserved block writes and reads back, in the logic. -/
example : ((Mem.reserve Mem.empty 10).writeU64In 5 (by decide) 7).release.read 5 = 7 := by simp

/-- And in the compiled program, where the room is real. -/
example : ((Mem.reserve Mem.empty 10).writeU64In 5 (by decide) 7).release.read 5 = 7 := by
  native_decide

/-! ## A pointer larger than a word

`Ptr.mk` is public, so any `Nat` can be a pointer. The byte implementation turns a pointer of
`2^63` or more into the word `0`, which is never live, and the model has such a pointer dead too,
because its slot is past the slots in use. These check that the two agree.
-/

/-- Writing through a pointer shifted by `2^64` does not touch the object it would truncate to. -/
example : (let (p, s) := addNode (MemMap.empty : MemMap Kind) 7
           let s := setLabel s (⟨p.raw + 2 ^ 64⟩ : Node) 99
           label s p) = 7 := by native_decide

/-- Freeing through a shifted pointer leaves the object alive, as `free_dead` says. -/
example : (let (p, s) := addNode (MemMap.empty : MemMap Kind) 7
           let s := Ops.free s (⟨p.raw + 2 ^ 64⟩ : Node)
           (Ops.alive s p, Ops.alive s (⟨p.raw + 2 ^ 64⟩ : Node))) = (true, false) := by
  native_decide

/-! ## A codec cannot be lossy

A user's `Codec` encodes into a word and must round-trip, so a type with more values than a word
has no codec: a `Tree` field is rejected when the schema is written. The two-level `FieldCodec`
that a schema asks for has a private constructor, so a user cannot write one directly and claim
`wide := true`, which would let the logic round-trip a value the run time truncates. Neither of
these compiles, and a file cannot hold code that does not compile:

```lean
instance : Codec Tree := ⟨fun _ => 0, fun _ => .leaf, fun _ => rfl⟩  -- the round trip fails
instance : FieldCodec Tree where …  wide := true …                   -- constructor is private
```
-/

/-! ## Where the seal has to be

Eliminating a store is allowed and harmless: it yields the tables, whose words can only be read
through the primitives. The seal is one level down, on the function inside a `Mem`.
-/

def constantly (s : MemMap Kind) : Nat := MemMap.casesOn (motive := fun _ => Nat) s fun _ _ => 0

example (s : MemMap Kind) : constantly s = 0 := rfl

end Example

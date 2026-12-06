import Test.Graph
import Bytestore.MemPrim.Spec

/-!
# A memory cannot be taken apart

The whole library is ordinary Lean over five memory primitives, so `Mem` is the one type that has
to hold its contents in a `Sealed`: a store is a transparent record of tables of `Mem`s, and
reading one goes through the primitives, where the logic and the run time agree by construction.

This file checks, as part of `lake build`, the attempts to take a memory apart, which must fail
with the errors recorded by `#guard_msgs`; the compiled primitives against the logic; and the
compiled code of a memory, which must be the pointer to its words.
-/

namespace Example
open Bytestore Bytestore.MemPrim

/-! ## The attempts that must fail

Each attempt below is checked by `#guard_msgs`: the file builds only while Lean rejects it with
exactly this error. The seal rests on four behaviours of Lean, and each test names the one it
guards (`DESIGN.md`, "What the seal relies on"):

1. *private* — another file cannot build a `Mem`, reach its field, or build a `Sealed`;
2. *elimination* — taking a `Sealed` apart gives a predicate, a proof of an `∃`, and a `Squash` of an
   opaque type, and none of them yields a value a program can use;
3. *noncomputable* — `Sealed.val` cannot appear in compiled code;
4. *representation* — at run time a `Mem` is the pointer to its words (the last section).

When a Lean upgrade makes one of these fail, the message changed or the attempt was accepted:
read which, and check the behaviour it guards before updating the expected text.
-/

/-! ### The attempt that made the seal necessary

While the function was the structure's own field, `peek` was accepted, `peek (Mem.empty.write 0 7)`
was `7` by `rfl`, and `#eval` printed `0`: the compiled program read the array of words as a
closure. With the field sealed it no longer typechecks. -/

/- Guards 1 and 2: `Mem.casesOn` is public, and what it yields is a `Sealed`, not the function. -/
/--
error: Function expected at
  f
but this term has type
  Sealed (Nat → Nat)

Note: Expected a function because this term is being applied to the argument
  0
-/
#guard_msgs in
def peek (m : Mem) : Nat := Mem.casesOn (motive := fun _ => Nat) m (fun f => f 0)

/-! ### Reaching into a memory -/

/- Guards 1: the constructor of `Mem` is private, so no other file can build one around a
function of its choosing. -/
/-- error: Unknown constant `Bytestore.Mem.mk` -/
#guard_msgs in
def forge : Mem := Mem.mk (Sealed.wrap fun _ => 0)

/- Guards 1: the field is private. -/
/-- error: Field `sealed` from structure `Bytestore.Mem` is private -/
#guard_msgs in
def field (m : Mem) : Sealed (Nat → Nat) := m.sealed

/-! ### Reaching into a `Sealed` -/

/- Guards 1: the constructor of `Sealed` is private. -/
/-- error: Unknown constant `Bytestore.Sealed.mk` -/
#guard_msgs in
def forgeSealed : Sealed Nat := Sealed.mk (· = 0) ⟨0, rfl⟩ Classical.ofNonempty

/- Guards 1: the predicate is a private field. -/
/-- error: Field `pred` from structure `Bytestore.Sealed` is private -/
#guard_msgs in
def pred (s : Sealed Nat) : Prop := s.pred 0

/- Guards 2: `Sealed.casesOn` is public and hands over the predicate, but a predicate cannot be
tested in a program: it has no decision procedure. -/
/--
error: failed to synthesize instance of type class
  Decidable (p 0)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def test (s : Sealed Nat) : Bool :=
  Sealed.casesOn (motive := fun _ => Bool) s (fun p _ _ => decide (p 0))

/- Guards 2: the value sits behind an `∃`, which is a proposition and cannot be eliminated into
data. -/
/--
error: Type mismatch
  Nat
has type
  Type
of sort `Type 1` but is expected to have type
  Prop
of sort `Type`
-/
#guard_msgs in
def witness (s : Sealed Nat) : Nat :=
  Sealed.casesOn (motive := fun _ => Nat) s
    (fun _ u _ => Exists.casesOn (motive := fun _ => Nat) u (fun a _ => a))

/- Guards 2: a `Squash` is consumed only by a function into a subsingleton, so whatever the handle
is at run time, no program can tell one handle from another. -/
/--
error: failed to synthesize instance of type class
  Subsingleton Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def inspect (h : Handle) : Nat := Squash.lift h (fun _ => 0)

/- Guards 3: `Sealed.val` reads the value in the logic, and only there. -/
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Sealed.val', which is 'noncomputable'
-/
#guard_msgs in
def unsealed (s : Sealed Nat) : Nat := s.val

/- Guards 3: and so does `Exists.choose`, the other way to the witness. -/
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Exists.choose', which is 'noncomputable'
-/
#guard_msgs in
def choose (s : Sealed Nat) : Nat :=
  Sealed.casesOn (motive := fun _ => Nat) s (fun _ u _ => u.choose)

/- Guards 3: with the `Sealed` in hand from `Mem.casesOn`, reading the function out of it is
`Sealed.val`, which is `peek` again, in the logic only. -/
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Sealed.val', which is 'noncomputable'
-/
#guard_msgs in
def peekVal (m : Mem) : Nat := Mem.casesOn (motive := fun _ => Nat) m (fun s => s.val 0)

/-! ## The run time agrees with the logic

These run the compiled primitives. Guards 4 from the other side: were a `Mem` compiled as anything
but the pointer to its words, the reads below would not give back what was written.
-/

/-- The value written is the value read, as `Mem.read_write` says. -/
example : Mem.read (Mem.write Mem.empty 0 7) 0 = 7 := by simp

/-- And the compiled program reads the same value. -/
example : Mem.read (Mem.write Mem.empty 0 7) 0 = 7 := by native_decide

/-- Addresses `0` to `n - 1` written with `3 * i + 1`, then the even ones written again with `i`. -/
def filled (n : Nat) : Mem :=
  let m := (List.range n).foldl (fun m i => m.write i (3 * i + 1)) Mem.empty
  (List.range n).foldl (fun m i => if i % 2 = 0 then m.write i i else m) m

/-- Guards 4: many writes, across many times the array grows (from none to `3000` words, past the
first capacity of `512`), then an address far beyond them; every address reads what the laws say,
including the ones past the end, which read `0`. -/
example : (let m := (filled 3000).write 1000000 5
           (List.range 3000).all (fun i => m.read i == if i % 2 = 0 then i else 3 * i + 1) &&
           m.read 3000 == 0 && m.read 999999 == 0 && m.read 1000000 == 5 &&
           m.read 1000001 == 0) = true := by
  native_decide

/-- A field written through the slot map reads back, in the compiled program. -/
example : (let (p, u) := MemPrim.MemMap.alloc (MemPrim.MemMap.empty : MemPrim.MemMap Kind)
             Kind.node (fun | NodeF.label => (7 : UInt32) | NodeF.firstEdge => .nil)
           MemPrim.MemMap.get u p NodeF.label) = (7 : UInt32) := by native_decide

/-! ## What a memory is compiled to

Guards 4 directly. The compiled code of a write and a read passes the memory itself to `c/mem.c`:
no `ctor_get` takes a field out of it and no `ctor` builds one around it, so a `Mem` is the
pointer to its words. Had the compiler erased it as a structure of irrelevant fields, it would show
here as `◾` or a scalar instead of the `tobj` handed to `Words.write`.

This test is meant to break when the compiler's output changes: then read the new IR, check that the
memory is still the pointer handed to `Words.write` and `Words.read`, and update the text.
-/

/--
trace: [Compiler.IR] [result]
    def Example.poke (x_1 : tobj) : tobj :=
      let x_2 : tagged := 5;
      let x_3 : u64 := 5;
      let x_4 : u64 := 7;
      let x_5 : tobj := Bytestore.Words.write x_1 x_3 x_4;
      let x_6 : u64 := Bytestore.Words.read x_5 x_2;
      dec x_5;
      let x_7 : tobj := UInt64.toNat x_6;
      ret x_7
-/
#guard_msgs in
set_option trace.compiler.ir.result true in
def poke (m : Mem) : Nat := (m.write 5 7).read 5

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

A user's `Codec` must round-trip, so a type with more values than its words hold has no codec, and
the two-level `FieldCodec` that a schema asks for has a private constructor, so a user cannot write
one with `wide := true` and let the logic round-trip a value the run time truncates.
-/

/- A codec that drops the high bits of a `Nat` has no round-trip proof. -/
/--
error: Type mismatch
  rfl
has type
  ?m.10 = ?m.10
but is expected to have type
  ((fun x => x✝.toUInt64) 0).toNat = x✝
-/
#guard_msgs in
instance : Codec Nat 1 := ⟨fun a _ => a.toUInt64, fun f => (f 0).toNat, fun _ => rfl⟩

/- The constructor of `FieldCodec` is private. -/
/-- error: invalid {...} notation, constructor for `FieldCodec` is marked as private -/
#guard_msgs in
instance : FieldCodec Nat where
  words := 1
  encN a _ := a
  decN f := f 0
  decN_encN _ := rfl
  encW a _ := a.toUInt64
  decW f := (f 0).toNat
  wide := true

/-! ## Where the seal has to be

Eliminating a store is allowed and harmless: it yields the tables, whose words can only be read
through the primitives. The seal is one level down, on the function inside a `Mem`.
-/

def constantly (s : MemMap Kind) : Nat := MemMap.casesOn (motive := fun _ => Nat) s fun _ _ => 0

example (s : MemMap Kind) : constantly s = 0 := rfl

end Example

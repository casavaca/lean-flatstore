/-!
# Field codecs

A field is stored as a fixed number of words. `Codec α n` says how: `encW` gives the `n` words of
a value and `decW` reads one back from them, with `decW (encW a) = a`. `n` is part of the instance,
so it is known where the schema is written, and the compiled code reads and writes exactly `n`
words with no array in between.

The law makes a codec lossless by construction — a type with more than `2^(64 n)` values has no
codec of `n` words — so a user's codec cannot hand back a value the program never wrote.

Fields of a pointer type are the exception: a pointer is an unbounded `Nat` in the logic, so no
lossless word encoding of it exists. Those codecs are built inside the library, in
`Schema/Class.lean`, through the internal `FieldCodec` class that a `Schema` actually asks for.
-/

namespace Bytestore

/-- How a value of type `α` is stored in `n` words. -/
class Codec (α : Type) (n : outParam Nat) where
  encW : α → Fin n → UInt64
  decW : (Fin n → UInt64) → α
  decW_encW : ∀ a, decW (encW a) = a

attribute [simp] Codec.decW_encW

/-- A codec of one word, from a map to the word and back. -/
@[inline, reducible] def Codec.ofWord {α : Type} (enc : α → UInt64) (dec : UInt64 → α)
    (h : ∀ a, dec (enc a) = a) : Codec α 1 :=
  ⟨fun a _ => enc a, fun ws => dec (ws 0), h⟩

instance : Codec UInt64 1 := .ofWord id id fun _ => rfl
instance : Codec UInt32 1 := .ofWord (·.toUInt64) (·.toUInt32) fun a => by simp
instance : Codec UInt16 1 := .ofWord (·.toUInt64) (·.toUInt16) fun a => by simp
instance : Codec UInt8 1 := .ofWord (·.toUInt64) (·.toUInt8) fun a => by simp
instance : Codec Bool 1 :=
  .ofWord (fun b => if b then 1 else 0) (· != 0) fun b => by cases b <;> decide

end Bytestore

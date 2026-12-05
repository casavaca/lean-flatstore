/-!
# Field codecs

Every field is stored as one word. `Codec α` says how: `encW` and `decW` map values to words and
back, with `decW (encW a) = a`. That law makes a codec lossless by construction — a type with more
than `2^64` values has none — so a user's codec cannot hand back a value the program never wrote.

Fields of a pointer type are the exception: a pointer is an unbounded `Nat` in the logic, so no
lossless word encoding of it exists. Those codecs are built inside the library, in `Schema.lean`,
through the internal `FieldCodec` class that a `Schema` actually asks for.
-/

namespace Bytestore

/-- How a field of type `α` is stored in one word. -/
class Codec (α : Type) where
  encW : α → UInt64
  decW : UInt64 → α
  decW_encW : ∀ a, decW (encW a) = a

attribute [simp] Codec.decW_encW

instance : Codec UInt64 := ⟨id, id, fun _ => rfl⟩
instance : Codec UInt32 := ⟨(·.toUInt64), (·.toUInt32), fun a => by simp⟩
instance : Codec UInt16 := ⟨(·.toUInt64), (·.toUInt16), fun a => by simp⟩
instance : Codec UInt8 := ⟨(·.toUInt64), (·.toUInt8), fun a => by simp⟩
instance : Codec Bool := ⟨fun b => if b then 1 else 0, (· != 0), fun b => by cases b <;> decide⟩

end Bytestore

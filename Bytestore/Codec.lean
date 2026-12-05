/-!
# Field codecs

Every field is stored as one word. `Codec α` says how: `enc` and `dec` map values to words and
back, with `dec (enc a) = a`. The model stores the words as `Nat`; the byte implementation stores
them as `UInt64` through `encW` and `decW`, which must agree with `enc` and `dec` on every word
below `2^64`.

A codec is `wide` when `enc` can exceed `2^64`. Only pointers are wide: a pointer is unbounded in
the logic, and below `2^63` whenever the store handed it out. Writing a wide value of `2^63` or
more aborts the byte implementation (see `DESIGN.md`).

Most codecs encode into a `UInt64`; `Codec.ofWord` builds one from that.
-/

namespace Bytestore

class Codec (α : Type) where
  enc : α → Nat
  dec : Nat → α
  dec_enc : ∀ a, dec (enc a) = a
  encW : α → UInt64
  decW : UInt64 → α
  wide : Bool
  enc_lt : wide = false → ∀ a, enc a < 2 ^ 64
  encW_eq : ∀ a, enc a < 2 ^ 64 → (encW a).toNat = enc a
  decW_eq : ∀ w, decW w = dec w.toNat

attribute [simp] Codec.dec_enc

/-- A codec from an encoding into one `UInt64`. -/
@[inline, instance_reducible] def Codec.ofWord {α : Type} (enc : α → UInt64) (dec : UInt64 → α)
    (h : ∀ a, dec (enc a) = a) : Codec α where
  enc a := (enc a).toNat
  dec n := dec n.toUInt64
  dec_enc a := by simp [h]
  encW := enc
  decW := dec
  wide := false
  enc_lt _ a := (enc a).toNat_lt
  encW_eq _ _ := rfl
  decW_eq w := by simp

instance : Codec UInt64 := .ofWord id id fun _ => rfl
instance : Codec UInt32 := .ofWord (·.toUInt64) (·.toUInt32) fun a => by simp
instance : Codec UInt16 := .ofWord (·.toUInt64) (·.toUInt16) fun a => by simp
instance : Codec UInt8 := .ofWord (·.toUInt64) (·.toUInt8) fun a => by simp
instance : Codec Bool := .ofWord (fun b => if b then 1 else 0) (· != 0) fun b => by cases b <;> decide

end Bytestore

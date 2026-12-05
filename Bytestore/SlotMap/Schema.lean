import Bytestore.Codec

/-!
# Schemas and pointers

A schema lists the kinds of objects and, for each kind, its fields and their types. Every field
type has a `Codec`, so a field is one word.
-/

namespace Bytestore

/-! ## What a field codec is inside the library

`Schema` asks for a `FieldCodec`, which has both levels: the `Nat` encoding the model stores and
the `UInt64` encoding the byte implementation stores, and says they agree below `2^64`. Its
constructor is private, and the only ways to get one are the two instances below: from a user's
`Codec`, where `wide` is `false` and the `Nat` encoding is the word; and for a pointer type, where
`wide` is `true` because a pointer is an unbounded `Nat`. So a user cannot claim a lossy encoding
by writing `wide := true` themselves.
-/

/-- A field codec: the model's `Nat` encoding, the implementation's `UInt64` encoding, and the
agreement between them. `wide` says the `Nat` encoding can reach `2^64`, which only a pointer
does. -/
class FieldCodec (α : Type) where
  private mk ::
  enc : α → Nat
  dec : Nat → α
  dec_enc : ∀ a, dec (enc a) = a
  encW : α → UInt64
  decW : UInt64 → α
  wide : Bool
  enc_lt : wide = false → ∀ a, enc a < 2 ^ 64
  encW_eq : ∀ a, enc a < 2 ^ 64 → (encW a).toNat = enc a
  decW_eq : ∀ w, decW w = dec w.toNat

attribute [simp] FieldCodec.dec_enc

/-- A user's codec is a field codec whose `Nat` encoding is the word. -/
instance (priority := low) {α : Type} [Codec α] : FieldCodec α where
  enc a := (Codec.encW a).toNat
  dec n := Codec.decW n.toUInt64
  dec_enc a := by simp
  encW := Codec.encW
  decW := Codec.decW
  wide := false
  enc_lt _ a := (Codec.encW a).toNat_lt
  encW_eq _ _ := rfl
  decW_eq w := by simp

class Schema (K : Type) where
  Field : K → Type
  Ty : {k : K} → Field k → Type
  /-- A number for each kind, written into the header of every object of that kind. Distinct
  kinds get distinct numbers, which is what makes a `Ptr k` dead on an object of another kind. -/
  kindIdx : K → Nat
  kindIdx_lt : ∀ k, kindIdx k < 2 ^ 31
  kindIdx_inj : ∀ {k k' : K}, kindIdx k = kindIdx k' → k = k'
  /-- The number of words in a slot: every kind's fields fit in it. -/
  width : Nat
  width_lt : width < 2 ^ 16
  /-- The word of the slot that a field lives in. -/
  index : {k : K} → Field k → Nat
  index_lt : ∀ {k} (f : Field k), index f < width
  index_inj : ∀ {k} {f g : Field k}, index f = index g → f = g
  /-- Every field of a kind, so that `alloc` can initialize them all. -/
  fields : (k : K) → List (Field k)
  mem_fields : ∀ {k} (f : Field k), f ∈ fields k
  codec : {k : K} → (f : Field k) → FieldCodec (Ty f)
  /-- What a dead pointer reads. -/
  dflt : {k : K} → (f : Field k) → Ty f

/-- A pointer to an object of kind `k`: `slot * 2^20 + generation`.

A pointer from `alloc`, or read out of a field, has `raw < 2^64`, so the byte implementation keeps
it in one word losslessly and needs no check when writing one. `Ptr.ofWord` builds such a pointer
from a word; `Ptr.mk` takes any `Nat`, and a store that a larger one was written to is outside
what `Refine.lean` covers. -/
structure Ptr {K : Type} (k : K) where
  raw : Nat
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

/-- Aborts the process: a pointer whose `raw` does not fit in 63 bits is being written into a
field (`c/mem.c`). -/
@[never_extract, extern "bytestore_panic_pointer_range"]
opaque panicPointerRange (raw : @& Nat) : UInt64

@[inline] def ptrWordImpl (n : Nat) : UInt64 :=
  if n ≤ 9223372036854775807 then n.toUInt64 else panicPointerRange n

/-- The word a pointer is stored as. In the logic it is `n.toUInt64`; at run time an `n` that does
not fit in 63 bits aborts instead of being truncated, so a field never reads back a different
pointer from the one written. `alloc` returns no such pointer before the slot limit aborts. -/
@[implemented_by ptrWordImpl] def ptrWord (n : Nat) : UInt64 := n.toUInt64

/-- The pointer with the given word. -/
@[inline] def Ptr.ofWord {K : Type} {k : K} (w : UInt64) : Ptr k := ⟨w.toNat⟩

instance {K : Type} {k : K} : FieldCodec (Ptr k) where
  enc p := p.raw
  dec n := ⟨n⟩
  dec_enc _ := rfl
  encW p := ptrWord p.raw
  decW w := ⟨w.toNat⟩
  wide := true
  enc_lt h := nomatch h
  encW_eq p h := by simp [ptrWord, Nat.mod_eq_of_lt h]
  decW_eq _ := rfl

/-- A pointer field that can be absent. `nil` is `0`, which is never a live pointer. -/
structure PtrN {K : Type} (k : K) where
  raw : Nat
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

namespace PtrN
variable {K : Type} {k : K}

@[inline] def nil : PtrN k := ⟨0⟩
@[inline] def of (p : Ptr k) : PtrN k := ⟨p.raw⟩
@[inline] def toOption (q : PtrN k) : Option (Ptr k) :=
  if q.raw == 0 then none else some ⟨q.raw⟩

@[simp] theorem toOption_nil : (nil : PtrN k).toOption = none := by simp [toOption, nil]

@[simp] theorem toOption_of {p : Ptr k} (h : p.raw ≠ 0) : (of p).toOption = some p := by
  simp [toOption, of, h]

end PtrN

instance {K : Type} {k : K} : FieldCodec (PtrN k) where
  enc q := q.raw
  dec n := ⟨n⟩
  dec_enc _ := rfl
  encW q := ptrWord q.raw
  decW w := ⟨w.toNat⟩
  wide := true
  enc_lt h := nomatch h
  encW_eq q h := by simp [ptrWord, Nat.mod_eq_of_lt h]
  decW_eq _ := rfl

open Schema

/-- Where a field of an object lives. Two field accesses touch the same word exactly when their
locations are equal. -/
def loc {K : Type} [Schema K] {k : K} (p : Ptr k) (f : Field k) : Nat × Nat × Nat :=
  (kindIdx k, p.raw, index f)

end Bytestore

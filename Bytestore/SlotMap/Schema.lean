import Bytestore.Codec

/-!
# Schemas and pointers

A schema lists the kinds of objects and, for each kind, its fields and their types. Every field
type has a `Codec`, so a field is one word.
-/

namespace Bytestore

class Schema (K : Type) where
  Field : K → Type
  Ty : {k : K} → Field k → Type
  /-- A number for each kind, distinct for distinct kinds. -/
  kindIdx : K → Nat
  kindIdx_lt : ∀ k, kindIdx k < 2 ^ 31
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
  codec : {k : K} → (f : Field k) → Codec (Ty f)
  /-- What a dead pointer reads. -/
  dflt : {k : K} → (f : Field k) → Ty f

/-- A pointer to an object of kind `k`: `slot * 2^20 + generation`. The pointer `⟨0⟩` (the
default) is never live, since generations start at `1`. -/
structure Ptr {K : Type} (k : K) where
  raw : Nat
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

instance {K : Type} {k : K} : Codec (Ptr k) where
  enc p := p.raw
  dec n := ⟨n⟩
  dec_enc _ := rfl
  encW p := p.raw.toUInt64
  decW w := ⟨w.toNat⟩
  wide := true
  enc_lt h := nomatch h
  encW_eq p h := by simp [Nat.mod_eq_of_lt h]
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

instance {K : Type} {k : K} : Codec (PtrN k) where
  enc q := q.raw
  dec n := ⟨n⟩
  dec_enc _ := rfl
  encW q := q.raw.toUInt64
  decW w := ⟨w.toNat⟩
  wide := true
  enc_lt h := nomatch h
  encW_eq q h := by simp [Nat.mod_eq_of_lt h]
  decW_eq _ := rfl

open Schema

/-- Where a field of an object lives. Two field accesses touch the same word exactly when their
locations are equal. -/
def loc {K : Type} [Schema K] {k : K} (p : Ptr k) (f : Field k) : Nat × Nat × Nat :=
  (kindIdx k, p.raw, index f)

end Bytestore

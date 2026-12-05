import Bytestore.Codec

/-!
# Schemas and the store interface

A schema lists the kinds of objects and, for each kind, its fields and their types. Every field
type has a `WordCodec`, so a field is one 64-bit word. A store holds objects of these kinds and
hands out typed pointers.

The `Store` laws are what client proofs use. They are stated for every pointer, live or dead,
and need no invariant from the client.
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
  /-- The word of the slot that a field lives in. -/
  index : {k : K} → Field k → Nat
  index_lt : ∀ {k} (f : Field k), index f < width
  index_inj : ∀ {k} {f g : Field k}, index f = index g → f = g
  /-- Every field of a kind, so that `alloc` can initialize them all. -/
  fields : (k : K) → List (Field k)
  mem_fields : ∀ {k} (f : Field k), f ∈ fields k
  codec : {k : K} → (f : Field k) → WordCodec (Ty f)
  /-- What a dead pointer reads. -/
  dflt : {k : K} → (f : Field k) → Ty f

open Schema

/-- A pointer to an object of kind `k`: a slot and a generation, packed in one word. -/
structure Ptr {K : Type} (k : K) where
  raw : UInt64
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

instance {K : Type} {k : K} : WordCodec (Ptr k) where
  enc p := p.raw
  dec w := ⟨w⟩
  dec_enc _ := rfl

/-- A pointer field that can be absent: one word, with `nilRaw` standing for "no pointer".
A field of type `Option (Ptr k)` would not fit in a word injectively, so the library stores this
and the user calls `toOption`. -/
structure PtrN {K : Type} (k : K) where
  raw : UInt64
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

/-- The word that stands for "no pointer". The arena never hands out a pointer with this word
(it would need both 2^32 slots and 2^32 generations of the last one). -/
def nilRaw : UInt64 := 18446744073709551615

namespace PtrN
variable {K : Type} {k : K}

@[inline] def nil : PtrN k := ⟨nilRaw⟩
@[inline] def of (p : Ptr k) : PtrN k := ⟨p.raw⟩
@[inline] def toOption (q : PtrN k) : Option (Ptr k) :=
  if q.raw == nilRaw then none else some ⟨q.raw⟩

@[simp] theorem toOption_nil : (nil : PtrN k).toOption = none := by simp [toOption, nil]

@[simp] theorem toOption_of {p : Ptr k} (h : p.raw ≠ nilRaw) : (of p).toOption = some p := by
  simp [toOption, of, h]

end PtrN

instance {K : Type} {k : K} : WordCodec (PtrN k) where
  enc q := q.raw
  dec w := ⟨w⟩
  dec_enc _ := rfl

/-- Where a field of an object lives. Two field accesses touch the same word exactly when their
locations are equal. -/
def loc {K : Type} [Schema K] {k : K} (p : Ptr k) (f : Field k) : Nat × UInt64 × Nat :=
  (kindIdx k, p.raw, index f)

class Store (S : Type) (K : outParam Type) [Schema K] where
  /-- A store with no objects. -/
  empty : S
  get : S → {k : K} → Ptr k → (f : Field k) → Ty f
  set : S → {k : K} → Ptr k → (f : Field k) → Ty f → S
  alive : S → {k : K} → Ptr k → Bool
  canAlloc : S → Bool
  /-- A new object of kind `k` with fields `init`. -/
  alloc : S → (k : K) → ((f : Field k) → Ty f) → Ptr k × S
  /-- Free an object; freeing a dead pointer does nothing. -/
  free : S → {k : K} → Ptr k → S
  /-- Writing a field of a live object, then reading it, gives the written value. -/
  get_set_eq : ∀ (s : S) {k : K} (p : Ptr k) (f : Field k) (v : Ty f),
    alive s p → get (set s p f v) p f = v
  /-- Writing one location leaves every other location unchanged. -/
  get_set_ne : ∀ (s : S) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k) (g : Field k') (v : Ty f),
    loc p f ≠ loc q g → get (set s p f v) q g = get s q g
  /-- A dead pointer reads the default value. -/
  get_dead : ∀ (s : S) {k : K} (p : Ptr k) (f : Field k), alive s p = false → get s p f = dflt f
  /-- Writing a field does not change which objects are alive. -/
  alive_set : ∀ (s : S) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k'),
    alive (set s p f v) q = alive s q
  /-- `alloc` returns a pointer that was dead and is now alive, with the given fields, and
  leaves every other object as it was. -/
  alloc_fresh : ∀ (s : S) (k : K) (init : (f : Field k) → Ty f), canAlloc s →
    alive (alloc s k init).2 (alloc s k init).1 ∧ alive s (alloc s k init).1 = false ∧
    (∀ f, get (alloc s k init).2 (alloc s k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (alloc s k init).1.raw) →
      alive (alloc s k init).2 q = alive s q ∧ get (alloc s k init).2 q g = get s q g
  /-- After `free`, the pointer is dead and every other object is as it was. -/
  free_dead : ∀ (s : S) {k : K} (p : Ptr k),
    alive (free s p) p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      alive (free s p) q = alive s q ∧ get (free s p) q g = get s q g

/-- `get_set_ne` for two fields of the same object. -/
theorem Store.get_set_field {S K : Type} [Schema K] [Store S K] (s : S) {k : K} (p : Ptr k)
    {f g : Field k} (v : Ty f) (h : f ≠ g) : Store.get (Store.set s p f v) p g = Store.get s p g :=
  Store.get_set_ne s p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

end Bytestore

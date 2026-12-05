import Bytestore.SlotMap.Model

/-!
# The slot map

`SlotMap K` is the type a user works with: it hands out a `Ptr k` when an object of kind `k` is
allocated, and the pointer leads straight to the object's fields.

This file is the whole user-facing interface. It is the model of `Model.lean` under another name,
so the laws below hold with no capacity limit; `Impl.lean` replaces every operation at run time
with one that keeps the words in byte arrays, and `Refine.lean` proves the two agree.

```lean
-- the user's side
let (p, s) := s.alloc .node fun | .label => 7 | .next => .nil
let s := s.set p .label 8
if h : s.alive p then s.getA p .label h else 0
let s := s.free p
```
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

/-- A slot map over the kinds `K`. -/
def SlotMap (K : Type) [Schema K] : Type := Model K

namespace SlotMap

/-- A slot map with no objects. -/
def empty : SlotMap K := Model.empty

instance : Inhabited (SlotMap K) := ⟨empty⟩

/-- Whether `p` points at a live object. -/
@[inline] def alive (s : SlotMap K) {k : K} (p : Ptr k) : Bool := Model.alive s p

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[inline] def get (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f := Model.get s p f

/-- `get` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def getA (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (h : s.alive p) : Ty f :=
  Model.getA s p f h

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing. -/
@[inline] def set (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : SlotMap K :=
  Model.set s p f v

/-- A new object of kind `k` with fields `init`. -/
@[inline] def alloc (s : SlotMap K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × SlotMap K :=
  Model.alloc s k init

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[inline] def free (s : SlotMap K) {k : K} (p : Ptr k) : SlotMap K := Model.free s p

/-- `p` has been freed from `s`: its slot has moved past `p`'s generation, or is dead at it. -/
def Freed (s : SlotMap K) {k : K} (p : Ptr k) : Prop := Model.Freed s p.raw

/-! ## The laws -/

/-- Writing a field of a live object, then reading it, gives the written value. -/
theorem get_set_self (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : s.alive p) : (s.set p f v).get p f = v := Model.get_set_self s p f v h

/-- Writing one location leaves every other location unchanged. -/
theorem get_set_other (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (s.set p f v).get q g = s.get q g :=
  Model.get_set_other s p q f g v hne

/-- `get_set_other` for two fields of the same object. -/
theorem get_set_field (s : SlotMap K) {k : K} (p : Ptr k) {f g : Field k} (v : Ty f)
    (h : f ≠ g) : (s.set p f v).get p g = s.get p g :=
  get_set_other s p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

/-- A dead pointer reads the default value. -/
theorem get_dead (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (h : s.alive p = false) :
    s.get p f = dflt f := Model.get_dead s p f h

/-- `getA` reads what `get` reads. -/
theorem getA_eq_get (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (h : s.alive p) :
    s.getA p f h = s.get p f := Model.getA_eq_get s p f h

/-- Writing a field does not change which objects are alive. -/
theorem alive_set (s : SlotMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (s.set p f v).alive q = s.alive q := Model.alive_set s p f v q

/-- A live pointer is not the default pointer `⟨0⟩`. -/
theorem raw_ne_zero (s : SlotMap K) {k : K} (p : Ptr k) (h : s.alive p) : p.raw ≠ 0 :=
  Model.alive_raw_ne_zero s p h

/-- `alloc` returns a pointer that was dead and is now alive with the given fields, and leaves
every other object as it was. -/
theorem alloc_fresh (s : SlotMap K) (k : K) (init : (f : Field k) → Ty f) :
    (s.alloc k init).2.alive (s.alloc k init).1 ∧ s.alive (s.alloc k init).1 = false ∧
    (∀ f, (s.alloc k init).2.get (s.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (s.alloc k init).1.raw) →
      (s.alloc k init).2.alive q = s.alive q ∧ (s.alloc k init).2.get q g = s.get q g :=
  Model.alloc_fresh s k init

/-- After `free`, the pointer is dead and every other object is as it was. -/
theorem free_dead (s : SlotMap K) {k : K} (p : Ptr k) :
    (s.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (s.free p).alive q = s.alive q ∧ (s.free p).get q g = s.get q g :=
  Model.free_dead s p

/-! ## Freed pointers stay dead

`free` establishes `Freed`, every operation preserves it, and it implies the pointer is dead. So a
pointer that has been freed reads as dead in every store reached from there, however many
operations later: generations are not reused, because a slot is retired when its last generation
is freed.
-/

theorem freed_free_self (s : SlotMap K) {k : K} (p : Ptr k) (h : s.alive p) : (s.free p).Freed p :=
  Model.freed_free_self s p h

theorem not_alive_of_freed (s : SlotMap K) {k : K} (p : Ptr k) (h : s.Freed p) :
    s.alive p = false := Model.not_alive_of_freed s p h

theorem freed_set (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : s.Freed p) : (s.set q f v).Freed p := Model.freed_set s q f v h

theorem freed_free (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : s.Freed p) :
    (s.free q).Freed p := Model.freed_free s q h

theorem freed_alloc (s : SlotMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : s.Freed p) : (s.alloc k' init).2.Freed p := Model.freed_alloc s k' init h

end SlotMap

end Bytestore

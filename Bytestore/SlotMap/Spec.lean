import Bytestore.SlotMap.Model
import Bytestore.SlotMap.Impl
import Bytestore.Sealed

/-!
# The slot map

`SlotMap K` is the type a user works with: it hands out a `Ptr k` when an object of kind `k` is
allocated, and the pointer leads straight to the object's fields.

This file is the whole user-facing interface. It holds the model of `Model.lean`, sealed, so the
laws below hold with no capacity limit; `Impl.lean` replaces every operation at run time with one
that keeps the words in byte arrays, and `Refine.lean` proves the two agree.

A field's type is `Ty f`, so the value a user passes in or reads back goes through an accessor of
the type they mean, as `Test/Graph.lean` writes them:

```lean
@[inline] def label (s : SlotMap Kind) (p : Node) : UInt32 := s.get p NodeF.label
@[inline] def addNode (s : SlotMap Kind) (lbl : UInt32) : Node × SlotMap Kind :=
  s.alloc Kind.node fun | NodeF.label => lbl | NodeF.firstEdge => .nil

let (p, s) := addNode SlotMap.empty 7
let s := s.set p NodeF.label 8
let s := s.free p
```
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K]

/-- A slot map over the kinds `K`.

In the logic it is a sealed `Model K`. The constructor is private, so a value of this type is
only ever built by the operations below, every one of which runs as the byte implementation at
run time; and the model is sealed, so no compiled program can take a value apart and read the
byte implementation as a model (see `Sealed.lean`). -/
structure SlotMap (K : Type) [Schema K] where
  private mk ::
  private sealed : Sealed (Model K)

namespace SlotMap

/-- The model a slot map stands for. Noncomputable: a program cannot read it. -/
private noncomputable def toModel (s : SlotMap K) : Model K := s.sealed.val

private noncomputable def ofModel (m : Model K) : SlotMap K := ⟨Sealed.wrap m⟩

@[simp] private theorem toModel_ofModel (m : Model K) : (ofModel m).toModel = m := by
  simp [toModel, ofModel]

/-! ## Operations

Each operation is the model's, and is replaced at run time by the byte implementation of
`Impl.lean`. The two agree while the store holds fewer than `2^43` slots; see `Refine.lean`.
-/

unsafe def emptyImpl : SlotMap K := unsafeCast (Impl.empty (K := K))

/-- A slot map with no objects. -/
@[implemented_by emptyImpl] def empty : SlotMap K := ofModel Model.empty

instance : Inhabited (SlotMap K) := ⟨empty⟩

@[inline] unsafe def aliveImpl (s : SlotMap K) {k : K} (p : Ptr k) : Bool := Impl.alive (unsafeCast s) p

/-- Whether `p` points at a live object. -/
@[implemented_by aliveImpl] def alive (s : SlotMap K) {k : K} (p : Ptr k) : Bool :=
  Model.alive s.toModel p

@[inline] unsafe def getImpl (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  Impl.get (unsafeCast s) p f

/-- The field `f` of the object `p`. A dead pointer reads `dflt f`. -/
@[implemented_by getImpl] def get (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  Model.get s.toModel p f

@[inline] unsafe def getAImpl (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (_h : s.alive p) : Ty f :=
  Impl.getA (unsafeCast s) p f (by rw [Impl.alive]; exact lcProof)

/-- `get` for a pointer known to be alive: it does not check liveness at run time. -/
@[implemented_by getAImpl] def getA (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k)
    (h : s.alive p) : Ty f :=
  Model.getA s.toModel p f h

@[inline] unsafe def setImpl (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : SlotMap K :=
  unsafeCast (Impl.set (unsafeCast s) p f v)

/-- Write the field `f` of the object `p`. Writing through a dead pointer changes nothing. -/
@[implemented_by setImpl] def set (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    SlotMap K := ofModel (Model.set s.toModel p f v)

@[inline] unsafe def allocImpl (s : SlotMap K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × SlotMap K :=
  let (p, s) := Impl.alloc (unsafeCast s) k init
  (p, unsafeCast s)

/-- A new object of kind `k` with fields `init`. -/
@[implemented_by allocImpl] def alloc (s : SlotMap K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × SlotMap K :=
  ((Model.alloc s.toModel k init).1, ofModel (Model.alloc s.toModel k init).2)

@[inline] unsafe def freeImpl (s : SlotMap K) {k : K} (p : Ptr k) : SlotMap K :=
  unsafeCast (Impl.free (unsafeCast s) p)

/-- Free the object `p`. Freeing a dead pointer changes nothing. -/
@[implemented_by freeImpl] def free (s : SlotMap K) {k : K} (p : Ptr k) : SlotMap K :=
  ofModel (Model.free s.toModel p)

/-- `p` has been freed from `s`: its slot has moved past `p`'s generation, or is dead at it. -/
def Freed (s : SlotMap K) {k : K} (p : Ptr k) : Prop := Model.Freed s.toModel (Model.gr p)

/-! ## The laws

Each law is the model's: the proofs unfold an operation to the model's and drop the seal. -/

set_option linter.unusedSimpArgs false

/-- Writing a field of a live object, then reading it, gives the written value. -/
theorem get_set_self (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : s.alive p) : (s.set p f v).get p f = v := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.get_set_self s.toModel p f v h

/-- Writing one location leaves every other location unchanged. -/
theorem get_set_other (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (s.set p f v).get q g = s.get q g := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.get_set_other s.toModel p q f g v hne

/-- `get_set_other` for two fields of the same object. -/
theorem get_set_field (s : SlotMap K) {k : K} (p : Ptr k) {f g : Field k} (v : Ty f)
    (h : f ≠ g) : (s.set p f v).get p g = s.get p g :=
  get_set_other s p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

/-- A dead pointer reads the default value. -/
theorem get_dead (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (h : s.alive p = false) :
    s.get p f = dflt f := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.get_dead s.toModel p f h

/-- `getA` reads what `get` reads. -/
theorem getA_eq_get (s : SlotMap K) {k : K} (p : Ptr k) (f : Field k) (h : s.alive p) :
    s.getA p f h = s.get p f := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.getA_eq_get s.toModel p f h

/-- Writing a field does not change which objects are alive. -/
theorem alive_set (s : SlotMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (s.set p f v).alive q = s.alive q := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.alive_set s.toModel p f v q

/-- A live pointer is not the default pointer `⟨0⟩`. -/
theorem raw_ne_zero (s : SlotMap K) {k : K} (p : Ptr k) (h : s.alive p) : p.raw ≠ 0 := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.alive_raw_ne_zero s.toModel p h

/-- `alloc` returns a pointer that was dead and is now alive with the given fields, and leaves
every other object as it was. -/
theorem alloc_fresh (s : SlotMap K) (k : K) (init : (f : Field k) → Ty f) :
    (s.alloc k init).2.alive (s.alloc k init).1 ∧ s.alive (s.alloc k init).1 = false ∧
    (∀ f, (s.alloc k init).2.get (s.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (s.alloc k init).1.raw) →
      (s.alloc k init).2.alive q = s.alive q ∧ (s.alloc k init).2.get q g = s.get q g := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.alloc_fresh s.toModel k init

/-- After `free`, the pointer is dead and every other object is as it was. -/
theorem free_dead (s : SlotMap K) {k : K} (p : Ptr k) :
    (s.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (s.free p).alive q = s.alive q ∧ (s.free p).get q g = s.get q g := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.free_dead s.toModel p

/-! ## Freed pointers stay dead

`free` establishes `Freed`, every operation preserves it, and it implies the pointer is dead. So a
pointer that has been freed reads as dead in every store reached from there, however many
operations later: generations are not reused, because a slot is retired when its last generation
is freed.
-/

theorem freed_free_self (s : SlotMap K) {k : K} (p : Ptr k) (h : s.alive p) :
    (s.free p).Freed p := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.freed_free_self s.toModel p h

theorem not_alive_of_freed (s : SlotMap K) {k : K} (p : Ptr k) (h : s.Freed p) :
    s.alive p = false := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.not_alive_of_freed s.toModel p h

theorem freed_set (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : s.Freed p) : (s.set q f v).Freed p := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.freed_set s.toModel q f v h

theorem freed_free (s : SlotMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : s.Freed p) :
    (s.free q).Freed p := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.freed_free s.toModel q h

theorem freed_alloc (s : SlotMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : s.Freed p) : (s.alloc k' init).2.Freed p := by
  try simp only [get, set, alive, alloc, free, Freed, toModel_ofModel]
  exact Model.freed_alloc s.toModel k' init h

end SlotMap

end Bytestore

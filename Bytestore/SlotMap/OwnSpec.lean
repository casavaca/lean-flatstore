import Bytestore.SlotMap.OwnModel
import Bytestore.SlotMap.OwnImpl
import Bytestore.Sealed

/-!
# The owning slot map

`OwnMap K` is a slot map whose schema marks some pointer fields as *own fields*. Every object has
at most one owner, and an object is freed through its owner, so an own field of a live object
always holds a live object. That is the invariant `Wf`, which this type carries, so the laws below
hold for every `OwnMap` with no hypothesis.

What it buys is `LivePtr u k`: a pointer together with a proof that it is alive in the store `u`.
`getL` reads a field through one without checking liveness at run time, and `childN` walks an own
field without checking either, because the invariant already says the result is alive. A weak
pointer — an ordinary field of type `Ptr` or `PtrN` — is checked on use, as in the plain slot map.

Walking an own chain needs no liveness check anywhere in the loop: `childN` gives the own field's
pointer, `raw ≠ 0` says the field is not empty, and `live` turns that into a `LivePtr` whose reads
are unchecked. `oSumEdges` in `Test/OwnGraph.lean` is such a walk.
-/

namespace Bytestore
open Schema OwnSchema

variable {K : Type} [OwnSchema K]

/-- A slot map with ownership: in the logic, a sealed model that satisfies the invariant. The
constructor is private, so a value is only ever built by the operations below, each of which
carries the invariant; the model is sealed, so no compiled program can read the byte
implementation as a model (see `Sealed.lean`). -/
structure OwnMap (K : Type) [OwnSchema K] where
  private mk ::
  private sealed : Sealed {t : OwnModel K // t.Wf}

namespace OwnMap

/-- The model a store stands for. Noncomputable: a program cannot read it. -/
private noncomputable def t (u : OwnMap K) : OwnModel K := u.sealed.val.1

private theorem wf (u : OwnMap K) : u.t.Wf := u.sealed.val.2

private noncomputable def ofModel (t : OwnModel K) (h : t.Wf) : OwnMap K := ⟨Sealed.wrap ⟨t, h⟩⟩

@[simp] private theorem t_ofModel (t : OwnModel K) (h : t.Wf) : OwnMap.t (ofModel t h) = t := by
  show (Sealed.wrap (⟨t, h⟩ : {t : OwnModel K // t.Wf})).val.1 = t
  rw [Sealed.val_wrap]

private theorem ext' {u v : OwnMap K} (h : u.t = v.t) : u = v := by
  obtain ⟨a⟩ := u; obtain ⟨b⟩ := v
  congr 1
  exact Sealed.val_inj (Subtype.ext h)

/-! ## Operations -/

unsafe def emptyImpl : OwnMap K := unsafeCast (OwnImpl.empty (K := K))

@[implemented_by emptyImpl] def empty : OwnMap K := ofModel OwnModel.empty OwnModel.wf_empty

instance : Inhabited (OwnMap K) := ⟨empty⟩

@[inline] unsafe def aliveImpl (u : OwnMap K) {k : K} (p : Ptr k) : Bool :=
  OwnImpl.alive (unsafeCast u) p

/-- Whether `p` points at a live object. -/
@[implemented_by aliveImpl] def alive (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.t.alive p

@[inline] unsafe def getImpl (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  OwnImpl.get (unsafeCast u) p f

/-- A data field of `p`; a dead pointer reads `dflt f`. -/
@[implemented_by getImpl] def get (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  u.t.get p f

@[inline] unsafe def getAImpl (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (_h : u.alive p) : Ty f :=
  OwnImpl.getA (unsafeCast u) p f lcProof

/-- A data field of a pointer known to be alive: no liveness check at run time. -/
@[implemented_by getAImpl] def getA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (h : u.alive p) : Ty f := u.t.m.getA p f h

@[inline] unsafe def setImpl (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    OwnMap K := unsafeCast (OwnImpl.set (unsafeCast u) p f v)

/-- Write a data field. Writing through a dead pointer changes nothing. -/
@[implemented_by setImpl] def set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    OwnMap K := ofModel (u.t.set p f v) (OwnModel.wf_set u.wf p f v)

@[inline] unsafe def childImpl (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) : PtrN (target o) :=
  OwnImpl.child (unsafeCast u) x o

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[implemented_by childImpl] def child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) :
    PtrN (target o) := u.t.child x o

@[inline] unsafe def ownedImpl (u : OwnMap K) {k : K} (p : Ptr k) : Bool :=
  OwnImpl.owned (unsafeCast u) p

/-- Whether some own field holds `p`. `free` does nothing to an owned object. -/
@[implemented_by ownedImpl] def owned (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.t.owned p

@[inline] unsafe def allocImpl (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnMap K :=
  match OwnImpl.alloc (unsafeCast u) k init with
  | (p, t) => (p, unsafeCast t)

/-- A new object with the given data fields, empty own fields and no owner. -/
@[implemented_by allocImpl] def alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnMap K :=
  ((u.t.alloc k init).1, ofModel (u.t.alloc k init).2 (OwnModel.wf_alloc u.wf k init))

@[inline] unsafe def putImpl (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) : OwnMap K := unsafeCast (OwnImpl.put (unsafeCast u) n o c)

/-- Put `c` in the own field `o` of `n`. Does nothing unless `n` and `c` are alive, `c` has no
owner and the field is empty. -/
@[implemented_by putImpl] def put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) : OwnMap K := ofModel (u.t.put n o c) (OwnModel.wf_put u.wf n o c)

@[inline] unsafe def takeImpl (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnMap K :=
  match OwnImpl.take (unsafeCast u) n o with
  | (q, t) => (q, unsafeCast t)

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. -/
@[implemented_by takeImpl] def take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    PtrN (target o) × OwnMap K :=
  ((u.t.take n o).1, ofModel (u.t.take n o).2 (OwnModel.wf_take u.wf n o))

@[inline] unsafe def freeImpl (u : OwnMap K) {k : K} (p : Ptr k) : OwnMap K :=
  unsafeCast (OwnImpl.free (unsafeCast u) p)

/-- Free `p`, unless it is dead or owned. What its own fields held stays alive and loses its
owner. -/
@[implemented_by freeImpl] def free (u : OwnMap K) {k : K} (p : Ptr k) : OwnMap K :=
  ofModel (u.t.free p) (OwnModel.wf_free u.wf p)

@[inline] unsafe def freeAtImpl (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) : OwnMap K :=
  unsafeCast (OwnImpl.freeAt (unsafeCast u) n o)

/-- Take the object out of own field `o` of `n` and free it. -/
@[implemented_by freeAtImpl] def freeAt (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    OwnMap K := ofModel (u.t.freeAt n o) (OwnModel.wf_freeAt u.wf n o)

@[inline] unsafe def allocIntoImpl (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnMap K :=
  match OwnImpl.allocInto (unsafeCast u) n o init with
  | (c, t) => (c, unsafeCast t)

/-- Allocate an object and put it in own field `o` of `n`. -/
@[implemented_by allocIntoImpl] def allocInto (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Ptr (target o) × OwnMap K :=
  let c := (u.t.alloc (target o) init).1
  (c, (ofModel (u.t.alloc (target o) init).2 (OwnModel.wf_alloc u.wf _ init)).put n o c)

/-! ## The model of each operation

`t_ofModel` cannot be a `simp` lemma: its left-hand side has the invariant proof as an argument,
whose type mentions the model, so `simp` will not rewrite with it. These unfold each operation
instead, and the laws below are proved through them.
-/

@[simp] private theorem t_empty : (empty : OwnMap K).t = OwnModel.empty := t_ofModel _ OwnModel.wf_empty

@[simp] private theorem t_set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).t = u.t.set p f v := t_ofModel _ (OwnModel.wf_set u.wf p f v)

@[simp] private theorem t_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.t = (u.t.alloc k init).2 :=
  t_ofModel _ (OwnModel.wf_alloc u.wf k init)

@[simp] private theorem fst_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).1 = (u.t.alloc k init).1 := rfl

@[simp] private theorem t_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) : (u.put n o c).t = u.t.put n o c :=
  t_ofModel _ (OwnModel.wf_put u.wf n o c)

@[simp] private theorem t_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    (u.take n o).2.t = (u.t.take n o).2 := t_ofModel _ (OwnModel.wf_take u.wf n o)

@[simp] private theorem fst_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    (u.take n o).1 = (u.t.take n o).1 := rfl

@[simp] private theorem t_free (u : OwnMap K) {k : K} (p : Ptr k) :
    (u.free p).t = u.t.free p := t_ofModel _ (OwnModel.wf_free u.wf p)

@[simp] private theorem t_freeAt (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    (u.freeAt n o).t = u.t.freeAt n o := t_ofModel _ (OwnModel.wf_freeAt u.wf n o)

/-! ## Live pointers

`LivePtr u k` is a pointer alive in the store `u`. It is one field at run time, the pointer: the
proof is erased.
-/

/-- A pointer alive in the store `u`. -/
structure LivePtr (u : OwnMap K) (k : K) where
  ptr : Ptr k
  alive : u.alive ptr

namespace LivePtr

/-- Build one from a pointer whose liveness is known. -/
@[inline] def of {u : OwnMap K} {k : K} (p : Ptr k) (h : u.alive p) : LivePtr u k := ⟨p, h⟩

end LivePtr

/-- A data field of a live pointer: no liveness check at run time. -/
@[inline] def getL (u : OwnMap K) {k : K} (p : LivePtr u k) (f : Field k) : Ty f :=
  u.getA p.ptr f p.alive

/-- Write a data field of a live pointer. -/
@[inline] def setL (u : OwnMap K) {k : K} (p : LivePtr u k) (f : Field k) (v : Ty f) : OwnMap K :=
  u.set p.ptr f v

@[inline] unsafe def childNImpl (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    PtrN (target o) := OwnImpl.childA (unsafeCast u) x.ptr o lcProof

/-- The object in own field `o` of a live pointer: no liveness check at run time, because the
object the field holds is alive whenever the field is not empty. -/
@[implemented_by childNImpl] def childN (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    PtrN (target o) := ⟨u.t.m.ownW x.ptr o⟩

/-- What `childN` returns is alive when it is not `nil`: this is the invariant, and it is what
makes a walk down an own chain need no checks. -/
theorem alive_childN (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) {c : Ptr (target o)}
    (hc : (u.childN x o).toOption = some c) : u.alive c := by
  refine OwnModel.alive_child u.wf x.ptr o x.alive (c := c) ?_
  rw [← OwnModel.childA_eq_child u.t x.ptr o x.alive]
  exact hc

/-- `alive_childN` without the `Option`, so that a walk down an own chain allocates nothing. -/
theorem alive_childN' (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k)
    (h : (u.childN x o).raw ≠ 0) :
    u.alive (⟨(u.childN x o).raw⟩ : Ptr (target o)) := by
  refine u.alive_childN x o (c := ⟨(u.childN x o).raw⟩) ?_
  unfold PtrN.toOption
  rw [ite_eq_right (by simpa using h)]

/-- The live pointer in own field `o` of `x`, given that the field is not empty. -/
@[inline] def live (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k)
    (h : (u.childN x o).raw ≠ 0) : LivePtr u (target o) :=
  ⟨⟨(u.childN x o).raw⟩, u.alive_childN' x o h⟩

/-- `childN` as an `Option` of a live pointer. Convenient, but it allocates for `some`; a hot walk
uses `childN` and `alive_childN`. -/
@[inline] def childL (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    Option (LivePtr u (target o)) :=
  match h : (u.childN x o).toOption with
  | none => none
  | some c => some ⟨c, u.alive_childN x o h⟩

/-! ## Carrying a live pointer across an operation

Every operation but `free` leaves a live pointer alive, so these move one to the new store with no
run-time cost: each is the identity on the pointer.
-/

namespace LivePtr
variable {u : OwnMap K} {k : K}

@[inline] def afterSet (p : LivePtr u k) {k' : K} (q : Ptr k') (f : Field k') (v : Ty f) :
    LivePtr (u.set q f v) k :=
  ⟨p.ptr, by simp only [OwnMap.alive, t_set, OwnModel.alive_set]; exact p.alive⟩

@[inline] def afterPut (p : LivePtr u k) {k' : K} (n : Ptr k') (o : Own k') (c : Ptr (target o)) :
    LivePtr (u.put n o c) k :=
  ⟨p.ptr, by simp only [OwnMap.alive, t_put, OwnModel.alive_put]; exact p.alive⟩

@[inline] def afterTake (p : LivePtr u k) {k' : K} (n : Ptr k') (o : Own k') :
    LivePtr (u.take n o).2 k :=
  ⟨p.ptr, by simp only [OwnMap.alive, t_take, OwnModel.alive_take]; exact p.alive⟩

@[inline] def afterAlloc (p : LivePtr u k) (k' : K) (init : (f : Field k') → Ty f) :
    LivePtr (u.alloc k' init).2 k :=
  ⟨p.ptr, by
    simp only [OwnMap.alive, t_alloc]
    exact OwnModel.alive_alloc u.t k' init p.ptr p.alive⟩

/-- Across `free`, only a pointer other than the freed one stays alive. -/
@[inline] def afterFree (p : LivePtr u k) {k' : K} (q : Ptr k')
    (hne : kindIdx k ≠ kindIdx k' ∨ p.ptr.raw ≠ q.raw) : LivePtr (u.free q) k :=
  ⟨p.ptr, by
    simp only [OwnMap.alive, t_free]
    rw [OwnModel.alive_free u.t q p.ptr hne]
    exact p.alive⟩

end LivePtr

/-- The pointer `alloc` returns is alive. -/
@[inline] def allocL (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    LivePtr (u.alloc k init).2 k × OwnMap K :=
  (⟨(u.alloc k init).1, by
    simp only [alive, t_alloc, fst_alloc]
    exact (u.t.alloc_fresh k init).1⟩, (u.alloc k init).2)

set_option linter.unusedSimpArgs false

/-! ## The laws

Nothing below has a hypothesis about the invariant: `OwnMap` carries it.
-/

/-- `getL` reads what `get` reads. -/
theorem getL_eq_get (u : OwnMap K) {k : K} (p : LivePtr u k) (f : Field k) :
    u.getL p f = u.get p.ptr f := by
  try simp only [alive, get, getA, getL, child, childN, owned, Freed]
  try simp only [t_empty, t_set, t_alloc, fst_alloc, t_put, t_take, fst_take, t_free, t_freeAt]
  exact Model.getA_eq_get u.t.m p.ptr f p.alive

/-- `childN` reads what `child` reads. -/
theorem childN_eq_child (u : OwnMap K) {k : K} (x : LivePtr u k) (o : Own k) :
    u.childN x o = u.child x.ptr o := by
  try simp only [alive, get, getA, getL, child, childN, owned, Freed]
  try simp only [t_empty, t_set, t_alloc, fst_alloc, t_put, t_take, fst_take, t_free, t_freeAt]
  exact OwnModel.childA_eq_child u.t x.ptr o x.alive

/-- Writing a data field of a live object, then reading it, gives the written value. -/
theorem get_set_self (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.set p f v).get p f = v := by
  simp only [get, t_set]
  exact Model.get_set_self u.t.m p f v h

/-- Writing one location leaves every other location unchanged. -/
theorem get_set_other (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (u.set p f v).get q g = u.get q g := by
  simp only [get, t_set]
  exact Model.get_set_other u.t.m p q f g v hne

/-- A dead pointer reads the default value. -/
theorem get_dead (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p = false) :
    u.get p f = dflt f := by
  try simp only [alive, get, getA, getL, child, childN, owned, Freed]
  try simp only [t_empty, t_set, t_alloc, fst_alloc, t_put, t_take, fst_take, t_free, t_freeAt]
  exact Model.get_dead u.t.m p f h

/-- Writing a data field does not change which objects are alive. -/
@[simp] theorem alive_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).alive q = u.alive q := by
  simp only [alive, t_set]
  exact OwnModel.alive_set u.t p f v q

/-- `put` does not change which objects are alive. -/
@[simp] theorem alive_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') : (u.put n o c).alive q = u.alive q := by
  simp only [alive, t_put]
  exact OwnModel.alive_put u.t n o c q

/-- `take` does not change which objects are alive. -/
@[simp] theorem alive_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') :
    (u.take n o).2.alive q = u.alive q := by
  simp only [alive, t_take]
  exact OwnModel.alive_take u.t n o q

/-- `child` of a live object is the own word. -/
theorem child_eq_of_alive (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (h : u.alive x) :
    u.child x o = (⟨u.t.m.ownW x o⟩ : PtrN (target o)) :=
  (OwnModel.childA_eq_child u.t x o h).symm

theorem ownW_eq_zero (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (hx : u.alive x)
    (h : u.child x o = .nil) : u.t.m.ownW x o = 0 := by
  rw [child_eq_of_alive u x o hx] at h; exact congrArg PtrN.raw h

theorem ownW_ne_zero (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (hx : u.alive x)
    (h : u.child x o ≠ .nil) : u.t.m.ownW x o ≠ 0 := by
  rw [child_eq_of_alive u x o hx] at h
  exact fun e => h (by rw [e]; rfl)

/-- A new object is alive, has no owner and has empty own fields. -/
theorem alloc_fresh (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.alive (u.alloc k init).1 ∧
    (u.alloc k init).2.owned (u.alloc k init).1 = false ∧
    ∀ o : Own k, (u.alloc k init).2.child (u.alloc k init).1 o = .nil := by
  obtain ⟨ha, ho, hw⟩ := u.t.alloc_fresh k init
  simp only [alive, owned, child, t_alloc, fst_alloc]
  refine ⟨ha, ho, fun o => ?_⟩
  rw [← OwnModel.childA_eq_child _ _ o ha, hw o]
  rfl

/-- A new object has the fields it was given. -/
theorem get_alloc_self (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) (f : Field k) :
    (u.alloc k init).2.get (u.alloc k init).1 f = init f := by
  simp only [get, t_alloc, fst_alloc]
  exact OwnModel.get_alloc_self u.t k init f

/-- `put` writes one own word, so every live object's data fields read as before. -/
theorem get_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (g : Field k') (hq : u.alive q) : (u.put n o c).get q g = u.get q g := by
  simp only [get, t_put]
  exact OwnModel.get_put u.t n o c q g hq

/-- `take` writes one own word, so every live object's data fields read as before. -/
theorem get_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k')
    (g : Field k') (hq : u.alive q) : (u.take n o).2.get q g = u.get q g := by
  simp only [get, t_take]
  exact OwnModel.get_take u.t n o q g hq

/-! ### The own side's frame

Which own field holds what, and which object has an owner, changes only where the operation says
it does. The hypotheses are the conditions under which the two locations differ: a data word is
never an own word, two own words differ when their `off`s do, and an owner word belongs to one
slot.
-/

/-- A data write touches no own field. -/
theorem child_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (x : Ptr k') (o : Own k') (hp : u.alive p) (hx : u.alive x) :
    (u.set p f v).child x o = u.child x o := by
  simp only [child, t_set]
  exact OwnModel.child_set u.t p f v x o hp hx

/-- A data write touches no owner word. -/
@[simp] theorem owned_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).owned q = u.owned q := by
  simp only [owned, t_set]
  exact OwnModel.owned_set u.t p f v q

/-- `put` fills one own field; every other own field of a live object reads as before. -/
theorem child_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o₀ : Own k) (c : Ptr (target o₀))
    (x : Ptr k') (o : Own k') (hx : u.alive x)
    (hne : Model.off (Model.gr x) (oindex o) ≠ Model.off (Model.gr n) (oindex o₀)) :
    (u.put n o₀ c).child x o = u.child x o := by
  simp only [child, t_put]
  exact OwnModel.child_put_other u.t n o₀ c x o hx hne

/-- `put` gives one object an owner; every other object's owner word reads as before. -/
theorem owned_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o₀ : Own k) (c : Ptr (target o₀))
    (q : Ptr k') (hne : slotOf (Model.gr q) ≠ slotOf (Model.gr c)) :
    (u.put n o₀ c).owned q = u.owned q := by
  simp only [owned, t_put]
  exact OwnModel.owned_put_other u.t n o₀ c q hne

/-- `take` empties one own field; every other own field of a live object reads as before. -/
theorem child_take_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o₀ : Own k)
    (x : Ptr k') (o : Own k') (hx : u.alive x)
    (hne : Model.off (Model.gr x) (oindex o) ≠ Model.off (Model.gr n) (oindex o₀)) :
    (u.take n o₀).2.child x o = u.child x o := by
  simp only [child, t_take]
  exact OwnModel.child_take_other u.t n o₀ x o hx hne

/-- `alloc` writes the new object's own words and owner word only. -/
theorem child_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (x : Ptr k') (o : Own k') (hx : u.alive x) :
    (u.alloc k init).2.child x o = u.child x o := by
  simp only [child, t_alloc]
  exact OwnModel.child_alloc_other u.t k init x o hx

theorem owned_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (hne : slotOf (Model.gr q) ≠ slotOf (Model.gr (u.alloc k init).1)) :
    (u.alloc k init).2.owned q = u.owned q := by
  simp only [owned, t_alloc, fst_alloc] at hne ⊢
  exact OwnModel.owned_alloc_other u.t k init q hne

/-- `put` into an empty own field, of an unowned live object, is read back by `child`. -/
theorem child_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hco : u.owned c = false) (he : u.child n o = .nil) :
    (u.put n o c).child n o = PtrN.of c := by
  simp only [child, t_put]
  exact OwnModel.child_put u.t n o c hn hc hco (u.ownW_eq_zero n o hn he)

/-- After `take`, the field is empty. -/
theorem child_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    (u.take n o).2.child n o = .nil := by
  have ha : (u.t.take n o).2.alive n := by
    rw [OwnModel.alive_take]; exact hn
  simp only [child, t_take]
  rw [← OwnModel.childA_eq_child _ n o ha, OwnModel.ownW_take u.t n o hn]
  rfl

/-- `take` returns what the field held. -/
theorem take_fst (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n)
    (hne : u.child n o ≠ .nil) : (u.take n o).1 = u.child n o := by
  rw [child_eq_of_alive u n o hn]
  exact OwnModel.take_fst u.t n o hn (u.ownW_ne_zero n o hn hne)

/-- What `take` returns has no owner, so `free` accepts it. -/
theorem owned_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n)
    (hne : u.child n o ≠ .nil) :
    (u.take n o).2.owned (⟨u.t.m.ownW n o⟩ : Ptr (target o)) = false := by
  simp only [owned, t_take]
  exact OwnModel.owned_take u.t n o hn (u.ownW_ne_zero n o hn hne)

/-- `free` of an unowned live object makes it dead. -/
theorem free_dead (u : OwnMap K) {k : K} (p : Ptr k) (hp : u.alive p) (ho : u.owned p = false) :
    (u.free p).alive p = false := by
  simp only [alive, t_free]
  exact OwnModel.free_dead u.t p hp ho

/-- `free` of an owned object changes nothing: an object is freed through its owner. -/
theorem free_owned (u : OwnMap K) {k : K} (p : Ptr k) (ho : u.owned p = true) : u.free p = u := by
  refine ext' ?_
  rw [t_free]
  exact OwnModel.free_owned u.t p ho

/-- `free` leaves every other object alive. -/
theorem alive_free (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (u.free p).alive q = u.alive q := by
  simp only [alive, t_free]
  exact OwnModel.alive_free u.t p q hne

/-! ## Freed pointers stay dead

As in the plain slot map: `free` establishes `Freed`, every operation preserves it, and it implies
the pointer is dead. A slot is retired when its last generation is freed, so no later allocation
can make a freed pointer live again.
-/

/-- `p` has been freed from `u`. -/
def Freed (u : OwnMap K) {k : K} (p : Ptr k) : Prop := u.t.Freed p

theorem not_alive_of_freed (u : OwnMap K) {k : K} (p : Ptr k) (h : u.Freed p) :
    u.alive p = false := by
  simp only [alive, Freed] at h ⊢
  exact OwnModel.not_alive_of_freed u.t p h

theorem freed_free_self (u : OwnMap K) {k : K} (p : Ptr k) (hp : u.alive p)
    (ho : u.owned p = false) : (u.free p).Freed p := by
  simp only [Freed, owned, t_free] at ho ⊢
  exact OwnModel.freed_free_self u.t p hp ho

theorem freed_set (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k') (v : Ty f)
    (h : u.Freed p) : (u.set q f v).Freed p := by
  simp only [Freed, t_set] at h ⊢
  exact OwnModel.freed_set u.t p q f v h

theorem freed_put (u : OwnMap K) {k k' : K} (p : Ptr k) (n : Ptr k') (o : Own k')
    (c : Ptr (target o)) (h : u.Freed p) : (u.put n o c).Freed p := by
  simp only [Freed, t_put] at h ⊢
  exact OwnModel.freed_put u.t p n o c h

theorem freed_take (u : OwnMap K) {k k' : K} (p : Ptr k) (n : Ptr k') (o : Own k')
    (h : u.Freed p) : (u.take n o).2.Freed p := by
  simp only [Freed, t_take] at h ⊢
  exact OwnModel.freed_take u.t p n o h

theorem freed_free (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (h : u.Freed p) :
    (u.free q).Freed p := by
  simp only [Freed, t_free] at h ⊢
  exact OwnModel.freed_free u.t p q h

theorem freed_alloc (u : OwnMap K) {k : K} (p : Ptr k) (k' : K) (init : (f : Field k') → Ty f)
    (h : u.Freed p) : (u.alloc k' init).2.Freed p := by
  simp only [Freed, t_alloc] at h ⊢
  exact OwnModel.freed_alloc u.t p k' init h

end OwnMap

end Bytestore

import FlatStore

/-!
# Vector fields: `xs : Vec α`

A vector field holds one slot word, the address of a block of the store's heap laid out
`[len, e0, e1, …]` with each element as many words as `α`'s codec. These tests run the generated
operations on concrete stores and restate the laws; `#print axioms` pins the axioms of the main
ones. The differential test against a model is `Test/VecDiff.lean`.
-/

open FlatStore

namespace VecFixture

/-- A pair of values: two words, so a vector of them has a two-word element. -/
structure Pt where
  x : UInt32
  y : UInt32
  deriving BEq, Repr, Inhabited

instance : Codec Pt 2 where
  encW p := fun i => if i.val = 0 then p.x.toUInt64 else p.y.toUInt64
  decW ws := ⟨(ws 0).toUInt32, (ws 1).toUInt32⟩
  decW_encW p := by cases p; simp [Fin.isValue]

slot_schema V where
  bag where
    tag : UInt32
    nums : Vec UInt32
    pts : Vec Pt
  other where
    ys : Vec UInt64

/-! ## Concrete runs -/

def r1 : Alloced V.BagPtr V.Store :=
  V.bag.new V.Store.empty 7 #[10, 20, 30] #[⟨1, 2⟩, ⟨3, 4⟩]

#guard V.bag.tag r1.store r1.ptr == 7
#guard V.bag.numsLength r1.store r1.ptr == 3
#guard V.bag.ptsLength r1.store r1.ptr == 2
#guard V.bag.numsToArray r1.store r1.ptr == #[10, 20, 30]
#guard V.bag.ptsToArray r1.store r1.ptr == #[⟨1, 2⟩, ⟨3, 4⟩]
#guard V.bag.numsGet? r1.store r1.ptr 1 == some 20
#guard V.bag.numsGet? r1.store r1.ptr 3 == none
#guard V.bag.ptsGet! r1.store r1.ptr 1 == ⟨3, 4⟩

-- The side condition of `Get` right after `new` with a literal array: `own_tactic` proves it.
def afterNew : UInt32 × Pt :=
  (V.bag.numsGet (V.bag.new V.Store.empty 7 #[10, 20, 30] #[⟨1, 2⟩, ⟨3, 4⟩]).store
      (V.bag.new V.Store.empty 7 #[10, 20, 30] #[⟨1, 2⟩, ⟨3, 4⟩]).ptr 2,
    V.bag.ptsGet (V.bag.new V.Store.empty 7 #[10, 20, 30] #[⟨1, 2⟩, ⟨3, 4⟩]).store
      (V.bag.new V.Store.empty 7 #[10, 20, 30] #[⟨1, 2⟩, ⟨3, 4⟩]).ptr 1)

#guard afterNew == (30, ⟨3, 4⟩)

/-- A second object and a write to the first: the other object and the other field read as before. -/
def r2 : Alloced V.OtherPtr V.Store := V.other.new r1.store #[5, 6]

def s3 : V.Store := V.bag.setNumsAt! r2.store r1.ptr 1 99
def s4 : V.Store := V.bag.setPtsAt! s3 r1.ptr 0 ⟨100, 200⟩

#guard V.bag.numsToArray s3 r1.ptr == #[10, 99, 30]
#guard V.bag.ptsToArray s3 r1.ptr == #[⟨1, 2⟩, ⟨3, 4⟩]
#guard V.other.ysToArray s3 r2.ptr == #[5, 6]
#guard V.bag.ptsToArray s4 r1.ptr == #[⟨100, 200⟩, ⟨3, 4⟩]
#guard V.bag.numsToArray s4 r1.ptr == #[10, 99, 30]
#guard V.bag.tag s4 r1.ptr == 7

-- Replacing a vector makes a new block and gives the old one back to the heap; the other vectors
-- are unchanged.
def s5 : V.Store := V.bag.setNums s4 r1.ptr #[1, 2, 3, 4, 5]
#guard V.bag.numsToArray s5 r1.ptr == #[1, 2, 3, 4, 5]
#guard V.bag.ptsToArray s5 r1.ptr == #[⟨100, 200⟩, ⟨3, 4⟩]
#guard V.other.ysToArray s5 r2.ptr == #[5, 6]

-- Out of range: `?` answers `none`.
#guard (V.bag.setNumsAt? s5 r1.ptr 9 0).isNone
#guard (V.bag.setNumsAt? s5 r1.ptr 4 0).isSome

-- A freed object's vectors are empty, and the other object's are not.
def s6 : V.Store := V.bag.free s5 r1.ptr
#guard V.bag.numsLength s6 r1.ptr == 0
#guard V.other.ysToArray s6 r2.ptr == #[5, 6]

-- A new object after a free reuses the slot but not the vectors: they start empty.
def r7 : Alloced V.BagPtr V.Store := V.bag.new s6 1 #[] #[]
#guard V.bag.numsLength r7.store r7.ptr == 0
#guard V.other.ysToArray r7.store r2.ptr == #[5, 6]

/-! ## Laws, restated -/

example (s : V.Store) (p : V.BagPtr) (i : Nat) (x : UInt32) (h : i < V.bag.numsLength s p) :
    V.bag.numsGet (V.bag.setNumsAt s p i x h) p i = x :=
  V.bag.numsGet_setNumsAt_self s p i x h

example (s : V.Store) (p : V.BagPtr) (i j : Nat) (x : UInt32) (h : i < V.bag.numsLength s p)
    (hj : j < V.bag.numsLength s p) (hij : j ≠ i) :
    V.bag.numsGet (V.bag.setNumsAt s p i x h) p j = V.bag.numsGet s p j hj :=
  V.bag.numsGet_setNumsAt_idx s p i j x h hj hij

example (s : V.Store) (p q : V.BagPtr) (i j : Nat) (x : UInt32) (h : i < V.bag.numsLength s p)
    (hj : j < V.bag.numsLength s q) (hne : q.raw ≠ p.raw) :
    V.bag.numsGet (V.bag.setNumsAt s p i x h) q j = V.bag.numsGet s q j hj :=
  V.bag.numsGet_setNumsAt_obj s p q i j x h hj hne

example (s : V.Store) (p q : V.BagPtr) (i : Nat) (x : UInt32) (h : i < V.bag.numsLength s p) :
    V.bag.numsLength (V.bag.setNumsAt s p i x h) q = V.bag.numsLength s q :=
  V.bag.numsLength_setNumsAt s p i x h q

/-- A write to one vector field leaves the other field's elements as they were. -/
example (s : V.Store) (p : V.BagPtr) (i j : Nat) (x : UInt32) (h : i < V.bag.numsLength s p)
    (hj : j < V.bag.ptsLength s p) :
    V.bag.ptsGet (V.bag.setNumsAt s p i x h) p j = V.bag.ptsGet s p j hj :=
  V.bag.ptsGet_setNumsAt s p i x h p j hj

/-- An object of another kind keeps its vector. -/
example (s : V.Store) (p : V.BagPtr) (q : V.OtherPtr) (i j : Nat) (x : UInt32)
    (h : i < V.bag.numsLength s p) (hj : j < V.other.ysLength s q) :
    V.other.ysGet (V.bag.setNumsAt s p i x h) q j = V.other.ysGet s q j hj :=
  V.other.ysGet_setNumsAt s p i x h q j hj

example (s : V.Store) (p : V.BagPtr) (arr : Array UInt32) (hp : V.bag.alive s p) :
    V.bag.numsLength (V.bag.setNums s p arr) p = arr.size :=
  V.bag.numsLength_setNums s p arr hp

example (s : V.Store) (p : V.BagPtr) (arr : Array UInt32) (hp : V.bag.alive s p) :
    V.bag.numsToArray (V.bag.setNums s p arr) p = arr :=
  V.bag.numsToArray_setNums s p arr hp

example (s : V.Store) (p : V.BagPtr) (arr : Array UInt32) (hp : V.bag.alive s p) (i : Nat)
    (hi : i < arr.size) : V.bag.numsGet (V.bag.setNums s p arr) p i = arr[i] :=
  V.bag.numsGet_setNums_self s p arr hp i hi

example (s : V.Store) (t : UInt32) (a : Array UInt32) (b : Array Pt) :
    V.bag.numsLength (V.bag.new s t a b).store (V.bag.new s t a b).ptr = a.size :=
  V.bag.numsLength_new s t a b

example (s : V.Store) (t : UInt32) (a : Array UInt32) (b : Array Pt) (i : Nat) (hi : i < b.size) :
    V.bag.ptsGet (V.bag.new s t a b).store (V.bag.new s t a b).ptr i = b[i] :=
  V.bag.ptsGet_new s t a b i hi

/-- The data fields are unaffected by the vectors, and `new` equals `alloc` then one `vnew` per
vector. -/
example (s : V.Store) (p q : V.BagPtr) (arr : Array UInt32) :
    V.bag.tag (V.bag.setNums s p arr) q = V.bag.tag s q :=
  V.bag.tag_setNums s p q arr

example (s : V.Store) (t : UInt32) (a : Array UInt32) (b : Array Pt) :
    V.bag.new s t a b =
      let r := s.alloc V.Kind.bag (fun f => match f with | V.BagField.tag => t)
      ⟨r.ptr, (r.store.vnew r.ptr V.BagVec.nums a).vnew r.ptr V.BagVec.pts b⟩ :=
  V.bag.new.eq_alloc s t a b

/-! ## `own_tactic` finds the index's bound -/

-- After a test.
def readOr (s : V.Store) (p : V.BagPtr) (i : Nat) : UInt32 :=
  if h : i < V.bag.numsLength s p then V.bag.numsGet s p i else 0

#guard readOr r1.store r1.ptr 1 == 20
#guard readOr r1.store r1.ptr 5 == 0

-- Across writes: the length does not change under `setNumsAt`, `setPtsAt` or a data write.
def twoWrites (s : V.Store) (p : V.BagPtr) (h0 : 0 < V.bag.numsLength s p)
    (h : 2 < V.bag.numsLength s p) : UInt32 :=
  let s := V.bag.setNumsAt s p 0 1
  let s := V.bag.setTag s p 9
  V.bag.numsGet s p 2

#guard twoWrites r1.store r1.ptr (by native_decide) (by native_decide) == 30

/-! ## Axioms -/

/-- info: 'VecFixture.V.bag.numsGet_setNumsAt_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsGet_setNumsAt_self

/-- info: 'VecFixture.V.bag.numsLength_setNumsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_setNumsAt

/-- info: 'VecFixture.V.bag.ptsGet_setNumsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.ptsGet_setNumsAt

/-- info: 'VecFixture.V.bag.numsLength_setNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_setNums

/-- info: 'VecFixture.V.bag.numsGet_setNums_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsGet_setNums_self

/-- info: 'VecFixture.V.bag.numsLength_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_new

/-- info: 'VecFixture.V.bag.ptsGet_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.ptsGet_new

/-- info: 'VecFixture.V.bag.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.new.eq_alloc

end VecFixture

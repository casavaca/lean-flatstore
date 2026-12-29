import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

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

/-! ## The blocks go back to the heap

`r1`'s two blocks: `nums` holds `1 + 3` words, which is size class 2, so it has 4 words of room at
address 1; `pts` holds `1 + 2 * 2`, class 3, so 8 words at 5. The top is 13, and these runs show
what it takes to move it. -/

#guard V.Store.empty.heapTop == 1
#guard r1.store.heapTop == 13

-- Freeing the object gives both blocks back; the top stays where it is either way.
def freed1 : V.Store := V.bag.free r1.store r1.ptr
#guard freed1.heapTop == 13

-- A new bag of the same shape takes those very same two blocks back out.
def again : Alloced V.BagPtr V.Store := V.bag.new freed1 9 #[40, 50, 60] #[⟨5, 6⟩, ⟨7, 8⟩]
#guard again.store.heapTop == 13
#guard V.bag.numsToArray again.store again.ptr == #[40, 50, 60]
#guard V.bag.ptsToArray again.store again.ptr == #[⟨5, 6⟩, ⟨7, 8⟩]

/-- A bag made and freed, over and over, in a heap of thirteen words. -/
def churn : Nat → V.Store → V.Store
  | 0, s => s
  | n + 1, s =>
    let r := V.bag.new s 1 #[1, 2, 3] #[⟨1, 1⟩, ⟨2, 2⟩]
    churn n (V.bag.free r.store r.ptr)

#guard (churn 200 V.Store.empty).heapTop == 13

/-- A vector replaced by one of its own size class keeps its block, however often. -/
def replaced : Nat → V.BagPtr → V.Store → V.Store
  | 0, _, s => s
  | n + 1, p, s => replaced n p (V.bag.setNums s p #[n.toUInt32, 1, 2])

#guard (replaced 200 r1.ptr r1.store).heapTop == 13

-- A vector of another class does move the top, once: `#[1,2,3,4]` holds 5 words, class 3, and
-- `pts` already holds the only class-3 block. Going back to three elements then reuses the class-2
-- block `nums` gave up, so the top stays at 21.
def wider : V.Store := V.bag.setNums r1.store r1.ptr #[1, 2, 3, 4]
#guard wider.heapTop == 21
#guard (V.bag.setNums wider r1.ptr #[1, 2, 3]).heapTop == 21

-- Many *live* objects, on the other hand, do grow the heap: nothing has been given back.
def grown : Nat → V.Store → V.Store
  | 0, s => s
  | n + 1, s => grown n (V.bag.new s 1 #[1, 2, 3] #[⟨1, 1⟩, ⟨2, 2⟩]).store

#guard (grown 10 V.Store.empty).heapTop == 1 + 10 * (4 + 8)

/-! ## Pushing one element

A block's room is its size class's, so a push either fits where the block is or moves the vector to
a block of the next class up — at least double the room — giving the old block back. `r1`'s two
fields show both: `nums` holds `1 + 3` words in a class-2 block of four, so it is full and a push
moves it to a class-3 block of eight at the top; `pts` holds `1 + 2 * 2` in a class-3 block of
eight, so a push writes the element where the block already is and the top does not move. -/

#guard V.bag.numsToArray (V.bag.pushNums r1.store r1.ptr 7) r1.ptr == #[10, 20, 30, 7]
#guard V.bag.numsLength (V.bag.pushNums r1.store r1.ptr 7) r1.ptr == 4
#guard (V.bag.pushNums r1.store r1.ptr 7).heapTop == 21
#guard V.bag.ptsToArray (V.bag.pushNums r1.store r1.ptr 7) r1.ptr == #[⟨1, 2⟩, ⟨3, 4⟩]
#guard V.bag.tag (V.bag.pushNums r1.store r1.ptr 7) r1.ptr == 7

-- A second push into the class-3 block it has just moved to fits, so the top stays at 21.
#guard (V.bag.pushNums (V.bag.pushNums r1.store r1.ptr 7) r1.ptr 8).heapTop == 21
#guard V.bag.numsToArray (V.bag.pushNums (V.bag.pushNums r1.store r1.ptr 7) r1.ptr 8) r1.ptr ==
  #[10, 20, 30, 7, 8]

-- `pts` has the room, so its push moves nothing.
#guard V.bag.ptsToArray (V.bag.pushPts r1.store r1.ptr ⟨9, 9⟩) r1.ptr ==
  #[⟨1, 2⟩, ⟨3, 4⟩, ⟨9, 9⟩]
#guard (V.bag.pushPts r1.store r1.ptr ⟨9, 9⟩).heapTop == 13
#guard V.bag.numsToArray (V.bag.pushPts r1.store r1.ptr ⟨9, 9⟩) r1.ptr == #[10, 20, 30]

-- Another object of another kind keeps its vector.
#guard V.other.ysToArray (V.bag.pushNums r2.store r1.ptr 7) r2.ptr == #[5, 6]

-- A dead object's vector cannot be pushed: nothing changes, the top included.
#guard V.bag.numsLength (V.bag.pushNums freed1 r1.ptr 5) r1.ptr == 0
#guard (V.bag.pushNums freed1 r1.ptr 5).heapTop == 13

/-- `n` pushes onto an empty `nums`, with the top after each. The vector starts as the one-word
block an empty `setNums` leaves, at 13, so the top starts at 14. -/
def pushes (n : Nat) : V.Store × Array Nat := Id.run do
  let mut s := V.bag.setNums r1.store r1.ptr #[]
  let mut tops : Array Nat := #[]
  for i in [0:n] do
    s := V.bag.pushNums s r1.ptr i.toUInt32
    tops := tops.push s.heapTop
  return (s, tops)

#guard (V.bag.setNums r1.store r1.ptr #[]).heapTop == 14
#guard V.bag.numsToArray (pushes 20).1 r1.ptr == Array.ofFn (n := 20) fun i => i.val.toUInt32
#guard V.bag.ptsToArray (pushes 20).1 r1.ptr == #[⟨1, 2⟩, ⟨3, 4⟩]

-- The top after each of twenty pushes. It moves only where the vector crosses a size class — five
-- times in twenty pushes — and the third push lands in the class-2 block that the empty `setNums`
-- gave back, so the top does not move there either. Twenty-one words of vector live in a heap of
-- seventy-two, which is the room of the classes the vector has passed through.
#guard (pushes 20).2 ==
  #[16, 16, 16, 24, 24, 24, 24, 40, 40, 40, 40, 40, 40, 40, 40, 72, 72, 72, 72, 72]

/-! ## Moving a vector from one object to another

A move writes two slot words and gives the arriving field's own block back; no block is made and no
element is copied, so the top does not move however long the vector is. `r8`'s `nums` holds
`1 + 5` words in a class-3 block of eight at 13 and its `pts` holds `1 + 1 * 2` in a class-2 block
of four at 21, so the store's top is 25 before the move and 25 after it. -/

def r8 : Alloced V.BagPtr V.Store := V.bag.new r1.store 9 #[1, 2, 3, 4, 5] #[⟨7, 7⟩]

#guard r8.store.heapTop == 25

/-- `r8`'s `nums` moves into `r1`'s: `r1`'s own four-word block goes back to its class's list, the
address moves, and `r8`'s field is left empty. -/
def moved : V.Store := V.bag.moveNums! r8.store r8.ptr r1.ptr

#guard V.bag.numsToArray moved r1.ptr == #[1, 2, 3, 4, 5]
#guard V.bag.numsLength moved r8.ptr == 0
#guard moved.heapTop == 25
-- Nothing else moved: the other field of either object, and the data fields.
#guard V.bag.ptsToArray moved r1.ptr == #[⟨1, 2⟩, ⟨3, 4⟩]
#guard V.bag.ptsToArray moved r8.ptr == #[⟨7, 7⟩]
#guard V.bag.tag moved r1.ptr == 7
#guard V.bag.tag moved r8.ptr == 9

-- The block `r1` gave back is the one a three-element vector takes next, so the top still stands.
#guard (V.bag.setNums moved r8.ptr #[8, 9, 10]).heapTop == 25
#guard V.bag.numsToArray (V.bag.setNums moved r8.ptr #[8, 9, 10]) r8.ptr == #[8, 9, 10]
#guard V.bag.numsToArray (V.bag.setNums moved r8.ptr #[8, 9, 10]) r1.ptr == #[1, 2, 3, 4, 5]

-- A field of two-word elements moves the same way: it is the address that moves.
#guard V.bag.ptsToArray (V.bag.movePts! r8.store r8.ptr r1.ptr) r1.ptr == #[⟨7, 7⟩]
#guard V.bag.ptsLength (V.bag.movePts! r8.store r8.ptr r1.ptr) r8.ptr == 0

-- What the `?` form answers: one object twice is no move, and a dead object is no move.
#guard (V.bag.moveNums? r8.store r1.ptr r1.ptr).isNone
#guard (V.bag.moveNums? (V.bag.free r8.store r1.ptr) r8.ptr r1.ptr).isNone
#guard (V.bag.moveNums? r8.store r8.ptr r1.ptr).isSome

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

/-! ### The laws about freeing and reusing a block

These are stated on `MemMap` rather than through a generated name: `V.bag.free` is `MemMap.free`
and `V.bag.setNums` is a `MemMap.vnew`, so each law below is the one the generated operation
satisfies. The heap is the store's, so the statements name `heapTop`. -/

open FlatStore.MemPrim in
/-- Freeing an object does not move the top: the blocks of its vector fields go onto their classes'
free lists, not past the top. -/
example (s : V.Store) (p : V.BagPtr) : (V.bag.free s p).heapTop = s.heapTop :=
  MemMap.heapTop_free s p

open FlatStore.MemPrim in
/-- A freed object's vectors are empty, and no other object's vector moves — neither its length nor
any of its elements, although the free wrote a link into each block it gave back. -/
example (s : V.Store) (p : V.BagPtr) (v : V.BagVec) : (V.bag.free s p).vlen p v = 0 :=
  MemMap.vlen_free_self s p v

open FlatStore.MemPrim in
example (s : V.Store) (p : V.BagPtr) (q : V.OtherPtr) (w : V.OtherVec) :
    (V.bag.free s p).vlen q w = s.vlen q w :=
  MemMap.vlen_free_other s p q w (Or.inl (by decide))

open FlatStore.MemPrim in
example (s : V.Store) (p : V.BagPtr) (q : V.OtherPtr) (w : V.OtherVec) (i : Nat)
    (hi : i < s.vlen q w)
    (hi' : i < (V.bag.free s p).vlen q w) :
    (V.bag.free s p).vget q w i hi' = s.vget q w i hi :=
  MemMap.vget_free_other s p q w i hi (Or.inl (by decide))

open FlatStore.MemPrim FlatStore.VecSchema in
/-- **A vector replaced by one of its own size class keeps its place.** The first `setNums` is what
gives the field a block to reuse. -/
example (s : V.Store) (p : V.BagPtr) (a b : Array UInt32) (hp : V.bag.alive s p)
    (hc : szCls (1 + b.size * (vcodec (k := V.Kind.bag) V.BagVec.nums).words) =
      szCls (1 + a.size * (vcodec (k := V.Kind.bag) V.BagVec.nums).words)) :
    (V.bag.setNums (V.bag.setNums s p a) p b).heapTop = (V.bag.setNums s p a).heapTop :=
  MemMap.heapTop_vnew_vnew s p V.BagVec.nums a b hp hc

/-! ### The laws about pushing -/

example (s : V.Store) (p : V.BagPtr) (x : UInt32) (hp : V.bag.alive s p) :
    V.bag.numsLength (V.bag.pushNums s p x) p = V.bag.numsLength s p + 1 :=
  V.bag.numsLength_pushNums s p x hp

example (s : V.Store) (p : V.BagPtr) (x : UInt32) (hp : V.bag.alive s p) :
    V.bag.numsGet (V.bag.pushNums s p x) p (V.bag.numsLength s p) = x :=
  V.bag.numsGet_pushNums_last s p x hp

example (s : V.Store) (p : V.BagPtr) (x : UInt32) (hp : V.bag.alive s p) (i : Nat)
    (hi : i < V.bag.numsLength s p) :
    V.bag.numsGet (V.bag.pushNums s p x) p i = V.bag.numsGet s p i hi :=
  V.bag.numsGet_pushNums_old s p x hp i hi

example (s : V.Store) (p : V.BagPtr) (x : UInt32) (hp : V.bag.alive s p) :
    V.bag.numsToArray (V.bag.pushNums s p x) p = (V.bag.numsToArray s p).push x :=
  V.bag.numsToArray_pushNums s p x hp

/-- Another object of this kind, the other field of this one, and an object of another kind: each
keeps its length. -/
example (s : V.Store) (p q : V.BagPtr) (x : UInt32) (hne : q.raw ≠ p.raw) :
    V.bag.numsLength (V.bag.pushNums s p x) q = V.bag.numsLength s q :=
  V.bag.numsLength_pushNums_obj s p q x hne

example (s : V.Store) (p q : V.BagPtr) (x : UInt32) :
    V.bag.ptsLength (V.bag.pushNums s p x) q = V.bag.ptsLength s q :=
  V.bag.ptsLength_pushNums s p x q

example (s : V.Store) (p : V.BagPtr) (q : V.OtherPtr) (x : UInt32) :
    V.other.ysLength (V.bag.pushNums s p x) q = V.other.ysLength s q :=
  V.other.ysLength_pushNums s p x q

example (s : V.Store) (p q : V.BagPtr) (x : UInt32) :
    V.bag.tag (V.bag.pushNums s p x) q = V.bag.tag s q :=
  V.bag.tag_pushNums s p q x

/-! ### The laws about moving -/

example (s : V.Store) (p q : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) :
    V.bag.numsLength (V.bag.moveNums s p q hp hq hne) q = V.bag.numsLength s p :=
  V.bag.numsLength_moveNums s p q hp hq hne

example (s : V.Store) (p q : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) : V.bag.numsLength (V.bag.moveNums s p q hp hq hne) p = 0 :=
  V.bag.numsLength_moveNums_src s p q hp hq hne

example (s : V.Store) (p q : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) (i : Nat) (hi : i < V.bag.numsLength s p) :
    V.bag.numsGet (V.bag.moveNums s p q hp hq hne) q i = V.bag.numsGet s p i hi :=
  V.bag.numsGet_moveNums s p q hp hq hne i hi

example (s : V.Store) (p q : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) :
    V.bag.numsToArray (V.bag.moveNums s p q hp hq hne) q = V.bag.numsToArray s p :=
  V.bag.numsToArray_moveNums s p q hp hq hne

/-- The other field of either object, and the data fields, are as they were. -/
example (s : V.Store) (p q x : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) :
    V.bag.ptsLength (V.bag.moveNums s p q hp hq hne) x = V.bag.ptsLength s x :=
  V.bag.ptsLength_moveNums s p q hp hq hne x

example (s : V.Store) (p q : V.BagPtr) (x : V.OtherPtr) (hp : V.bag.alive s p)
    (hq : V.bag.alive s q) (hne : q.raw ≠ p.raw) :
    V.other.ysLength (V.bag.moveNums s p q hp hq hne) x = V.other.ysLength s x :=
  V.other.ysLength_moveNums s p q hp hq hne x

example (s : V.Store) (p q x : V.BagPtr) (hp : V.bag.alive s p) (hq : V.bag.alive s q)
    (hne : q.raw ≠ p.raw) : V.bag.tag (V.bag.moveNums s p q hp hq hne) x = V.bag.tag s x :=
  V.bag.tag_moveNums s p q hp hq hne x

open FlatStore.MemPrim in
/-- **A move does not move the top**, stated on `MemMap`: the generated `moveNums` is a
`MemMap.vmove`, and the heap is the store's. -/
example (s : V.Store) (p q : V.BagPtr) (v : V.BagVec) (h : s.Movable p v q v) :
    (s.vmove p v q v h).heapTop = s.heapTop :=
  MemMap.heapTop_vmove s p v q v h

open FlatStore.MemPrim FlatStore.VecSchema in
/-- **A push into a block that has the room does not move the top.** As with
`heapTop_vnew_vnew`, the `setNums` is what gives the field a block, and the condition is that the
length one more is of the same size class. -/
example (s : V.Store) (p : V.BagPtr) (a : Array UInt32) (x : UInt32) (hp : V.bag.alive s p)
    (hc : szCls (1 + (a.size + 1) * (vcodec (k := V.Kind.bag) V.BagVec.nums).words) =
      szCls (1 + a.size * (vcodec (k := V.Kind.bag) V.BagVec.nums).words)) :
    (V.bag.pushNums (V.bag.setNums s p a) p x).heapTop = (V.bag.setNums s p a).heapTop :=
  MemMap.heapTop_vpush_of_class_eq s p V.BagVec.nums a x hp hc

open FlatStore.MemPrim in
/-- Emptying a vector field by hand: the block goes back and the field has none, where
`setNums p #[]` would leave a block of one word, the length. -/
example (s : V.Store) (p : V.BagPtr) (v : V.BagVec) : (s.vclear p v).vlen p v = 0 :=
  MemMap.vlen_vclear_self s p v

open FlatStore.MemPrim in
example (s : V.Store) (p : V.BagPtr) (v : V.BagVec) : (s.vclear p v).heapTop = s.heapTop :=
  MemMap.heapTop_vclear s p v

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

/-- info: 'FlatStore.MemPrim.MemMap.heapTop_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.heapTop_free

/-- info: 'FlatStore.MemPrim.MemMap.vlen_free_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.vlen_free_self

/-- info: 'FlatStore.MemPrim.MemMap.vget_free_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.vget_free_other

/-- info: 'FlatStore.MemPrim.MemMap.heapTop_vnew_vnew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.heapTop_vnew_vnew

/-- info: 'FlatStore.MemPrim.MemMap.vlen_vclear_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.vlen_vclear_self

/-- info: 'VecFixture.V.bag.numsLength_pushNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_pushNums

/-- info: 'VecFixture.V.bag.numsGet_pushNums_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsGet_pushNums_last

/-- info: 'VecFixture.V.bag.numsGet_pushNums_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsGet_pushNums_old

/-- info: 'VecFixture.V.bag.numsToArray_pushNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsToArray_pushNums

/-- info: 'VecFixture.V.bag.ptsLength_pushNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.ptsLength_pushNums

/-- info: 'FlatStore.MemPrim.MemMap.heapTop_vpush_of_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.heapTop_vpush_of_class_eq

/-- info: 'VecFixture.V.bag.numsLength_moveNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_moveNums

/-- info: 'VecFixture.V.bag.numsLength_moveNums_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsLength_moveNums_src

/-- info: 'VecFixture.V.bag.numsToArray_moveNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsToArray_moveNums

/-- info: 'VecFixture.V.bag.numsGet_moveNums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V.bag.numsGet_moveNums

/-- info: 'FlatStore.MemPrim.MemMap.heapTop_vmove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.MemPrim.MemMap.heapTop_vmove

end VecFixture

namespace NestFixture

open FlatStore

/-! # A vector of vectors: `rows : Vec (Vec UInt32)`

A nested field is laid out **flat**: an offsets field of `UInt64` and a data field of `α` holding
every row's elements concatenated, both of them ordinary vector fields of the kind. So there is no
inner block to own and nothing new in the invariant — `N.grid.free` gives the two blocks back the
way it gives any vector field's block back — and row `i` is the range `[off i, off (i+1))` of the
data, counted in elements. The offsets carry the leading `0`, so a field that was never written
reads as `0 - 1 = 0` rows.

`nums` is here so that a plain vector field and a nested one share an object.

This is a **schema of its own** rather than a kind of `V` above, and deliberately: `VecChurn.lean`
and `VecPush.lean`, the two programs the plain-`Vec` instruction figures are read from, import this
file and run on `V`, so a kind added to `V` recompiles them. Measured, as the slope between n = 1e6
and n = 2e6, lowest of three `perf stat -e instructions:u` runs each: a `grid` kind inside `V` cost
**+20.0 instructions per bag made and freed** in `vecchurn`, 4114.7311 against 4094.7311. With the
nested fixture in a schema of its own the figure is **4094.7312**, and `VecChurn.c` and `VecPush.c`
come out byte-identical to their old selves.
-/

slot_schema N where
  grid where
    label : UInt32
    nums : Vec UInt32
    rows : Vec (Vec UInt32)

/-! ## Concrete runs

`nums` and `rows` are both set by `new`, in the order the fields are written. -/

def g1 : Alloced N.GridPtr N.Store :=
  N.grid.new N.Store.empty 3 #[1, 2, 3] #[#[1, 2, 3], #[], #[9]]

#guard N.grid.label g1.store g1.ptr == 3
#guard N.grid.numsToArray g1.store g1.ptr == #[1, 2, 3]
#guard N.grid.rowsLength g1.store g1.ptr == 3
#guard N.grid.rowsToArray g1.store g1.ptr == #[#[1, 2, 3], #[], #[9]]
#guard N.grid.rowsRow g1.store g1.ptr 0 == #[1, 2, 3]
#guard N.grid.rowsRow g1.store g1.ptr 1 == #[]
#guard N.grid.rowsRow g1.store g1.ptr 2 == #[9]
-- The row lengths, and the start of each row in the data, in elements.
#guard N.grid.rowsRowLength g1.store g1.ptr 0 == 3
#guard N.grid.rowsRowLength g1.store g1.ptr 1 == 0
#guard N.grid.rowsRowLength g1.store g1.ptr 2 == 1
#guard N.grid.rowsRowStart g1.store g1.ptr 2 == 3
-- A row past the last one has length `0`, which is what makes the readers total.
#guard N.grid.rowsRowLength g1.store g1.ptr 3 == 0
#guard N.grid.rowsRowLength g1.store g1.ptr 99 == 0
#guard N.grid.rowsRow g1.store g1.ptr 3 == #[]

-- The three forms of the element read, as a plain vector field has them.
#guard N.grid.rowsGet? g1.store g1.ptr 0 1 == some 2
#guard N.grid.rowsGet? g1.store g1.ptr 1 0 == none
#guard N.grid.rowsGet? g1.store g1.ptr 2 0 == some 9
#guard N.grid.rowsGet? g1.store g1.ptr 9 0 == none
#guard N.grid.rowsGet! g1.store g1.ptr 2 0 == 9

-- A field with no rows at all: no block, so the offsets read empty and there are `0` rows.
def gEmpty : Alloced N.GridPtr N.Store := N.grid.new N.Store.empty 0 #[] #[]
#guard N.grid.rowsLength gEmpty.store gEmpty.ptr == 0
#guard N.grid.rowsToArray gEmpty.store gEmpty.ptr == #[]
#guard N.grid.rowsRowLength gEmpty.store gEmpty.ptr 0 == 0

-- Writing one element of one row, and replacing the whole field.
#guard N.grid.rowsToArray (N.grid.setRowsAt! g1.store g1.ptr 0 1 42) g1.ptr ==
  #[#[1, 42, 3], #[], #[9]]
#guard (N.grid.setRowsAt? g1.store g1.ptr 1 0 42).isNone
#guard (N.grid.setRowsAt? g1.store g1.ptr 0 2 42).isSome
#guard N.grid.label (N.grid.setRowsAt! g1.store g1.ptr 0 1 42) g1.ptr == 3

def g2 : N.Store := N.grid.setRows g1.store g1.ptr #[#[5, 5], #[6]]
#guard N.grid.rowsToArray g2 g1.ptr == #[#[5, 5], #[6]]
#guard N.grid.rowsLength g2 g1.ptr == 2
#guard N.grid.label g2 g1.ptr == 3

-- A whole row at the end: one more offset and the row's elements, so the rows before it stand.
#guard N.grid.rowsToArray (N.grid.pushRows g2 g1.ptr #[7, 8, 9]) g1.ptr ==
  #[#[5, 5], #[6], #[7, 8, 9]]
#guard N.grid.rowsLength (N.grid.pushRows g2 g1.ptr #[7, 8, 9]) g1.ptr == 3
-- Onto a field that has no offsets yet, which is where the leading `0` is written.
#guard N.grid.rowsToArray (N.grid.pushRows gEmpty.store gEmpty.ptr #[1, 2]) gEmpty.ptr == #[#[1, 2]]
-- An empty row is a row.
#guard N.grid.rowsLength (N.grid.pushRows g2 g1.ptr #[]) g1.ptr == 3
#guard N.grid.rowsToArray (N.grid.pushRows g2 g1.ptr #[]) g1.ptr == #[#[5, 5], #[6], #[]]

-- One element onto the last row: a push on the data and one more in the last offset, O(1).
#guard N.grid.rowsToArray (N.grid.pushRowsElem g2 g1.ptr 7) g1.ptr == #[#[5, 5], #[6, 7]]
-- With no row to append to, nothing happens.
#guard N.grid.rowsToArray (N.grid.pushRowsElem gEmpty.store gEmpty.ptr 7) gEmpty.ptr == #[]

/-! ### A plain vector field beside the nested one

The two fields a nested field is laid out as are ordinary vector fields, so `nums`'s operations
leave them alone and theirs leave `nums` alone — the generated laws about a field that is not the
one written are what say so, and these are the runs. -/

#guard N.grid.numsToArray (N.grid.setRows g1.store g1.ptr #[#[7]]) g1.ptr == #[1, 2, 3]
#guard N.grid.numsToArray (N.grid.pushRows g1.store g1.ptr #[9]) g1.ptr == #[1, 2, 3]
#guard N.grid.numsToArray (N.grid.pushRowsElem g1.store g1.ptr 9) g1.ptr == #[1, 2, 3]
#guard N.grid.rowsToArray (N.grid.setNums g1.store g1.ptr #[4, 4, 4]) g1.ptr ==
  #[#[1, 2, 3], #[], #[9]]
#guard N.grid.rowsToArray (N.grid.pushNums g1.store g1.ptr 4) g1.ptr == #[#[1, 2, 3], #[], #[9]]
#guard N.grid.label (N.grid.setRows g1.store g1.ptr #[#[7]]) g1.ptr == 3

/-! ### The blocks, and that all three go back

`g1`'s `nums` holds `1 + 3` words, size class 2, so four words at address 1; its offsets hold
`1 + 4` — the leading `0` and one per row — which is class 3, so eight words at 5; its data holds
`1 + 4`, also class 3, so eight more at 13. The top is 21, and freeing the object puts all three
blocks on their classes' lists, where a second grid of the same shape takes them straight back
out. -/

#guard N.Store.empty.heapTop == 1
#guard g1.store.heapTop == 21
#guard (N.grid.free g1.store g1.ptr).heapTop == 21
#guard N.grid.rowsLength (N.grid.free g1.store g1.ptr) g1.ptr == 0
#guard N.grid.rowsToArray (N.grid.free g1.store g1.ptr) g1.ptr == #[]
#guard N.grid.numsLength (N.grid.free g1.store g1.ptr) g1.ptr == 0

def gAgain : Alloced N.GridPtr N.Store :=
  N.grid.new (N.grid.free g1.store g1.ptr) 4 #[7, 7, 7] #[#[4, 5, 6], #[], #[8]]
#guard gAgain.store.heapTop == 21
#guard N.grid.rowsToArray gAgain.store gAgain.ptr == #[#[4, 5, 6], #[], #[8]]
#guard N.grid.numsToArray gAgain.store gAgain.ptr == #[7, 7, 7]

/-- A grid made and freed, over and over, in a heap of twenty-one words. -/
def gridChurn : Nat → N.Store → N.Store
  | 0, s => s
  | n + 1, s =>
    let r := N.grid.new s 1 #[1, 2, 3] #[#[1, 2, 3], #[], #[9]]
    gridChurn n (N.grid.free r.store r.ptr)

#guard (gridChurn 200 N.Store.empty).heapTop == 21

/-! ### Moving the whole nested field

Both underlying vectors move by their addresses alone, so nothing is copied and the top does not
move however many rows there are. `nums` stays where it is: a move names one field. -/

def g3 : Alloced N.GridPtr N.Store := N.grid.new g1.store 8 #[5] #[]

def gMoved : N.Store := N.grid.moveRows! g3.store g1.ptr g3.ptr

#guard N.grid.rowsToArray gMoved g3.ptr == #[#[1, 2, 3], #[], #[9]]
#guard N.grid.rowsLength gMoved g1.ptr == 0
#guard N.grid.rowsToArray gMoved g1.ptr == #[]
#guard gMoved.heapTop == g3.store.heapTop
#guard N.grid.label gMoved g1.ptr == 3
#guard N.grid.label gMoved g3.ptr == 8
#guard N.grid.numsToArray gMoved g1.ptr == #[1, 2, 3]
#guard N.grid.numsToArray gMoved g3.ptr == #[5]
#guard (N.grid.moveRows? g3.store g1.ptr g1.ptr).isNone
#guard (N.grid.moveRows? (N.grid.free g3.store g1.ptr) g1.ptr g3.ptr).isNone
#guard (N.grid.moveRows? g3.store g1.ptr g3.ptr).isSome

/-! ### Laws, restated

Each is a plain vector field's law of one of the two fields, plus index arithmetic. The round trip
`rowsToArray (setRows s p arrs) p = arrs` is **not** a theorem: it is a fact about `rowStarts` and
`Array.flatten` rather than about the store, and `Test/VecDiff.lean` checks it against a model
instead. -/

example (s : N.Store) (p : N.GridPtr) (arrs : Array (Array UInt32)) (hp : N.grid.alive s p) :
    N.grid.rowsLength (N.grid.setRows s p arrs) p = arrs.size :=
  N.grid.rowsLength_setRows s p arrs hp

example (s : N.Store) (p q : N.GridPtr) (arrs : Array (Array UInt32)) :
    N.grid.label (N.grid.setRows s p arrs) q = N.grid.label s q :=
  N.grid.label_setRows s p q arrs

example (s : N.Store) (p q : N.GridPtr) (arrs : Array (Array UInt32)) :
    (N.grid.setRows s p arrs).alive q = s.alive q :=
  N.grid.alive_setRows s p arrs q

example (s : N.Store) (p q : N.GridPtr) (hp : N.grid.alive s p) (hq : N.grid.alive s q)
    (hne : q.raw ≠ p.raw) :
    N.grid.rowsLength (N.grid.moveRows s p q hp hq hne) q = N.grid.rowsLength s p :=
  N.grid.rowsLength_moveRows s p q hp hq hne

example (s : N.Store) (p q : N.GridPtr) (hp : N.grid.alive s p) (hq : N.grid.alive s q)
    (hne : q.raw ≠ p.raw) : N.grid.rowsLength (N.grid.moveRows s p q hp hq hne) p = 0 :=
  N.grid.rowsLength_moveRows_src s p q hp hq hne

example (s : N.Store) (p q : N.GridPtr) (hp : N.grid.alive s p) (hq : N.grid.alive s q)
    (hne : q.raw ≠ p.raw) (x : N.GridPtr) :
    (N.grid.moveRows s p q hp hq hne).alive x = s.alive x :=
  N.grid.alive_moveRows s p q hp hq hne x

/-- The offsets have one entry a row and one more; this is why the number of rows is
`off.length - 1` and why a field with no block reads as no rows. -/
example (arrs : Array (Array UInt32)) : (FlatStore.rowStarts arrs).size = arrs.size + 1 :=
  FlatStore.rowStarts_size arrs


/-! ## Axioms -/

/-- info: 'NestFixture.N.grid.rowsLength_setRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.rowsLength_setRows

/-- info: 'NestFixture.N.grid.label_setRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.label_setRows

/-- info: 'NestFixture.N.grid.alive_setRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.alive_setRows

/-- info: 'NestFixture.N.grid.rowsLength_moveRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.rowsLength_moveRows

/-- info: 'NestFixture.N.grid.rowsLength_moveRows_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.rowsLength_moveRows_src

/-- info: 'NestFixture.N.grid.alive_moveRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N.grid.alive_moveRows

/-- info: 'FlatStore.rowStarts_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlatStore.rowStarts_size

end NestFixture

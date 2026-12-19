import FlatStore

/-!
# Two nested vector fields in one kind, and a kind whose only field is one

`Test/Vec.lean` runs one nested field beside one plain one. The shapes here are the ones whose
code is generated per nested field rather than once — the two hidden fields' names, the key
disequality between them, and the laws about a data field — so a schema with two of them, and a
kind that has nothing else, are what say that generation is per field and not per kind.

The elements are of two widths on purpose: `a`'s data field is `UInt32` and `b`'s is `UInt64`, both
one word, so the two kinds of block they ask for are told apart by their lengths alone.
-/

open FlatStore

namespace Nest2Fixture

slot_schema Two where
  box where
    tag : UInt32
    a : Vec (Vec UInt32)
    b : Vec (Vec UInt64)
  bare where
    c : Vec (Vec UInt32)

def t1 : Alloced Two.BoxPtr Two.Store :=
  Two.box.new Two.Store.empty 5 #[#[1], #[2, 3]] #[#[7, 8, 9]]

#guard Two.box.tag t1.store t1.ptr == 5
#guard Two.box.aLength t1.store t1.ptr == 2
#guard Two.box.bLength t1.store t1.ptr == 1
#guard Two.box.aToArray t1.store t1.ptr == #[#[1], #[2, 3]]
#guard Two.box.bToArray t1.store t1.ptr == #[#[7, 8, 9]]

-- Writing one leaves the other, and the data field, alone.
#guard Two.box.aToArray (Two.box.setA t1.store t1.ptr #[#[4, 4, 4]]) t1.ptr == #[#[4, 4, 4]]
#guard Two.box.bToArray (Two.box.setA t1.store t1.ptr #[#[4, 4, 4]]) t1.ptr == #[#[7, 8, 9]]
#guard Two.box.tag (Two.box.setA t1.store t1.ptr #[#[4, 4, 4]]) t1.ptr == 5
#guard Two.box.bToArray (Two.box.pushB t1.store t1.ptr #[1, 2]) t1.ptr == #[#[7, 8, 9], #[1, 2]]
#guard Two.box.aToArray (Two.box.pushB t1.store t1.ptr #[1, 2]) t1.ptr == #[#[1], #[2, 3]]

-- A kind whose only field is a nested one: `new` takes the rows and nothing else.
def u1 : Alloced Two.BarePtr Two.Store := Two.bare.new t1.store #[#[1, 2]]
#guard Two.bare.cToArray u1.store u1.ptr == #[#[1, 2]]
#guard Two.box.aToArray u1.store t1.ptr == #[#[1], #[2, 3]]

-- All four of the box's blocks go back with it, so the top does not move.
#guard (Two.box.free t1.store t1.ptr).heapTop == t1.store.heapTop
#guard Two.box.aLength (Two.box.free t1.store t1.ptr) t1.ptr == 0
#guard Two.box.bLength (Two.box.free t1.store t1.ptr) t1.ptr == 0

-- One law per nested field, named after that field.
example (s : Two.Store) (p : Two.BoxPtr) (arrs : Array (Array UInt32))
    (hp : Two.box.alive s p) : Two.box.aLength (Two.box.setA s p arrs) p = arrs.size :=
  Two.box.aLength_setA s p arrs hp

example (s : Two.Store) (p : Two.BoxPtr) (arrs : Array (Array UInt64))
    (hp : Two.box.alive s p) : Two.box.bLength (Two.box.setB s p arrs) p = arrs.size :=
  Two.box.bLength_setB s p arrs hp

example (s : Two.Store) (p q : Two.BoxPtr) (arrs : Array (Array UInt64)) :
    Two.box.tag (Two.box.setB s p arrs) q = Two.box.tag s q :=
  Two.box.tag_setB s p q arrs

end Nest2Fixture

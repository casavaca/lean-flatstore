import FlatStore

/-!
# A schema with a kind of class 0 and a kind of class 1

A kind of one word has a slot of class 0 (width 1), a kind of two words one of class 1 (width 2).
The generated `slotWidth_cls` has a case for each pair of kinds; for such a pair it has to refute
`(0 : Fin numCls) = 1`. It used to try `simp_all`, which rewrites that by `Fin.zero_eq_one_iff`
to `numCls = 1` and leaves it standing, and then `decide` failed on the goal `False`, so the
schema did not elaborate at all, owning or plain.

Each schema below has that pair, in one of the shapes it was first seen in or around it:

- `A`: the one-word kind is the target of the other's own field (the shape first seen).
- `B`: the same with the kinds declared the other way round.
- `C`: the one-word kind is not the target of any own field; the owning kind owns itself.
- `D`: the one word is a `Bool`, not a `UInt32`.
- `E`: a plain schema, no own field anywhere.
- `F`: three kinds, of classes 0, 1 and 2.

Each kind's data gets distinct literals, so a mixed-up field or kind shows.
-/

namespace ClassZeroOne
open FlatStore

slot_schema A where
  box where
    v : UInt32
  tree where
    w : UInt32
    kid : box?

slot_schema B where
  tree where
    w : UInt32
    kid : box?
  box where
    v : UInt32

slot_schema C where
  box where
    v : UInt32
  other where
    z : UInt32
    kid : other?

slot_schema D where
  flag where
    on : Bool
  tree where
    w : UInt32
    kid : flag?

slot_schema E where
  box where
    v : UInt32
  pair where
    x : UInt32
    y : UInt32

slot_schema F where
  box where
    v : UInt32
  pair where
    x : UInt32
    y : UInt32
  triple where
    a : UInt32
    b : UInt32
    c : UInt32

/-! ## The classes and widths are the ones the layout gives -/

#guard (Schema.cls A.Kind.box).val == 0 && Schema.slotWidth A.Kind.box == 1
#guard (Schema.cls A.Kind.tree).val == 1 && Schema.slotWidth A.Kind.tree == 2
#guard (Schema.cls F.Kind.triple).val == 2 && Schema.slotWidth F.Kind.triple == 3

/-! ## Run time: `new`, the getter, `put` into an owner and `take` back -/

-- `A`: a box made, read, put under a tree, read through the tree, taken out again.
#guard
  let rb := A.box.new A.Store.empty 7
  let rt := A.tree.new rb.store 9
  let s := A.tree.putKid rt.store rt.ptr rb.ptr
  let t := A.tree.takeKid s rt.ptr
  A.box.v rb.store rb.ptr == 7 && A.tree.w s rt.ptr == 9 &&
    A.tree.kid s rt.ptr == .of rb.ptr && A.box.owned s rb.ptr &&
    t.taken == .of rb.ptr && A.tree.kid t.store rt.ptr == .nil &&
    !A.box.owned t.store rb.ptr && A.box.v t.store rb.ptr == 7

-- `B`: the same with the kinds the other way round.
#guard
  let rb := B.box.new B.Store.empty 13
  let rt := B.tree.new rb.store 17
  let s := B.tree.putKid rt.store rt.ptr rb.ptr
  let t := B.tree.takeKid s rt.ptr
  B.box.v s rb.ptr == 13 && B.tree.w s rt.ptr == 17 && B.box.owned s rb.ptr &&
    t.taken == .of rb.ptr && !B.box.owned t.store rb.ptr

-- `C`: the box stands alone next to an owning kind.
#guard
  let rb := C.box.new C.Store.empty 21
  let r1 := C.other.new rb.store 22
  let r2 := C.other.new r1.store 23
  let s := C.other.putKid r2.store r1.ptr r2.ptr
  C.box.v s rb.ptr == 21 && C.other.z s r1.ptr == 22 && C.other.z s r2.ptr == 23 &&
    C.other.kid s r1.ptr == .of r2.ptr && !C.box.owned s rb.ptr

-- `D`: a one-word `Bool` kind.
#guard
  let rf := D.flag.new D.Store.empty true
  let rt := D.tree.new rf.store 31
  let s := D.tree.putKid rt.store rt.ptr rf.ptr
  let t := D.tree.takeKid s rt.ptr
  D.flag.on s rf.ptr == true && D.tree.w s rt.ptr == 31 && t.taken == .of rf.ptr

-- `E`: plain.
#guard
  let rb := E.box.new E.Store.empty 41
  let rp := E.pair.new rb.store 42 43
  E.box.v rp.store rb.ptr == 41 && E.pair.x rp.store rp.ptr == 42 &&
    E.pair.y rp.store rp.ptr == 43

-- `F`: three classes.
#guard
  let rb := F.box.new F.Store.empty 51
  let rp := F.pair.new rb.store 52 53
  let rt := F.triple.new rp.store 54 55 56
  let s := rt.store
  F.box.v s rb.ptr == 51 && F.pair.x s rp.ptr == 52 && F.pair.y s rp.ptr == 53 &&
    F.triple.a s rt.ptr == 54 && F.triple.b s rt.ptr == 55 && F.triple.c s rt.ptr == 56

/-! ## The one-word kind's law -/

example (s : A.Store) (x : UInt32) :
    A.box.new s x = s.alloc A.Kind.box (fun f => match f with | A.BoxField.v => x) :=
  A.box.new.eq_alloc s x

/--
info: 'ClassZeroOne.A.box.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A.box.new.eq_alloc

end ClassZeroOne

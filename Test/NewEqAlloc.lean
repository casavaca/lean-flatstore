import FlatStore

/-!
# `new` stores each argument in its own field: `G.point.new.eq_alloc`

`G.point.new s a b` must store `a` in `x` and `b` in `y`. Both fields are `UInt32`, so a
constructor that swapped them would still typecheck, and its `WritesFields` witness would still
hold, because `allocWriter` builds the writer and the witness from the same, swapped, values.
`eq_alloc` rules that out: it equates `new` with the generic `Store.alloc` applied to an
initializer written out by hand, field by field.

`slot_schema` generates `eq_alloc` for every kind of a plain store. Here its full statement is
checked against an initializer written out by hand, and the getter theorems and the `#guard` are
client tests of it.

The getter theorems hold for an arbitrary store `s`. The `#guard` reads the fields back through
the public getters with distinct literals, so a swap fails `lake build` even without the proofs.
-/

open FlatStore

namespace NewEqFixture

slot_schema G where
  point where
    x : UInt32
    y : UInt32

/-- The generated law, checked against an initializer written out here by hand: a law that stored
`a` in `y` would not have this type. -/
example (s : G.Store) (a b : UInt32) :
    G.point.new s a b =
      s.alloc G.Kind.point (fun f => match f with
        | G.PointField.x => a
        | G.PointField.y => b) :=
  G.point.new.eq_alloc s a b

theorem G.point.new.get_x (s : G.Store) (a b : UInt32) :
    let r := G.point.new s a b
    G.point.x r.store r.ptr = a := by
  rw [G.point.new.eq_alloc]
  exact (s.alloc_fresh G.Kind.point (fun f => match f with
    | G.PointField.x => a
    | G.PointField.y => b)).2.2.1 G.PointField.x

theorem G.point.new.get_y (s : G.Store) (a b : UInt32) :
    let r := G.point.new s a b
    G.point.y r.store r.ptr = b := by
  rw [G.point.new.eq_alloc]
  exact (s.alloc_fresh G.Kind.point (fun f => match f with
    | G.PointField.x => a
    | G.PointField.y => b)).2.2.1 G.PointField.y

/-- `(x, y)` of a point made by `new` from the empty store. -/
def observe (a b : UInt32) : UInt32 × UInt32 :=
  let r := G.point.new G.Store.empty a b
  (G.point.x r.store r.ptr, G.point.y r.store r.ptr)

#guard observe 11 22 == (11, 22)

/--
info: 'NewEqFixture.G.point.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms G.point.new.eq_alloc

/--
info: 'NewEqFixture.G.point.new.get_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms G.point.new.get_x

/--
info: 'NewEqFixture.G.point.new.get_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms G.point.new.get_y

end NewEqFixture

import Test.Macro

/-!
# `new` in an owning store against `OwnMap.alloc`, by hand

`OwnGraph.edge.new s a b` must store `a` in `src` and `b` in `dst`. Both fields are `NodePtr`, so a
constructor that swapped them would still typecheck, and its `WritesFields` witness would still
hold, because `allocWriter` builds the writer and the witness from the same, swapped, values.
The equations below rule that out: each equates a kind's `new` with the generic `OwnMap.alloc`
applied to an initializer written out by hand, field by field. Own fields take no argument;
`OwnMap.alloc` leaves them empty.

Both proofs go through the library bridge `OwnMap.allocCW_eq_alloc` and only discharge its `hi`.
`slot_schema` will generate these two equations as `OwnGraph.edge.new.eq_alloc` and
`OwnGraph.node.new.eq_alloc`; the hand-written ones here keep their own names in `OwnNewEqFixture`
so the two do not collide, and then become checks of the generated statements.
-/

open FlatStore FlatStore.MemPrim FlatStore.Schema Macro

namespace OwnNewEqFixture

/-- `new` on an edge stores its first argument in `src` and its second in `dst`. -/
theorem edge_new_eq_alloc (s : OwnGraph.Store) (a b : OwnGraph.NodePtr) :
    OwnGraph.edge.new s a b =
      s.alloc OwnGraph.Kind.edge (fun f => match f with
        | OwnGraph.EdgeField.src => a
        | OwnGraph.EdgeField.dst => b) := by
  unfold OwnGraph.edge.new
  apply OwnMap.allocCW_eq_alloc
  intro m base
  rw [Mem.writeBatch_eq]
  <;> rfl

/-- `new` on a node stores its argument in `label`; its own field starts empty. -/
theorem node_new_eq_alloc (s : OwnGraph.Store) (x : UInt32) :
    OwnGraph.node.new s x =
      s.alloc OwnGraph.Kind.node (fun f => match f with
        | OwnGraph.NodeField.label => x) := by
  unfold OwnGraph.node.new
  apply OwnMap.allocCW_eq_alloc
  intro m base
  rfl

/--
info: 'FlatStore.MemPrim.OwnMap.allocCW_eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OwnMap.allocCW_eq_alloc

/--
info: 'OwnNewEqFixture.edge_new_eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms edge_new_eq_alloc

/--
info: 'OwnNewEqFixture.node_new_eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms node_new_eq_alloc

end OwnNewEqFixture

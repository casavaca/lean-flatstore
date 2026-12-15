import Test.Macro

/-!
# `new` in an owning store against `OwnMap.alloc`: `OwnGraph.edge.new.eq_alloc`

`OwnGraph.edge.new s a b` must store `a` in `src` and `b` in `dst`. Both fields are `NodePtr`, so a
constructor that swapped them would still typecheck, and its `WritesFields` witness would still
hold, because `allocWriter` builds the writer and the witness from the same, swapped, values.
The equations below rule that out: each equates a kind's `new` with the generic `OwnMap.alloc`
applied to an initializer written out by hand, field by field. Own fields take no argument;
`OwnMap.alloc` leaves them empty.

`slot_schema` generates these equations as `OwnGraph.edge.new.eq_alloc` and
`OwnGraph.node.new.eq_alloc`, proved through the library bridge `OwnMap.allocCW_eq_alloc`. Here
their full statements are checked, across a module boundary, against initializers written out by
hand.
-/

open FlatStore FlatStore.MemPrim FlatStore.Schema Macro

namespace OwnNewEqFixture

/-- `new` on an edge stores its first argument in `src` and its second in `dst`. -/
theorem edge_new_eq_alloc (s : OwnGraph.Store) (a b : OwnGraph.NodePtr) :
    OwnGraph.edge.new s a b =
      s.alloc OwnGraph.Kind.edge (fun f => match f with
        | OwnGraph.EdgeField.src => a
        | OwnGraph.EdgeField.dst => b) :=
  OwnGraph.edge.new.eq_alloc s a b

/-- `new` on a node stores its argument in `label`; its own field starts empty. -/
theorem node_new_eq_alloc (s : OwnGraph.Store) (x : UInt32) :
    OwnGraph.node.new s x =
      s.alloc OwnGraph.Kind.node (fun f => match f with
        | OwnGraph.NodeField.label => x) :=
  OwnGraph.node.new.eq_alloc s x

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

/--
info: 'Macro.OwnGraph.edge.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OwnGraph.edge.new.eq_alloc

/--
info: 'Macro.OwnGraph.node.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OwnGraph.node.new.eq_alloc

end OwnNewEqFixture

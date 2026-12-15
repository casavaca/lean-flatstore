import Test.Shapes
import Test.Macro

/-!
# `new.eq_alloc` on kinds of other shapes

`Test/NewEqAlloc.lean` checks the law of `new` on two `UInt32` fields, where `new` writes in one
batch. Here the same check, the generated law against an initializer written out by hand, on:

- one `UInt32` field, where `new` writes in a straight line and the proof is `rfl`;
- a two-word codec followed by a scalar, where the scalar is the second argument but lives at
  word 2;
- the plain `Graph` of `Test/Macro.lean`, with pointer fields, declared in another module.
-/

namespace NewEqMatrix
open FlatStore

slot_schema H where
  one where
    v : UInt32
  wide where
    xy : Shapes.Pair
    tag : UInt32

example (s : H.Store) (a : UInt32) :
    H.one.new s a =
      s.alloc H.Kind.one (fun f => match f with
        | H.OneField.v => a) :=
  H.one.new.eq_alloc s a

example (s : H.Store) (a : Shapes.Pair) (b : UInt32) :
    H.wide.new s a b =
      s.alloc H.Kind.wide (fun f => match f with
        | H.WideField.xy => a
        | H.WideField.tag => b) :=
  H.wide.new.eq_alloc s a b

example (s : Macro.Graph.Store) (a : UInt32) (b : Ptr? Macro.Graph.Kind.edge) :
    Macro.Graph.node.new s a b =
      s.alloc Macro.Graph.Kind.node (fun f => match f with
        | Macro.Graph.NodeField.label => a
        | Macro.Graph.NodeField.firstEdge => b) :=
  Macro.Graph.node.new.eq_alloc s a b

example (s : Macro.Graph.Store) (a b : Ptr Macro.Graph.Kind.node)
    (c : Ptr? Macro.Graph.Kind.edge) :
    Macro.Graph.edge.new s a b c =
      s.alloc Macro.Graph.Kind.edge (fun f => match f with
        | Macro.Graph.EdgeField.src => a
        | Macro.Graph.EdgeField.dst => b
        | Macro.Graph.EdgeField.next => c) :=
  Macro.Graph.edge.new.eq_alloc s a b c

/-- The tag of a `wide` made by `new` is its second argument, read back through the getter. -/
theorem H.wide.new.get_tag (s : H.Store) (a : Shapes.Pair) (b : UInt32) :
    let r := H.wide.new s a b
    H.wide.tag r.store r.ptr = b := by
  rw [H.wide.new.eq_alloc]
  exact (s.alloc_fresh H.Kind.wide (fun f => match f with
    | H.WideField.xy => a
    | H.WideField.tag => b)).2.2.1 H.WideField.tag

/--
info: 'NewEqMatrix.H.one.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms H.one.new.eq_alloc

/--
info: 'NewEqMatrix.H.wide.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms H.wide.new.eq_alloc

/--
info: 'Macro.Graph.edge.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Macro.Graph.edge.new.eq_alloc

/--
info: 'NewEqMatrix.H.wide.new.get_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms H.wide.new.get_tag

end NewEqMatrix

import Bytestore

/-!
# The graph schema, written with `slot_schema`

The same schema as `Test/Graph.lean`, declared rather than written out: the kinds, the field types,
the `Schema` instance with its proofs, and the typed accessors all come from the command. What the
hand-written version spells out in sixty lines is six here.
-/

namespace Macro
open Bytestore Bytestore.Schema

slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge

/-- The widths the macro worked out: nodes take two words, edges three, and the two kinds land in
different size classes. -/
example : slotWidth GKind.node = 2 ∧ slotWidth GKind.edge = 3 := by decide

/-- A field's offset in the slot is the sum of the widths of the fields before it. -/
example : index (k := GKind.node) GKind.NodeField.firstEdge = 1 ∧
    index (k := GKind.edge) GKind.EdgeField.next = 2 := by decide

/-- What a user writes with it. The accessors have the types the fields were declared with. -/
def ring3 : SlotMap GKind :=
  let (a, s) := GKind.node.new SlotMap.empty 1 .nil
  let (b, s) := GKind.node.new s 2 .nil
  let (e, s) := GKind.edge.new s a b .nil
  GKind.node.setFirstEdge s a (.of e)

/-- What a user reads back out of it. -/
def ring3Label : UInt32 :=
  let (a, s) := GKind.node.new SlotMap.empty 1 .nil
  let (b, s) := GKind.node.new s 2 .nil
  let (e, s) := GKind.edge.new s a b .nil
  let s := GKind.node.setFirstEdge s a (.of e)
  GKind.node.label s b

example : ring3Label = 2 := by native_decide

/-- The laws hold of the generated accessors, because they are the laws of `SlotMap`: this is
`get_set_self`, with the accessors unfolded. -/
theorem label_setLabel (s : SlotMap GKind) (p : Ptr GKind.node) (v : UInt32)
    (h : s.alive p) : GKind.node.label (GKind.node.setLabel s p v) p = v := by
  simp only [GKind.node.label, GKind.node.setLabel]
  exact SlotMap.get_set_self s p GKind.NodeField.label v h

end Macro

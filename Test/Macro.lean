import FlatStore

/-!
# The graph schema, written with `slot_schema`

The same schema as `Test/Graph.lean`, declared rather than written out: the kinds, the field types,
the `Schema` instance with its proofs, and the typed accessors all come from the command. What the
hand-written version spells out in sixty lines is six here.
-/

namespace Macro
open FlatStore FlatStore.Schema

slot_schema GKind where
  | node => label : UInt32, firstEdge : PtrN GKind.edge
  | edge => src : Ptr GKind.node, dst : Ptr GKind.node, next : PtrN GKind.edge

/-! The same graph with the edge list **owned**: a node owns the head of its list and an edge owns
the next one, so walking the list needs no liveness check. -/

slot_schema OGKind where
  | node => label : UInt32, own firstEdge : edge
  | edge => src : Ptr OGKind.node, dst : Ptr OGKind.node, own next : edge

/-- The widths the macro worked out: nodes take two words, edges three, and the two kinds land in
different size classes. -/
example : slotWidth GKind.node = 2 ∧ slotWidth GKind.edge = 3 := by decide

/-- A field's offset in the slot is the sum of the widths of the fields before it. -/
example : index (k := GKind.node) GKind.NodeField.firstEdge = 1 ∧
    index (k := GKind.edge) GKind.EdgeField.next = 2 := by decide

/-- What a user writes with it: the store, the typed `new`, the typed accessors. -/
def ring3Label : UInt32 :=
  let (a, s) := GKind.node.new GKind.Store.empty 1 .nil
  let (b, s) := GKind.node.new s 2 .nil
  let (e, s) := GKind.edge.new s a b .nil
  let s := GKind.node.setFirstEdge s a (.of e)
  GKind.node.label s (GKind.edge.dst s e)

example : ring3Label = 2 := by native_decide

/-- The laws come with the store: these two are generated, and they are the model's lemmas. -/
example (s : GKind.Store) (p : GKind.Node) (v : UInt32) (h : GKind.node.alive s p) :
    GKind.node.label (GKind.node.setLabel s p v) p = v :=
  GKind.node.label_set_self s p v h

example (s : GKind.Store) (p : GKind.Node) :
    GKind.node.alive (GKind.node.free s p) p = false :=
  GKind.node.free_dead s p

end Macro

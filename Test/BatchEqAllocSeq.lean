import Test.Shapes
import Test.Macro

/-!
# A batch stores each function's value at its own index in its own field: `newBatch.eq_allocSeq`

`MemMap.allocBatchW` takes a size class's memories out of the store once and claims `m` slots on them,
writing the `i`-th object's fields with `wr i`. `MemMap.allocSeq` says what that is meant to be:
`m` calls of `alloc`, the `i`-th with the fields `init i`. `allocBatchW_eq_allocSeq` equates the
two whenever each `wr i` writes the fields `init i`.

`slot_schema` generates that equation for every kind of a plain store, as
`G.point.newBatch.eq_allocSeq`. The writer `newBatch` passes is `new`'s line of writes over values
`let`-bound per index, and `allocWriter` builds it and its `WritesFields` witness from the same
values, so a batch that stored `xAt i` in `y` would still have a witness; the law rules that out
because its initializer is built from the declared fields alone.

Here the full statement of the generated law is checked against an initializer written out by
hand, on four shapes — two `UInt32` fields (the batch-writer path), one `UInt32` field (the
straight line), a two-word codec followed by a scalar, and the plain `Graph` of `Test/Macro.lean`,
whose pointer fields and field constructors are resolved across modules. The batch of two unfolded
into its two `alloc`s and the `#guard` on the public getters are client tests of it.
-/

open FlatStore

namespace BatchEqAllocSeq

slot_schema B where
  point where
    x : UInt32
    y : UInt32

/-- The fields of the `i`-th point of a batch, written out here from the two functions
`B.point.newBatch` takes: a batch that stored `xAt i` in `y` would not meet this. -/
def pinit (xAt yAt : Nat → UInt32) (i : Nat) : (f : Schema.Field B.Kind.point) → Schema.Ty f
  | B.PointField.x => xAt i
  | B.PointField.y => yAt i

/-- The generated law, checked against that initializer: `m` points whose `i`-th has `xAt i` in
`x` and `yAt i` in `y`, allocated one after the other from `s`, their handles pushed in order into
the array `newBatch` starts from. -/
example (s : B.Store) (m : Nat) (xAt yAt : Nat → UInt32) :
    B.point.newBatch s m xAt yAt =
      s.allocSeq B.Kind.point (pinit xAt yAt) m 0 (Array.emptyWithCapacity m) :=
  B.point.newBatch.eq_allocSeq s m xAt yAt

/-- A batch of two is the two `alloc`s: the first from `s` with `pinit … 0`, the second from the
store the first left with `pinit … 1`, and both handles pushed in that order. -/
theorem B.point.newBatch_two (s : B.Store) (xAt yAt : Nat → UInt32) :
    B.point.newBatch s 2 xAt yAt =
      (let r0 := s.alloc B.Kind.point (pinit xAt yAt 0)
       let r1 := r0.store.alloc B.Kind.point (pinit xAt yAt 1)
       (((Array.emptyWithCapacity 2).push r0.ptr).push r1.ptr, r1.store)) := by
  rw [B.point.newBatch.eq_allocSeq, show (2 : Nat) = 1 + 1 from rfl,
    MemPrim.MemMap.allocSeq_succ, MemPrim.MemMap.allocSeq_succ, MemPrim.MemMap.allocSeq_zero]
  rfl

/-! The same check on the other shapes: one field, where `new`'s writer is a straight line and the
law's proof is `rfl`; and a two-word codec followed by a scalar, where the scalar's function is the
second argument but its field lives at word 2. -/

slot_schema W where
  one where
    v : UInt32
  wide where
    xy : Shapes.Pair
    tag : UInt32

example (s : W.Store) (m : Nat) (vAt : Nat → UInt32) :
    W.one.newBatch s m vAt =
      s.allocSeq W.Kind.one (fun i f => match f with
        | W.OneField.v => vAt i) m 0 (Array.emptyWithCapacity m) :=
  W.one.newBatch.eq_allocSeq s m vAt

example (s : W.Store) (m : Nat) (xyAt : Nat → Shapes.Pair) (tagAt : Nat → UInt32) :
    W.wide.newBatch s m xyAt tagAt =
      s.allocSeq W.Kind.wide (fun i f => match f with
        | W.WideField.xy => xyAt i
        | W.WideField.tag => tagAt i) m 0 (Array.emptyWithCapacity m) :=
  W.wide.newBatch.eq_allocSeq s m xyAt tagAt

example (s : Macro.Graph.Store) (m : Nat) (labelAt : Nat → UInt32)
    (firstEdgeAt : Nat → Ptr? Macro.Graph.Kind.edge) :
    Macro.Graph.node.newBatch s m labelAt firstEdgeAt =
      s.allocSeq Macro.Graph.Kind.node (fun i f => match f with
        | Macro.Graph.NodeField.label => labelAt i
        | Macro.Graph.NodeField.firstEdge => firstEdgeAt i) m 0 (Array.emptyWithCapacity m) :=
  Macro.Graph.node.newBatch.eq_allocSeq s m labelAt firstEdgeAt

example (s : Macro.Graph.Store) (m : Nat) (srcAt dstAt : Nat → Ptr Macro.Graph.Kind.node)
    (nextAt : Nat → Ptr? Macro.Graph.Kind.edge) :
    Macro.Graph.edge.newBatch s m srcAt dstAt nextAt =
      s.allocSeq Macro.Graph.Kind.edge (fun i f => match f with
        | Macro.Graph.EdgeField.src => srcAt i
        | Macro.Graph.EdgeField.dst => dstAt i
        | Macro.Graph.EdgeField.next => nextAt i) m 0 (Array.emptyWithCapacity m) :=
  Macro.Graph.edge.newBatch.eq_allocSeq s m srcAt dstAt nextAt

/-- The fields of every point of a batch, read back through the public getters: a batch that
swapped the two functions, or the two indices, fails here without any proof. -/
def observe (m : Nat) (xAt yAt : Nat → UInt32) : Array (UInt32 × UInt32) :=
  let r := B.point.newBatch B.Store.empty m xAt yAt
  r.1.map fun p => (B.point.x r.2 p, B.point.y r.2 p)

#guard observe 3 (fun i => 10 + i.toUInt32) (fun i => 100 + i.toUInt32) ==
  #[(10, 100), (11, 101), (12, 102)]

/--
info: 'BatchEqAllocSeq.B.point.newBatch.eq_allocSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms B.point.newBatch.eq_allocSeq

/--
info: 'BatchEqAllocSeq.W.wide.newBatch.eq_allocSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms W.wide.newBatch.eq_allocSeq

/--
info: 'Macro.Graph.edge.newBatch.eq_allocSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Macro.Graph.edge.newBatch.eq_allocSeq

/--
info: 'BatchEqAllocSeq.B.point.newBatch_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms B.point.newBatch_two

end BatchEqAllocSeq

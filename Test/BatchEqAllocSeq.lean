import FlatStore

/-!
# A batch of allocations is a sequence of `alloc`s: `MemMap.allocBatchW_eq_allocSeq`

`MemMap.allocBatchW` takes a size class's table out of the store once and claims `m` slots on it,
writing the `i`-th object's fields with `wr i`. `MemMap.allocSeq` says what that is meant to be:
`m` calls of `alloc`, the `i`-th with the fields `init i`. `allocBatchW_eq_allocSeq` equates the
two whenever each `wr i` writes the fields `init i`.

Here the law is applied to the `newBatch` `slot_schema` generates for a plain store — whose
writers are the straight line of `writeField`s that `new` passes, over values let-bound per index
— with the initializer written out by hand, and the batch of two is unfolded into its two `alloc`s
by `allocSeq_succ` and `allocSeq_zero`. `newBatch` has no generated law yet; the law proved here
by hand is the one the generator is to produce, so this file is also the check that the generic
half of it is usable.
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

/-- The generated `newBatch` against the generic specification: `m` points whose `i`-th has `xAt i`
in `x` and `yAt i` in `y`. The proof is the one the generator is to produce — unfold `newBatch`,
apply the law, and compare the writer with `initFields` of the initializer. -/
theorem B.point.newBatch_eq_allocSeq (s : B.Store) (m : Nat) (xAt yAt : Nat → UInt32) :
    B.point.newBatch s m xAt yAt =
      s.allocSeq B.Kind.point (pinit xAt yAt) m 0 (Array.emptyWithCapacity m) := by
  unfold B.point.newBatch
  apply MemPrim.MemMap.allocBatchW_eq_allocSeq
  intro i mem base
  first
    | (rw [Mem.writeBatch_eq] <;> rfl)
    | rfl

/-- A batch of two is the two `alloc`s: the first from `s` with `pinit … 0`, the second from the
store the first left with `pinit … 1`, and both handles pushed in that order. -/
theorem B.point.newBatch_two (s : B.Store) (xAt yAt : Nat → UInt32) :
    B.point.newBatch s 2 xAt yAt =
      (let r0 := s.alloc B.Kind.point (pinit xAt yAt 0)
       let r1 := r0.store.alloc B.Kind.point (pinit xAt yAt 1)
       (((Array.emptyWithCapacity 2).push r0.ptr).push r1.ptr, r1.store)) := by
  rw [B.point.newBatch_eq_allocSeq, show (2 : Nat) = 1 + 1 from rfl,
    MemPrim.MemMap.allocSeq_succ, MemPrim.MemMap.allocSeq_succ, MemPrim.MemMap.allocSeq_zero]

/-- The fields of the two points of a batch, read back through the public getters: a batch that
swapped the two functions, or the two indices, fails here without any proof. -/
def observe (xAt yAt : Nat → UInt32) : (UInt32 × UInt32) × (UInt32 × UInt32) :=
  let r := B.point.newBatch B.Store.empty 2 xAt yAt
  let p := r.1[0]!
  let q := r.1[1]!
  ((B.point.x r.2 p, B.point.y r.2 p), (B.point.x r.2 q, B.point.y r.2 q))

#guard observe (fun i => 10 + i.toUInt32) (fun i => 20 + i.toUInt32) ==
  ((10, 20), (11, 21))

/--
info: 'BatchEqAllocSeq.B.point.newBatch_eq_allocSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms B.point.newBatch_eq_allocSeq

/--
info: 'BatchEqAllocSeq.B.point.newBatch_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms B.point.newBatch_two

end BatchEqAllocSeq

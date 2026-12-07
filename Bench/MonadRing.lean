import Bench.Workload

/-!
# The ring workload written with `StateM`

The optional monadic writing of the generated store: `modifyGet` for an operation that returns
something and the changed store, `modify` for one that returns only the changed store. It is the
same store and the same functions as `Bench/Workload.lean`'s `gen`, so it has to stay linear — a
`get` whose result outlived the next write would make that write copy the arrays. `lincheck`'s
`monad` variant is what says it does not.

It lives in its own module so that `Bench/Workload.lean` compiles to the same code it did without
it: the benchmark's instruction counts move with the layout of the module they are in.
-/

namespace Example
open FlatStore

open Macro in
def buildGenM (n : Nat) : StateM Graph.Store (Array (Ptr Graph.Kind.node)) := do
  let mut ns : Array (Ptr Graph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    ns := ns.push (← modifyGet (Graph.node.new · i.toUInt32 .nil |>.pair))
  for i in [:n] do
    let a := ns[i]!
    modify (genPushEdge · a ns[(i + 1) % n]!)
    modify (genPushEdge · a ns[(i + n / 2) % n]!)
  return ns

open Macro in
def bumpGenM (ns : Array (Ptr Graph.Kind.node)) : StateM Graph.Store Unit := do
  for p in ns do
    let q := Graph.node.firstEdge (← get) p
    if q.raw = 0 then pure () else modify (genBumpEdges · ⟨q.raw⟩ 8)

open Macro in
def sumGenM (ns : Array (Ptr Graph.Kind.node)) : StateM Graph.Store UInt64 := do
  let mut acc : UInt64 := 0
  for p in ns do
    let s ← get
    let (lbl, q) := Graph.node.get2 s p .label .firstEdge
    acc := acc + lbl.toUInt64
    if q.raw = 0 then pure () else acc := acc + genSumEdges s ⟨q.raw⟩ 8 0
  return acc

open Macro in
def workloadGenM (n : Nat) : UInt64 :=
  (do
    let ns ← buildGenM n
    bumpGenM ns
    sumGenM ns).run' Graph.Store.empty

end Example

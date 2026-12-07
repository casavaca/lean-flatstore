import Test.Graph

/-!
# The operation sequence the differential tests run

The sequence is generated from a seed and mixes allocation, writes, reads, frees and edge walks,
so freed slots get reused under new generations. It is written against `Ops`, so any store that
implements the six operations can run it: `Test/DiffTest.lean` runs it on the byte implementation
and `Test/MemDiff.lean` on the one-definition slot map, both against the model.
-/

namespace Example
open Bytestore Bytestore.MemPrim

/-- What one run observes: everything the test compares. -/
structure Obs where
  labels : List UInt32 := []
  neigh : List (List UInt32) := []
  deadReads : List UInt32 := []
  aliveBits : List Bool := []
  deriving BEq, Repr

structure Run (S : Type) where
  store : S
  nodes : Array Node := #[]
  freed : Array Node := #[]
  obs : Obs := {}

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

variable {S : Type} [Ops S]

/-- One step of the sequence.

The record is destructured first, so that the store is held by a local and not by the record while
it is written: otherwise every write copies it. `lincheck` is what notices if that happens again —
the copy is silent, and shows only as the ring workload going quadratic.
-/
def step : Run S → UInt64 → Run S
  | ⟨s, nodes, freed, obs⟩, rnd =>
    let pick (n : Nat) : Nat := if n == 0 then 0 else (rnd / 7).toNat % n
    match (rnd / 1024).toNat % 10 with
    | 0 | 1 | 2 =>
      -- Add a node.
      let (p, s) := addNode s ((rnd % 1000).toUInt32)
      ⟨s, nodes.push p, freed, obs⟩
    | 3 | 4 | 5 =>
      -- Add an edge between two existing nodes.
      if nodes.isEmpty then ⟨s, nodes, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let b := nodes[(pick nodes.size + 1) % nodes.size]!
        let (_, s) := addEdge s a b
        ⟨s, nodes, freed, obs⟩
    | 6 =>
      -- Write a label.
      if nodes.isEmpty then ⟨s, nodes, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        ⟨setLabel s a ((rnd % 500).toUInt32), nodes, freed, obs⟩
    | 7 =>
      -- Read labels and a neighbour list.
      if nodes.isEmpty then ⟨s, nodes, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let lbl := label s a
        let ns := (neighbors s a 32).map fun n => label s n
        ⟨s, nodes, freed, { obs with labels := lbl :: obs.labels, neigh := ns :: obs.neigh }⟩
    | 8 =>
      -- Bump the labels along one node's edges.
      if nodes.isEmpty then ⟨s, nodes, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        ⟨bumpLabels s a 32, nodes, freed, obs⟩
    | _ =>
      -- Free a node, then read through every pointer freed so far.
      if nodes.size < 2 then ⟨s, nodes, freed, obs⟩
      else
        let i := pick nodes.size
        let a := nodes[i]!
        let s := Ops.free s a
        let dead := freed.push a
        let sum := dead.foldl (fun acc q => label s q + acc) 0
        let bits := dead.foldr (fun q acc => Ops.alive s q :: acc) obs.aliveBits
        ⟨s, nodes.eraseIdx! i, dead,
          { obs with deadReads := sum :: obs.deadReads, aliveBits := bits }⟩

def runSeq (s₀ : S) (n : Nat) : Obs :=
  go ⟨s₀, #[], #[], {}⟩ 12345 n
where
  go (r : Run S) (rnd : UInt64) : Nat → Obs
    | 0 => r.obs
    | k + 1 => go (step r rnd) (nextRand rnd) k

end Example

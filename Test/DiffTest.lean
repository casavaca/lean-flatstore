import Test.Graph

/-!
# Differential test

The same operation sequence runs on `SlotMap Kind`, which is the byte implementation at run time,
and on `Model Kind`, which runs as the model is written. Every observation must agree.

The sequence is generated from a seed and mixes allocation, writes, reads, frees and edge walks,
so freed slots get reused under new generations.
-/

namespace Example
open Bytestore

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
it is written: otherwise every write copies it. Running the test with `LEAN_ABORT_ON_NONLINEAR=1`
fails if that ever happens again.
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

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := runSeq (Ops.empty : SlotMap Kind) n
  let om := runSeq (Ops.empty : Model Kind) n
  if ob == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.neigh.length} walks, \
{ob.deadReads.length} dead reads, {ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"impl:  {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.main args

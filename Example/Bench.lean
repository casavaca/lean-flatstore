import Example.Graph

/-!
# Benchmark

The same generic code runs on both stores: build a graph of `n` nodes in a ring with a few extra
edges, walk every node's edge list, and bump labels along it.
-/

namespace Example
open Bytestore

variable {S : Type} [Store S Kind]

/-- Build a ring of `n` nodes, each with an edge to the next and to the node `n/2` away. -/
def build (s₀ : S) (n : Nat) : Array Node × S := Id.run do
  let mut s := s₀
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := addNode s (i.toUInt32)
    s := s'
    ns := ns.push p
  for i in [:n] do
    let (_, s') := addEdge s ns[i]! ns[(i + 1) % n]!
    s := s'
    let (_, s'') := addEdge s' ns[i]! ns[(i + n / 2) % n]!
    s := s''
  return (ns, s)

/-- Read every node's label and the labels of its neighbours; returns a checksum. -/
def sumAll (s : S) (ns : Array Node) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (label s p).toUInt64
    for q in neighbors s p 8 do
      acc := acc + (label s q).toUInt64
  return acc

def bumpAll (s₀ : S) (ns : Array Node) : S := Id.run do
  let mut s := s₀
  for p in ns do
    s := bumpLabels s p 8
  return s

def workload (s₀ : S) (n : Nat) : UInt64 :=
  let (ns, s) := build s₀ n
  let s := bumpAll s ns
  sumAll s ns

end Example

open Example Bytestore

def timeIt (label : String) (f : Unit → UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let t1 ← IO.monoMsNow
  IO.println s!"{label}: {t1 - t0} ms (checksum {r})"

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind (·.toNat?)).getD 100000
  let which := args[1]?.getD "both"
  IO.println s!"n = {n}"
  if which == "byte" || which == "both" then
    timeIt "byte" fun _ => workload (Store.empty : ByteStore Kind) n
  if which == "hash" || which == "both" then
    timeIt "hash" fun _ => workload (Store.empty : HashStore Kind) n

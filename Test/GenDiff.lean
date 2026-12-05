import Bytestore

/-!
# The generated store against the model

`slot_schema` emits a store whose operations are the model's in the logic and byte writes at run
time, linked by `implemented_by` and `unsafeCast`. That link is trusted, so this is the test that
stands behind it: the same random sequence of allocations, writes, reads and frees runs on the
generated store and on `Model`, through pointers of both kinds including dead ones, and every
observation must agree.

The schema has two kinds of different widths, so the two run in different size classes and the
test covers the per-class fields of the generated representation.
-/

namespace GenDiff
open Bytestore Bytestore.Schema

slot_schema GK where
  | node => label : UInt32, firstEdge : PtrN GK.edge
  | edge => src : Ptr GK.node, dst : Ptr GK.node, next : PtrN GK.edge

/-! ## The same operations on the model

The model side is the generic `Model`, read through the same schema.
-/

abbrev M := Model GK

def mLabel (m : M) (p : Ptr GK.node) : UInt32 := m.get p GK.NodeField.label
def mSetLabel (m : M) (p : Ptr GK.node) (v : UInt32) : M := m.set p GK.NodeField.label v
def mFirstEdge (m : M) (p : Ptr GK.node) : PtrN GK.edge := m.get p GK.NodeField.firstEdge
def mSetFirstEdge (m : M) (p : Ptr GK.node) (v : PtrN GK.edge) : M :=
  m.set p GK.NodeField.firstEdge v
def mDst (m : M) (p : Ptr GK.edge) : Ptr GK.node := m.get p GK.EdgeField.dst
def mNext (m : M) (p : Ptr GK.edge) : PtrN GK.edge := m.get p GK.EdgeField.next
def mNewNode (m : M) (lbl : UInt32) (fe : PtrN GK.edge) : Ptr GK.node × M :=
  m.alloc GK.node fun | GK.NodeField.label => lbl | GK.NodeField.firstEdge => fe
def mNewEdge (m : M) (a b : Ptr GK.node) (nx : PtrN GK.edge) : Ptr GK.edge × M :=
  m.alloc GK.edge fun
    | GK.EdgeField.src => a | GK.EdgeField.dst => b | GK.EdgeField.next => nx

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407
def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

/-- Everything readable about the object numbered `raw`, read as a node and as an edge. -/
def obsStore (s : GK.Store) (raw : Nat) : UInt64 :=
  let n : Ptr GK.node := ⟨raw⟩
  let e : Ptr GK.edge := ⟨raw⟩
  let h := mix 17 (GK.node.label s n).toUInt64
  let h := mix h (GK.node.firstEdge s n).raw.toUInt64
  let h := mix h (GK.edge.src s e).raw.toUInt64
  let h := mix h (GK.edge.dst s e).raw.toUInt64
  let h := mix h (GK.edge.next s e).raw.toUInt64
  let h := mix h (if GK.node.alive s n then 1 else 0)
  mix h (if GK.edge.alive s e then 2 else 0)

def obsModel (m : M) (raw : Nat) : UInt64 :=
  let n : Ptr GK.node := ⟨raw⟩
  let e : Ptr GK.edge := ⟨raw⟩
  let h := mix 17 (mLabel m n).toUInt64
  let h := mix h (mFirstEdge m n).raw.toUInt64
  let h := mix h (m.get e GK.EdgeField.src).raw.toUInt64
  let h := mix h (mDst m e).raw.toUInt64
  let h := mix h (mNext m e).raw.toUInt64
  let h := mix h (if m.alive n then 1 else 0)
  mix h (if m.alive e then 2 else 0)

/-- One run: the sequence of per-step observation hashes. -/
def run (seed : UInt64) (steps : Nat) : Array UInt64 × Array UInt64 := Id.run do
  let mut s := GK.Store.empty
  let mut m : M := Model.empty
  let mut raws : Array Nat := #[]
  let mut ts : Array UInt64 := #[]
  let mut tm : Array UInt64 := #[]
  let mut rnd := seed
  for _ in [:steps] do
    rnd := nextRand rnd
    let pick : Nat := if raws.isEmpty then 0 else (rnd / 7).toNat % raws.size
    let r : Nat := raws[pick]?.getD 0
    let w := rnd / 3
    match (rnd / 1024).toNat % 8 with
    | 0 =>
      let (p, s') := GK.node.new s w.toUInt32 ⟨r⟩
      let (q, m') := mNewNode m w.toUInt32 ⟨r⟩
      s := s'; m := m'
      raws := raws.push p.raw
      ts := ts.push p.raw.toUInt64; tm := tm.push q.raw.toUInt64
    | 1 =>
      let (p, s') := GK.edge.new s ⟨r⟩ ⟨r⟩ ⟨r⟩
      let (q, m') := mNewEdge m ⟨r⟩ ⟨r⟩ ⟨r⟩
      s := s'; m := m'
      raws := raws.push p.raw
      ts := ts.push p.raw.toUInt64; tm := tm.push q.raw.toUInt64
    | 2 => s := GK.node.setLabel s ⟨r⟩ w.toUInt32; m := mSetLabel m ⟨r⟩ w.toUInt32
    | 3 => s := GK.node.setFirstEdge s ⟨r⟩ ⟨r⟩; m := mSetFirstEdge m ⟨r⟩ ⟨r⟩
    | 4 => s := GK.edge.setNext s ⟨r⟩ ⟨r⟩; m := m.set (⟨r⟩ : Ptr GK.edge) GK.EdgeField.next ⟨r⟩
    | 5 => s := GK.edge.setDst s ⟨r⟩ ⟨r⟩; m := m.set (⟨r⟩ : Ptr GK.edge) GK.EdgeField.dst ⟨r⟩
    | 6 =>
      if (rnd / 65536).toNat % 2 == 0 then
        s := GK.node.free s ⟨r⟩; m := m.free (⟨r⟩ : Ptr GK.node)
      else
        s := GK.edge.free s ⟨r⟩; m := m.free (⟨r⟩ : Ptr GK.edge)
    | _ =>
      ts := ts.push (obsStore s r); tm := tm.push (obsModel m r)
  -- At the end, read every object ever allocated, on both sides.
  for raw in raws do
    ts := ts.push (obsStore s raw); tm := tm.push (obsModel m raw)
  return (ts, tm)

def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]?.bind (·.toNat?)).getD 20
  let steps := (args[1]?.bind (·.toNat?)).getD 5000
  let mut bad := 0
  for i in [:seeds] do
    let (a, b) := run (nextRand (i.toUInt64 + 1)) steps
    if a != b then
      bad := bad + 1
      IO.eprintln s!"seed {i}: mismatch"
  IO.println s!"done, {bad} mismatching seeds of {seeds}, {steps} steps each"
  return if bad == 0 then 0 else 1

end GenDiff

def main (args : List String) : IO UInt32 := GenDiff.main args

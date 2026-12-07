import FlatStore
import Test.Model

/-!
# The generated store against the model

`slot_schema` emits a store that **is** the generic `Mem` store, so there is no run-time link to
trust any more. What this test stands behind is the macro's own arithmetic — the kind numbers, the
classes, the widths and the field indices it works out — against a model written independently:
the same random sequence of allocations, writes, reads and frees runs on the generated store and
on `Model`, through pointers of both kinds including dead ones, and every observation must agree.

The two sides pack a pointer differently, so each keeps its own pointers and the comparison is of
what is read, not of the pointers themselves. The schema has two kinds of different widths, so the
two run in different size classes.
-/

namespace GenDiff
open FlatStore FlatStore.Schema

slot_schema Graph where
  node where
    label : UInt32
    firstEdge : Ptr? edge
  edge where
    src : Ptr node
    dst : Ptr node
    next : Ptr? edge

/-! ## The same operations on the model

The model side is the generic `Model`, read through the same schema.
-/

abbrev M := Model Graph.Kind

def mLabel (m : M) (p : Graph.NodePtr) : UInt32 := m.get p Graph.NodeField.label
def mSetLabel (m : M) (p : Graph.NodePtr) (v : UInt32) : M := m.set p Graph.NodeField.label v
def mFirstEdge (m : M) (p : Graph.NodePtr) : Ptr? Graph.Kind.edge :=
  m.get p Graph.NodeField.firstEdge
def mSetFirstEdge (m : M) (p : Graph.NodePtr) (v : Ptr? Graph.Kind.edge) : M :=
  m.set p Graph.NodeField.firstEdge v
def mDst (m : M) (p : Graph.EdgePtr) : Graph.NodePtr := m.get p Graph.EdgeField.dst
def mNext (m : M) (p : Graph.EdgePtr) : Ptr? Graph.Kind.edge := m.get p Graph.EdgeField.next
def mNewNode (m : M) (lbl : UInt32) (fe : Ptr? Graph.Kind.edge) : Graph.NodePtr × M :=
  m.alloc Graph.Kind.node fun | Graph.NodeField.label => lbl | Graph.NodeField.firstEdge => fe
def mNewEdge (m : M) (a b : Graph.NodePtr) (nx : Ptr? Graph.Kind.edge) : Graph.EdgePtr × M :=
  m.alloc Graph.Kind.edge fun
    | Graph.EdgeField.src => a | Graph.EdgeField.dst => b | Graph.EdgeField.next => nx

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407
def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

/-- Everything readable about the object numbered `raw`, read as a node and as an edge.

A pointer's own value is never hashed: the two sides pack one differently. What is hashed is what
a pointer leads to — whether a field is empty, and the label of the node an edge points at — which
is the same on both sides when the stores agree.
-/
def obsStore (s : Graph.Store) (raw : Nat) : UInt64 :=
  let n : Graph.NodePtr := ⟨raw⟩
  let e : Graph.EdgePtr := ⟨raw⟩
  let h := mix 17 (Graph.node.label s n).toUInt64
  let h := mix h (if (Graph.node.firstEdge s n).raw = 0 then 1 else 2)
  let h := mix h (Graph.node.label s (Graph.edge.src s e)).toUInt64
  let h := mix h (Graph.node.label s (Graph.edge.dst s e)).toUInt64
  let h := mix h (if (Graph.edge.next s e).raw = 0 then 1 else 2)
  let h := mix h (if Graph.node.alive s n then 1 else 0)
  mix h (if Graph.edge.alive s e then 2 else 0)

def obsModel (m : M) (raw : Nat) : UInt64 :=
  let n : Graph.NodePtr := ⟨raw⟩
  let e : Graph.EdgePtr := ⟨raw⟩
  let h := mix 17 (mLabel m n).toUInt64
  let h := mix h (if (mFirstEdge m n).raw = 0 then 1 else 2)
  let h := mix h (mLabel m (m.get e Graph.EdgeField.src)).toUInt64
  let h := mix h (mLabel m (mDst m e)).toUInt64
  let h := mix h (if (mNext m e).raw = 0 then 1 else 2)
  let h := mix h (if m.alive n then 1 else 0)
  mix h (if m.alive e then 2 else 0)

/-- One run: the sequence of per-step observation hashes. -/
def run (seed : UInt64) (steps : Nat) : Array UInt64 × Array UInt64 := Id.run do
  let mut s := Graph.Store.empty
  let mut m : M := Model.empty
  -- One array of pointers per side: the two pack a pointer differently, so the `i`th object of
  -- one side is compared with the `i`th of the other.
  let mut raws : Array Nat := #[]
  let mut mraws : Array Nat := #[]
  let mut ts : Array UInt64 := #[]
  let mut tm : Array UInt64 := #[]
  let mut rnd := seed
  for _ in [:steps] do
    rnd := nextRand rnd
    let pick : Nat := if raws.isEmpty then 0 else (rnd / 7).toNat % raws.size
    let r : Nat := raws[pick]?.getD 0
    let rm : Nat := mraws[pick]?.getD 0
    let w := rnd / 3
    match (rnd / 1024).toNat % 8 with
    | 0 =>
      let rs := Graph.node.new s w.toUInt32 ⟨r⟩
      let (q, m') := mNewNode m w.toUInt32 ⟨rm⟩
      s := rs.store; m := m'
      raws := raws.push rs.ptr.raw
      mraws := mraws.push q.raw
    | 1 =>
      let rs := Graph.edge.new s ⟨r⟩ ⟨r⟩ ⟨r⟩
      let (q, m') := mNewEdge m ⟨rm⟩ ⟨rm⟩ ⟨rm⟩
      s := rs.store; m := m'
      raws := raws.push rs.ptr.raw
      mraws := mraws.push q.raw
    | 2 => s := Graph.node.setLabel s ⟨r⟩ w.toUInt32; m := mSetLabel m ⟨rm⟩ w.toUInt32
    | 3 => s := Graph.node.setFirstEdge s ⟨r⟩ ⟨r⟩; m := mSetFirstEdge m ⟨rm⟩ ⟨rm⟩
    | 4 => s := Graph.edge.setNext s ⟨r⟩ ⟨r⟩; m := m.set (⟨rm⟩ : Graph.EdgePtr) Graph.EdgeField.next ⟨rm⟩
    | 5 => s := Graph.edge.setDst s ⟨r⟩ ⟨r⟩; m := m.set (⟨rm⟩ : Graph.EdgePtr) Graph.EdgeField.dst ⟨rm⟩
    | 6 =>
      if (rnd / (2 ^ 16 : Nat).toUInt64).toNat % 2 == 0 then
        s := Graph.node.free s ⟨r⟩; m := m.free (⟨rm⟩ : Graph.NodePtr)
      else
        s := Graph.edge.free s ⟨r⟩; m := m.free (⟨rm⟩ : Graph.EdgePtr)
    | _ =>
      ts := ts.push (obsStore s r); tm := tm.push (obsModel m rm)
  -- At the end, read every object ever allocated, on both sides.
  for i in [:raws.size] do
    ts := ts.push (obsStore s raws[i]!)
    tm := tm.push (obsModel m (mraws[i]?.getD 0))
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

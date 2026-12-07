import FlatStore
import Test.OwnModel

/-!
# The generated owning store against the ownership model

The owning store `slot_schema` generates **is** `MemPrim.OwnMap`, so the reference it is checked
against is the ownership model of `Test/OwnModel.lean`, which is written independently: the same
random sequence of allocations, data writes, `put`s, `take`s and frees runs on both, on arbitrary
pointers including dead ones, owned ones and pointers of the wrong kind, and every observation
must agree.

The two pack a pointer differently, so each side keeps its own pointers and what is hashed is what
a pointer leads to rather than its value.
-/

namespace OwnGenDiff
open FlatStore FlatStore.Schema FlatStore.OwnSchema FlatStore.MemPrim

slot_schema OK where
  node where
    label : UInt32
    firstEdge : edge?
  edge where
    src : Ptr node
    dst : Ptr node
    next : edge?

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407
def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

/-- Everything readable about the object numbered `raw`, on the generated store. -/
def obsGen (s : OK.OwnStore) (raw : Nat) : UInt64 :=
  let n : Ptr OK.Kind.node := ⟨raw⟩
  let e : Ptr OK.Kind.edge := ⟨raw⟩
  let h := mix 17 (OK.node.olabel s n).toUInt64
  let h := mix h (if (OK.node.firstEdge s n).raw = 0 then 1 else 2)
  let h := mix h (OK.node.olabel s (OK.edge.osrc s e)).toUInt64
  let h := mix h (OK.node.olabel s (OK.edge.odst s e)).toUInt64
  let h := mix h (if (OK.edge.next s e).raw = 0 then 1 else 2)
  let h := mix h (if OK.node.oalive s n then 1 else 0)
  let h := mix h (if OK.edge.oalive s e then 2 else 0)
  let h := mix h (if OK.node.oowned s n then 4 else 0)
  mix h (if OK.edge.oowned s e then 8 else 0)

/-- The same, on the ownership model. -/
def obsMap (u : OwnModel OK.Kind) (raw : Nat) : UInt64 :=
  let n : Ptr OK.Kind.node := ⟨raw⟩
  let e : Ptr OK.Kind.edge := ⟨raw⟩
  let h := mix 17 (u.get n OK.NodeField.label).toUInt64
  let h := mix h (if (u.child n OK.NodeOwn.firstEdge).raw = 0 then 1 else 2)
  let h := mix h (u.get (u.get e OK.EdgeField.src) OK.NodeField.label).toUInt64
  let h := mix h (u.get (u.get e OK.EdgeField.dst) OK.NodeField.label).toUInt64
  let h := mix h (if (u.child e OK.EdgeOwn.next).raw = 0 then 1 else 2)
  let h := mix h (if u.alive n then 1 else 0)
  let h := mix h (if u.alive e then 2 else 0)
  let h := mix h (if u.owned n then 4 else 0)
  mix h (if u.owned e then 8 else 0)

/-- One run: the sequence of per-step observation hashes, from both sides. -/
def run (seed : UInt64) (steps : Nat) : Array UInt64 × Array UInt64 := Id.run do
  let mut s := OK.OwnStore.empty
  let mut u : OwnModel OK.Kind := OwnModel.empty
  let mut raws : Array Nat := #[]
  let mut uraws : Array Nat := #[]
  let mut ts : Array UInt64 := #[]
  let mut tm : Array UInt64 := #[]
  let mut rnd := seed
  for _ in [:steps] do
    rnd := nextRand rnd
    let pick : Nat := if raws.isEmpty then 0 else (rnd / 7).toNat % raws.size
    let pick2 : Nat := if raws.isEmpty then 0 else (rnd / (2 ^ 20 + 7 : Nat).toUInt64).toNat % raws.size
    let r : Nat := raws[pick]?.getD 0
    let r2 : Nat := raws[pick2]?.getD 0
    let ur : Nat := uraws[pick]?.getD 0
    let ur2 : Nat := uraws[pick2]?.getD 0
    let w := rnd / 3
    match (rnd / 1024).toNat % 10 with
    | 0 =>
      let (p, s') := OK.node.onew s w.toUInt32
      let (q, u') := u.alloc OK.Kind.node fun | OK.NodeField.label => w.toUInt32
      s := s'; u := u'
      raws := raws.push p.raw
      uraws := uraws.push q.raw
    | 1 =>
      let (p, s') := OK.edge.onew s ⟨r⟩ ⟨r2⟩
      let (q, u') := u.alloc OK.Kind.edge fun
        | OK.EdgeField.src => ⟨ur⟩ | OK.EdgeField.dst => ⟨ur2⟩
      s := s'; u := u'
      raws := raws.push p.raw
      uraws := uraws.push q.raw
    | 2 =>
      s := OK.node.osetLabel s ⟨r⟩ w.toUInt32
      u := u.set (⟨ur⟩ : Ptr OK.Kind.node) OK.NodeField.label w.toUInt32
    | 3 =>
      s := OK.edge.osetDst s ⟨r⟩ ⟨r2⟩
      u := u.set (⟨ur⟩ : Ptr OK.Kind.edge) OK.EdgeField.dst ⟨ur2⟩
    | 4 =>
      -- Put an edge in a node's own field: fails unless both are alive, the edge has no owner
      -- and the field is empty.
      s := OK.node.putFirstEdge s ⟨r⟩ ⟨r2⟩
      u := u.put (⟨ur⟩ : Ptr OK.Kind.node) OK.NodeOwn.firstEdge ⟨ur2⟩
    | 5 =>
      s := OK.edge.putNext s ⟨r⟩ ⟨r2⟩
      u := u.put (⟨ur⟩ : Ptr OK.Kind.edge) OK.EdgeOwn.next ⟨ur2⟩
    | 6 =>
      let (q, s') := OK.node.takeFirstEdge s ⟨r⟩
      let (q', u') := u.take (⟨ur⟩ : Ptr OK.Kind.node) OK.NodeOwn.firstEdge
      s := s'; u := u'
      ts := ts.push (if q.raw = 0 then 1 else 2); tm := tm.push (if q'.raw = 0 then 1 else 2)
    | 7 =>
      let (q, s') := OK.edge.takeNext s ⟨r⟩
      let (q', u') := u.take (⟨ur⟩ : Ptr OK.Kind.edge) OK.EdgeOwn.next
      s := s'; u := u'
      ts := ts.push (if q.raw = 0 then 1 else 2); tm := tm.push (if q'.raw = 0 then 1 else 2)
    | 8 =>
      if (rnd / (2 ^ 16 : Nat).toUInt64).toNat % 2 == 0 then
        s := OK.node.ofree s ⟨r⟩; u := u.free (⟨ur⟩ : Ptr OK.Kind.node)
      else
        s := OK.edge.ofree s ⟨r⟩; u := u.free (⟨ur⟩ : Ptr OK.Kind.edge)
    | _ =>
      ts := ts.push (obsGen s r); tm := tm.push (obsMap u ur)
  -- At the end, read every object ever allocated, on both sides.
  for i in [:raws.size] do
    ts := ts.push (obsGen s raws[i]!)
    tm := tm.push (obsMap u (uraws[i]?.getD 0))
  return (ts, tm)

def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]?.bind (·.toNat?)).getD 20
  let steps := (args[1]?.bind (·.toNat?)).getD 3000
  let mut bad := 0
  for i in [:seeds] do
    let (a, b) := run (nextRand (i.toUInt64 + 1)) steps
    if a != b then
      bad := bad + 1
      IO.eprintln s!"seed {i}: mismatch"
  IO.println s!"done, {bad} mismatching seeds of {seeds}, {steps} steps each"
  return if bad == 0 then 0 else 1

end OwnGenDiff

def main (args : List String) : IO UInt32 := OwnGenDiff.main args

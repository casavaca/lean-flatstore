import FlatStore
import Test.OwnModel

/-!
# The generated owning store against the ownership model

The owning store `slot_schema` generates **is** `MemPrim.OwnMap`, so the reference it is checked
against is the ownership model of `Test/OwnModel.lean`, which is written independently: the same
random sequence of allocations, data writes, `put`s, `take`s, head insertions of one and of two
edges, and frees runs on both, on arbitrary pointers including dead ones, owned ones and pointers
of the wrong kind, and every observation must agree.

The two pack a pointer differently, so each side keeps its own pointers and what is hashed is what
a pointer leads to rather than its value.
-/

namespace OwnGenDiff
open FlatStore FlatStore.Schema FlatStore.OwnSchema FlatStore.MemPrim

slot_schema OwnGraph where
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
def obsGen (s : OwnGraph.Store) (raw : Nat) : UInt64 :=
  let n : OwnGraph.NodePtr := ⟨raw⟩
  let e : OwnGraph.EdgePtr := ⟨raw⟩
  let h := mix 17 (OwnGraph.node.label s n).toUInt64
  let h := mix h (if (OwnGraph.node.firstEdge s n).raw = 0 then 1 else 2)
  let h := mix h (OwnGraph.node.label s (OwnGraph.edge.src s e)).toUInt64
  let h := mix h (OwnGraph.node.label s (OwnGraph.edge.dst s e)).toUInt64
  let h := mix h (if (OwnGraph.edge.next s e).raw = 0 then 1 else 2)
  let h := mix h (if OwnGraph.node.alive s n then 1 else 0)
  let h := mix h (if OwnGraph.edge.alive s e then 2 else 0)
  let h := mix h (if OwnGraph.node.owned s n then 4 else 0)
  mix h (if OwnGraph.edge.owned s e then 8 else 0)

/-- The same, on the ownership model. -/
def obsMap (u : OwnModel OwnGraph.Kind) (raw : Nat) : UInt64 :=
  let n : OwnGraph.NodePtr := ⟨raw⟩
  let e : OwnGraph.EdgePtr := ⟨raw⟩
  let h := mix 17 (u.get n OwnGraph.NodeField.label).toUInt64
  let h := mix h (if (u.child n OwnGraph.NodeOwn.firstEdge).raw = 0 then 1 else 2)
  let h := mix h (u.get (u.get e OwnGraph.EdgeField.src) OwnGraph.NodeField.label).toUInt64
  let h := mix h (u.get (u.get e OwnGraph.EdgeField.dst) OwnGraph.NodeField.label).toUInt64
  let h := mix h (if (u.child e OwnGraph.EdgeOwn.next).raw = 0 then 1 else 2)
  let h := mix h (if u.alive n then 1 else 0)
  let h := mix h (if u.alive e then 2 else 0)
  let h := mix h (if u.owned n then 4 else 0)
  mix h (if u.owned e then 8 else 0)

/-- The model's head insertion: `take` the node's list, allocate the edge with `src` and `dst`,
`put` it in the node's field and the old head, if any, in the edge's `next`. The generated
`pushFirstEdge` does this in one pass; `push2FirstEdge` must do it twice. -/
def modelPush (u : OwnModel OwnGraph.Kind) (n src dst : Nat) :
    OwnGraph.EdgePtr × OwnModel OwnGraph.Kind :=
  let (q, u1) := u.take (⟨n⟩ : OwnGraph.NodePtr) OwnGraph.NodeOwn.firstEdge
  let (e, u2) := u1.alloc OwnGraph.Kind.edge fun
    | OwnGraph.EdgeField.src => ⟨src⟩ | OwnGraph.EdgeField.dst => ⟨dst⟩
  let u3 := u2.put (⟨n⟩ : OwnGraph.NodePtr) OwnGraph.NodeOwn.firstEdge e
  (e, match q.toOption with
    | some c => u3.put e OwnGraph.EdgeOwn.next c
    | none => u3)

/-- One run: the sequence of per-step observation hashes, from both sides, and how many times the
double push ran on a live node. -/
def run (seed : UInt64) (steps : Nat) : Array UInt64 × Array UInt64 × Nat := Id.run do
  let mut s := OwnGraph.Store.empty
  let mut u : OwnModel OwnGraph.Kind := OwnModel.empty
  let mut raws : Array Nat := #[]
  let mut uraws : Array Nat := #[]
  let mut ts : Array UInt64 := #[]
  let mut tm : Array UInt64 := #[]
  let mut rnd := seed
  let mut pushes2 := 0
  for _ in [:steps] do
    rnd := nextRand rnd
    let pick : Nat := if raws.isEmpty then 0 else (rnd / 7).toNat % raws.size
    let pick2 : Nat := if raws.isEmpty then 0 else (rnd / (2 ^ 20 + 7 : Nat).toUInt64).toNat % raws.size
    let r : Nat := raws[pick]?.getD 0
    let r2 : Nat := raws[pick2]?.getD 0
    let ur : Nat := uraws[pick]?.getD 0
    let ur2 : Nat := uraws[pick2]?.getD 0
    let w := rnd / 3
    match (rnd / 1024).toNat % 12 with
    | 0 =>
      let rs := OwnGraph.node.new s w.toUInt32
      let (q, u') := u.alloc OwnGraph.Kind.node fun | OwnGraph.NodeField.label => w.toUInt32
      s := rs.store; u := u'
      raws := raws.push rs.ptr.raw
      uraws := uraws.push q.raw
    | 1 =>
      let rs := OwnGraph.edge.new s ⟨r⟩ ⟨r2⟩
      let (q, u') := u.alloc OwnGraph.Kind.edge fun
        | OwnGraph.EdgeField.src => ⟨ur⟩ | OwnGraph.EdgeField.dst => ⟨ur2⟩
      s := rs.store; u := u'
      raws := raws.push rs.ptr.raw
      uraws := uraws.push q.raw
    | 2 =>
      s := OwnGraph.node.setLabel s ⟨r⟩ w.toUInt32
      u := u.set (⟨ur⟩ : OwnGraph.NodePtr) OwnGraph.NodeField.label w.toUInt32
    | 3 =>
      s := OwnGraph.edge.setDst s ⟨r⟩ ⟨r2⟩
      u := u.set (⟨ur⟩ : OwnGraph.EdgePtr) OwnGraph.EdgeField.dst ⟨ur2⟩
    | 4 =>
      -- Put an edge in a node's own field. The pointers are arbitrary, so the `?` form is what
      -- this test wants: it answers `none` unless both are alive, the edge has no owner and the
      -- field is empty, which is what the model's `put` does nothing on.
      s := (OwnGraph.node.putFirstEdge? s ⟨r⟩ ⟨r2⟩).getD s
      u := u.put (⟨ur⟩ : OwnGraph.NodePtr) OwnGraph.NodeOwn.firstEdge ⟨ur2⟩
    | 5 =>
      s := (OwnGraph.edge.putNext? s ⟨r⟩ ⟨r2⟩).getD s
      u := u.put (⟨ur⟩ : OwnGraph.EdgePtr) OwnGraph.EdgeOwn.next ⟨ur2⟩
    | 6 =>
      let rs := (OwnGraph.node.takeFirstEdge? s ⟨r⟩).getD ⟨.nil, s⟩
      let (q', u') := u.take (⟨ur⟩ : OwnGraph.NodePtr) OwnGraph.NodeOwn.firstEdge
      s := rs.store; u := u'
      ts := ts.push (if rs.taken.raw = 0 then 1 else 2)
      tm := tm.push (if q'.raw = 0 then 1 else 2)
    | 7 =>
      let rs := (OwnGraph.edge.takeNext? s ⟨r⟩).getD ⟨.nil, s⟩
      let (q', u') := u.take (⟨ur⟩ : OwnGraph.EdgePtr) OwnGraph.EdgeOwn.next
      s := rs.store; u := u'
      ts := ts.push (if rs.taken.raw = 0 then 1 else 2)
      tm := tm.push (if q'.raw = 0 then 1 else 2)
    | 8 =>
      -- A head insertion in one pass, against the model's three steps. The only condition is
      -- that the node is alive, and both sides do nothing when it is not, so the two pointer
      -- lists stay in step.
      if h : OwnGraph.node.alive s ⟨r⟩ then
        let rs := OwnGraph.node.pushFirstEdge s ⟨r⟩ ⟨r⟩ ⟨r2⟩ h
        s := rs.store
        let (e, u') := modelPush u ur ur ur2
        u := u'
        raws := raws.push rs.ptr.raw
        uraws := uraws.push e.raw
    | 10 =>
      -- Two head insertions in one pass, `(src, dst) = (r, r2)` and then `(r2, r)`, against the
      -- model's single insertion run twice. The first new edge is the second's `next`.
      if h : OwnGraph.node.alive s ⟨r⟩ then
        let rs := OwnGraph.node.push2FirstEdge s ⟨r⟩ ⟨r⟩ ⟨r2⟩ ⟨r2⟩ ⟨r⟩ h
        s := rs.store
        let (e1, u1) := modelPush u ur ur ur2
        let (e2, u2) := modelPush u1 ur ur2 ur
        u := u2
        raws := raws.push (OwnGraph.edge.next s rs.ptr).raw |>.push rs.ptr.raw
        uraws := uraws.push e1.raw |>.push e2.raw
        pushes2 := pushes2 + 1
    | 9 =>
      if (rnd / (2 ^ 16 : Nat).toUInt64).toNat % 2 == 0 then
        s := (OwnGraph.node.free? s ⟨r⟩).getD s; u := u.free (⟨ur⟩ : OwnGraph.NodePtr)
      else
        s := (OwnGraph.edge.free? s ⟨r⟩).getD s; u := u.free (⟨ur⟩ : OwnGraph.EdgePtr)
    | _ =>
      ts := ts.push (obsGen s r); tm := tm.push (obsMap u ur)
  -- At the end, read every object ever allocated, on both sides.
  for i in [:raws.size] do
    ts := ts.push (obsGen s raws[i]!)
    tm := tm.push (obsMap u (uraws[i]?.getD 0))
  return (ts, tm, pushes2)

def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]?.bind (·.toNat?)).getD 20
  let steps := (args[1]?.bind (·.toNat?)).getD 3000
  let mut bad := 0
  let mut pushes2 := 0
  let mut noPush2 := 0
  for i in [:seeds] do
    let (a, b, n2) := run (nextRand (i.toUInt64 + 1)) steps
    pushes2 := pushes2 + n2
    if n2 == 0 then noPush2 := noPush2 + 1
    if a != b then
      bad := bad + 1
      IO.eprintln s!"seed {i}: mismatch"
  IO.println s!"done, {bad} mismatching seeds of {seeds}, {steps} steps each"
  IO.println s!"push2FirstEdge on a live node: {pushes2} times; seeds without one: {noPush2}"
  if pushes2 == 0 then
    IO.eprintln "the double push never ran on a live node: this run checked nothing about it"
    return 1
  return if bad == 0 then 0 else 1

end OwnGenDiff

def main (args : List String) : IO UInt32 := OwnGenDiff.main args

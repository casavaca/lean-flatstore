import Test.OwnGraph

/-!
# Differential test for the ownership operations

The same sequence of operations runs on `OwnMap OKind`, which is the byte implementation at run
time, and on `OwnModel OKind`, which runs as the model is written. Every observation must agree:
labels, own fields, liveness bits, owner bits, and reads through pointers that have been freed.

This is what checks the `implemented_by` link for the ownership operations, including `par`, the
array of back-pointers, which only `put`, `take`, `free` and `alloc` touch.
-/

namespace Example
open Bytestore Bytestore.Schema Bytestore.OwnSchema

def onextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- The ownership operations as a class, so that the test runs on the model too. -/
class OOps (S : Type) where
  empty : S
  alive : S → {k : OKind} → Ptr k → Bool
  get : S → {k : OKind} → Ptr k → (f : OField k) → OTy f
  set : S → {k : OKind} → Ptr k → (f : OField k) → OTy f → S
  owned : S → {k : OKind} → Ptr k → Bool
  child : S → {k : OKind} → Ptr k → (o : OOwn k) → PtrN (OTarget o)
  alloc : S → (k : OKind) → ((f : OField k) → OTy f) → Ptr k × S
  allocInto : S → {k : OKind} → Ptr k → (o : OOwn k) →
    ((f : OField (OTarget o)) → OTy f) → Ptr (OTarget o) × S
  put : S → {k : OKind} → Ptr k → (o : OOwn k) → Ptr (OTarget o) → S
  take : S → {k : OKind} → Ptr k → (o : OOwn k) → PtrN (OTarget o) × S
  free : S → {k : OKind} → Ptr k → S
  freeAt : S → {k : OKind} → Ptr k → (o : OOwn k) → S

instance : OOps (OwnMap OKind) where
  empty := OwnMap.empty
  alive s {_} p := s.alive p
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  owned s {_} p := s.owned p
  child s {_} p o := s.child p o
  alloc s k init := s.alloc k init
  allocInto s {_} n o init := s.allocInto n o init
  put s {_} n o c := s.put n o c
  take s {_} n o := s.take n o
  free s {_} p := s.free p
  freeAt s {_} n o := s.freeAt n o

instance : OOps (OwnModel OKind) where
  empty := OwnModel.empty
  alive s {_} p := s.alive p
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  owned s {_} p := s.owned p
  child s {_} p o := s.child p o
  alloc s k init := s.alloc k init
  allocInto s {_} n o init := s.allocInto n o init
  put s {_} n o c := s.put n o c
  take s {_} n o := s.take n o
  free s {_} p := s.free p
  freeAt s {_} n o := s.freeAt n o

/-- What one run observes. -/
structure OObs where
  labels : List UInt32 := []
  chains : List (List UInt32) := []
  owners : List Bool := []
  aliveBits : List Bool := []
  deadReads : List UInt32 := []
  deriving BEq, Repr

structure ORun (S : Type) where
  store : S
  nodes : Array ONode := #[]
  loose : Array OEdge := #[]
  freed : Array ONode := #[]
  obs : OObs := {}

variable {S : Type} [OOps S]

/-- The labels down a node's edge list, walked with the checked `child`, which both sides have. -/
def chainLabels (s : S) (a : ONode) : List UInt32 :=
  go (OOps.child s a ONodeO.firstEdge) 32 []
where
  go (q : PtrN OKind.edge) : Nat → List UInt32 → List UInt32
    | 0, acc => acc.reverse
    | n + 1, acc =>
      match q.toOption with
      | none => acc.reverse
      | some e =>
        let d : ONode := OOps.get s e OEdgeF.dst
        go (OOps.child s e OEdgeO.next) n (OOps.get s d ONodeF.label :: acc)

/-- One step. The record is destructured first, so the store is held by a local and not by the
record while it is written. -/
def ostep : ORun S → UInt64 → ORun S
  | ⟨s, nodes, loose, freed, obs⟩, rnd =>
    let pick (n : Nat) : Nat := if n == 0 then 0 else (rnd / 7).toNat % n
    match (rnd / 1024).toNat % 12 with
    | 0 | 1 =>
      -- A new node.
      let (p, s) := OOps.alloc s OKind.node fun | ONodeF.label => (rnd % 1000).toUInt32
      ⟨s, nodes.push p, loose, freed, obs⟩
    | 2 | 3 | 4 =>
      -- Push an edge on a node's list: move the old head onto the new edge.
      if nodes.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let b := nodes[(pick nodes.size + 1) % nodes.size]!
        let (old, s) := OOps.take s a ONodeO.firstEdge
        let (e, s) := OOps.allocInto s a ONodeO.firstEdge fun
          | OEdgeF.src => a
          | OEdgeF.dst => b
        match old.toOption with
        | some o => ⟨OOps.put s e OEdgeO.next o, nodes, loose, freed, obs⟩
        | none => ⟨s, nodes, loose, freed, obs⟩
    | 5 =>
      -- An edge with no owner, kept aside: `put` must accept it and `free` must take it.
      if nodes.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let (e, s) := OOps.alloc s OKind.edge fun
          | OEdgeF.src => a
          | OEdgeF.dst => a
        ⟨s, nodes, loose.push e, freed, obs⟩
    | 6 =>
      -- Put a loose edge on a node whose list is empty; `put` does nothing otherwise.
      if nodes.isEmpty || loose.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let i := pick loose.size
        let e := loose[i]!
        ⟨OOps.put s a ONodeO.firstEdge e, nodes, loose.eraseIdx! i, freed, obs⟩
    | 7 =>
      -- Write a label.
      if nodes.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        ⟨OOps.set s a ONodeF.label ((rnd % 500).toUInt32), nodes, loose, freed, obs⟩
    | 8 =>
      -- Read a label, a chain and an owner bit.
      if nodes.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        let q := OOps.child s a ONodeO.firstEdge
        let own := match q.toOption with
          | some e => OOps.owned s e
          | none => false
        ⟨s, nodes, loose, freed,
          { obs with labels := OOps.get s a ONodeF.label :: obs.labels,
                     chains := chainLabels s a :: obs.chains,
                     owners := own :: obs.owners }⟩
    | 9 =>
      -- Drop the first edge of a list through its owner, keeping the tail.
      if nodes.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let a := nodes[pick nodes.size]!
        match (OOps.child s a ONodeO.firstEdge).toOption with
        | none => ⟨s, nodes, loose, freed, obs⟩
        | some e =>
          let (tail, s) := OOps.take s e OEdgeO.next
          let s := OOps.freeAt s a ONodeO.firstEdge
          match tail.toOption with
          | some t => ⟨OOps.put s a ONodeO.firstEdge t, nodes, loose, freed, obs⟩
          | none => ⟨s, nodes, loose, freed, obs⟩
    | 10 =>
      -- Free a loose edge directly; an owned one would be refused.
      if loose.isEmpty then ⟨s, nodes, loose, freed, obs⟩
      else
        let i := pick loose.size
        ⟨OOps.free s loose[i]!, nodes, loose.eraseIdx! i, freed, obs⟩
    | _ =>
      -- Free a node, then read through every node freed so far.
      if nodes.size < 2 then ⟨s, nodes, loose, freed, obs⟩
      else
        let i := pick nodes.size
        let a := nodes[i]!
        let s := OOps.free s a
        let dead := freed.push a
        let sum := dead.foldl (fun acc q => OOps.get s q ONodeF.label + acc) 0
        let bits := dead.foldr (fun q acc => OOps.alive s q :: acc) obs.aliveBits
        ⟨s, nodes.eraseIdx! i, loose, dead,
          { obs with deadReads := sum :: obs.deadReads, aliveBits := bits }⟩

def orunSeq (s₀ : S) (n : Nat) : OObs :=
  go ⟨s₀, #[], #[], #[], {}⟩ 777 n
where
  go (r : ORun S) (rnd : UInt64) : Nat → OObs
    | 0 => r.obs
    | k + 1 => go (ostep r rnd) (onextRand rnd) k

def omain (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := orunSeq (OOps.empty : OwnMap OKind) n
  let om := orunSeq (OOps.empty : OwnModel OKind) n
  if ob == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.chains.length} chains, \
{ob.owners.length} owner bits, {ob.deadReads.length} dead reads, \
{ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"impl:  {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.omain args

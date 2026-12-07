import Test.Graph
import Test.Macro

/-!
# Benchmark

One workload, three ways:

* `slotmap`: the slot map, used the way a user writes it;
* `hashmap`: the same graph without this library, as `Std.HashMap Nat Record` plus an id counter,
  which is the baseline to beat;
* `model`: the slot map's model, which keeps the same words in hash maps of `Nat`.

The workload builds a ring of `n` nodes with two edges each, walks every node's edge list writing
as it goes, then reads every node and its neighbours.
-/

namespace Example
open FlatStore FlatStore.MemPrim

/-! ## The slot map, written directly -/

def buildSM (s₀ : MemMap Kind) (n : Nat) : Array Node × MemMap Kind := Id.run do
  let mut s := s₀
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := s'
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      let old := s.get a NodeF.firstEdge
      let (e, s') := s.alloc Kind.edge fun
        | EdgeF.src => a
        | EdgeF.dst => b
        | EdgeF.next => old
      s := s'.set a NodeF.firstEdge (.of e)
  return (ns, s)

def sumAllSM (s : MemMap Kind) (ns : Array Node) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (s.get p NodeF.label).toUInt64
    let mut q := s.get p NodeF.firstEdge
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        acc := acc + (s.get (s.get e EdgeF.dst) NodeF.label).toUInt64
        q := s.get e EdgeF.next
  return acc

def bumpAllSM (s₀ : MemMap Kind) (ns : Array Node) : MemMap Kind := Id.run do
  let mut s := s₀
  for p in ns do
    let mut q := s.get p NodeF.firstEdge
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let d := s.get e EdgeF.dst
        let v : UInt32 := s.get d NodeF.label
        s := s.set d NodeF.label (v + 1)
        q := s.get e EdgeF.next
  return s

def workloadSM (n : Nat) : UInt64 :=
  let (ns, s) := buildSM MemMap.empty n
  sumAllSM (bumpAllSM s ns) ns

/-! ## The same graph without the library

A node and an edge are records in a `Std.HashMap`, keyed by an id from a counter. This is what a
user writes today, and what the slot map has to beat.
-/

structure NodeR where
  label : UInt32
  firstEdge : Nat
  deriving Inhabited

structure EdgeR where
  src : Nat
  dst : Nat
  next : Nat
  deriving Inhabited

structure HGraph where
  nodes : Std.HashMap Nat NodeR := {}
  edges : Std.HashMap Nat EdgeR := {}
  nextId : Nat := 1

def buildHM (n : Nat) : Array Nat × HGraph := Id.run do
  let mut g : HGraph := {}
  let mut ns : Array Nat := Array.emptyWithCapacity n
  for i in [:n] do
    let ⟨nodes, edges, id⟩ := g
    g := ⟨nodes.insert id ⟨i.toUInt32, 0⟩, edges, id + 1⟩
    ns := ns.push id
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      let ⟨nodes, edges, id⟩ := g
      let old := (nodes.getD a default).firstEdge
      let edges := edges.insert id ⟨a, b, old⟩
      let nodes := nodes.modify a fun r => { r with firstEdge := id }
      g := ⟨nodes, edges, id + 1⟩
  return (ns, g)

def sumAllHM (g : HGraph) (ns : Array Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (g.nodes.getD p default).label.toUInt64
    let mut q := (g.nodes.getD p default).firstEdge
    for _ in [:8] do
      if q == 0 then break
      let e := g.edges.getD q default
      acc := acc + (g.nodes.getD e.dst default).label.toUInt64
      q := e.next
  return acc

def bumpAllHM (g₀ : HGraph) (ns : Array Nat) : HGraph := Id.run do
  let mut g := g₀
  for p in ns do
    let mut q := (g.nodes.getD p default).firstEdge
    for _ in [:8] do
      if q == 0 then break
      let ⟨nodes, edges, id⟩ := g
      let e := edges.getD q default
      let nodes := nodes.modify e.dst fun r => { r with label := r.label + 1 }
      g := ⟨nodes, edges, id⟩
      q := e.next
  return g

def workloadHM (n : Nat) : UInt64 :=
  let (ns, g) := buildHM n
  sumAllHM (bumpAllHM g ns) ns

/-! ## A hot workload

The ring workload walks three million objects, so it misses the cache whatever the layout. This
one allocates `n` nodes and then does `10 * n` label writes and reads over them, which fits in
cache for a small `n`: it is where a flat layout should win.
-/

@[inline] def mix (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def hotSM (n : Nat) : UInt64 := Id.run do
  let mut s : MemMap Kind := MemMap.empty
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := s'
    ns := ns.push p
  let mut r : UInt64 := 1
  let mut acc : UInt64 := 0
  for _ in [:10 * n] do
    r := mix r
    let p := ns[(r >>> 33).toNat % n]!
    let v : UInt32 := s.get p NodeF.label
    s := s.set p NodeF.label (v + 1)
    acc := acc + v.toUInt64
  return acc

/-- Free and allocate in batches: `n` nodes, then rounds that free a block of 64 nodes at a
pseudorandom position and allocate 64 new ones in their place, `4 * n` frees in all. -/
def churnSM (n : Nat) : UInt64 := Id.run do
  let mut s : MemMap Kind := MemMap.empty
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := s'
    ns := ns.push p
  let blocks := n / 64
  let mut r : UInt64 := 1
  let mut acc : UInt64 := 0
  for _ in [:4 * blocks] do
    r := mix r
    let base := (r >>> 33).toNat % blocks * 64
    for t in [:64] do
      let p := ns[base + t]!
      acc := acc + (s.get p NodeF.label).toUInt64
      s := s.free p
    for t in [:64] do
      let (q, s') := s.alloc Kind.node fun
        | NodeF.label => (base + t).toUInt32
        | NodeF.firstEdge => .nil
      s := s'
      ns := ns.set! (base + t) q
  return acc

def hotHM (n : Nat) : UInt64 := Id.run do
  let mut g : HGraph := {}
  let mut ns : Array Nat := Array.emptyWithCapacity n
  for i in [:n] do
    let ⟨nodes, edges, id⟩ := g
    g := ⟨nodes.insert id ⟨i.toUInt32, 0⟩, edges, id + 1⟩
    ns := ns.push id
  let mut r : UInt64 := 1
  let mut acc : UInt64 := 0
  for _ in [:10 * n] do
    r := mix r
    let p := ns[(r >>> 33).toNat % n]!
    let ⟨nodes, edges, id⟩ := g
    let v := (nodes.getD p default).label
    g := ⟨nodes.modify p fun rc => { rc with label := rc.label + 1 }, edges, id⟩
    acc := acc + v.toUInt64
  return acc

/-! ## The model -/

def workloadModel (n : Nat) : UInt64 :=
  let (ns, s) := buildG (Ops.empty : Model Kind) n
  sumAllG (bumpAllG s ns) ns


/-! ## The ring traversal written as a direct recursion

`sumAllSM` and `bumpAllSM` above walk an edge list by building the `List` of neighbours first.
These two walk it as a tail recursion instead, which is the shape `Test/OwnGraph.lean` uses for the
owning store. Comparing those two isolates what the liveness checks cost: the loops are then the
same and only the checks differ.
-/

def smSumEdges (s : MemMap Kind) (e : Edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d : Node := s.get e EdgeF.dst
    let acc := acc + (s.get d NodeF.label).toUInt64
    let q : Ptr? Kind.edge := s.get e EdgeF.next
    if q.raw = 0 then acc else smSumEdges s ⟨q.raw⟩ fuel acc

def smBumpEdges (s : MemMap Kind) (e : Edge) : Nat → MemMap Kind
  | 0 => s
  | fuel + 1 =>
    let d : Node := s.get e EdgeF.dst
    let q : Ptr? Kind.edge := s.get e EdgeF.next
    let v : UInt32 := s.get d NodeF.label
    let s := s.set d NodeF.label (v + 1)
    if q.raw = 0 then s else smBumpEdges s ⟨q.raw⟩ fuel

def sumDirect (s : MemMap Kind) (ns : Array Node) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (s.get p NodeF.label).toUInt64
    let q : Ptr? Kind.edge := s.get p NodeF.firstEdge
    if q.raw = 0 then pure () else acc := acc + smSumEdges s ⟨q.raw⟩ 8 0
  return acc

def bumpDirect (s₀ : MemMap Kind) (ns : Array Node) : MemMap Kind := Id.run do
  let mut s := s₀
  for p in ns do
    let q : Ptr? Kind.edge := s.get p NodeF.firstEdge
    if q.raw = 0 then pure () else s := smBumpEdges s ⟨q.raw⟩ 8
  return s

/-! ## The generated store

The same ring workload on the store `slot_schema` generates (`Test/Macro.lean`): one pair of byte
arrays per class as record fields, `get` and `set` per field at literal offsets, `alloc` per kind.
The loop shape is the one `direct` uses, so the two are comparable.
-/

open Macro in
/-- Push a new edge on `a`'s list: read the head, allocate the edge holding it, and write the new
head back. One liveness check covers the read and the write, with the allocation in between —
allocating an edge cannot change whether a node is alive, which is `alive_allocW_edge`. -/
@[inline] def genPushEdge (s : Graph.Store) (a b : Ptr Graph.Kind.node) : Graph.Store :=
  if h : Graph.node.alive s a then
    let old := Graph.node.firstEdgeU s a h
    let r := Graph.edge.new s a b old
    Graph.node.setFirstEdgeU r.2 a (.of r.1)
      (show Graph.node.alive (Graph.edge.new s a b old).2 a by
        unfold Graph.edge.new
        rw [Graph.node.alive_allocW_edge]
        exact h)
  else s

open Macro in
def buildGen (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store := Id.run do
  let mut s := Graph.Store.empty
  let mut ns : Array (Ptr Graph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := Graph.node.new s i.toUInt32 .nil
    s := s'
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      s := genPushEdge s ns[i]! b
  return (ns, s)

open Macro in
def genSumEdges (s : Graph.Store) (e : Ptr Graph.Kind.edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    -- One liveness check for the edge's two fields.
    let (d, q) := Graph.edge.get2 s e .dst .next
    let acc := acc + (Graph.node.label s d).toUInt64
    if q.raw = 0 then acc else genSumEdges s ⟨q.raw⟩ fuel acc

open Macro in
def sumGen (s : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    let (lbl, q) := Graph.node.get2 s p .label .firstEdge
    acc := acc + lbl.toUInt64
    if q.raw = 0 then pure () else acc := acc + genSumEdges s ⟨q.raw⟩ 8 0
  return acc

open Macro in
def genBumpEdges (s : Graph.Store) (e : Ptr Graph.Kind.edge) : Nat → Graph.Store
  | 0 => s
  | fuel + 1 =>
    -- One liveness check for the edge's two fields, and one for the node's read and write back.
    let (d, q) := Graph.edge.get2 s e .dst .next
    let s := Graph.node.modifyLabel s d (· + 1)
    if q.raw = 0 then s else genBumpEdges s ⟨q.raw⟩ fuel

open Macro in
def bumpGen (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    let q := Graph.node.firstEdge s p
    if q.raw = 0 then pure () else s := genBumpEdges s ⟨q.raw⟩ 8
  return s

/-! ## The generated owning store

The same ring, with the edge list owned: the walk down a node's edges reads one word per step and
checks nothing, because what an own field holds is alive by the invariant. The liveness proof is
carried along and moved across each write by the generated `alive_set_*` lemma.
-/

open Macro in
def buildOwnGen (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.empty
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := OwnGraph.node.new s i.toUInt32
    s := s'
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      -- Take the old head out of `a`, put the new edge in, and give the old head to the edge.
      let (old, s') := OwnGraph.node.takeFirstEdge s a
      let (e, s'') := OwnGraph.edge.new s' a b
      let s₃ := match old.toOption with
        | some o => OwnGraph.edge.putNext s'' e o
        | none => s''
      s := OwnGraph.node.putFirstEdge s₃ a e
  return (ns, s)

open Macro in
def ownGenSumEdges (s : OwnGraph.Store) (e : Ptr OwnGraph.Kind.edge)
    (h : OwnGraph.edge.alive s e) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d := OwnGraph.edge.dstU s e h
    let q := OwnGraph.edge.nextU s e h
    let acc := acc + (OwnGraph.node.label s d).toUInt64
    if hq : q.raw = 0 then acc
    else ownGenSumEdges s ⟨q.raw⟩ (OwnGraph.edge.alive_next s e h hq) fuel acc

open Macro in
def sumOwnGen (s : OwnGraph.Store) (ns : Array (Ptr OwnGraph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (OwnGraph.node.label s p).toUInt64
    if h : OwnGraph.node.alive s p then
      let q := OwnGraph.node.firstEdgeU s p h
      if hq : q.raw = 0 then pure ()
      else acc := acc + ownGenSumEdges s ⟨q.raw⟩ (OwnGraph.node.alive_firstEdge s p h hq) 8 0
  return acc

open Macro in
def ownGenBumpEdges (s : OwnGraph.Store) (e : Ptr OwnGraph.Kind.edge)
    (h : OwnGraph.edge.alive s e) : Nat → OwnGraph.Store
  | 0 => s
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e h
    let q := OwnGraph.edge.nextU s e h
    -- One liveness check for the node's read and write back, as `genBumpEdges` has.
    if hq : q.raw = 0 then OwnGraph.node.modifyLabel s d (· + 1)
    else
      -- The next edge is alive, and stays alive across the write.
      let hq' := OwnGraph.edge.alive_next s e h hq
      have h' : OwnGraph.edge.alive (OwnGraph.node.modifyLabel s d (· + 1)) ⟨q.raw⟩ := by
        rw [OwnGraph.node.modifyLabel_eq, OwnGraph.edge.alive_set_node_label]; exact hq'
      ownGenBumpEdges (OwnGraph.node.modifyLabel s d (· + 1)) ⟨q.raw⟩ h' fuel

open Macro in
def bumpOwnGen (s₀ : OwnGraph.Store) (ns : Array (Ptr OwnGraph.Kind.node)) :
    OwnGraph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    if h : OwnGraph.node.alive s p then
      let q := OwnGraph.node.firstEdgeU s p h
      if hq : q.raw = 0 then pure ()
      else s := ownGenBumpEdges s ⟨q.raw⟩ (OwnGraph.node.alive_firstEdge s p h hq) 8
  return s

end Example

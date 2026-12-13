import Test.Graph
import FlatStore.StoreOpt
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

/-- Push a new edge from `a` to `b` on the head of `a`'s edge list: read the head, allocate the
edge holding it, write the new head back. The two neighbours of a node are pushed by two calls to
this, so that the build loop names them instead of walking a list literal: a `[x, y]` the loop
iterates over is two cons cells allocated and freed per node, which is the benchmark harness
paying for something the workload does not ask for. -/
@[inline] def smPushEdge (s : MemMap Kind) (a b : Node) : MemMap Kind :=
  let old := s.get a NodeF.firstEdge
  let r := s.alloc Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  r.store.set a NodeF.firstEdge (.of r.ptr)

def buildSM (s₀ : MemMap Kind) (n : Nat) : Array Node × MemMap Kind := Id.run do
  let mut s := s₀
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let r := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    s := smPushEdge s a ns[(i + 1) % n]!
    s := smPushEdge s a ns[(i + n / 2) % n]!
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

/-- An empty graph with room for the `n` nodes and `2n` edges the ring will hold, so that neither
map rehashes while it is filled. `buildAI` reserves its `Array` the same way, and a map that grows
against an array that does not would be a measurement of the reservation rather than of the data
structure. The field defaults above stay unreserved: that is what the `hashmap-grow` probe and
`hotHM` use. -/
@[inline] def HGraph.withCapacity (n : Nat) : HGraph :=
  { nodes := Std.HashMap.emptyWithCapacity n, edges := Std.HashMap.emptyWithCapacity (2 * n) }

/-- Push a new edge from `a` to `b` on the head of `a`'s edge list. -/
@[inline] def HGraph.pushEdge (g : HGraph) (a b : Nat) : HGraph :=
  match g with
  | ⟨nodes, edges, id⟩ =>
    let old := (nodes.getD a default).firstEdge
    let edges := edges.insert id ⟨a, b, old⟩
    let nodes := nodes.modify a fun r => { r with firstEdge := id }
    ⟨nodes, edges, id + 1⟩

/-- The ring in a hash map, starting from whichever empty graph it is given: `buildHM` hands it a
reserved one and `buildHMGrow` an unreserved one, and that initial value is the only difference
between the `hashmap` variant and the `hashmap-grow` probe. -/
def buildHMFrom (g₀ : HGraph) (n : Nat) : Array Nat × HGraph := Id.run do
  let mut g : HGraph := g₀
  let mut ns : Array Nat := Array.emptyWithCapacity n
  for i in [:n] do
    let ⟨nodes, edges, id⟩ := g
    g := ⟨nodes.insert id ⟨i.toUInt32, 0⟩, edges, id + 1⟩
    ns := ns.push id
  for i in [:n] do
    let a := ns[i]!
    g := g.pushEdge a ns[(i + 1) % n]!
    g := g.pushEdge a ns[(i + n / 2) % n]!
  return (ns, g)

/-- Both maps reserved for what the ring will hold. -/
def buildHM (n : Nat) : Array Nat × HGraph := buildHMFrom (HGraph.withCapacity n) n

/-- Both maps starting at the default capacity and rehashing as they fill, which is what the
`hashmap-grow` probe prices. -/
def buildHMGrow (n : Nat) : Array Nat × HGraph := buildHMFrom {} n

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

/-! ## The same graph as records in an array, indexed by `Nat`

What a Lean user reaches for first, before any of this: the objects of a kind go in one `Array` and
a pointer is the `Nat` index of a record in it. There is no algebra, no free list, no `free`, and
nothing checks that an index is live — the program is simply written so that it never holds a stale
one. It is not an upper bound on the slot map; it is the alternative a user already has, and what
the generated store buys over it is the freeing, the liveness and the proofs, not the speed.

Index `0` of `edges` is a sentinel that stands for "no edge", so that `firstEdge` and `next` can be
plain `Nat`s the way `hashmap`'s are; node indices need no such hole, as nothing holds an absent
node. -/

structure ANode where
  label : UInt32
  /-- Index into `AGraph.edges`, `0` for none. -/
  firstEdge : Nat
  deriving Inhabited

structure AEdge where
  src : Nat
  dst : Nat
  /-- Index into `AGraph.edges`, `0` for none. -/
  next : Nat
  deriving Inhabited

structure AGraph where
  nodes : Array ANode
  edges : Array AEdge

/-- Push a new edge from `a` to `b` on the head of `a`'s edge list. The edge is appended, so its
index is the size the array had. -/
@[inline] def AGraph.pushEdge (g : AGraph) (a b : Nat) : AGraph :=
  match g with
  | ⟨nodes, edges⟩ =>
    let id := edges.size
    let old := (nodes.getD a default).firstEdge
    let edges := edges.push ⟨a, b, old⟩
    let nodes := nodes.modify a fun r => { r with firstEdge := id }
    ⟨nodes, edges⟩

def buildAI (n : Nat) : Array Nat × AGraph := Id.run do
  let mut nodes : Array ANode := Array.emptyWithCapacity n
  let mut ns : Array Nat := Array.emptyWithCapacity n
  for i in [:n] do
    ns := ns.push nodes.size
    nodes := nodes.push ⟨i.toUInt32, 0⟩
  let mut edges : Array AEdge := Array.emptyWithCapacity (2 * n + 1)
  edges := edges.push default  -- index 0 is the sentinel, so that `0` can mean "no edge"
  let mut g : AGraph := ⟨nodes, edges⟩
  for i in [:n] do
    let a := ns[i]!
    g := g.pushEdge a ns[(i + 1) % n]!
    g := g.pushEdge a ns[(i + n / 2) % n]!
  return (ns, g)

def sumAllAI (g : AGraph) (ns : Array Nat) : UInt64 := Id.run do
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

def bumpAllAI (g₀ : AGraph) (ns : Array Nat) : AGraph := Id.run do
  let mut g := g₀
  for p in ns do
    let mut q := (g.nodes.getD p default).firstEdge
    for _ in [:8] do
      if q == 0 then break
      let ⟨nodes, edges⟩ := g
      let e := edges.getD q default
      let nodes := nodes.modify e.dst fun r => { r with label := r.label + 1 }
      g := ⟨nodes, edges⟩
      q := e.next
  return g

def workloadAI (n : Nat) : UInt64 :=
  let (ns, g) := buildAI n
  sumAllAI (bumpAllAI g ns) ns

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
    let a := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := a.store
    ns := ns.push a.ptr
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
pseudorandom position and allocate 64 new ones in their place, `4 * n` frees in all.

⚠️ **Superseded by `Bench/Churn.lean`**, which is the workload that deletes. This one has no
opponent to be read against, frees 64 consecutive slots and allocates 64 straight back into them
so that nothing is fragmented and the reuse is in place, and never reads a stale handle. It is
kept as `churn-slotmap` for the generic API's free and reuse path, which the churn does not run. -/
def churnSM (n : Nat) : UInt64 := Id.run do
  let mut s : MemMap Kind := MemMap.empty
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let a := s.alloc Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := a.store
    ns := ns.push a.ptr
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
      let a := s.alloc Kind.node fun
        | NodeF.label => (base + t).toUInt32
        | NodeF.firstEdge => .nil
      s := a.store
      ns := ns.set! (base + t) a.ptr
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

`sumAllSM` and `bumpAllSM` above walk an edge list with a nested `for`.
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
    Graph.node.setFirstEdgeU r.store a (.of r.ptr)
      (show Graph.node.alive (Graph.edge.new s a b old).store a by
        unfold Graph.edge.new
        rw [Graph.node.alive_allocW_edge]
        exact h)
  else s

open Macro in
/-- Push two edges on `a`'s list, to `b` and then to `c`, with one head read and one head write:
`genPushEdge s a b` and then `genPushEdge · a c` would write the head after the first edge only to
read it back for the second. The list is `e2 → e1 → old`, as it is after the two calls. -/
@[inline] def genPushEdge2 (s : Graph.Store) (a b c : Ptr Graph.Kind.node) : Graph.Store :=
  if h : Graph.node.alive s a then
    let old := Graph.node.firstEdgeU s a h
    let r1 := Graph.edge.new s a b old
    let r2 := Graph.edge.new r1.store a c (.of r1.ptr)
    Graph.node.setFirstEdgeU r2.store a (.of r2.ptr)
      (show Graph.node.alive (Graph.edge.new r1.store a c (.of r1.ptr)).store a by
        unfold Graph.edge.new
        rw [Graph.node.alive_allocW_edge]
        show Graph.node.alive (Graph.edge.new s a b old).store a = true
        unfold Graph.edge.new
        rw [Graph.node.alive_allocW_edge]
        exact h)
  else s

open Macro in
/-- The intermediate head is read back by the second push. Move its write past the second
allocation, where the final head immediately overwrites it. -/
theorem genPushEdge2_eq (s : Graph.Store) (a b c : Ptr Graph.Kind.node) :
    genPushEdge2 s a b c = genPushEdge (genPushEdge s a b) a c := by
  by_cases h : Graph.node.alive s a
  · let r := Graph.edge.new s a b (Graph.node.firstEdge s a)
    have ha : Graph.node.alive r.store a := by
      unfold r Graph.edge.new
      rw [Graph.node.alive_allocW_edge]
      exact h
    have first : genPushEdge s a b = Graph.node.setFirstEdge r.store a (.of r.ptr) := by
      simp only [genPushEdge, dite_eq_left h, Graph.node.setFirstEdgeU_eq, Graph.node.firstEdgeU_eq]
      rfl
    rw [first]
    have ha' : Graph.node.alive (Graph.node.setFirstEdge r.store a (.of r.ptr)) a := by
      rw [Graph.node.alive_set_node_firstEdge]
      exact ha
    simp only [genPushEdge2, genPushEdge, dite_eq_left h, dite_eq_left ha',
      Graph.node.setFirstEdgeU_eq, Graph.node.firstEdgeU_eq, Graph.node.firstEdge_set_self _ _ _ ha]
    unfold Graph.edge.new Graph.node.setFirstEdge
    rw [MemMap.allocW_set _ _ _ _ ha]
    simp only [MemMap.set_set_self]
    rfl
  · simp only [genPushEdge2, genPushEdge, dite_eq_right h]

open Macro in
/-- `genPushEdge2_eq` read the way a rule is: two pushes on one node are one `genPushEdge2`. -/
theorem genPushEdge2_rule (s : Graph.Store) (a b c : Ptr Graph.Kind.node) :
    genPushEdge (genPushEdge s a b) a c = genPushEdge2 s a b c :=
  (genPushEdge2_eq s a b c).symm

-- A chain of pushes becomes a chain of fused pairs.
store_opt_rule genPushEdge2_rule

open Macro in
/-- The ring, starting from whichever empty store it is given: `buildGen` hands it one asked for
room for the `n` nodes and `2n` edges the ring holds and `buildGenGrow` hands it
`Graph.Store.empty`, and that initial value is the only difference between the store variants and
the `gen-proof-grow` probe. The shape is `buildHMFrom`'s, for the same reason. -/
@[store_opt] def buildGenFrom (s₀ : Graph.Store) (n : Nat) :
    Array (Ptr Graph.Kind.node) × Graph.Store := Id.run do
  -- The `n` nodes are independent allocations of one kind with nothing read in between, so they
  -- are one batch: the node table leaves the store once.
  let (ns, s₁) := Graph.node.newBatch s₀ n (fun i => i.toUInt32) (fun _ => .nil)
  let mut s := s₁
  for i in [:n] do
    let a := ns[i]!
    s := genPushEdge s a ns[(i + 1) % n]!
    s := genPushEdge s a ns[(i + n / 2) % n]!
  return (ns, s)

open Macro in
/-- `buildGenFrom` with the two edges of each node pushed by `genPushEdge2`. -/
def buildGenPairFrom (s₀ : Graph.Store) (n : Nat) :
    Array (Ptr Graph.Kind.node) × Graph.Store := Id.run do
  let (ns, s₁) := Graph.node.newBatch s₀ n (fun i => i.toUInt32) (fun _ => .nil)
  let mut s := s₁
  for i in [:n] do
    s := genPushEdge2 s ns[i]! ns[(i + 1) % n]! ns[(i + n / 2) % n]!
  return (ns, s)

open Macro in
def buildGenPair (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store :=
  buildGenPairFrom (Graph.Store.withCapacity (node := n) (edge := 2 * n)) n

open Macro in
/-- Both of the ring's size classes reserved for what it will hold: `n` nodes and `2n` edges, two
edges per node. `buildAI` and `buildHM` reserve their arrays and their maps the same way, so a
`build` column is a comparison of the structures and not of who asked for memory. -/
def buildGen (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store :=
  buildGenFrom (Graph.Store.withCapacity (node := n) (edge := 2 * n)) n

open Macro in
theorem buildGenPairFrom_eq (s : Graph.Store) (n : Nat) :
    buildGenPairFrom s n = buildGenFrom s n := by
  simp only [buildGenPairFrom, buildGenFrom, genPushEdge2_eq]

theorem buildGenPair_eq (n : Nat) : buildGenPair n = buildGen n :=
  buildGenPairFrom_eq _ n

open Macro in
/-- The store's memories starting empty and doubling as they fill, which is what the
`gen-proof-grow` probe prices. -/
def buildGenGrow (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store :=
  buildGenFrom Graph.Store.empty n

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

/-! ## The generated store, written the way the hash map and the array are

`sumGen` and `bumpGen` above walk an edge list by a tail recursion and read through `get2` and
`modifyLabel`. These two are the same phases written as `sumAllHM` and `sumAllAI` are: a nested
`for` with a mutable cursor, one getter per field read and `setLabel` for the write, which is the
API `docs/slotmap/README.md` teaches. `gen-for` is the row to hold against `hashmap` and
`arrayidx`, because the three then differ in the container and in nothing else. `sumGenFor2` and
`bumpGenFor2` keep the `for` and put `get2` and `modifyLabel` back, so the loop shape and the
accessors can be told apart.
-/

open Macro in
def sumGenFor (s : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (Graph.node.label s p).toUInt64
    let mut q := Graph.node.firstEdge s p
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        acc := acc + (Graph.node.label s (Graph.edge.dst s e)).toUInt64
        q := Graph.edge.next s e
  return acc

open Macro in
def bumpGenFor (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    let mut q := Graph.node.firstEdge s p
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let d := Graph.edge.dst s e
        let v := Graph.node.label s d
        s := Graph.node.setLabel s d (v + 1)
        q := Graph.edge.next s e
  return s

open Macro in
def sumGenFor2 (s : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    let (lbl, q₀) := Graph.node.get2 s p .label .firstEdge
    acc := acc + lbl.toUInt64
    let mut q := q₀
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let (d, nx) := Graph.edge.get2 s e .dst .next
        acc := acc + (Graph.node.label s d).toUInt64
        q := nx
  return acc

open Macro in
def bumpGenFor2 (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    let mut q := Graph.node.firstEdge s p
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let (d, nx) := Graph.edge.get2 s e .dst .next
        s := Graph.node.modifyLabel s d (· + 1)
        q := nx
  return s

/-! ## The generated store, walked by what `slot_schema` generates for a list

`next : Ptr? edge` makes an edge list, and the schema command generates `Graph.edge.walkNext`,
`walkNextM` and `foldNext` for it (`FlatStore/Schema/Walk.lean`). The cursor lives in the
library's loop and not in the `for`'s state, so the state is whatever the body mutates and nothing
else. `gen-iter` reads with `walkNext` and writes with `walkNextM` in `StateM`; `gen-fold` writes
with `foldNext`; `gen-itermod` is `gen-iter` with `modifyLabel` in the body.
-/

open Macro in
def sumGenIter (s : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (Graph.node.label s p).toUInt64
    for e in Graph.edge.walkNext s (Graph.node.firstEdge s p) 8 do
      acc := acc + (Graph.node.label s (Graph.edge.dst s e)).toUInt64
  return acc

open Macro in
def bumpGenIter (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store :=
  let act : StateM Graph.Store Unit := do
    for p in ns do
      let q := Graph.node.firstEdge (← get) p
      for e in Graph.edge.walkNextM q 8 do
        modify fun s =>
          let d := Graph.edge.dst s e
          Graph.node.setLabel s d (Graph.node.label s d + 1)
  (act.run s₀).2

open Macro in
def bumpGenIterMod (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store :=
  let act : StateM Graph.Store Unit := do
    for p in ns do
      let q := Graph.node.firstEdge (← get) p
      for e in Graph.edge.walkNextM q 8 do
        modify fun s => Graph.node.modifyLabel s (Graph.edge.dst s e) (· + 1)
  (act.run s₀).2

open Macro in
def bumpGenFold (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    s := Graph.edge.foldNext s (Graph.node.firstEdge s p) 8 fun s e _ =>
      let d := Graph.edge.dst s e
      Graph.node.setLabel s d (Graph.node.label s d + 1)
  return s

/-! ## The walks, with the proof they hand over put to use

`walkNext` and `foldNext` test that an edge is alive before they step and give the body that
proof. The variants above ignore it and read `dst` through the checked getter; these read it
with `dstU`, which is one liveness test fewer per edge. `gen-proof` writes with `label` and
`setLabel`, `gen-proofmod` with `modifyLabel`, one test fewer again.
-/

open Macro in
def sumGenProof (s : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (Graph.node.label s p).toUInt64
    for ⟨e, h⟩ in Graph.edge.walkNext s (Graph.node.firstEdge s p) 8 do
      acc := acc + (Graph.node.label s (Graph.edge.dstU s e h)).toUInt64
  return acc

open Macro in
def bumpGenProof (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    s := Graph.edge.foldNext s (Graph.node.firstEdge s p) 8 fun s e h =>
      let d := Graph.edge.dstU s e h
      Graph.node.setLabel s d (Graph.node.label s d + 1)
  return s

open Macro in
def bumpGenProofMod (s₀ : Graph.Store) (ns : Array (Ptr Graph.Kind.node)) : Graph.Store :=
  Id.run do
  let mut s := s₀
  for p in ns do
    s := Graph.edge.foldNext s (Graph.node.firstEdge s p) 8 fun s e h =>
      Graph.node.modifyLabel s (Graph.edge.dstU s e h) (· + 1)
  return s

/-! ## The generated owning store

The same ring, with the edge list owned: the walk down a node's edges reads one word per step and
checks nothing, because what an own field holds is alive by the invariant. The liveness proof is
carried along and moved across each write by the generated `alive_set_*` lemma.
-/

open Macro in
/-- Push an edge from `a` to `b` on the head of `a`'s edge list, in one pass: the generated
`pushFirstEdge`. The one liveness check is the caller's; nothing else is tested, and no proof is
written. -/
@[inline] def ownGenPush (s : OwnGraph.Store) (a b : Ptr OwnGraph.Kind.node)
    (h : OwnGraph.node.alive s a) : OwnGraph.Store :=
  (OwnGraph.node.pushFirstEdge s a a b h).store

open Macro in
/-- The same push written as the three steps it is: the old head comes out, the new edge is
allocated straight into the field, and the old head becomes the new edge's `next`. This is what
`pushFirstEdge` is proved equal to, and what the `*-gen3` variants measure, so that the two
writings are priced against each other. -/
@[inline] def ownGenPush3 (s : OwnGraph.Store) (a b : Ptr OwnGraph.Kind.node)
    (h : OwnGraph.node.alive s a) : OwnGraph.Store :=
  let t := OwnGraph.node.takeFirstEdge s a
  let r := OwnGraph.node.newIntoFirstEdge t.store a a b
  match hq : t.taken.toOption with
  | some o => OwnGraph.edge.putNext r.store r.ptr o
  | none => r.store

open Macro in
/-- `ownGenPush` with its liveness check folded in, so a node's two pushes are a plain chain
`ownGenPushD (ownGenPushD s a b) a c` for `store_opt` to match: `ownGenPush` takes the check as an
argument rather than making it, so the un-dited call has no named application for a rule to find. -/
@[inline] def ownGenPushD (s : OwnGraph.Store) (a b : Ptr OwnGraph.Kind.node) : OwnGraph.Store :=
  if h : OwnGraph.node.alive s a then ownGenPush s a b h else s

open Macro in
/-- `ownGenPushD` twice in one pass: `push2FirstEdge` under the one check. -/
@[inline] def ownGenPushD2 (s : OwnGraph.Store) (a b c : Ptr OwnGraph.Kind.node) : OwnGraph.Store :=
  if h : OwnGraph.node.alive s a then (OwnGraph.node.push2FirstEdge s a a b a c h).store else s

open Macro in
/-- Two `ownGenPushD`s on the same node are one `ownGenPushD2`: `pushFirstEdge` and
`push2FirstEdge` are `pushOwnCW`/`pushOwn2CW` by definition, so this is `pushOwnCW_twice_eq`
(`FlatStore/MemPrim/OwnPush2.lean`) once both sides are unfolded to it. -/
theorem ownGenPushD2_eq (s : OwnGraph.Store) (a b c : Ptr OwnGraph.Kind.node) :
    ownGenPushD2 s a b c = ownGenPushD (ownGenPushD s a b) a c := by
  unfold ownGenPushD2
  by_cases h : OwnGraph.node.alive s a
  · simp only [ownGenPushD, h, dite_true]
    have h' : OwnGraph.node.alive (ownGenPush s a b h) a := by
      unfold ownGenPush OwnGraph.node.pushFirstEdge
      own_tactic
    simp only [h', dite_true]
    unfold ownGenPush OwnGraph.node.pushFirstEdge OwnGraph.node.push2FirstEdge
    exact (OwnMap.pushOwnCW_twice_eq _ _ _ _ _ _ _ _ _ _ _ h h').symm
  · rw [dif_neg h]
    unfold ownGenPushD
    rw [dif_neg h, dif_neg h]

open Macro in
/-- `ownGenPushD2_eq` read as a rule: a chain of two pushes on the same node is one fused push. -/
theorem ownGenPushD2_rule (s : OwnGraph.Store) (a b c : Ptr OwnGraph.Kind.node) :
    ownGenPushD (ownGenPushD s a b) a c = ownGenPushD2 s a b c :=
  (ownGenPushD2_eq s a b c).symm

store_opt_rule ownGenPushD2_rule

open Macro in
/-- The owned ring from whichever empty store it is given, as `buildGenFrom`: `buildOwnGen`
reserves and `buildOwnGenGrow`, the `own-gen-grow` probe, does not. Written with `ownGenPushD`, a
plain chain of two calls, so `store_opt` fuses the pair into `ownGenPushD2`'s one pass. -/
@[store_opt] def buildOwnGenFrom (s₀ : OwnGraph.Store) (n : Nat) :
    Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := s₀
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    s := ownGenPushD s a ns[(i + 1) % n]!
    s := ownGenPushD s a ns[(i + n / 2) % n]!
  return (ns, s)

open Macro in
/-- Both classes reserved for the `n` nodes and `2n` edges the ring holds, as `buildGen`: the
back-pointer memory of each class is reserved with its table. -/
def buildOwnGen (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store :=
  buildOwnGenFrom (OwnGraph.Store.withCapacity (node := n) (edge := 2 * n)) n

open Macro in
/-- The hand-fused ring, as `buildOwnGen` is now that `store_opt` fuses it too: kept so the two can
be compared against each other directly. -/
def buildOwnGen2 (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.withCapacity (node := n) (edge := 2 * n)
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then
      s := (OwnGraph.node.push2FirstEdge s a a ns[(i + 1) % n]! a ns[(i + n / 2) % n]! h).store
  return (ns, s)

open Macro in
/-- The owning store's memories doubling as they fill, which is what `own-gen-grow` prices. -/
def buildOwnGenGrow (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store :=
  buildOwnGenFrom OwnGraph.Store.empty n

open Macro in
/-- `buildOwnGen` with the push written as its three steps. -/
def buildOwnGen3 (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.withCapacity (node := n) (edge := 2 * n)
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then s := ownGenPush3 s a ns[(i + 1) % n]! h
    if h : OwnGraph.node.alive s a then s := ownGenPush3 s a ns[(i + n / 2) % n]! h
  return (ns, s)

open Macro in
def ownGenSumEdges (s : OwnGraph.Store) (fuel : Nat) (acc : UInt64) (e : Ptr OwnGraph.Kind.edge)
    (h : OwnGraph.edge.alive s e := by own_tactic) : UInt64 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e
    let q := OwnGraph.edge.nextU s e
    let acc := acc + (OwnGraph.node.label s d).toUInt64
    if hq : q.raw = 0 then acc
    else ownGenSumEdges s fuel acc ⟨q.raw⟩

open Macro in
def sumOwnGen (s : OwnGraph.Store) (ns : Array (Ptr OwnGraph.Kind.node)) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (OwnGraph.node.label s p).toUInt64
    if h : OwnGraph.node.alive s p then
      let q := OwnGraph.node.firstEdgeU s p
      if hq : q.raw = 0 then pure ()
      else acc := acc + ownGenSumEdges s 8 0 ⟨q.raw⟩
  return acc

open Macro in
def ownGenBumpEdges (s : OwnGraph.Store) (fuel : Nat) (e : Ptr OwnGraph.Kind.edge)
    (h : OwnGraph.edge.alive s e := by own_tactic) : OwnGraph.Store :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e
    let q := OwnGraph.edge.nextU s e
    -- One liveness check for the node's read and write back, as `genBumpEdges` has. The next
    -- edge stays alive across the write, which `own_tactic` gets from `alive_set`.
    if hq : q.raw = 0 then OwnGraph.node.modifyLabel s d (· + 1)
    else ownGenBumpEdges (OwnGraph.node.modifyLabel s d (· + 1)) fuel ⟨q.raw⟩

open Macro in
def bumpOwnGen (s₀ : OwnGraph.Store) (ns : Array (Ptr OwnGraph.Kind.node)) :
    OwnGraph.Store := Id.run do
  let mut s := s₀
  for p in ns do
    if h : OwnGraph.node.alive s p then
      let q := OwnGraph.node.firstEdgeU s p
      if hq : q.raw = 0 then pure ()
      else s := ownGenBumpEdges s 8 ⟨q.raw⟩
  return s

/-! ## `arrayidx` with the loop shape the store's phases have

A phase-by-phase comparison only says something when the two loops have the same shape, and
`arrayidx`'s `bump` and `sum` above are nested `for`s where every store variant walks the edge
list by tail recursion. The difference is not cosmetic: a `for` carries its state through `forIn`,
a generic position, so the `UInt64` accumulator and the `Nat` cursor are boxed once per step —
heap traffic the workload never asked for, paid by the baseline and not by the store. These two
are the same two phases over the same records as tail recursions, so that `arrayidx2` prices what
a user writing records in an `Array` pays for the work itself. `build` is already the same shape
in both variants and is reused as it is. -/

def aiSumEdges (nodes : Array ANode) (edges : Array AEdge) (q : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let e := edges.getD q default
    let acc := acc + (nodes.getD e.dst default).label.toUInt64
    if e.next == 0 then acc else aiSumEdges nodes edges e.next fuel acc

def sumAI2 (g : AGraph) (ns : Array Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    let nd := g.nodes.getD p default
    acc := acc + nd.label.toUInt64
    if nd.firstEdge == 0 then pure ()
    else acc := acc + aiSumEdges g.nodes g.edges nd.firstEdge 8 0
  return acc

def aiBumpEdges (nodes : Array ANode) (edges : Array AEdge) (q : Nat) : Nat → Array ANode
  | 0 => nodes
  | fuel + 1 =>
    let e := edges.getD q default
    let nodes := nodes.modify e.dst fun r => { r with label := r.label + 1 }
    if e.next == 0 then nodes else aiBumpEdges nodes edges e.next fuel

def bumpAI2 (g₀ : AGraph) (ns : Array Nat) : AGraph := Id.run do
  let mut nodes := g₀.nodes
  let edges := g₀.edges
  for p in ns do
    let q := (nodes.getD p default).firstEdge
    if q == 0 then pure () else nodes := aiBumpEdges nodes edges q 8
  return ⟨nodes, edges⟩

/-! ## Ablations of `build`

Three rings that differ only in how many edges hang on a node: none, one, two. The two-edge one is
`buildGen` / `buildOwnGen` above. With one edge per node every push finds the own field empty, so
`take` hands nothing back and no old head is relinked; with none, only the allocation loop runs.
The differences price the allocation loop and the relink separately, in the owning store and in the
plain one. They are measured through the `b-*` variants of the driver, which run `build` and
nothing else.

Each asks its store for room for exactly what it builds — `n` nodes, and `n` or no edges — so a
difference between two of them is the edges and not the reservation.
-/

open Macro in
def buildGen0e (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store := Id.run do
  let mut s := Graph.Store.withCapacity (node := n)
  let mut ns : Array (Ptr Graph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := Graph.node.new s i.toUInt32 .nil
    s := r.store
    ns := ns.push r.ptr
  return (ns, s)

open Macro in
/-- `buildGen0e` with the node loop one batch: the table is taken out once. -/
def buildGen0eBatch (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store :=
  let r := Graph.node.newBatch (Graph.Store.withCapacity (node := n)) n
    (fun i => i.toUInt32) (fun _ => .nil)
  (r.1, r.2)

open Macro in
def buildOwnGen0e (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.withCapacity (node := n)
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  return (ns, s)

open Macro in
def buildGen1e (n : Nat) : Array (Ptr Graph.Kind.node) × Graph.Store := Id.run do
  let mut s := Graph.Store.withCapacity (node := n) (edge := n)
  let mut ns : Array (Ptr Graph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := Graph.node.new s i.toUInt32 .nil
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    s := genPushEdge s ns[i]! ns[(i + 1) % n]!
  return (ns, s)

open Macro in
def buildOwnGen1e (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.withCapacity (node := n) (edge := n)
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then s := ownGenPush s a ns[(i + 1) % n]! h
  return (ns, s)

open Macro in
/-- `buildOwnGen1e` with the push written as its three steps: every push finds the field empty, so
the difference against `buildOwnGen3` is the relink alone. -/
def buildOwnGen3_1e (n : Nat) : Array (Ptr OwnGraph.Kind.node) × OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.withCapacity (node := n) (edge := n)
  let mut ns : Array (Ptr OwnGraph.Kind.node) := Array.emptyWithCapacity n
  for i in [:n] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then s := ownGenPush3 s a ns[(i + 1) % n]! h
  return (ns, s)

end Example

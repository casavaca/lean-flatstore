import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# The graph schema, written with `slot_schema`

The same schema as `Test/Graph.lean`, declared rather than written out: the kinds, the field types,
the `Schema` instance with its proofs, and the typed accessors all come from the command. What the
hand-written version spells out in sixty lines is a block per kind and a line per field here.
-/

namespace Macro
open FlatStore FlatStore.Schema

slot_schema Graph where
  node where
    label : UInt32
    firstEdge : Ptr? edge
  edge where
    src : Ptr node
    dst : Ptr node
    next : Ptr? edge

/-! The same graph with the edge list **owned**: a node owns the head of its list and an edge owns
the next one, so walking the list needs no liveness check. An owned child is the kind's name with
a `?` after it, because an own field may be empty. -/

slot_schema OwnGraph where
  node where
    label : UInt32
    firstEdge : edge?
  edge where
    src : Ptr node
    dst : Ptr node
    next : edge?

/-- The widths the macro worked out: nodes take two words, edges three, and the two kinds land in
different size classes. -/
example : slotWidth Graph.Kind.node = 2 ∧ slotWidth Graph.Kind.edge = 3 := by decide

/-- A field's offset in the slot is the sum of the widths of the fields before it. -/
example : index (k := Graph.Kind.node) Graph.NodeField.firstEdge = 1 ∧
    index (k := Graph.Kind.edge) Graph.EdgeField.next = 2 := by decide

/-- What a user writes with it: the store, the typed `new`, the typed accessors. -/
def ring3Label : UInt32 :=
  let a := Graph.node.new Graph.Store.empty 1 .nil
  let b := Graph.node.new a.store 2 .nil
  let e := Graph.edge.new b.store a.ptr b.ptr .nil
  let s := Graph.node.setFirstEdge e.store a.ptr (.of e.ptr)
  Graph.node.label s (Graph.edge.dst s e.ptr)

example : ring3Label = 2 := by native_decide

/-! `next : Ptr? edge` holds a handle to its own kind, so the edges make a list and the command
generates three walks along it, named after the field: `walkNext` to read, `walkNextM` to write
with a `for` in a state monad, `foldNext` to write without one. Each stops at an empty field or
after the fuel it is given. `walkNext` and `foldNext` hand the body each edge with the proof that
it is alive, which is what the `U` accessors ask for, and stop at a dead edge. -/

/-- A node with three edges on its list, to the nodes labelled 10, 20 and 30. -/
def chain3 : Graph.NodePtr × Graph.Store :=
  let a := Graph.node.new Graph.Store.empty 1 .nil
  let x := Graph.node.new a.store 10 .nil
  let y := Graph.node.new x.store 20 .nil
  let z := Graph.node.new y.store 30 .nil
  let e1 := Graph.edge.new z.store a.ptr x.ptr .nil
  let e2 := Graph.edge.new e1.store a.ptr y.ptr (.of e1.ptr)
  let e3 := Graph.edge.new e2.store a.ptr z.ptr (.of e2.ptr)
  (a.ptr, Graph.node.setFirstEdge e3.store a.ptr (.of e3.ptr))

/-- Reading along the list: the labels at the far ends of `a`'s edges. The walk has tested that
`e` is alive, and `dstU` reads on that proof. -/
def sumDsts (s : Graph.Store) (a : Graph.NodePtr) (fuel : Nat) : UInt32 := Id.run do
  let mut acc := 0
  for ⟨e, h⟩ in Graph.edge.walkNext s (Graph.node.firstEdge s a) fuel do
    acc := acc + Graph.node.label s (Graph.edge.dstU s e h)
  return acc

/-- The same with the proof left alone: `e` is the pair, read as the handle where one is wanted. -/
def sumDsts' (s : Graph.Store) (a : Graph.NodePtr) (fuel : Nat) : UInt32 := Id.run do
  let mut acc := 0
  for e in Graph.edge.walkNext s (Graph.node.firstEdge s a) fuel do
    acc := acc + Graph.node.label s (Graph.edge.dst s e)
  return acc

example : sumDsts' chain3.2 chain3.1 8 = 60 := by native_decide

example : sumDsts chain3.2 chain3.1 8 = 60 := by native_decide
/-- The fuel bounds the walk: two edges in, the list is left. -/
example : sumDsts chain3.2 chain3.1 2 = 50 := by native_decide

/-- Writing along the list with a `for`: the store is the monad's state. -/
def bumpDstsM (a : Graph.NodePtr) : StateM Graph.Store Unit := do
  for e in Graph.edge.walkNextM (Graph.node.firstEdge (← get) a) 8 do
    modify fun s =>
      let d := Graph.edge.dst s e
      Graph.node.setLabel s d (Graph.node.label s d + 1)

/-- The same without a monad. -/
def bumpDsts (s : Graph.Store) (a : Graph.NodePtr) : Graph.Store :=
  Graph.edge.foldNext s (Graph.node.firstEdge s a) 8 fun s e h =>
    Graph.node.modifyLabel s (Graph.edge.dstU s e h) (· + 1)

example : sumDsts ((bumpDstsM chain3.1).run chain3.2).2 chain3.1 8 = 63 := by native_decide
example : sumDsts (bumpDsts chain3.2 chain3.1) chain3.1 8 = 63 := by native_decide

/-- A walk stops at a dead edge without visiting it: with the head of the list freed, nothing is
read and nothing is written. -/
def chain3HeadFreed : Graph.Store :=
  match (Graph.node.firstEdge chain3.2 chain3.1).toOption with
  | some e => Graph.edge.free chain3.2 e
  | none => chain3.2

example : sumDsts chain3HeadFreed chain3.1 8 = 0 := by native_decide
example : Graph.node.label (bumpDsts chain3HeadFreed chain3.1)
    (Graph.edge.dst chain3.2 ((Graph.node.firstEdge chain3.2 chain3.1).toOption.getD ⟨0⟩)) = 30 := by
  native_decide

/-- What a walk does at one object, with nothing about how it is run: the general law at this
store, whose `visit_eq` is what it asks for. -/
example (s : Graph.Store) (e : Graph.EdgePtr) (h : Graph.edge.alive s e) (h0 : e.raw ≠ 0)
    (fuel : Nat) (f : (s : Graph.Store) → (p : Graph.EdgePtr) → Graph.edge.alive s p → Graph.Store) :
    Graph.edge.foldNext s (.of e) (fuel + 1) f =
      Graph.edge.foldNext (f s e h) (Graph.edge.next s e) fuel f := by
  unfold Graph.edge.foldNext
  rw [foldWalk_succ (next := Graph.edge.next) fun s p live dead => MemPrim.MemMap.visit_eq ..]
  exact (ite_eq_right_iff.mpr fun e => absurd e h0).trans (dite_eq_left h)

/-- The laws come with the store: these two are generated, and they are the model's lemmas. -/
example (s : Graph.Store) (p : Graph.NodePtr) (v : UInt32) (h : Graph.node.alive s p) :
    Graph.node.label (Graph.node.setLabel s p v) p = v :=
  Graph.node.label_set_self s p v h

example (s : Graph.Store) (p : Graph.NodePtr) :
    Graph.node.alive (Graph.node.free s p) p = false :=
  Graph.node.free_dead s p

/-! The same thing in `StateM`, which is optional: the library has no monad in it, and the
functional writing above is the one the store is built for. A monad only threads the store for
you. -/

def ring3LabelM : StateM Graph.Store UInt32 := do
  let a ← modifyGet (Graph.node.new · 1 .nil |>.pair)   -- a node with label 1, no edges
  let b ← modifyGet (Graph.node.new · 2 .nil |>.pair)   -- a node with label 2
  let e ← modifyGet (Graph.edge.new · a b .nil |>.pair) -- an edge a → b
  modify (Graph.node.setFirstEdge · a (.of e))          -- hang it on a's edge list
  return Graph.node.label (← get) (Graph.edge.dst (← get) e)

/-- The two writings are the same program: `run'` of the monadic one *is* the functional one. -/
example : ring3LabelM.run' Graph.Store.empty = ring3Label := rfl

/-- And the generated theorems apply inside the monad, because what is under it is the same store
and the same functions: this is `label_set_self` with nothing in between. -/
example (s : Graph.Store) (p : Graph.NodePtr) (v : UInt32) (h : Graph.node.alive s p) :
    StateT.run' (m := Id)
      (do modify (Graph.node.setLabel · p v); return Graph.node.label (← get) p) s = v :=
  Graph.node.label_set_self s p v h

/-- A schema with an own field generates one store as well, called `Store` like the plain one and
with the same accessor names; what it adds is `put` and `take` on the own fields.

The `put` writes no proof of its four conditions: everything it needs follows from the two
allocations, and `own_tactic` moves those facts to the store the `put` is given. Each result is
bound whole and read through its names, which is what keeps the store a term the tactic can look
inside rather than an opaque local. -/
def ownRingLabel : UInt32 :=
  let ra := OwnGraph.node.new OwnGraph.Store.empty 1
  let rb := OwnGraph.node.new ra.store 2
  let re := OwnGraph.edge.new rb.store ra.ptr rb.ptr
  let s := OwnGraph.node.putFirstEdge re.store ra.ptr re.ptr
  OwnGraph.node.label s (OwnGraph.edge.dst s re.ptr)

/-- The same with `put!`, which tests the four conditions and panics if they do not hold: that is
what a pointer with no history behind it needs — and destructuring each result is what takes the
history away, so this writing and this form of `put` go together. -/
def ownRingLabel! : UInt32 :=
  let ⟨a, s⟩ := OwnGraph.node.new OwnGraph.Store.empty 1
  let ⟨b, s⟩ := OwnGraph.node.new s 2
  let ⟨e, s⟩ := OwnGraph.edge.new s a b
  let s := OwnGraph.node.putFirstEdge! s a e
  OwnGraph.node.label s (OwnGraph.edge.dst s e)

example : ownRingLabel! = 2 := by native_decide

/-- `put?` answers `none` when the field is not empty. -/
example :
    (let ra := OwnGraph.node.new OwnGraph.Store.empty 1
     let re := OwnGraph.edge.new ra.store ra.ptr ra.ptr
     let s := OwnGraph.node.putFirstEdge re.store ra.ptr re.ptr
     (OwnGraph.node.putFirstEdge? s ra.ptr re.ptr).isSome) = false := by native_decide

example : ownRingLabel = 2 := by native_decide

/-! The data fields of the two stores are the same to the name: each pair below is the plain
store's declaration and the owning store's, at the same type. -/

example (s : Graph.Store) (p : Graph.NodePtr) (e : Graph.EdgePtr) (v : UInt32)
    (h : Graph.node.alive s p) :
    Graph.Store × Graph.Store × (Graph.NodePtr × Ptr? Graph.Kind.edge) :=
  (Graph.node.setLabelU s p v h, Graph.node.modifyLabel s p (· + 1),
    Graph.edge.get2 s e .dst .next)

example (s : OwnGraph.Store) (p : OwnGraph.NodePtr) (e : OwnGraph.EdgePtr) (v : UInt32)
    (h : OwnGraph.node.alive s p) :
    OwnGraph.Store × OwnGraph.Store × (OwnGraph.NodePtr × OwnGraph.NodePtr) :=
  (OwnGraph.node.setLabelU s p v h, OwnGraph.node.modifyLabel s p (· + 1),
    OwnGraph.edge.get2 s e .dst .src)

example (s : Graph.Store) (p : Graph.NodePtr) (v : UInt32) (h : Graph.node.alive s p) :
    Graph.node.setLabelU s p v h = Graph.node.setLabel s p v :=
  Graph.node.setLabelU_eq s p v h

example (s : OwnGraph.Store) (p : OwnGraph.NodePtr) (v : UInt32) (h : OwnGraph.node.alive s p) :
    OwnGraph.node.setLabelU s p v h = OwnGraph.node.setLabel s p v :=
  OwnGraph.node.setLabelU_eq s p v h

example (s : Graph.Store) (p : Graph.NodePtr) (g : UInt32 → UInt32) :
    Graph.node.modifyLabel s p g = Graph.node.setLabel s p (g (Graph.node.label s p)) :=
  Graph.node.modifyLabel_eq s p g

example (s : OwnGraph.Store) (p : OwnGraph.NodePtr) (g : UInt32 → UInt32) :
    OwnGraph.node.modifyLabel s p g = OwnGraph.node.setLabel s p (g (OwnGraph.node.label s p)) :=
  OwnGraph.node.modifyLabel_eq s p g

/-- The one law that reads differently: in an owning store `free` leaves an owned object alone,
so being dead afterwards is a law about an object nothing owns. -/
example (s : OwnGraph.Store) (p : OwnGraph.NodePtr) (h : OwnGraph.node.owned s p = false) :
    OwnGraph.node.alive (OwnGraph.node.free s p h) p = false :=
  OwnGraph.node.free_dead s p h

/-! ## The ownership operations on a generated schema

`design.md`'s ownership examples, which are the hand-written `Test/OwnGraph.lean` ones written
against the names `slot_schema` generates. -/

/-- A new edge at the head of `a`'s list, with the old head moved under it: the `take`, the
allocation into the field and the `put`, and no condition written down. -/
def addEdge (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  let t := OwnGraph.node.takeFirstEdge s a               -- the old head: ownership moves out
  let r := OwnGraph.node.newIntoFirstEdge t.store a a b  -- the new head, owned by `a`
  match h : t.taken.toOption with
  | some o => OwnGraph.edge.putNext r.store r.ptr o      -- the old head is the new edge's now
  | none => r.store

/-- The same, in one operation: `pushFirstEdge`, which the command generates because the kind the
field holds has an own field that holds its own kind. The old head is not asked for and the field
is not asked to be empty. -/
def addEdge1 (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  (OwnGraph.node.pushFirstEdge s a a b).store

/-! ### The one pass is the three steps

The theorem is `pushOwnW_eq`, and it holds of every schema; below it is read at this one, and then
the two writings are run against each other on a ring of three nodes, field by field. -/

example (s : OwnGraph.Store) (a : OwnGraph.NodePtr) (ha : OwnGraph.node.alive s a)
    (wr : FlatStore.Mem → Nat → FlatStore.Mem)
    (hw : FlatStore.MemPrim.WritesFields OwnGraph.Kind.edge wr) :
    s.pushOwnW a OwnGraph.NodeOwn.firstEdge OwnGraph.EdgeOwn.next rfl wr hw ha =
      s.pushRefW a OwnGraph.NodeOwn.firstEdge OwnGraph.EdgeOwn.next rfl wr hw ha :=
  FlatStore.MemPrim.OwnMap.pushOwnW_eq s a OwnGraph.NodeOwn.firstEdge OwnGraph.EdgeOwn.next rfl
    wr hw ha

/-- A ring of three nodes with two edges hung on each, built both ways. -/
def ringBothWays (push : (s : OwnGraph.Store) → (a b : OwnGraph.NodePtr) →
    OwnGraph.node.alive s a → OwnGraph.Store) : OwnGraph.Store := Id.run do
  let mut s := OwnGraph.Store.empty
  let mut ns : Array OwnGraph.NodePtr := #[]
  for i in [:3] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:3] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then s := push s a ns[(i + 1) % 3]! h
    if h : OwnGraph.node.alive s a then s := push s a ns[(i + 2) % 3]! h
  return s

/-- Every word a user can read, off both rings: liveness, ownership, the labels, and the two edges
of each list with their `src`, `dst` and `next`. -/
def ringWords (s : OwnGraph.Store) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for i in [:3] do
    let p : OwnGraph.NodePtr := ⟨(i + 1) * 2 ^ 19 + 1⟩
    acc := acc.push (if OwnGraph.node.alive s p then 1 else 0)
    acc := acc.push (if OwnGraph.node.owned s p then 1 else 0)
    acc := acc.push (OwnGraph.node.label s p).toNat
    acc := acc.push (OwnGraph.node.firstEdge s p).raw
  for j in [:6] do
    let e : OwnGraph.EdgePtr := ⟨(j + 1) * 2 ^ 19 + 1⟩
    acc := acc.push (if OwnGraph.edge.alive s e then 1 else 0)
    acc := acc.push (if OwnGraph.edge.owned s e then 1 else 0)
    acc := acc.push (OwnGraph.edge.src s e).raw
    acc := acc.push (OwnGraph.edge.dst s e).raw
    acc := acc.push (OwnGraph.edge.next s e).raw
  return acc

/-- The one pass and the three steps leave the same ring, word for word. -/
example : ringWords (ringBothWays (fun s a b h => (OwnGraph.node.pushFirstEdge s a a b h).store))
    = ringWords (ringBothWays (fun s a b h =>
        let t := OwnGraph.node.takeFirstEdge s a h
        let r := OwnGraph.node.newIntoFirstEdge t.store a a b
        match hq : t.taken.toOption with
        | some o => OwnGraph.edge.putNext r.store r.ptr o
        | none => r.store)) := by
  native_decide

/-- And it is not a ring of zeros: the first node's list holds two edges, the second of which is
the one pushed last. -/
example :
    (let s := ringBothWays (fun s a b h => (OwnGraph.node.pushFirstEdge s a a b h).store)
     let a : OwnGraph.NodePtr := ⟨2 ^ 19 + 1⟩
     let e : OwnGraph.EdgePtr := ⟨(OwnGraph.node.firstEdge s a).raw⟩
     ((OwnGraph.node.label s (OwnGraph.edge.dst s e)).toNat,
       (OwnGraph.node.label s (OwnGraph.edge.dst s ⟨(OwnGraph.edge.next s e).raw⟩)).toNat))
      = (2, 1) := by
  native_decide

/-- Walking an owned edge list: `dstU` and `nextU` read without a check, `label` through a weak
pointer reads with one. -/
def sumEdges (s : OwnGraph.Store) (fuel : Nat) (acc : UInt64) (e : OwnGraph.EdgePtr)
    (he : OwnGraph.edge.alive s e := by own_tactic) : UInt64 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e                       -- no check
    let acc := acc + (OwnGraph.node.label s d).toUInt64   -- checked: `dst` is a weak pointer
    let q := OwnGraph.edge.nextU s e                      -- no check
    if h : q.raw = 0 then acc else sumEdges s fuel acc ⟨q.raw⟩

/-- The same walk with a write in it: `own_tactic` carries the next edge's liveness across the
write with `alive_set`. -/
def bumpEdges (s : OwnGraph.Store) (fuel : Nat) (e : OwnGraph.EdgePtr) (v : UInt32)
    (he : OwnGraph.edge.alive s e := by own_tactic) : OwnGraph.Store :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    let d := OwnGraph.edge.dstU s e
    let q := OwnGraph.edge.nextU s e
    let s' := OwnGraph.node.setLabel s d v
    if h : q.raw = 0 then s' else bumpEdges s' fuel ⟨q.raw⟩ v

/-- `addEdge` hangs the new edge on `a` and leaves its `next` empty, there being no old head. -/
example :
    (let ra := OwnGraph.node.new OwnGraph.Store.empty 1
     let rb := OwnGraph.node.new ra.store 2
     let s := addEdge rb.store ra.ptr rb.ptr
     let e : OwnGraph.EdgePtr := ⟨(OwnGraph.node.firstEdge s ra.ptr).raw⟩
     (OwnGraph.node.label s (OwnGraph.edge.dst s e), (OwnGraph.edge.next s e).raw)) = (2, 0) := by
  native_decide

/-- The walk reads the label at the far end of the one-edge list. -/
example :
    (let ra := OwnGraph.node.new OwnGraph.Store.empty 1
     let rb := OwnGraph.node.new ra.store 2
     let r := OwnGraph.node.newIntoFirstEdge rb.store ra.ptr ra.ptr rb.ptr
     sumEdges r.store 4 0 r.ptr) = 2 := by native_decide

/-- And the walk that writes reaches the same node. -/
example :
    (let ra := OwnGraph.node.new OwnGraph.Store.empty 1
     let rb := OwnGraph.node.new ra.store 2
     let r := OwnGraph.node.newIntoFirstEdge rb.store ra.ptr ra.ptr rb.ptr
     let s := bumpEdges r.store 4 r.ptr 7
     OwnGraph.node.label s rb.ptr) = 7 := by native_decide

/-! ## A store asked for room

`Graph.Store.withCapacity (node := n) (edge := m)` is a store with no objects whose memories are
allocated for that many objects already, so the allocations that fill it do not reallocate and
copy. One argument per kind, defaulting to `0`, and the room is per size class: the command adds
up the counts of the kinds that share a class.

The store **is** `Graph.Store.empty`, which is the generated `withCapacity_eq_empty`, in `simp` and
in `own_facts`. So the numbers are a hint about allocation and say nothing about content: going
past one costs a reallocation and nothing else, and every law and every condition reads the store
as `empty`. The examples below are that equation, and then the run time agreeing with it — a
`native_decide` runs the compiled store, where the capacity is real.
-/

example (n : Nat) : Graph.Store.withCapacity (node := n) (edge := 2 * n) = Graph.Store.empty := by
  simp

example : Graph.Store.withCapacity = Graph.Store.empty := by simp

example (n : Nat) : OwnGraph.Store.withCapacity (edge := n) = OwnGraph.Store.empty := by simp

/-- Four nodes, an edge on each, a label written, a node freed and its slot taken again: every
word a user can read off the plain store afterwards, including the handle the reuse handed back. -/
def plainWords (s₀ : Graph.Store) : Array Nat := Id.run do
  let mut s := s₀
  let mut ns : Array Graph.NodePtr := #[]
  for i in [:4] do
    let r := Graph.node.new s (i.toUInt32 + 1) .nil
    s := r.store
    ns := ns.push r.ptr
  for i in [:4] do
    let a := ns[i]!
    let r := Graph.edge.new s a ns[(i + 1) % 4]! .nil
    s := Graph.node.setFirstEdge r.store a (.of r.ptr)
  s := Graph.node.free s ns[1]!
  let r := Graph.node.new s 99 .nil
  s := r.store
  let mut acc : Array Nat := #[r.ptr.raw]
  for i in [:4] do
    let p := ns[i]!
    acc := acc.push (if Graph.node.alive s p then 1 else 0)
    acc := acc.push (Graph.node.label s p).toNat
    acc := acc.push (Graph.node.firstEdge s p).raw
  for j in [:4] do
    let e : Graph.EdgePtr := ⟨(j + 1) * 2 ^ 19 + 1⟩
    acc := acc.push (if Graph.edge.alive s e then 1 else 0)
    acc := acc.push (Graph.edge.src s e).raw
    acc := acc.push (Graph.edge.dst s e).raw
    acc := acc.push (Graph.edge.next s e).raw
  return acc

/-- Asked for exactly what it holds. -/
example : plainWords (Graph.Store.withCapacity (node := 4) (edge := 4))
    = plainWords Graph.Store.empty := by native_decide

/-- Asked for less than it holds, so the memories grow past the room: the same words. -/
example : plainWords (Graph.Store.withCapacity (node := 1))
    = plainWords Graph.Store.empty := by native_decide

/-- Asked for far more than it holds: the same words again. -/
example : plainWords (Graph.Store.withCapacity (node := 1000) (edge := 1000))
    = plainWords Graph.Store.empty := by native_decide

/-- The ring of three with its edges owned, from whichever store it is given. -/
def ringFrom (s₀ : OwnGraph.Store) : OwnGraph.Store := Id.run do
  let mut s := s₀
  let mut ns : Array OwnGraph.NodePtr := #[]
  for i in [:3] do
    let r := OwnGraph.node.new s i.toUInt32
    s := r.store
    ns := ns.push r.ptr
  for i in [:3] do
    let a := ns[i]!
    if h : OwnGraph.node.alive s a then
      s := (OwnGraph.node.pushFirstEdge s a a ns[(i + 1) % 3]! h).store
    if h : OwnGraph.node.alive s a then
      s := (OwnGraph.node.pushFirstEdge s a a ns[(i + 2) % 3]! h).store
  return s

/-- The owning store too, where the room covers the back-pointer memory as well: the ring is the
same word for word, liveness, ownership and back-pointers included. -/
example : ringWords (ringFrom (OwnGraph.Store.withCapacity (node := 3) (edge := 6)))
    = ringWords (ringFrom OwnGraph.Store.empty) := by native_decide

example : ringWords (ringFrom (OwnGraph.Store.withCapacity (node := 1)))
    = ringWords (ringFrom OwnGraph.Store.empty) := by native_decide

/-- And `own_tactic` reads a store asked for room as `empty`: the condition of `labelU` here is
liveness in the store with the room, and what the context holds is liveness in `empty`. -/
example (p : OwnGraph.NodePtr) (h : OwnGraph.node.alive OwnGraph.Store.empty p = true) : UInt32 :=
  OwnGraph.node.labelU (OwnGraph.Store.withCapacity (node := 3)) p

end Macro

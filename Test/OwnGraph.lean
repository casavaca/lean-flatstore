import FlatStore
import Test.OwnModel

/-!
# The same graph, with the edge list owned

This is the graph of `Test/Graph.lean` written against `OwnMap`: a node owns the head of its edge
list, and each edge owns the next edge. `src` and `dst` stay weak — a node is not owned by the
edges that point at it — so reading a neighbour's label is checked, as it is for any weak pointer.

Walking the edge list is not checked: the edges come out of own fields, and the invariant says an
own field of a live object holds a live object. Nor is anything here proved by hand: `put` and
`take` take their conditions as proofs, and `own_tactic` finds each of them in what the code
before it established.
-/

namespace Example
open FlatStore FlatStore.Schema FlatStore.OwnSchema FlatStore.MemPrim

inductive OKind | node | edge
  deriving DecidableEq, Repr

/-- The data fields: the own fields are listed separately. -/
inductive ONodeF | label
  deriving DecidableEq, Repr

inductive OEdgeF | src | dst
  deriving DecidableEq, Repr

/-- The own fields: a node owns the head of its edge list, an edge owns the next edge. -/
inductive ONodeO | firstEdge
  deriving DecidableEq, Repr

inductive OEdgeO | next
  deriving DecidableEq, Repr

abbrev ONode := Ptr OKind.node
abbrev OEdge := Ptr OKind.edge

abbrev OField : OKind → Type
  | .node => ONodeF
  | .edge => OEdgeF

abbrev OTy : {k : OKind} → OField k → Type
  | .node, .label => UInt32
  | .edge, .src => ONode
  | .edge, .dst => ONode

abbrev OOwn : OKind → Type
  | .node => ONodeO
  | .edge => OEdgeO

abbrev OTarget : {k : OKind} → OOwn k → OKind
  | .node, .firstEdge => OKind.edge
  | .edge, .next => OKind.edge

abbrev oIndex : {k : OKind} → OField k → Nat
  | .node, .label => 0
  | .edge, .src => 0
  | .edge, .dst => 1

abbrev oOIndex : {k : OKind} → OOwn k → Nat
  | .node, .firstEdge => 1
  | .edge, .next => 2

instance : OwnSchema OKind where
  Field := OField
  Ty := OTy
  kindIdx | .node => 0 | .edge => 1
  kindIdx_lt k := by cases k <;> decide
  kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
  cls | .node => 1 | .edge => 2
  slotWidth | .node => 2 | .edge => 3
  slotWidth_lt k := by cases k <;> decide
  slotWidth_cls {k k'} h := by cases k <;> cases k' <;> simp_all <;> decide
  index := oIndex
  index_fit {k} f := by cases k <;> cases f <;> decide
  index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [oIndex]
  index_disj {k f g} h := by
    cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
  fields | .node => [.label] | .edge => [.src, .dst]
  mem_fields {k} f := by cases k <;> cases f <;> simp
  codec {k} f := match k, f with
    | .node, .label => inferInstance
    | .edge, .src => inferInstance
    | .edge, .dst => inferInstance
  Own := OOwn
  target := OTarget
  oindex := oOIndex
  oindex_lt {k} o := by cases k <;> cases o <;> decide
  oindex_inj {k o o'} h := by cases k <;> cases o <;> cases o' <;> simp_all [oOIndex]
  oindex_ne {k} f o := by cases k <;> cases f <;> cases o <;> decide
  owns | .node => [.firstEdge] | .edge => [.next]
  mem_owns {k} o := by cases k <;> cases o <;> simp

/-! ## What a user writes -/

@[own_facts, inline] def oLabel (u : OwnMap OKind) (p : ONode) : UInt32 := u.get p ONodeF.label

/-- The accessors a user writes go into the `own_facts` set, so that `own_tactic` sees the store
operation under them. -/
@[own_facts, inline] def oSetLabel (u : OwnMap OKind) (p : ONode) (v : UInt32) : OwnMap OKind :=
  u.set p ONodeF.label v

@[inline] def oAddNode (u : OwnMap OKind) (label : UInt32) : Alloced ONode (OwnMap OKind) :=
  u.alloc OKind.node fun | ONodeF.label => label

/-- Push an edge from `a` to `b` on the head of `a`'s edge list.

The old head is owned by `a`, so it is taken out first and put into the new edge: ownership moves,
it is never shared. No condition of the `put` is written down — `a` is alive by the caller's
proof, the new edge is alive and unowned because it was just allocated, its `next` is empty for
the same reason, and the old head is alive and unowned because `take` is what took its owner
away. -/
def oAddEdge (u : OwnMap OKind) (a b : ONode) (ha : u.alive a) : OwnMap OKind :=
  let t := u.take a ONodeO.firstEdge
  let r := t.store.allocInto a ONodeO.firstEdge fun
    | OEdgeF.src => a
    | OEdgeF.dst => b
  match h : t.taken.toOption with
  | some o => r.store.put r.ptr OEdgeO.next o
  | none => r.store

/-- The same, with the `take`'s result taken apart rather than read through its names.

`match h : … with` leaves the equation `h` behind, which says where `u1` came from, and
`own_unpack` puts that history back before the laws run — so this writing costs no proof either.
A `let ⟨old, u1⟩ := …` leaves no equation, and then the conditions have to be passed or tested. -/
def oAddEdgeDestructured (u : OwnMap OKind) (a b : ONode) (ha : u.alive a) : OwnMap OKind :=
  match h : u.take a ONodeO.firstEdge with
  | ⟨old, u1⟩ =>
    let r := u1.allocInto a ONodeO.firstEdge fun
      | OEdgeF.src => a
      | OEdgeF.dst => b
    match h2 : old.toOption with
    | some o => r.store.put r.ptr OEdgeO.next o
    | none => r.store

/-- Sum the labels of the nodes an edge list points at. The walk down the own chain is not
checked; reading `dst`'s label is, because `dst` is a weak pointer.

The liveness proof is the last argument, so that the recursive call writes nothing: `own_tactic`
proves the next edge alive from `alive_childA`, which is the invariant. -/
def oSumEdges (u : OwnMap OKind) (fuel : Nat) (acc : UInt64) (e : OEdge)
    (he : u.alive e := by own_tactic) : UInt64 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let d := u.getA e OEdgeF.dst
    let acc := acc + (oLabel u d).toUInt64
    let q := u.childA e OEdgeO.next
    if h : q.raw = 0 then acc
    else oSumEdges u fuel acc ⟨q.raw⟩

/-- Add one to the label of every node an edge of the list points at. Each write makes a new
store, and the proof moves to it by `alive_set` rather than by hand. -/
def oBumpEdges (u : OwnMap OKind) (fuel : Nat) (e : OEdge)
    (he : u.alive e := by own_tactic) : OwnMap OKind :=
  match fuel with
  | 0 => u
  | fuel + 1 =>
    let d := u.getA e OEdgeF.dst
    let q := u.childA e OEdgeO.next
    -- The written value is bound once: reading it again after the write would keep `u` alive
    -- across it, and the write would copy the store.
    let v := oLabel u d + 1
    let u' := oSetLabel u d v
    if h : q.raw = 0 then u'
    else oBumpEdges u' fuel ⟨q.raw⟩

/-! ## The workload -/

def buildOwn (n : Nat) : Array ONode × OwnMap OKind := Id.run do
  let mut u : OwnMap OKind := OwnMap.empty
  let mut ns : Array ONode := Array.emptyWithCapacity n
  for i in [:n] do
    let r := oAddNode u i.toUInt32
    u := r.store
    ns := ns.push r.ptr
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      if h : u.alive a then u := oAddEdge u a b h
  return (ns, u)

def sumOwn (u : OwnMap OKind) (ns : Array ONode) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (oLabel u p).toUInt64
    if h : u.alive p then
      let q := u.childA p ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else acc := acc + oSumEdges u 8 0 ⟨q.raw⟩
  return acc

def bumpOwn (u₀ : OwnMap OKind) (ns : Array ONode) : OwnMap OKind := Id.run do
  let mut u := u₀
  for p in ns do
    if h : u.alive p then
      let q := u.childA p ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else u := oBumpEdges u 8 ⟨q.raw⟩
  return u

/-! ## Deleting an object through its owner

This is the shape of a pass that removes an operation from a block's list and points a use
somewhere else. Nothing here mentions bytes, and the one place a condition is not proved is the
one the tactic cannot reach: see the comment at the `put?`.
-/

/-- Remove the first edge of `a`'s list, pointing the second edge's `src` at `b` instead.

`freeAt` takes the edge out of `a`'s own field and frees it; the rest of the list would go with
it, so it is moved onto `a` first. -/
def oDropFirstEdge (u : OwnMap OKind) (a b : ONode) : OwnMap OKind :=
  if h : u.alive a then
    let first := u.childA a ONodeO.firstEdge
    if hf : first.raw = 0 then u
    else
      let e : OEdge := ⟨first.raw⟩
      -- Move the tail off the edge that is about to go, then free that edge through its owner.
      let t := u.take e OEdgeO.next
      let u := t.store.freeAt a ONodeO.firstEdge
      -- The tail is alive here — it is not the edge that was freed, because that edge was owned
      -- by `a` and so could not also be held by its own `next` — but that argument is about the
      -- invariant and not about what the operations before it did, which is what `own_tactic`
      -- moves. So this `put` tests its conditions.
      let u := match t.taken.toOption with
        | some tl => (u.put? a ONodeO.firstEdge tl).getD u
        | none => u
      -- Rewire the weak use: the new first edge comes from `b` now.
      if h' : u.alive a then
        let q := u.childA a ONodeO.firstEdge
        if hq : q.raw = 0 then u
        else u.set (⟨q.raw⟩ : OEdge) OEdgeF.src b
      else u
  else u

end Example

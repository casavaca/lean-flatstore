import Bytestore
import Test.OwnModel

/-!
# The same graph, with the edge list owned

This is the graph of `Test/Graph.lean` written against `OwnMap`: a node owns the head of its edge
list, and each edge owns the next edge. `src` and `dst` stay weak — a node is not owned by the
edges that point at it — so reading a neighbour's label is checked, as it is for any weak pointer.

Walking the edge list is not checked: the edges come out of own fields, and the invariant says an
own field of a live object holds a live object.
-/

namespace Example
open Bytestore Bytestore.Schema Bytestore.OwnSchema Bytestore.MemPrim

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
  cls | .node => classOf 2 | .edge => classOf 3
  cls_lt k := by cases k <;> decide
  slotWidth | .node => classWidth (classOf 2) | .edge => classWidth (classOf 3)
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
  dflt {k} f := match k, f with
    | .node, .label => 0
    | .edge, .src => ⟨0⟩
    | .edge, .dst => ⟨0⟩
  Own := OOwn
  target := OTarget
  oindex := oOIndex
  oindex_lt {k} o := by cases k <;> cases o <;> decide
  oindex_inj {k o o'} h := by cases k <;> cases o <;> cases o' <;> simp_all [oOIndex]
  oindex_ne {k} f o := by cases k <;> cases f <;> cases o <;> decide
  owns | .node => [.firstEdge] | .edge => [.next]
  mem_owns {k} o := by cases k <;> cases o <;> simp

/-! ## What a user writes -/

@[inline] def oLabel (u : OwnMap OKind) (p : ONode) : UInt32 := u.get p ONodeF.label
@[inline] def oSetLabel (u : OwnMap OKind) (p : ONode) (v : UInt32) : OwnMap OKind :=
  u.set p ONodeF.label v

@[inline] def oAddNode (u : OwnMap OKind) (label : UInt32) : ONode × OwnMap OKind :=
  u.alloc OKind.node fun | ONodeF.label => label

/-- Push an edge from `a` to `b` on the head of `a`'s edge list.

The old head is owned by `a`, so it is taken out first and put into the new edge: ownership moves,
it is never shared. -/
def oAddEdge (u : OwnMap OKind) (a b : ONode) : OwnMap OKind :=
  let r := u.take a ONodeO.firstEdge
  let old := r.1
  let u := r.2
  let r := u.allocInto a ONodeO.firstEdge fun
    | OEdgeF.src => a
    | OEdgeF.dst => b
  let e := r.1
  let u := r.2
  match old.toOption with
  | some o => u.put e OEdgeO.next o
  | none => u

/-- Sum the labels of the nodes an edge list points at. The walk down the own chain is not
checked; reading `dst`'s label is, because `dst` is a weak pointer. -/
def oSumEdges (u : OwnMap OKind) (e : OwnMap.LivePtr u OKind.edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d := u.getL e OEdgeF.dst
    let acc := acc + (oLabel u d).toUInt64
    let q := u.childN e OEdgeO.next
    if h : q.raw = 0 then acc
    else oSumEdges u (u.live e OEdgeO.next h) fuel acc

/-- Add one to the label of every node an edge of the list points at. Each write makes a new
store, so the live pointer moves to it with `afterSet`, which is the identity at run time. -/
def oBumpEdges (u : OwnMap OKind) (e : OwnMap.LivePtr u OKind.edge) : Nat → OwnMap OKind
  | 0 => u
  | fuel + 1 =>
    let d := u.getL e OEdgeF.dst
    let q := u.childN e OEdgeO.next
    -- The written value is bound once: reading it again inside `afterSet`, whose value argument
    -- is erased, would keep `u` alive across the write, and the write would copy the store.
    let v := oLabel u d + 1
    let u' := oSetLabel u d v
    if h : q.raw = 0 then u'
    else
      -- `q` is still the own word of `e` in `u'`, so the walk continues unchecked.
      oBumpEdges u' ((u.live e OEdgeO.next h).afterSet d ONodeF.label v) fuel

/-! ## The workload -/

def buildOwn (n : Nat) : Array ONode × OwnMap OKind := Id.run do
  let mut u : OwnMap OKind := OwnMap.empty
  let mut ns : Array ONode := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, u') := oAddNode u i.toUInt32
    u := u'
    ns := ns.push p
  for i in [:n] do
    u := oAddEdge u ns[i]! ns[(i + 1) % n]!
    u := oAddEdge u ns[i]! ns[(i + n / 2) % n]!
  return (ns, u)

def sumOwn (u : OwnMap OKind) (ns : Array ONode) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (oLabel u p).toUInt64
    if h : u.alive p then
      let q := u.childN (OwnMap.LivePtr.of p h) ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else acc := acc + oSumEdges u (u.live (OwnMap.LivePtr.of p h) ONodeO.firstEdge hq) 8 0
  return acc

def bumpOwn (u₀ : OwnMap OKind) (ns : Array ONode) : OwnMap OKind := Id.run do
  let mut u := u₀
  for p in ns do
    if h : u.alive p then
      let q := u.childN (OwnMap.LivePtr.of p h) ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else u := oBumpEdges u (u.live (OwnMap.LivePtr.of p h) ONodeO.firstEdge hq) 8
  return u

/-! ## Deleting an object through its owner

This is the shape of a pass that removes an operation from a block's list and points a use
somewhere else. Nothing here mentions bytes, and the only proof the user writes is the one
`u.alive` check that turns a pointer into a `LivePtr`.
-/

/-- Remove the first edge of `a`'s list, pointing the second edge's `src` at `b` instead.

`freeAt` takes the edge out of `a`'s own field and frees it; the rest of the list would go with
it, so it is moved onto `a` first. -/
def oDropFirstEdge (u : OwnMap OKind) (a b : ONode) : OwnMap OKind :=
  if h : u.alive a then
    let first := u.childN (OwnMap.LivePtr.of a h) ONodeO.firstEdge
    if hf : first.raw = 0 then u
    else
      let e := u.live (OwnMap.LivePtr.of a h) ONodeO.firstEdge hf
      -- Move the tail off the edge that is about to go, then put it on the node.
      let r := u.take e.ptr OEdgeO.next
      let tail := r.1
      let u := r.2
      let u := u.freeAt a ONodeO.firstEdge
      let u := match tail.toOption with
        | some t => u.put a ONodeO.firstEdge t
        | none => u
      -- Rewire the weak use: the new first edge comes from `b` now.
      if h' : u.alive a then
        let q := u.childN (OwnMap.LivePtr.of a h') ONodeO.firstEdge
        if hq : q.raw = 0 then u
        else u.set (u.live (OwnMap.LivePtr.of a h') ONodeO.firstEdge hq).ptr OEdgeF.src b
      else u
  else u

end Example

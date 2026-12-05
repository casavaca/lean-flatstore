import Bytestore
import Test.Graph

/-!
# What the schema macro has to generate, written by hand

This is the template for `slot_schema`: the store type, its operations and its laws for the graph
schema of `Test/Graph.lean`, written out as the macro would emit them. It is here to be measured
and to be the thing the macro is checked against.

Measured against master on the ring workload (one variant per process, minimum of runs 2–6, core
13, total ms): this store runs it in **23.0 ms at n = 10⁵ and 240 ms at 10⁶**, against master's
best `SlotMap` path at 31.7 and 323, so the layout and the literal offsets together are 26% faster
than the store that has no size classes at all. The `alloc` phase alone goes from 24.7 ms to
15.1.

What it does differently from the generic `SlotMap`:

* the run-time store has **one pair of byte arrays per size class**, as record fields, so an
  access is a projection the compiler borrows rather than a read out of an `Array` — which is what
  costs the generic store 30% to 70% (see `DESIGN.md`);
* `get` and `set` are generated per field, so the offset is a literal and the codec is applied
  inline;
* `alloc` is generated per kind, so it writes the fields at literal offsets with no walk over the
  schema's field list and no codec dictionary.

The logic is unchanged: `Store` holds a sealed `Model Kind`, every operation is the model's, and
the laws are the model's lemmas. Only the run-time side is new, and it is linked the same way, by
`implemented_by` on a wrapper that `unsafeCast`s the store to the representation below.
-/

namespace Example
open Bytestore Bytestore.Schema

/-! ## The run-time representation

Class `0` is the two-word class (nodes), class `1` the three-word class (edges). The macro names
one pair of fields per class of the schema, and `tops` would be a record field per class too; two
classes is two pairs.
-/

structure Rep where
  nodeHdr : ByteArray
  nodeFld : ByteArray
  edgeHdr : ByteArray
  edgeFld : ByteArray
  nodeNext : UInt64
  nodeHead : UInt64
  edgeNext : UInt64
  edgeHead : UInt64
  deriving Inhabited

/-- Whether the slot word `r` is live in a class's header array. The macro emits this once. -/
@[inline] def aliveIn (hdr : ByteArray) (next : UInt64) (kd : Nat) (r : UInt64) : Bool :=
  Impl.slotU r < next && rdW hdr (Impl.slotU r) == mkHdrU kd (Impl.genU r)

/-! ## The store

In the logic it is a sealed `Model Kind`; at run time it is a `Rep`.
-/

structure Store where
  private mk ::
  private sealed : Sealed (Model Kind)

namespace Store

private noncomputable def toModel (s : Store) : Model Kind := s.sealed.val
private noncomputable def ofModel (m : Model Kind) : Store := ⟨Sealed.wrap m⟩

@[simp] private theorem toModel_ofModel (m : Model Kind) : (ofModel m).toModel = m := by
  simp [toModel, ofModel]

/-! ## Operations

Each one is the model's, with an `implemented_by` wrapper on `Rep`. The wrappers are `@[inline]`,
so at a call site the offsets are literals.
-/

unsafe def emptyImpl : Store :=
  unsafeCast (⟨.empty, .empty, .empty, .empty, 0, 0, 0, 0⟩ : Rep)

/-- A store with no objects. -/
@[implemented_by emptyImpl] def empty : Store := ofModel Model.empty

instance : Inhabited Store := ⟨empty⟩

/-! ### Nodes -/

@[inline] private unsafe def aliveNodeImpl (s : Store) (p : Node) : Bool :=
  let r : Rep := unsafeCast s
  Impl.fitsW p &&
    aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64

/-- Whether `p` points at a live node. -/
@[implemented_by aliveNodeImpl] def aliveNode (s : Store) (p : Node) : Bool :=
  Model.alive s.toModel p

@[inline] private unsafe def labelImpl (s : Store) (p : Node) : UInt32 :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64 then
    (rdW r.nodeFld (Impl.slotU p.raw.toUInt64 * 2)).toUInt32
  else 0

/-- The `label` field of `p`. -/
@[implemented_by labelImpl] def label (s : Store) (p : Node) : UInt32 :=
  Model.get s.toModel p NodeF.label

@[inline] private unsafe def setLabelImpl (s : Store) (p : Node) (v : UInt32) : Store :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64 then
    match r with
    | ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ =>
      unsafeCast (⟨nh, wrW nf (Impl.slotU p.raw.toUInt64 * 2) v.toUInt64, eh, ef, nn, nhd, en, ehd⟩
        : Rep)
  else s

/-- Write the `label` field of `p`. -/
@[implemented_by setLabelImpl] def setLabel (s : Store) (p : Node) (v : UInt32) : Store :=
  ofModel (Model.set s.toModel p NodeF.label v)

@[inline] private unsafe def firstEdgeImpl (s : Store) (p : Node) : PtrN Kind.edge :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64 then
    ⟨(rdW r.nodeFld (Impl.slotU p.raw.toUInt64 * 2 + 1)).toNat⟩
  else .nil

/-- The `firstEdge` field of `p`. -/
@[implemented_by firstEdgeImpl] def firstEdge (s : Store) (p : Node) : PtrN Kind.edge :=
  Model.get s.toModel p NodeF.firstEdge

@[inline] private unsafe def setFirstEdgeImpl (s : Store) (p : Node) (v : PtrN Kind.edge) :
    Store :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64 then
    match r with
    | ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ =>
      unsafeCast (⟨nh, wrW nf (Impl.slotU p.raw.toUInt64 * 2 + 1) (ptrWord v.raw), eh, ef, nn,
        nhd, en, ehd⟩ : Rep)
  else s

/-- Write the `firstEdge` field of `p`. -/
@[implemented_by setFirstEdgeImpl] def setFirstEdge (s : Store) (p : Node) (v : PtrN Kind.edge) :
    Store := ofModel (Model.set s.toModel p NodeF.firstEdge v)

/-- Take a slot of the node class: the free list first, then the next fresh slot. -/
@[inline] private unsafe def claimNode (r : Rep) : UInt64 × Rep :=
  match r with
  | ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ =>
    if nhd != 0 then
      let i := nhd - 1
      let h := rdW nh i
      let g := Impl.genHU h + 1
      (Impl.mkRawU i g, ⟨wrW nh i (mkHdrU 0 g), nf, eh, ef, nn, linkOfU h, en, ehd⟩)
    else if nn ≥ Impl.slotLimitU then abortOutOfMemory ()
    else
      let nh := growW nh (nn.toNat + 1)
      let nf := growW nf ((nn.toNat + 1) * 2)
      let g := Impl.genHU (rdW nh nn) + 1
      (Impl.mkRawU nn g, ⟨wrW nh nn (mkHdrU 0 g), nf, eh, ef, nn + 1, 0, en, ehd⟩)

@[inline] private unsafe def newNodeImpl (s : Store) (label : UInt32)
    (firstEdge : PtrN Kind.edge) : Node × Store :=
  match claimNode (unsafeCast s : Rep) with
  | (r, ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩) =>
    let i := Impl.slotU r * 2
    -- The two fields at literal offsets, encoded inline.
    let nf := wrW nf i label.toUInt64
    let nf := wrW nf (i + 1) (ptrWord firstEdge.raw)
    (⟨r.toNat⟩, unsafeCast (⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ : Rep))

/-- A new node. -/
@[implemented_by newNodeImpl] def newNode (s : Store) (label : UInt32)
    (firstEdge : PtrN Kind.edge) : Node × Store :=
  let pm := Model.alloc s.toModel Kind.node fun
    | NodeF.label => label
    | NodeF.firstEdge => firstEdge
  (pm.1, ofModel pm.2)

@[inline] private unsafe def freeNodeImpl (s : Store) (p : Node) : Store :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.nodeHdr r.nodeNext 0 p.raw.toUInt64 then
    let w := p.raw.toUInt64
    match r with
    | ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ =>
      if Impl.genU w < Impl.maxGenU then
        unsafeCast (⟨wrW nh (Impl.slotU w) (deadHdrU (Impl.genU w) + linkBitsU nhd), nf, eh, ef,
          nn, Impl.slotU w + 1, en, ehd⟩ : Rep)
      else
        unsafeCast (⟨wrW nh (Impl.slotU w) (deadHdrU (Impl.genU w)), nf, eh, ef, nn, nhd, en, ehd⟩
          : Rep)
  else s

/-- Free a node. -/
@[implemented_by freeNodeImpl] def freeNode (s : Store) (p : Node) : Store :=
  ofModel (Model.free s.toModel p)

/-! ### Edges -/

@[inline] private unsafe def aliveEdgeImpl (s : Store) (p : Edge) : Bool :=
  let r : Rep := unsafeCast s
  Impl.fitsW p && aliveIn r.edgeHdr r.edgeNext 1 p.raw.toUInt64

/-- Whether `p` points at a live edge. -/
@[implemented_by aliveEdgeImpl] def aliveEdge (s : Store) (p : Edge) : Bool :=
  Model.alive s.toModel p

@[inline] private unsafe def dstImpl (s : Store) (p : Edge) : Node :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.edgeHdr r.edgeNext 1 p.raw.toUInt64 then
    ⟨(rdW r.edgeFld (Impl.slotU p.raw.toUInt64 * 3 + 1)).toNat⟩
  else ⟨0⟩

/-- The `dst` field of `p`. -/
@[implemented_by dstImpl] def dst (s : Store) (p : Edge) : Node :=
  Model.get s.toModel p EdgeF.dst

@[inline] private unsafe def nextEdgeImpl (s : Store) (p : Edge) : PtrN Kind.edge :=
  let r : Rep := unsafeCast s
  if Impl.fitsW p && aliveIn r.edgeHdr r.edgeNext 1 p.raw.toUInt64 then
    ⟨(rdW r.edgeFld (Impl.slotU p.raw.toUInt64 * 3 + 2)).toNat⟩
  else .nil

/-- The `next` field of `p`. -/
@[implemented_by nextEdgeImpl] def nextEdge (s : Store) (p : Edge) : PtrN Kind.edge :=
  Model.get s.toModel p EdgeF.next

@[inline] private unsafe def claimEdge (r : Rep) : UInt64 × Rep :=
  match r with
  | ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ =>
    if ehd != 0 then
      let i := ehd - 1
      let h := rdW eh i
      let g := Impl.genHU h + 1
      (Impl.mkRawU i g, ⟨nh, nf, wrW eh i (mkHdrU 1 g), ef, nn, nhd, en, linkOfU h⟩)
    else if en ≥ Impl.slotLimitU then abortOutOfMemory ()
    else
      let eh := growW eh (en.toNat + 1)
      let ef := growW ef ((en.toNat + 1) * 3)
      let g := Impl.genHU (rdW eh en) + 1
      (Impl.mkRawU en g, ⟨nh, nf, wrW eh en (mkHdrU 1 g), ef, nn, nhd, en + 1, 0⟩)

@[inline] private unsafe def newEdgeImpl (s : Store) (src dst : Node) (next : PtrN Kind.edge) :
    Edge × Store :=
  match claimEdge (unsafeCast s : Rep) with
  | (r, ⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩) =>
    let i := Impl.slotU r * 3
    let ef := wrW ef i (ptrWord src.raw)
    let ef := wrW ef (i + 1) (ptrWord dst.raw)
    let ef := wrW ef (i + 2) (ptrWord next.raw)
    (⟨r.toNat⟩, unsafeCast (⟨nh, nf, eh, ef, nn, nhd, en, ehd⟩ : Rep))

/-- A new edge. -/
@[implemented_by newEdgeImpl] def newEdge (s : Store) (src dst : Node) (next : PtrN Kind.edge) :
    Edge × Store :=
  let pm := Model.alloc s.toModel Kind.edge fun
    | EdgeF.src => src
    | EdgeF.dst => dst
    | EdgeF.next => next
  (pm.1, ofModel pm.2)

/-! ## The laws

Each is the model's lemma; the proofs unfold the operation and drop the seal. The macro emits one
per field and per operation.
-/

set_option linter.unusedSimpArgs false

theorem label_setLabel_self (s : Store) (p : Node) (v : UInt32) (h : s.aliveNode p) :
    (s.setLabel p v).label p = v := by
  try simp only [label, setLabel, aliveNode, newNode, freeNode, toModel_ofModel]
  exact Model.get_set_self s.toModel p NodeF.label v h

theorem firstEdge_setLabel (s : Store) (p : Node) (v : UInt32) :
    (s.setLabel p v).firstEdge p = s.firstEdge p := by
  try simp only [firstEdge, setLabel, toModel_ofModel]
  refine Model.get_set_other s.toModel p p NodeF.label NodeF.firstEdge v ?_
  intro e
  simp only [loc, Prod.mk.injEq] at e
  exact absurd e.2.2 (by decide)

theorem label_dead (s : Store) (p : Node) (h : s.aliveNode p = false) : s.label p = 0 := by
  try simp only [label, aliveNode, toModel_ofModel]
  exact Model.get_dead s.toModel p NodeF.label h

theorem aliveNode_setLabel (s : Store) (p q : Node) (v : UInt32) :
    (s.setLabel p v).aliveNode q = s.aliveNode q := by
  try simp only [aliveNode, setLabel, toModel_ofModel]
  exact Model.alive_set s.toModel p NodeF.label v q

theorem newNode_alive (s : Store) (lbl : UInt32) (fe : PtrN Kind.edge) :
    (s.newNode lbl fe).2.aliveNode (s.newNode lbl fe).1 = true := by
  try simp only [aliveNode, newNode, toModel_ofModel]
  exact (Model.alloc_fresh s.toModel Kind.node _).1

theorem newNode_label (s : Store) (lbl : UInt32) (fe : PtrN Kind.edge) :
    (s.newNode lbl fe).2.label (s.newNode lbl fe).1 = lbl := by
  try simp only [label, newNode, toModel_ofModel]
  exact (Model.alloc_fresh s.toModel Kind.node _).2.2.1 NodeF.label

theorem freeNode_dead (s : Store) (p : Node) : (s.freeNode p).aliveNode p = false := by
  try simp only [aliveNode, freeNode, toModel_ofModel]
  exact (Model.free_dead s.toModel p).1

end Store

end Example

import Bytestore
import Test.Model

/-!
# A graph, written against the slot map

This is what a user writes: the kinds and fields, and code that uses the operations of
`MemMap`. Nothing here mentions bytes.

Nodes hold a label and the head of their edge list; edges hold their two endpoints and the next
edge of the source's list.

The code is generic over `Ops`, a class with the operations of `MemMap`, so that the
differential test can run the same code on the model. A user writes `MemMap Kind` directly.
-/

namespace Example
open Bytestore Bytestore.Schema Bytestore.MemPrim

inductive Kind | node | edge
  deriving DecidableEq, Repr

inductive NodeF | label | firstEdge
  deriving DecidableEq, Repr

inductive EdgeF | src | dst | next
  deriving DecidableEq, Repr

abbrev Node := Ptr Kind.node
abbrev Edge := Ptr Kind.edge

/-- The fields of each kind. An `abbrev` so that instance search sees through it. -/
abbrev KField : Kind → Type
  | .node => NodeF
  | .edge => EdgeF

/-- The type of each field. `PtrN` is a pointer that may be absent. -/
abbrev KTy : {k : Kind} → KField k → Type
  | .node, .label => UInt32
  | .node, .firstEdge => PtrN Kind.edge
  | .edge, .src => Node
  | .edge, .dst => Node
  | .edge, .next => PtrN Kind.edge

abbrev kIndex : {k : Kind} → KField k → Nat
  | .node, .label => 0
  | .node, .firstEdge => 1
  | .edge, .src => 0
  | .edge, .dst => 1
  | .edge, .next => 2

instance : Schema Kind where
  Field := KField
  Ty := KTy
  kindIdx | .node => 0 | .edge => 1
  kindIdx_lt k := by cases k <;> decide
  kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
  -- Literals, not `classOf 2`: a closed term like that is evaluated once at run time and cached
  -- in a `lean_obj_once` cell, and a width that arrives that way makes `slot * width` a generic
  -- multiply with an overflow check instead of a multiply by a constant. `slot_schema` emits the
  -- numbers the same way.
  cls | .node => 1 | .edge => 2
  cls_lt k := by cases k <;> decide
  slotWidth | .node => 2 | .edge => 3
  slotWidth_lt k := by cases k <;> decide
  slotWidth_cls {k k'} h := by cases k <;> cases k' <;> simp_all <;> decide
  index := kIndex
  index_fit {k} f := by cases k <;> cases f <;> decide
  index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [kIndex]
  index_disj {k f g} h := by
    cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
  fields | .node => [.label, .firstEdge] | .edge => [.src, .dst, .next]
  mem_fields {k} f := by cases k <;> cases f <;> simp
  codec {k} f := match k, f with
    | .node, .label => inferInstance
    | .node, .firstEdge => inferInstance
    | .edge, .src => inferInstance
    | .edge, .dst => inferInstance
    | .edge, .next => inferInstance
  dflt {k} f := match k, f with
    | .node, .label => 0
    | .node, .firstEdge => .nil
    | .edge, .src => ⟨0⟩
    | .edge, .dst => ⟨0⟩
    | .edge, .next => .nil

/-! ## The operations, as a class

`MemMap Kind` is the real thing; `Model Kind` is the same operations without the byte
implementation, which is what the differential test compares against.
-/

class Ops (S : Type) where
  empty : S
  get : S → {k : Kind} → Ptr k → (f : KField k) → KTy f
  set : S → {k : Kind} → Ptr k → (f : KField k) → KTy f → S
  alive : S → {k : Kind} → Ptr k → Bool
  alloc : S → (k : Kind) → ((f : KField k) → KTy f) → Ptr k × S
  free : S → {k : Kind} → Ptr k → S

instance : Ops (MemMap Kind) where
  empty := MemMap.empty
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  alive s {_} p := s.alive p
  alloc s k init := s.alloc k init
  free s {_} p := s.free p

instance : Ops (Model Kind) where
  empty := Model.empty
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  alive s {_} p := s.alive p
  alloc s k init := s.alloc k init
  free s {_} p := s.free p

variable {S : Type} [Ops S]

/-! Typed accessors, so that callers see `UInt32` and `PtrN` rather than `KTy f`. -/

@[inline] def label (s : S) (p : Node) : UInt32 := Ops.get s p NodeF.label
@[inline] def setLabel (s : S) (p : Node) (v : UInt32) : S := Ops.set s p NodeF.label v
@[inline] def firstEdge (s : S) (p : Node) : PtrN Kind.edge := Ops.get s p NodeF.firstEdge
@[inline] def dst (s : S) (e : Edge) : Node := Ops.get s e EdgeF.dst
@[inline] def nextEdge (s : S) (e : Edge) : PtrN Kind.edge := Ops.get s e EdgeF.next

@[inline] def addNode (s : S) (label : UInt32) : Node × S :=
  Ops.alloc s Kind.node fun
    | NodeF.label => label
    | NodeF.firstEdge => .nil

/-- Add an edge from `a` to `b`, pushing it on `a`'s edge list. -/
@[inline] def addEdge (s : S) (a b : Node) : Edge × S :=
  let old := firstEdge s a
  let (e, s) := Ops.alloc s Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, Ops.set s a NodeF.firstEdge (.of e))

/-- The targets of `a`'s edges, nearest first. `fuel` bounds the walk. -/
def neighbors (s : S) (a : Node) (fuel : Nat) : List Node :=
  go (firstEdge s a) fuel []
where
  go (q : PtrN Kind.edge) : Nat → List Node → List Node
    | 0, acc => acc.reverse
    | n + 1, acc =>
      match q.toOption with
      | none => acc.reverse
      | some e => go (nextEdge s e) n (dst s e :: acc)

/-- Add one to the label of every node an edge of `a` points at. Walks the edge list, so it both
reads and writes. -/
def bumpLabels (s : S) (a : Node) (fuel : Nat) : S :=
  go s (firstEdge s a) fuel
where
  go (s : S) (q : PtrN Kind.edge) : Nat → S
    | 0 => s
    | n + 1 =>
      match q.toOption with
      | none => s
      | some e =>
        let d := dst s e
        let s' := setLabel s d (label s d + 1)
        go s' (nextEdge s' e) n

/-! ## The workload, generic over `Ops`

The benchmark runs this on the model; it writes the same program against `MemMap` directly.
-/

/-- A ring of `n` nodes, each with an edge to the next and to the node `n/2` away. -/
def buildG (s₀ : S) (n : Nat) : Array Node × S := Id.run do
  let mut s := s₀
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := addNode s i.toUInt32
    s := s'
    ns := ns.push p
  for i in [:n] do
    let (_, s') := addEdge s ns[i]! ns[(i + 1) % n]!
    let (_, s'') := addEdge s' ns[i]! ns[(i + n / 2) % n]!
    s := s''
  return (ns, s)

def sumAllG (s : S) (ns : Array Node) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (label s p).toUInt64
    for q in neighbors s p 8 do
      acc := acc + (label s q).toUInt64
  return acc

def bumpAllG (s₀ : S) (ns : Array Node) : S := Id.run do
  let mut s := s₀
  for p in ns do
    s := bumpLabels s p 8
  return s

/-! ## A proof against the laws

Nothing below mentions an implementation: it uses only `alloc_fresh`, `get_set_self` and
`get_set_other`. The statement is about `MemMap Kind`, the type a user works with.
-/

theorem firstEdge_addEdge (s : MemMap Kind) (a b : Node) (ha : s.alive a) :
    (addEdge s a b).2.get a NodeF.firstEdge = PtrN.of (addEdge s a b).1 ∧
    (addEdge s a b).2.get (addEdge s a b).1 EdgeF.dst = b := by
  simp only [addEdge, Ops.alloc, Ops.set, firstEdge, Ops.get]
  obtain ⟨-, -, hinit, hframe⟩ := s.alloc_fresh Kind.edge
    (fun f => match f with
      | EdgeF.src => a
      | EdgeF.dst => b
      | EdgeF.next => s.get a NodeF.firstEdge)
  refine ⟨?_, ?_⟩
  · -- Writing `a`'s field and reading it back: `a` is still alive after the allocation.
    exact MemMap.get_set_self _ a NodeF.firstEdge _
      ((hframe (k' := Kind.node) a (Or.inl (by decide))).1.trans ha)
  · -- The new edge's `dst` is a different location from the one we wrote.
    rw [MemMap.get_set_other (k := Kind.node) (k' := Kind.edge) _ a _ NodeF.firstEdge EdgeF.dst _
      (by simp [loc])]
    exact hinit EdgeF.dst

end Example

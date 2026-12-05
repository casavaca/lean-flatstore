import Bytestore

/-!
# A graph, written against the store interface

This is what a user writes: the kinds and fields, and code that runs on any `Store`. Nothing here
mentions bytes or hash maps.

Nodes hold a label and the head of their edge list; edges hold their two endpoints and the next
edge of the source's list.
-/

namespace Example
open Bytestore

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
  width := 3
  index := kIndex
  index_lt {k} f := by cases k <;> cases f <;> decide
  index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [kIndex]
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

/-! ## Generic operations

`Store.get` and `Store.set` are written out: `get` and `set` alone would clash with the names from
`MonadState`.
-/

variable {S : Type} [Store S Kind]

/-! Typed accessors, so that callers see `UInt32` and `PtrN` rather than `Schema.Ty f`. -/

@[inline] def label (s : S) (p : Node) : UInt32 := Store.get s p NodeF.label
@[inline] def setLabel (s : S) (p : Node) (v : UInt32) : S := Store.set s p NodeF.label v
@[inline] def firstEdge (s : S) (p : Node) : PtrN Kind.edge := Store.get s p NodeF.firstEdge
@[inline] def dst (s : S) (e : Edge) : Node := Store.get s e EdgeF.dst
@[inline] def nextEdge (s : S) (e : Edge) : PtrN Kind.edge := Store.get s e EdgeF.next

@[inline] def addNode (s : S) (label : UInt32) : Node × S :=
  Store.alloc s Kind.node fun
    | NodeF.label => label
    | NodeF.firstEdge => .nil

/-- Add an edge from `a` to `b`, pushing it on `a`'s edge list. -/
@[inline] def addEdge (s : S) (a b : Node) : Edge × S :=
  let old := firstEdge s a
  let (e, s) := Store.alloc s Kind.edge fun
    | EdgeF.src => a
    | EdgeF.dst => b
    | EdgeF.next => old
  (e, Store.set s a NodeF.firstEdge (.of e))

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

/-! ## A proof against the laws

Nothing below mentions an implementation: it uses only `alloc_fresh`, `get_set_eq` and
`get_set_ne`.
-/

theorem firstEdge_addEdge (s : S) (a b : Node) (ha : Store.alive s a)
    (hc : Store.canAlloc s = true) :
    Store.get (addEdge s a b).2 a NodeF.firstEdge = PtrN.of (addEdge s a b).1 ∧
    Store.get (addEdge s a b).2 (addEdge s a b).1 EdgeF.dst = b := by
  simp only [addEdge]
  obtain ⟨-, -, hinit, hframe⟩ := Store.alloc_fresh s Kind.edge
    (fun f => match f with
      | EdgeF.src => a
      | EdgeF.dst => b
      | EdgeF.next => firstEdge s a) hc
  refine ⟨?_, ?_⟩
  · -- Writing `a`'s field and reading it back: `a` is still alive after the allocation.
    exact Store.get_set_eq _ a NodeF.firstEdge _
      (by rw [(hframe (k' := Kind.node) a NodeF.firstEdge (Or.inl (by decide))).1]; exact ha)
  · -- The new edge's `dst` is a different location from the one we wrote.
    rw [Store.get_set_ne (k := Kind.node) (k' := Kind.edge) _ a _ NodeF.firstEdge EdgeF.dst _
      (by simp [loc])]
    exact hinit EdgeF.dst

end Example

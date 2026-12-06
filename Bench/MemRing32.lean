import Test.Graph
import Bytestore.MemPrim.Spike32

/-!
# The ring workload on the thirty-two-field spike

Two things live here: the ring loops with a class that is **not** a literal, which is the generic
path, and three accessors with a class that **is** a literal, which is what the macro would emit.
-/

namespace Example
open Bytestore
open MemPrim (Store32)

/-! ## A literal class: what the macro would emit -/

/-- The class of `Kind.node` as a literal, as a macro would write it. -/
@[inline] def nodeCls : Nat := 0

/-- A label read with the class, the slot width and the field index all literal. -/
@[noinline] def litLabel (st : Store32 Kind) (p : Node) : UInt32 :=
  if Bytestore.MemPrim.aliveRaw (st.tab nodeCls) 0 p.raw then
    ((st.tab nodeCls).fld.read (Bytestore.MemPrim.slotBase 2 p.raw + 0)).toUInt32
  else 0

/-- The same read through the schema, so the two can be compared in the generated C. -/
@[noinline] def schemaLabel (st : Store32 Kind) (p : Node) : UInt32 :=
  st.get p NodeF.label

/-- The same literal read, but on the ordinary `Array`-of-tables store: this is what the macro
would emit if the generated accessors stayed on `Store`. -/
@[noinline] def litLabelArr (st : MemPrim.Store Kind) (p : Node) : UInt32 :=
  if Bytestore.MemPrim.aliveRaw (st.tab nodeCls) 0 p.raw then
    ((st.tab nodeCls).fld.read (Bytestore.MemPrim.slotBase 2 p.raw + 0)).toUInt32
  else 0

/-! ## A class that is not a literal: the generic path -/

def build32 (n : Nat) : Array Node × Store32 Kind := Id.run do
  let mut s : Store32 Kind := Store32.empty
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

def sumAll32 (s : Store32 Kind) (ns : Array Node) : UInt64 := Id.run do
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

def bumpAll32 (s₀ : Store32 Kind) (ns : Array Node) : Store32 Kind := Id.run do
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

/-! ## The same loops through `modifyTabU` -/

def build32U (n : Nat) : Array Node × Store32 Kind := Id.run do
  let mut s : Store32 Kind := Store32.empty
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := s.allocU Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := s'
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      let old := s.get a NodeF.firstEdge
      let (e, s') := s.allocU Kind.edge fun
        | EdgeF.src => a
        | EdgeF.dst => b
        | EdgeF.next => old
      s := s'.setU a NodeF.firstEdge (.of e)
  return (ns, s)

def bumpAll32U (s₀ : Store32 Kind) (ns : Array Node) : Store32 Kind := Id.run do
  let mut s := s₀
  for p in ns do
    let mut q := s.get p NodeF.firstEdge
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let d := s.get e EdgeF.dst
        let v : UInt32 := s.get d NodeF.label
        s := s.setU d NodeF.label (v + 1)
        q := s.get e EdgeF.next
  return s

/-! ## The same loops through `modifyTabS`, which takes the table out first -/

def bumpAll32S (s₀ : Store32 Kind) (ns : Array Node) : Store32 Kind := Id.run do
  let mut s := s₀
  for p in ns do
    let mut q := s.get p NodeF.firstEdge
    for _ in [:8] do
      match q.toOption with
      | none => break
      | some e =>
        let d := s.get e EdgeF.dst
        let v : UInt32 := s.get d NodeF.label
        s := s.setS d NodeF.label (v + 1)
        q := s.get e EdgeF.next
  return s

/-! ## The ring with both writes taking the table out first -/

def build32G (n : Nat) : Array Node × Store32 Kind := Id.run do
  let mut s : Store32 Kind := Store32.empty
  let mut ns : Array Node := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, s') := s.allocG Kind.node fun
      | NodeF.label => i.toUInt32
      | NodeF.firstEdge => .nil
    s := s'
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      let old := s.get a NodeF.firstEdge
      let (e, s') := s.allocG Kind.edge fun
        | EdgeF.src => a
        | EdgeF.dst => b
        | EdgeF.next => old
      s := s'.setS a NodeF.firstEdge (.of e)
  return (ns, s)

end Example

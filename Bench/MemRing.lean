import Bench.Workload
import Bytestore.MemPrim.Store

/-!
# The ring workload on the one-definition slot map

The same two loops as `slotmap` and `direct` in `Bench/Workload.lean`, written against
`MemPrim.Store Kind` instead of `SlotMap Kind`. Nothing else differs, so the pair of numbers says
what the `Nat` arithmetic and the `Nat`-returning reads of the memory primitives cost.
-/

namespace Example
open Bytestore
open MemPrim (Store)

def buildMem (s₀ : Store Kind) (n : Nat) : Array Node × Store Kind := Id.run do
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

def sumAllMem (s : Store Kind) (ns : Array Node) : UInt64 := Id.run do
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

def bumpAllMem (s₀ : Store Kind) (ns : Array Node) : Store Kind := Id.run do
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

/-! The tail-recursive walk, which is what `direct` times. -/

def memSumEdges (s : Store Kind) (e : Edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d : Node := s.get e EdgeF.dst
    let acc := acc + (s.get d NodeF.label).toUInt64
    let q : PtrN Kind.edge := s.get e EdgeF.next
    if q.raw = 0 then acc else memSumEdges s ⟨q.raw⟩ fuel acc

def memBumpEdges (s : Store Kind) (e : Edge) : Nat → Store Kind
  | 0 => s
  | fuel + 1 =>
    let d : Node := s.get e EdgeF.dst
    let q : PtrN Kind.edge := s.get e EdgeF.next
    let v : UInt32 := s.get d NodeF.label
    let s := s.set d NodeF.label (v + 1)
    if q.raw = 0 then s else memBumpEdges s ⟨q.raw⟩ fuel

def sumMemDirect (s : Store Kind) (ns : Array Node) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (s.get p NodeF.label).toUInt64
    let q : PtrN Kind.edge := s.get p NodeF.firstEdge
    if q.raw = 0 then pure () else acc := acc + memSumEdges s ⟨q.raw⟩ 8 0
  return acc

def bumpMemDirect (s₀ : Store Kind) (ns : Array Node) : Store Kind := Id.run do
  let mut s := s₀
  for p in ns do
    let q : PtrN Kind.edge := s.get p NodeF.firstEdge
    if q.raw = 0 then pure () else s := memBumpEdges s ⟨q.raw⟩ 8
  return s

end Example

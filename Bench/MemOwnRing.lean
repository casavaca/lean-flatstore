import Test.OwnGraph
import Bytestore.MemPrim.Own

/-!
# The owning ring workload on the one-definition store

The loops of `Test/OwnGraph.lean`, written against `MemPrim.OwnMap` instead of `OwnMap`: the same
walk down an own chain through live pointers, so that the pair of numbers says what the ownership
layer costs on `Mem`.
-/

namespace Example
open Bytestore

@[inline] def mLabel (u : MemPrim.OwnMap OKind) (p : ONode) : UInt32 := u.get p ONodeF.label
@[inline] def mSetLabel (u : MemPrim.OwnMap OKind) (p : ONode) (v : UInt32) : MemPrim.OwnMap OKind :=
  u.set p ONodeF.label v

@[inline] def mAddNode (u : MemPrim.OwnMap OKind) (label : UInt32) : ONode × MemPrim.OwnMap OKind :=
  u.alloc OKind.node fun | ONodeF.label => label

def mAddEdge (u : MemPrim.OwnMap OKind) (a b : ONode) : MemPrim.OwnMap OKind :=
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

def mSumEdges (u : MemPrim.OwnMap OKind) (e : MemPrim.OwnMap.LivePtr u OKind.edge) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | fuel + 1, acc =>
    let d := u.getL e OEdgeF.dst
    let acc := acc + (mLabel u d).toUInt64
    let q := u.childN e OEdgeO.next
    if h : q.raw = 0 then acc
    else mSumEdges u (u.live e OEdgeO.next h) fuel acc

def mBumpEdges (u : MemPrim.OwnMap OKind) (e : MemPrim.OwnMap.LivePtr u OKind.edge) : Nat → MemPrim.OwnMap OKind
  | 0 => u
  | fuel + 1 =>
    let d := u.getL e OEdgeF.dst
    let q := u.childN e OEdgeO.next
    let v := mLabel u d + 1
    let u' := mSetLabel u d v
    if h : q.raw = 0 then u'
    else mBumpEdges u' ((u.live e OEdgeO.next h).afterSet d ONodeF.label v) fuel

def buildMemOwn (n : Nat) : Array ONode × MemPrim.OwnMap OKind := Id.run do
  let mut u : MemPrim.OwnMap OKind := MemPrim.OwnMap.empty
  let mut ns : Array ONode := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, u') := mAddNode u i.toUInt32
    u := u'
    ns := ns.push p
  for i in [:n] do
    u := mAddEdge u ns[i]! ns[(i + 1) % n]!
    u := mAddEdge u ns[i]! ns[(i + n / 2) % n]!
  return (ns, u)

def sumMemOwn (u : MemPrim.OwnMap OKind) (ns : Array ONode) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + (mLabel u p).toUInt64
    if h : u.alive p then
      let q := u.childN (MemPrim.OwnMap.LivePtr.of p h) ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else acc := acc + mSumEdges u (u.live (MemPrim.OwnMap.LivePtr.of p h) ONodeO.firstEdge hq) 8 0
  return acc

def bumpMemOwn (u₀ : MemPrim.OwnMap OKind) (ns : Array ONode) : MemPrim.OwnMap OKind := Id.run do
  let mut u := u₀
  for p in ns do
    if h : u.alive p then
      let q := u.childN (MemPrim.OwnMap.LivePtr.of p h) ONodeO.firstEdge
      if hq : q.raw = 0 then pure ()
      else u := mBumpEdges u (u.live (MemPrim.OwnMap.LivePtr.of p h) ONodeO.firstEdge hq) 8
  return u

end Example

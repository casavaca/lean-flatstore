import FlatStore

/-!
# The workloads written by hand

The ring and hot workloads of `Bench.Workload`, written directly on two `Array Nat`s, the carrier
of `Mem`: the same slot layout and header words as the slot map, but no schema and no codec, so a
field access is an `Array.getD`/`Mem.put` and nothing else. Its `build` is a floor for the slot
map's: one `for` over a range, the shape the store's `build` has. Its `bump` and `sum` are not,
because they are nested `for`s whose state goes through `forIn` and boxes once per step, and the
store's walk the list by tail recursion — `handSum` takes 0.97·10⁹ instructions where `sumGen`
takes 0.44 over the very same slot layout. See `benchmarks.md`.
-/

namespace Example
open FlatStore FlatStore.MemPrim

/-- Nodes have 2 words (label, firstEdge), edges 3 (src, dst, next); `width` is 3. -/
structure Hand where
  hdr : Array Nat
  fld : Array Nat
  next : UInt64

@[inline] def Hand.off (r : UInt64) (j : UInt64) : UInt64 := (r >>> 20) * 3 + j

@[inline] def Hand.claim (h : Hand) (kd : UInt64) : UInt64 × Hand :=
  match h with
  | ⟨hdr, fld, next⟩ =>
    let g : UInt64 := ((hdr.getD next.toNat 0).toUInt64 >>> 32) + 1
    ((next <<< 20) ||| g,
      ⟨Mem.put hdr next.toNat (1 + 2 * kd + g * 2 ^ 32).toNat, fld, next + 1⟩)

@[inline] def Hand.rd (h : Hand) (r : UInt64) (j : UInt64) : UInt64 :=
  (h.fld.getD (Hand.off r j).toNat 0).toUInt64

@[inline] def Hand.wr (h : Hand) (r : UInt64) (j : UInt64) (w : UInt64) : Hand :=
  match h with
  | ⟨hdr, fld, next⟩ => ⟨hdr, Mem.put fld (Hand.off r j).toNat w.toNat, next⟩

/-- Push a new edge from `a` to `b` on the head of `a`'s edge list. The build loop names a node's
two neighbours and calls this twice, rather than iterating a `[x, y]` literal: that literal is two
cons cells allocated and freed per node, which the C version this is compared against does not
pay. -/
@[inline] def Hand.pushEdge (h : Hand) (a b : UInt64) : Hand :=
  let old := h.rd a 1
  let (e, h') := h.claim 1
  (((h'.wr e 0 a).wr e 1 b).wr e 2 old).wr a 1 e

def handBuild (n : Nat) : Array UInt64 × Hand := Id.run do
  let mut h : Hand := ⟨#[], #[], 0⟩
  let mut ns : Array UInt64 := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, h') := h.claim 0
    h := (h'.wr p 0 i.toUInt64).wr p 1 0
    ns := ns.push p
  for i in [:n] do
    let a := ns[i]!
    h := (h.pushEdge a ns[(i + 1) % n]!).pushEdge a ns[(i + n / 2) % n]!
  return (ns, h)

/-- Bump the labels along every node's edge list. -/
def handBump (h₀ : Hand) (ns : Array UInt64) : Hand := Id.run do
  let mut h := h₀
  for p in ns do
    let mut q := h.rd p 1
    for _ in [:8] do
      if q == 0 then break
      let d := h.rd q 1
      h := h.wr d 0 (h.rd d 0 + 1)
      q := h.rd q 2
  return h

def handSum (h : Hand) (ns : Array UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + h.rd p 0
    let mut q := h.rd p 1
    for _ in [:8] do
      if q == 0 then break
      acc := acc + h.rd (h.rd q 1) 0
      q := h.rd q 2
  return acc

def handWorkload (n : Nat) : UInt64 :=
  let (ns, h) := handBuild n
  handSum (handBump h ns) ns

/-- The hot workload: `n` slots, `10 * n` read-write pairs at pseudorandom slots. -/
def handHot (n : Nat) : UInt64 := Id.run do
  let mut h : Hand := ⟨#[], #[], 0⟩
  let mut ns : Array UInt64 := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, h') := h.claim 0
    h := (h'.wr p 0 i.toUInt64).wr p 1 0
    ns := ns.push p
  let mut r : UInt64 := 1
  let mut acc : UInt64 := 0
  for _ in [:10 * n] do
    r := r * 6364136223846793005 + 1442695040888963407
    let p := ns[(r >>> 33).toNat % n]!
    let v := h.rd p 0
    h := h.wr p 0 (v + 1)
    acc := acc + v
  return acc

/-- Array only: write and read one array in a loop, with no slots. -/
def wordsOnly (n : Nat) : UInt64 := Id.run do
  let mut b : Array Nat := #[]
  let mut acc : UInt64 := 0
  for i in [:n] do
    b := Mem.put b (i.toUInt64 % 64).toNat i
    acc := acc + (b.getD (i.toUInt64 % 64).toNat 0).toUInt64
  return acc

end Example

import Bytestore

/-!
# Where the time goes

`hand` is the benchmark's workload written by hand on two `ByteArray`s: the same slot layout, the
same header words, but no schema and no codec, so a field access is a `rdW`/`wrW` and nothing
else. It is the ceiling the slot map can reach, and the gap to `slotmap` in `bench` is what the
generic layer costs.

`words` is lower still: `rdW`/`wrW` in a loop, with no slots at all.
-/

open Bytestore

/-- Nodes have 2 words (label, firstEdge), edges 3 (src, dst, next); `width` is 3. -/
structure Hand where
  hdr : ByteArray
  fld : ByteArray
  next : UInt64

@[inline] def Hand.off (r : UInt64) (j : UInt64) : UInt64 := (r >>> 20) * 3 + j

@[inline] def Hand.claim (h : Hand) (kd : UInt64) : UInt64 × Hand :=
  match h with
  | ⟨hdr, fld, next⟩ =>
    let hdr := growW hdr (next.toNat + 1)
    let fld := growW fld ((next.toNat + 1) * 3)
    let g : UInt64 := (rdW hdr next >>> 32) + 1
    ((next <<< 20) ||| g, ⟨wrW hdr next (1 + 2 * kd + g * 4294967296), fld, next + 1⟩)

@[inline] def Hand.rd (h : Hand) (r : UInt64) (j : UInt64) : UInt64 := rdW h.fld (Hand.off r j)

@[inline] def Hand.wr (h : Hand) (r : UInt64) (j : UInt64) (w : UInt64) : Hand :=
  match h with
  | ⟨hdr, fld, next⟩ => ⟨hdr, wrW fld (Hand.off r j) w, next⟩

def handWorkload (n : Nat) : UInt64 := Id.run do
  let mut h : Hand := ⟨.empty, .empty, 0⟩
  let mut ns : Array UInt64 := Array.emptyWithCapacity n
  for i in [:n] do
    let (p, h') := h.claim 0
    h := (h'.wr p 0 i.toUInt64).wr p 1 0
    ns := ns.push p
  for i in [:n] do
    for b in [ns[(i + 1) % n]!, ns[(i + n / 2) % n]!] do
      let a := ns[i]!
      let old := h.rd a 1
      let (e, h') := h.claim 1
      h := (((h'.wr e 0 a).wr e 1 b).wr e 2 old).wr a 1 e
  -- Bump the labels along every node's edge list, then read everything back.
  for p in ns do
    let mut q := h.rd p 1
    for _ in [:8] do
      if q == 0 then break
      let d := h.rd q 1
      h := h.wr d 0 (h.rd d 0 + 1)
      q := h.rd q 2
  let mut acc : UInt64 := 0
  for p in ns do
    acc := acc + h.rd p 0
    let mut q := h.rd p 1
    for _ in [:8] do
      if q == 0 then break
      acc := acc + h.rd (h.rd q 1) 0
      q := h.rd q 2
  return acc

/-- The hot workload of `bench … hot`, written by hand: `n` slots, `10 * n` read-write pairs at
pseudorandom slots. -/
def handHot (n : Nat) : UInt64 := Id.run do
  let mut h : Hand := ⟨.empty, .empty, 0⟩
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

/-- Words only: write and read one array in a loop. -/
def wordsOnly (n : Nat) : UInt64 := Id.run do
  let mut b := growW ByteArray.empty 64
  let mut acc : UInt64 := 0
  for i in [:n] do
    b := wrW b (i.toUInt64 % 64) i.toUInt64
    acc := acc + rdW b (i.toUInt64 % 64)
  return acc

def timeIt (label : String) (f : Unit → UInt64) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let t1 ← IO.monoMsNow
  IO.println s!"{label}: {t1 - t0} ms (checksum {r})"

def main (args : List String) : IO Unit := do
  let n := (args[1]?.bind (·.toNat?)).getD 1000000
  match args[0]? with
  | some "hand" => timeIt "hand" fun _ => handWorkload n
  | some "words" => timeIt "words" fun _ => wordsOnly n
  | some "hot" => timeIt "hand hot" fun _ => handHot n
  | _ => do timeIt "hand" fun _ => handWorkload n; timeIt "words" fun _ => wordsOnly n

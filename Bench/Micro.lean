import Example.Graph
open Example Bytestore

/-- Lowest level: write64 on a marked ByteArray. -/
def rawOnly (n : Nat) : UInt64 := Id.run do
  let mut b : ByteArray := (ByteArray.emptyWithCapacity 512)
  for _ in [:512] do b := b.push 0
  b := b.markLinear
  for i in [:n] do
    b := write64 b (8 * (i % 64)) i.toUInt64
  return read64 b 0

/-- Write bytes directly, bypassing the arena: is the memory layer itself linear? -/
def memOnly (n : Nat) : UInt64 := Id.run do
  let mut m : ByteArray := Mem.grow (Mem.empty : ByteArray) 64
  for i in [:n] do
    m := Mem.write m (i % 64) i.toUInt64
  return Mem.read m 0

/-- Just allocate. -/
def allocOnly (n : Nat) : UInt64 := Id.run do
  let mut s : ByteStore Kind := Store.empty
  let mut last : Node := ⟨0⟩
  for i in [:n] do
    let (p, s') := addNode s i.toUInt32
    s := s'
    last := p
  return (label s last).toUInt64

/-- Allocate once, then write the same field repeatedly. -/
def writeOnly (n : Nat) : UInt64 := Id.run do
  let mut s : ByteStore Kind := Store.empty
  let (p, s') := addNode s 0
  s := s'
  for i in [:n] do
    s := setLabel s p i.toUInt32
  return (label s p).toUInt64

def main (args : List String) : IO Unit := do
  let n := (args[1]?.bind (·.toNat?)).getD 1000
  match args[0]? with
  | some "raw" => IO.println (rawOnly n)
  | some "mem" => IO.println (memOnly n)
  | some "alloc" => IO.println (allocOnly n)
  | some "write" => IO.println (writeOnly n)
  | _ => IO.println "usage: micro alloc|write N"

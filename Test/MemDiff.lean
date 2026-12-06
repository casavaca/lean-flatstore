import Test.Seq
import Bytestore.MemPrim.Store

/-!
# The one-definition slot map against the model

The same sequence `difftest` runs, on `MemPrim.Store Kind` and on `Model Kind`. The two use
different generation widths and pack pointers differently, so the pointers each side hands out are
its own; what must agree is everything the test observes — labels, edge walks, reads through freed
pointers, and liveness.
-/

namespace Example
open Bytestore

instance : Ops (MemPrim.Store Kind) where
  empty := MemPrim.Store.empty
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  alive s {_} p := s.alive p
  alloc s k init := s.alloc k init
  free s {_} p := s.free p

def memMain (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := runSeq (Ops.empty : MemPrim.Store Kind) n
  let om := runSeq (Ops.empty : Model Kind) n
  if ob == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.neigh.length} walks, \
{ob.deadReads.length} dead reads, {ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"mem:   {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.memMain args

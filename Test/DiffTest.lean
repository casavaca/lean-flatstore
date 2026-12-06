import Test.Seq

/-!
# Differential test

The same operation sequence runs on `MemMap Kind`, which is the byte implementation at run time,
and on `Model Kind`, which runs as the model is written. Every observation must agree.
-/

namespace Example
open Bytestore Bytestore.MemPrim

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := runSeq (Ops.empty : MemMap Kind) n
  let om := runSeq (Ops.empty : Model Kind) n
  if ob == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.neigh.length} walks, \
{ob.deadReads.length} dead reads, {ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"impl:  {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.main args

import Test.OwnSeq

/-!
# Differential test for the ownership operations

The sequence of `Test/OwnSeq.lean` runs on `OwnMap OKind`, which is the byte implementation at run
time, and on `OwnModel OKind`, which runs as the model is written. Every observation must agree.
-/

namespace Example
open Bytestore Bytestore.Schema Bytestore.OwnSchema Bytestore.MemPrim

def omain (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := orunSeq (OOps.empty : OwnMap OKind) n
  let om := orunSeq (OOps.empty : OwnModel OKind) n
  if ob == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.chains.length} chains, \
{ob.owners.length} owner bits, {ob.deadReads.length} dead reads, \
{ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"impl:  {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.omain args

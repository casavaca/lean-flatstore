import Test.OwnSeq
import Bytestore.MemPrim.Own

/-!
# The one-definition owning store against the model

The sequence of `Test/OwnSeq.lean`, on `MemPrim.OwnStore OKind` and on `OwnModel OKind`. The two
pack pointers differently and keep different things in a back-pointer, so what must agree is what
the test observes: labels, own chains, owner bits, liveness and reads through freed pointers.
-/

namespace Example
open Bytestore Bytestore.Schema Bytestore.OwnSchema

/-- The same operations through the type a user works with, which carries the invariant. -/
instance : OOps (MemPrim.OwnMap OKind) where
  empty := MemPrim.OwnMap.empty
  alive u {_} p := u.alive p
  get u {_} p f := u.get p f
  set u {_} p f v := u.set p f v
  owned u {_} p := u.owned p
  child u {_} p o := u.child p o
  alloc u k init := u.alloc k init
  allocInto u {_} n o init := u.allocInto n o init
  put u {_} n o c := u.put n o c
  take u {_} n o := u.take n o
  free u {_} p := u.free p
  freeAt u {_} n o := u.freeAt n o

instance : OOps (MemPrim.OwnStore OKind) where
  empty := MemPrim.OwnStore.empty
  alive u {_} p := u.alive p
  get u {_} p f := u.get p f
  set u {_} p f v := u.set p f v
  owned u {_} p := u.owned p
  child u {_} p o := u.child p o
  alloc u k init := u.alloc k init
  allocInto u {_} n o init := u.allocInto n o init
  put u {_} n o c := u.put n o c
  take u {_} n o := u.take n o
  free u {_} p := u.free p
  freeAt u {_} n o := u.freeAt n o

def ownMemMain (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 20000
  let ob := orunSeq (OOps.empty : MemPrim.OwnStore OKind) n
  let ou := orunSeq (OOps.empty : MemPrim.OwnMap OKind) n
  let om := orunSeq (OOps.empty : OwnModel OKind) n
  if ob == om && ou == om then
    IO.println s!"ok: {n} steps, {ob.labels.length} label reads, {ob.chains.length} chains, \
{ob.owners.length} owner bits, {ob.deadReads.length} dead reads, \
{ob.aliveBits.length} alive bits agree"
    return 0
  else
    IO.eprintln "MISMATCH"
    IO.eprintln s!"mem:   {repr ob}"
    IO.eprintln s!"model: {repr om}"
    return 1

end Example

def main (args : List String) : IO UInt32 := Example.ownMemMain args

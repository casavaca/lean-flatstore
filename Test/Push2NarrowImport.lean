import FlatStore.Schema.Syntax

/-!
# `slot_schema` with only `FlatStore.Schema.Syntax` imported

A schema with an owning list generates `push2<Field>`, which calls `OwnMap.pushOwn2CW` from
`FlatStore.MemPrim.OwnPush2`. This module imports the command's own module and nothing else, so
it fails to build if `Syntax.lean` stops importing what its generated code uses.
-/

open FlatStore

namespace Push2NarrowImport

slot_schema N where
  node where
    label : UInt32
    head : edge?
  edge where
    v : UInt32
    next : edge?

def run : Option (UInt32 × UInt32) :=
  let r0 := N.node.new N.Store.empty 7
  if h : N.node.alive r0.store r0.ptr then
    let r := N.node.push2Head r0.store r0.ptr 11 21 h
    let first : N.EdgePtr := ⟨(N.edge.next r.store r.ptr).raw⟩
    some (N.edge.v r.store first, N.edge.v r.store r.ptr)
  else none

#guard run == some (11, 21)

end Push2NarrowImport

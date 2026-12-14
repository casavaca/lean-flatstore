import FlatStore

/-!
# `push2<Field>` finds each value by its position, not by its field's name

`push2Head s p a b c d h` pushes an edge with fields `(a, b)` and then one with `(c, d)`, so it
must leave what two `pushHead` calls leave. The schemas here have a field whose name is another
field's name with `2` after it (`x` and `x2`). The generator once named the second group's
arguments by appending `2` to the field names and rebound them with nested `let`s, so with these
fields the arguments shadowed each other: `push2Head … 11 12 21 22` stored `(11, 21)` and
`(22, 22)`, and with `x2 : UInt64` the schema did not elaborate.

Every check reads the fields back through the public getters and compares them with the literal
inputs, by `#guard`, so a wrong value fails `lake build`.

The public argument names of the second group follow `push2Labels` in
`FlatStore/Schema/Syntax.lean`: the field's name with `2` after it, or with `_2` after it when
that would be a first-group name. So `G.node.push2Head` takes `x x2 x_2 x22`, and
`H.node.push2Head` takes `src dst src2 dst2`.
-/

open FlatStore

namespace Push2Names

/-! ## Equal types: `x, x2 : UInt32` -/

slot_schema G where
  node where
    label : UInt32
    head : edge?
  edge where
    x : UInt32
    x2 : UInt32
    next : edge?

/-- `(x, x2)` of the first-pushed edge and of the second-pushed edge. `second` is the handle the
last push returned, the list's head; its `next` is the first. -/
def readG (s : G.Store) (second : G.EdgePtr) : (UInt32 × UInt32) × (UInt32 × UInt32) :=
  let first : G.EdgePtr := ⟨(G.edge.next s second).raw⟩
  ((G.edge.x s first, G.edge.x2 s first), (G.edge.x s second, G.edge.x2 s second))

/-- What a run reports: the values read back and the raw handle of the head. -/
abbrev Obs := Option (((UInt32 × UInt32) × (UInt32 × UInt32)) × Nat)

def gTwoPush : Obs :=
  let r0 := G.node.new G.Store.empty 7
  if h : G.node.alive r0.store r0.ptr then
    let r1 := G.node.pushHead r0.store r0.ptr 11 12 h
    if h1 : G.node.alive r1.store r0.ptr then
      let r2 := G.node.pushHead r1.store r0.ptr 21 22 h1
      some (readG r2.store r2.ptr, r2.ptr.raw)
    else none
  else none

def gPush2 : Obs :=
  let r0 := G.node.new G.Store.empty 7
  if h : G.node.alive r0.store r0.ptr then
    let r := G.node.push2Head r0.store r0.ptr 11 12 21 22 h
    some (readG r.store r.ptr, r.ptr.raw)
  else none

/-- The same call with every value argument named, in an order unlike the positional one: the
second group's `x` is `x_2`, because `x2` is the first group's name for the field `x2`. -/
def gPush2Named : Obs :=
  let r0 := G.node.new G.Store.empty 7
  if h : G.node.alive r0.store r0.ptr then
    let r := G.node.push2Head (x22 := 22) (x_2 := 21) (x2 := 12) (x := 11) r0.store r0.ptr h
    some (readG r.store r.ptr, r.ptr.raw)
  else none

#guard (gTwoPush.map (·.1)) == some ((11, 12), (21, 22))
#guard (gPush2.map (·.1)) == some ((11, 12), (21, 22))
#guard gPush2 == gTwoPush
#guard gPush2Named == gTwoPush

/-! ## Mixed types: `x : UInt32`, `x2 : UInt64`

The second `x2` is at or above `2^63`, where a `UInt64` is a heap number rather than a scalar. -/

slot_schema M where
  node where
    label : UInt32
    head : edge?
  edge where
    x : UInt32
    x2 : UInt64
    next : edge?

def readM (s : M.Store) (second : M.EdgePtr) : (UInt32 × UInt64) × (UInt32 × UInt64) :=
  let first : M.EdgePtr := ⟨(M.edge.next s second).raw⟩
  ((M.edge.x s first, M.edge.x2 s first), (M.edge.x s second, M.edge.x2 s second))

abbrev ObsM := Option (((UInt32 × UInt64) × (UInt32 × UInt64)) × Nat)

def mTwoPush : ObsM :=
  let r0 := M.node.new M.Store.empty 7
  if h : M.node.alive r0.store r0.ptr then
    let r1 := M.node.pushHead r0.store r0.ptr 11 12 h
    if h1 : M.node.alive r1.store r0.ptr then
      let r2 := M.node.pushHead r1.store r0.ptr 21 0x8000000000000016 h1
      some (readM r2.store r2.ptr, r2.ptr.raw)
    else none
  else none

def mPush2 : ObsM :=
  let r0 := M.node.new M.Store.empty 7
  if h : M.node.alive r0.store r0.ptr then
    let r := M.node.push2Head r0.store r0.ptr 11 12 21 0x8000000000000016 h
    some (readM r.store r.ptr, r.ptr.raw)
  else none

def mPush2Named : ObsM :=
  let r0 := M.node.new M.Store.empty 7
  if h : M.node.alive r0.store r0.ptr then
    let r := M.node.push2Head (x22 := 0x8000000000000016) (x := 11) (x_2 := 21) (x2 := 12)
      r0.store r0.ptr h
    some (readM r.store r.ptr, r.ptr.raw)
  else none

#guard (mPush2.map (·.1)) == some ((11, 12), (21, 0x8000000000000016))
#guard mPush2 == mTwoPush
#guard mPush2Named == mTwoPush

/-! ## No collision: the second group is `src2, dst2` -/

slot_schema H where
  node where
    label : UInt32
    head : edge?
  edge where
    src : UInt32
    dst : UInt32
    next : edge?

def readH (s : H.Store) (second : H.EdgePtr) : (UInt32 × UInt32) × (UInt32 × UInt32) :=
  let first : H.EdgePtr := ⟨(H.edge.next s second).raw⟩
  ((H.edge.src s first, H.edge.dst s first), (H.edge.src s second, H.edge.dst s second))

def hPush2Named : Option ((UInt32 × UInt32) × (UInt32 × UInt32)) :=
  let r0 := H.node.new H.Store.empty 7
  if h : H.node.alive r0.store r0.ptr then
    let r := H.node.push2Head (dst2 := 22) (src2 := 21) (dst := 12) (src := 11) r0.store r0.ptr h
    some (readH r.store r.ptr)
  else none

#guard hPush2Named == some ((11, 12), (21, 22))

/-! ## The fallback taken too: `x, x2, x_2`

`x2` is a first-group name and so is `x_2`, so the second group's `x` is `x_2_1`; the other two
take the natural names `x22` and `x_22`, which are free. Positional and named calls must both read back what two `pushHead` calls write. -/

slot_schema T where
  node where
    label : UInt32
    head : edge?
  edge where
    x : UInt32
    x2 : UInt32
    x_2 : UInt32
    next : edge?

abbrev Triple := UInt32 × UInt32 × UInt32

def readT (s : T.Store) (second : T.EdgePtr) : Triple × Triple :=
  let first : T.EdgePtr := ⟨(T.edge.next s second).raw⟩
  ((T.edge.x s first, T.edge.x2 s first, T.edge.x_2 s first),
   (T.edge.x s second, T.edge.x2 s second, T.edge.x_2 s second))

def tTwoPush : Option ((Triple × Triple) × Nat) :=
  let r0 := T.node.new T.Store.empty 7
  if h : T.node.alive r0.store r0.ptr then
    let r1 := T.node.pushHead r0.store r0.ptr 11 12 13 h
    if h1 : T.node.alive r1.store r0.ptr then
      let r2 := T.node.pushHead r1.store r0.ptr 21 22 23 h1
      some (readT r2.store r2.ptr, r2.ptr.raw)
    else none
  else none

def tPush2 : Option ((Triple × Triple) × Nat) :=
  let r0 := T.node.new T.Store.empty 7
  if h : T.node.alive r0.store r0.ptr then
    let r := T.node.push2Head r0.store r0.ptr 11 12 13 21 22 23 h
    some (readT r.store r.ptr, r.ptr.raw)
  else none

def tPush2Named : Option ((Triple × Triple) × Nat) :=
  let r0 := T.node.new T.Store.empty 7
  if h : T.node.alive r0.store r0.ptr then
    let r := T.node.push2Head (x_22 := 23) (x22 := 22) (x_2_1 := 21) (x_2 := 13) (x2 := 12)
      (x := 11) r0.store r0.ptr h
    some (readT r.store r.ptr, r.ptr.raw)
  else none

#guard (tPush2.map (·.1)) == some ((11, 12, 13), (21, 22, 23))
#guard tPush2 == tTwoPush
#guard tPush2Named == tTwoPush

end Push2Names

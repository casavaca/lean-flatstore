import FlatStore
import Test.Macro

/-!
# A small fixed corpus of schemas for `push2<Field>`

Each schema below varies one thing the generator has to get right: the field names (a name that
is another with `2` after it, names a generated binder could have, a long chain of such names),
the field types (`UInt32` and `UInt64` mixed, a pointer, a field of two words), and the number of
fields. Every schema must elaborate, which includes proving its `push2<Field>_eq`, and every one
is run the same way:

1. a node with one edge already on its list, pushed with the values `1…`;
2. on that store, `push2<Field>` with the values `11…` and `21…`, and, separately, two
   `push<Field>` calls with the same values;
3. both results read back through the public getters, field by field in declaration order,
   walking the list from the node's head.

The expected list is written out from the literal inputs: the second group first (it is the new
head), then the first group, then the original edge. The two runs share one allocator history, so
their raw handles are compared too.

Schemas this corpus does not repeat, because `Test/Push2Names.lean` already runs them through the
same comparison: `x, x2` (`G`), `x : UInt32, x2 : UInt64` with a value at or above `2^63` (`M`),
and `x, x2, x_2` (`T`).
-/

open FlatStore

namespace Push2Corpus

/-- The raw handles of a list, from its head, at most `fuel` of them. -/
def rawsFrom (next : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, r => if r = 0 then [] else r :: rawsFrom next f (next r)

/-! ## Names: `x2, x` — the `2` on the first field -/

slot_schema X2 where
  node where
    label : UInt32
    head : edge?
  edge where
    x2 : UInt32
    x : UInt32
    next : edge?

/-- What a run shows: per edge from the head, its raw handle and its fields in declaration
order; and the handle the push returned. -/
def X2.obs (s : X2.Store) (n : X2.NodePtr) (ret : X2.EdgePtr) :
    List (Nat × UInt32 × UInt32) × Nat :=
  let raws := rawsFrom (fun r => (X2.edge.next s ⟨r⟩).raw) 8 (X2.node.head s n).raw
  (raws.map fun r => (r, X2.edge.x2 s ⟨r⟩, X2.edge.x s ⟨r⟩), ret.raw)

def X2.run (fused : Bool) : Option (List (Nat × UInt32 × UInt32) × Nat) :=
  let r0 := X2.node.new X2.Store.empty 7
  if h0 : X2.node.alive r0.store r0.ptr then
    let s1 := (X2.node.pushHead r0.store r0.ptr 1 2 h0).store
    if h : X2.node.alive s1 r0.ptr then
      let r := if fused then X2.node.push2Head s1 r0.ptr 11 12 21 22 h
        else X2.node.pushHead (X2.node.pushHead s1 r0.ptr 11 12 h).store r0.ptr 21 22
      some (X2.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (X2.run true).map (·.1.map (·.2)) == some [(21, 22), (11, 12), (1, 2)]
#guard X2.run true == X2.run false

/-! ## Names: `x, x2, x22` — the second group's natural name for `x2` is a first-group name -/

slot_schema X3 where
  node where
    label : UInt32
    head : edge?
  edge where
    x : UInt32
    x2 : UInt32
    x22 : UInt32
    next : edge?

def X3.obs (s : X3.Store) (n : X3.NodePtr) (ret : X3.EdgePtr) :
    List (Nat × UInt32 × UInt32 × UInt32) × Nat :=
  let raws := rawsFrom (fun r => (X3.edge.next s ⟨r⟩).raw) 8 (X3.node.head s n).raw
  (raws.map fun r => (r, X3.edge.x s ⟨r⟩, X3.edge.x2 s ⟨r⟩, X3.edge.x22 s ⟨r⟩), ret.raw)

def X3.run (fused : Bool) : Option (List (Nat × UInt32 × UInt32 × UInt32) × Nat) :=
  let r0 := X3.node.new X3.Store.empty 7
  if h0 : X3.node.alive r0.store r0.ptr then
    let s1 := (X3.node.pushHead r0.store r0.ptr 1 2 3 h0).store
    if h : X3.node.alive s1 r0.ptr then
      let r := if fused then X3.node.push2Head s1 r0.ptr 11 12 13 21 22 23 h
        else X3.node.pushHead (X3.node.pushHead s1 r0.ptr 11 12 13 h).store r0.ptr 21 22 23
      some (X3.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (X3.run true).map (·.1.map (·.2)) == some [(21, 22, 23), (11, 12, 13), (1, 2, 3)]
#guard X3.run true == X3.run false

/-! ## Names: `src, src2, dst, dst2` — four fields, two of them the others' second-group names -/

slot_schema SD where
  node where
    label : UInt32
    head : edge?
  edge where
    src : UInt32
    src2 : UInt32
    dst : UInt32
    dst2 : UInt32
    next : edge?

abbrev Four := UInt32 × UInt32 × UInt32 × UInt32

def SD.obs (s : SD.Store) (n : SD.NodePtr) (ret : SD.EdgePtr) : List (Nat × Four) × Nat :=
  let raws := rawsFrom (fun r => (SD.edge.next s ⟨r⟩).raw) 8 (SD.node.head s n).raw
  (raws.map fun r =>
    (r, SD.edge.src s ⟨r⟩, SD.edge.src2 s ⟨r⟩, SD.edge.dst s ⟨r⟩, SD.edge.dst2 s ⟨r⟩), ret.raw)

def SD.run (fused : Bool) : Option (List (Nat × Four) × Nat) :=
  let r0 := SD.node.new SD.Store.empty 7
  if h0 : SD.node.alive r0.store r0.ptr then
    let s1 := (SD.node.pushHead r0.store r0.ptr 1 2 3 4 h0).store
    if h : SD.node.alive s1 r0.ptr then
      let r := if fused then SD.node.push2Head s1 r0.ptr 11 12 13 14 21 22 23 24 h
        else SD.node.pushHead (SD.node.pushHead s1 r0.ptr 11 12 13 14 h).store r0.ptr 21 22 23 24
      some (SD.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (SD.run true).map (·.1.map (·.2)) ==
  some [(21, 22, 23, 24), (11, 12, 13, 14), (1, 2, 3, 4)]
#guard SD.run true == SD.run false

/-! ## Names that look like the generated code's binders: `s, p, hp`, and a node field `h`

The generated functions bind a store `s`, a node `p` and a liveness proof `h`; the law binds
`s p h r`. A field named like one of them must not be captured. -/

slot_schema B where
  node where
    h : UInt32
    head : edge?
  edge where
    s : UInt32
    p : UInt64
    hp : UInt32
    next : edge?

abbrev BRow := UInt32 × UInt64 × UInt32

def B.obs (st : B.Store) (n : B.NodePtr) (ret : B.EdgePtr) : List (Nat × BRow) × Nat :=
  let raws := rawsFrom (fun r => (B.edge.next st ⟨r⟩).raw) 8 (B.node.head st n).raw
  (raws.map fun r => (r, B.edge.s st ⟨r⟩, B.edge.p st ⟨r⟩, B.edge.hp st ⟨r⟩), ret.raw)

def B.run (fused : Bool) : Option (List (Nat × BRow) × Nat) :=
  let r0 := B.node.new B.Store.empty 7
  if h0 : B.node.alive r0.store r0.ptr then
    let s1 := (B.node.pushHead r0.store r0.ptr 1 2 3 h0).store
    if hl : B.node.alive s1 r0.ptr then
      let r := if fused then B.node.push2Head s1 r0.ptr 11 12 13 21 22 23 hl
        else B.node.pushHead (B.node.pushHead s1 r0.ptr 11 12 13 hl).store r0.ptr 21 22 23
      some (B.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (B.run true).map (·.1.map (·.2)) == some [(21, 22, 23), (11, 12, 13), (1, 2, 3)]
#guard B.run true == B.run false

/-! ## One field -/

slot_schema One where
  node where
    label : UInt32
    head : edge?
  edge where
    v : UInt32
    next : edge?

def One.obs (s : One.Store) (n : One.NodePtr) (ret : One.EdgePtr) : List (Nat × UInt32) × Nat :=
  let raws := rawsFrom (fun r => (One.edge.next s ⟨r⟩).raw) 8 (One.node.head s n).raw
  (raws.map fun r => (r, One.edge.v s ⟨r⟩), ret.raw)

def One.run (fused : Bool) : Option (List (Nat × UInt32) × Nat) :=
  let r0 := One.node.new One.Store.empty 7
  if h0 : One.node.alive r0.store r0.ptr then
    let s1 := (One.node.pushHead r0.store r0.ptr 1 h0).store
    if h : One.node.alive s1 r0.ptr then
      let r := if fused then One.node.push2Head s1 r0.ptr 11 21 h
        else One.node.pushHead (One.node.pushHead s1 r0.ptr 11 h).store r0.ptr 21
      some (One.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (One.run true).map (·.1.map (·.2)) == some [21, 11, 1]
#guard One.run true == One.run false

/-! ## Types: `UInt64` at or above `2^63`, a pointer, a field of two words, a `UInt32`

`w : Wide` takes two words through a user `Codec`, so the fields after it sit two words further
on; a wrong offset in either group would show up in `b` or `w`. The `UInt64` values are at or above
`2^63`, where Lean boxes a `UInt64`. -/

/-- Two words. -/
structure Wide where
  lo : UInt64
  hi : UInt64
  deriving BEq, Repr, Inhabited

instance : Codec Wide 2 where
  encW p i := if i.val = 0 then p.lo else p.hi
  decW ws := ⟨ws 0, ws 1⟩
  decW_encW p := by cases p; rfl

slot_schema Mix where
  node where
    label : UInt32
    head : edge?
  edge where
    a : UInt64
    dst : Ptr node
    w : Wide
    b : UInt32
    next : edge?

/-- Per edge: `a`, the label of the node `dst` points at, `w`, `b`. The pointer is read through
its target's label rather than as a raw number, so the comparison with literals does not depend on
where the allocator put the nodes. -/
abbrev MixRow := UInt64 × UInt32 × Wide × UInt32

def Mix.obs (s : Mix.Store) (n : Mix.NodePtr) (ret : Mix.EdgePtr) :
    List ((Nat × Nat) × MixRow) × Nat :=
  let raws := rawsFrom (fun r => (Mix.edge.next s ⟨r⟩).raw) 8 (Mix.node.head s n).raw
  (raws.map fun r =>
    ((r, (Mix.edge.dst s ⟨r⟩).raw),
     Mix.edge.a s ⟨r⟩, Mix.node.label s (Mix.edge.dst s ⟨r⟩), Mix.edge.w s ⟨r⟩, Mix.edge.b s ⟨r⟩),
   ret.raw)

def big (i : UInt64) : UInt64 := 0x8000000000000000 + i

def Mix.run (fused : Bool) : Option (List ((Nat × Nat) × MixRow) × Nat) :=
  let r0 := Mix.node.new Mix.Store.empty 7
  let rA := Mix.node.new r0.store 100
  let rB := Mix.node.new rA.store 200
  let sN := rB.store
  if h0 : Mix.node.alive sN r0.ptr then
    let s1 := (Mix.node.pushHead sN r0.ptr (big 1) r0.ptr ⟨big 2, 3⟩ 4 h0).store
    if h : Mix.node.alive s1 r0.ptr then
      let r := if fused then
          Mix.node.push2Head s1 r0.ptr (big 11) rA.ptr ⟨12, big 13⟩ 14 (big 21) rB.ptr ⟨big 22, 23⟩ 24 h
        else Mix.node.pushHead
          (Mix.node.pushHead s1 r0.ptr (big 11) rA.ptr ⟨12, big 13⟩ 14 h).store
          r0.ptr (big 21) rB.ptr ⟨big 22, 23⟩ 24
      some (Mix.obs r.store r0.ptr r.ptr)
    else none
  else none

#guard (Mix.run true).map (·.1.map (·.2)) == some
  [(big 21, 200, ⟨big 22, 23⟩, 24), (big 11, 100, ⟨12, big 13⟩, 14), (big 1, 7, ⟨big 2, 3⟩, 4)]
#guard Mix.run true == Mix.run false

/-! ## A pointer field in a schema with references both ways: `OwnGraph`

`Test/Macro.lean`'s `OwnGraph` has two `Ptr node` fields of the same type next to each other. -/

def OG.run (fused : Bool) : Option (List (Nat × UInt32 × UInt32) × Nat) :=
  let r0 := Macro.OwnGraph.node.new Macro.OwnGraph.Store.empty 7
  let rA := Macro.OwnGraph.node.new r0.store 100
  let rB := Macro.OwnGraph.node.new rA.store 200
  let p := r0.ptr
  if h0 : Macro.OwnGraph.node.alive rB.store p then
    let s1 := (Macro.OwnGraph.node.pushFirstEdge rB.store p p p h0).store
    if h : Macro.OwnGraph.node.alive s1 p then
      let r := if fused then Macro.OwnGraph.node.push2FirstEdge s1 p rA.ptr rB.ptr rB.ptr rA.ptr h
        else Macro.OwnGraph.node.pushFirstEdge
          (Macro.OwnGraph.node.pushFirstEdge s1 p rA.ptr rB.ptr h).store p rB.ptr rA.ptr
      let s := r.store
      let raws := rawsFrom (fun q => (Macro.OwnGraph.edge.next s ⟨q⟩).raw) 8
        (Macro.OwnGraph.node.firstEdge s p).raw
      some (raws.map (fun q =>
          (q, Macro.OwnGraph.node.label s (Macro.OwnGraph.edge.src s ⟨q⟩),
           Macro.OwnGraph.node.label s (Macro.OwnGraph.edge.dst s ⟨q⟩))),
        r.ptr.raw)
    else none
  else none

#guard (OG.run true).map (·.1.map (·.2)) == some [(200, 100), (100, 200), (7, 7)]
#guard OG.run true == OG.run false

end Push2Corpus

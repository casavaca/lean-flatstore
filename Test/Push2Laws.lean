import Test.Push2Names
import Test.Macro

/-!
# The generated law of `push2<Field>`

For every own field that heads a list, `slot_schema` proves `push2<Field>_eq`: the fused push is
`push<Field>` with the first group of values and then, on the store that returns, `push<Field>`
with the second, as a whole `Alloced` value. The schema fails to elaborate if that proof does not
go through, so these checks are about the statement: that it exists for each schema, has the
shape below, takes its values by position, and rests on Lean's three standard axioms only.

The schemas are those of `Test/Push2Names.lean` (`G`: `x, x2`; `M`: `x : UInt32, x2 : UInt64`;
`T`: `x, x2, x_2`) and `OwnGraph` of `Test/Macro.lean`.
-/

open FlatStore

namespace Push2Laws
open Push2Names

/-! ## The statement -/

/-! The theorem's variables are hygienic, so the `@` form is checked: it shows them by their
plain names rather than as `s✝`, `a1✝`, …. -/

/--
info: G.node.push2Head_eq : ∀ (s : G.Store) (p : G.NodePtr) (a1 a2 b1 b2 : UInt32) (h : G.node.alive s p = true),
  G.node.push2Head s p a1 a2 b1 b2 h =
    let r := G.node.pushHead s p a1 a2 h;
    G.node.pushHead r.store p b1 b2 ⋯
-/
#guard_msgs in
#check @G.node.push2Head_eq

/-! ## Each schema's law, used at the values the runtime tests use

The left side is the fused call with `11 12 21 22`; the law turns it into two single pushes with
`11 12` and then `21 22`, which is what the observations in `Test/Push2Names.lean` compare. -/

example (s : G.Store) (p : G.NodePtr) (h : G.node.alive s p) :
    (G.node.push2Head s p 11 12 21 22 h).store
      = (G.node.pushHead (G.node.pushHead s p 11 12 h).store p 21 22).store := by
  rw [G.node.push2Head_eq]

example (s : M.Store) (p : M.NodePtr) (h : M.node.alive s p) :
    M.node.push2Head s p 11 12 21 0x8000000000000016 h
      = M.node.pushHead (M.node.pushHead s p 11 12 h).store p 21 0x8000000000000016 :=
  M.node.push2Head_eq s p 11 12 21 0x8000000000000016 h

example (s : T.Store) (p : T.NodePtr) (h : T.node.alive s p) :
    T.node.push2Head s p 11 12 13 21 22 23 h
      = T.node.pushHead (T.node.pushHead s p 11 12 13 h).store p 21 22 23 :=
  T.node.push2Head_eq s p 11 12 13 21 22 23 h

/-- The handle too: the fused push returns the second pushed edge. -/
example (s : Macro.OwnGraph.Store) (p a b c d : Macro.OwnGraph.NodePtr)
    (h : Macro.OwnGraph.node.alive s p) :
    (Macro.OwnGraph.node.push2FirstEdge s p a b c d h).ptr
      = (Macro.OwnGraph.node.pushFirstEdge
          (Macro.OwnGraph.node.pushFirstEdge s p a b h).store p c d).ptr := by
  rw [Macro.OwnGraph.node.push2FirstEdge_eq]

/-! ## A third push after the fused one

`own_tactic` reads the fused push as the two pushes it is (`OwnMap.pushOwn2CW_store`), so the
node pushed onto is known alive afterwards and no proof is written. -/

def gThreePush (s : G.Store) (p : G.NodePtr) (h : G.node.alive s p) : G.Store :=
  let r := G.node.push2Head s p 11 12 21 22 h
  (G.node.pushHead r.store p 31 32).store

def ownGraphThreePush (s : Macro.OwnGraph.Store) (p q : Macro.OwnGraph.NodePtr)
    (h : Macro.OwnGraph.node.alive s p) : Macro.OwnGraph.Store :=
  let r := Macro.OwnGraph.node.push2FirstEdge s p p q q p h
  let r2 := Macro.OwnGraph.node.pushFirstEdge r.store p p p
  (Macro.OwnGraph.node.push2FirstEdge r2.store p q q p p).store

example (s : M.Store) (p : M.NodePtr) (h : M.node.alive s p) :
    M.node.alive (M.node.push2Head s p 1 2 3 4 h).store p := by
  own_tactic

/-- The third push lands on the list the fused one built: edges `31 32`, `21 22`, `11 12`. -/
def gThreeRead : Option (List (UInt32 × UInt32)) :=
  let r0 := G.node.new G.Store.empty 7
  if h : G.node.alive r0.store r0.ptr then
    let s := gThreePush r0.store r0.ptr h
    let e3 : G.EdgePtr := ⟨(G.node.head s r0.ptr).raw⟩
    let e2 : G.EdgePtr := ⟨(G.edge.next s e3).raw⟩
    let e1 : G.EdgePtr := ⟨(G.edge.next s e2).raw⟩
    some [(G.edge.x s e3, G.edge.x2 s e3), (G.edge.x s e2, G.edge.x2 s e2),
      (G.edge.x s e1, G.edge.x2 s e1)]
  else none

#guard gThreeRead == some [(31, 32), (21, 22), (11, 12)]

/-! ## Axioms -/

/--
info: 'Push2Names.G.node.push2Head_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms G.node.push2Head_eq

/--
info: 'Push2Names.M.node.push2Head_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M.node.push2Head_eq

/--
info: 'Push2Names.T.node.push2Head_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms T.node.push2Head_eq

/--
info: 'Macro.OwnGraph.node.push2FirstEdge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Macro.OwnGraph.node.push2FirstEdge_eq

end Push2Laws

import Bench.StoreOpt

/-! Negative cases: a rule whose theorem is not a proof registers nothing, and a rule whose
theorem has the wrong statement is refused. -/

namespace Example
open FlatStore Macro FlatStore.StoreOpt

/-- A "fused" push that swaps its destinations. Its rule cannot be proved. -/
@[inline] def genPushEdge2Swapped (s : Graph.Store) (a b c : Ptr Graph.Kind.node) : Graph.Store :=
  genPushEdge2 s a c b

theorem swapped_eq (s : Graph.Store) (a b c : Ptr Graph.Kind.node) :
    genPushEdge2Swapped s a b c = genPushEdge (genPushEdge s a b) a c := sorry

/-- error: `Example.swapped_eq` depends on `sorry` -/
#guard_msgs in
store_opt_rule swapped_eq

theorem not_eq : True := trivial

/--
error: rule theorem `Example.not_eq` must prove an equation `fast = slow`, but it has type
  True
-/
#guard_msgs in
store_opt_rule not_eq

/-- Neither failed rule is registered, so the real one still applies. -/
@[store_opt] def ok (s : Graph.Store) (a b c : N) : Graph.Store :=
  genPushEdge (genPushEdge s a b) a c

end Example

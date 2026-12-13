import Bench.StoreOptRules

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
store_opt_rule genPushEdge => genPushEdge2Swapped by swapped_eq

/-- The statement is the other way round: refused when the rule is registered. -/
theorem rev_eq (s : Graph.Store) (a b c : Ptr Graph.Kind.node) :
    genPushEdge (genPushEdge s a b) a c = genPushEdge2 s a b c :=
  (genPushEdge2_eq s a b c).symm

/--
error: rule theorem `Example.rev_eq` has type
  genPushEdge (genPushEdge s a b) a c = genPushEdge2 s a b c
but a rule `Example.genPushEdge => Example.genPushEdge2` needs
  genPushEdge2 s a b c = genPushEdge (genPushEdge s a b) a c
-/
#guard_msgs in
store_opt_rule genPushEdge => genPushEdge2 by rev_eq

/-- Still only the real rule is registered, so this matches it and nothing else. -/
@[store_opt] def ok (s : Graph.Store) (a b c : N) : Graph.Store :=
  genPushEdge (genPushEdge s a b) a c

end Example

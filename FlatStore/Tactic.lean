import Lean

/-!
# `own_tactic`, the tactic that discharges an ownership side condition

`put`, `take` and the other operations that used to do nothing when they could not run take the
conditions they need as proofs, in `autoParam` position: a call site writes nothing and this
tactic proves them, the way `get_elem_tactic` proves `i < a.size` for `a[i]`.

What it does is one `simp` with the `own_facts` set, which holds the laws that move a fact from
the store an operation produced to the store it was given — `alive_put`, `alive_take`,
`alive_alloc_of_alive`, `child_take`, `owned_take` and the rest — and then `assumption`. The
`simp` runs with `zetaDelta`, so a store that reaches the call site through `let` bindings is
unfolded to the operations that made it and the laws apply to it.

`simp` discharges a law's own hypotheses with the same set, so a chain of operations peels off one
law at a time; the fact that is left at the bottom is the one the caller holds, which `assumption`
finds. A generated schema adds its accessors to the set, so a goal written in `OwnGraph.node.alive`
becomes one about `OwnMap.alive` before the laws run.

What is left can also be the caller's fact and a little arithmetic rather than the fact itself: a
`push` makes the length `n + 1`, so an index below `n` is below the length by one step of `omega`,
which is the last tactic tried and runs only where the others have failed.
-/

namespace FlatStore

/-- The laws `own_tactic` rewrites with: what each operation leaves alone, and what the object a
`take` or an `alloc` hands back is. -/
register_simp_attr own_facts

/-- Proves the liveness, ownership and emptiness conditions of `put`, `take` and their relatives
from what the caller already holds. Written at a call site by the `autoParam` in those
signatures; `own_tactic` may also be written by hand, and a proof may always be passed instead. -/
syntax (name := ownTactic) "own_tactic" : tactic

macro_rules
  | `(tactic| own_tactic) =>
    `(tactic| first
        | (simp +zetaDelta (maxDischargeDepth := 12) only [own_facts, *] <;>
            first | rfl | assumption | decide | omega)
        | (simp_all +zetaDelta (maxDischargeDepth := 12) only [own_facts] <;>
            first | rfl | assumption | decide | omega)
        | assumption
        | decide
        | fail "own_tactic could not prove this condition of the operation.\n\n\
            It proves one from what the context holds, moved across the operations the store was \
            made by. If the fact is not there, pass the proof as an argument, or use the `?` or \
            `!` form of the operation, which tests the condition when it runs.")

end FlatStore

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

Before the `simp`, `own_unpack` puts back the history of a store that a `match h : … with` took
apart; what it can and cannot do is below.
-/

namespace FlatStore

/-- The laws `own_tactic` rewrites with: what each operation leaves alone, and what the object a
`take` or an `alloc` hands back is. -/
register_simp_attr own_facts

/-! ## Undoing a destructuring that left an equation

An operation's result may be taken apart with `match h : u.take n o with | ⟨old, u'⟩ => …`. The
store then reaches the operations below as the local `u'`, which has no history, but `h` says
where it came from. `own_unpack` reads `h` and puts the history back: it replaces `u'` by
`(u.take n o …).store` and `old` by `.taken` everywhere, and then the laws apply again.

A `let ⟨old, u'⟩ := u.take n o` is past helping — a pattern `let` leaves no equation behind, so
nothing says what `u'` is. That writing needs the proofs by hand, or the `?` and `!` forms.
-/

open Lean Elab Tactic Meta in
/-- The constructor of a result structure, with the two projections of it, by name: this file is
imported by the one that declares them. -/
private def resultProjections : List (Name × Name × Name) :=
  [(`FlatStore.Alloced.mk, `FlatStore.Alloced.ptr, `FlatStore.Alloced.store),
   (`FlatStore.Taken.mk, `FlatStore.Taken.taken, `FlatStore.Taken.store)]

open Lean Elab Tactic Meta in
/-- One step: find a hypothesis `h : e = ⟨x, s⟩` whose `x` or `s` is a local of its own, and
substitute the matching projection of `e` for it. `true` when one was found. -/
private def ownUnpackStep : TacticM Bool := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    let rhs := rhs.cleanupAnnotations
    let .const ctor lvls := rhs.getAppFn | continue
    let some (_, projFst, projSnd) := resultProjections.find? (·.1 == ctor) | continue
    let args := rhs.getAppArgs
    if args.size != 4 then continue
    let mut eqs := #[]
    for (proj, field) in [(projFst, args[2]!), (projSnd, args[3]!)] do
      let .fvar v := field | continue
      -- Only a local that the operation itself does not stand on can be replaced by a projection
      -- of it.
      if lhs.containsFVar v then continue
      let projApp := mkAppN (mkConst proj lvls) #[args[0]!, args[1]!, lhs]
      -- `congrArg (fun r => r.store) h : e.store = s`, read the other way round.
      let f ← withLocalDeclD `r (← inferType rhs) fun r =>
        mkLambdaFVars #[r] (mkAppN (mkConst proj lvls) #[args[0]!, args[1]!, r])
      eqs := eqs.push (← mkEq field projApp,
        ← mkExpectedTypeHint (← mkEqSymm (← mkCongrArg f d.toExpr)) (← mkEq field projApp))
    if eqs.isEmpty then continue
    let mut goal ← getMainGoal
    for (eqTy, pf) in eqs do
      goal ← goal.assert (← mkFreshUserName `hUnpack) eqTy pf
    let (hvs, goal') ← goal.introN eqs.size
    goal := goal'
    for hv in hvs do
      goal ← Lean.Meta.subst goal hv
    replaceMainGoal [goal]
    return true
  return false

open Lean Elab Tactic Meta in
/-- The equation a step leaves behind says `e = ⟨e.taken, e.store⟩`, and a `simp` with the
hypotheses would rewrite `e` into that for ever. By the structure's eta rule it is `e = e`; said
that way, `simp` passes over it. The equation cannot simply be dropped — the proofs the tactic
wrote at the calls above stand on it. -/
private def ownUnpackTidy : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    let rhs := rhs.cleanupAnnotations
    let .const ctor _ := rhs.getAppFn | continue
    unless resultProjections.any (·.1 == ctor) do continue
    if ← isDefEq rhs lhs then
      goal ← goal.changeLocalDecl d.fvarId (← mkEq lhs lhs)
  replaceMainGoal [goal]

open Lean Elab Tactic in
/-- Put back the history of every store a `match h : … with | ⟨_, _⟩ =>` took apart. -/
elab "own_unpack" : tactic => do
  let mut n := 0
  while n < 8 && (← ownUnpackStep) do
    n := n + 1
  if n > 0 then ownUnpackTidy

/-- Proves the liveness, ownership and emptiness conditions of `put`, `take` and their relatives
from what the caller already holds. Written at a call site by the `autoParam` in those
signatures; `own_tactic` may also be written by hand, and a proof may always be passed instead. -/
syntax (name := ownTactic) "own_tactic" : tactic

macro_rules
  | `(tactic| own_tactic) =>
    `(tactic|
      (try own_unpack
       first
        | (simp +zetaDelta (maxDischargeDepth := 12) only [own_facts, *] <;>
            first | rfl | assumption | decide)
        | (simp_all +zetaDelta (maxDischargeDepth := 12) only [own_facts] <;>
            first | rfl | assumption | decide)
        | assumption
        | decide
        | fail "own_tactic could not prove this condition of the operation.\n\n\
            It proves one from what the context holds, moved across the operations the store was \
            made by. If the fact is not there, pass the proof as an argument, or use the `?` or \
            `!` form of the operation, which tests the condition when it runs."))

end FlatStore

import Lean

/-!
# `@[store_opt]`: proven faster implementations for an ordinary definition

A definition tagged `@[store_opt]` keeps its body, its type and its callers. The attribute rewrites
the body with the registered rules, wherever they match, and when anything changed it

1. builds `f.storeOptImpl`, the same function with the rewritten body;
2. proves `f.storeOptEq : f = f.storeOptImpl` from the rewriting's own proof, and has the kernel
   check it;
3. registers that theorem with `csimp`, so code compiled afterwards calls `f.storeOptImpl`.

The logic never sees the replacement: `f` still unfolds to its original body.

A rule is any theorem `∀ xs, fast = slow`. The rewriting reads it from `slow` to `fast`, so the
rule fires wherever an instance of `slow` occurs in the body: the whole result, a `let`-bound
value, an argument, the body of a `for` loop. It runs to a fixpoint, so a rule's output may be the
input of another, or of itself: a rule that fuses two pushes fuses a chain of four into two. The
rewriting is `simp` with only the registered rules, so every step has a proof term, and the
equation is accepted only after the kernel has checked it.

`store_opt_rule thm` registers `thm`, in the module that knows the schema.
`set_option trace.store_opt true` reports the rules each tagged definition used.
-/

open Lean Meta Elab

namespace FlatStore.StoreOpt

initialize ruleExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
  }

initialize registerTraceClass `store_opt

/-- The rules in scope, oldest first. -/
def rules (env : Environment) : Array Name := ruleExt.getState env

/-- Rejects a theorem that depends on `sorryAx`. -/
private def checkNoSorry (thm : Name) : CoreM Unit := do
  let axs ← collectAxioms thm
  if axs.contains ``sorryAx then
    throwError "`{thm}` depends on `sorry`"

/-- `store_opt_rule thm`: registers `thm : ∀ xs, fast = slow` as a rule. -/
syntax (name := storeOptRule) "store_opt_rule " ident : command

open Command in
@[command_elab storeOptRule] def elabStoreOptRule : CommandElab
  | `(store_opt_rule $thm) => do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
    liftTermElabM do
      let info ← getConstInfo thm
      forallTelescope info.type fun _ body => do
        let some (_, _, slow) := body.eq? |
          throwError "rule theorem `{thm}` must prove an equation `fast = slow`, but it has \
            type{indentExpr body}"
        unless slow.getAppFn.isConst do
          throwError "the `slow` side of rule `{thm}` must be an application of a constant, \
            but it is{indentExpr slow}"
    liftCoreM <| checkNoSorry thm
    modifyEnv (ruleExt.addEntry · thm)
  | _ => throwUnsupportedSyntax

/-- Rewrites `body` with the rules, giving the new body and a proof `body = new`, or `none` when
no rule applied. -/
private def rewrite (rs : Array Name) (body : Expr) : MetaM (Option (Expr × Expr × Array Name)) := do
  let mut thms : SimpTheorems := {}
  for r in rs do
    thms ← thms.addConst r (inv := true)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, stats) ← Simp.main body ctx (methods := Simp.mkDefaultMethodsCore #[])
  if res.expr == body then return none
  let proof ← res.getProof
  let used := rs.filter fun r => stats.usedTheorems.map.contains (.decl r true true)
  return some (res.expr, proof, used)

/-- Builds `f.storeOptImpl` and `f.storeOptEq` for `f` and registers the second with `csimp`,
or leaves everything alone when no rule applies. -/
def optimize (f : Name) : AttrM Unit := do
  let info ← getConstInfo f
  let some value := info.value? (allowOpaque := false) |
    throwError "`@[store_opt]` needs a definition, but `{f}` has no body"
  if info.isUnsafe || info.isPartial then
    throwError "`@[store_opt]` needs a safe, total definition, but `{f}` is not one"
  let env ← getEnv
  let implName := f ++ `storeOptImpl
  let eqName := f ++ `storeOptEq
  if env.contains implName || env.contains eqName then
    throwError "`@[store_opt]`: `{implName}` or `{eqName}` already exists"
  let rs := rules env
  if rs.isEmpty then
    throwError "`@[store_opt]`: no rule is registered; import the module with `store_opt_rule`"
  -- Open the binders, rewrite the body and build `∀ xs, f xs = impl xs` from the rewriting's
  -- proof, then abstract the binders with function extensionality.
  let found? ← (lambdaTelescope value fun xs body => do
    let fxs := mkAppN (mkConst f (info.levelParams.map mkLevelParam)) xs
    let body ← instantiateMVars (← zetaReduce body)
    let some (new, pf, used) ← rewrite rs body | do
      trace[store_opt] "{f}: no rule applies"
      return none
    trace[store_opt] "{f}: used {used}"
    let impl ← mkLambdaFVars xs new
    -- `f xs` and `body` are definitionally equal, which the kernel checks by unfolding `f`
    let mut pf ← mkExpectedTypeHint pf (← mkEq fxs new)
    for x in xs.reverse do
      pf ← mkFunExt (← mkLambdaFVars #[x] pf)
    return some (impl, pf) : MetaM _).run'
  let some (impl, eqProof) := found? | return
  let lvls := info.levelParams.map mkLevelParam
  addAndCompile <| .defnDecl {
    name := implName, levelParams := info.levelParams, type := info.type, value := impl
    hints := .abbrev, safety := .safe }
  let eqType ← (mkEq (mkConst f lvls) (mkConst implName lvls)).run'
  addDecl <| .thmDecl {
    name := eqName, levelParams := info.levelParams, type := eqType, value := eqProof }
  checkNoSorry eqName
  Compiler.CSimp.add eqName .global
  trace[store_opt] "{f}: registered `{eqName}`"

initialize registerBuiltinAttribute {
  name := `store_opt
  descr := "replace a definition by a proven faster equivalent in compiled code"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwError "`@[store_opt]` cannot be `local` or `scoped`"
    optimize decl
}

end FlatStore.StoreOpt

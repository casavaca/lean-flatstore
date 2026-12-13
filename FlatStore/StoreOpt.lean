import Lean

/-!
# `@[store_opt]`: a proven faster implementation for an ordinary definition

A definition tagged `@[store_opt]` keeps its body, its type and its callers. When its body, with
the named operations still visible, is an instance of a registered rule, the attribute

1. builds `f.storeOptImpl`, the same function with the rule's right-hand side in place of the
   matched call tree;
2. proves `f.storeOptEq : f = f.storeOptImpl` from the rule's theorem, and has the kernel check it;
3. registers that theorem with `csimp`, so code compiled afterwards calls `f.storeOptImpl`.

The logic never sees the replacement: `f` still unfolds to its original body.

The one rule shape so far is a push done twice, `src (src s a b) a c ↦ dst s a b c`, with the
theorem `∀ s a b c, dst s a b c = src (src s a b) a c`. It is stated by
`store_opt_rule src => dst by thm`, which sits in the module that knows the schema.

`set_option trace.store_opt true` reports what each tagged definition matched, or why it did not.
-/

open Lean Meta Elab

namespace FlatStore.StoreOpt

/-- `dst s a b c = src (src s a b) a c` for every argument, proved by `thm`. -/
structure Rule where
  src : Name
  dst : Name
  thm : Name
  deriving Inhabited

initialize ruleExt : SimplePersistentEnvExtension Rule (Array Rule) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
  }

initialize registerTraceClass `store_opt

/-- The rules in scope. -/
def rules (env : Environment) : Array Rule := ruleExt.getState env

/-- Whether `thm` proves `∀ s a b c, dst s a b c = src (src s a b) a c`, as the rule says. -/
private def checkRuleType (r : Rule) : MetaM Unit := do
  let info ← getConstInfo r.thm
  forallTelescope info.type fun xs body => do
    unless xs.size == 4 do
      throwError "rule theorem `{r.thm}` must take the four arguments `s a b c`"
    let [s, a, b, c] := xs.toList | unreachable!
    let expected ← mkEq (mkApp4 (mkConst r.dst) s a b c)
      (mkApp3 (mkConst r.src) (mkApp3 (mkConst r.src) s a b) a c)
    unless ← isDefEq body expected do
      throwError "rule theorem `{r.thm}` has type{indentExpr body}\nbut a rule `{r.src} => {r.dst}` \
        needs{indentExpr expected}"

/-- Rejects a theorem that depends on `sorryAx`. -/
private def checkNoSorry (thm : Name) : CoreM Unit := do
  let axs ← collectAxioms thm
  if axs.contains ``sorryAx then
    throwError "`{thm}` depends on `sorry`"

/-- `store_opt_rule src => dst by thm`: registers the rule that rewrites two pushes. -/
syntax (name := storeOptRule) "store_opt_rule " ident " => " ident " by " ident : command

open Command in
@[command_elab storeOptRule] def elabStoreOptRule : CommandElab
  | `(store_opt_rule $src => $dst by $thm) => do
    let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let dst ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo dst
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
    let r : Rule := { src, dst, thm }
    liftTermElabM <| checkRuleType r
    liftCoreM <| checkNoSorry thm
    modifyEnv (ruleExt.addEntry · r)
  | _ => throwUnsupportedSyntax

/-- The replacement for the complete result `e` of a definition, with the proof's rule: matches
`src (src s a b) a c` where the two sources are one local variable. -/
private def matchRule (r : Rule) (e : Expr) : Option (Array Expr) := do
  guard (e.isAppOfArity r.src 3)
  let inner := e.appFn!.appFn!.appArg!
  guard (inner.isAppOfArity r.src 3)
  let a := e.appFn!.appArg!
  let a' := inner.appFn!.appArg!
  guard (a.isFVar && a == a')
  some #[inner.appFn!.appFn!.appArg!, a, inner.appArg!, e.appArg!]

/-- Peels `mdata` and zeta-reduces the `let`s the body is built from. -/
private def normalize (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  return e.consumeMData

/-- Builds `f.storeOptImpl` and `f.storeOptEq` for `f` and registers the second with `csimp`,
or leaves everything alone when no rule matches. -/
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
  -- Open the binders, match the whole result, and build both the replacement function and the
  -- proof `∀ xs, f xs = impl xs`, which is the symmetry of the rule's theorem.
  let found? ← (lambdaTelescope value fun xs body => do
    let body ← normalize body
    for r in rs do
      if let some args := matchRule r body then
        trace[store_opt] "{f}: matched `{r.src}` twice, replacing with `{r.dst}`"
        let impl ← mkLambdaFVars xs (mkAppN (mkConst r.dst) args)
        let mut pf ← mkEqSymm (← mkAppM r.thm args)
        for x in xs.reverse do
          pf ← mkFunExt (← mkLambdaFVars #[x] pf)
        return some (impl, pf)
    trace[store_opt] "{f}: no rule matches"
    return none : MetaM _).run'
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

# Proof-directed optimization of ordinary Lean store code

**Status** — Implemented prototype for Lean `v4.37.0-rc1`, in `FlatStore/StoreOpt.lean`. The ring benchmark's builder uses it: `Bench/Workload.lean` registers the rule and tags `buildGenFrom`.

## Goal

Let users write a sequence of ordinary Lean operations, reason about that exact definition, and opt into a faster implementation for compiled callers. For every optimization applied, the kernel checks a Lean theorem equating the original function and the generated one before the compiler uses it.

## User experience

```lean
@[store_opt]
def two (s : Graph.Store) (a b c : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  s

def caller (s : Graph.Store) (a b c : N) : Graph.Store :=
  two s a b c          -- compiled as a call to two.storeOptImpl
```

The logical definition is unchanged: `two s a b c = genPushEdge (genPushEdge s a b) a c := rfl`. No custom monad, instruction list or runtime interpreter is involved. Ordinary `let x := e` binds a value directly, which is what lets the rewriting see the operations.

## Mechanism

1. **Rules.** A rule is a theorem `∀ xs, slow = fast`, read left to right as a `simp` lemma. `store_opt_rule thm` registers it. The `slow` side must be an application of a constant. The theorem must not depend on `sorryAx`. A rule is registered in the module that knows the schema; the library module imports nothing from `Bench` or `Test`.
2. **The attribute.** `@[store_opt]` runs after compilation. It opens the definition's binders and rewrites the body, with `simp` and only the registered rules, to a fixpoint. The rewriting applies anywhere in the body: the result, a `let`-bound value, an argument of a larger expression, the body of a `for` loop. A rule's output can feed another rule or the same rule, so a rule that fuses two pushes turns a chain of four into two fused pairs, and five into two pairs and a push.
3. **The replacement.** If nothing changed, the definition is left alone. Otherwise the attribute adds `f.storeOptImpl`, with the original type and the rewritten body, and `f.storeOptEq : f = f.storeOptImpl`. The proof is the rewriting's own proof term, abstracted over the binders by function extensionality. The kernel checks it against the original declaration, which unfolds `f` to its body.
4. **Registration.** Only after the kernel accepted the theorem and it was found free of `sorry` is it registered with `csimp`, so code compiled afterwards calls `f.storeOptImpl`. A failure leaves no active replacement.
5. **Diagnostics.** `set_option trace.store_opt true` reports the rules each tagged definition used, or that none applied. A declaration that is not a safe, total definition, or a name that already exists, is an error; a module with no rule registered is an error.

`csimp` rewrites a constant, not an expression, so the pass proves equality of the enclosing functions and lets `csimp` substitute the constant. Callers compiled **before** the attribute ran, and entry into an already compiled symbol, still use the original.

## The first rule

```lean
theorem genPushEdge2_rule (s : Graph.Store) (a b c : Ptr Graph.Kind.node) :
    genPushEdge (genPushEdge s a b) a c = genPushEdge2 s a b c
store_opt_rule genPushEdge2_rule
```

`genPushEdge2` checks the source once, reads the old head once, allocates both edges in order and writes the final head once. Its equation `genPushEdge2_eq` covers every store and every choice of handles, including a dead source, repeated destinations and self-loops. The matcher needs no liveness analysis: a pattern that does not match, such as pushes on different nodes, a second push that reads the original store, or an update in between, simply does not rewrite.

## Tests

`Bench/StoreOpt.lean` is the fixture, `Bench/StoreOptUse.lean` a caller in an importing module and `Bench/StoreOptNeg.lean` the negative cases. All are built by `lake build`.

| Case | Result |
|---|---|
| Two pushes: shadowing `let`s, direct nesting, an intermediate `let`, a self-loop | rewritten to one `genPushEdge2` |
| Four pushes, five pushes | two pairs; two pairs and a push |
| A pair inside a larger expression; a pair in a `for` body | rewritten |
| Different source variables, second push reads the original store, an update in between | no rule applies |
| Unannotated control with the same body | original two calls remain |
| Later caller in the same module, caller in an importing module | both call `storeOptImpl` in the generated C |
| A rule whose proof uses `sorry`; a theorem that is not an equation | refused, nothing registered |

`#print axioms` on a generated theorem gives `propext`, `Classical.choice`, `Quot.sound`.

## Results

One million nodes, full ring checksum `1500004500000`, 20 to 40 rounds interleaved on one core with `scripts/bench-cycles.sh`.

- With the same non-inlined helper around the two pushes in all three arms (`opt-control`, `opt-auto`, `opt-hand`): instructions 2.383e9, 2.223e9, 2.223e9; `build` 110, 96, 96 ms. The annotated arm matches the hand-fused one in instructions and in cycles within 0.2%.
- The published FlatStore row (`gen-proof`) builds with `@[store_opt]`: `build` 113.8 → 91.8 ms, process cycles 0.931e9 → 0.836e9, instructions 2.713e9 → 2.552e9.

## Not done

- A rule's orientation is not checked for loops: if one rule's `fast` side is another's `slow` side, the rewriting may not terminate.
- A rule is a single equation. A rule with side conditions (a liveness or ownership hypothesis) works only to the extent `simp` can discharge it; the owning store's pushes carry such proofs and have no rule yet.
- Combining two writes to the same field with `MemMap.set_set_self`, and recognizing a loop suitable for `newBatch`, which needs reasoning about dependencies, handle order and intermediate observations.

import Bench.Workload
import Bench.MonadRing
import Bench.Hand
import Test.OwnGraph

/-!
# The linearity check

A write that would copy a store's arrays turns a pass over `n` objects into `O(n²)` work without
failing anywhere, so this checks the shape of the curve: the ring workload at `n` and at `2n`,
where the total must grow by less than `3×`. A memory is an ordinary `Array Nat`, which the
runtime does not mark linear, so this is the only check there is.
-/

open Example

@[noinline] def once (variant : String) (n : Nat) : IO (Option Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← match variant with
    | "slotmap" =>
      let (ns, s) := buildSM .empty n
      let s := bumpAllSM s ns
      pure (sumAllSM s ns)
    | "direct" =>
      let (ns, s) := buildSM .empty n
      let s := bumpDirect s ns
      pure (sumDirect s ns)
    | "own" =>
      let (ns, u) := buildOwn n
      let u := bumpOwn u ns
      pure (sumOwn u ns)
    | "hand" =>
      let (ns, h) := handBuild n
      let h := handBump h ns
      pure (handSum h ns)
    | "monad" => pure (workloadGenM n)
    | _ => pure 0
  let t1 ← IO.monoNanosNow
  if r == 0 then return none else return some (t1 - t0)

def best (variant : String) (n reps : Nat) : IO Float := do
  let mut m : Nat := 0
  for _ in [:reps] do
    if let some t ← once variant n then
      if m == 0 || t < m then m := t
  return m.toFloat / 1000000.0

namespace Linear

def run (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 100000
  let reps := (args[1]?.bind (·.toNat?)).getD 4
  let mut bad := 0
  for variant in ["slotmap", "own", "direct", "hand", "monad"] do
    let t1 ← best variant n reps
    let t2 ← best variant (2 * n) reps
    let ratio := t2 / t1
    let ok := ratio < 3.0
    IO.println s!"{variant}: n={n} {t1} ms, n={2 * n} {t2} ms, ratio {ratio}\
{if ok then "" else "  TOO STEEP"}"
    if !ok then bad := bad + 1
  if bad == 0 then
    IO.println "ok: every variant grows by less than 3x when n doubles"
    return 0
  else
    IO.eprintln s!"{bad} variants grow too steeply"
    return 1

end Linear

def main (args : List String) : IO UInt32 := Linear.run args

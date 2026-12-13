import Bench.Workload

/-! Fixture for `@[store_opt]`: what it matches, what it leaves alone, and that the logic still
sees the original body. -/

namespace Example
open FlatStore in
abbrev N := Ptr Macro.Graph.Kind.node
open FlatStore Macro


set_option trace.store_opt true

/-- The user's definition. -/
@[store_opt]
def two (s : Graph.Store) (a b c : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  s

example (s : Graph.Store) (a b c : N) : two s a b c = genPushEdge (genPushEdge s a b) a c := rfl

#print axioms two.storeOptEq

/-- Direct nesting, distinct binder names. -/
@[store_opt]
def nested (g : Graph.Store) (x y z : N) : Graph.Store :=
  genPushEdge (genPushEdge g x z) x y

/-- An intermediate store bound by `let`, destinations repeated and a self-loop. -/
@[store_opt]
def selfLoop (s : Graph.Store) (a b : N) : Graph.Store :=
  let t := genPushEdge s a a
  genPushEdge t a b

-- No match: different source variables.
@[store_opt]
def diffSrc (s : Graph.Store) (a b c : N) : Graph.Store :=
  genPushEdge (genPushEdge s a b) b c

-- No match: the second push reads the original store.
@[store_opt]
def origStore (s : Graph.Store) (a b c : N) : Graph.Store :=
  let _t := genPushEdge s a b
  genPushEdge s a c

-- No match: an update in between.
@[store_opt]
def between (s : Graph.Store) (a b c : N) : Graph.Store :=
  genPushEdge (Graph.node.setFirstEdge (genPushEdge s a b) a (Graph.node.firstEdge s a)) a c

/-! Generality: the rule is a rewrite, so it applies in a chain, inside a larger expression and in
the body of a loop. -/

/-- Four pushes become two fused pairs. -/
@[store_opt]
def four (s : Graph.Store) (a b c d e : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  let s := genPushEdge s a d
  genPushEdge s a e

/-- Five: two pairs and a single push. -/
@[store_opt]
def five (s : Graph.Store) (a b c d e f : N) : Graph.Store :=
  genPushEdge (genPushEdge (genPushEdge (genPushEdge (genPushEdge s a b) a c) a d) a e) a f

/-- Not the whole result: a pair of pushes is one argument of a larger expression. -/
@[store_opt]
def inside (s : Graph.Store) (a b c : N) : Graph.Store :=
  Graph.node.setFirstEdge (genPushEdge (genPushEdge s a b) a c) a (Graph.node.firstEdge s a)

/-- The body of a loop. -/
@[store_opt]
def loop (s : Graph.Store) (ns : Array N) : Graph.Store := Id.run do
  let mut s := s
  for i in [:ns.size] do
    s := genPushEdge s ns[i]! ns[0]!
    s := genPushEdge s ns[i]! ns[1]!
  return s

/-- Unannotated control with the same body. -/
def control (s : Graph.Store) (a b c : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  s

/-- A later caller in the same module. -/
@[noinline] def caller (s : Graph.Store) (a b c : N) : Graph.Store := two s a b c
@[noinline] def callerControl (s : Graph.Store) (a b c : N) : Graph.Store := control s a b c

/-! The benchmark's three arms. The same named helper sits around the two pushes in each, and none
of them is inlined, so the arms differ only in what the helper's body does. -/

@[noinline] def pushTwoControl (s : Graph.Store) (a b c : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  s

@[store_opt, noinline] def pushTwoOpt (s : Graph.Store) (a b c : N) : Graph.Store :=
  let s := genPushEdge s a b
  let s := genPushEdge s a c
  s

@[noinline] def pushTwoHand (s : Graph.Store) (a b c : N) : Graph.Store :=
  genPushEdge2 s a b c

/-- `buildGenFrom`'s ring, with the two pushes of a node in a helper. The three copies differ in
the helper only. -/
def buildOptControl (n : Nat) : Array N × Graph.Store := Id.run do
  let (ns, s₁) := Graph.node.newBatch (Graph.Store.withCapacity (node := n) (edge := 2 * n)) n
    (fun i => i.toUInt32) (fun _ => .nil)
  let mut s := s₁
  for i in [:n] do
    s := pushTwoControl s ns[i]! ns[(i + 1) % n]! ns[(i + n / 2) % n]!
  return (ns, s)

def buildOptOpt (n : Nat) : Array N × Graph.Store := Id.run do
  let (ns, s₁) := Graph.node.newBatch (Graph.Store.withCapacity (node := n) (edge := 2 * n)) n
    (fun i => i.toUInt32) (fun _ => .nil)
  let mut s := s₁
  for i in [:n] do
    s := pushTwoOpt s ns[i]! ns[(i + 1) % n]! ns[(i + n / 2) % n]!
  return (ns, s)

def buildOptHand (n : Nat) : Array N × Graph.Store := Id.run do
  let (ns, s₁) := Graph.node.newBatch (Graph.Store.withCapacity (node := n) (edge := 2 * n)) n
    (fun i => i.toUInt32) (fun _ => .nil)
  let mut s := s₁
  for i in [:n] do
    s := pushTwoHand s ns[i]! ns[(i + 1) % n]! ns[(i + n / 2) % n]!
  return (ns, s)

theorem pushTwoOpt_eq_control : pushTwoOpt = pushTwoControl := rfl

end Example

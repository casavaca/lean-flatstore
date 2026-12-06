import Bench.Workload
import Bench.MemRing
import Bench.MemOwnRing
import Bench.MemRing32
import Bench.Hand
import Test.OwnGraph

/-!
# Benchmark driver

`bench VARIANT [N] [REPS]` runs one variant `REPS` times in this process and prints the time of
each run, split into phases for the ring workload. Run each variant in its own process: a variant
that runs after another one in the same process starts with memory the first one already mapped
and freed, and is measured faster than it is. The first run of a process pays for mapping fresh
memory; later runs reuse it.

Ring variants (phases `build`, `bump`, `sum`, `free`): `slotmap`, `gen`, `own`, `own-gen`, `hashmap`, `hand`,
`model`, `direct`, `mem`, `mem-direct`, `mem-own`. `mem` and `mem-direct` are the one-definition slot map of
`Bytestore/MemPrim/`, written the same way as `slotmap` and `direct`. `own` is the slot map with the edge list owned, walked through `LivePtr` with
no liveness check; `direct` is the plain slot map with the same tail-recursive traversal, so that
the two differ only in the checks.
Hot variants (one phase): `hot-slotmap`, `hot-hashmap`, `hot-hand`. Free and allocate in batches:
`churn-slotmap`. Memory layer alone: `words`.
-/

open Example Bytestore

/-- Each phase is a function that is not inlined, so that its work happens between the two clock
readings around the call. -/
@[noinline] def runBuildSM (n : Nat) : IO (Array Node × SlotMap Kind) := pure (buildSM .empty n)
@[noinline] def runBumpSM (s : SlotMap Kind) (ns : Array Node) : IO (SlotMap Kind) :=
  pure (bumpAllSM s ns)
@[noinline] def runSumSM (s : @& SlotMap Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumAllSM s ns)

@[noinline] def runBumpDirect (s : SlotMap Kind) (ns : Array Node) : IO (SlotMap Kind) :=
  pure (bumpDirect s ns)
@[noinline] def runSumDirect (s : @& SlotMap Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumDirect s ns)

@[noinline] def runBuildMem (n : Nat) : IO (Array Node × MemPrim.Store Kind) :=
  pure (buildMem MemPrim.Store.empty n)
@[noinline] def runBumpMem (s : MemPrim.Store Kind) (ns : Array Node) :
    IO (MemPrim.Store Kind) := pure (bumpAllMem s ns)
@[noinline] def runSumMem (s : @& MemPrim.Store Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumAllMem s ns)

@[noinline] def runBumpMemDirect (s : MemPrim.Store Kind) (ns : Array Node) :
    IO (MemPrim.Store Kind) := pure (bumpMemDirect s ns)
@[noinline] def runSumMemDirect (s : @& MemPrim.Store Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumMemDirect s ns)

@[noinline] def runBuild32 (n : Nat) : IO (Array Node × MemPrim.Store32 Kind) :=
  pure (build32 n)
@[noinline] def runBump32 (s : MemPrim.Store32 Kind) (ns : Array Node) :
    IO (MemPrim.Store32 Kind) := pure (bumpAll32 s ns)
@[noinline] def runSum32 (s : @& MemPrim.Store32 Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumAll32 s ns)

@[noinline] def runBuild32G (n : Nat) : IO (Array Node × MemPrim.Store32 Kind) :=
  pure (build32G n)

@[noinline] def runBump32S (s : MemPrim.Store32 Kind) (ns : Array Node) :
    IO (MemPrim.Store32 Kind) := pure (bumpAll32S s ns)

@[noinline] def runBuild32U (n : Nat) : IO (Array Node × MemPrim.Store32 Kind) :=
  pure (build32U n)
@[noinline] def runBump32U (s : MemPrim.Store32 Kind) (ns : Array Node) :
    IO (MemPrim.Store32 Kind) := pure (bumpAll32U s ns)

@[noinline] def runBuildMemOwn (n : Nat) : IO (Array ONode × MemPrim.OwnMap OKind) :=
  pure (buildMemOwn n)
@[noinline] def runBumpMemOwn (u : MemPrim.OwnMap OKind) (ns : Array ONode) :
    IO (MemPrim.OwnMap OKind) := pure (bumpMemOwn u ns)
@[noinline] def runSumMemOwn (u : @& MemPrim.OwnMap OKind) (ns : @& Array ONode) : IO UInt64 :=
  pure (sumMemOwn u ns)

@[noinline] def runBuildOwn (n : Nat) : IO (Array ONode × OwnMap OKind) := pure (buildOwn n)
@[noinline] def runBumpOwn (u : OwnMap OKind) (ns : Array ONode) : IO (OwnMap OKind) :=
  pure (bumpOwn u ns)
@[noinline] def runSumOwn (u : @& OwnMap OKind) (ns : @& Array ONode) : IO UInt64 :=
  pure (sumOwn u ns)

@[noinline] def runBuildHM (n : Nat) : IO (Array Nat × HGraph) := pure (buildHM n)
@[noinline] def runBumpHM (g : HGraph) (ns : Array Nat) : IO HGraph := pure (bumpAllHM g ns)
@[noinline] def runSumHM (g : @& HGraph) (ns : @& Array Nat) : IO UInt64 := pure (sumAllHM g ns)

@[noinline] def runBuildHand (n : Nat) : IO (Array UInt64 × Hand) := pure (handBuild n)
@[noinline] def runBumpHand (h : Hand) (ns : Array UInt64) : IO Hand := pure (handBump h ns)
@[noinline] def runSumHand (h : @& Hand) (ns : @& Array UInt64) : IO UInt64 := pure (handSum h ns)

@[noinline] def runBuildModel (n : Nat) : IO (Array Node × Model Kind) := pure (buildG Ops.empty n)
@[noinline] def runBumpModel (s : Model Kind) (ns : Array Node) : IO (Model Kind) :=
  pure (bumpAllG s ns)
@[noinline] def runSumModel (s : @& Model Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumAllG s ns)

/-- Drops its arguments, so that freeing them is timed as its own phase. -/
@[noinline] def runBuildGen (n : Nat) : IO (Array (Ptr Macro.GKind.node) × Macro.GKind.Store) :=
  pure (buildGen n)
@[noinline] def runBumpGen (s : Macro.GKind.Store) (ns : Array (Ptr Macro.GKind.node)) :
    IO Macro.GKind.Store := pure (bumpGen s ns)
@[noinline] def runSumGen (s : @& Macro.GKind.Store) (ns : @& Array (Ptr Macro.GKind.node)) :
    IO UInt64 := pure (sumGen s ns)

@[noinline] def runBuildOwnGen (n : Nat) :
    IO (Array (Ptr Macro.OGKind.node) × Macro.OGKind.OStore) := pure (buildOwnGen n)
@[noinline] def runBumpOwnGen (s : Macro.OGKind.OStore) (ns : Array (Ptr Macro.OGKind.node)) :
    IO Macro.OGKind.OStore := pure (bumpOwnGen s ns)
@[noinline] def runSumOwnGen (s : @& Macro.OGKind.OStore)
    (ns : @& Array (Ptr Macro.OGKind.node)) : IO UInt64 := pure (sumOwnGen s ns)

@[noinline] def release {α β : Type} (_ : α) (_ : β) : IO Unit := pure ()

@[noinline] def runOne (f : Nat → UInt64) (n : Nat) : IO UInt64 := pure (f n)

def ms (t0 t1 : Nat) : String :=
  let us := (t1 - t0) / 1000
  s!"{us / 1000}.{us % 1000 / 100}"

/-- One run of a ring variant: the five clock readings and the checksum. -/
def ring (variant : String) (n : Nat) : IO (Option (Array Nat × UInt64)) := do
  let t0 ← IO.monoNanosNow
  match variant with
  | "slotmap" =>
    let (ns, s) ← runBuildSM n
    let t1 ← IO.monoNanosNow
    let s ← runBumpSM s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumSM s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem32g" =>
    let (ns, s) ← runBuild32G n
    let t1 ← IO.monoNanosNow
    let s ← runBump32S s ns
    let t2 ← IO.monoNanosNow
    let r ← runSum32 s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem32s" =>
    let (ns, s) ← runBuild32 n
    let t1 ← IO.monoNanosNow
    let s ← runBump32S s ns
    let t2 ← IO.monoNanosNow
    let r ← runSum32 s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem32u" =>
    let (ns, s) ← runBuild32U n
    let t1 ← IO.monoNanosNow
    let s ← runBump32U s ns
    let t2 ← IO.monoNanosNow
    let r ← runSum32 s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem32" =>
    let (ns, s) ← runBuild32 n
    let t1 ← IO.monoNanosNow
    let s ← runBump32 s ns
    let t2 ← IO.monoNanosNow
    let r ← runSum32 s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem-own" =>
    let (ns, u) ← runBuildMemOwn n
    let t1 ← IO.monoNanosNow
    let u ← runBumpMemOwn u ns
    let t2 ← IO.monoNanosNow
    let r ← runSumMemOwn u ns
    let t3 ← IO.monoNanosNow
    release u ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem" =>
    let (ns, s) ← runBuildMem n
    let t1 ← IO.monoNanosNow
    let s ← runBumpMem s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumMem s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "mem-direct" =>
    let (ns, s) ← runBuildMem n
    let t1 ← IO.monoNanosNow
    let s ← runBumpMemDirect s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumMemDirect s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "direct" =>
    let (ns, s) ← runBuildSM n
    let t1 ← IO.monoNanosNow
    let s ← runBumpDirect s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumDirect s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "own-gen" =>
    let (ns, s) ← runBuildOwnGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpOwnGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumOwnGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "own" =>
    let (ns, u) ← runBuildOwn n
    let t1 ← IO.monoNanosNow
    let u ← runBumpOwn u ns
    let t2 ← IO.monoNanosNow
    let r ← runSumOwn u ns
    let t3 ← IO.monoNanosNow
    release u ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "hashmap" =>
    let (ns, g) ← runBuildHM n
    let t1 ← IO.monoNanosNow
    let g ← runBumpHM g ns
    let t2 ← IO.monoNanosNow
    let r ← runSumHM g ns
    let t3 ← IO.monoNanosNow
    release g ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "hand" =>
    let (ns, h) ← runBuildHand n
    let t1 ← IO.monoNanosNow
    let h ← runBumpHand h ns
    let t2 ← IO.monoNanosNow
    let r ← runSumHand h ns
    let t3 ← IO.monoNanosNow
    release h ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "model" =>
    let (ns, s) ← runBuildModel n
    let t1 ← IO.monoNanosNow
    let s ← runBumpModel s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumModel s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | _ => return none

def single (variant : String) : Option (Nat → UInt64) :=
  match variant with
  | "hot-slotmap" => some hotSM
  | "hot-hashmap" => some hotHM
  | "hot-hand" => some handHot
  | "churn-slotmap" => some churnSM
  | "words" => some wordsOnly
  | _ => none

def main (args : List String) : IO UInt32 := do
  let variant := args[0]?.getD "slotmap"
  let n := (args[1]?.bind (·.toNat?)).getD 100000
  let reps := (args[2]?.bind (·.toNat?)).getD 1
  for i in [:reps] do
    if let some (ts, r) ← ring variant n then
      IO.println s!"{variant} n={n} run {i}: total {ms ts[0]! ts[4]!} ms  build {ms ts[0]! ts[1]!}  bump {ms ts[1]! ts[2]!}  sum {ms ts[2]! ts[3]!}  free {ms ts[3]! ts[4]!}  (checksum {r})"
    else if let some f := single variant then
      let t0 ← IO.monoNanosNow
      let r ← runOne f n
      let t1 ← IO.monoNanosNow
      IO.println s!"{variant} n={n} run {i}: total {ms t0 t1} ms  (checksum {r})"
    else
      IO.eprintln s!"unknown variant {variant}"
      return 2
  return 0

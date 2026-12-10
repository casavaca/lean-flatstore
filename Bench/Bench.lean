import Bench.Workload
import Bench.Hand
import Test.OwnGraph

/-!
# Benchmark driver

`bench VARIANT [N] [REPS]` runs one variant `REPS` times in this process and prints the time of
each run, split into phases for the ring workload. Run each variant in its own process: a variant
that runs after another one in the same process starts with memory the first one already mapped
and freed, and is measured faster than it is. The first run of a process pays for mapping fresh
memory; later runs reuse it.

Ring variants (phases `build`, `bump`, `sum`, `free`): `slotmap`, `own`, `gen`, `own-gen`,
`hashmap`, `hashmap-grow`, `arrayidx`, `arrayidx2`, `hand`, `model`, `direct`, and the `gen-*` ones
listed below.
`slotmap` is the store written
against its generic API and `gen` the one `slot_schema` emits, which is the same store reached
through typed accessors; `own` and `own-gen` are their owning counterparts, where the edge list is
owned and walked through a proof the caller already holds, with no liveness check. `hand`,
`hashmap`, `arrayidx` and `direct` are the baselines: `arrayidx` is what a user writes without
this library, records in an `Array` under `Nat` indices with no freeing and no liveness, and
`direct` is the generic store walked by the tail recursion `own` uses, with the liveness checks. `arrayidx2` is that same
baseline with its two reading phases written as tail recursions instead of nested `for`s, which is
the shape every store variant but `slotmap` has; it is the one to compare a phase against, because `arrayidx`'s
own loops box their accumulator once per step and that cost is the baseline's and not the store's.
`hashmap` reserves both of its maps for the `n` nodes and `2n` edges the ring will hold, the way
`arrayidx` reserves its `Array`; `hashmap-grow` is the same workload from maps at the default
capacity, and is the probe that prices the rehashing.

The generated store again, with `bump` and `sum` written other ways; `build` is `gen`'s in all of
them. `gen` itself walks an edge list by a hand-written tail recursion with `get2` and
`modifyLabel`.
- `gen-for`: a nested `for` with a cursor the user keeps, one getter per field and `setLabel`,
  which is how `hashmap` and `arrayidx` are written.
- `gen-for2`: `gen-for` with `get2` and `modifyLabel`.
- `gen-iter`: `for` over the generated `walkNext` to read, and over `walkNextM` in `StateM` to
  write; the proof the walk hands over is ignored.
- `gen-itermod`: `gen-iter` with `modifyLabel` in the writing body.
- `gen-fold`: `walkNext` to read and the generated `foldNext` to write, the proof ignored.
- `gen-proof`: `walkNext` and `foldNext` with the proof used, so `dst` is read by `dstU` without
  a second liveness test; the write is `label` and `setLabel`.
- `gen-proofmod`: `gen-proof` with `modifyLabel` for the write.

`own-gen` builds its ring with the generated `pushFirstEdge`, which puts a new edge at the head of
an owned list in one pass. `own-gen3` is `own-gen` with the push written as the three steps it
equals, `takeFirstEdge`, `newIntoFirstEdge` and `putNext`.

Variants that run `build` alone and report a checksum of 0, for pricing what a push costs by
difference: `b-gen` and `b-own-gen` build the whole ring; `-1e` hangs one edge per node, so every
push finds the list empty; `-0e` only allocates the nodes. `b-own-gen3` and `b-own-gen3-1e` are the
same for the three-step push.

`startup` does nothing between its clock readings and reports a checksum of 0, so a process that
runs it counts the Lean runtime's start and teardown and no workload. `scripts/bench-cycles.sh`
runs it once a round and subtracts it, because that fixed cost is the same at every `n` and pushes
every ratio towards 1.

Hot variants (one phase): `hot-slotmap`, `hot-hashmap`, `hot-hand`. Free and allocate in batches:
`churn-slotmap`. Memory layer alone: `words`.
-/

open Example FlatStore FlatStore.MemPrim

/-- Each phase is a function that is not inlined, so that its work happens between the two clock
readings around the call. -/
@[noinline] def runBuildSM (n : Nat) : IO (Array Node × MemMap Kind) := pure (buildSM .empty n)
@[noinline] def runBumpSM (s : MemMap Kind) (ns : Array Node) : IO (MemMap Kind) :=
  pure (bumpAllSM s ns)
@[noinline] def runSumSM (s : @& MemMap Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumAllSM s ns)

@[noinline] def runBumpDirect (s : MemMap Kind) (ns : Array Node) : IO (MemMap Kind) :=
  pure (bumpDirect s ns)
@[noinline] def runSumDirect (s : @& MemMap Kind) (ns : @& Array Node) : IO UInt64 :=
  pure (sumDirect s ns)

@[noinline] def runBuildOwn (n : Nat) : IO (Array ONode × OwnMap OKind) := pure (buildOwn n)
@[noinline] def runBumpOwn (u : OwnMap OKind) (ns : Array ONode) : IO (OwnMap OKind) :=
  pure (bumpOwn u ns)
@[noinline] def runSumOwn (u : @& OwnMap OKind) (ns : @& Array ONode) : IO UInt64 :=
  pure (sumOwn u ns)

@[noinline] def runBuildAI (n : Nat) : IO (Array Nat × AGraph) := pure (buildAI n)
@[noinline] def runBumpAI (g : AGraph) (ns : Array Nat) : IO AGraph := pure (bumpAllAI g ns)
@[noinline] def runSumAI (g : @& AGraph) (ns : @& Array Nat) : IO UInt64 := pure (sumAllAI g ns)

@[noinline] def runBuildHM (n : Nat) : IO (Array Nat × HGraph) := pure (buildHM n)
@[noinline] def runBuildHMGrow (n : Nat) : IO (Array Nat × HGraph) := pure (buildHMGrow n)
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

@[noinline] def runBuildGen (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGen n)
@[noinline] def runBumpGen (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGen s ns)
@[noinline] def runSumGen (s : @& Macro.Graph.Store) (ns : @& Array (Ptr Macro.Graph.Kind.node)) :
    IO UInt64 := pure (sumGen s ns)

@[noinline] def runBumpGenFor (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenFor s ns)
@[noinline] def runSumGenFor (s : @& Macro.Graph.Store) (ns : @& Array (Ptr Macro.Graph.Kind.node)) :
    IO UInt64 := pure (sumGenFor s ns)

@[noinline] def runBumpGenFor2 (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenFor2 s ns)
@[noinline] def runSumGenFor2 (s : @& Macro.Graph.Store) (ns : @& Array (Ptr Macro.Graph.Kind.node)) :
    IO UInt64 := pure (sumGenFor2 s ns)

@[noinline] def runBumpGenIter (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenIter s ns)
@[noinline] def runSumGenIter (s : @& Macro.Graph.Store) (ns : @& Array (Ptr Macro.Graph.Kind.node)) :
    IO UInt64 := pure (sumGenIter s ns)

@[noinline] def runBumpGenIterMod (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenIterMod s ns)
@[noinline] def runBumpGenFold (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenFold s ns)

@[noinline] def runSumGenProof (s : @& Macro.Graph.Store) (ns : @& Array (Ptr Macro.Graph.Kind.node)) :
    IO UInt64 := pure (sumGenProof s ns)
@[noinline] def runBumpGenProof (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenProof s ns)
@[noinline] def runBumpGenProofMod (s : Macro.Graph.Store) (ns : Array (Ptr Macro.Graph.Kind.node)) :
    IO Macro.Graph.Store := pure (bumpGenProofMod s ns)

@[noinline] def runBuildOwnGen (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen n)
@[noinline] def runBumpOwnGen (s : Macro.OwnGraph.Store)
    (ns : Array (Ptr Macro.OwnGraph.Kind.node)) :
    IO Macro.OwnGraph.Store := pure (bumpOwnGen s ns)
@[noinline] def runSumOwnGen (s : @& Macro.OwnGraph.Store)
    (ns : @& Array (Ptr Macro.OwnGraph.Kind.node)) : IO UInt64 := pure (sumOwnGen s ns)

@[noinline] def runBumpAI2 (g : AGraph) (ns : Array Nat) : IO AGraph := pure (bumpAI2 g ns)
@[noinline] def runSumAI2 (g : @& AGraph) (ns : @& Array Nat) : IO UInt64 := pure (sumAI2 g ns)

/-! The `build`-only runners the `b-*` variants use. -/
@[noinline] def runBuildGen0e (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGen0e n)
@[noinline] def runBuildGen1e (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGen1e n)
@[noinline] def runBuildOwnGen0e (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen0e n)
@[noinline] def runBuildOwnGen1e (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen1e n)
@[noinline] def runBuildOwnGen3 (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen3 n)
@[noinline] def runBuildOwnGen3_1e (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) :=
  pure (buildOwnGen3_1e n)

/-- Frees the whole structure, and nothing else, between two clock readings.

It takes both of its arguments as owned values and really consumes them -- they are put into a
reference which is then cleared -- so the compiler cannot drop the parameters and the `lean_dec`
that walks the store and the node array runs *inside* this call. A version that ignored its
arguments was compiled to a call with no arguments at all, and then the whole release happened
right after the last read of each value, which put it inside the `sum` phase: the `free` column
read 0.0 and `sum` carried the cost of freeing about 3n objects. The two extra allocations here are
once per run, not per object. -/
@[noinline] def release {α β : Type} (a : α) (b : β) : IO Unit := do
  let r ← IO.mkRef (some (a, b))
  r.set none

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
  | "gen-for" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenFor s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenFor s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-for2" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenFor2 s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenFor2 s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-iter" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenIter s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenIter s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-itermod" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenIterMod s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenIter s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-fold" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenFold s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenIter s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-proof" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenProof s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenProof s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "gen-proofmod" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGenProofMod s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGenProof s ns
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
  | "own-gen3" =>
    let (ns, s) ← runBuildOwnGen3 n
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
  | "arrayidx" =>
    let (ns, g) ← runBuildAI n
    let t1 ← IO.monoNanosNow
    let g ← runBumpAI g ns
    let t2 ← IO.monoNanosNow
    let r ← runSumAI g ns
    let t3 ← IO.monoNanosNow
    release g ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "arrayidx2" =>
    let (ns, g) ← runBuildAI n
    let t1 ← IO.monoNanosNow
    let g ← runBumpAI2 g ns
    let t2 ← IO.monoNanosNow
    let r ← runSumAI2 g ns
    let t3 ← IO.monoNanosNow
    release g ns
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
  | "hashmap-grow" =>
    let (ns, g) ← runBuildHMGrow n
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
  | "b-gen" =>
    let (ns, s) ← runBuildGen n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-gen-1e" =>
    let (ns, s) ← runBuildGen1e n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-gen-0e" =>
    let (ns, s) ← runBuildGen0e n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-own-gen" =>
    let (ns, s) ← runBuildOwnGen n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-own-gen-1e" =>
    let (ns, s) ← runBuildOwnGen1e n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-own-gen-0e" =>
    let (ns, s) ← runBuildOwnGen0e n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-own-gen3" =>
    let (ns, s) ← runBuildOwnGen3 n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "b-own-gen3-1e" =>
    let (ns, s) ← runBuildOwnGen3_1e n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
  | "startup" =>
    -- Nothing at all, so that a process running this one counts the Lean runtime's start and
    -- teardown and no workload. Its checksum is 0, which keeps it out of the checksum comparison.
    let t1 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t1], 0)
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

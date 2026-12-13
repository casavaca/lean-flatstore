import Bench.Workload
import Bench.StoreOpt
import Bench.Churn
import Bench.Hand
import Test.OwnGraph

/-!
# Benchmark driver

`bench VARIANT [N] [REPS]` runs one variant `REPS` times in this process and prints the time of
each run, split into phases for the ring and churn workloads. Run each variant in its own process:
a variant that runs after another one in the same process starts with memory the first one already
mapped and freed, and is measured faster than it is. The first run of a process pays for mapping
fresh memory; later runs reuse it.

There are two workloads. The **ring** builds a graph, writes it, reads it and drops it, and never
frees an object while it runs; its phases are `build`, `bump`, `sum`, `free`. The **churn**
workload (`Bench/Churn.lean`) inserts, deletes, reuses slots and reads stale handles, in nine
phases. A line of either carries its phase times and a checksum; a churn line also carries
`group=`, which is what `scripts/bench-cycles.sh` compares checksums within. A line with no
`group=` is the ring's.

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

Every store variant reserves its `build` the same way, through `withCapacity`: `n` nodes and `2n`
edges, which is what the ring holds. `gen-proof-grow` is the probe for that one, the same
contestant from a store that was never asked for room, so its memories double as they fill.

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
- `gen-proof-grow`: `gen-proof` from a store with no room reserved; the probe for the reservation,
  and the only ring variant of this library that does not reserve.

`own-gen` builds its ring with the generated `pushFirstEdge`, which puts a new edge at the head of
an owned list in one pass. `own-gen3` is `own-gen` with the push written as the three steps it
equals, `takeFirstEdge`, `newIntoFirstEdge` and `putNext`. `own-gen-grow` is the reservation probe
for the owning store, as `gen-proof-grow` is for the plain one.

Variants that run `build` alone and report a checksum of 0, for pricing what a push costs by
difference: `b-gen` and `b-own-gen` build the whole ring; `-1e` hangs one edge per node, so every
push finds the list empty; `-0e` only allocates the nodes. `b-own-gen3` and `b-own-gen3-1e` are the
same for the three-step push.

`startup` does nothing between its clock readings and reports a checksum of 0, so a process that
runs it counts the Lean runtime's start and teardown and no workload. `scripts/bench-cycles.sh`
runs it once a round and subtracts it, because that fixed cost is the same at every `n` and pushes
every ratio towards 1.

Hot variants (one phase): `hot-slotmap`, `hot-hashmap`, `hot-hand`. Memory layer alone: `words`.

`churn-slotmap` is **superseded** by the churn workload below and is kept because `docs/` quotes
its name: it frees and allocates 64 consecutive slots in batches, which fragments nothing, has no
opponent and reads no stale handle.

## The churn workload

`churn-gen`, `churn-hashmap`, `churn-arena`, `churn-tomb`, `churn-null` — this library, a
`Std.HashMap` with an id counter, a generational arena written by hand, an `Array (Option Rec)`
that writes a tombstone and never reuses a slot, and the driver with every store operation taken
out. The nine phases are `prep`, `fill`, `read`, `delete`, `stale`, `refill`, `mixed`, `scan`,
`drop`, in that order, and `Bench/Churn.lean` says what each does and why.

Every contestant reserves what it will hold in the `prep` phase: the arenas their arrays,
`churn-hashmap` its map, and this library's two its store, for the `n` objects the live set never
exceeds. `churn-gen-grow` is the probe for that one -- `churn-gen` with the store never asked for
room -- and it is not a contestant, though its checksum is the contestants'.

Each structure is there twice, once as its user first writes it and once tuned, so that the
comparison is not a tuned version of one against a naive version of another. The naive tier is
`churn-gen-naive` (this library through the API `docs/slotmap/README.md` shows, with no `get2` and
no proof reused across two reads) and `churn-arena-rec` (the arena holding a record per slot, the
way it was written before `d3e2252`); `churn-hashmap` and `churn-tomb` are naive as they stand. The
tuned tier is `churn-gen`, `churn-hashmap-pack` (both fields packed into one `Nat`),
`churn-arena2l` and `churn-arena1l` (the arena's payload interleaved, two cache lines a probe and
one) and `churn-tomb-flat` (the tombstone array with no `Option` and no record). `Bench/Churn.lean`
says what each variant's one difference from its pair is.

`churn-X-p<k>` runs the first `k` phases and then leaves the process **without tearing anything
down**, so that `instructions(p k) - instructions(p (k-1))` is phase `k` and not phase `k` plus the
difference between two teardowns. `-p0` runs no phase and is the floor. Those are diagnostics; the
rows to publish are the ones with no suffix, which end with the real `drop` phase.
-/

open Example FlatStore FlatStore.MemPrim

/-- Each phase is a function that is not inlined, so that its work happens between the two clock
readings around the call.

This one also asks the hand-written schema's store for room for the `n` nodes and `2n` edges the
ring holds. There is no `slot_schema` to generate a `withCapacity` for that schema, so the generic
entry is called as it stands: one entry per size class, with the count of the kinds in it. -/
@[noinline] def runBuildSM (n : Nat) : IO (Array Node × MemMap Kind) :=
  pure (buildSM (.withCapacity [(Kind.node, n), (Kind.edge, 2 * n)]) n)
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
@[noinline] def runBuildGenGrow (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGenGrow n)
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
@[noinline] def runBuildOwnGenGrow (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGenGrow n)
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
@[noinline] def runBuildGen0eBatch (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGen0eBatch n)
@[noinline] def runBuildGenPair (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGenPair n)
@[noinline] def runBuildOptControl (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildOptControl n)
@[noinline] def runBuildOptOpt (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildOptOpt n)
@[noinline] def runBuildOptHand (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildOptHand n)
@[noinline] def runBuildGen1e (n : Nat) :
    IO (Array (Ptr Macro.Graph.Kind.node) × Macro.Graph.Store) := pure (buildGen1e n)
@[noinline] def runBuildOwnGen0e (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen0e n)
@[noinline] def runBuildOwnGen1e (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen1e n)
@[noinline] def runBuildOwnGen3 (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen3 n)
@[noinline] def runBuildOwnGen2 (n : Nat) :
    IO (Array (Ptr Macro.OwnGraph.Kind.node) × Macro.OwnGraph.Store) := pure (buildOwnGen2 n)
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
once per run, not per object.

Keep the structure on the `mkRef` side and the scalar on the `set` side. `IO.mkRef` is `ST.mkRef`
is the `lean_st_mk_ref` extern, which stores what it is handed and marks nothing, while the
`lean_st_ref_swap` that `IO.Ref.set` compiles to does call `lean_mark_mt` on the value it stores --
a recursive walk of that value's whole object graph -- and what `set` is handed here is `none`. A
reference created empty and then filled with the structure is the spelling to stay away from: it
would risk putting a walk of the live set, which has nothing to do with freeing, inside the `free`
and `drop` columns.

Measured, because `perf report` on a `bench` run reads otherwise -- `lean_mark_mt` is 1.1% of
`churn-gen` and 1.5% of `arrayidx`, which looks like the whole of their teardown:

* under callgrind `lean_mark_mt` is 32,691,127 instructions in `churn-gen` at n = 10⁵, the same
  32,691,127 at n = 3·10⁵, and the same number again in `startup`, which runs no workload. It is
  the module initialization marking what it initializes, reached from `lean_st_ref_put`, and it is
  that same constant whatever this function does.
* a standalone probe that builds a 10⁶-node graph of 3·10⁶ heap objects and then releases it runs
  546.028e6 instructions whether it hands both values to a `release` shaped like this one, to one
  that pushes each into a one-element array instead, or to one that ignores them and so has them
  freed before the call -- equal to within 1.2e3. This shape costs nothing per object.
* the `drop` phase of `churn-gen` at n = 10⁶ is 36.0e6 instructions, `churn-gen-p9` minus `-p8`,
  and that is the `lean_dec` and nothing else. -/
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
  | "gen-pair" =>
    let (ns, s) ← runBuildGenPair n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "opt-control" =>
    let (ns, s) ← runBuildOptControl n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "opt-auto" =>
    let (ns, s) ← runBuildOptOpt n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "opt-hand" =>
    let (ns, s) ← runBuildOptHand n
    let t1 ← IO.monoNanosNow
    let s ← runBumpGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "b-gen-pair" =>
    let (ns, s) ← runBuildGenPair n
    let t1 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t1, t1, t4], 0)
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
  | "gen-proof-grow" =>
    let (ns, s) ← runBuildGenGrow n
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
  | "own-gen-grow" =>
    let (ns, s) ← runBuildOwnGenGrow n
    let t1 ← IO.monoNanosNow
    let s ← runBumpOwnGen s ns
    let t2 ← IO.monoNanosNow
    let r ← runSumOwnGen s ns
    let t3 ← IO.monoNanosNow
    release s ns
    let t4 ← IO.monoNanosNow
    return some (#[t0, t1, t2, t3, t4], r)
  | "own-gen2" =>
    let (ns, s) ← runBuildOwnGen2 n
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
  | "b-gen-0e-batch" =>
    let (ns, s) ← runBuildGen0eBatch n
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

/-- Milliseconds to two places. The churn workload has nine phases where the ring has four, so its
short ones — the `drop` of the generated store is under 3 ms at n = 10⁶ — need the second place. -/
def ms2 (t0 t1 : Nat) : String :=
  let us := (t1 - t0) / 1000
  let f := us % 1000 / 10
  s!"{us / 1000}.{if f < 10 then "0" else ""}{f}"

/-! ## The churn workload's driver

What the driver needs of a contestant, as three fields rather than four copies of the loop below:
`phase` and `ck` are called nine and one times a run, so going through a closure costs ten indirect
calls a process and nothing that is being measured. The phases themselves cannot be shared —
inlining the store's operations into the loop is the whole point — and they are written out per
contestant in `Bench/Churn.lean`.
-/
structure ChurnOps (σ : Type) where
  init : σ
  /-- `phase n k st`: phase `k` of the workload at size `n`. -/
  phase : Nat → Nat → σ → σ
  ck : σ → UInt64

/-- Not inlined, so that the phase's work happens between the two clock readings around the call,
for the same reason the ring's phases are wrapped. -/
@[noinline] def runChurnPhase {σ : Type} (ops : ChurnOps σ) (n ph : Nat) (st : σ) : IO σ :=
  pure (ops.phase n ph st)

@[noinline] def churnCk {σ : Type} (ops : ChurnOps σ) (st : σ) : IO UInt64 := pure (ops.ck st)

/-- Print, flush and leave the process without tearing anything down.

A `-p` variant's instruction count is read as a difference against the run that stopped one phase
earlier, and that difference is the phase alone only if both runs end identically — which they do
not if either frees what it holds, one tearing down `n` objects where the other tears down `n / 2`.
So neither does. `IO.Process.exit` is C's `exit`, nothing below it runs, and the kernel takes the
pages back.

Getting the state *not* to be freed took three tries, and the two that failed are worth the lines:

* a **borrowed** argument the callee never reads is erased from the specialized call altogether,
  and the caller's `lean_dec` then lands before the call. The chain measured teardowns.
* **parking it in a module-level `IO.Ref`** keeps it alive, but `IO.Ref.set` calls `lean_mark_mt`,
  which walks the whole object graph marking it thread-shared: 86·10⁶ instructions at n = 10⁶ for
  this state, 13 per array element, and it grows with the live set, so the chain measured mark
  walks instead. `perf report` on `churn-gen-p8` is where that showed up.
* what is written below: the state is **used after the exit**, so its `lean_dec` is placed after a
  call that never returns, and the use itself never runs. `.lake/build/ir/Bench/Bench.c` is where
  to check that it still is: `leaveHolding___redArg` has to take two arguments, and the branch that
  calls it must not `lean_dec` the state first. -/
@[noinline] def leaveHolding {σ : Type} (st : σ) (line : String) : IO UInt32 := do
  IO.println line
  (← IO.getStdout).flush
  let code : UInt32 ← IO.Process.exit 0
  -- Never reached, and that is what it is for: `st` is *used* here, so its `lean_dec` is placed
  -- after a call that does not return. A function that took the state and ignored it had the
  -- parameter removed by the compiler instead, which put the `lean_dec` back at the call site.
  let _ ← IO.mkRef st
  return code

/-- One line: the total, every phase that ran, the checksum group and the checksum. -/
def churnLine (variant : String) (n i : Nat) (grp : String) (ts : Array Nat) (ck : UInt64) :
    String := Id.run do
  let mut out := s!"{variant} n={n} run {i}: total {ms2 ts[0]! ts[ts.size - 1]!} ms"
  for j in [:ts.size - 1] do
    out := out ++ s!"  {Churn.phaseNames[j]!} {ms2 ts[j]! ts[j + 1]!}"
  return out ++ s!"  group={grp}  (checksum {ck})"

/-- One run of a churn contestant: the clock readings around the phases it runs, the checksum, and
the line. The ninth phase, the `drop`, is here and not in `Bench/Churn.lean` because it is
`release`, which has to consume the state inside its own call. -/
def churnRun {σ : Type} (ops : ChurnOps σ) (variant grp : String) (n upto i : Nat) : IO UInt32 := do
  let mut st := ops.init
  let mut ts : Array Nat := Array.emptyWithCapacity 10
  ts := ts.push (← IO.monoNanosNow)
  -- The eight phases that are the workload. The `drop` is below and **outside** the loop: a
  -- `release` inside it frees nothing, because the loop's own state holds the second reference to
  -- the structure and the `drop` column then reads 0.00.
  for ph in [1:min upto 8 + 1] do
    st ← runChurnPhase ops n ph st
    ts := ts.push (← IO.monoNanosNow)
  let ck ← churnCk ops st
  if upto == 9 then
    release st ()
    ts := ts.push (← IO.monoNanosNow)
    IO.println (churnLine variant n i grp ts ck)
    return 0
  leaveHolding st (churnLine variant n i grp ts ck)

/-- `churn-<contestant>`, or `churn-<contestant>-p<k>` for the one that stops after phase `k`.

A contestant's own name may contain `-p` (`churn-hashmap-pack`), so the suffix is read off the
**last** `-p` and only when what follows it is a number; anything else is part of the name. -/
def parseChurn (v : String) : Option (String × Nat) :=
  if !"churn-".isPrefixOf v then none
  else
    let body := (v.drop 6).toString
    let parts := body.splitOn "-p"
    match parts.getLast? with
    | some k =>
      if parts.length ≥ 2 then
        match k.toNat? with
        | some i => some ("-p".intercalate parts.dropLast, min i 9)
        | none => some (body, 9)
      else some (body, 9)
    | none => none

/-- The contestants that agree on a checksum are one group, and `churn-null` reads no value so it
is its own; a variant that stops early agrees only with the others that stop there. -/
def churnGroup (contestant : String) (upto : Nat) : String :=
  (if contestant == "null" then "churn-null" else "churn")
    ++ (if upto == 9 then "" else s!"-p{upto}")

def churnDispatch (variant contestant : String) (n upto i : Nat) : IO UInt32 := do
  let grp := churnGroup contestant upto
  match contestant with
  | "gen" =>
    churnRun ⟨Churn.Gen.St.init, Churn.Gen.phase, Churn.Gen.St.ck⟩
      variant grp n upto i
  | "gen-grow" =>
    churnRun ⟨Churn.Gen.St.init, Churn.Gen.phaseGrow, Churn.Gen.St.ck⟩
      variant grp n upto i
  | "gen-naive" =>
    churnRun ⟨Churn.GenNaive.St.init, Churn.GenNaive.phase, Churn.GenNaive.St.ck⟩
      variant grp n upto i
  | "hashmap" =>
    churnRun ⟨Churn.Hash.St.init, Churn.Hash.phase, Churn.Hash.St.ck⟩
      variant grp n upto i
  | "hashmap-pack" =>
    churnRun ⟨Churn.HashPack.St.init, Churn.HashPack.phase, Churn.HashPack.St.ck⟩
      variant grp n upto i
  | "arena" =>
    churnRun ⟨Churn.Arena.St.init, Churn.Arena.phase, Churn.Arena.St.ck⟩
      variant grp n upto i
  | "arena-rec" =>
    churnRun ⟨Churn.ArenaRec.St.init, Churn.ArenaRec.phase, Churn.ArenaRec.St.ck⟩
      variant grp n upto i
  | "arena2l" =>
    churnRun ⟨Churn.Arena2L.St.init, Churn.Arena2L.phase, Churn.Arena2L.St.ck⟩
      variant grp n upto i
  | "arena1l" =>
    churnRun ⟨Churn.Arena1L.St.init, Churn.Arena1L.phase, Churn.Arena1L.St.ck⟩
      variant grp n upto i
  | "tomb" =>
    churnRun ⟨Churn.Tomb.St.init, Churn.Tomb.phase, Churn.Tomb.St.ck⟩
      variant grp n upto i
  | "tomb-flat" =>
    churnRun ⟨Churn.TombFlat.St.init, Churn.TombFlat.phase, Churn.TombFlat.St.ck⟩
      variant grp n upto i
  | "null" =>
    churnRun ⟨Churn.Null.St.init, Churn.Null.phase, Churn.Null.St.ck⟩
      variant grp n upto i
  | _ => do
    IO.eprintln s!"unknown churn contestant {contestant}"
    return 2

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
    else if let some (c, upto) := parseChurn variant then
      -- A `-p` variant leaves the process at the end of its first run, so `REPS` is one for it
      -- whatever is asked for.
      let rc ← churnDispatch variant c n upto i
      if rc != 0 then return rc
    else
      IO.eprintln s!"unknown variant {variant}"
      return 2
  return 0

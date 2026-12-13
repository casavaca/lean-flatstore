# FlatStore experiment — batch allocations across objects

Baseline commit `95327dd` on `review`. This is a handoff for an experiment. The proposed batch allocator has not been implemented or timed.

## Question to answer

How much of the ring's build time can we recover by taking a size class's table out of the store once, allocating many objects in it, and putting it back once? Keep the existing memory layout, handle semantics and proof guarantees. Start with the plain generated store. The owning store has separate back-pointer and ownership obligations.

**First experiment:** batch the node loop in [buildGenFrom](Bench/Workload.lean#L411). It already performs a million independent allocations of one kind, keeps their handles in order, and makes no intervening store accesses. Leave the edge loop unchanged. Measure the node loop separately with a counterpart to `b-gen-0e`. This isolates the table optimization from changes to the graph algorithm.

## Why reservation still leaves work

`Graph.Store.withCapacity` reserves storage per size class. [Table.withCapacity](FlatStore/MemPrim/Store.lean#L51) initializes the retired slot-zero header and reserves the field array's capacity. The field array still has length zero. In the logic, reservation is equal to starting empty.

[Mem.writeBatch](FlatStore/MemPrim/Mem.lean#L187) and [allocWriter](FlatStore/Schema/Syntax.lean#L167) already share one end-of-array test across the single-word data fields **of one object**. Each `Array.push` still checks uniqueness and capacity and advances the length.

Across objects, every [Store.allocW](FlatStore/MemPrim/Store.lean#L787) still reads a table, calls `clearTab`, runs `claim`, initializes the fields, and installs the updated table. Every [Store.modifyTab](FlatStore/MemPrim/Store.lean#L160) also takes a table out and puts it back. At one million nodes, the ring makes one million node allocations, two million edge allocations and two million list-head updates. These are five million table updates, **not** five million heap allocations.

The hot path already erases proofs. The disassembly of `labelU`, `dstU`, `setLabelU` and `setFirstEdgeU` matched their reduced-argument entry points after normalizing symbol names. A runtime test such as `if h : alive s p` still reads the header. Passing an existing proof to an unchecked accessor can avoid repeating that test.

## Evidence and limits

Local exploratory measurements at n = 1,000,000, CPU 6. Eight interleaved processes per variant, five runs per process. Take the median of runs 3–5 in each process and then the median across processes. These warm timings reduce page-mapping noise. The [published tables](docs/slotmap/benchmarks.md) use one run per fresh process and should remain separate.

| Build variant | Warm median | What changed |
|---|---:|---|
| Current generated ring | 109.91 ms | Two independent calls to `genPushEdge` per node |
| Two edges with one head update | 94.30 ms | Existing generated API, one source check and one head read/write |
| Four directly managed `Array Nat` buffers | 53.62 ms | Append-only builder for this graph, same slot layout and encoded handles |
| `arrayidx2` | 52.85 ms | Array of records under indices, no deletion or stale-handle semantics |

The second row reduced warm build time by about 14%. It still calls `Graph.edge.new` twice. Its checksum matched the baseline after `bump` and `sum`. The direct builder preallocated node and edge header and field arrays, preserved slot zero, used generation one, and assembled a low-level `Store` at the end. A separate check read every node and edge, including liveness, labels, endpoints and links. It did not prove `Wf` or support general slot reuse. It also changed several operations at once. **The 56 ms gap does not measure the cost of table traffic alone.**

If the original machine still has them, the exploratory sources are in `/tmp/bs-pair.h5FJ/` (`Pair.lean`, `Raw.lean`, `compare.py`, `times`). They are disposable. Use the repository's normal optimized build flags, including `-O3 -DNDEBUG`, for any reproduction.

## Implementation and proof strategy

1. **Specify sequential allocation.** Fix one kind `k`. Define a reference loop over inputs in order using `Store.allocW`. Return the ordered handles and final store. A possible writer is `wr : Nat → Mem → Nat → Mem`, indexed by iteration, with `∀ i, WritesFields k (wr i)` at the verified boundary. Keep the public API provisional. Avoid requiring a materialized array of input records.
2. **Extract one table step.** Use [claim](FlatStore/MemPrim/Store.lean#L747) exactly once per iteration. Return its raw handle and apply the writer at `baseOf (slotWidth k) slot` to the claimed table's field memory. [allocTabW and allocW_eq'](FlatStore/MemPrim/Spec.lean#L930) already describe the resulting table and pointer. Their logical projections need not become two runtime calls to `claim`.
3. **Move the vector update outside the loop.** Take the table out with the existing [clearTab](FlatStore/MemPrim/Store.lean#L144) pattern. Thread the table and a preallocated output handle array through a tail-recursive or specialized loop. Install the final table once. Keep the original store out of runtime closures. For zero inputs, return the unchanged store and an empty result.
4. **Prove equivalence by induction on the remaining inputs.** Generalize over the current table and accumulator. The invariant is that reinstalling the local table into the saved vector yields the sequential store at this prefix, and the handles agree in order. Use `allocW_eq'`, `clearTab_eq`, vector read-after-set and `Vector.set_set`. Prove equality of both outputs. Transfer well-formedness from the reference loop with [wf_allocW](FlatStore/MemPrim/Spec.lean#L1023), then expose the operation through [MemMap](FlatStore/MemPrim/Spec.lean#L1429). Keep the reference loop in proofs only.
5. **Measure before further specialization.** The first version should keep the existing `claim` and field writers. Inspect generated C for per-object closures, boxed state, reference-count traffic and table reconstruction. Losing uniqueness can turn a linear loop into repeated whole-array copies. Test doubling early.
6. **Then isolate fresh allocation.** In an allocation-only loop a zero free-list head stays zero. Hoist that test and use the existing generation-one path. A nonempty list can use the general loop for the whole batch initially. If later specializing the transition, consume free slots in the original order and switch once the list empties.

An empty free list does **not** imply that the field array ends at the slot base. Slot zero, size-class padding, kinds sharing a class and trailing zeros under the memory quotient all matter. Preserve the generic field writer unless the append condition is established. Do not assume a bounded `Nat`, change pointer encoding, add capacity hypotheses, or introduce trusted runtime replacements.

## The edge loop is a separate experiment

[genPushEdge](Bench/Workload.lean#L395) interleaves an edge allocation with a node update. A batch of independent initializers cannot directly express this dependency. A small useful control is the following pseudocode for a source `a` and destinations `b`, `c`.

```text
if a is dead, return s
old = firstEdge(s, a)
(e1, s1) = newEdge(s,  a, b, old)
(e2, s2) = newEdge(s1, a, c, e1)
return setFirstEdge(s2, a, e2)
```

Carry the original liveness proof through both allocations using `Graph.node.alive_allocW_edge`. Preserve the list order `e2 → e1 → old`. The probe used the existing verified accessors. A general fused operation still needs a theorem equating its result to two calls to `genPushEdge`. In particular, prove that the delayed head write commutes with edge allocation. Do not assume arbitrary kinds occupy different size classes.

For a larger experiment, consider an allocation fold with caller state that consumes each returned handle immediately. The ring does not need an extra two-million-element edge handle array. Measure the paired-head optimization and table batching separately, then together. Keep the original ring variant as a control.

## Validation and decision

- Compare against sequential allocation for zero, one and many inputs, fresh slots, reuse only, reuse followed by fresh allocation, two kinds in one class, padded slots, multiword fields, large values and a retained old store. Check returned handles, subsequent allocation order, stale handles and unchanged data in other kinds. [Test/Batch.lean](Test/Batch.lean) covers the existing within-object writer.
- Run `lake build`, the generated differential tests, `shapetest`, `lincheck` and `scripts/check-reuse.sh`. The last two cover existing paths. Add a doubling check and allocation counts for the new path itself. Check new equivalence theorems with `#print axioms` against `propext`, `Classical.choice` and `Quot.sound`.
- Compare `b-gen-0e`, `b-gen-1e`, `b-gen`, `gen-proof`, `gen-proofmod`, `arrayidx2` and the new variants. Build-only variants return checksum zero. Verify a full ring independently, with expected checksum `1500004500000` at n = 10⁶. Check `churn-gen` for regressions if shared internals change.
- Use [scripts/bench-cycles.sh](scripts/bench-cycles.sh) with interleaved cases on an idle core. Report build time, user instructions, user and kernel cycles, and allocation counts. Keep warm diagnostics distinct from fresh-process figures. Large swings in kernel time affected earlier comparisons.
- A useful result identifies which work disappeared and how much it saved. If lifting the table alone barely helps, report that before investing in a public API. The direct builder is a reference point, not a promised speedup.

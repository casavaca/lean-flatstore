# TODO

## Features

- **Non-nullable owned fields.** `slot_schema` reports an owned field without `?` as not supported
  yet. It needs `new` to take the child, a swap in place of `take`, and `free` to free the child.
- **Freeing what an object owns.** `free` leaves an object's children alive and unowned. Freeing
  them with it needs an iterative walk (a long chain would overflow the stack as a recursion), makes
  `free` no longer constant time, and needs a termination argument; `put` currently allows a cycle
  of owners, so either `put` rejects cycles or the walk handles them.

## Performance

- **The table's cell is reused because of where the compiler puts a `reset`.** `clearTab` in
  `FlatStore/MemPrim/Store.lean` names the table in the call that clears its slot so that
  `ResetReuse` places the `reset` after the vector has let go of it; the parameter has to be read
  for `ReduceArity` to keep it, which is what the guard that compares `t.next` with itself is for,
  and `clearTab` is `irreducible` so that nothing tries to evaluate that guard. It is a workaround:
  what a write means is `Vector.modify`, and `Store.modifyTab` and `Store.allocW` should be
  written with it and are not, because compiled it allocates a table per operation.
  Measured on `gen` at n = 10⁶: 3.049·10⁹ instructions as it is, 3.377·10⁹ with `Vector.modify` in
  `modifyTab` (+10.8%, 328 instructions per object), 3.216·10⁹ with a plain `set` in `allocW`
  (+5.5%), 3.543·10⁹ with both (+16.2%). `Vector.swapAt` is not a third way: 347 per object.
  `scripts/check-reuse.sh` notices only the last of the three, and nothing else notices any.
  Not clearing the slot at all is a different failure and far worse: the table stays shared, each
  field write copies a memory, and a ring is quadratic (1.04·10¹² instructions at n = 10⁵).
  Two ways out:
  - **Report it upstream.** `classifyUse` in `Lean/Compiler/LCNF/ResetReuse.lean` returns `.none`
    for an instruction that does not mention the value, so an `fset` that overwrites the array slot
    holding it does not count as releasing it, and `FloatLetIn` sinks that `fset` below the
    `reset` because a single-constructor structure's `cases` has one branch. A reproducer is a
    structure in an array, taken out, one field changed, put back.
  - **Keep the store one field wide.** Flattening it into four `Vector`s was measured and is
    worse: `gen` goes from 3407.07e6 to 3670.51e6 instructions (+7.7%), `churn-slotmap` +8.4%, and
    a ring's `lean_alloc_ctor` goes from 200,014 to 800,013. A single-field structure is erased, so
    `Store = ⟨Vector Table 32⟩` compiles to a bare `Array Table` and a store is not an object at
    all; four fields make it one, and its constructor lands in the join point after `Mem.write`'s
    two paths, where `ResetReuse` cannot reach it, so every operation allocates and frees a store.
    Making `Mem.write` `@[noinline]` removes that join point and the 800k allocations with it, and
    `gen` is still +4.6%, so the ceiling for that layout is −2% to −3.5%, not the −20% this entry
    used to estimate. The branch is `flattab`.
    What this leaves is **a store that is still one field**: `Vector Mem (3 * numCls)`, with `next`
    and `freeHead` in a two-word memory of their own, so no operation builds a constructor at all.
    Counting the allocations and the reference-count traffic it would remove puts it around −11% of
    a ring; it has not been measured, and it moves the free list's head into the memory layer.

- **Making room ahead of a memory does not pay.** A memory can be given room for addresses it has
  not been written to for free in the logic - appending zeros reads the same everywhere, so
  `Mem.reserve n = m` is an equality by `Quotient.sound` and leaves no trace in any law - and it
  does take the growing writes of a block of slots out of `Mem.putGrow`, which is 10.5% of the
  instructions of `gen`. It still does not pay: the zeros cost a `lean_array_push` each, which is
  most of what `putGrow` was spending, and `Array.push` is the only way core has to make an
  `Array` longer. `Array.append` is a `foldl` of pushes, so `++ Array.replicate k 0` pushes a word
  at a time as well; `Array.replicate` is the one bulk fill (`lean_mk_array`) and it builds an
  array rather than extending one, and there is no bulk copy to put the old contents back. What is
  left over is `putGrow`'s call and its repeated bounds compare, and a ring spends that again at
  once, because it writes every new word immediately after taking the slot, so a zero written
  ahead is a second write of the same word. Measured at +0.11% of `gen`, +0.23% of `own-gen`,
  +0.13% of `churn-slotmap`. A bulk fill in core would change the arithmetic, and so would a
  workload that leaves fields unwritten.

- **Fields per kind.** `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by case
  analysis on pairs of fields, so a kind of about 100 fields exceeds the default `maxHeartbeats`.
  Stating `index` as a prefix sum of the field widths in declaration order and proving
  disjointness once from that makes the per-schema obligation linear.
- **What is left of building an owned list.** An owning allocation is one pass now
  (`OwnStore.allocW`, with `allocW_eq`), and so is a push onto the head of a list (`pushOwnW`, with
  `pushOwnW_eq`), a generated allocation empties its own fields in a straight line (`allocCW`,
  with `ClearsOwns`), and a push onto an empty list allocates nothing. At n = 10⁶ `own-gen`'s
  `build` still executes 512 instructions a node more than `gen-proof`'s
  (`docs/slotmap/benchmarks.md` has what is measured of it). Two things are known to be in it. A
  loop that pushes twice onto one list allocates an `OwnStore` record and a table once a node,
  because there is one incoming cell and two constructions. And a pass over a back-pointer costs
  37 instructions where it writes nothing. A back-pointer kept in the object's own slot would
  remove both: the owning store would be one field, as the plain store is, and the compiler would
  erase it. Priced at about 226 instructions a node, 6% of `own-gen`, of which the 37 a pass and
  78 for the record are measured and the rest is assumed.
- **Field decoding from a word.** A field's decoder is a function, so keeping the slot address in a
  register would make the compiler allocate a closure that captures the table, and the next write
  would copy it. Decoding from a word rather than through a function would allow it; worth about
  1–2% of the instructions of `gen`.

## Layout and benchmarks

- **Reserving a store's capacity.** Shown by the churn workload and by the ring's `build`, and
  deferred by the owner for this round. A store starts empty and every word of a slot never used
  before is a write past the end of an array (the growth path, `Mem.putGrow`), while the hash
  map and Build your own are made with room for `n`. It is part of why `fill` is the churn's
  phase the store loses to both, 151% and 129% of their time; how much of that it is has not
  been separated. It bears on peak memory as well: arrays that grow by doubling hold up to twice
  what is used. The entry on reserving above is what was tried inside `Mem` and did not pay;
  this one is the call a user would make.
- **Visiting every live object of a kind.** Also shown by the churn workload and also deferred.
  There is no such operation, in the generated API or below it, so the churn's `scan` goes
  through the driver's table of handles, a random walk over the slots after the churn. A walk in
  slot order is one pass over two flat arrays and is what a slot map's user expects to have.
- **The header word beside the fields.** A candidate for the distance left to Build your own,
  not tested, and a large change. The store reads a slot's header from one array and its fields
  from another; the best hand-written layout (`churn-arena1l`) keeps generation and fields in
  consecutive words of one array, and the store takes 108% of its time over the churn's eight
  phases at n = 10⁶, 152% in `read`. Moving the header into the field array is the experiment
  that would say whether that is the cause, and it touches the layout every law is proved over.
- **What the churn workload leaves out.** It is published (`docs/slotmap/benchmarks.md`), with
  Build your own, the same structure written by hand in the best layout we know
  (`churn-arena1l`), and a hash map compared against the store, a flat array of tombstones
  shown beside them and not compared because it reclaims nothing, and six probes. Not in it:
  1. **Why the smallest size is the worst.** At n = 125000 the store takes 128% of Build your
     own's time over the eight phases, against 108% at 10⁶ and 113% at 2·10⁶, with `read` at
     188% and `scan` at 196%. Not looked into.
  2. **Instructions by phase and peak memory, on this code.** The `-p<k>` chains and
     `/usr/bin/time` were last taken before the driver changed and before Build your own had
     its present layout, and the docs withdrew those tables.
  3. **What `churn-gen-naive` allocates in `stale`**, one small object per probe more than
     `churn-gen`, in the loop's own body; and what `churn-arena-rec`'s write-back allocates.
  4. **Objects that hold handles to each other**, more than one kind and size, a live set that
     grows and shrinks, and probes with a hot set.
  5. **A run long enough to charge a structure that never reuses a slot**: the workload makes
     `2n` insertions, so the tombstone arrays end at `2n` slots.
  6. **An owning schema**: build a tree or a chain, drop a root, and see what its children cost.
  7. **The driver's loops as tail recursions.** They are `for`s whose `UInt64` state is
     allocated at every step, which makes the driver 1.80 of the store's 3.22·10⁹ instructions,
     and the contestants' loops in `mixed` box different numbers of them.
  8. **A `mixed` that does not hand an insertion the slot the same round freed**, and a `stale`
     that probes slots already reused: both are how the phases happen to be ordered.
  9. **More than one round**, so that a churn percentage has a spread.
- **Other workloads.** In order of what they would tell a reader:
  10. **A hot loop under an access order that is not the allocation order**, at sizes on both
     sides of a cache boundary, with the ring's opponents. The churn's `read` is this for the
     structures that can delete; the `hot-*` variants are not it as they stand: `hot-slotmap`
     uses the generic API, there is no `hot-arrayidx` and no generated store, and their loops
     are `for`s with a cursor.
  11. **Build once, walk `K` times**, the ring with a parameter, for the programs that read far
     more than they allocate.
- **A baseline that is a structure of arrays.** `arrayidx` is an array of records, which is what
  one writes first. A user after speed would keep an `Array` per field; that is the flat layout
  without the proofs, and no variant is it (`hand` is close, with header words and `for` loops).
- **A degree parameter for the ring.** Every edge list has two entries, so what a list costs to
  start is spread over two.
- **A checksum that depends on position.** The ring's checksum is the same for any graph with
  the same in-degrees, so a ring wired wrongly would pass.
- **Rounds on one binary.** The spread of the ring's published percentage, 122% to 130%, is over
  six binaries. Repeating a round on an unchanged binary would say how much of it is the binary.
- **Lean 4.37.0.** Move `lean-toolchain` from `v4.37.0-rc1` to the release when it is out.

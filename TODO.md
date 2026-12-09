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
  `pushOwnW_eq`), and a generated allocation empties its own fields in a straight line
  (`allocCW`, with `ClearsOwns`). At n = 10⁶ `own-gen`'s `build` still executes 587 instructions
  a node more than `gen-proof`'s. Two parts of that are measured, in
  `docs/slotmap/benchmarks.md`, both on a push onto an empty list. The push's own inline code is
  153 instructions more than the plain store's, and what in it is the extra has not been taken
  apart. And `OwnStore` is a record of two fields that a push allocates again and frees, about 78
  instructions, which a back-pointer kept in the object's own slot would remove: the owning store
  would be one field, as the plain store is, and the compiler would erase it.
- **Field decoding from a word.** A field's decoder is a function, so keeping the slot address in a
  register would make the compiler allocate a closure that captures the table, and the next write
  would copy it. Decoding from a word rather than through a function would allow it; worth about
  1–2% of the instructions of `gen`.

## Layout and benchmarks

- **Lean 4.37.0.** Move `lean-toolchain` from `v4.37.0-rc1` to the release when it is out.

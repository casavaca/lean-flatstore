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
  and `clearTab` is `irreducible` so that nothing tries to evaluate that guard. Worth 12% of the
  instructions of `gen`, and nothing but `scripts/check-reuse.sh` notices if it stops working.
  Two ways out:
  - **Report it upstream.** `classifyUse` in `Lean/Compiler/LCNF/ResetReuse.lean` returns `.none`
    for an instruction that does not mention the value, so an `fset` that overwrites the array slot
    holding it does not count as releasing it, and `FloatLetIn` sinks that `fset` below the
    `reset` because a single-constructor structure's `cases` has one branch. A reproducer is a
    structure in an array, taken out, one field changed, put back.
  - **Flatten `Store` into four `Vector`s**, so there is no `Table` constructor to allocate and
    nothing to trick. It also takes the 2·10⁵ allocations the edge loop still does, where `claim`'s
    two branches share a join point and `ResetReuse` cannot follow the `jmp`. Costs the `tab_*`,
    `alloc_eq` and `Wf` proofs in `Spec.lean`.

- **Fields per kind.** `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by case
  analysis on pairs of fields, so a kind of about 100 fields exceeds the default `maxHeartbeats`.
  Stating `index` as a prefix sum of the field widths in declaration order and proving
  disjointness once from that makes the per-schema obligation linear.
- **Allocation in the owning store.** `OwnStore.alloc` goes through `allocW`, `clearOwns` and
  `setPar`, which take the class's table out and put it back three times. One write of the header,
  the fields, the own words and the back-pointer would do; the `ownW_clearOwns_self` family of
  lemmas in `Own.lean` would be proved again for it.
- **Field decoding from a word.** A field's decoder is a function, so keeping the slot address in a
  register would make the compiler allocate a closure that captures the table, and the next write
  would copy it. Decoding from a word rather than through a function would allow it; worth about
  1–2% of the instructions of `gen`.

## Layout and benchmarks

- **A contiguous header.** Live: bit 0 is 1, bits 1–43 the kind, bits 44–63 the generation. Dead:
  bit 0 is 0, bits 1–43 the free-list link, bits 44–63 the generation.
- **Lean 4.37.0.** Move `lean-toolchain` from `v4.37.0-rc1` to the release when it is out.

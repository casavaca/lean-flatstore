# TODO

## API changes

- **`put` takes proofs.** On the owning store, `put n o c` does nothing unless `n` and `c` are
  alive, `c` has no owner and the field is empty. Make the caller pass proofs of those instead, so
  a `put` that cannot happen does not compile rather than doing nothing.
- **A simpler `LivePtr`.** A `LivePtr` belongs to one store value, so code that writes in a loop
  moves it to the new store with `afterSet` and friends. On the ring benchmark the checks it removes
  save almost nothing (`own-gen` and `gen` both take 0.55·10⁹ instructions in `sum`), so the plain
  checked getters may be the default and `LivePtr` the option for code that needs it.

## Features

- **Non-nullable owned fields.** `slot_schema` reports an owned field without `?` as not supported
  yet. It needs `new` to take the child, a swap in place of `take`, and `free` to free the child.
- **Freeing what an object owns.** `free` leaves an object's children alive and unowned. Freeing
  them with it needs an iterative walk (a long chain would overflow the stack as a recursion), makes
  `free` no longer constant time, and needs a termination argument; `put` currently allows a cycle
  of owners, so either `put` rejects cycles or the walk handles them.

## Performance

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
- **An `Array` with `Nat` indices** as a benchmark variant, the alternative a Lean user would write
  first.
- **Lean 4.37.0.** Move `lean-toolchain` from `v4.37.0-rc1` to the release when it is out.

# TODO

## Features

- **Non-nullable owned fields.** `slot_schema` reports an owned field without `?` as not supported
  yet. It needs `new` to take the child, a swap in place of `take`, and `free` to free the child.
- **Freeing what an object owns.** `free` leaves an object's children alive and unowned. Freeing
  them with it needs an iterative walk (a long chain would overflow the stack as a recursion), makes
  `free` no longer constant time, and needs a termination argument; `put` currently allows a cycle
  of owners, so either `put` rejects cycles or the walk handles them.
- **O(1) resize of a row that is not the last.** `rows : Vec (Vec α)` **compiles**: a nested field
  is laid out flat (CSR), as an offsets field of `UInt64` and a data field of `α` holding every
  row's elements concatenated, both of them ordinary vector fields of the kind. Row `i` is the range
  `[off i, off (i+1))` of the data, counted in elements, and the offsets carry the leading `0`, so a
  row's length is `off (i+1) - off i` for every row and a field that was never written reads as
  `0 - 1 = 0` rows with no branch. The operations are in `FlatStore/Schema/Syntax.lean`
  (`elabNestOps`); a row's length and an element get or set are O(1), a row's array and appending a
  row are O(the row), and only building, reading or moving the whole field is O(the field).

  **What that layout does not give**, and the only thing missing: inserting into, or resizing, a row
  that is not the last is O(the whole field), because every later row's elements move. A caller who
  needs it today writes `setRows` of the rows it wants.

  Note the scope line that makes the flat layout the right default: **the library guarantees a
  block; what goes inside a block is the codec's business.** A row of variable-length records is
  written over a plain `Vec UInt64` field with a codec that packs and unpacks them, and needs
  nothing from the library. The library will not grow a per-row allocator.

  **The option to take if and when someone needs that O(1) resize** is the nested-block
  representation, which was designed and run in step 4 and is kept here as the record of what it
  would cost. The slot's word holds the address of an *outer* block `[len, b0, b1, …]`, one word an
  element, and each `bi` is the address of an *inner* block `[len_i, e0, …]` whose elements are as
  wide as `α`'s codec; `0` is no block, in the outer word as in the slot. An inner block is reached
  only through the one word of the outer block that holds it, no operation hands that word to a
  caller and none copies it elsewhere, so the outer block is its sole owner and freeing the field
  frees the inner blocks. Setting one inner vector to a different length is then O(1).

  **Its invariant.** Every block of the heap is held at one *locator*: a slot word (a plain vector
  field, or a nested field's outer block) or a word of an outer block (an inner block). Writing the
  locators down as one type — `.vec p v`, `.outer p u`, `.inner p u i`, with `addr`, `end` and
  `key`, where an inner locator past the outer vector's length has address `0` — turns the five
  clauses that one clause per pair of sorts would need into three: a block is below the top, two
  blocks at different keys do not overlap, and a block overlaps no free block. `VecWf` already says
  that of a plain field against a plain field, so the new structure asks only that one of the two
  locators is not a plain field's, and it goes beside `VecWf` rather than inside it, so no committed
  statement changes. Its free-block clause quantifies over the family of lists the heap's class heads
  thread: a store threads exactly one such family, because a head says whether its list is empty
  and, when it is not, names its first block and the head of its tail.

  **What each operation would reduce to** is step 2a's three-way classification, unchanged. Clearing
  one element is case (b), a tracked block relabelled free, plus a write inside the outer block, case
  (c). Setting one element is (b) then (a) then (c). Building a whole field writes the outer block
  into the slot **before** the inner blocks are made, so that at every step of the fill the blocks
  made so far are reachable and the invariant holds of the store in hand, and an element not filled
  yet reads `0`. Clearing a whole field zeroes each element's word as it frees its block, for the
  same reason: it costs one heap write an element and keeps every intermediate store well-formed.
  **The one fact the allocator has to give** is that the block a `vmalloc` hands out is apart from
  every nested block: it is either the room above the old top, which every block ends below, or the
  head of a class's free list, which every block is apart from. That is fifteen lines and it is what
  makes an allocation for a plain field safe in a store that also has nested fields.

  **What it would cost** is the proofs. The nested invariant has to be carried through every
  operation that touches the heap or a slot word — counted in `FlatStore/MemPrim/Spec.lean`: 25
  theorems build a `VecWf` and 7 build a `FreeWf`, and the vector section is 2997 lines and 274
  declarations — and then through the nested operations themselves, whose fills and clears are
  inductions that carry `Wf`, `VecWf` and the nested invariant together. A plain field's `vclear` was
  carried through the new invariant as a check on that count and came out at 109 lines, on top of 76
  of machinery the other operations reuse; the whole came to **2000–3500 lines, most of it proof**.
  Keeping the nested blocks in a heap of their own, a second heap table beside the first, would make
  the plain operations preserve the nested invariant by congruence alone and drop the clauses that
  cross the two sorts; it costs a second top and a second set of free lists.

  **The flat layout costs none of that**, which is why it is what is in: two plain vector fields are
  exactly what the committed invariant already covers, `freeObj` already gives both their blocks
  back, and there is no inner block that could leak.

  **The one honest limit of the flat layout.** The two fields are hidden by convention only —
  `rowsᵒᶠᶠ` and `rowsᵈᵃᵗ`, spelled with modifier letters so that nothing a user writes collides with
  them — and `MemMap.vset` is generic over `Vec k`, so a user who reaches past the generated names
  and writes the offsets field directly can leave it non-monotone. The consequence is wrong answers
  from the nested getter, never a read outside a block: every read goes through the data field's own
  bounds-checked `vget`.

  Nesting three deep is refused, where the third `Vec` is written: it would need a second offsets
  field over the first. A user writes that middle level by hand, as a `Vec UInt64` field of offsets
  beside a `Vec (Vec α)`.

  Vector elements that own objects (`Vec kind?`) wait on the owning-store design above.

## Performance

- **The table's cell is reused because of where the compiler puts a `reset`.** `clearTab` in
  `FlatStore/MemPrim/Store.lean` names the table in the call that clears its slot so that
  `ResetReuse` places the `reset` after the vector has let go of it; the parameter has to be read
  for `ReduceArity` to keep it, which is what the guard that compares `t.next` with itself is for,
  and `clearTab` is `irreducible` so that nothing tries to evaluate that guard. It is a workaround:
  what a write means is `Vector.modify`, and `Store.modifyTab` and `Store.allocW` should be
  written with it and are not, because compiled it allocates a table per operation.
  Before the append optimizations, `gen` at n = 10⁶ used 3.049·10⁹ instructions,
  3.377·10⁹ with `Vector.modify` in `modifyTab` (+10.8%, 328 instructions per object), 3.216·10⁹ with a plain `set` in `allocW`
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

- **Making room ahead of a memory did not pay with `Array Nat`.** A memory is now a `ByteArray`,
  which grows by a block of zeros and is reserved as zeros; this entry is the record of the earlier
  form. A memory can be given room for addresses it has
  not been written to for free in the logic - appending zeros reads the same everywhere, so
  `Mem.reserve n = m` is an equality by `Quotient.sound` and leaves no trace in any law - and it
  took the growing writes of a block of slots out of `Mem.putGrow`, then 10.5% of the
  instructions of `gen`. It still did not pay because the zeros cost a `lean_array_push` each, which is
  most of what `putGrow` was spending, and `Array.push` is the only way core has to make an
  `Array` longer. `Array.append` is a `foldl` of pushes, so `++ Array.replicate k 0` pushes a word
  at a time as well; `Array.replicate` is the one bulk fill (`lean_mk_array`) and it builds an
  array rather than extending one, and there is no bulk copy to put the old contents back. The ring
  initializes every new word immediately, so a zero written ahead is a second write of the same
  word. Prefilling cost +0.11% on `gen`, +0.23% on `own-gen` and +0.13% on `churn-slotmap`.
  `Mem.put` now avoids the call and repeated bounds check on append directly. A bulk fill in
  core would change the arithmetic, and so would a workload that leaves fields unwritten.
  What a user calls is `withCapacity` (generated by `slot_schema`), which allocates the arrays'
  storage up front through `Array.emptyWithCapacity` and writes nothing, and every published
  FlatStore row uses it. (As a `ByteArray` it writes zeros.) At n = 10⁶ Build your own takes 81% of FlatStore's `fill` time and
  the hash map takes 97%. The cost of initializing the reserved slots is still open.

- **Fields per kind.** `slot_schema` proves `index_inj`, `index_disj` and `oindex_inj` by case
  analysis on pairs of fields, so a kind of about 100 fields exceeds the default `maxHeartbeats`.
  Stating `index` as a prefix sum of the field widths in declaration order and proving
  disjointness once from that makes the per-schema obligation linear.
- **What is left of building an owned list.** An owning allocation is one pass now
  (`OwnStore.allocW`, with `allocW_eq`), and so is a push onto the head of a list (`pushOwnW`, with
  `pushOwnW_eq`), a generated allocation empties its own fields in a straight line (`allocCW`,
  with `ClearsOwns`), and a push onto an empty list allocates nothing. At n = 10⁶ `own-gen`'s
  `build` still executes 511 instructions a node more than `gen-proof`'s. Two things are known to be in it. A
  loop that pushes twice onto one list allocates an `OwnStore` record and a table once a node,
  because there is one incoming cell and two constructions. And a pass over a back-pointer costs
  37 instructions where it writes nothing. A back-pointer kept in the object's own slot would
  remove both: the owning store would be one field, as the plain store is, and the compiler would
  erase it. Priced at about 226 instructions a node, 6% of `own-gen`, of which the 37 a pass and
  78 for the record are measured and the rest is assumed.

## Layout and benchmarks

- **Visiting every live object of a kind.** Also shown by the churn workload and also deferred.
  There is no such operation, in the generated API or below it, so the churn's `scan` goes
  through the driver's table of handles, a random walk over the slots after the churn. A walk in
  slot order is one pass over two flat arrays and is what a slot map's user expects to have.
- **Why `read` is slower than Build your own** (bench-only experiments, branch `hdr-fields-colocate`
  in a scratchpad worktree, 2026-12-12; n = 10⁶, one process per sample, 13–21 processes). Not the
  header beside the fields: `churn-wjoin` against `churn-wsplit`, the same `Array Nat` words
  with the header joined to the fields, cuts DRAM refills a read by 30% and `read` by 6%, and
  costs 30% in `delete` (a free's one header word then lands in a 24 MB array) and 6% in
  `stale`. Not the store-to-table walk either: hoisting it out of the loop saved 0 instructions
  and no measurable cycles. Not L3 set alignment: shifting `hdr` or `fld` by 64 B to 4 KiB moved
  nothing. What does move it is the length of the dependent path handle → slot → header word →
  field word: at about 260–300 instructions a read against a 224-entry ROB only one read is in
  flight, and 24 extra boxed-`Nat` additions on that path cost +112 ± 23 cycles a read with no
  extra traffic. `churn-gen`'s path carries the `USize` guard and a boxed `Nat` header compare
  (`lean_uint64_of_nat`, `uint64_mod`, `uint64_to_nat`, `lean_nat_dec_eq`, two `lean_dec`), and it
  is 148–167 cycles a read behind `churn-wsplit` at 20 *fewer* instructions. That path was then
  shortened and measured on the real store, both runs at n = 10⁶, 15 interleaved processes,
  `taskset -c 5`, `churn-gen`'s `read` phase: the header compared as a raw word, with the
  expected header built from the pointer's `USize` and `readAtU64` (the proof of `aliveRawU_eq`
  replaced by `sorry`, for the measurement only) — 135.1 ms before and 135.1 ms after; and the
  liveness test removed altogether, the fields read through the `U` accessors with an erased
  proof — 140.4 → 121.8 ms, so the header read is worth 13% of `read` and the word compare
  nothing. A gap of about 25 ms of 100 (`churn-gen` 129.2 ms, `churn-wsplit` 95.9 ms, `churn-null`
  19.8 ms, same session) is left with neither the header, the header layout, the store-to-table
  walk nor alignment as its cause. Next: `perf annotate` of the two read loops side by side.
- **What the churn workload leaves out.** It is published (`docs/slotmap/benchmarks.md`), with
  Build your own, the same structure written by hand in the best layout we know
  (`churn-arena1l`), and a hash map compared against the store, a flat array of tombstones
  shown beside them and not compared because it reclaims nothing, and seven churn probes. Not in it:
  1. **What remains of the gap to Build your own.** At n = 125000, 10⁶ and 2·10⁶ it takes
     88%, 93% and 86% of the store's time over the eight phases. At 10⁶ it leads in `read`
     (69%), `mixed` (77%) and `fill` (81%) and trails in `delete` (257%).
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
  7. **The remaining driver loops.** At n = 10⁶ the driver alone uses 1.666·10⁹ instructions
     and the store with the driver uses 2.792·10⁹, both including startup. The probe loops
     in `mixed` are tail recursive. The driver still uses `for` for `read`, `stale` and `scan`.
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
- **Rounds on one binary.** Six measurements of the ring, relinked in between, spread the `Array`
  `for` row's share over five points. Repeating a run on one unchanged binary would say how much
  of that is the binary.
- **Lean 4.38.0.** Move `lean-toolchain` from `v4.38.0-rc2` to the release when it is out.

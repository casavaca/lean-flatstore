# How it works, walked through

Start from a slot map as anyone would write one, in C++ with the types spelled out:

```cpp
struct Header {
  bool     alive;
  uint32_t generation;    // counted up every time the slot is taken
  union {
    uint32_t kind;        // while alive: which kind of object is in the slot
    uint32_t freeNext;    // while dead:  the next free slot
  };
};

struct Slot { Header hdr; char data[N]; };

std::vector<Slot> slots;
uint32_t next_slot;       // the first slot never used
uint32_t free_head;       // the free list's head
```

A handle is a `(slot index, generation)` pair, and the free list is a chain through the dead slots'
own headers, which is why `kind` and `freeNext` can be a union: a slot is alive or dead, never both.
Two details of that chain, because nothing below repeats them. **Slot 0 is kept out of use**, so
`0` in `free_head` or `freeNext` names no slot and is free to mean both *the list is empty* and
*this is the last one*. Here slot 0 is retired when the table is made, with the same header a
`free` writes, so a slot below `next_slot` that is neither alive nor on the list stays one case.
And taking a slot counts its generation up, so a handle to what the slot held before stops
matching — at the generation's last value the slot is retired rather than handed out again, which
is what makes a freed handle dead for good.

This library is that, with the header and the data in **separate memories**:

```lean
structure Table where
  hdr : Mem        -- the Headers
  fld : Mem        -- the data
  next : Nat       -- next_slot
  freeHead : Nat   -- free_head
```

A `Mem` is that `std::vector`, flattened: a growable array of one-number cells, addressed by a
`Nat`, reading `0` wherever nothing has been written.

| C++ | here | address of a slot's cells |
|---|---|---|
| `slots[i].hdr` | one cell of `hdr` | `i` |
| `slots[i].data` | `slotWidth` cells of `fld` | `i * slotWidth + the field's index` |
| `next_slot`, `free_head` | `next`, `freeHead` | |
| one `std::vector` per class | one `Table` per class, in a `Vector Table 32` | the class comes from the handle's static type |

Separate, because the two are read for different questions: `hdr` answers *is this handle still
valid*, `fld` answers *what are its fields*. Headers one cell per slot are dense, where a header in
front of each slot's data would pull a cache line of data in with every check. (No benchmark
isolates this; the measured numbers compare the store against other data structures, not against
itself laid out differently.)

**Two memories and those two address formulas are the whole layout**, and a third appears only
where a field owns what it points at. The rest of this page is what a cell of each holds, and why.

## One table, two memories

```lean
slot_schema Chain where
  cell where
    value : UInt32      -- index 0
    next  : Ptr? cell   -- index 1, a handle to another cell, or `.nil`
```

One kind, two words, so one table with slots two cells wide. Make two cells — `b` with the value 7
first, then `a` with the value 5 and `a.next` pointing at `b`, in that order because `b` has to
exist to be pointed at. Each allocation takes the next slot never used, and slot 0 is out of use,
so `b` is slot 1 and `a` is slot 2. The two memories then hold:

```
  b.header  is  hdr[1]
  a.header  is  hdr[2]

  b.value   is  fld[2]  = 7
  b.next    is  fld[3]  = .nil
  a.value   is  fld[4]  = 5
  a.next    is  fld[5]  = b's handle
```

Each of those cells is one number. The two headers and `a.next` have fields packed into them: a
kind, a live bit, a slot index, and in each of them a **generation** — which of that slot's lives
this is, so that a handle kept past a `free` can be told from a handle to whatever is in the slot
now. All three cells hold the same number, `2^19 + 1`:

```
             63 ─────────── 20      19      18 ─────────── 0
           ┌────┬────┬────┬────┐  ┌────┐  ┌────┬────┬────┬────┐
hdr[1] =   │  0 │  0 │ ·· │  0 │  │  1 │  │  0 │ ·· │  0 │  1 │
hdr[2] =   │  0 │  0 │ ·· │  0 │  │  1 │  │  0 │ ·· │  0 │  1 │
           └────┴────┴────┴────┘  └────┘  └────┴────┴────┴────┘
            └──── kind = 0 ────┘   alive   └─ generation = 1 ─┘

           ┌────┬────┬────┬────┐  ┌────┐  ┌────┬────┬────┬────┐
fld[5] =   │  0 │  0 │ ·· │  0 │  │  1 │  │  0 │ ·· │  0 │  1 │
           └────┴────┴────┴────┘  └────┘  └────┴────┴────┴────┘
            └───── slot index = 1 ─────┘   └─ generation = 1 ─┘

fld[2] =  7        fld[3] =  0        fld[4] =  5      -- no packing: the cell is the value
```

**The same sixty-four bits, read two ways.** The generation is in bits 0-18 of both, which is what
this layout is for: one formula, `h % 2^19`, reads it out of either (`genOfH`, `genOf`). Above that
they diverge — bit 19 is a header's live bit and the bottom bit of a handle's slot index — and the
two are never compared with one another: `alive` compares a cell of `hdr` against the header a live
object of that kind and generation would have, never against a handle. (Sixty-four bits is what a
cell looks like while it fits a machine word; the field above bit 19 runs on past bit 63 as a
`Nat`, which the last section is about.) The kind is in a header because kinds of equal width share a
table — [`design.md`](design.md) says what it rules out.

`b.next` is `0`, which is `.nil`: it would be slot 0 at generation 0, and neither is ever handed
out — slot 0 is out of use, and a claimed slot's generation is at least 1 (`raw_ne_zero`).

**All the data is in `fld`, and nothing in `hdr` is data.**

## A field that owns: a third memory

A schema can mark a pointer field as **owning** — the kind's bare name with a `?` after it,
`next : cell?`, where the weak field above was `Ptr? cell`. Then at most one field holds any
object, an object is freed through its owner, and a walk down such a field needs no liveness check
at all. Keeping that true takes one more word per slot: which field owns the object in it.

```lean
structure OwnStore K where
  s    : Store K        -- the two memories above, one pair per class
  pars : Vector Mem 32  -- a third memory per class, one cell per slot
```

`par` is addressed by the slot number, as `hdr` is. Take the two cells from above with `next`
owning — `a` in slot 2 holding `b` in slot 1 — and the link runs both ways:

```
   fld[5] ────────→ b          a.next holds b     (the same packed handle as before)
     ▲
     └───────────── par[1]     b is owned by a.next
```

`fld[5]` does not change: an owning field holds the handle a weak one would, which is why the
drawing above needs no redrawing. The new cell is `par[1]`, and it names **the field**, not the
owning object:

```
   par[1] = the owning field's address in `fld`, times 32, plus the owner's class
          = 5 * 32 + 1          -- `a.next` is fld[5] above, and `cell`'s class is 1
          = 161
   par[2] = 0                   nothing owns `a`
```

Two decisions in that one number, and what is left over:

- **the field, not the owner**, because the law to hold up is `owner_unique` — two own fields
  holding the same object are the same field — and a field's address says exactly that;
- **the class is in it**, because objects of two classes can have the same slot number and hence
  the same field address, and without the class one object's back-pointer could name another's
  field;
- **`0` is left to mean unowned**, with nothing added on: slot 0 is out of use, so a live object's
  slot number is at least 1 and so is an address inside its slot, which puts every real code at 32
  or more.

It is read whole, as a header is: `owned p` is `par[slot] ≠ 0`, one read, and whether some
particular field owns `p` is a comparison against the number that field would give.

The two rules this buys — at most one owner, and a live object's own field holds a live object —
the operations that keep them true, and the tactic that discharges their conditions are in
[`design.md`](design.md) under `## Ownership`.

## Why every cell is a `Nat`

```lean
Mem.read  : Mem → Nat → Nat
Mem.write : Mem → Nat → Nat → Mem
```

One fact decides every address and every value in all three memories:

```
`alloc` never fails
  ⇒ nothing bounds how many slots a store has handed out
      ⇒ an address of `hdr` or of `par` is a slot number
      ⇒ an address of `fld` is a slot number times a width, plus a field's index
      ⇒ a value in `hdr` can be a free list link, which is a slot number
      ⇒ a value in `fld` can be a handle, whose slot index is everything above bit 18
      ⇒ a value in `par` is an address of `fld`
  ⇒ every cell is a `Nat`
```

The C++ above writes that bound into the structure — `uint32_t freeNext` is "at most 2³² slots" —
and C++ is free to. Here it would have to be a hypothesis on every law instead, and none of the
laws in [`design.md`](design.md) carries one.

In practice every cell is still one machine word: a `Nat` below `2^63` is a tagged scalar in the
array underneath, eight bytes and no allocation, and a header stays under it until a store has
around `2^43` slots. The two packed words have a guarded fast form for that range and the `Nat`
formula to fall back on, with a theorem that the two agree (`mkRawFast_eq`, `writeHdr_eq`).

`UInt64` cells would not do. A `UInt64` fills all 64 bits, so it carries no tag and an element of an
`Array UInt64` is a heap object: every read unboxes, every write boxes — the `hand` benchmark walks
one, and that is why its `sum` phase takes 77 ms against the store's 35
([`benchmarks.md`](benchmarks.md)). `ByteArray` does not box but is addressed per byte, and the
remaining route is `unsafeCast`, which is the trust this library is written to do without. What
`Nat` cells cost is a field whose own value reaches `2^63`: writing a `UInt64` field with its top
bit set allocates a big number, 5.3× the instructions in `encbench`
([`../design.md`](../design.md)).

## Next

- [`design.md`](design.md) — the layout, every operation, the laws, ownership, the limits
- [`README.md`](README.md) — using it: the schema, ownership, extending it with an operation of your own

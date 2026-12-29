# Slot map

A heap of typed objects built on FlatStore's memory. You describe your objects once, and it gives
you functions to create, read, write and free them, with a theorem for every operation. Usage is
similar to Rust's [`slotmap`](https://docs.rs/slotmap) crate: creating an object gives you a handle,
and the handle of a freed object stays invalid instead of reaching whatever is created in its place.

Every operation takes the store and returns the changed store, the way `Std.HashMap` does. Because
your code holds the only reference to the store, Lean changes it in place rather than copying it.

## Example

A graph with two kinds of object, nodes and edges:

```lean
slot_schema Graph where
  node where
    label : UInt32
    firstEdge : Ptr? edge
  edge where
    src : Ptr node
    dst : Ptr node
    next : Ptr? edge
```

`Graph` is a name you choose; under it comes one indented block per kind of object, and under each
kind one line per field. A node has a `UInt32` label and the first edge of its edge list; an edge
has the two nodes it joins and the next edge in the list. `Ptr node` is a handle to an object of
the kind `node`, written with the kind's bare name, and `Ptr? node` one that may be empty (`.nil`).

From this `slot_schema` generates the kinds (`Graph.Kind.node`), the store (`Graph.Store`), a
handle type per kind (`Graph.NodePtr`, and `Graph.NodePtr?` for one that may be empty), and for each
kind a function that creates an object (`Graph.node.new`) and one that creates many
(`Graph.node.newBatch`, [below](#many-objects-in-one-call)), a getter and a setter per field
(`Graph.node.label`, `Graph.node.setFirstEdge`, …), and a theorem per law. A field that owns what
it points at brings a few more, listed with ownership below.

An operation that makes an object hands back the object *and* the changed store, as `.ptr` and
`.store` of one result. Using them:

```lean
-- two nodes labelled 1 and 2, an edge from the first to the second,
-- and the label of the node at the far end of that edge: 2
def ring3Label : UInt32 :=
  let a := Graph.node.new Graph.Store.empty 1 .nil        -- a node with label 1, no edges
  let b := Graph.node.new a.store 2 .nil                  -- a node with label 2
  let e := Graph.edge.new b.store a.ptr b.ptr .nil        -- an edge a → b
  let s := Graph.node.setFirstEdge e.store a.ptr (.of e.ptr)  -- hang it on a's edge list
  Graph.node.label s (Graph.edge.dst s e.ptr)             -- follow the edge, read the label

-- one of the generated theorems: a value written to a live node's label reads back
example (s : Graph.Store) (p : Graph.NodePtr) (v : UInt32) (h : Graph.node.alive s p) :
    Graph.node.label (Graph.node.setLabel s p v) p = v :=
  Graph.node.label_set_self s p v h
```

The example is `Test/Macro.lean` in the repository. The full list of theorems and how a store is
laid out are in [`design.md`](design.md).

### Many objects in one call

`new` makes one object. To make many objects of one kind, `newBatch` takes, for each field, a
function from the object's index to the field's value:

```lean
-- three nodes labelled 10, 11 and 12, none with an edge
def threeLabels : Array UInt32 :=
  let r := Graph.node.newBatch Graph.Store.empty 3 (fun i => 10 + i.toUInt32) (fun _ => .nil)
  r.1.map fun p => Graph.node.label r.2 p                 -- #[10, 11, 12]
```

`Graph.node.newBatch s m labelAt firstEdgeAt` makes `m` nodes. The node with index `i`, counting
from 0, gets the label `labelAt i` and the first edge `firstEdgeAt i`. Each argument is named
after its field with `At` after it. The result is a pair, not an `Alloced`: `.1` is an array of
the new handles in the order the nodes were made, and `.2` is the changed store.

What it buys: `newBatch` takes the table that holds nodes out of the store once for all `m`
objects, where `m` calls of `new` take it out `m` times. What it does not change: the objects are
the ones `m` calls of `new` in a row would make. Two generated theorems say so.
`Graph.node.newBatch.eq_allocSeq` says the batch is `m` allocations in a row, the one with index
`i` given `labelAt i` and `firstEdgeAt i`. `Graph.node.new.eq_alloc` says `new` is that same
allocation.

`newBatch` is generated for a store with no own fields only. A store with own fields
([below](#fields-that-own-what-they-point-at)) has no `newBatch` yet.

## Walking a list

An edge's `next` holds a handle to another edge, so the edges of a node are a linked list in the
store. For every field that holds a handle to its own kind, `slot_schema` generates three ways to
walk the list, named after the field — for `next` they are `Graph.edge.walkNext`,
`Graph.edge.foldNext` and `Graph.edge.walkNextM`.

**Reading** is a `for`. This adds up the labels at the far ends of `a`'s edges:

```lean
def sumDsts (s : Graph.Store) (a : Graph.NodePtr) (fuel : Nat) : UInt32 := Id.run do
  let mut acc := 0
  for ⟨e, h⟩ in Graph.edge.walkNext s (Graph.node.firstEdge s a) fuel do
    acc := acc + Graph.node.label s (Graph.edge.dstU s e h)
  return acc
```

`walkNext s head fuel` visits `head`, then what its `next` holds, and so on until a `next` is
empty.

- **`fuel` is the most objects the walk will visit.** It is there because nothing says a list in a
  store ends: a `next` can be written to point back up the list, and a function that followed it
  for ever would not be a function Lean accepts. Give it a bound you know the list stays under; a
  walk that runs out of fuel stops where it is, without an error.
- **`h` is a proof that `e` is alive in `s`.** The walk has to test that before it can read `e`'s
  `next`, and it hands the body the proof that test produced. `Graph.edge.dstU` is the getter
  `Graph.edge.dst` with that proof as an argument, and it reads without testing again — every
  field has such a `U` form. So one test per edge serves the walk and the body both.
- **The proof can be left alone.** Write `for e in Graph.edge.walkNext s head fuel do` and `e` is
  used as the handle wherever one is expected, with the checked `Graph.edge.dst s e`. That costs a
  second test per edge and nothing else.
- **A walk stops at a freed object without visiting it.** With the head of the list freed, the
  body above never runs.

**Writing** cannot be the same `for`: the store changes under the walk, and a walk that held on to
the store it started with would make every write copy it. `foldNext` takes the store, and a body
that is handed the store, the edge and the proof and gives the changed store back:

```lean
def bumpDsts (s : Graph.Store) (a : Graph.NodePtr) : Graph.Store :=
  Graph.edge.foldNext s (Graph.node.firstEdge s a) 8 fun s e h =>
    Graph.node.modifyLabel s (Graph.edge.dstU s e h) (· + 1)
```

`Graph.node.modifyLabel s d f` is `setLabel s d (f (label s d))` under one liveness test instead
of two; every field has one. `foldNext` reads an edge's `next` **before** the body runs, out of the store the body is about to
be handed, which is the store the proof is about. The edge that `next` held is tested when the
walk gets to it, in the store the body left. So a body that rewrites the `next` of the edge it is
visiting does not change where the walk goes, and a body that frees the following edge ends the
walk there.

If the store is the state of a monad ([below](#threading-the-store-with-a-monad-if-you-like)),
writing is a `for` again. `walkNextM` takes no store and hands over no proof; it reads `next`
after the body, out of the state the body left:

```lean
def bumpDstsM (a : Graph.NodePtr) : StateM Graph.Store Unit := do
  for e in Graph.edge.walkNextM (Graph.node.firstEdge (← get) a) 8 do
    modify fun s =>
      let d := Graph.edge.dst s e
      Graph.node.setLabel s d (Graph.node.label s d + 1)
```

All three are in `Test/Macro.lean`. They are generated for a `Ptr?` field of the field's own
kind; a list threaded through an own field (`next : edge?`, below) is walked by the recursion
shown there, which tests once at the top and not again. No law is generated for the walks yet.

## One liveness test for several accesses

Every getter and setter above tests that its handle is alive, so reading two fields of one
object and writing one back is three tests of the same handle. Two things the command generates
bring that down to one. Both are in `Test/Macro.lean`, and the churn benchmark's FlatStore
contestant (`Bench/Churn.lean`) is written with them.

**`get2` reads two fields of one object under one test.** The fields are arguments, written as
the field's name after a dot:

```lean
let (lbl, first) := Graph.node.get2 s p .label .firstEdge
```

On a dead handle it gives each field's default, as the two getters would. A kind gets one `get2`,
not one per pair of fields: the fields are arguments, and at a call site they are constructors, so
they reduce at compile time as a getter's field does.

**A test you make yourself yields a proof, and the `U` forms take it.** `Graph.node.alive s p`
is a `Bool`. Written as `if h : Graph.node.alive s p then … else …`, the first branch has `h`, a
proof that `p` is alive in `s`, and every field has a getter and a setter that take such a proof
and do not test again, `Graph.node.labelU` and `Graph.node.setLabelU` for `label`:

```lean
-- add one to the label of a handle that may be stale: one test, one read, one write
def bumpIfAlive (s : Graph.Store) (p : Graph.NodePtr) : Graph.Store :=
  if h : Graph.node.alive s p then
    Graph.node.setLabelU s p (Graph.node.labelU s p h + 1) h
  else s
```

This is the same `U` form the walk above uses, where the walk made the test and handed the proof
over. A proof is about one store: `h` says `p` is alive in `s`, and after a write the store is
another value. A second write to the changed store needs a proof about that store; or use
`modifyLabel`, which reads, writes and tests once by itself. Three generated laws carry a proof
that `p` is alive from one store to the next:

| law | carries the proof across |
|---|---|
| `Graph.node.alive_set_node_label` | a write to a node's `label`; one such law per kind and field |
| `Graph.node.alive_alloc_edge` | an allocation of an edge by `MemMap.alloc` |
| `Graph.node.alive_allocW_edge` | an allocation of an edge by `MemMap.allocW`, which `new` calls |

Each generated function here is a `MemMap` operation at a fixed kind and field
([`design.md`](design.md#operations)): `Graph.edge.get2` is `get2`, `Graph.node.modifyLabel` is
`modify`, and `Graph.node.labelU` and `Graph.node.setLabelU` are `getA` and `setA`. Their laws are
`MemMap`'s too: `Graph.edge.get2_eq` is `MemMap.get2_eq`, and `Graph.node.setLabelU_eq` says the
`U` form writes what the checked form writes.

The checked getters and setters are never wrong to use. In the churn benchmark, written with
them alone, the store took 7% more time over the whole workload, and 14% more in the
steady state that deletes, inserts and probes
([Performance](#the-churn-adding-deleting-reusing-a-slot-reading-a-stale-handle)).

## Fields that own what they point at

A store with `free` leaves open one question no type in it answers: when is it safe to free an
object? Take a chain of cells, each holding the next:

```lean
slot_schema Stack where
  cell where
    value : UInt32
    next : cell?
```

A cell further down the chain is reachable only through the cell above it. Free the upper one and
forget the lower one, and the lower one is lost. Free the lower one and keep the upper one, and the
upper one holds a handle to a dead object: still safe to read, because a dead handle reads the
field's default, but every step down the chain now has to check whether it arrived anywhere. The
store cannot tell which of the handles to an object is the one that decides how long it lives —
**so the schema says so.** Write a field as the kind's bare name with a `?` after it, as
`next : cell?` above, and the field *owns* what it holds.

### The two rules

Owning is not advice; the store enforces it, as two rules:

1. **At most one own field holds any one object.** That field is the object's **owner**.
2. **An object that has an owner is freed only through its owner.**

The two rules and one condition of `put` keep one fact true: **in a store `s`, an own field of an
object alive in `s` is empty or holds an object alive in `s`** (`alive_childA`). The rules keep a
`free` from killing what a field holds. The condition, that `put` links only a live child, keeps a
field from taking in an object that is already dead. Everything below follows: what you may do to
an own field is whatever keeps the rules and the fact true, and what the store hands you back for
free is what the fact makes safe.

### The fact removes the check on the way down

Say cell `c` is alive in store `s`. `Stack.cell.nextU s c` reads `c.next` with no liveness check,
and gives `0` or the handle of a cell alive in `s`. `Stack.cell.alive_next` — the fact above, at
the field `next` — turns "alive in `s`" and "not `0`" into the proof the next read needs. So a walk
down a chain checks once at the top and never again:

```lean
def total (s : Stack.Store) (fuel : Nat) (acc : UInt32) (c : Stack.CellPtr)
    (hc : Stack.cell.alive s c := by own_tactic) : UInt32 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc := acc + Stack.cell.valueU s c        -- no check
    let q := Stack.cell.nextU s c                 -- no check
    if h : q.raw = 0 then acc else total s fuel acc ⟨q.raw⟩
```

The liveness proof is the **last** parameter, because Lean fills an `autoParam` only once the
arguments have run out; `fuel` and `acc` therefore come first.

The proof is about one store. `total` reads `s` and changes nothing in it, so each step's proof
holds where the next read happens. Free the next cell through its owner, by contrast, with
`s.freeAt c Stack.CellOwn.next`: `c` is still alive, but the cell its `next` held is dead. A proof
about `s` says nothing about the new store until a law of the operation carries it across, or a
check makes it again.

### Rule 2 is why `free` is refused on an owned object

If `free` took a cell that another cell's own field holds, that field would hold a dead object:
`alive_childA` would be false, and the unchecked read above would be reading a dead object's
words. So in an owning store `free` asks for a proof that nothing owns what it frees:

```lean
let s := Stack.cell.free b.store b.ptr        -- `b.ptr` is the root: nothing owns it
```

A cell that does have an owner is freed **through** the owner: `s.freeAt c Stack.CellOwn.next`
takes the child out of the field and frees it as one operation, so nothing in between can make
either half refuse.

### What `put` asks for, one reason each

`Stack.cell.putNext s p c` fills `p`'s own field with `c`, and asks for four things:

- **`p` alive.** The field is in `p`'s words, and a dead object's words are not there to be
  written.
- **`c` alive.** This is the condition that keeps the fact true where a link is made; the rules
  alone would not. Free an unowned `b`, and nothing owns it, so neither rule speaks of it. A `put`
  that took its stale handle would leave a live `a` whose `next` names a dead slot.
- **Nothing owns `c`.** Otherwise `c` would have two owners and rule 1 would be false. The only
  other way out would be for `put` to detach `c` from the owner it had — a write to a field the
  call does not name.
- **`p`'s field is empty.** Otherwise what it held would lose its owner without anyone asking for
  that, and nothing would be left holding it. An operation that swapped the child and handed back
  the old one could keep the fact too; `put` only fills, and `take` is the call that empties.

So ownership **moves** rather than copies. `Stack.cell.takeNext s p` empties the field and hands
back what was in it, alive and with no owner — which is exactly what `putNext` asks of a child.
`take` and then `put` is how a child changes owners.

### What a freed object's children do: leak, not dangle

`free` clears the owner word of everything the freed object's own fields held, and those children
stay **alive and unowned**. They are leaked: nothing points at them any more unless you kept a
handle.

![free c is refused while p owns c; free p leaves c alive and unowned](img/free-owned.svg)

*Left: `free` is refused on an owned cell, because of rule 2. Right: freeing the owner leaves the
child alive with no owner, so no own field holds a dead cell.*

That is a choice, and the alternative is worse. A `free` that left the children owned by the dead
object would leave each child owned by a field that is no longer there, and rule 2 frees a child
only through its owner, so no call could ever free it. A leaked object, by contrast, is still
alive, still readable through a handle, and still free-able.
Freeing the children along with the parent is the third option and is not taken: it makes `free`
walk a chain of unknown length — no longer constant time, and in need of a termination argument
that `put` does not currently supply. `TODO.md` has it.

To free a chain, walk it: read the child, free the parent, carry on with the child.

### Weak pointers are the other kind of reference

A field written `Ptr cell` or `Ptr? cell` is a **weak** handle, and it is what every reference that
does not decide a lifetime should be. Many weak pointers may name one object; none of them keeps it
alive; and reading through one is checked — `Stack.cell.alive` first, or the getter's default
answer on a dead handle. In the owning version of the graph above, `firstEdge` and `next` own, which is what makes the
edge list a thing with a lifetime, while `src` and `dst` stay weak, which is what lets two edges
arrive at one node.

### Ownership is not a forest

`put` accepts a child that is the owner's own ancestor, so a cycle of owners can be built and
nothing in the store refuses it (`TODO.md`). The two rules and the fact still hold of a cycle —
one owner each, each freed through its owner, every link to a live object — so the unchecked
reads stay sound; what a cycle costs is termination. A walk down own fields therefore takes a
`fuel` argument, as `total` above does, or a termination argument of your own.

### What the command generates for an own field

An owning schema generates everything above but `newBatch` for its data fields, under the same
names. An own field adds the functions below.

**An own field starts empty**: the `?` in `next : cell?` says the field may hold nothing, and
`new` takes the data fields only —

```lean
#check Stack.cell.new
-- Stack.cell.new : Stack.Store → (value : UInt32) → Alloced Stack.CellPtr Stack.Store
```

— and the field is filled afterwards, with `putNext`, or by allocating one of the two objects
straight into its place beside the other: `newIntoNext` allocates the child into the field of a
parent that is already there, and `newOwningNext` allocates the parent of a child that is already
there and has no owner. Each is the allocation and the `put` with nothing in between. For
`next : cell?` the names are:

| name | what it is |
|---|---|
| `Stack.cell.next` | reads the field, checked |
| `Stack.cell.nextU` | reads it given that the cell is alive |
| `Stack.cell.putNext` | fills an empty field |
| `Stack.cell.takeNext` | empties it and hands back what it held, as `.taken` and `.store` |
| `Stack.cell.newIntoNext` | allocates a cell into the field of a cell that is already there |
| `Stack.cell.newOwningNext` | allocates a cell whose field holds a cell that is already there |
| `Stack.cell.pushNext` | allocates a cell into the field and hangs what the field held under it ([below](#a-new-head-for-an-owned-list-in-one-operation)) |
| `Stack.cell.owned` | whether some own field holds this cell |
| `Stack.cell.free` | frees a cell nothing owns |
| `Stack.cell.alive_next` | what a live cell's field holds is alive |
| `Stack.CellOwn.next` | the field itself, where an operation asks for one: `s.freeAt c …` |

The last two allocations are a mirror pair, and which one a program wants is which end it builds
from. A tree grown downwards from its root is a run of `newIntoNext`: the parent is there, the
child is new. A list or a stack grown from its last element is a run of `newOwningNext`: the child
is there with nobody owning it, and the new object is the one that takes it over — which is a
push. `newOwningNext` hands back a cell that is alive and that nothing owns, so it is a root in
its turn and the next push may be handed it.

An operation that cannot run under every condition comes in three forms, as `a[i]`, `a[i]?` and
`a[i]!` do for an array: `putNext` takes the conditions as proofs, `putNext?` tests them and
answers `none`, `putNext!` tests them and panics, leaving the store as it was. So do `takeNext`
and `free`. The two allocations come in the proved form only; where their conditions are not to be
had, do the two steps by hand and let the second one test — which is what `push!` below is.

### A handle that arrives from outside

A stack of three cells, built and read with no proof written anywhere:

```lean
def sum3 : UInt32 :=
  let a := Stack.cell.new Stack.Store.empty 1
  let b := Stack.cell.newOwningNext a.store a.ptr 2
  let c := Stack.cell.newOwningNext b.store b.ptr 3
  total c.store 8 0 c.ptr                      -- 6
```

Each push needs two facts about the cell it is handed — alive, and owned by nothing — and in that
chain `own_tactic` has them, because the proofs are `autoParam`s and it fills one by looking at the
operations the store it is given was made by: `b.store` and `b.ptr` are the call above, and
`newOwningNext`'s laws say what that call left alive and unowned.

A handle a function was *handed* has no such history. So **the function says what it needs about it
in its signature**, as `total` does above: `hc : Stack.cell.alive s c` is not a proof the body
writes, it is a condition on the caller, and `own_tactic` fills it at each call site where the
fact is to be had. A signature of that shape is the data structure's invariant written down: the
two facts `newOwningNext` asks about the cell it is handed say, together, that that cell is the
root of a stack.

Writing an *operation* of your own, rather than a reader, takes one step more than this, and
[Extending it](#extending-it-an-operation-of-your-own) below is that step.

### Or test the conditions instead

Where the facts are not to be had — a handle read out of a file, one the surrounding code has lost
track of — the `!` form takes the same arguments and tests the conditions when it runs:

```lean
def push! (s : Stack.Store) (top : Stack.CellPtr?) (v : UInt32) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  match top.toOption with
  | none => r
  | some o => ⟨r.ptr, Stack.cell.putNext! r.store r.ptr o⟩
```

What that gives up: handed a dead or already owned cell, `putNext!` panics, gives back the store it
was handed, and the new cell's `next` stays empty — so the old chain is still in the store, with
nothing owning its head, and is leaked rather than linked. `putNext?` is the same test with a
`none` to look at in place of the panic. Nothing is proved about the result either, so a walk over
it reads through the checked getters rather than `nextU`.

### Reading a result, and why the `match` binds an equation

Each result is bound whole — `let r := …`, `let t := …` — and read through `.ptr`, `.store` and
`.taken`. A pattern that binds the store to a name of its own, `let ⟨o, s⟩ := …` or the same in a
`match`, leaves nothing in the context saying where that store came from, and the tactic has
nothing to work from; the conditions are then yours to pass, or to have tested by a `?` or `!`
form.

A `match` on a `Ptr?` binds its equation for the same reason — `match h : …`, not `match …`:

```lean
def insertAfter (s : Stack.Store) (c : Stack.CellPtr) (v : UInt32)
    (hc : Stack.cell.alive s c := by own_tactic) : Stack.Store :=
  let t := Stack.cell.takeNext s c                 -- the old tail: alive, and now unowned
  let r := Stack.cell.newIntoNext t.store c v      -- the new cell, owned by `c`
  match h : t.taken.toOption with
  | none => r.store
  | some o => Stack.cell.putNext r.store r.ptr o   -- the old tail belongs to the new cell
```

`h : t.taken.toOption = some o` is what the laws about a `take` are stated over: `alive_taken` and
`owned_taken` say that *what came out* is alive and has no owner. Without `h` there is nothing for
them to apply to, and the `putNext` asks for its proofs in writing.

All of this section is `Test/Stack.lean`. What the tactic can and cannot get for you, and the
laws, are in [`design.md`](design.md).

### A new head for an owned list, in one operation

`insertAfter` above is three operations: a `take`, an allocation into the field and a `put`. Where
a field is the head of a list — the kind it holds has exactly one own field that holds that same
kind — `slot_schema` generates the three as one, named `push` and the field. For a graph whose
nodes own their edge lists,

```lean
slot_schema OwnGraph where
  node where
    label : UInt32
    firstEdge : edge?
  edge where
    src : Ptr node
    dst : Ptr node
    next : edge?
```

a new edge at the head of `a`'s list, with the old head moved under it, is written either way:

```lean
-- the three steps
def addEdge (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  let t := OwnGraph.node.takeFirstEdge s a               -- the old head: ownership moves out
  let r := OwnGraph.node.newIntoFirstEdge t.store a a b  -- the new head, owned by `a`
  match h : t.taken.toOption with
  | some o => OwnGraph.edge.putNext r.store r.ptr o      -- the old head is the new edge's now
  | none => r.store

-- the one operation
def addEdge1 (s : OwnGraph.Store) (a b : OwnGraph.NodePtr)
    (ha : OwnGraph.node.alive s a := by own_tactic) : OwnGraph.Store :=
  (OwnGraph.node.pushFirstEdge s a a b).store
```

`pushFirstEdge s a src dst` takes the node and the new edge's data fields, and hands back the new
edge and the store, as `.ptr` and `.store`.

- **Its one condition is that `a` is alive.** The field need not be empty, which is what
  `newIntoFirstEdge` asks: an old head is not an obstacle, it is what goes under the new one.
- **It is proved equal to a reference push that allocates first.** For every schema,
  `OwnMap.pushOwnW_eq` says a push gives the same new handle and the same store as
  `OwnMap.pushRefW`: allocate the new edge, `take` the old head, `put` it under the new edge if
  there was one, `put` the new edge in `a.firstEdge`. So what is proved of an allocation, a `take`
  and a `put` is proved of a push, and `own_tactic` has the laws of a push among its facts: the
  new object is alive and owned, the field holds it, its own field holds the old head, and every
  other live object keeps its own fields.
- **The three steps above take the old head first, and that order is tested, not proved.**
  `Test/Macro.lean` builds a ring of three nodes and six edges with `addEdge`'s steps and with the
  push, and compares what a caller can read of each node and edge: liveness, ownership and fields.
  The two orders are set side by side in [`design.md`](design.md#a-push-in-one-pass).
- **It is one pass where the three steps are three.** Each of the three steps takes a table out
  of the store, changes a word and puts the table back, and between them the node's field is
  emptied and then filled and the old head's owner is cleared and then set. The push writes each
  of those once, and fills the new edge's `next` in the run of writes that allocates the edge.
  What that is worth is in [Performance](#performance).

`OwnGraph` gets `OwnGraph.node.pushFirstEdge` and `OwnGraph.edge.pushNext`, and `Stack` above gets
`Stack.cell.pushNext`, which does what `insertAfter` does. The three steps stay worth knowing:
they are what the rules are stated over, and what there is to write where a field is not the head
of a list. `addEdge`, `addEdge1` and the ring test are in `Test/Macro.lean`.

## Extending it: an operation of your own

Everything above is a call to an operation the library generated, and not one of them needed a
proof written: `own_tactic` filled every condition. Compose two of them into an operation of your
own, and the call after it stops going through.

Here is a push composed by hand — the allocation and the `put` that `newOwningNext` does in one
step — with the two facts it needs about the root it is handed in its signature:

```lean
def push (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha : Stack.cell.alive s top := by own_tactic)
    (ho : Stack.cell.owned s top = false := by own_tactic) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  ⟨r.ptr, Stack.cell.putNext r.store r.ptr top⟩
```

That compiles, and its body writes no proof. A second push onto its result does not compile:

```lean
let a := Stack.cell.new Stack.Store.empty 1
let b := push a.store a.ptr 2
let c := push b.store b.ptr 3        -- fails here
```

```
own_tactic could not prove this condition of the operation.
b : Alloced Stack.CellPtr Stack.Store := push a.store a.ptr 2 ⋯ ⋯
⊢ Stack.cell.alive b.store b.ptr = true
```

### What the tactic knows

`own_tactic` does not search. It is one `simp` with a fixed set of lemmas — the set is called
`own_facts` — and `rfl`, `assumption` or `decide` at the bottom. The set holds one small law per
library operation, each saying what that operation does to the three things a condition is ever
about: whether an object is alive, whether something owns it, and what an own field holds.
`alive_put` says a `put` changes nobody's liveness; `owned_taken` says what a `take` hands back
has no owner; `child_allocOwningW` says the new object's field holds the child it was given. There
are seventy-five of them in `Own.lean`, and eighteen places in the macro where a generated
definition or law is given the same tag.

So the way the tactic proves a condition is to rewrite the store it is looking at back through the
operations that made it, until what is left is `rfl` or a fact the context already holds.
`b.store` above is a call to `push`. `push` is a name the set has no law about, and nothing in the
context says anything about it, so the rewriting stops there and the condition is left standing.

Unfolding `push` anyway is not something the tactic may do on its own: unfolding whatever
definition it meets is how a `simp` call stops terminating, and what a function of yours does
between two library calls is not for the tactic to assume. **The way across is that your operation
joins the set, and you choose how.**

### ① Let the tactic unfold it

The least work, and what to reach for first — put the definition itself in the set:

```lean
@[own_facts] def push (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha : Stack.cell.alive s top := by own_tactic)
    (ho : Stack.cell.owned s top = false := by own_tactic) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  ⟨r.ptr, Stack.cell.putNext r.store r.ptr top⟩
```

That is the whole change: one attribute, and no theorem. `simp` now unfolds `push` into the `new`
and the `putNext` it is made of, the laws about those two apply as they do anywhere else, and the
chain of three pushes compiles with nothing written. This is not a way around the contract, it is
the contract: every operation a schema generates carries the same attribute — `new`, `putNext`,
`takeNext`, `newIntoNext`, `newOwningNext` — and the tactic gets through a generated name by
unfolding it to the store operation underneath, exactly as it now gets through `push`.

What you give up: your callers get whatever the body happens to support, and that changes when the
body changes.

### ② Write the guarantees down as laws

When the operation is API — other code depends on it, and you would rather promise two facts than
a body — state them as theorems and tag those instead:

```lean
@[simp, own_facts] theorem alive_push (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32) (ha ho) :
    Stack.cell.alive (push s top v ha ho).store (push s top v ha ho).ptr = true := by
  simp +zetaDelta only [push, own_facts, *]

@[simp, own_facts] theorem owned_push (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32) (ha ho) :
    Stack.cell.owned (push s top v ha ho).store (push s top v ha ho).ptr = false := by
  simp +zetaDelta only [push, own_facts, *]
```

Each proof is one line, and it is the tactic's own method written out: `+zetaDelta only [push, …]`
unfolds the `let`s and `push` itself, `own_facts` carries the fact across the two operations
inside, and `*` is the `ha` and `ho` of the signature. Two laws is the usual number — what a
result is for is to be alive and to have no owner — and a third says what a field holds, where a
caller should be able to rely on that.

What you give up: two declarations to keep true. What you get: the body is free to change, and the
laws say exactly what a caller may lean on. This is the way the library takes for the operations
underneath the generated ones — `allocOwning` is an `alloc` and a `put`, and what the set holds
about it is `alive_allocOwning_self`, `owned_allocOwning_self`, `child_allocOwning` and the rest,
not its body.

### ③ Where the facts are not to be had

Both ways above carry facts that exist. A handle read out of a file, or one the surrounding code
has lost track of, has neither history nor invariant, and then no signature and no law about it
would be honest: the operation tests the condition when it runs instead, with the `?` and `!`
forms [above](#or-test-the-conditions-instead). Say in the documentation what yours does when the
test fails, because that is the part the types no longer cover — `push!` panics, hands back the
store it was given, and leaves the old chain in the store with nothing owning its head, leaked
rather than linked.

All three are in `Test/Stack.lean`, compiled on every build.

## When `slot_schema` cannot declare a law

Most theorems `slot_schema` generates are a library law applied to your kinds and fields. Two
are proved anew for each schema, while the schema is declared, because each is about code the
command has just written:

| law, after `<kind>.` | generated for | says |
|---|---|---|
| `new.eq_alloc` | every kind | `new` puts each argument in the data field it is named after |
| `newBatch.eq_allocSeq` | every kind, if no field owns | `newBatch` is `m` allocations in a row |

Two things can stop one of them. `slot_schema` reports each as an error on the `slot_schema`
line, naming the law and the kind, and it reports the two differently. In both cases the rest of
the schema is still declared, so code after the schema that uses it still elaborates and does not
add errors of its own. The messages below are Lean's, with line breaks added.

**The name is already taken.** Each law's name is the operation's name with one more part
(`new.eq_alloc`), so nothing the schema generates can have it; only a declaration of your own can.
A theorem of yours declared before the schema, at the law's name:

```lean
theorem Pt.point.new.eq_alloc : True := trivial

slot_schema Pt where
  point where
    x : UInt32
    y : UInt32
```

```
error: `slot_schema` cannot declare `Pt.point.new.eq_alloc`, the law of the constructor of kind
`point`: that name is already declared.

The law of `Pt.point.new` is always `Pt.point.new.eq_alloc`; rename or remove the declaration
that has that name.
```

What to do: rename or remove your declaration, as the message says. The law's name is fixed.

The name taken can also be the operation's own. With a `def Q.point.newBatch` of yours declared
before a schema `Q` of the same shape, Lean reports `` `Q.point.newBatch` has already been
declared ``, and `slot_schema` adds the error below. Rename your declaration there too.

```
error: `slot_schema` could not declare `Q.point.newBatch`, the batch constructor of kind `point`
(see the error with this one), so its law `Q.point.newBatch.eq_allocSeq` is not declared either.
```

**The proof fails.** The message starts "`slot_schema` could not prove" and the law's name, says
what the law would have shown, and then says "This is a bug in `slot_schema`." Lean's own errors
from the failed proof are reported with it. Your schema did not cause this. It means the
operation the law is about may store a value in a field other than the one its argument names:
the law is how the library checks that, and the check did not go through. When the macro's
mapping from arguments to fields was reversed on purpose, this is the error each of the two
laws gave.

What to do: do not rely on the operation the message names, since nothing proves where it puts
its values. Report the schema that triggers it as a bug in `slot_schema`. The rest of the schema
is declared and can be used.

## Threading the store with a monad, if you like

Passing the store along by hand, as above, is all the library asks for and is what the rest of
this documentation uses. If you would rather have a monad thread it for you, `StateM` does:
`modifyGet` for an operation that returns something and the changed store, `modify` for one that
only returns the changed store, `get` to read it. `modifyGet` asks for a pair, so a result goes
through `.pair`.

```lean
def ring3LabelM : StateM Graph.Store UInt32 := do
  let a ← modifyGet (Graph.node.new · 1 .nil |>.pair)   -- a node with label 1, no edges
  let b ← modifyGet (Graph.node.new · 2 .nil |>.pair)   -- a node with label 2
  let e ← modifyGet (Graph.edge.new · a b .nil |>.pair) -- an edge a → b
  modify (Graph.node.setFirstEdge · a (.of e))          -- hang it on a's edge list
  return Graph.node.label (← get) (Graph.edge.dst (← get) e)
```

`StateM` is pure — it is a function from a store to a result and a store, not an effect — so
running it gives you an ordinary value and nothing has to happen in `IO`. Start it on a store with
`run'` for the result alone or `run` for the result and the final store:

```lean
ring3LabelM.run' Graph.Store.empty          -- 2 : UInt32
ring3LabelM.run  Graph.Store.empty          -- (2, the store) : UInt32 × Graph.Store
```

This is a writing, not a layer: the library has no monad in it, nothing is wrapped, and the
monadic version and the functional one are the same program — `Test/Macro.lean` proves
`ring3LabelM.run' Graph.Store.empty = ring3Label` by `rfl`. The theorems carry over as they are:
`Graph.node.label_set_self` proves

```lean
StateT.run' (m := Id)
  (do modify (Graph.node.setLabel · p v); return Graph.node.label (← get) p) s = v
```

with no lemma about the monad. The store stays changed in place, too: `lincheck`'s `monad` variant
runs the ring workload written this way at `n` and `2n` and checks the time grows linearly, which
it would not if a `get` left a second reference around for the next write to copy.

## Performance

**The ring** frees nothing while it runs: it prices the guarantees for a program that does not
use them. **The churn** deletes objects, reuses their slots and reads stale handles: it prices a
program that does. **In both tables FlatStore is 100%**: a cell is that row's time as a share of
FlatStore's, so above 100% is slower than FlatStore and below is faster. The measurements in ms
and how to reproduce them: [`benchmarks.md`](benchmarks.md).

### The ring: what the guarantees cost when they are not used

| n = 10⁶, FlatStore = 100% | `build` | `bump` | `sum` | `free` | **whole** |
|---|---|---|---|---|---|
| `Array` + index, loops by hand | 87% | 79% | 52% | 4280% | **97%** |
| `Array` + index, `for` loops | 87% | 132% | 244% | 6600% | **154%** |
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** |
| FlatStore, own field | 215% | 84% | 83% | 100% | **155%** |
| `Std.HashMap` | 149% | 153% | 278% | 14790% | **234%** |

- The hand-written `Array` loops take 97% of FlatStore's cycles, and the `for` version 154%.
  Neither supports freeing an individual object.
- The hand-written loops are ahead while the graph is built and walked. FlatStore makes that up when
  it drops the graph, in 0.5 ms against the arrays' 21.4 and 33.0 ms.
- `Std.HashMap` is behind in every phase.

### The churn: adding, deleting, reusing a slot, reading a stale handle

**A structure is compared only if a deletion gives memory back for a later insertion to use.**

| n = 10⁶, FlatStore = 100% | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | **eight phases** |
|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** | **100%** |
| Build your own | 90% | 69% | 363% | 108% | 125% | 101% | 91% | — | **105%** |
| `Std.HashMap` | 104% | 245% | 879% | 177% | 114% | 278% | 361% | — | **285%** |
| *tombstones, flat: does not reclaim, not compared* | *49%* | *69%* | *166%* | *86%* | *25%* | *72%* | *65%* | *—* | *73%* |

| eight phases, FlatStore = 100% | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| Build your own | 108% | 105% | 97% |
| `Std.HashMap` | 234% | 285% | 262% |

- **Build your own** takes 105% of FlatStore's time at 10⁶ objects, and 108% and 97% at the other
  sizes. This is the same structure written by hand in the best layout we know, with no
  theorems. The aim is to be level with this row. It is well ahead in `read` (69%), and FlatStore
  is well ahead in `delete`.
- **`Std.HashMap`** takes 285% at 10⁶ objects. It is close on `fill` and behind elsewhere.
- `drop` has no percentage: dropping the store takes no longer than the benchmark's own driver does.

<details>
<summary>What the rows and columns are</summary>

The ring is 10⁶ nodes with two edges each: `build` allocates them, `bump` writes along every
edge, `sum` reads along every edge, `free` drops the structure. Its phase columns are time;
**whole** is the process's cycles with the cost of starting Lean's runtime taken off.

- **`Array` + index** is a record per object in an `Array` and a `Nat` index for a pointer. It
  cannot free an object or tell a stale index from a live one.
- **FlatStore** is the generated store, walked as in [Walking a list](#walking-a-list). The
  **own field** row has its edge lists owned and built with
  [`pushFirstEdge`](#a-new-head-for-an-owned-list-in-one-operation).
- **`Std.HashMap`** is records under an id counter, with room reserved for all of them.

The churn is 10⁶ objects of two `UInt32` fields: `fill` inserts them, `read` reads each once in
random order, `delete` deletes a random half, `stale` probes each original handle once, half of
them dead, `refill` inserts into the freed slots, `mixed` is 16 rounds of deleting, inserting and
probing, `scan` reads every live object, `drop` drops the structure. Every cell has the
benchmark's own driver taken off: its random numbers and handle table, run with no structure.

- **FlatStore** tests a handle's liveness once and reads and writes with the proof in hand
  ([above](#one-liveness-test-for-several-accesses)). With the checked getters and setters alone
  it takes 107% of this row's time.
- **Build your own** is what someone writes instead of this library to free objects, reuse their
  slots and recognise a stale handle: a slot array, a free list and a generation in every slot
  and handle. Rust's crates for it are called generational arenas; it is not an allocator that
  only grows. Its first writing that comes to mind, a record per slot updated with
  `Array.modify`, allocates on every delete and reuse and takes 283% of FlatStore's time.
- **`Std.HashMap`** is `Std.HashMap Nat Rec` under an id counter, with room reserved.
- **Tombstones, flat** marks a slot dead and never reuses it, so its memory only grows.

</details>

<details>
<summary>What the benchmarks do not show</summary>

- The ring frees nothing, visits objects in the order they were allocated, and its **whole** is
  one build, one write, one read and one drop; a program weighs the phases its own way.
- The churn has one kind of object of one size, no object that holds a handle to another, a live
  set of fixed size probed uniformly, and `2n` insertions in all, so a structure that never
  reuses a slot is not charged for growing.
- `scan` follows the driver's table of handles: the library has no operation that visits every
  live object of a kind.
- A percentage is good to several points. Each main row uses 40 processes per size.

</details>

## More

- [`design.md`](design.md) — schemas, handles, operations, theorems, ownership, limits; with real
  numbers: [the two memories](design.md#one-table-two-memories-with-real-numbers),
  [the header word and the alive test](design.md#the-header-word)
- [`benchmarks.md`](benchmarks.md) — every variant, time and instructions, how to reproduce them

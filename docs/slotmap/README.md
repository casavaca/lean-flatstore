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
kind a function that creates an object (`Graph.node.new`), a getter and a setter per field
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
shown there, which tests once at the top and not again.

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

On a dead handle it gives each field's default, as the two getters would.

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
another value. A second write to the changed store needs a proof about that store, which the
generated `alive_set` laws give ([`design.md`](design.md)); or use `modifyLabel`, which reads,
writes and tests once by itself. `Graph.node.setLabelU_eq` says the `U` form writes what the
checked form writes.

The checked getters and setters are never wrong to use. In the churn benchmark, written with
them alone, the store took about 7% more time over the whole workload, and 25% more in the
phase that probes handles of which half are dead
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

Owning is not advice; it is an invariant the store carries, and it has two parts:

1. **At most one own field holds any one object.**
2. **An own field of a live object is empty or holds a live object.**

Everything below follows from them: what you may do to an own field is whatever keeps the two
true, and what the store hands you back for free is what they make safe.

### Rule 2 removes the check on the way down

`Stack.cell.nextU` reads the own word of a cell you know is alive, with no liveness check, and
`Stack.cell.alive_next` says what came out of it is alive — which is the next step's proof. So a
walk down a chain checks once at the top and never again:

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

### Rule 2 is also why `free` is refused on an owned object

If `free` took a cell that another cell's own field holds, that field would hold a dead object and
rule 2 would be false — and then the unchecked read above would be reading a dead object's words.
So in an owning store `free` asks for a proof that nothing owns what it frees:

```lean
let s := Stack.cell.free b.store b.ptr        -- `b.ptr` is the root: nothing owns it
```

A cell that does have an owner is freed **through** the owner: `s.freeAt c Stack.CellOwn.next`
takes the child out of the field and frees it as one operation, so nothing in between can make
either half refuse.

### Rule 1 is why `put` asks for four things

`Stack.cell.putNext s p c` fills `p`'s own field with `c`, and the four conditions are the rules
read back:

- **`p` alive, `c` alive.** Rule 2 speaks about a live object's field, and a dead object's words
  are not there to be written.
- **Nothing owns `c`.** Otherwise `c` would have two owners and rule 1 would be false. The only
  other way out would be for `put` to detach `c` from the owner it had — a write to a field the
  call does not name.
- **`p`'s field is empty.** Otherwise what it held would lose its owner without anyone asking for
  that, and nothing would be left holding it.

So ownership **moves** rather than copies. `Stack.cell.takeNext s p` empties the field and hands
back what was in it, alive and with no owner — which is exactly what `putNext` asks of a child.
`take` and then `put` is how a child changes owners.

### What a freed object's children do: leak, not dangle

`free` clears the owner word of everything the freed object's own fields held, and those children
stay **alive and unowned**. They are leaked: nothing points at them any more unless you kept a
handle.

That is a choice, and the alternative is worse. A `free` that left the children owned by a dead
object would make rule 2 false, and rule 2 is what every unchecked read in the program rests on;
a leaked object, by contrast, is still alive, still readable through a handle, and still free-able.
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
nothing in the store refuses it (`TODO.md`). The two rules still hold of a cycle — one owner each,
every child alive — so the unchecked reads stay sound; what a cycle costs is termination. A walk
down own fields therefore takes a `fuel` argument, as `total` above does, or a termination
argument of your own.

### What the command generates for an own field

**An own field starts empty**, and the `?` in `next : cell?` is why: the parent is allocated before
the child exists, so there is a moment when the field holds nothing. `new` therefore takes the data
fields only —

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
- **It equals the three steps.** `OwnMap.pushOwnW_eq` says so for every schema, so what is proved
  of a `take`, an allocation and a `put` is proved of a push, and `own_tactic` has the laws of a
  push among its facts: the new object is alive and owned, the field holds it, its own field holds
  the old head, and every other live object keeps its own fields.
- **It is one pass where the three steps are three.** Each of the three steps takes a table out
  of the store, changes a word and puts the table back, and between them the node's field is
  emptied and then filled and the old head's owner is cleared and then set. The push writes each
  of those once, and fills the new edge's `next` in the run of writes that allocates the edge.
  What that is worth is in [Performance](#performance).

`OwnGraph` gets `OwnGraph.node.pushFirstEdge` and `OwnGraph.edge.pushNext`, and `Stack` above gets
`Stack.cell.pushNext`, which does what `insertAfter` does. The three steps stay worth knowing:
they are what the rules are stated over, and what there is to write where a field is not the head
of a list. `addEdge`, `addEdge1` and a ring built both ways and compared word for word are in
`Test/Macro.lean`.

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

Two benchmarks are published, and they answer different questions.

- **The ring** builds a graph, writes along it, reads along it and drops it. It frees no object
  while it runs, so it says what FlatStore's guarantees cost a program that does not use them,
  against an `Array` under an index, which has none of them.
- **The churn** adds objects, deletes them, reuses their slots and reads through handles that
  have died. It says what a program that does use them pays, against the two things such a
  program would otherwise be written on: the same structure built by hand, and a hash map.

Neither is a single number. Each is timed phase by phase, and how the phases weigh against each
other is the reader's program's business and not the benchmark's.

How both were measured: one core of a Ryzen 7 3700X, each run in its own process, 40 processes
per row, the median. A cycle is one tick of the core's clock and an instruction is one machine
instruction executed, both counted by `perf stat` over the whole process, kernel included; ms is
`task-clock`, the time the process spent on the core, and a phase's ms is the benchmark's own
clock read before and after it. The core ran at 4.2 GHz.

### The ring: what the guarantees cost when they are not used

It builds a ring of 10⁶ nodes with two edges each (`build`), walks every edge list adding one to
the label it reaches (`bump`), reads every node and its neighbours (`sum`), and drops the whole
structure (`free`).

**It frees no object while it runs.** No slot is reused and no stale handle is read, so nothing
a slot map has over an `Array` is exercised. Each row is the code a user of that library would
write for it: `Array` gets two rows because both are written in practice, and every other library
gets one.

| n = 10⁶, whole ring | cycles, startup taken off, `Array` `for` = 100% | cycles, whole process, `Array` `for` = 100% | ms | cycles ×10⁹ | instructions ×10⁹ |
|---|---|---|---|---|---|
| `Array` + index, loops optimized by hand | 67% | 72% | 155.6 | 0.653 | 1.549 |
| `Array` + index, `for` loops | 100% | 100% | 216.9 | 0.909 | 2.257 |
| **FlatStore** | **130%** | **126%** | 272.9 | 1.142 | 3.352 |
| **FlatStore, schema with an own field** | **153%** | **146%** | 315.8 | 1.323 | 3.690 |
| `Std.HashMap`, capacity reserved, `for` loops | 161% | 152% | 330.6 | 1.385 | 3.460 |

The rows are in order of cost, cheapest first. The ms, cycles and instructions columns are the
whole process. The last two rows are 4% apart here and were level in the round before, 1.3530
and 1.3533·10⁹ cycles; a row moves by more than that between rounds
([below](#how-far-to-trust-a-percentage)), so they are roughly level.

- **`Array` + index** is each object a record in an `Array` and a `Nat` index for a pointer. It
  cannot free an object and cannot tell a stale index from a live one. The `for` row walks an edge
  list with a `for` and a cursor; the row optimized by hand is the same code with its two reading
  loops rewritten as tail recursions, which is what someone optimizing it would do.
- **FlatStore** is the store `slot_schema` generates, with the edge lists walked by `walkNext` and
  `foldNext` as in [Walking a list](#walking-a-list), one getter per field and `setLabel`.
- **FlatStore, schema with an own field** is the same graph with `firstEdge : edge?` and
  `next : edge?`. Its lists are built with the generated `pushFirstEdge`
  ([above](#a-new-head-for-an-owned-list-in-one-operation)) and walked by the recursion of
  [Rule 2](#rule-2-removes-the-check-on-the-way-down), which are the ways this page teaches for an
  owned list.
- **`Std.HashMap`** is records in a hash map under an id counter, walked with a `for` and a
  cursor. Both maps are made with room for all their entries, as the `Array` rows' arrays are.
  FlatStore has no way to reserve, so it is the one of the three that grows while it allocates.

**Startup.** Every process spends a fixed amount starting Lean's runtime before the benchmark
begins: 0.124·10⁹ cycles, 0.178·10⁹ instructions and 29.6 ms here, measured by a variant that does
nothing else (`startup`). It does not depend on `n` and is the same for every row, so it pulls
every share toward 100%. The first column has it subtracted from both rows before the share is
taken, and is the one to read; the second is what a process costs as run.

### The ring, phase by phase

One figure for the whole ring is one `build`, one `bump`, one `sum` and one `free` added up, and
that weighting is this benchmark's and nobody else's. `build` is 59% of FlatStore's four phases
and 31% of the `Array` `for` code's, so a program that builds once and then reads many times sits
somewhere else. The phases, median of the same 40 processes:

| n = 10⁶, ms | `build` | `bump` | `sum` | `free` | the four |
|---|---|---|---|---|---|
| `Array` + index, loops optimized by hand | 57.65 | 29.80 | 12.60 | 25.45 | 125.50 |
| `Array` + index, `for` loops | 57.35 | 47.35 | 48.40 | 33.75 | 186.85 |
| **FlatStore** | 142.85 | 57.20 | 36.50 | 5.40 | 241.95 |
| **FlatStore, schema with an own field** | 193.80 | 52.90 | 33.50 | 6.20 | 286.40 |
| `Std.HashMap`, capacity reserved, `for` loops | 105.95 | 59.10 | 59.45 | 75.95 | 300.45 |

FlatStore's time in each phase as a share of the other's, and in brackets the other's as a share
of FlatStore's:

| FlatStore, of | `build` | `bump` | `sum` | `free` |
|---|---|---|---|---|
| `Array`, `for` loops | 249% (40%) | 121% (83%) | 75% (133%) | 16% (625%) |
| `Array`, loops by hand | 248% (40%) | 192% (52%) | 290% (35%) | 21% (471%) |
| `Std.HashMap` | 135% (74%) | 97% (103%) | 61% (163%) | 7% (1406%) |

- **Building is where FlatStore is furthest behind**: two and a half times the `Array`'s time.
  An allocation writes a header word and takes a slot off a free list, which is what buys freeing
  and a handle that stays dead, where the array pushes a record into room it reserved.
- **Against the `Array` as most people write it**, writing along the edges takes about a fifth
  longer and reading takes about three quarters of the time. **Against the `Array` with its loops
  optimized by hand**, writing takes nearly twice as long and reading nearly three times.
- **Against the hash map**, building takes about a third longer, writing is level and reading
  takes about 60% of the time.
- **Dropping the structure is where FlatStore is cheapest**, about 5 ms against 25 to 34 for the
  `Array` and 76 for the hash map. A store is a few large arrays of words, and the others are a
  record allocated for every node and every edge, each of which is released on its own.

Earlier revisions of this page had no `free` column, and their `sum` was too large for the `Array`
and the hash map: the benchmark released the structure before it read the clock at the end of
`sum`. That is fixed, and what was said on the strength of it — that reading was level with the
hand-optimized `Array` — was wrong.

### The ring with the loops written the same way

The FlatStore row walks its lists with the walks the library generates, and the `Array` `for` row
with a `for` and a cursor, because that is what a user of each writes. They are not the same loop.
A `for` with a cursor allocates its state once per step, and the generated walk does not. With
both sides written one way, whole process, cycles:

| FlatStore, of `Array` | takes of the `Array`'s | the `Array` takes of its |
|---|---|---|
| each as its user writes it: generated walks, of `for` loops | 126% | 80% |
| both a `for` and a cursor | 166% | 60% |
| both a tail recursion written by hand | 171% | 59% |
| generated walks, of the `Array` optimized by hand | 175% | 57% |

So 126% is the figure for code as it is usually written, and 166% to 175% is what the store costs
over an `Array` when neither side's loop is helped or hindered.

### How far to trust a percentage

**To within several points.** The whole-process share of the ring's FlatStore row was measured in
six rounds on one day. FlatStore's code did not change between them: it executed the same
3.352·10⁹ instructions in each. Its cycles did not stay put.

| round | `Array` `for`, cycles ×10⁹ | FlatStore, cycles ×10⁹ | FlatStore, of `Array` `for` |
|---|---|---|---|
| first | 0.948 | 1.153 | 122% |
| second | 0.906 | 1.134 | 125% |
| third | 0.922 | 1.195 | 130% |
| fourth | 0.938 | 1.187 | 127% |
| fifth | 0.922 | 1.172 | 127% |
| sixth, the tables above | 0.909 | 1.142 | 126% |

So that share is **122% to 130%**. Each row moves by up to about 6% from round to round, and the
two did not move together. What is known to move FlatStore's cycles with its instructions fixed
is where the linker puts its code ([`benchmarks.md`](benchmarks.md), the note on bimodality), and
the benchmark was linked again between the rounds because other code in it changed; that this is
what happened across these rounds has not been checked on its own.

Only the fifth and sixth rounds have the startup measured, the phases timed correctly and a hash
map that reserves its capacity. The hash map of the first four did not, while the `Array` rows
did, so the figures those rounds gave against it — FlatStore at 67% to 71% of the hash map's
cycles, the owning schema at 86% — compared a map that grew with arrays that did not. That hash
map is still measured, as a probe, and takes 1.700·10⁹ cycles where the reserved one takes 1.385.

**The churn has been measured in one round.** There is no spread for it yet. The ring's
experience is that one row's cycles move by about 5% between rounds with its code unchanged, and
a churn percentage should be read with at least that much room.

### The ring's owning schema

**A schema with an own field takes 96% of `Std.HashMap`'s cycles in this round, which takes 105%
of its; they were level in the round before. It takes 116% of plain FlatStore's, which takes 86%
of its.** The extra is not in the walk: its `bump` and `sum` are a little quicker than the plain
store's, because a walk down an owned list tests nothing. It is in building the lists, 194 ms
against 143:

- An owning store keeps one more word per object, the back-pointer, which says which own field
  owns it. A push writes the new edge's, and the old head's when there is one, since it has a new
  owner. That is what `free` refusing an owned object rests on, and it is the part of the cost
  that is the mechanism's own.
- The push itself is one pass. `pushFirstEdge` fills the new edge's `next` in the run of writes
  that allocates it, and writes the node's field once. Written as the three steps it equals, a
  `take`, an allocation into the field and a `put`, the same benchmark takes 1.534·10⁹ cycles
  against 1.323, so the one pass takes 86% of the three steps' cycles.
- An allocation empties the new object's own fields in the same straight line of writes that
  fills its data fields, as the plain store's does.
- A push onto an empty list makes no heap allocation, as the plain store's push makes none.
- What is left over is the implementation's, and it is measured in instructions: building the
  ring executes 512 more a node than the plain store's `build`, two pushes to a node. A loop that
  pushes twice onto one list still allocates a store record and a table once a node. And the
  pass over the old head's back-pointer costs 37 instructions on a push that finds the list
  empty, where it writes no word: that is taking the back-pointer memory out of the store and
  putting it back.

The store is an `OwnMap` for every kind of the schema once one kind has an own field. What
ownership buys is `put` and `take`, and a `free` that cannot leave an own field holding a dead
object.

### The ring over `n`

The two FlatStore rows as a share of the other row's cycles, startup taken off, in the sixth
round:

| cycles, startup taken off | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| FlatStore, of `Array` `for` | 146% | 130% | 126% |
| FlatStore, of `Std.HashMap` | 91% | 81% | 78% |
| FlatStore with an own field, of `Array` `for` | 178% | 153% | 150% |
| FlatStore with an own field, of `Std.HashMap` | 111% | 95% | 92% |

At n = 125000 the `Array` `for` process is 59% startup, so a whole-process share at that size says
more about starting Lean than about the ring: FlatStore's is 119% there, against the 146% above.
Against the hash map both rows get relatively cheaper as `n` grows.

### The churn: adding, deleting, reusing a slot, reading a stale handle

**Who is compared.** A structure is compared here only if it gives memory back when an object is
deleted: the slot or the entry has to be usable by a later insertion. One that does not is doing
less, and does not pay for what it leaves out, so its time is shown for reference and no share is
taken of it.

One kind of object with two `UInt32` fields, and a driver that holds a table of handles. Two
things a program could use instead of the library are compared with it: a `Std.HashMap`, and
**Build your own**, the same structure written by hand, in the best layout we know how to write.

In short, at n = 10⁶ and with the driver's own time taken off, over the eight phases added up:

- FlatStore takes about **108% of Build your own's time**, which takes about 92% of FlatStore's.
  It is about 113% at n = 2·10⁶ and about 128% at n = 125000. So on this workload the library is
  a tenth or so slower than the best hand-written structure we could write, and further behind
  when the structure is small. The aim is to be level with it, and this is how far off that is.
  What the library offers beside a speed of that order is a theorem for every operation.
- FlatStore takes about **47% of the hash map's time**, which takes about 214% of FlatStore's;
  about 60% at n = 125000 and 49% at n = 2·10⁶.
- Filling is the phase it loses to both, and part of that is that they reserve their room and
  the store has no call that does.

Nine phases, each timed on its own:

| phase | what it does |
|---|---|
| `prep` | the driver alone: builds the random order that `read` and `stale` use, and its tables |
| `fill` | inserts `n` objects |
| `read` | reads each of the `n` live objects once, in a random order |
| `delete` | deletes a random half, one at a time |
| `stale` | probes each of the original `n` handles once, in random order: half are dead and have to be recognised as dead |
| `refill` | inserts `n / 2`, every one into a slot that was freed |
| `mixed` | sixteen rounds of deleting `n / 32`, inserting `n / 32`, and `n / 16` probes that read and write, half at live handles and half at original ones |
| `scan` | reads every live object through the driver's table, after the churn has scrambled it |
| `drop` | releases the whole structure |

`prep` is not the structure's work. It is there because `read` has to visit every object once in
an order that is not the order they were allocated in, which is the best case for any layout and
is what the ring does, and a fixed stride would be followed by the processor's prefetcher. So the
order is a real permutation, built once, outside the phases that use it.

Every contestant runs the same operations, decided by one seeded generator, and an object's
value is drawn from that generator too, so it cannot be worked out from the handle. Each prints a
checksum over every value read weighted by its position in the run, the number of dead handles
recognised, and the number of objects alive at the end, and all of them agree to the bit.

The rows:

- **FlatStore** (`churn-gen`): the store and the API `slot_schema` generates, written as
  [One liveness test for several accesses](#one-liveness-test-for-several-accesses) shows:
  `read` and `scan` use `get2`, and a probe that might hit a dead handle is
  `if h : alive s p then … keyU s p h …`, one liveness test for the two reads and the write.
  Written with a checked getter and setter per field and nothing else, it takes about 107% of
  this time over the eight phases, and 125% in `stale`, where nearly all of the difference is.
- **Build your own** (`churn-arena1l`): what someone writes who wants what the library does and
  does not want the library. It frees single objects, reuses their slots through a free list,
  and recognises a stale handle by a generation kept in the slot and in the handle. It is a slot
  map written by hand, with no theorem about it. Rust's crates of this kind, `thunderdome` and
  `generational-arena`, call it a generational arena; it is not an arena in the sense of an
  allocator that only grows and is released all at once. **Its standard is the best we know how
  to write**, since whoever builds their own is designing the layout. A slot is three consecutive
  `UInt32`s of one array, the generation and the two fields, and the free list is a second
  array; a handle is a slot number and a generation packed into one `Nat`; freeing bumps the
  generation. No slot is a heap object, and a deletion or a reuse allocates nothing, which was
  counted. It does not depend on what the data is. It does not retire a slot whose generation
  runs out, which the library does and proves. It took four writings to get here:
  [below](#build-your-own-in-four-writings).
- **`Std.HashMap`** (`churn-hashmap`) and an id counter, the map made with room for `n`. A
  deletion erases the entry, so its memory comes back; an id is never handed out twice, so a
  stale id is a key the map does not hold. Its checked lookup, `m[p]?`, returns an `Option`,
  which is a heap cell on every hit. This is `Std.HashMap Nat Rec` as a user of the container
  writes it: every entry is a list cell and a record, two heap objects.
- **A flat array of tombstones** (`churn-tomb-flat`), **which does not reclaim and is not
  compared**: three `UInt32`s to a slot in one array, a word that says alive or dead and the two
  fields; a deletion writes the word, and a slot is never used again. Its array grows with every
  insertion ever made.
- **The driver alone** (`churn-null`): the same loops with every store operation taken out. It is
  subtracted from each phase of the others, as the startup is subtracted from the ring.

A plain `Array` under an index is not in the table. It cannot delete.

| n = 10⁶, ms | `prep` | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | the eight after `prep` |
|---|---|---|---|---|---|---|---|---|---|---|
| **FlatStore** | 17.23 | 42.35 | 143.77 | 40.20 | 124.48 | 42.64 | 277.21 | 70.45 | 2.75 | 743.86 |
| **Build your own** | 17.12 | 32.94 | 101.49 | 68.72 | 131.83 | 44.81 | 251.87 | 60.76 | 3.19 | 695.59 |
| **`Std.HashMap`** | 18.74 | 35.98 | 278.62 | 141.20 | 187.47 | 34.33 | 482.55 | 165.10 | 117.72 | 1442.96 |
| *below this line: not compared* | | | | | | | | | | |
| *tombstones, flat: does not reclaim; shown for reference, not compared* | 17.20 | 23.27 | 116.51 | 35.39 | 111.23 | 12.07 | 197.05 | 44.73 | 4.18 | 544.44 |
| *driver alone: the baseline, not a contestant* | 17.15 | 14.36 | 19.69 | 6.24 | 20.38 | 4.83 | 48.89 | 13.88 | 1.39 | 129.66 |

The tombstone array deletes by writing one word, never uses a slot again and only grows. It is
in the table so that a reader can see what reclaiming is worth on this workload, which makes `2n`
insertions in all and so lets that array stop at `2n` slots; a program that runs long keeps every
object it ever made in it.

**The last column is not the result.** It is these eight phases once each, a weighting that is this
benchmark's. A program that mostly reads, or mostly deletes, or never drops its structure, weighs
them otherwise, and the phases do not agree with each other about who is ahead.

FlatStore's time in each phase with the driver's taken off both sides, as a share of the
other's, and in brackets the other's as a share of FlatStore's:

| FlatStore, of | `fill` | `read` | `delete` | `stale` | `refill` | `mixed` | `scan` | `drop` | the eight |
|---|---|---|---|---|---|---|---|---|---|
| Build your own | 151% (66%) | 152% (66%) | 54% (184%) | 93% (107%) | 95% (106%) | 112% (89%) | 121% (83%) | 76% (132%) | 108% (92%) |
| `Std.HashMap` | 129% (77%) | 48% (209%) | 25% (397%) | 62% (161%) | 128% (78%) | 53% (190%) | 37% (267%) | 1% | 47% (214%) |

- **Against Build your own** FlatStore takes about 108% of its time over the eight phases. It
  takes much less deleting (54%), a little less probing handles of which half are dead (93%)
  and reusing a slot (95%), and more reading in random order (152%), filling (151%), scanning
  (121%) and in `mixed` (112%).
- **Against the hash map** it takes less time in every phase but the two that insert: about half
  in `mixed` and in `read`, a quarter deleting, and 129% and 128% in `fill` and `refill`.
- **`fill` is where it is behind both.** They were made with room for `n`. FlatStore has no call
  that reserves, so every word of every new slot is a write past the end of an array that then
  has to grow (the growth path). How much of the 151% that is has not been separated out.
- **`drop`** is 1.4 ms for the store and 1.8 for Build your own with the driver's off, against
  116 for the hash map: a few large arrays against two objects for every live entry.

Where the distance to Build your own is, as far as structure and counts say. One access of
FlatStore's reads one word of the table's header array, where the generation is, and two
consecutive words of its field array (`hdr` and `fld` of a `Table`,
`FlatStore/MemPrim/Store.lean`). Build your own reads three consecutive words of one array. And
FlatStore executes more: over the whole process with the driver's off, 1.419·10⁹ instructions
against Build your own's 1.091·10⁹, 130% of them, for 108% of its cycles (2.603 against
2.404·10⁹). Loads that had to be filled from DRAM, same runs and same subtraction, were
8.7·10⁶ against 7.5·10⁶, 116%. Those are counts beside each other and not a cause: no experiment
here moves the header into the field array to see what the time does.

Against the hash map FlatStore executes 92% of its instructions (1.419 against 1.550·10⁹) for
47% of its cycles (2.603 against 5.563·10⁹), with 57% of its fills from DRAM (8.7 against
15.4·10⁶). A live object of the hash map is a record of its own on the heap, reached from a list
cell in a bucket; FlatStore's is words in arrays the store already holds.

These are 40 processes of one build, and the only round on this code. The ring's rows moved by
about 5% between rounds with their code unchanged, so a share here is good to no better than
that, and nothing says how much worse.

**What this benchmark showed is missing.** The store cannot reserve, which is `fill`. And `scan`
is not the scan a slot map could offer: the library has no way to visit every live object of a
kind, so the benchmark goes through the driver's table of handles, which after the churn is a
random walk over the slots. A walk in slot order would be a pass over two flat arrays. Reserving
and iterating are both in [`TODO.md`](../../TODO.md) and are not done.

**What this workload is and is not.**

- Every object is one kind and one size, and no object holds a handle to another. A program
  whose objects point at each other, which is where stale handles come from, is not this.
- The live set stays at `n`: each `mixed` round deletes as many as it inserts.
- Probes are uniform at random. A program with a hot set keeps it in cache whatever the
  structure, which would bring the contestants closer.
- It makes `2n` insertions in all, which is why a structure that never reclaims is not charged
  for it here.
- `stale` and `drop` are FlatStore's best cases against the hash map by construction, a one-word
  generation compare against a failed lookup and a few arrays against two objects per entry, and
  `fill` is its worst.
- `stale` comes before `refill`, so no slot behind a dead handle it probes has been reused yet:
  the slot is on the free list. A stale handle to a slot that has since been given to another
  object is probed only in `mixed`.
- Each round of `mixed` deletes and then inserts the same number, and the free list is empty
  when the round starts, so an insertion gets a slot the same round just freed, most likely
  still in cache. That is a free list's best case and favours FlatStore and Build your own over
  the hash map, which inserts a new id wherever it hashes. It was read off the code and not
  measured.
- `read` and `stale` walk the same random permutation, so they are not two independent samples
  of a random order.
- The contestants' loops in `mixed` do not carry the same state, so they box a different number
  of `UInt64`s per pair of probes: 3.00 for the driver alone, 4.00 for a hand-written structure,
  5.39 for the hash map, 5.55 for FlatStore (counted by a review, on the four-array writing of
  Build your own). Taking the driver off leaves that difference in. For FlatStore against Build
  your own it is estimated at 1% to 2% of FlatStore's `mixed`, against FlatStore; the estimate
  is inferred from the count and a cost per allocation, not measured.
- The driver that is taken off is a lower bound on the real one, since it never meets a dead
  handle, and it is a large part of what is measured: 14% of FlatStore's `read` in time at this
  size, and 1.80 of the 3.22·10⁹ instructions FlatStore's whole process executes.
- Other writings of every row were measured as probes: Build your own in three earlier layouts,
  FlatStore with only the checked accessors, a hash map whose value is the record packed into
  one integer, and the tombstone array as `Array (Option Rec)`.
  [`benchmarks.md`](benchmarks.md#the-churns-probes) has them.

<a id="the-churn-over-n"></a>
**Over `n`.** The eight phases with the driver taken off, FlatStore's time as a share of the
other's, and in brackets the other's as a share of FlatStore's:

| the eight phases, driver taken off | n = 125000 | n = 10⁶ | n = 2·10⁶ |
|---|---|---|---|
| FlatStore, of Build your own | 128% (78%) | 108% (92%) | 113% (88%) |
| FlatStore, of `Std.HashMap` | 60% (168%) | 47% (214%) | 49% (205%) |

At n = 125000 FlatStore is further behind Build your own: its `read` takes 188% of Build your
own's time and its `scan` 196%, against 152% and 121% at 10⁶. `delete` takes less than Build your
own's at every size, 83%, 54% and 78%, and `fill` takes more, 190%, 151% and 155%. Why the
smallest size is the worst has not been looked into. A phase there is 2 to 10 ms, `drop` aside,
with a driver of 0.6 to 3 ms in it, so its shares are coarser than the ones at 10⁶.

### Build your own, in four writings

The row above is the fourth way this structure was written here. Each is still in the benchmark
as a variant, and the shares are of one round, n = 10⁶, the eight phases with the driver's off:

| Build your own's layout | variant | FlatStore's time, of its | its time, of FlatStore's |
|---|---|---|---|
| a record per slot in an `Array`, updated with `modify` | `churn-arena-rec` | 56% | 180% |
| four parallel arrays of scalars | `churn-arena` | 94% | 106% |
| generations in one array, key and value interleaved in a second | `churn-arena2l` | 106% | 95% |
| generation, key and value together in one array | `churn-arena1l` | 108% | 92% |

The first is the natural way to write it in Lean:
`slots.modify i fun s => { s with … }`, which reads as an update in place. It is not one. Every
deletion and every insertion into a freed slot allocates a new record and releases the old one:
counted at n = 10⁵, 50,002 allocations more than the driver alone in a phase of 50,000
deletions, and 50,003 in a phase of 50,000 insertions into freed slots. `Array.modify` does
empty the array's cell before it calls the function, but the compiler places its test of whether
the record has a single reference before that write, while the array still holds the record, so
the test always fails. The generated C has a branch that updates in place, and an earlier check
that stopped at seeing the branch called the structure correct; the run never takes it. It was
found by counting.

The second has no record to update, and allocates nothing to delete or to reuse. The third and
the fourth bring what one access reads closer together: three arrays, then two, then one. None
of the four depends on what the data is.

So written by hand, the first version that comes to mind takes nearly twice the time of the
library, and nothing in its source says so; the best one took three changes of layout and is
about a tenth ahead of the library. Anyone writing such a structure in Lean can meet the first
writing's allocation, and the way to know is to count (`scripts/alloc-count.sh`).

The variants these rows were chosen from, the same code with its loops written other ways, the
instruments and how to reproduce all of it: [`benchmarks.md`](benchmarks.md).

## More

- [`walkthrough.md`](walkthrough.md) — how it works, walked through with real numbers: the two memories, what a header cell holds and why, where the data is, a stale handle
- [`design.md`](design.md) — schemas, handles, operations, theorems, ownership, limits
- [`benchmarks.md`](benchmarks.md) — every variant, time and instructions, how to reproduce them

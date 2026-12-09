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

The benchmark builds a ring of 10⁶ nodes with two edges each (`build`), walks every edge list
updating the labels it reaches (`bump`), then reads every node and its neighbours (`sum`), once
with FlatStore, twice with each object a record in an `Array` under a `Nat` index, and once with
`Std.HashMap`. Time is measured on one core of a Ryzen 7 3700X, each run in its own process, the
minimum of fifteen runs; instructions are counted with `valgrind --tool=callgrind`, which gives the
same count on any machine.

| ms | FlatStore | `Array` + index | `Array`, same loops | `Std.HashMap` |
|---|---|---|---|---|
| total | 215 | 176 | **116** | 357 |
| build | 132 | 50 | 50 | 163 |
| bump | 45 | 43 | **29** | 57 |
| sum | 37 | 81 | 36 | 134 |
| instructions ×10⁹ | 2.81 | 1.87 | 1.16 | 3.49 |

The third column is the same `Array` code with its two reading loops written as tail recursions,
which is the shape FlatStore's are. The shape matters: a `for` carries its state through `forIn`, a
generic position, so its accumulator and cursor box once per step, and that is the baseline's cost
and not FlatStore's. Compare a phase against the third column, and the whole ring against the
second, which is the code a user would write.

**Over the whole ring at n = 10⁶ FlatStore takes 1.18× the cycles of the `Array` code a user
would write, and 1.53× fewer than the hash map.** Against `arrayidx2`, the same `Array` code with
its loop boxing taken out, it is 1.67× the cycles on 1.97× the instructions. The gap between
those two ratios is the design: an object's fields are consecutive words at an address FlatStore
computes rather than a pointer to follow, so the loads stream where the array's stall and more
work retires per cycle — IPC 2.76 against 2.35.

⚠️ A ratio here is a curve in `n`, not a number: 1.34× the cycles at n = 125000, 1.67× at 10⁶,
1.75× at 2·10⁶, because FlatStore's working set leaves L3 sooner. Per-phase figures are weaker than
these: they are wall-clock, and `gen`'s wall-clock is bimodal in a way that was not known when they
were taken. On the phases, writing a field in place costs about 1.55× the `Array`'s time — for each
edge FlatStore checks two handles, makes five bounds-checked reads and takes a table out of its
vector and puts it back, where the array reads one record and replaces another — and **allocating
is about 2.6× slower than a push**, which is what buys freeing and a handle that stays dead.

An `Array` under an index cannot
free an object and cannot tell a stale index from a live one; every variant and how to reproduce
the numbers: [`benchmarks.md`](benchmarks.md).

## More

- [`walkthrough.md`](walkthrough.md) — how it works, walked through with real numbers: the two memories, what a header cell holds and why, where the data is, a stale handle
- [`design.md`](design.md) — schemas, handles, operations, theorems, ownership, limits
- [`benchmarks.md`](benchmarks.md) — every variant, time and instructions, how to reproduce them

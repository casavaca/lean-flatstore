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
handle type per kind (`Graph.Node`), and for each kind a function that creates an object
(`Graph.node.new`), a getter and a setter per field (`Graph.node.label`,
`Graph.node.setFirstEdge`, …), and a theorem per law.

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
example (s : Graph.Store) (p : Graph.Node) (v : UInt32) (h : Graph.node.alive s p) :
    Graph.node.label (Graph.node.setLabel s p v) p = v :=
  Graph.node.label_set_self s p v h
```

The example is `Test/Macro.lean` in the repository. The full list of theorems and how a store is
laid out are in [`design.md`](design.md).

## Fields that own what they point at

Write a field as the kind's bare name with a `?` after it and the field *owns* what it holds: at
most one own field may hold an object, and `free` is refused on an object that one does. That
makes a walk down a chain of own fields need no liveness check, because an own field of a live
object always holds a live object.

An operation that cannot run under every condition takes the conditions as proofs, and comes in
three forms, as `a[i]`, `a[i]?` and `a[i]!` do for an array. `put` asks that both objects be
alive, that nothing own the child, and that the field be empty; `put?` tests the four and answers
`none`; `put!` tests them and panics, leaving the store as it was. The proofs are `autoParam`s
that a tactic fills, so code whose facts are there writes none of them:

```lean
def oAddEdge (u : OwnMap OKind) (a b : ONode) (ha : u.alive a) : OwnMap OKind :=
  let t := u.take a ONodeO.firstEdge                  -- detach the old head: ownership moves
  let r := t.store.allocInto a ONodeO.firstEdge fun   -- the new head, owned by `a`
    | OEdgeF.src => a
    | OEdgeF.dst => b
  match h : t.taken.toOption with
  | some o => r.store.put r.ptr OEdgeO.next o         -- the old head belongs to the new edge now
  | none => r.store
```

`take` hands back `.taken` and `.store`, an allocation `.ptr` and `.store`. Read the fields; do
not take the result apart. The tactic proves a condition by seeing which operations the store it
is given was made by, and `let ⟨old, u1⟩ := …` leaves nothing in the context saying where `u1`
came from — the proofs are then yours to pass, or to have tested by a `?` or `!` form.

This is `Test/OwnGraph.lean`. What the tactic can and cannot get for you, and the laws, are in
[`design.md`](design.md).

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
with FlatStore, once with each object a record in an `Array` under a `Nat` index, and once with
`Std.HashMap`. Time is measured on one core of a Ryzen 7 3700X, each run in its own process, the
minimum of fifteen runs; instructions are counted with `valgrind --tool=callgrind`, which gives the
same count on any machine.

| ms | FlatStore | `Array` + index | `Std.HashMap` |
|---|---|---|---|
| total | 211 | **186** | 352 |
| build | 128 | 51 | 158 |
| bump | 48 | 48 | 57 |
| sum | **35** | 86 | 134 |
| instructions ×10⁹ | 3.15 | 1.87 | 3.49 |

**Reading is 2.4× faster than records in an `Array` and 3.8× faster than the hash map**, because an
object's fields are consecutive words at an address FlatStore computes rather than a pointer to
follow. **Allocating is 2.5× slower than a push**, which is what buys freeing and a handle that
stays dead. Over the whole ring that is 14% more time than the `Array`, and 40% less than the hash
map. An `Array` under an index cannot free an object and cannot tell a stale index from a live one;
every variant and how to reproduce the numbers: [`benchmarks.md`](benchmarks.md).

## More

- [`design.md`](design.md) — schemas, handles, operations, theorems, ownership, limits
- [`benchmarks.md`](benchmarks.md) — every variant, time and instructions, how to reproduce them

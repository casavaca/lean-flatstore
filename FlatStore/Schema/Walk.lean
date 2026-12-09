import FlatStore.Schema.Class

/-!
# Walking a list threaded through a pointer field

A kind with a field that holds a handle to the same kind — `next : Ptr? edge` in an `edge` — is a
linked list in the store. `slot_schema` generates, for each such field, three ways to walk it,
named after the field:

```lean
-- reading: the store does not change, and each edge comes with the proof that it is alive
for ⟨e, h⟩ in Graph.edge.walkNext s head fuel do
  acc := acc + (Graph.node.label s (Graph.edge.dstU s e h)).toUInt64

-- writing, without a monad: the body takes the store, the edge and the proof, and gives the
-- changed store back
s := Graph.edge.foldNext s head fuel fun s e h =>
  Graph.node.modifyLabel s (Graph.edge.dstU s e h) (· + 1)

-- writing, with `for`: the store is the state of the monad
for e in Graph.edge.walkNextM head fuel do
  modify fun s => let d := Graph.edge.dst s e
                  Graph.node.setLabel s d (Graph.node.label s d + 1)
```

Each visits `head`, then what its field holds, and so on until the field is empty or `fuel`
objects have been visited. The fuel is there because nothing says a list in a store ends: a field
can be written to point back up the list.

**The proof.** `walkNext` and `foldNext` have to test that an object is alive before they read
its field, and they hand the body the proof that test produced, so the body reads the object's
other fields with the `U` accessors and no second test. A body that has no use for it ignores it:
`for e in …` binds the pair and `e` is read as the handle wherever one is expected. Both stop at
a dead object without visiting it.

**`foldNext` reads the field before the body runs**, out of the store the body is about to be
handed, where the proof is good; the object that field held is tested when the walk gets to it,
in the store the body left. So a body that rewrites the field of the object it is visiting does
not change where the walk goes next. `walkNextM` reads the field **after** the body, out of the
store the body left, and tests nothing but what the getter tests.

The cursor is an argument of the loops below and not a variable of the user's `for`. A `for`
keeps what its body mutates in one value, and with a cursor beside an accumulator that value is a
pair, allocated once per step; with the cursor here it is the accumulator alone.

Neither walk that writes holds a reference to the store across the body, so a write in the body
is still in place. This file is the part that does not depend on a schema: the store is any type,
liveness is a function to `Bool` and the field is a function.
-/

namespace FlatStore
variable {σ : Type} {K : Type} {k : K}

/-- A list in the store `s` to read: how to step from a live object, where to start and how far
to go at most. What `K.kind.walkField` returns, and what a `for` ranges over. The store is in the
type so that the type of what the `for` binds, `{e // alive s e}`, can name it. -/
structure Walk {σ : Type} {K : Type} {k : K} (alive : σ → Ptr k → Bool) (s : σ) where
  next : (s : σ) → (p : Ptr k) → alive s p → Ptr? k
  head : Ptr? k
  fuel : Nat

/-- The loop of a `for` over a `Walk`. The second `Nat` is the cursor, `0` for the end. One
liveness test per object, whose proof goes to the body and to the read of the field. -/
@[specialize] def Walk.loop {m : Type → Type} [Monad m] {β : Type} (alive : σ → Ptr k → Bool)
    (next : (s : σ) → (p : Ptr k) → alive s p → Ptr? k) (s : σ)
    (f : {e : Ptr k // alive s e} → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, b => pure b
  | fuel + 1, q, b =>
    if q = 0 then pure b
    else if h : alive s ⟨q⟩ then do
      match ← f ⟨⟨q⟩, h⟩ b with
      | .done b => pure b
      | .yield b => Walk.loop alive next s f fuel (next s ⟨q⟩ h).raw b
    else pure b

@[inline] instance {m : Type → Type} [Monad m] {alive : σ → Ptr k → Bool} {s : σ} :
    ForIn m (Walk alive s) {e : Ptr k // alive s e} where
  forIn w b f := Walk.loop alive w.next s f w.fuel w.head.raw b

/-- A list to walk while writing to the store it is in, which is the state of the monad the `for`
runs in. What `K.kind.walkFieldM` returns. -/
structure WalkM (σ : Type) {K : Type} (k : K) where
  next : σ → Ptr k → Ptr? k
  head : Ptr? k
  fuel : Nat

/-- The loop of a `for` over a `WalkM`: the next object is read out of the state after the body
has run. -/
@[specialize] def WalkM.loop {m : Type → Type} [Monad m] [MonadStateOf σ m] {β : Type}
    (next : σ → Ptr k → Ptr? k) (f : Ptr k → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, b => pure b
  | fuel + 1, q, b =>
    if q = 0 then pure b else do
      match ← f ⟨q⟩ b with
      | .done b => pure b
      | .yield b =>
        let nx ← modifyGetThe σ fun s => ((next s ⟨q⟩).raw, s)
        WalkM.loop next f fuel nx b

@[inline] instance {m : Type → Type} [Monad m] [MonadStateOf σ m] :
    ForIn m (WalkM σ k) (Ptr k) where
  forIn w b f := WalkM.loop (σ := σ) w.next f w.fuel w.head.raw b

/-- Walk a list and change the store at each object: `f` takes the store, the object and the
proof that the object is alive in that store, and gives the changed store back. What
`K.kind.foldField` is. The second `Nat` is the cursor. The field is read before `f` runs, with
that proof; what it held is tested on arrival, in the store `f` left. -/
@[specialize] def foldWalk (alive : σ → Ptr k → Bool)
    (next : (s : σ) → (p : Ptr k) → alive s p → Ptr? k)
    (f : (s : σ) → (p : Ptr k) → alive s p → σ) : σ → Nat → Nat → σ
  | s, 0, _ => s
  | s, fuel + 1, q =>
    if q = 0 then s
    else if h : alive s ⟨q⟩ then
      let nx := (next s ⟨q⟩ h).raw
      foldWalk alive next f (f s ⟨q⟩ h) fuel nx
    else s

end FlatStore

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

**One guard on the address.** The test and the read of the field are one call, `visit`, which works
the object's address out once for both; `alive` followed by the `U` getter would do it twice. The
end of the list is tested where the field is read, so a walk makes no call for the empty end.
`foldWalk_succ` and `Walk.forIn_succ` say what a walk does with `visit` taken apart into the test
and the read.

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

/-- A list in the store `s` to read: how to visit an object, where to start and how far to go at
most. `visit s p live dead` tests whether `p` is alive and either gives `live` the proof and what
the field holds, or runs `dead`. What `K.kind.walkField` returns, and what a `for` ranges over. The
store is in the type so that the type of what the `for` binds, `{e // alive s e}`, can name it. -/
structure Walk {σ : Type} {K : Type} {k : K} (alive : σ → Ptr k → Bool) (s : σ) where
  visit : {β : Type} → (s : σ) → (p : Ptr k) → (alive s p → Ptr? k → β) → (Unit → β) → β
  head : Ptr? k
  fuel : Nat

/-- The loop of a `for` over a `Walk`, from an object on: the second `Nat` is the cursor, and the
caller has tested that it is not `0`, the end. One liveness test per object, whose proof goes to
the body. -/
@[specialize] def Walk.loop {m : Type → Type} [Monad m] {β : Type} (alive : σ → Ptr k → Bool)
    (visit : {β : Type} → (s : σ) → (p : Ptr k) → (alive s p → Ptr? k → β) → (Unit → β) → β) (s : σ)
    (f : {e : Ptr k // alive s e} → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, b => pure b
  | fuel + 1, q, b =>
    visit s ⟨q⟩ (fun h nx => do
      match ← f ⟨⟨q⟩, h⟩ b with
      | .done b => pure b
      | .yield b => if nx.raw = 0 then pure b else Walk.loop alive visit s f fuel nx.raw b)
      fun _ => pure b

@[inline] instance {m : Type → Type} [Monad m] {alive : σ → Ptr k → Bool} {s : σ} :
    ForIn m (Walk alive s) {e : Ptr k // alive s e} where
  forIn w b f := if w.head.raw = 0 then pure b else Walk.loop alive w.visit s f w.fuel w.head.raw b

/-- A list to walk while writing to the store it is in, which is the state of the monad the `for`
runs in. What `K.kind.walkFieldM` returns. -/
structure WalkM (σ : Type) {K : Type} (k : K) where
  next : σ → Ptr k → Ptr? k
  head : Ptr? k
  fuel : Nat

/-- The loop of a `for` over a `WalkM`, from an object on, as `Walk.loop` is: the next object is
read out of the state after the body has run. -/
@[specialize] def WalkM.loop {m : Type → Type} [Monad m] [MonadStateOf σ m] {β : Type}
    (next : σ → Ptr k → Ptr? k) (f : Ptr k → β → m (ForInStep β)) : Nat → Nat → β → m β
  | 0, _, b => pure b
  | fuel + 1, q, b =>
    do
      match ← f ⟨q⟩ b with
      | .done b => pure b
      | .yield b =>
        let nx ← modifyGetThe σ fun s => ((next s ⟨q⟩).raw, s)
        if nx = 0 then pure b else WalkM.loop next f fuel nx b

@[inline] instance {m : Type → Type} [Monad m] [MonadStateOf σ m] :
    ForIn m (WalkM σ k) (Ptr k) where
  forIn w b f :=
    if w.head.raw = 0 then pure b else WalkM.loop (σ := σ) w.next f w.fuel w.head.raw b

/-- The loop of `foldWalk`, from an object on. The second `Nat` is the cursor, which the caller has
tested is not `0`. The field is read before `f` runs; what it held is tested for liveness on
arrival, in the store `f` left. -/
@[specialize] def foldWalk.loop (alive : σ → Ptr k → Bool)
    (visit : {β : Type} → (s : σ) → (p : Ptr k) → (alive s p → Ptr? k → β) → (Unit → β) → β)
    (f : (s : σ) → (p : Ptr k) → alive s p → σ) : σ → Nat → Nat → σ
  | s, 0, _ => s
  | s, fuel + 1, q =>
    visit s ⟨q⟩ (fun h nx =>
      let s := f s ⟨q⟩ h
      if nx.raw = 0 then s else foldWalk.loop alive visit f s fuel nx.raw)
      fun _ => s

/-- Walk a list and change the store at each object: `f` takes the store, the object and the
proof that the object is alive in that store, and gives the changed store back. What
`K.kind.foldField` is. -/
@[inline] def foldWalk (alive : σ → Ptr k → Bool)
    (visit : {β : Type} → (s : σ) → (p : Ptr k) → (alive s p → Ptr? k → β) → (Unit → β) → β)
    (f : (s : σ) → (p : Ptr k) → alive s p → σ) (s : σ) (fuel : Nat) (head : Ptr? k) : σ :=
  if head.raw = 0 then s else foldWalk.loop alive visit f s fuel head.raw

/-! ### What a walk does, one object at a time

For a `visit` that is the liveness test and then the getter `next`, which `visit_eq` says of every
store's. -/

section Laws
variable {alive : σ → Ptr k → Bool}
  {visit : {β : Type} → (s : σ) → (p : Ptr k) → (alive s p → Ptr? k → β) → (Unit → β) → β}
  {next : σ → Ptr k → Ptr? k}

theorem foldWalk_zero (f : (s : σ) → (p : Ptr k) → alive s p → σ) (s : σ) (head : Ptr? k) :
    foldWalk alive visit f s 0 head = s := by
  simp [foldWalk, foldWalk.loop]

/-- A fold stops at an empty handle and at a dead object. At a live one it runs the body and goes
on, in the store the body left, from what the field held before the body ran. -/
theorem foldWalk_succ
    (hv : ∀ {β : Type} s p (live : alive s p → Ptr? k → β) (dead : Unit → β),
      visit s p live dead = if h : alive s p then live h (next s p) else dead ())
    (f : (s : σ) → (p : Ptr k) → alive s p → σ) (s : σ) (fuel : Nat) (head : Ptr? k) :
    foldWalk alive visit f s (fuel + 1) head =
      if head.raw = 0 then s
      else if h : alive s ⟨head.raw⟩ then
        foldWalk alive visit f (f s ⟨head.raw⟩ h) fuel (next s ⟨head.raw⟩)
      else s := by
  simp only [foldWalk, foldWalk.loop, hv]

theorem Walk.forIn_zero {m : Type → Type} [Monad m] {β : Type} {s : σ} (head : Ptr? k) (b : β)
    (f : {e : Ptr k // alive s e} → β → m (ForInStep β)) :
    forIn (⟨visit, head, 0⟩ : Walk alive s) b f = pure b := by
  simp [forIn, Walk.loop]

/-- A `for` over a walk ends at an empty handle and at a dead object. At a live one it runs the
body and, unless the body broke out, goes on from what the field holds. -/
theorem Walk.forIn_succ {m : Type → Type} [Monad m] {β : Type} {s : σ}
    (hv : ∀ {β : Type} s p (live : alive s p → Ptr? k → β) (dead : Unit → β),
      visit s p live dead = if h : alive s p then live h (next s p) else dead ())
    (fuel : Nat) (head : Ptr? k) (b : β) (f : {e : Ptr k // alive s e} → β → m (ForInStep β)) :
    forIn (⟨visit, head, fuel + 1⟩ : Walk alive s) b f =
      if head.raw = 0 then pure b
      else if h : alive s ⟨head.raw⟩ then do
        match ← f ⟨⟨head.raw⟩, h⟩ b with
        | .done b => pure b
        | .yield b => forIn (⟨visit, next s ⟨head.raw⟩, fuel⟩ : Walk alive s) b f
      else pure b := by
  simp only [forIn, Walk.loop, hv]

end Laws

end FlatStore

import FlatStore
import Test.Push2Names
import Test.Push2Corpus

/-!
# `push2<Field>` against two `push<Field>` calls, run by run

`push2Head s p a1 a2 b1 b2 h` is meant to do what `pushHead s p a1 a2 h` followed by
`pushHead _ p b1 b2` does. `push2Head.eq_push_twice` proves that as an equation, but the proof and
the two wrappers are produced by the same generator, so this file checks the same thing from the
outside:
both programs run from the same store, the results are read through public getters only, and the
values are compared with the literal inputs.

What one run shows (`Obs`), on the schema `G` of `Test/Push2Names.lean` (`x, x2 : UInt32`):

- the handle the push returned, the node's head, and every edge on the list from the head: its raw
  handle, its `x` and `x2`, whether it is owned;
- `free?` on every edge on the list, which must refuse, because each is owned;
- whether the handles freed before the push are still alive (they must not be), and for the edges
  that reused a freed slot, the slot and generation compared with the freed handle's;
- the list on a copy of the store taken before the push;
- the handle the next `edge.new` gets;
- the list taken apart from the head with `takeHead?` and `takeNext?`: which edges come off, that
  each is unowned afterwards, that `free?` then accepts each, and the handles three later
  `edge.new` calls get. A back-pointer the push left stale shows up here even when the forward walk
  looks right: an edge whose back-pointer was not set reads as unowned before the take and `free?`
  accepts it.

Raw handles are compared only between the two programs on one schema and one history; across
schemas (the renaming section) only positions and values are compared.
-/

open FlatStore

namespace Push2Relations
open Push2Names

/-! ## The two programs -/

/-- A way of pushing two edges with `(a1, a2)` and then `(b1, b2)` onto `p`'s list. -/
abbrev Push := (s : G.Store) → (p : G.NodePtr) → (a1 a2 b1 b2 : UInt32) →
  G.node.alive s p = true → Alloced G.EdgePtr G.Store

def fused : Push := fun s p a1 a2 b1 b2 h => G.node.push2Head s p a1 a2 b1 b2 h

def twice : Push := fun s p a1 a2 b1 b2 h =>
  let r := G.node.pushHead s p a1 a2 h
  G.node.pushHead r.store p b1 b2

/-! ## Reading a store -/

/-- The edges on the list from `q`, at most `fuel` of them. -/
def listFrom (s : G.Store) : Nat → G.EdgePtr? → List G.EdgePtr
  | 0, _ => []
  | f + 1, q => if q.raw = 0 then [] else ⟨q.raw⟩ :: listFrom s f (G.edge.next s ⟨q.raw⟩)

def list (s : G.Store) (n : G.NodePtr) : List G.EdgePtr := listFrom s 8 (G.node.head s n)

/-- Per edge on the list: `x`, `x2` and whether it is owned. -/
def rows (s : G.Store) (n : G.NodePtr) : List (UInt32 × UInt32 × Bool) :=
  (list s n).map fun e => (G.edge.x s e, G.edge.x2 s e, G.edge.owned s e)

/-- Take the list apart from the head: `takeHead?` on the node, then `takeNext?` on each edge that
came off. Returns the edges in the order they came off and the store at the end. -/
def drain (s : G.Store) (n : G.NodePtr) : List G.EdgePtr × G.Store :=
  match G.node.takeHead? s n with
  | none => ([], s)
  | some t => if t.taken.raw = 0 then ([], t.store) else go 8 ⟨t.taken.raw⟩ t.store [⟨t.taken.raw⟩]
where
  go : Nat → G.EdgePtr → G.Store → List G.EdgePtr → List G.EdgePtr × G.Store
    | 0, _, s, acc => (acc.reverse, s)
    | f + 1, e, s, acc =>
      match G.edge.takeNext? s e with
      | none => (acc.reverse, s)
      | some t =>
        if t.taken.raw = 0 then (acc.reverse, t.store)
        else go f ⟨t.taken.raw⟩ t.store (⟨t.taken.raw⟩ :: acc)

/-- `free?` on each edge in turn, threading the store: whether each was accepted, and the store. -/
def freeAll (s : G.Store) : List G.EdgePtr → List Bool × G.Store
  | [] => ([], s)
  | e :: es =>
    let (ok, s') := match G.edge.free? s e with | some s' => (true, s') | none => (false, s)
    let (oks, s'') := freeAll s' es
    (ok :: oks, s'')

/-- The raw handles of `k` new edges, allocated one after another. -/
def newRaws (s : G.Store) : Nat → List Nat
  | 0 => []
  | k + 1 => let r := G.edge.new s 91 92; r.ptr.raw :: newRaws r.store k

structure Obs where
  ret : Nat
  head : Nat
  /-- Raw handle, `x`, `x2`, owned, for each edge from the head. -/
  list : List (Nat × UInt32 × UInt32 × Bool)
  /-- `free?` on each edge of the list, each on the store right after the push. -/
  freeOwned : List Bool
  /-- `alive` of the handles freed before the push. -/
  freedAlive : List Bool
  /-- `(slot, generation)` of the two new edges, first pushed first. -/
  newSlots : List (Nat × Nat)
  /-- The list on the store as it was before the push. -/
  snapshot : List (UInt32 × UInt32 × Bool)
  /-- The handle the next `edge.new` gets. -/
  nextNew : Nat
  /-- The edges `drain` takes off, in order. -/
  drained : List Nat
  /-- `owned` of each, after the take. -/
  drainedOwned : List Bool
  /-- `free?` on each, in turn. -/
  drainedFree : List Bool
  /-- Three `edge.new` after the frees. -/
  after : List Nat
  deriving BEq, Repr

/-! ## The setup -/

/-- The store a run starts from: a node labelled `7`; when `nonempty`, one edge `(1, 2)` on its
list; then `k` loose edges allocated and freed again, so their slots are on the free list. -/
structure Start where
  store : G.Store
  node : G.NodePtr
  freed : List G.EdgePtr

def looseThenFree (s : G.Store) (k : Nat) : List G.EdgePtr × G.Store :=
  let rec alloc : Nat → G.Store → List G.EdgePtr → List G.EdgePtr × G.Store
    | 0, s, acc => (acc.reverse, s)
    | i + 1, s, acc =>
      let r := G.edge.new s (100 + i.toUInt32) (200 + i.toUInt32)
      alloc i r.store (r.ptr :: acc)
  let (es, s) := alloc k s []
  (es, (freeAll s es).2)

def start (reserved nonempty : Bool) (k : Nat) : Start :=
  let s0 := if reserved then G.Store.withCapacity (node := 4) (edge := 16) else G.Store.empty
  let r0 := G.node.new s0 7
  let s1 := if nonempty then
      if h : G.node.alive r0.store r0.ptr then (G.node.pushHead r0.store r0.ptr 1 2 h).store
      else r0.store
    else r0.store
  let (freed, s2) := looseThenFree s1 k
  ⟨s2, r0.ptr, freed⟩

/-- Run `push` on a start and observe. -/
def observe (push : Push) (st : Start) : Option Obs :=
  if h : G.node.alive st.store st.node then
    let r := push st.store st.node 11 12 21 22 h
    let s := r.store
    let l := list s st.node
    let (dr, sd) := drain s st.node
    let (frees, sf) := freeAll sd dr
    some {
      ret := r.ptr.raw
      head := (G.node.head s st.node).raw
      list := l.map fun e => (e.raw, G.edge.x s e, G.edge.x2 s e, G.edge.owned s e)
      freeOwned := l.map fun e => (G.edge.free? s e).isSome
      freedAlive := st.freed.map (G.edge.alive s ·)
      newSlots := (l.take 2).reverse.map fun e => (MemPrim.slotOf e.raw, MemPrim.genOf e.raw)
      snapshot := rows st.store st.node
      nextNew := (G.edge.new s 91 92).ptr.raw
      drained := dr.map (·.raw)
      drainedOwned := dr.map (G.edge.owned sd ·)
      drainedFree := frees
      after := newRaws sf 3 }
  else none

/-! ## Each case: the two programs agree, and the values are the inputs -/

/-- Every start this file runs: empty or reserved store, empty or nonempty list, 0, 1 or 2 freed
slots. -/
def starts : List (Bool × Bool × Nat) :=
  [false, true].flatMap fun res => [false, true].flatMap fun ne => [0, 1, 2].map fun k => (res, ne, k)

/-! Same returned handle, head, list, values, ownership, frees, reuse and later allocations. -/
#guard starts.all fun (res, ne, k) =>
  let st := start res ne k
  observe fused st == observe twice st && (observe fused st).isSome

/-! The values by position: the second group is the head, then the first group, then the original
edge, all owned. -/
#guard starts.all fun (res, ne, k) =>
  (observe fused (start res ne k)).map (·.list.map (·.2)) == some
    ((if ne then [(21, 22, true), (11, 12, true), (1, 2, true)]
      else [(21, 22, true), (11, 12, true)]))

/-! The returned handle is the head, and the head is the first edge on the list. -/
#guard starts.all fun (res, ne, k) =>
  match observe fused (start res ne k) with
  | some o => o.ret == o.head && o.list.head?.map (·.1) == some o.ret
  | none => false

/-! Every edge on the list is owned, so `free?` refuses each one. -/
#guard starts.all fun (res, ne, k) =>
  (observe fused (start res ne k)).map (·.freeOwned) ==
    some (if ne then [false, false, false] else [false, false])

/-! ### A nonempty list: new head → first new → original head

The original head `(1, 2)` was held by the node's own field; after the push it is held by the
first new edge's `next`. Taking the list apart shows that: the node gives up the second new edge,
that gives up the first, and that gives up the original, each unowned once taken and freeable,
and nothing comes after the original. Had the push left the original's back-pointer cleared, it
would read as unowned before the take and `free?` would accept it above. -/

#guard [false, true].all fun res => [0, 1, 2].all fun k =>
  match observe fused (start res true k) with
  | some o =>
    o.drained == o.list.map (·.1) && o.drained.length == 3 &&
    o.drainedOwned == [false, false, false] && o.drainedFree == [true, true, true]
  | none => false

/-! The original head is the same edge before and after: its handle on the start store is the
last one on the list after the push. -/
#guard [false, true].all fun res => [0, 1, 2].all fun k =>
  let st := start res true k
  match observe fused st with
  | some o => o.list.getLast?.map (·.1) == (list st.store st.node).head?.map (·.raw)
  | none => false

/-! ### Freed slots: 0, 1 or 2 before the push

The free list hands back the last slot freed first. With one freed slot the first new edge takes
it and the second gets a fresh slot, so the free list runs out between the two edges of the
pair; with two, the first new edge takes the second freed slot and the second takes the first.
A slot that is used again comes back one generation later, and the handles freed before the push
stay dead. -/

def reuseOk (o : Obs) (freed : List G.EdgePtr) : Bool :=
  let fs := freed.reverse.map fun e => (MemPrim.slotOf e.raw, MemPrim.genOf e.raw + 1)
  o.freedAlive.all (· == false) &&
  (o.newSlots.take fs.length == fs.take 2) &&
  -- a new edge past the freed slots is not in any of them
  (o.newSlots.drop fs.length).all fun (sl, _) => !(freed.any fun e => MemPrim.slotOf e.raw == sl)

#guard starts.all fun (res, ne, k) =>
  let st := start res ne k
  st.freed.length == k && match observe fused st with
    | some o => reuseOk o st.freed
    | none => false

/-! ### A copy of the store from before the push

`observe` reads `snapshot` from the start store after the push has run on it. -/

#guard starts.all fun (res, ne, k) =>
  (observe fused (start res ne k)).map (·.snapshot) ==
    some (if ne then [(1, 2, true)] else [])

/-! ### Empty and reserved stores

`withCapacity` only reserves room, so every observation, handles included, is the one on
`empty`. -/

#guard [false, true].all fun ne => [0, 1, 2].all fun k =>
  observe fused (start false ne k) == observe fused (start true ne k) &&
  observe twice (start false ne k) == observe twice (start true ne k)

/-! ## Renaming the fields keeps each value at its position

Three schemas that differ only in the edge's field names: `x, y`; `x, x2` (`G`); `x2, x`
(`Push2Corpus.X2`). Each runs the fused push and the two single pushes on a list holding one edge
`(1, 2)`, and reads the fields by position: first declared, then second. Within a schema the whole
observation, handles included, must agree; across schemas the positional values must. -/

slot_schema Y where
  node where
    label : UInt32
    head : edge?
  edge where
    x : UInt32
    y : UInt32
    next : edge?

def Y.run (fused : Bool) : Option (List (Nat × UInt32 × UInt32) × Nat) :=
  let r0 := Y.node.new Y.Store.empty 7
  if h0 : Y.node.alive r0.store r0.ptr then
    let s1 := (Y.node.pushHead r0.store r0.ptr 1 2 h0).store
    if h : Y.node.alive s1 r0.ptr then
      let r := if fused then Y.node.push2Head s1 r0.ptr 11 12 21 22 h
        else Y.node.pushHead (Y.node.pushHead s1 r0.ptr 11 12 h).store r0.ptr 21 22
      let s := r.store
      let raws := Push2Corpus.rawsFrom (fun q => (Y.edge.next s ⟨q⟩).raw) 8
        (Y.node.head s r0.ptr).raw
      some (raws.map (fun q => (q, Y.edge.x s ⟨q⟩, Y.edge.y s ⟨q⟩)), r.ptr.raw)
    else none
  else none

/-- `G` with the same history as `Y.run`. -/
def G.run (push : Push) : Option (List (Nat × UInt32 × UInt32) × Nat) :=
  match observe push (start false true 0) with
  | some o => some (o.list.map fun (r, a, b, _) => (r, a, b), o.ret)
  | none => none

#guard Y.run true == Y.run false
#guard G.run fused == G.run twice
#guard Push2Corpus.X2.run true == Push2Corpus.X2.run false

def positions {α : Type} (o : Option (List (Nat × α) × Nat)) : Option (List α) :=
  o.map (·.1.map (·.2))

#guard positions (Y.run true) == some [(21, 22), (11, 12), (1, 2)]
#guard positions (G.run fused) == positions (Y.run true)
#guard positions (Push2Corpus.X2.run true) == positions (Y.run true)

end Push2Relations

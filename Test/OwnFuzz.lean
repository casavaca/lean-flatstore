import Test.OwnGraph

/-!
# Fuzzing the ownership operations

`Test/OwnDiff.lean` runs the operations the way a program would. This one runs them on arbitrary
pointers from everything ever allocated, dead ones included, so it also covers putting an object
that already has an owner, putting into a field that is not empty, an object owning itself, a
cycle of owners, freeing an owned object and taking from an empty field. After every step it
hashes what the store answers — liveness, owner bits, a data field and where an own field leads
for a few objects — and compares the whole sequence of hashes with the model's.

A pointer's value is never hashed: the store and the model pack one differently, so what is
hashed is whether a field is empty and the label of the node a pointer leads to.

```
.lake/build/bin/ownfuzz [steps] [seeds]
```
-/
namespace Example
open FlatStore FlatStore.MemPrim
/-- The ownership operations as a class, so that the test runs on the model too. -/
class OOps (S : Type) where
  empty : S
  alive : S → {k : OKind} → Ptr k → Bool
  get : S → {k : OKind} → Ptr k → (f : OField k) → OTy f
  set : S → {k : OKind} → Ptr k → (f : OField k) → OTy f → S
  owned : S → {k : OKind} → Ptr k → Bool
  child : S → {k : OKind} → Ptr k → (o : OOwn k) → Ptr? (OTarget o)
  alloc : S → (k : OKind) → ((f : OField k) → OTy f) → Ptr k × S
  allocInto : S → {k : OKind} → Ptr k → (o : OOwn k) →
    ((f : OField (OTarget o)) → OTy f) → Ptr (OTarget o) × S
  put : S → {k : OKind} → Ptr k → (o : OOwn k) → Ptr (OTarget o) → S
  take : S → {k : OKind} → Ptr k → (o : OOwn k) → Ptr? (OTarget o) × S
  free : S → {k : OKind} → Ptr k → S
  freeAt : S → {k : OKind} → Ptr k → (o : OOwn k) → S

/-- The store's operations as this test wants them: the pointers it builds are arbitrary, so
each operation that takes conditions as proofs is reached through its `?` form, which tests them
and answers `none`, and the step keeps the store it had — which is what the model does. -/
instance : OOps (MemPrim.OwnMap OKind) where
  empty := MemPrim.OwnMap.empty
  alive s {_} p := s.alive p
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  owned s {_} p := s.owned p
  child s {_} p o := s.child p o
  alloc s k init := let r := s.alloc k init; (r.ptr, r.store)
  allocInto s {_} n o init :=
    -- The object is allocated either way; only the `put` into the field can be refused.
    let r := s.alloc (OTarget o) init
    (r.ptr, (r.store.put? n o r.ptr).getD r.store)
  put s {_} n o c := (s.put? n o c).getD s
  take s {_} n o := match s.take? n o with
    | some r => (r.taken, r.store)
    | none => (.nil, s)
  free s {_} p := (s.free? p).getD s
  freeAt s {_} n o := (s.freeAt? n o).getD s

instance : OOps (OwnModel OKind) where
  empty := OwnModel.empty
  alive s {_} p := s.alive p
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  owned s {_} p := s.owned p
  child s {_} p o := s.child p o
  alloc s k init := s.alloc k init
  allocInto s {_} n o init := s.allocInto n o init
  put s {_} n o c := s.put n o c
  take s {_} n o := s.take n o
  free s {_} p := s.free p
  freeAt s {_} n o := s.freeAt n o


end Example
open FlatStore Example

structure St (S : Type) where
  s : S
  ns : Array ONode := #[]
  es : Array OEdge := #[]
  h : UInt64 := 1469598103934665603

variable {S : Type} [OOps S]

def mix (h : UInt64) (x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

def observe (st : St S) (r : UInt64) : UInt64 := Id.run do
  let mut h := st.h
  -- observe a few nodes and edges
  for j in [:4] do
    let rj := (r >>> (8 * j.toUInt64))
    if st.ns.size > 0 then
      let p := st.ns[(rj % st.ns.size.toUInt64).toNat]!
      h := mix h (if OOps.alive st.s p then 1 else 2)
      h := mix h (if OOps.owned st.s p then 3 else 4)
      h := mix h (OOps.get st.s p ONodeF.label).toUInt64
      -- What the own field leads to, not its value: the two sides pack a pointer differently.
      let c := OOps.child st.s p ONodeO.firstEdge
      h := mix h (if c.raw = 0 then 9 else 10)
      h := mix h (OOps.get st.s
        (OOps.get st.s (⟨c.raw⟩ : OEdge) OEdgeF.src) ONodeF.label).toUInt64
    if st.es.size > 0 then
      let e := st.es[(rj % st.es.size.toUInt64).toNat]!
      h := mix h (if OOps.alive st.s e then 5 else 6)
      h := mix h (if OOps.owned st.s e then 7 else 8)
      h := mix h (OOps.get st.s (OOps.get st.s e OEdgeF.src) ONodeF.label).toUInt64
      let c := OOps.child st.s e OEdgeO.next
      h := mix h (if c.raw = 0 then 11 else 12)
  return h

def pickN (st : St S) (r : UInt64) : ONode := if st.ns.size == 0 then ⟨0⟩ else st.ns[(r % st.ns.size.toUInt64).toNat]!
def pickE (st : St S) (r : UInt64) : OEdge := if st.es.size == 0 then ⟨0⟩ else st.es[(r % st.es.size.toUInt64).toNat]!

def step : St S → UInt64 → St S
  | ⟨s, ns, es, h⟩, r =>
    let st : St S := ⟨s, ns, es, h⟩
    let a := pickN st (r >>> 16)
    let e := pickE st (r >>> 24)
    let e2 := pickE st (r >>> 40)
    let st' : St S := match (r >>> 8) % 14 with
    | 0 | 1 => let (p, s) := OOps.alloc s OKind.node fun | ONodeF.label => (r % 1000).toUInt32
               ⟨s, ns.push p, es, h⟩
    | 2 => let (p, s) := OOps.alloc s OKind.edge fun | OEdgeF.src => a | OEdgeF.dst => a
           ⟨s, ns, es.push p, h⟩
    | 3 => let (p, s) := OOps.allocInto s a ONodeO.firstEdge fun | OEdgeF.src => a | OEdgeF.dst => a
           ⟨s, ns, es.push p, h⟩
    | 4 => let (p, s) := OOps.allocInto s e OEdgeO.next fun | OEdgeF.src => a | OEdgeF.dst => a
           ⟨s, ns, es.push p, h⟩
    | 5 => ⟨OOps.put s a ONodeO.firstEdge e, ns, es, h⟩
    | 6 => ⟨OOps.put s e OEdgeO.next e2, ns, es, h⟩     -- includes e = e2 (self-ownership)
    | 7 => let (q, s) := OOps.take s a ONodeO.firstEdge
           ⟨s, ns, es, mix h (if q.raw = 0 then 13 else 14)⟩
    | 8 => let (q, s) := OOps.take s e OEdgeO.next
           ⟨s, ns, es, mix h (if q.raw = 0 then 13 else 14)⟩
    | 9 => ⟨OOps.free s a, ns, es, h⟩
    | 10 => ⟨OOps.free s e, ns, es, h⟩
    | 11 => ⟨OOps.freeAt s a ONodeO.firstEdge, ns, es, h⟩
    | 12 => ⟨OOps.freeAt s e OEdgeO.next, ns, es, h⟩
    | _ => ⟨OOps.set s a ONodeF.label (r % 777).toUInt32, ns, es, h⟩
    { st' with h := observe st' (r * 31) }

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def run (seed : UInt64) (n : Nat) : List UInt64 :=
  go ⟨OOps.empty, #[], #[], 1469598103934665603⟩ seed n []
where
  go (st : St S) (r : UInt64) : Nat → List UInt64 → List UInt64
    | 0, acc => acc
    | k + 1, acc => let st := step st (r ^^^ (r >>> 29)); go st (nextRand r) k (st.h :: acc)

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind (·.toNat?)).getD 3000
  let seeds := (args[1]?.bind (·.toNat?)).getD 20
  let mut bad := 0
  for sd in [:seeds] do
    let a := run (S := MemPrim.OwnMap OKind) (sd.toUInt64 * 7919 + 1) n
    let b := run (S := OwnModel OKind) (sd.toUInt64 * 7919 + 1) n
    if a != b then
      bad := bad + 1
      let idx := (a.reverse.zip b.reverse).findIdx? (fun (x, y) => x != y)
      IO.println s!"seed {sd}: MISMATCH at step {idx}"
  IO.println s!"done, {bad} mismatching seeds of {seeds}"
  return if bad == 0 then 0 else 1

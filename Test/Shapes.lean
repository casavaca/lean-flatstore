import Bytestore
import Test.OwnModel

/-!
# Kinds of different sizes, and fields of several words

Three kinds: `tiny` has one one-word field; `pair` has a two-word field and a one-word field;
`big` has a four-word field and two pointer fields. The differential test runs a random sequence of
allocations, writes, reads and frees on `MemMap Shape` and on `Model Shape`, including writes and
reads through dead pointers and through pointers of one kind built from the number of an object of
another kind, and compares everything the two sides answer.
-/

namespace Shapes
open Bytestore Bytestore.Schema Bytestore.MemPrim

/-- Two words. -/
structure Pair where
  lo : UInt64
  hi : UInt64
  deriving BEq, Repr, Inhabited

instance : Codec Pair 2 where
  encW p i := if i.val = 0 then p.lo else p.hi
  decW ws := ⟨ws 0, ws 1⟩
  decW_encW p := by cases p; rfl

/-- Four words. -/
structure Quad where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving BEq, Repr, Inhabited

instance : Codec Quad 4 where
  encW q i := match i with | 0 => q.a | 1 => q.b | 2 => q.c | 3 => q.d
  decW ws := ⟨ws 0, ws 1, ws 2, ws 3⟩
  decW_encW q := by cases q; rfl

inductive Shape | tiny | pair | big
  deriving DecidableEq, Repr

inductive TinyF | a
  deriving DecidableEq, Repr
inductive PairF | xy | tag
  deriving DecidableEq, Repr
inductive BigF | q | next | t
  deriving DecidableEq, Repr

abbrev SField : Shape → Type
  | .tiny => TinyF
  | .pair => PairF
  | .big => BigF

abbrev STy : {k : Shape} → SField k → Type
  | .tiny, .a => UInt8
  | .pair, .xy => Pair
  | .pair, .tag => Bool
  | .big, .q => Quad
  | .big, .next => PtrN Shape.big
  | .big, .t => PtrN Shape.tiny

abbrev sIndex : {k : Shape} → SField k → Nat
  | .tiny, .a => 0
  | .pair, .xy => 0
  | .pair, .tag => 2
  | .big, .q => 0
  | .big, .next => 4
  | .big, .t => 5

instance : Schema Shape where
  Field := SField
  Ty := STy
  kindIdx | .tiny => 0 | .pair => 1 | .big => 2
  kindIdx_lt k := by cases k <;> decide
  kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
  cls | .tiny => classOf 1 | .pair => classOf 3 | .big => classOf 6
  cls_lt k := by cases k <;> decide
  slotWidth
    | .tiny => classWidth (classOf 1)
    | .pair => classWidth (classOf 3)
    | .big => classWidth (classOf 6)
  slotWidth_lt k := by cases k <;> decide
  slotWidth_cls {k k'} h := by cases k <;> cases k' <;> simp_all <;> decide
  codec {k} f := match k, f with
    | .tiny, .a => inferInstance
    | .pair, .xy => inferInstance
    | .pair, .tag => inferInstance
    | .big, .q => inferInstance
    | .big, .next => inferInstance
    | .big, .t => inferInstance
  index := sIndex
  index_fit {k} f := by cases k <;> cases f <;> decide
  index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [sIndex]
  index_disj {k f g} h := by
    cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
  fields | .tiny => [.a] | .pair => [.xy, .tag] | .big => [.q, .next, .t]
  mem_fields {k} f := by cases k <;> cases f <;> simp
  dflt {k} f := match k, f with
    | .tiny, .a => 0
    | .pair, .xy => ⟨0, 0⟩
    | .pair, .tag => false
    | .big, .q => ⟨0, 0, 0, 0⟩
    | .big, .next => .nil
    | .big, .t => .nil

/-! ## The operations, over both stores -/

class Ops (S : Type) where
  empty : S
  get : S → {k : Shape} → Ptr k → (f : SField k) → STy f
  set : S → {k : Shape} → Ptr k → (f : SField k) → STy f → S
  alive : S → {k : Shape} → Ptr k → Bool
  alloc : S → (k : Shape) → ((f : SField k) → STy f) → Ptr k × S
  free : S → {k : Shape} → Ptr k → S

instance : Ops (MemMap Shape) where
  empty := MemMap.empty
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  alive s {_} p := s.alive p
  alloc s k init := s.alloc k init
  free s {_} p := s.free p

instance : Ops (Model Shape) where
  empty := Model.empty
  get s {_} p f := s.get p f
  set s {_} p f v := s.set p f v
  alive s {_} p := s.alive p
  alloc s k init := s.alloc k init
  free s {_} p := s.free p

def nextRand (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

variable {S : Type} [Ops S]

/-- Everything readable about the object numbered `raw`, read as each of the three kinds. -/
def observe (s : S) (raw : Nat) : UInt64 :=
  let t : Ptr Shape.tiny := ⟨raw⟩
  let p : Ptr Shape.pair := ⟨raw⟩
  let b : Ptr Shape.big := ⟨raw⟩
  let xy := Ops.get s p PairF.xy
  let q := Ops.get s b BigF.q
  let h := mix 17 (Ops.get s t TinyF.a).toUInt64
  let h := mix h xy.lo
  let h := mix h xy.hi
  let h := mix h (if Ops.get s p PairF.tag then 1 else 0)
  let h := mix h q.a
  let h := mix h q.b
  let h := mix h q.c
  let h := mix h q.d
  -- Where a pointer field leads, not its value: the two sides pack a pointer differently.
  let nx := Ops.get s b BigF.next
  let h := mix h (if nx.raw = 0 then 1 else 2)
  let h := mix h (Ops.get s (⟨nx.raw⟩ : Ptr Shape.big) BigF.q).a
  let tp := Ops.get s b BigF.t
  let h := mix h (if tp.raw = 0 then 3 else 4)
  let h := mix h (Ops.get s (⟨tp.raw⟩ : Ptr Shape.tiny) TinyF.a).toUInt64
  let h := mix h (if Ops.alive s t then 1 else 0)
  let h := mix h (if Ops.alive s p then 2 else 0)
  mix h (if Ops.alive s b then 4 else 0)

structure Run (S : Type) where
  store : S
  /-- The number of every object ever allocated, dead ones included. -/
  raws : Array Nat := #[]
  hash : UInt64 := 0
  trace : Array UInt64 := #[]

/-- One step. The record is taken apart first, so that the store is not shared while it is
written. -/
def step : Run S → UInt64 → Run S
  | ⟨s, raws, h, tr⟩, rnd =>
    let pick : Nat := if raws.isEmpty then 0 else (rnd / 7).toNat % raws.size
    let r : Nat := raws[pick]?.getD 0
    let w := rnd / 3
    match (rnd / 1024).toNat % 8 with
    | 0 =>
      let (p, s) := Ops.alloc s Shape.tiny fun | .a => w.toUInt8
      ⟨s, raws.push p.raw, mix h raws.size.toUInt64, tr⟩
    | 1 =>
      let (p, s) := Ops.alloc s Shape.pair fun | .xy => ⟨w, w * 3⟩ | .tag => w % 2 == 0
      ⟨s, raws.push p.raw, mix h raws.size.toUInt64, tr⟩
    | 2 =>
      let (p, s) := Ops.alloc s Shape.big fun
        | .q => ⟨w, w + 1, w + 2, w + 3⟩ | .next => ⟨r⟩ | .t => .nil
      ⟨s, raws.push p.raw, mix h raws.size.toUInt64, tr⟩
    | 3 =>
      let s := Ops.set s (⟨r⟩ : Ptr Shape.pair) PairF.xy ⟨w * 5, w * 7⟩
      ⟨s, raws, h, tr⟩
    | 4 =>
      let s := Ops.set s (⟨r⟩ : Ptr Shape.big) BigF.q ⟨w, w * 2, w * 4, w * 8⟩
      let s := Ops.set s (⟨r⟩ : Ptr Shape.tiny) TinyF.a w.toUInt8
      ⟨s, raws, h, tr⟩
    | 5 =>
      let s := Ops.set s (⟨r⟩ : Ptr Shape.big) BigF.t ⟨r⟩
      let s := Ops.set s (⟨r⟩ : Ptr Shape.pair) PairF.tag true
      ⟨s, raws, h, tr⟩
    | 6 =>
      let s := match (rnd / 65536).toNat % 3 with
        | 0 => Ops.free s (⟨r⟩ : Ptr Shape.tiny)
        | 1 => Ops.free s (⟨r⟩ : Ptr Shape.pair)
        | _ => Ops.free s (⟨r⟩ : Ptr Shape.big)
      ⟨s, raws, h, tr⟩
    | _ =>
      let o := observe s r
      ⟨s, raws, mix h o, tr.push (mix h o)⟩

def runSeq (s₀ : S) (seed : UInt64) (n : Nat) : Array UInt64 :=
  go ⟨s₀, #[], 0, #[]⟩ seed n
where
  go (r : Run S) (rnd : UInt64) : Nat → Array UInt64
    | 0 =>
      -- At the end, observe every object ever allocated.
      let final := r.raws.foldl (fun h raw => mix h (observe r.store raw)) r.hash
      r.trace.push final
    | k + 1 => go (step r rnd) (nextRand rnd) k

def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]?.bind (·.toNat?)).getD 20
  let n := (args[1]?.bind (·.toNat?)).getD 5000
  let mut bad := 0
  for i in [:seeds] do
    let seed := nextRand (i.toUInt64 + 1)
    let a := runSeq (Ops.empty : MemMap Shape) seed n
    let b := runSeq (Ops.empty : Model Shape) seed n
    if a != b then
      bad := bad + 1
      IO.eprintln s!"seed {i}: mismatch"
  IO.println s!"done, {bad} mismatching seeds of {seeds}, {n} steps each"
  return if bad == 0 then 0 else 1

end Shapes

def main (args : List String) : IO UInt32 := Shapes.main args

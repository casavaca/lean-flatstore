import FlatStore

/-!
# What a `UInt64` field costs above `2^63`

A Lean `Nat` at or above `2^63` is a heap object. A field memory holds 64-bit words, and a `UInt64`
field is read and written as a word, so such a value costs what a small one does. This checks it:
the same run of allocations of a kind with two `UInt64` fields, with the fields below `2^63` and at
it:

```
.lake/build/bin/encbench          -- the fields are `i`
.lake/build/bin/encbench big      -- the fields are `2^63 + i`
```
-/

open FlatStore FlatStore.Schema FlatStore.MemPrim

inductive K1 | a
abbrev F1 : K1 → Type | .a => Fin 2
abbrev T1 : {k : K1} → F1 k → Type | .a, _ => UInt64

instance : Schema K1 where
  Field := F1
  Ty := T1
  kindIdx _ := 0
  kindIdx_lt _ := by decide
  kindIdx_inj {k k'} _ := by cases k <;> cases k' <;> rfl
  cls _ := 1
  slotWidth _ := 2
  slotWidth_lt _ := by decide
  slotWidth_cls _ := rfl
  index {k} f := match k, f with | .a, f => f.val
  index_fit {k} f := by cases k; show f.val + 1 ≤ 2; omega
  index_inj {k f g} h := by cases k; exact Fin.ext h
  index_disj {k f g} h := by
    cases k; have : f.val ≠ g.val := fun e => h (Fin.ext e)
    show f.val + 1 ≤ g.val ∨ g.val + 1 ≤ f.val; omega
  fields | .a => [0, 1]
  mem_fields {k} f := by cases k; show f ∈ [(0 : Fin 2), 1]; match f with | 0 => simp | 1 => simp
  codec {k} f := match k, f with | .a, _ => inferInstance

@[noinline] def build (n : Nat) (base : UInt64) : MemMap K1 := Id.run do
  let mut s : MemMap K1 := MemMap.empty
  for i in [:n] do
    let s' := (s.alloc K1.a fun _ => base + i.toUInt64).store
    s := s'
  return s

def main (args : List String) : IO Unit := do
  let n := 2000000
  let base : UInt64 := if args.head? == some "big" then 2 ^ 63 else 0
  for _ in [:3] do
    let t0 ← IO.monoNanosNow
    let s := build n base
    let t1 ← IO.monoNanosNow
    IO.println s!"{if base == 0 then "small" else "big  "} {n} allocs in {(t1 - t0) / 1000000} ms  alive0={s.alive (⟨1⟩ : Ptr K1.a)}"

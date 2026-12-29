import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# A stack of cells, written from `docs/slotmap/README.md`

This is the code of that README's ownership section, in one file: what a reader who has just met
`slot_schema` writes, and the regression test that it keeps compiling and keeps answering what the
README says it answers.

Beyond the arithmetic, the ways of writing a push are each here and each compiles:

* `Stack.cell.newOwningNext`, the operation the schema generates — a new cell that owns the old
  root, in one call, with no function of one's own and no proof written (`sum3`);
* `push`, the same thing composed by hand out of `new` and `putNext`, which is what writing an
  operation of one's own looks like: the facts it needs about the handle it is **handed** are in
  its signature, and `@[own_facts]` is what lets the next call chain onto it (`sum3ByHand`);
* `pushWithLaws`, the same operation promising those two facts as theorems rather than letting the
  tactic read its body (`sum3WithLaws`);
* `push!`, for a handle whose facts are not to be had, which tests the conditions when it runs.

The three ways of joining `own_facts` are `README.md`'s "Extending it"; the last two entries are
its ② and ③.

The `#guard_msgs` at the bottom are the test that a schema's names stay the schema's names in what
Lean prints.
-/

open FlatStore

slot_schema Stack where
  cell where
    value : UInt32
    next : cell?

namespace Stack

/-! ## The push the schema generates

A push is a new cell that owns the old root, which is what `newOwningNext` is: the allocation and
the `put` as one operation, with the `put`'s conditions about the new cell proved from the
allocation. The two facts left for the caller are about the old root — that it is alive and that
nothing owns it — and in a chain of pushes the operation's own laws hand them to the next call,
so `sum3` below writes no proof and declares no function. -/

/-- Add up the chain from a live cell down. `valueU` and `nextU` read without a liveness check,
and the proof the next step needs is `alive_next`, which `own_tactic` finds. -/
def total (s : Stack.Store) (fuel : Nat) (acc : UInt32) (c : Stack.CellPtr)
    (hc : Stack.cell.alive s c := by own_tactic) : UInt32 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc := acc + Stack.cell.valueU s c
    let q := Stack.cell.nextU s c
    if h : q.raw = 0 then acc else total s fuel acc ⟨q.raw⟩

/-- Three pushes and a walk, with no proof written anywhere. -/
def sum3 : UInt32 :=
  let a := Stack.cell.new Stack.Store.empty 1
  let b := Stack.cell.newOwningNext a.store a.ptr 2
  let c := Stack.cell.newOwningNext b.store b.ptr 3
  total c.store 8 0 c.ptr

example : sum3 = 6 := by native_decide

/-! ## An operation of your own, and the attribute that keeps the chain going

A `push` written by hand is the same two steps with a name on them. `top` arrives as a parameter,
so nothing is known about it, and the facts `putNext` needs about it are the two autoParams of the
signature: together they say "`top` is the root of a stack", which is the invariant the caller
keeps. The body writes no proof — `own_tactic` carries both across the allocation.

`@[own_facts]` on the definition is what the **next** call needs. The tactic proves a condition by
looking at the operations the store was made by, and `push` is a name it does not look inside; the
attribute puts it in the set the tactic unfolds, so a chain of hand-written pushes goes through
exactly as a chain of `newOwningNext` does. -/

/-- Push `v`, composed by hand: the new cell owns the old root, and becomes the root. -/
@[own_facts] def push (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha : Stack.cell.alive s top := by own_tactic)
    (ho : Stack.cell.owned s top = false := by own_tactic) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  ⟨r.ptr, Stack.cell.putNext r.store r.ptr top⟩

/-- Three hand-written pushes, chained, with no proof written anywhere. -/
def sum3ByHand : UInt32 :=
  let a := Stack.cell.new Stack.Store.empty 1
  let b := push a.store a.ptr 2
  let c := push b.store b.ptr 3
  total c.store 8 0 c.ptr

example : sum3ByHand = 6 := by native_decide

/-! ## The other way to join the set: the guarantees as laws

The attribute lets the tactic see the body. An operation meant as API can promise the two facts
instead and keep its body to itself: state them as theorems, tag those, and each proof is the
tactic's own method written out by hand. -/

/-- The same push, with nothing said about its body. -/
def pushWithLaws (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha : Stack.cell.alive s top := by own_tactic)
    (ho : Stack.cell.owned s top = false := by own_tactic) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  ⟨r.ptr, Stack.cell.putNext r.store r.ptr top⟩

/-- What it hands the next call: its result is alive. -/
@[simp, own_facts] theorem alive_pushWithLaws (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha ho) : Stack.cell.alive (pushWithLaws s top v ha ho).store
      (pushWithLaws s top v ha ho).ptr = true := by
  simp +zetaDelta only [pushWithLaws, own_facts, *]

/-- And nothing owns it, so it is a root in its turn. -/
@[simp, own_facts] theorem owned_pushWithLaws (s : Stack.Store) (top : Stack.CellPtr) (v : UInt32)
    (ha ho) : Stack.cell.owned (pushWithLaws s top v ha ho).store
      (pushWithLaws s top v ha ho).ptr = false := by
  simp +zetaDelta only [pushWithLaws, own_facts, *]

/-- The two laws are all the chain needs. -/
def sum3WithLaws : UInt32 :=
  let a := Stack.cell.new Stack.Store.empty 1
  let b := pushWithLaws a.store a.ptr 2
  let c := pushWithLaws b.store b.ptr 3
  total c.store 8 0 c.ptr

example : sum3WithLaws = 6 := by native_decide

/-! ## Moving ownership, and why the `match` binds an equation

Putting a cell under the root means taking the root's child out first: `take` hands it back alive
and unowned, which is what `putNext` asks of a child. The `match` is written `match h : …`, so the
branch holds `h : t.taken.toOption = some o`; `alive_taken` and `owned_taken` are stated about
exactly that equation, and without it `own_tactic` has nothing to apply them to. -/

/-- Insert a cell holding `v` between `c` and what `c` owns. -/
def insertAfter (s : Stack.Store) (c : Stack.CellPtr) (v : UInt32)
    (hc : Stack.cell.alive s c := by own_tactic) : Stack.Store :=
  let t := Stack.cell.takeNext s c                    -- the old tail: alive, and now unowned
  let r := Stack.cell.newIntoNext t.store c v         -- the new cell, owned by `c`
  match h : t.taken.toOption with
  | none => r.store
  | some o => Stack.cell.putNext r.store r.ptr o      -- the old tail belongs to the new cell

/-! ## The tested forms

`push!` takes the root as a `Stack.CellPtr?` and tests the conditions when it runs. What it gives up
is the guarantee: handed a dead or already owned cell it panics, hands back the store it was given,
and the new cell's `next` stays empty — so the old chain is simply no longer reachable from the
new root. Nothing is proved about the result either, which is why `totalChecked` below reads
through the checked getters. -/

/-- Push with the condition tested rather than proved. -/
def push! (s : Stack.Store) (top : Stack.CellPtr?) (v : UInt32) :
    Alloced Stack.CellPtr Stack.Store :=
  let r := Stack.cell.new s v
  match top.toOption with
  | none => r
  | some o => ⟨r.ptr, Stack.cell.putNext! r.store r.ptr o⟩

/-- Add up the chain through the checked reads: a dead handle reads `0` and `.nil`. -/
def totalChecked (s : Stack.Store) (fuel : Nat) (acc : UInt32) (top : Stack.CellPtr?) : UInt32 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    match top.toOption with
    | none => acc
    | some c => totalChecked s fuel (acc + Stack.cell.value s c) (Stack.cell.next s c)

example :
    (let a := push! Stack.Store.empty .nil 1
     let b := push! a.store (.of a.ptr) 2
     let c := push! b.store (.of b.ptr) 3
     totalChecked c.store 8 0 (.of c.ptr)) = 6 := by native_decide

/-- `insertAfter` puts the new cell between `b` and `a`: 2 + 10 + 1. -/
example :
    (let a := Stack.cell.new Stack.Store.empty 1
     let b := Stack.cell.newOwningNext a.store a.ptr 2
     let s := insertAfter b.store b.ptr 10
     totalChecked s 8 0 (.of b.ptr)) = 13 := by native_decide

/-! ## Freeing

A root has no owner, so `free` takes it. What it owned stays alive and loses its owner: a leak,
which the next `free` can still reach. -/

example :
    (let a := Stack.cell.new Stack.Store.empty 1
     let b := Stack.cell.newOwningNext a.store a.ptr 2
     let s := Stack.cell.free b.store b.ptr
     (Stack.cell.alive s a.ptr, Stack.cell.owned s a.ptr, Stack.cell.value s a.ptr)) =
      (true, false, 1) := by native_decide

/-- An owned cell is freed through its owner. `freeAt` takes it out of the field and frees it, so
the owner survives and its field is empty. -/
example :
    (let a := Stack.cell.new Stack.Store.empty 1
     let b := Stack.cell.newOwningNext a.store a.ptr 2
     let s := b.store.freeAt b.ptr Stack.CellOwn.next
     (Stack.cell.alive s a.ptr, Stack.cell.alive s b.ptr, (Stack.cell.next s b.ptr).raw)) =
      (false, true, 0) := by native_decide

/-- Free a whole chain, root downwards: each cell's child outlives it, unowned, so the next step
may free that one. The reads and the frees are the tested forms — what survives a `free` depends
on the chain not being a cycle of owners, which `put` does not rule out, so there is nothing for
`own_tactic` to move across the `free`. -/
def dropAll (s : Stack.Store) (fuel : Nat) (top : Stack.CellPtr?) : Stack.Store :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match top.toOption with
    | none => s
    | some c =>
      let q := Stack.cell.next s c
      let s := Stack.cell.free! s c
      dropAll s fuel q

example :
    (let a := Stack.cell.new Stack.Store.empty 1
     let b := Stack.cell.newOwningNext a.store a.ptr 2
     let c := Stack.cell.newOwningNext b.store b.ptr 3
     let s := dropAll c.store 8 (.of c.ptr)
     Stack.cell.alive s a.ptr || Stack.cell.alive s b.ptr || Stack.cell.alive s c.ptr) =
      false := by native_decide

end Stack

/-! ## The names Lean prints

The store and the handles are the schema's own names in a signature and in an error message, not
the generic store they stand for. -/

/-- info: Stack.cell.new : Stack.Store → (value : UInt32) → Alloced Stack.CellPtr Stack.Store -/
#guard_msgs in #check Stack.cell.new

/-- info: Stack.Store.empty : Stack.Store -/
#guard_msgs in #check Stack.Store.empty

/-- info: Stack.cell.next : Stack.Store → Stack.CellPtr → Stack.CellPtr? -/
#guard_msgs in #check Stack.cell.next

/-- info: Stack.cell.newOwningNext (s✝ : Stack.Store) (child✝ : Stack.CellPtr) (value : UInt32) :
  (hc : Stack.cell.alive s✝ child✝ = true := by own_tactic) →
    (hc0 : Stack.cell.owned s✝ child✝ = false := by own_tactic) → Alloced Stack.CellPtr Stack.Store -/
#guard_msgs in #check Stack.cell.newOwningNext

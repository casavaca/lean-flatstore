import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# A kind whose fields are own fields alone

An own field takes a word of the slot as a data field does (`layout` in `Schema/Macro.lean`), so a
kind whose fields are own fields alone has a slot, a class and a width like any other, and
`slot_schema` accepts it. Everything the command generates for such a kind is generated here and
run:

* `Bag.root`, a list header that owns the first item and holds nothing else;
* `Cycle.node`, the smallest such kind: one own field, pointing at its own kind.

`Bag.item` has fields of both sorts and `Bag.label` data fields only, so one schema carries all
three shapes.
-/

open FlatStore

slot_schema Bag where
  root where
    first : item?
  item where
    value : UInt32
    next : item?
  label where
    text : UInt32

slot_schema Cycle where
  node where
    kid : node?

namespace OwnOnly

/-! ## What the slot of such a kind is

One own field is one word, so `root` is a one-word kind, as `label` is with one `UInt32`. The own
field is word `0` of the slot, where a data field would be, and `root` has no data field to be
disjoint from. -/

example : Schema.slotWidth Bag.Kind.root = 1 := rfl
example : Schema.fields Bag.Kind.root = [] := rfl
example : OwnSchema.owns Bag.Kind.root = [Bag.RootOwn.first] := rfl
example : OwnSchema.oindex (k := Bag.Kind.root) Bag.RootOwn.first = 0 := rfl
example : Schema.cls Bag.Kind.root = Schema.cls Bag.Kind.label := rfl

/-! ## `new` takes no argument at all

An own field takes no argument of `new`, so a kind of own fields alone has a `new` of the store
alone, and its law states the generic `alloc` with the initializer on an empty field type. -/

example : Bag.Store → Alloced Bag.RootPtr Bag.Store := Bag.root.new

/-- `new` on a root is the generic allocation with nothing to store. -/
theorem root_new_eq_alloc (s : Bag.Store) :
    Bag.root.new s = s.alloc Bag.Kind.root (fun f => nomatch f) :=
  Bag.root.new.eq_alloc s

/-- The same for the self-owning kind. -/
theorem node_new_eq_alloc (s : Cycle.Store) :
    Cycle.node.new s = s.alloc Cycle.Kind.node (fun f => nomatch f) :=
  Cycle.node.new.eq_alloc s

/-! ## The operations, run

A bag of three items, walked from the header down, and a chain of nodes each owning the next.
`own_tactic` finds the conditions of the allocations, the `put` and each step of a walk. Where a
proof is written out below, a kind with data fields beside its own field needs it written out just
the same: nothing here is harder for the tactic because the kind has no data field. -/

/-- Add up the items from a live one down. -/
def total (s : Bag.Store) (fuel : Nat) (acc : UInt32) (i : Bag.ItemPtr)
    (hi : Bag.item.alive s i := by own_tactic) : UInt32 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc := acc + Bag.item.valueU s i
    let q := Bag.item.nextU s i
    if h : q.raw = 0 then acc else total s fuel acc ⟨q.raw⟩

/-- Three items under one header, then the walk from the header down. Each `newOwningNext` makes
the item that owns the one before, and `putFirst` hangs the last of them on the root: every
condition of those calls is `own_tactic`'s, the root's liveness among them, carried across three
allocations. The step from the root into the list is `alive_first`, applied by hand — the tactic
supplies its `alive` argument but does not chain the two. -/
def bag3Total : UInt32 :=
  let r := Bag.root.new Bag.Store.empty
  let a := Bag.item.new r.store 1
  let b := Bag.item.newOwningNext a.store a.ptr 2
  let c := Bag.item.newOwningNext b.store b.ptr 3
  let s := Bag.root.putFirst c.store r.ptr c.ptr
  let q := Bag.root.first s r.ptr
  if h : q.raw = 0 then 0
  else total s 8 0 ⟨q.raw⟩ (Bag.root.alive_first s r.ptr (by own_tactic) h)

example : bag3Total = 6 := by native_decide

/-- `newIntoFirst` fills the root's field as it makes the item, and `takeFirst` empties it again
and hands the item back alive and unowned, which is what `free` asks for. -/
def intoAndBack : Bool :=
  let r := Bag.root.new Bag.Store.empty
  let i := Bag.root.newIntoFirst r.store r.ptr 7
  let t := Bag.root.takeFirst i.store r.ptr
  match h : t.taken.toOption with
  | none => false
  | some o =>
    let s := Bag.item.free t.store o
    -- the item is gone, the root is still there and its field is empty
    !Bag.item.alive s o && Bag.root.alive s r.ptr && (Bag.root.first s r.ptr).raw == 0

example : intoAndBack = true := by native_decide

/-- `freeAt` takes the item out of the root's field and frees it in one operation. The root is then
a live object with an empty field and no owner; `free!` tests that last condition when it runs,
which is what a store made by a `freeAt` asks for — `own_tactic` reads no fact off a `freeAt`, for
a kind of own fields alone as for any other. -/
def freeBoth : Bool :=
  let r := Bag.root.new Bag.Store.empty
  let i := Bag.root.newIntoFirst r.store r.ptr 7
  let s := i.store.freeAt r.ptr Bag.RootOwn.first
  let s := Bag.root.free! s r.ptr
  !Bag.item.alive s i.ptr && !Bag.root.alive s r.ptr

example : freeBoth = true := by native_decide

/-- The self-owning kind: a node that owns a node, walked with `kidU`. -/
def chain (s : Cycle.Store) (fuel : Nat) (acc : UInt32) (p : Cycle.NodePtr)
    (hp : Cycle.node.alive s p := by own_tactic) : UInt32 :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let q := Cycle.node.kidU s p
    if h : q.raw = 0 then acc + 1 else chain s fuel (acc + 1) ⟨q.raw⟩

/-- Three nodes, each owning the next: `newOwningKid` grows the chain from the bottom up. -/
def chain3 : UInt32 :=
  let a := Cycle.node.new Cycle.Store.empty
  let b := Cycle.node.newOwningKid a.store a.ptr
  let c := Cycle.node.newOwningKid b.store b.ptr
  chain c.store 8 0 c.ptr

example : chain3 = 3 := by native_decide

/-! ## The axioms of the generated laws

Every law of these kinds is proved from the library's, and so from `propext`, `Classical.choice`
and `Quot.sound` alone. -/

/--
info: 'Bag.root.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Bag.root.new.eq_alloc

/--
info: 'Bag.root.alive_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Bag.root.alive_first

/--
info: 'Bag.root.free_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Bag.root.free_dead

/--
info: 'Bag.root.get2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Bag.root.get2_eq

/--
info: 'Cycle.node.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cycle.node.new.eq_alloc

/--
info: 'OwnOnly.root_new_eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms root_new_eq_alloc

/--
info: 'OwnOnly.node_new_eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms node_new_eq_alloc

end OwnOnly

import FlatStore

/-!
# `new` in an owning store, seen through its law: `T.tree.new.eq_alloc`

An owning schema with a kind that has two own fields between its data fields (`tree`) and a kind
with data fields only (`leaf`). Every kind of an owning schema gets `new.eq_alloc` about
`OwnMap.alloc`, `leaf` too.

- The two laws are checked against initializers written out here, in declaration order of the
  data fields: the own fields `left` and `right` take no argument.
- Through the law and `OwnMap.alloc_fresh`, a `tree` made by `new` from any store reads back its
  data through the public getters, has both own fields empty and is unowned.
- `own_tactic` still discharges the conditions of a `put` after `new`.
- A slot freed with a child in it is reused by the next `new` of its kind: the new object has the
  new data and empty links, the old handle is stale, and the old child is alive and unowned. The
  same `new` is compared with the generic `alloc` from the same snapshot.

Each pair of same-typed fields gets distinct values, so a swap shows.
-/

namespace OwnNewClient
open FlatStore FlatStore.MemPrim

slot_schema T where
  tree where
    tag : UInt32
    left : leaf?
    weight : UInt32
    right : leaf?
  leaf where
    a : UInt32
    b : UInt32

/-! ## The laws, against initializers written out here -/

example (s : T.Store) (x y : UInt32) :
    T.tree.new s x y =
      s.alloc T.Kind.tree (fun f => match f with
        | T.TreeField.tag => x
        | T.TreeField.weight => y) :=
  T.tree.new.eq_alloc s x y

example (s : T.Store) (x y : UInt32) :
    T.leaf.new s x y =
      s.alloc T.Kind.leaf (fun f => match f with
        | T.LeafField.a => x
        | T.LeafField.b => y) :=
  T.leaf.new.eq_alloc s x y

/-! ## What a client reads off a new object, for any store -/

/-- The reference initializer of a `tree`, written out here. -/
abbrev treeInit (x y : UInt32) : (f : T.TreeField) → Schema.Ty (k := T.Kind.tree) f :=
  fun f => match f with
    | T.TreeField.tag => x
    | T.TreeField.weight => y

theorem tree_new_tag (s : T.Store) (x y : UInt32) :
    let r := T.tree.new s x y
    T.tree.tag r.store r.ptr = x := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.2.2.2 T.TreeField.tag

theorem tree_new_weight (s : T.Store) (x y : UInt32) :
    let r := T.tree.new s x y
    T.tree.weight r.store r.ptr = y := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.2.2.2 T.TreeField.weight

theorem tree_new_left (s : T.Store) (x y : UInt32) :
    let r := T.tree.new s x y
    T.tree.left r.store r.ptr = Ptr?.nil := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.2.2.1 T.TreeOwn.left

theorem tree_new_right (s : T.Store) (x y : UInt32) :
    let r := T.tree.new s x y
    T.tree.right r.store r.ptr = Ptr?.nil := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.2.2.1 T.TreeOwn.right

theorem tree_new_unowned (s : T.Store) (x y : UInt32) :
    let r := T.tree.new s x y
    T.tree.owned r.store r.ptr = false := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.2.1

theorem tree_new_was_dead (s : T.Store) (x y : UInt32) :
    T.tree.alive s (T.tree.new s x y).ptr = false := by
  rw [T.tree.new.eq_alloc]
  exact (s.alloc_fresh T.Kind.tree (treeInit x y)).2.1

/-! ## `own_tactic` after `new` -/

/-- A tree with a leaf in its `left`: every condition of the `put` is left to `own_tactic`. -/
def treeWithLeft (s : T.Store) (x y a b : UInt32) : T.Store :=
  let rt := T.tree.new s x y
  let rl := T.leaf.new rt.store a b
  T.tree.putLeft rl.store rt.ptr rl.ptr

/-! ## Slot reuse after a free, against `alloc` from the same snapshot -/

/-- A store with an unowned tree (tag 11, weight 22) whose `left` holds a leaf (33, 44), then the
tree freed. Returns the old tree's handle, the leaf's and the store after the free. -/
def freedParent : T.TreePtr × T.LeafPtr × T.Store :=
  let rt := T.tree.new T.Store.empty 11 22
  let rl := T.leaf.new rt.store 33 44
  let s := T.tree.putLeft rl.store rt.ptr rl.ptr
  (rt.ptr, rl.ptr, T.tree.free! s rt.ptr)

/-- What a client can see after the second tree is allocated into `r`: the slot and generation of
the old and new handles, whether the old handle is still alive, the new tree's data and links, its
ownership, and the old leaf's liveness, ownership and data. -/
def observe (old : T.TreePtr) (leaf : T.LeafPtr) (r : Alloced T.TreePtr T.Store) :
    List Nat :=
  let s := r.store
  let p := r.ptr
  [slotOf old.raw, slotOf p.raw, genOf old.raw, genOf p.raw,
    if T.tree.alive s old then 1 else 0, if T.tree.alive s p then 1 else 0,
    (T.tree.tag s p).toNat, (T.tree.weight s p).toNat,
    (T.tree.left s p).raw, (T.tree.right s p).raw,
    if T.tree.owned s p then 1 else 0,
    if T.leaf.alive s leaf then 1 else 0, if T.leaf.owned s leaf then 1 else 0,
    (T.leaf.a s leaf).toNat, (T.leaf.b s leaf).toNat]

def reuseNew : List Nat :=
  observe freedParent.1 freedParent.2.1 (T.tree.new freedParent.2.2 55 66)

def reuseAlloc : List Nat :=
  observe freedParent.1 freedParent.2.1 (freedParent.2.2.alloc T.Kind.tree (treeInit 55 66))

-- The old tree was owned by nothing and the leaf by it, before the free.
#guard
  let rt := T.tree.new T.Store.empty 11 22
  let rl := T.leaf.new rt.store 33 44
  let s := T.tree.putLeft rl.store rt.ptr rl.ptr
  T.tree.owned s rt.ptr == false && T.leaf.owned s rl.ptr && T.tree.left s rt.ptr == .of rl.ptr

-- Same slot, another generation, the old handle dead, the new one alive with the new data and
-- empty links and no owner, and the old leaf alive, released, with its data.
#guard
  match reuseNew with
  | [so, sn, go, gn, ao, an, tag, w, l, r, own, la, lo, a, b] =>
    so == sn && go != gn && ao == 0 && an == 1 && tag == 55 && w == 66 && l == 0 && r == 0 &&
      own == 0 && la == 1 && lo == 0 && a == 33 && b == 44
  | _ => false

-- `new` and the generic `alloc` from the same snapshot are seen the same.
#guard reuseNew == reuseAlloc

/-- And they are the same, by the law. -/
example : reuseNew = reuseAlloc := by
  unfold reuseNew reuseAlloc
  rw [T.tree.new.eq_alloc]
  rfl

/-! ## Trust -/

/--
info: 'OwnNewClient.T.tree.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms T.tree.new.eq_alloc

/--
info: 'OwnNewClient.T.leaf.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms T.leaf.new.eq_alloc

/--
info: 'OwnNewClient.tree_new_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tree_new_left

/--
info: 'OwnNewClient.tree_new_unowned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tree_new_unowned

end OwnNewClient

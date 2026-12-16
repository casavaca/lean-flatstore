import FlatStore

/-!
# Field names chosen against the binders of `new.eq_alloc`

The law of `new` names its value binders after the fields: `Graph.edge.new.eq_alloc` binds
`src dst next`, not `a1 a2 a3`. `elabNewLaw` also makes binders of its own — the store `s`, and
`m` and `base` for the writer's two arguments — and `newLawInit` makes the match variable `f`.
A field named `s`, `f`, `m` or `base` therefore has a binder spelled like one of those.

The binders are hygienic, and the field binders are made in a scope of their own, nested inside
the one the macro's `s`, `m`, `base` and `f` are made in, so a field named like one of them is a
different name and captures nothing. The schemas here are the test of that: every field name the
macro uses for a binder appears as a field, mixed with ordinary names, and each kind has two
fields of the same type, so a law that bound or stored the wrong one would still typecheck.

For each kind, the `example` states the law's equation with binders of its own, `a b c d`, and
closes by `exact`: a capture changes the statement, so the `example` fails to typecheck. The
`#check @` pins the names Lean prints for the law's binders, and `#print axioms` that the proofs
rest on nothing beyond Lean's own axioms.
-/

open FlatStore

namespace NewEqHygiene

/-! ## A plain store -/

slot_schema P where
  box where
    s : UInt32
    f : UInt32
    m : UInt32
    base : UInt32
  mixed where
    base : UInt32
    label : UInt32
    link : Ptr? box

-- The initializer's variable below is spelled `f`, like the macro's own, and a field of the kind
-- is named `f` too; the linter that flags a local named like a constructor is what that trips.
set_option linter.constructorNameAsVariable false in
/-- The law of `new` on four fields named like the macro's own binders, against an initializer
written out here by hand. -/
example (s : P.Store) (a b c d : UInt32) :
    P.box.new s a b c d =
      s.alloc P.Kind.box (fun f => match f with
        | P.BoxField.s => a
        | P.BoxField.f => b
        | P.BoxField.m => c
        | P.BoxField.base => d) :=
  P.box.new.eq_alloc s a b c d

/-- `base` mixed with ordinary field names, one of them a pointer. -/
example (s : P.Store) (a b : UInt32) (c : Ptr? P.Kind.box) :
    P.mixed.new s a b c =
      s.alloc P.Kind.mixed (fun f => match f with
        | P.MixedField.base => a
        | P.MixedField.label => b
        | P.MixedField.link => c) :=
  P.mixed.new.eq_alloc s a b c

/-! ## An owning store

`cell` has the same four data fields and an own field as well, which takes no argument of `new`
and no binder of the law.
-/

slot_schema Q where
  cell where
    s : UInt32
    f : UInt32
    m : UInt32
    base : UInt32
    next : cell?
  leaf where
    base : UInt32
    value : UInt32

set_option linter.constructorNameAsVariable false in
/-- The law of `new` on the owning store's `cell`: `OwnMap.alloc`, which leaves `next` empty. -/
example (s : Q.Store) (a b c d : UInt32) :
    Q.cell.new s a b c d =
      s.alloc Q.Kind.cell (fun f => match f with
        | Q.CellField.s => a
        | Q.CellField.f => b
        | Q.CellField.m => c
        | Q.CellField.base => d) :=
  Q.cell.new.eq_alloc s a b c d

/-- A kind of the owning store without own fields. -/
example (s : Q.Store) (a b : UInt32) :
    Q.leaf.new s a b =
      s.alloc Q.Kind.leaf (fun f => match f with
        | Q.LeafField.base => a
        | Q.LeafField.value => b) :=
  Q.leaf.new.eq_alloc s a b

/-! ## The names Lean prints

A binder spelled like one that is already in scope is printed with a suffix: the field `s` of
`box` as `s_1`, next to the store's `s`, and the match variable as `f_1`, next to the field `f`.
The fields `m` and `base` print as they are written, since the macro's `m` and `base` are binders
of the proof and not of the statement.
-/

/--
info: P.box.new.eq_alloc : ∀ (s : P.Store) (s_1 f m base : UInt32),
  P.box.new s s_1 f m base =
    MemPrim.MemMap.alloc s P.Kind.box fun f_1 =>
      match f_1 with
      | P.BoxField.s => s_1
      | P.BoxField.f => f
      | P.BoxField.m => m
      | P.BoxField.base => base
-/
#guard_msgs in
#check @P.box.new.eq_alloc

/--
info: P.mixed.new.eq_alloc : ∀ (s : P.Store) (base label : UInt32) (link : Ptr? P.Kind.box),
  P.mixed.new s base label link =
    MemPrim.MemMap.alloc s P.Kind.mixed fun f =>
      match f with
      | P.MixedField.base => base
      | P.MixedField.label => label
      | P.MixedField.link => link
-/
#guard_msgs in
#check @P.mixed.new.eq_alloc

/--
info: Q.cell.new.eq_alloc : ∀ (s : Q.Store) (s_1 f m base : UInt32),
  Q.cell.new s s_1 f m base =
    MemPrim.OwnMap.alloc s Q.Kind.cell fun f_1 =>
      match f_1 with
      | Q.CellField.s => s_1
      | Q.CellField.f => f
      | Q.CellField.m => m
      | Q.CellField.base => base
-/
#guard_msgs in
#check @Q.cell.new.eq_alloc

/--
info: Q.leaf.new.eq_alloc : ∀ (s : Q.Store) (base value : UInt32),
  Q.leaf.new s base value =
    MemPrim.OwnMap.alloc s Q.Kind.leaf fun f =>
      match f with
      | Q.LeafField.base => base
      | Q.LeafField.value => value
-/
#guard_msgs in
#check @Q.leaf.new.eq_alloc

/--
info: 'NewEqHygiene.P.box.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms P.box.new.eq_alloc

/--
info: 'NewEqHygiene.Q.cell.new.eq_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Q.cell.new.eq_alloc

/-! ## The fields read back

The values go in through `new` by position and come out through the getters by name: distinct
literals, so a swap fails `lake build` even without the proofs.
-/

/-- The four fields of a `box` made by `new`, read back through the public getters. -/
def boxBack : UInt32 × UInt32 × UInt32 × UInt32 :=
  let r := P.box.new P.Store.empty 11 22 33 44
  (P.box.s r.store r.ptr, P.box.f r.store r.ptr, P.box.m r.store r.ptr,
    P.box.base r.store r.ptr)

#guard boxBack == (11, 22, 33, 44)

/-- The same for the owning store's `cell`. -/
def cellBack : UInt32 × UInt32 × UInt32 × UInt32 :=
  let r := Q.cell.new Q.Store.empty 11 22 33 44
  (Q.cell.s r.store r.ptr, Q.cell.f r.store r.ptr, Q.cell.m r.store r.ptr,
    Q.cell.base r.store r.ptr)

#guard cellBack == (11, 22, 33, 44)

end NewEqHygiene

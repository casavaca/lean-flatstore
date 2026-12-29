import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# A write through a dead handle changes nothing

`set` tests liveness and answers the store itself when the test fails. What a reader can see of
that was already law — `get_dead` for the field written, `alive_set` for the headers,
`get_set_other` for every other field — but the store equality was not, so a user had to piece it
together and could never rewrite the write away.

`set_dead` is that equality: `MemMap.set_dead` and `OwnMap.set_dead` on the library's two maps,
and `setRadius_dead` beside `radius_dead` on a generated field, for a plain schema and an owning
one. This file states each of them by hand and closes the statement by `exact`, pins what `#check`
prints, and runs the plain store's case on a concrete store: two circles, the first one freed, a
write through its handle, and every field of both objects read back.
-/

open FlatStore FlatStore.Schema FlatStore.MemPrim

namespace SetDead

/-! ## Two schemas

The same kind twice: a plain store, and an owning one — the own field `next` is what makes
`OwnShapes.Store` an `OwnMap` rather than a `MemMap`.
-/

slot_schema Shapes where
  circle where
    radius : UInt64
    tag : UInt32

slot_schema OwnShapes where
  circle where
    radius : UInt64
    next : circle?

/-! A field named like the law takes the name, and Lean says so where the schema is written, as it
has always done for a field named `label_dead` or `label_set_self`. The schema below is the new
case: `setLabel_dead` was free before the write law was generated. -/

/--
error: `SetDead.Clash.box.setLabel_dead` has already been declared
-/
#guard_msgs in
slot_schema Clash where
  box where
    label : UInt32
    setLabel_dead : UInt32

/-! ## The library laws, stated by hand

Each `example` writes the law out at a concrete kind and field and closes it by `exact`, so a
statement that drifted would fail to typecheck.
-/

example (u : MemMap Shapes.Kind) (p : Ptr Shapes.Kind.circle) (v : UInt64)
    (h : u.alive p = false) : u.set p Shapes.CircleField.radius v = u :=
  MemMap.set_dead u p Shapes.CircleField.radius v h

example (u : OwnMap OwnShapes.Kind) (p : Ptr OwnShapes.Kind.circle) (v : UInt64)
    (h : u.alive p = false) : u.set p OwnShapes.CircleField.radius v = u :=
  OwnMap.set_dead u p OwnShapes.CircleField.radius v h

/-- The law as a rewrite: with the write gone, a read anywhere in the store is a read of the
store the free left, whatever field and whatever object it names. -/
example (u : MemMap Shapes.Kind) {k : Shapes.Kind} (p : Ptr Shapes.Kind.circle) (q : Ptr k)
    (g : Field k) (v : UInt64) (h : u.alive p = false) :
    (u.set p Shapes.CircleField.radius v).get q g = u.get q g := by
  rw [MemMap.set_dead u p Shapes.CircleField.radius v h]

/-- Two writes through the same dead handle, rewritten away one after the other. -/
example (u : OwnMap OwnShapes.Kind) (p : Ptr OwnShapes.Kind.circle) (v w : UInt64)
    (h : u.alive p = false) :
    (u.set p OwnShapes.CircleField.radius v).set p OwnShapes.CircleField.radius w = u := by
  rw [OwnMap.set_dead u p OwnShapes.CircleField.radius v h,
    OwnMap.set_dead u p OwnShapes.CircleField.radius w h]

/-! ## The generated per-field laws

`setRadius_dead` is `set_dead` at this kind and this field, with the field's own type on the
value: the write through a dead handle **is** the store it was given.
-/

example (s : Shapes.Store) (p : Shapes.CirclePtr) (v : UInt64)
    (h : Shapes.circle.alive s p = false) : Shapes.circle.setRadius s p v = s :=
  Shapes.circle.setRadius_dead s p v h

example (s : Shapes.Store) (p : Shapes.CirclePtr) (v : UInt32)
    (h : Shapes.circle.alive s p = false) : Shapes.circle.setTag s p v = s :=
  Shapes.circle.setTag_dead s p v h

example (s : OwnShapes.Store) (p : OwnShapes.CirclePtr) (v : UInt64)
    (h : OwnShapes.circle.alive s p = false) : OwnShapes.circle.setRadius s p v = s :=
  OwnShapes.circle.setRadius_dead s p v h

/-- The generated law used as a rewrite, next to the generated read law of the same field: after
the write is gone, the dead handle still reads the field's default. -/
example (s : Shapes.Store) (p : Shapes.CirclePtr) (v : UInt64)
    (h : Shapes.circle.alive s p = false) :
    Shapes.circle.radius (Shapes.circle.setRadius s p v) p = 0 := by
  rw [Shapes.circle.setRadius_dead s p v h, Shapes.circle.radius_dead s p h]
  rfl

/-! ## What `#check` prints -/

/--
info: @MemMap.set_dead : ∀ {K : Type} [inst : Schema K] [inst_1 : VecSchema K] (u : MemMap K) {k : K} (p : Ptr k)
  (f : Field k) (v : Ty f), u.alive p = false → u.set p f v = u
-/
#guard_msgs in
#check @MemMap.set_dead

/--
info: @OwnMap.set_dead : ∀ {K : Type} [inst : OwnSchema K] (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f),
  u.alive p = false → u.set p f v = u
-/
#guard_msgs in
#check @OwnMap.set_dead

/--
info: Shapes.circle.setRadius_dead : ∀ (s : Shapes.Store) (p : Shapes.CirclePtr) (v : UInt64),
  Shapes.circle.alive s p = false → Shapes.circle.setRadius s p v = s
-/
#guard_msgs in
#check @Shapes.circle.setRadius_dead

/--
info: OwnShapes.circle.setRadius_dead : ∀ (s : OwnShapes.Store) (p : OwnShapes.CirclePtr) (v : UInt64),
  OwnShapes.circle.alive s p = false → OwnShapes.circle.setRadius s p v = s
-/
#guard_msgs in
#check @OwnShapes.circle.setRadius_dead

/-! ## The axioms the proofs rest on -/

/--
info: 'FlatStore.MemPrim.MemMap.set_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MemMap.set_dead

/--
info: 'FlatStore.MemPrim.OwnMap.set_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OwnMap.set_dead

/--
info: 'SetDead.Shapes.circle.setRadius_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shapes.circle.setRadius_dead

/--
info: 'SetDead.OwnShapes.circle.setRadius_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OwnShapes.circle.setRadius_dead

/-! ## On a concrete store

Two circles with values no other field holds, then the first one freed. `freed.1` is the dead
handle, `freed.2.1` the live one, `freed.2.2` the store.
-/

def freed : Shapes.CirclePtr × Shapes.CirclePtr × Shapes.Store :=
  let a := Shapes.circle.new Shapes.Store.empty 10 11
  let b := Shapes.circle.new a.store 20 22
  (a.ptr, b.ptr, Shapes.circle.free b.store a.ptr)

#guard Shapes.circle.alive freed.2.2 freed.1 == false
#guard Shapes.circle.alive freed.2.2 freed.2.1 == true

/-- The write through the dead handle, with a value neither circle was made with. -/
def written : Shapes.Store := Shapes.circle.setRadius freed.2.2 freed.1 999

-- Nothing the store answers moved: the dead handle reads the defaults, the live object reads
-- what it was made with, and both are as alive as they were.
#guard (Shapes.circle.radius written freed.1, Shapes.circle.tag written freed.1) == (0, 0)
#guard (Shapes.circle.radius written freed.2.1, Shapes.circle.tag written freed.2.1) == (20, 22)
#guard (Shapes.circle.alive written freed.1, Shapes.circle.alive written freed.2.1) ==
  (false, true)

/-- And the store is the store, which is what the reads above can only suggest: the law closes it
with the liveness decided on the spot. -/
example : written = freed.2.2 :=
  Shapes.circle.setRadius_dead freed.2.2 freed.1 999 (by native_decide)

/-! ### The owning store

The same run on `OwnShapes`, where a write has the back-pointer memories beside the slot map to
leave alone as well. Nothing owns either circle, which is what `free` there asks for.
-/

def ownFreed : OwnShapes.CirclePtr × OwnShapes.CirclePtr × OwnShapes.Store :=
  let a := OwnShapes.circle.new OwnShapes.Store.empty 10
  let b := OwnShapes.circle.new a.store 20
  (a.ptr, b.ptr, OwnShapes.circle.free b.store a.ptr)

def ownWritten : OwnShapes.Store := OwnShapes.circle.setRadius ownFreed.2.2 ownFreed.1 999

#guard (OwnShapes.circle.radius ownWritten ownFreed.1,
  OwnShapes.circle.radius ownWritten ownFreed.2.1) == (0, 20)
#guard (OwnShapes.circle.alive ownWritten ownFreed.1,
  OwnShapes.circle.alive ownWritten ownFreed.2.1) == (false, true)
#guard ((OwnShapes.circle.next ownWritten ownFreed.2.1).raw,
  OwnShapes.circle.owned ownWritten ownFreed.2.1) == (0, false)

example : ownWritten = ownFreed.2.2 :=
  OwnShapes.circle.setRadius_dead ownFreed.2.2 ownFreed.1 999 (by native_decide)

end SetDead

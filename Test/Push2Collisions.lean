import FlatStore

/-!
# Generated names that look like the law of a double push

The law of `push2<Field>` is `push2<Field>.eq_push_twice`, a child of the operation. Its former
name `push2<Field>_eq` is one component under the kind's namespace, where the accessors are, so a
schema can have an accessor of that name:

- `Getter`: a data field `push2Head_eq`, whose getter is `Getter.node.push2Head_eq`;
- `Methods`: own fields `head` then `head_eq`, so the double push of `head_eq` is
  `Methods.node.push2Head_eq`;
- `MethodsRev`: the same own fields in the other order.

All three elaborated before the laws were generated, and must still: each accessor keeps its name
and its type, the law of each list is at its canonical name, and the short alias is declared only
where nothing else has the name. The types are checked rather than the names, because a theorem
that took an accessor's name would still be found by that name. The runtime checks read the
colliding getter back and push onto each list, by position and by name.

`Nested` is a schema declared inside a namespace, for the law's name in an enclosing namespace;
`Test/Push2Laws.lean` uses it from another module.
-/

open FlatStore

namespace Push2Collisions

slot_schema Getter where
  node where
    push2Head_eq : UInt32
    head : edge?
  edge where
    value : UInt32
    next : edge?

slot_schema Methods where
  node where
    label : UInt32
    head : edge?
    head_eq : edge?
  edge where
    value : UInt32
    next : edge?

slot_schema MethodsRev where
  node where
    label : UInt32
    head_eq : edge?
    head : edge?
  edge where
    value : UInt32
    next : edge?

/-! ## The accessors keep their types -/

/-- info: Getter.node.push2Head_eq : Getter.Store → Getter.NodePtr → UInt32 -/
#guard_msgs in
#check @Getter.node.push2Head_eq

/--
info: @Methods.node.push2Head_eq : (s : Methods.Store) →
  (p : Methods.NodePtr) →
    UInt32 →
      UInt32 →
        autoParam (Methods.node.alive s p = true) Methods.node.push2Head_eq._auto_1 →
          Alloced Methods.EdgePtr Methods.Store
-/
#guard_msgs in
#check @Methods.node.push2Head_eq

/--
info: @MethodsRev.node.push2Head_eq : (s : MethodsRev.Store) →
  (p : MethodsRev.NodePtr) →
    UInt32 →
      UInt32 →
        autoParam (MethodsRev.node.alive s p = true) MethodsRev.node.push2Head_eq._auto_1 →
          Alloced MethodsRev.EdgePtr MethodsRev.Store
-/
#guard_msgs in
#check @MethodsRev.node.push2Head_eq

/-! ## The laws are at their canonical names -/

/--
info: Getter.node.push2Head.eq_push_twice : ∀ (s : Getter.Store) (p : Getter.NodePtr) (a1 b1 : UInt32)
  (h : Getter.node.alive s p = true),
  Getter.node.push2Head s p a1 b1 h =
    let r := Getter.node.pushHead s p a1 h;
    Getter.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @Getter.node.push2Head.eq_push_twice

/--
info: Methods.node.push2Head.eq_push_twice : ∀ (s : Methods.Store) (p : Methods.NodePtr) (a1 b1 : UInt32)
  (h : Methods.node.alive s p = true),
  Methods.node.push2Head s p a1 b1 h =
    let r := Methods.node.pushHead s p a1 h;
    Methods.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @Methods.node.push2Head.eq_push_twice

/--
info: Methods.node.push2Head_eq.eq_push_twice : ∀ (s : Methods.Store) (p : Methods.NodePtr) (a1 b1 : UInt32)
  (h : Methods.node.alive s p = true),
  Methods.node.push2Head_eq s p a1 b1 h =
    let r := Methods.node.pushHead_eq s p a1 h;
    Methods.node.pushHead_eq r.store p b1 ⋯
-/
#guard_msgs in
#check @Methods.node.push2Head_eq.eq_push_twice

/--
info: MethodsRev.node.push2Head.eq_push_twice : ∀ (s : MethodsRev.Store) (p : MethodsRev.NodePtr) (a1 b1 : UInt32)
  (h : MethodsRev.node.alive s p = true),
  MethodsRev.node.push2Head s p a1 b1 h =
    let r := MethodsRev.node.pushHead s p a1 h;
    MethodsRev.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @MethodsRev.node.push2Head.eq_push_twice

/--
info: MethodsRev.node.push2Head_eq.eq_push_twice : ∀ (s : MethodsRev.Store) (p : MethodsRev.NodePtr) (a1 b1 : UInt32)
  (h : MethodsRev.node.alive s p = true),
  MethodsRev.node.push2Head_eq s p a1 b1 h =
    let r := MethodsRev.node.pushHead_eq s p a1 h;
    MethodsRev.node.pushHead_eq r.store p b1 ⋯
-/
#guard_msgs in
#check @MethodsRev.node.push2Head_eq.eq_push_twice

/-! The short alias is declared where it is free: for `head_eq`, whose `push2Head_eq_eq` nothing
else has. For `head` its name is the getter in `Getter` and the double push in the other two. -/

/--
info: Methods.node.push2Head_eq_eq : ∀ (s : Methods.Store) (p : Methods.NodePtr) (a1 b1 : UInt32)
  (h : Methods.node.alive s p = true),
  Methods.node.push2Head_eq s p a1 b1 h =
    let r := Methods.node.pushHead_eq s p a1 h;
    Methods.node.pushHead_eq r.store p b1 ⋯
-/
#guard_msgs in
#check @Methods.node.push2Head_eq_eq

/-! ## The accessors at run time -/

/-- The getter of the data field `push2Head_eq` reads what `new` and `setPush2Head_eq` wrote, and
a double push onto `head` leaves it alone. -/
def getterRun : Option (UInt32 × UInt32 × UInt32 × List UInt32) :=
  let r0 := Getter.node.new Getter.Store.empty 0xC0FFEE
  if h : Getter.node.alive r0.store r0.ptr then
    let v0 := Getter.node.push2Head_eq r0.store r0.ptr
    let s1 := Getter.node.setPush2Head_eq r0.store r0.ptr 0xBEEF
    let v1 := Getter.node.push2Head_eq s1 r0.ptr
    let r := Getter.node.push2Head s1 r0.ptr 11 21
    let v2 := Getter.node.push2Head_eq r.store r0.ptr
    let e2 : Getter.EdgePtr := ⟨(Getter.node.head r.store r0.ptr).raw⟩
    let e1 : Getter.EdgePtr := ⟨(Getter.edge.next r.store e2).raw⟩
    some (v0, v1, v2, [Getter.edge.value r.store e2, Getter.edge.value r.store e1])
  else none

#guard getterRun == some (0xC0FFEE, 0xBEEF, 0xBEEF, [21, 11])

/-- The values on the list a field heads, from the head: at most `n` edges. -/
def Methods.list (s : Methods.Store) (head : Methods.EdgePtr?) : Nat → List UInt32
  | 0 => []
  | n + 1 =>
    if head.raw == 0 then [] else
      let e : Methods.EdgePtr := ⟨head.raw⟩
      Methods.edge.value s e :: Methods.list s (Methods.edge.next s e) n

def MethodsRev.list (s : MethodsRev.Store) (head : MethodsRev.EdgePtr?) : Nat → List UInt32
  | 0 => []
  | n + 1 =>
    if head.raw == 0 then [] else
      let e : MethodsRev.EdgePtr := ⟨head.raw⟩
      MethodsRev.edge.value s e :: MethodsRev.list s (MethodsRev.edge.next s e) n

/-- Double pushes onto `head` and onto `head_eq`, each with values of its own, the first
positional and the second by name; each list holds only its own values. -/
def methodsRun : Option (List UInt32 × List UInt32 × List UInt32 × List UInt32) :=
  let r0 := Methods.node.new Methods.Store.empty 7
  if h : Methods.node.alive r0.store r0.ptr then
    let p := r0.ptr
    let r1 := Methods.node.push2Head r0.store p 11 12 h
    let afterHead := (Methods.list r1.store (Methods.node.head r1.store p) 10,
      Methods.list r1.store (Methods.node.head_eq r1.store p) 10)
    let r2 := Methods.node.push2Head_eq r1.store p (value2 := 32) (value := 31)
    some (afterHead.1, afterHead.2, Methods.list r2.store (Methods.node.head r2.store p) 10,
      Methods.list r2.store (Methods.node.head_eq r2.store p) 10)
  else none

#guard methodsRun == some ([12, 11], [], [12, 11], [32, 31])

def methodsRevRun : Option (List UInt32 × List UInt32 × List UInt32 × List UInt32) :=
  let r0 := MethodsRev.node.new MethodsRev.Store.empty 7
  if h : MethodsRev.node.alive r0.store r0.ptr then
    let p := r0.ptr
    let r1 := MethodsRev.node.push2Head_eq r0.store p 31 32 h
    let afterEq := (MethodsRev.list r1.store (MethodsRev.node.head r1.store p) 10,
      MethodsRev.list r1.store (MethodsRev.node.head_eq r1.store p) 10)
    let r2 := MethodsRev.node.push2Head r1.store p (value2 := 12) (value := 11)
    some (afterEq.1, afterEq.2, MethodsRev.list r2.store (MethodsRev.node.head r2.store p) 10,
      MethodsRev.list r2.store (MethodsRev.node.head_eq r2.store p) 10)
  else none

#guard methodsRevRun == some ([], [32, 31], [12, 11], [32, 31])

/-! ## A schema in a nested namespace -/

namespace Outer.Inner

slot_schema Nested where
  node where
    label : UInt32
    head : edge?
  edge where
    value : UInt32
    next : edge?

end Outer.Inner

/--
info: Outer.Inner.Nested.node.push2Head.eq_push_twice : ∀ (s : Outer.Inner.Nested.Store) (p : Outer.Inner.Nested.NodePtr)
  (a1 b1 : UInt32) (h : Outer.Inner.Nested.node.alive s p = true),
  Outer.Inner.Nested.node.push2Head s p a1 b1 h =
    let r := Outer.Inner.Nested.node.pushHead s p a1 h;
    Outer.Inner.Nested.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @Outer.Inner.Nested.node.push2Head.eq_push_twice

end Push2Collisions

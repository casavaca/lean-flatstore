import FlatStore

/-!
# Field names chosen against the names of `push2<Field>` and its law

The law of `push2<Field>` is `push2<Field>.eq_push_twice`, a second name component under the
operation, and the short alias `push2<Field>_eq` is declared only where it is free. The schemas
here pick field names that the generator's own naming conventions relate to each other or to
its binders, and check, with `#guard_msgs` on `#check @`, that every operation keeps its type,
that each law is at its canonical name with the statement about its own operations, and that the
alias is the law where it is declared:

- `AX`: own fields and data fields `x, x2, x_2`, so the operations are `push2X`, `push2X2`,
  `push2X_2` and the second group's labels are `x_2_1, x22, x_22` (`push2Labels`);
- `AS`: own fields and data fields `s, p, hp`, the names of the generated functions' binders;
- `AA`: a theorem of the user's at the alias's name, declared before the schema: it keeps its
  statement, the alias is skipped, and the canonical law is declared and used by `rw`;
- `Esc`: escaped identifiers that contain a dot, apart from real name components. The data field
  `«push2Head.eq_push_twice»` has a getter whose name is one component, so it lives next to the
  law `push2Head.eq_push_twice`, which is two; the own field `«x.y»` has the operation
  `«push2X.y»` and the law `«push2X.y».eq_push_twice`; the data field `«a.b»` of the list's kind
  is a first-group label `«a.b»` and a second-group label `«a.b2»`;
- `Occ`: a declaration of the user's at the canonical law's name. The schema reports that the
  name is taken, as an error on the schema, and declares the rest of the schema.

A field name with a dot that is not escaped, `a.b : UInt32`, is not a legal field: the schema is
an error, from Lean's binder check (invalid binder name `a.b`, it must be atomic). So the only way
a dot gets into a field's name is an escaped identifier, which is one name component.

The runtime checks push onto each of the lists in `AX` and `AS` by name and read every list back.
-/

open FlatStore

namespace Push2NameAdversarial

/-! ## `x, x2, x_2` -/

slot_schema AX where
  node where
    label : UInt32
    x : edge?
    x2 : edge?
    x_2 : edge?
  edge where
    x : UInt32
    x2 : UInt32
    x_2 : UInt32
    next : edge?

/--
info: @AX.node.pushX : (s : AX.Store) →
  (p : AX.NodePtr) →
    UInt32 → UInt32 → UInt32 → autoParam (AX.node.alive s p = true) AX.node.pushX._auto_1 → Alloced AX.EdgePtr AX.Store
-/
#guard_msgs in
#check @AX.node.pushX

/--
info: @AX.node.push2X : (s : AX.Store) →
  (p : AX.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 → UInt32 → autoParam (AX.node.alive s p = true) AX.node.push2X._auto_1 → Alloced AX.EdgePtr AX.Store
-/
#guard_msgs in
#check @AX.node.push2X

/--
info: @AX.node.push2X2 : (s : AX.Store) →
  (p : AX.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 → UInt32 → autoParam (AX.node.alive s p = true) AX.node.push2X2._auto_1 → Alloced AX.EdgePtr AX.Store
-/
#guard_msgs in
#check @AX.node.push2X2

/--
info: @AX.node.push2X_2 : (s : AX.Store) →
  (p : AX.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 →
              UInt32 → autoParam (AX.node.alive s p = true) AX.node.push2X_2._auto_1 → Alloced AX.EdgePtr AX.Store
-/
#guard_msgs in
#check @AX.node.push2X_2

/--
info: AX.node.push2X.eq_push_twice : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AX.node.alive s p = true),
  AX.node.push2X s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX s p a1 a2 a3 h;
    AX.node.pushX r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X.eq_push_twice

/--
info: AX.node.push2X2.eq_push_twice : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AX.node.alive s p = true),
  AX.node.push2X2 s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX2 s p a1 a2 a3 h;
    AX.node.pushX2 r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X2.eq_push_twice

/--
info: AX.node.push2X_2.eq_push_twice : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AX.node.alive s p = true),
  AX.node.push2X_2 s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX_2 s p a1 a2 a3 h;
    AX.node.pushX_2 r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X_2.eq_push_twice

/-! Each alias is free here, so each is declared, with its own law's statement. -/

/--
info: AX.node.push2X_eq : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32) (h : AX.node.alive s p = true),
  AX.node.push2X s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX s p a1 a2 a3 h;
    AX.node.pushX r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X_eq

/--
info: AX.node.push2X2_eq : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32) (h : AX.node.alive s p = true),
  AX.node.push2X2 s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX2 s p a1 a2 a3 h;
    AX.node.pushX2 r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X2_eq

/--
info: AX.node.push2X_2_eq : ∀ (s : AX.Store) (p : AX.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32) (h : AX.node.alive s p = true),
  AX.node.push2X_2 s p a1 a2 a3 b1 b2 b3 h =
    let r := AX.node.pushX_2 s p a1 a2 a3 h;
    AX.node.pushX_2 r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AX.node.push2X_2_eq

/-- The edges on a list of `AX`, from its head, as `(x, x2, x_2)`: at most `n` of them. -/
def AX.list (s : AX.Store) (head : AX.EdgePtr?) : Nat → List (UInt32 × UInt32 × UInt32)
  | 0 => []
  | n + 1 =>
    if head.raw == 0 then [] else
      let e : AX.EdgePtr := ⟨head.raw⟩
      (AX.edge.x s e, AX.edge.x2 s e, AX.edge.x_2 s e) :: AX.list s (AX.edge.next s e) n

/-- A double push onto each of the three lists, every value passed by its label, in an order
that is not the parameters' order; then the three lists. -/
def AX.run : Option (List (List (UInt32 × UInt32 × UInt32))) :=
  let r0 := AX.node.new AX.Store.empty 7
  if h : AX.node.alive r0.store r0.ptr then
    let p := r0.ptr
    let r1 := AX.node.push2X r0.store p (x_22 := 123) (x22 := 122) (x_2_1 := 121)
      (x_2 := 113) (x2 := 112) (x := 111) h
    let r2 := AX.node.push2X2 r1.store p (x_2_1 := 221) (x := 211) (x22 := 222) (x2 := 212)
      (x_22 := 223) (x_2 := 213)
    let r3 := AX.node.push2X_2 r2.store p 311 312 313 321 322 323
    let s := r3.store
    some [AX.list s (AX.node.x s p) 4, AX.list s (AX.node.x2 s p) 4,
      AX.list s (AX.node.x_2 s p) 4]
  else none

#guard AX.run == some [[(121, 122, 123), (111, 112, 113)], [(221, 222, 223), (211, 212, 213)],
  [(321, 322, 323), (311, 312, 313)]]

/-! ## `s, p, hp` -/

slot_schema AS where
  node where
    label : UInt32
    s : edge?
    p : edge?
    hp : edge?
  edge where
    s : UInt32
    p : UInt32
    hp : UInt32
    next : edge?

/--
info: @AS.node.pushS : (s : AS.Store) →
  (p : AS.NodePtr) →
    UInt32 → UInt32 → UInt32 → autoParam (AS.node.alive s p = true) AS.node.pushS._auto_1 → Alloced AS.EdgePtr AS.Store
-/
#guard_msgs in
#check @AS.node.pushS

/--
info: @AS.node.push2S : (s : AS.Store) →
  (p : AS.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 → UInt32 → autoParam (AS.node.alive s p = true) AS.node.push2S._auto_1 → Alloced AS.EdgePtr AS.Store
-/
#guard_msgs in
#check @AS.node.push2S

/--
info: @AS.node.push2P : (s : AS.Store) →
  (p : AS.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 → UInt32 → autoParam (AS.node.alive s p = true) AS.node.push2P._auto_1 → Alloced AS.EdgePtr AS.Store
-/
#guard_msgs in
#check @AS.node.push2P

/--
info: @AS.node.push2Hp : (s : AS.Store) →
  (p : AS.NodePtr) →
    UInt32 →
      UInt32 →
        UInt32 →
          UInt32 →
            UInt32 → UInt32 → autoParam (AS.node.alive s p = true) AS.node.push2Hp._auto_1 → Alloced AS.EdgePtr AS.Store
-/
#guard_msgs in
#check @AS.node.push2Hp

/--
info: AS.node.push2S.eq_push_twice : ∀ (s : AS.Store) (p : AS.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AS.node.alive s p = true),
  AS.node.push2S s p a1 a2 a3 b1 b2 b3 h =
    let r := AS.node.pushS s p a1 a2 a3 h;
    AS.node.pushS r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AS.node.push2S.eq_push_twice

/--
info: AS.node.push2P.eq_push_twice : ∀ (s : AS.Store) (p : AS.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AS.node.alive s p = true),
  AS.node.push2P s p a1 a2 a3 b1 b2 b3 h =
    let r := AS.node.pushP s p a1 a2 a3 h;
    AS.node.pushP r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AS.node.push2P.eq_push_twice

/--
info: AS.node.push2Hp.eq_push_twice : ∀ (s : AS.Store) (p : AS.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32)
  (h : AS.node.alive s p = true),
  AS.node.push2Hp s p a1 a2 a3 b1 b2 b3 h =
    let r := AS.node.pushHp s p a1 a2 a3 h;
    AS.node.pushHp r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AS.node.push2Hp.eq_push_twice

/--
info: AS.node.push2Hp_eq : ∀ (s : AS.Store) (p : AS.NodePtr) (a1 a2 a3 b1 b2 b3 : UInt32) (h : AS.node.alive s p = true),
  AS.node.push2Hp s p a1 a2 a3 b1 b2 b3 h =
    let r := AS.node.pushHp s p a1 a2 a3 h;
    AS.node.pushHp r.store p b1 b2 b3 ⋯
-/
#guard_msgs in
#check @AS.node.push2Hp_eq

def AS.list (st : AS.Store) (head : AS.EdgePtr?) : Nat → List (UInt32 × UInt32 × UInt32)
  | 0 => []
  | n + 1 =>
    if head.raw == 0 then [] else
      let e : AS.EdgePtr := ⟨head.raw⟩
      (AS.edge.s st e, AS.edge.p st e, AS.edge.hp st e) :: AS.list st (AS.edge.next st e) n

/-- The labels of `push2<Field>` here are `s p hp s2 p2 hp2`; the store, node and proof
parameters are hygienic, so the named arguments `s` and `p` are the values. -/
def AS.run : Option (List (List (UInt32 × UInt32 × UInt32))) :=
  let r0 := AS.node.new AS.Store.empty 7
  if h : AS.node.alive r0.store r0.ptr then
    let n := r0.ptr
    let r1 := AS.node.push2S r0.store n (hp2 := 123) (p2 := 122) (s2 := 121)
      (hp := 113) (p := 112) (s := 111) h
    let r2 := AS.node.push2P r1.store n 211 212 213 221 222 223
    let r3 := AS.node.push2Hp r2.store n (s := 311) (p := 312) (hp := 313) (s2 := 321)
      (p2 := 322) (hp2 := 323)
    let st := r3.store
    some [AS.list st (AS.node.s st n) 4, AS.list st (AS.node.p st n) 4,
      AS.list st (AS.node.hp st n) 4]
  else none

#guard AS.run == some [[(121, 122, 123), (111, 112, 113)], [(221, 222, 223), (211, 212, 213)],
  [(321, 322, 323), (311, 312, 313)]]

/-! ## A declaration of the user's at the alias's name

The alias is skipped and the user's theorem keeps its statement; the law is at its canonical name
and rewrites as usual. -/

theorem AA.node.push2Head_eq : 1 + 1 = 2 := rfl

slot_schema AA where
  node where
    label : UInt32
    head : edge?
  edge where
    value : UInt32
    next : edge?

/-- info: AA.node.push2Head_eq : 1 + 1 = 2 -/
#guard_msgs in
#check @AA.node.push2Head_eq

/--
info: @AA.node.push2Head : (s : AA.Store) →
  (p : AA.NodePtr) →
    UInt32 → UInt32 → autoParam (AA.node.alive s p = true) AA.node.push2Head._auto_1 → Alloced AA.EdgePtr AA.Store
-/
#guard_msgs in
#check @AA.node.push2Head

/--
info: AA.node.push2Head.eq_push_twice : ∀ (s : AA.Store) (p : AA.NodePtr) (a1 b1 : UInt32) (h : AA.node.alive s p = true),
  AA.node.push2Head s p a1 b1 h =
    let r := AA.node.pushHead s p a1 h;
    AA.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @AA.node.push2Head.eq_push_twice

example (s : AA.Store) (p : AA.NodePtr) (h : AA.node.alive s p) :
    (AA.node.push2Head s p 11 21 h).store
      = (AA.node.pushHead (AA.node.pushHead s p 11 h).store p 21).store := by
  rw [AA.node.push2Head.eq_push_twice]

/-! ## Escaped identifiers with a dot, next to real name components -/

slot_schema Esc where
  node where
    «push2Head.eq_push_twice» : UInt32
    head : edge?
    «x.y» : edge?
  edge where
    «a.b» : UInt32
    next : edge?

/-- info: Esc.node.«push2Head.eq_push_twice» : Esc.Store → Esc.NodePtr → UInt32 -/
#guard_msgs in
#check @Esc.node.«push2Head.eq_push_twice»

/--
info: @Esc.node.pushHead : (s : Esc.Store) →
  (p : Esc.NodePtr) →
    UInt32 → autoParam (Esc.node.alive s p = true) Esc.node.pushHead._auto_1 → Alloced Esc.EdgePtr Esc.Store
-/
#guard_msgs in
#check @Esc.node.pushHead

/--
info: @Esc.node.push2Head : (s : Esc.Store) →
  (p : Esc.NodePtr) →
    UInt32 → UInt32 → autoParam (Esc.node.alive s p = true) Esc.node.push2Head._auto_1 → Alloced Esc.EdgePtr Esc.Store
-/
#guard_msgs in
#check @Esc.node.push2Head

/--
info: @Esc.node.«pushX.y» : (s : Esc.Store) →
  (p : Esc.NodePtr) →
    UInt32 → autoParam (Esc.node.alive s p = true) Esc.node.«pushX.y»._auto_1 → Alloced Esc.EdgePtr Esc.Store
-/
#guard_msgs in
#check @Esc.node.«pushX.y»

/--
info: @Esc.node.«push2X.y» : (s : Esc.Store) →
  (p : Esc.NodePtr) →
    UInt32 → UInt32 → autoParam (Esc.node.alive s p = true) Esc.node.«push2X.y»._auto_1 → Alloced Esc.EdgePtr Esc.Store
-/
#guard_msgs in
#check @Esc.node.«push2X.y»

/--
info: Esc.node.push2Head.eq_push_twice : ∀ (s : Esc.Store) (p : Esc.NodePtr) (a1 b1 : UInt32) (h : Esc.node.alive s p = true),
  Esc.node.push2Head s p a1 b1 h =
    let r := Esc.node.pushHead s p a1 h;
    Esc.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @Esc.node.push2Head.eq_push_twice

/--
info: Esc.node.«push2X.y».eq_push_twice : ∀ (s : Esc.Store) (p : Esc.NodePtr) (a1 b1 : UInt32)
  (h : Esc.node.alive s p = true),
  Esc.node.«push2X.y» s p a1 b1 h =
    let r := Esc.node.«pushX.y» s p a1 h;
    Esc.node.«pushX.y» r.store p b1 ⋯
-/
#guard_msgs in
#check @Esc.node.«push2X.y».eq_push_twice

/--
info: Esc.node.push2Head_eq : ∀ (s : Esc.Store) (p : Esc.NodePtr) (a1 b1 : UInt32) (h : Esc.node.alive s p = true),
  Esc.node.push2Head s p a1 b1 h =
    let r := Esc.node.pushHead s p a1 h;
    Esc.node.pushHead r.store p b1 ⋯
-/
#guard_msgs in
#check @Esc.node.push2Head_eq

/--
info: Esc.node.«push2X.y_eq» : ∀ (s : Esc.Store) (p : Esc.NodePtr) (a1 b1 : UInt32) (h : Esc.node.alive s p = true),
  Esc.node.«push2X.y» s p a1 b1 h =
    let r := Esc.node.«pushX.y» s p a1 h;
    Esc.node.«pushX.y» r.store p b1 ⋯
-/
#guard_msgs in
#check @Esc.node.«push2X.y_eq»

example (s : Esc.Store) (p : Esc.NodePtr) (h : Esc.node.alive s p) :
    (Esc.node.«push2X.y» s p 11 21 h).store
      = (Esc.node.«pushX.y» (Esc.node.«pushX.y» s p 11 h).store p 21).store := by
  rw [Esc.node.«push2X.y».eq_push_twice]

/-- The getter `«push2Head.eq_push_twice»` reads its field, and pushes onto `head` and `«x.y»`,
by the labels `«a.b»` and `«a.b2»`, land on their own lists. -/
def Esc.run : Option (UInt32 × List UInt32 × List UInt32) :=
  let r0 := Esc.node.new Esc.Store.empty 0xC0FFEE
  if h : Esc.node.alive r0.store r0.ptr then
    let n := r0.ptr
    let r1 := Esc.node.push2Head r0.store n («a.b2» := 21) («a.b» := 11) h
    let r2 := Esc.node.«push2X.y» r1.store n («a.b2» := 41) («a.b» := 31)
    let st := r2.store
    let list (head : Esc.EdgePtr?) : List UInt32 :=
      let e2 : Esc.EdgePtr := ⟨head.raw⟩
      let e1 : Esc.EdgePtr := ⟨(Esc.edge.next st e2).raw⟩
      [Esc.edge.«a.b» st e2, Esc.edge.«a.b» st e1]
    some (Esc.node.«push2Head.eq_push_twice» st n, list (Esc.node.head st n),
      list (Esc.node.«x.y» st n))
  else none

#guard Esc.run == some (0xC0FFEE, [21, 11], [41, 31])

/-! ## A declaration of the user's at the canonical law's name

The schema is an error, with the collision diagnostic. The operations and the rest of the schema
are declared; the user's theorem keeps its statement, and the alias, which would name the law, is
not declared. -/

theorem Occ.node.push2Head.eq_push_twice : True := trivial

/--
error: `slot_schema` cannot declare `Push2NameAdversarial.Occ.node.push2Head.eq_push_twice`, the law of the own field `head` of kind `node`: that name is already declared.

The law of `Push2NameAdversarial.Occ.node.push2Head` is always `Push2NameAdversarial.Occ.node.push2Head.eq_push_twice`; rename or remove the declaration that has that name.
-/
#guard_msgs in
slot_schema Occ where
  node where
    label : UInt32
    head : edge?
  edge where
    value : UInt32
    next : edge?

/-- info: Occ.node.push2Head.eq_push_twice : True -/
#guard_msgs in
#check @Occ.node.push2Head.eq_push_twice

/--
info: @Occ.node.push2Head : (s : Occ.Store) →
  (p : Occ.NodePtr) →
    UInt32 → UInt32 → autoParam (Occ.node.alive s p = true) Occ.node.push2Head._auto_1 → Alloced Occ.EdgePtr Occ.Store
-/
#guard_msgs in
#check @Occ.node.push2Head

/-- error: Unknown identifier `Occ.node.push2Head_eq` -/
#guard_msgs in
#check @Occ.node.push2Head_eq

/--
info: Occ.edge.alive_alloc_node : ∀ (s : Occ.Store) (p : Occ.EdgePtr) (init : (f : Occ.NodeField) → Occ.Ty f),
  Occ.edge.alive (MemPrim.OwnMap.alloc s Occ.Kind.node init).store p = Occ.edge.alive s p
-/
#guard_msgs in
#check @Occ.edge.alive_alloc_node

end Push2NameAdversarial

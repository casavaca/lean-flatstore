import FlatStore.MemPrim.Spec
import FlatStore.Schema.Class
import FlatStore.Tactic

/-!
# Ownership, written once

An owning slot map: the slot map of `Store.lean`, and one back-pointer memory per size class. A
back-pointer says which own field holds the object, or `0` when nothing holds it, and it is what
makes `free` refuse to free an object another one owns.

The operations are written once, in `Nat` arithmetic on `Mem`, and the laws of `Spec.lean` for them
are proved about these definitions.

## What a back-pointer holds

The code of the owning field: its address inside its class's field memory, times `32`, plus the
class. The class has to be in there. Without it two owners in different classes whose fields sit at
the same address inside their own tables would have the same code, and then `take` could not be
shown to leave every other owner's invariant standing — the step needs "the child's back-pointer
names this field, so no other field holds it".

`0` is no such code, which is what lets it mean *unowned* with nothing added on: slot `0` is
retired, so a live object's slot number is at least one, and a slot with an own field in it is at
least one word wide, which puts the field's address at one or more and its code at `32` or more
(`ownerCode_ne_zero`).
-/

namespace FlatStore

-- The `simp` of `own_tactic` is a `simp only`, so the core rewrites a condition is stated
-- through — `p ≠ q` to `¬ p = q`, and what a discharged `¬ False` leaves — are in the set too.
attribute [own_facts] ne_eq not_false_eq_true

-- A store asked for a capacity is the empty store, and that is how a condition about one is
-- proved: `own_facts` is declared below this file's import of `Spec.lean`, so the plain map's
-- equation joins the set here and the owning map's at its own declaration.
attribute [own_facts] MemPrim.MemMap.withCapacity_eq_empty

-- Vector fields: what a generated vector operation reads is moved across the operations the store
-- was made by with these.
attribute [own_facts] MemPrim.MemMap.vlen_vset MemPrim.MemMap.vlen_vset_field
  MemPrim.MemMap.vlen_vnew_self MemPrim.MemMap.vlen_vnew_field MemPrim.MemMap.vlen_set
  MemPrim.MemMap.alive_vset MemPrim.MemMap.alive_vnew MemPrim.MemMap.alive_allocW_self
  MemPrim.MemMap.vget_vset_self MemPrim.MemMap.vget_vnew_self MemPrim.MemMap.vget_vnew_field
  MemPrim.MemMap.vlen_vpush_self MemPrim.MemMap.vlen_vpush_field MemPrim.MemMap.alive_vpush
  MemPrim.MemMap.vget_vpush_field MemPrim.MemMap.vlen_vmove_tgt MemPrim.MemMap.alive_vmove
  List.size_toArray List.length_cons List.length_nil

namespace MemPrim
open Schema OwnSchema

variable {K : Type} [OwnSchema K]

/-- A slot map with ownership: the slot map, and one back-pointer memory per class. One memory per
class rather than one for the whole store, so that a write reaches it as a borrowed projection.
The number of memories is in the type, so reading a class's memory is an array read with no bounds
check and no panic branch. -/
structure OwnStore (K : Type) [OwnSchema K] where
  s : Store K
  pars : Vector Mem numCls

namespace OwnStore

/-- An owning slot map with no objects. -/
def empty : OwnStore K := ⟨Store.empty, Vector.replicate numCls Mem.empty⟩

instance : Inhabited (OwnStore K) := ⟨empty⟩

/-- `u` with the two memories **and** the back-pointer memory of `k`'s size class replaced by empty ones
that have room for `n` objects of kind `k` allocated already. A back-pointer is one word at the
slot's own number, so the memory takes `n + 1` words, the retired slot `0` included.

As at `Store.reserve`, this replaces rather than enlarges, and `withCapacity` below is what uses
it. -/
def reserve (u : OwnStore K) (k : K) (n : Nat) : OwnStore K :=
  ⟨u.s.reserve k n, u.pars.set (cls k).val (Mem.emptyWithCapacity (n + 1)) (cls k).isLt⟩

@[simp] theorem reserve_empty (k : K) (n : Nat) : (empty : OwnStore K).reserve k n = empty := by
  simp only [reserve, empty, Store.reserve_empty, OwnStore.mk.injEq, true_and]
  refine Vector.ext fun i hi => ?_
  simp only [Mem.emptyWithCapacity_eq_empty, Vector.getElem_set, Vector.getElem_replicate]
  split <;> rfl

/-- An owning slot map with no objects and room for the ones `caps` names, as
`Store.withCapacity`: one entry per size class, and it **is** `empty`. -/
def withCapacity (caps : List (K × Nat)) : OwnStore K :=
  caps.foldl (fun u kn => u.reserve kn.1 kn.2) empty

@[simp] theorem withCapacity_eq_empty (caps : List (K × Nat)) :
    withCapacity caps = (empty : OwnStore K) := by
  show caps.foldl _ (empty : OwnStore K) = empty
  induction caps with
  | nil => rfl
  | cons kn caps ih => rw [List.foldl_cons, reserve_empty]; exact ih

@[inline] def par (u : OwnStore K) (c : Fin numCls) : Mem := u.pars[c.val]

/-- Replace the back-pointer memory of class `c`. The memory is swapped out of the vector before
`g` runs, so it is not shared and the write is in place. -/
@[inline] def modifyPar (u : OwnStore K) (c : Fin numCls) (g : Mem → Mem) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match pars.swapAt c.val Mem.empty c.isLt with
    | (m, pars) => ⟨s, pars.set c.val (g m) c.isLt⟩

/-! ## Reading -/

/-- The address of the own field `o` of `x` inside its class's field memory. -/
@[inline] def oaddr {k : K} (x : Ptr k) (o : Own k) : Nat :=
  slotBase (slotWidth k) x.raw + oindex o

/-- What a back-pointer holds for the own field `o` of `x`: the field's address and its class. -/
@[inline] def ownerCode {k : K} (x : Ptr k) (o : Own k) : Nat := oaddr x o * 32 + (cls k).val

/-- `ownerCode` with the address guarded once, which is what `put` writes.

The address of an own field is a shift, a multiplication and an addition, and `ownerCode` is two
operations more. In the `Nat` they are operations on boxed values, one call and one `dec` each; for
a pointer that is a machine word — every pointer a memory can hand out — the address is three
register operations instead, and only the code itself stays a `Nat`. `ownerCodeG_eq` is the bridge,
and `put_eq` is where it is spent, so no law below is stated about either path. -/
@[inline] def ownerCodeG {k : K} (x : Ptr k) (o : Own k) : Nat :=
  let u := x.raw.toUSize
  if _h : u.toNat = x.raw then
    (baseOfU (slotWidth k) u + (oindex o).toUSize).toNat * 32 + (cls k).val
  else ownerCode x o

theorem ownerCodeG_eq {k : K} (x : Ptr k) (o : Own k) : ownerCodeG x o = ownerCode x o := by
  simp only [ownerCodeG, ownerCode, oaddr]
  split
  · rw [baseOfU_add_toNat (slotWidth_lt k) (oindex_lt' o) ‹_›]
  · rfl

/-- Read the own word of the field `o` of the slot of the raw pointer `r`, guarding the address
once. The read side of `writeOwnG`, for `writeOwnG`'s reason. -/
@[inline] def readOwnG (m : @& Mem) (r : Nat) {k : K} (o : Own k) : Nat :=
  let u := r.toUSize
  if _h : u.toNat = r then m.readAt (baseOfU (slotWidth k) u + (oindex o).toUSize)
  else m.read (slotBase (slotWidth k) r + oindex o)

theorem readOwnG_eq (m : Mem) (r : Nat) {k : K} (o : Own k) :
    readOwnG m r o = m.read (slotBase (slotWidth k) r + oindex o) := by
  simp only [readOwnG]
  split
  · rw [Mem.readAt_eq, baseOfU_add_toNat (slotWidth_lt k) (oindex_lt' o) ‹_›]
  · rfl

/-- The word in the own field `o` of `x`: the raw pointer of what it holds, `0` when empty. -/
@[inline] def ownW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) : Nat :=
  readOwnG (u.s.fmem (cls k)) x.raw o

/-- An own field of a slot after `0` is not at address `0`, where `next` is. -/
theorem oaddr_ne_zero {k : K} {x : Ptr k} (hx : slotOf x.raw ≠ 0) (o : Own k) : oaddr x o ≠ 0 :=
  field_addr_ne_zero (k := k) hx (oindex_lt o)

/-- `ownW` is the read at the own field's address in the class's field memory; the guard above is
not in any law. -/
theorem ownW_eq (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) :
    u.ownW x o = (u.s.fmem (cls k)).read (oaddr x o) := by
  unfold ownW oaddr
  rw [readOwnG_eq]

/-- The back-pointer of `p`. -/
@[inline] def parW (u : OwnStore K) {k : K} (p : Ptr k) : Nat :=
  let v := p.raw.toUSize
  if v.toNat = p.raw then (u.par (cls k)).readAt (slotOfU v)
  else (u.par (cls k)).read (slotOf p.raw)

theorem parW_eq (u : OwnStore K) {k : K} (p : Ptr k) :
    u.parW p = (u.par (cls k)).read (slotOf p.raw) := by
  simp only [parW]
  split
  · rename_i h; rw [Mem.readAt_eq, slotOfU_toNat h]
  · rfl

/-- Whether some own field holds `p`. `free` does nothing to an owned object. -/
@[inline] def owned (u : OwnStore K) {k : K} (p : Ptr k) : Bool := u.parW p != 0

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) : Ptr? (target o) :=
  if u.s.alive x then ⟨u.ownW x o⟩ else .nil

/-- `child` for a pointer known to be alive: it does not test liveness. -/
@[inline] def childA (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (_h : u.s.alive x) :
    Ptr? (target o) := ⟨u.ownW x o⟩

/-! ## Writing an own word

An own field is a word of its object's slot, written the way a data field's word is.
-/

/-- Write the own word of the field `o` of the slot of the raw pointer `r`, guarding the address
once.

This is `writeFieldG`'s shape, and it is here for `writeFieldG`'s reason. A pointer that is a
machine word has the slot's address, the word's address and the bounds compare inside the write all
in registers; one that is not — at or above `2 ^ 64`, which no memory can hand out — takes the
`Nat` path, where each of those is a `Nat` operation on a boxed value. `writeOwnG_eq` is the
bridge, so no law below is stated about either path. -/
@[inline] def writeOwnG (m : Mem) (r : Nat) {k : K} (o : Own k) (v : Nat) : Mem :=
  let u := r.toUSize
  if _h : u.toNat = r then m.writeAt (baseOfU (slotWidth k) u + (oindex o).toUSize) v
  else m.write (slotBase (slotWidth k) r + oindex o) v

theorem writeOwnG_eq (m : Mem) (r : Nat) {k : K} (o : Own k) (v : Nat) :
    writeOwnG m r o v = m.write (slotBase (slotWidth k) r + oindex o) v := by
  simp only [writeOwnG]
  split
  · rw [Mem.writeAt_eq, baseOfU_add_toNat (slotWidth_lt k) (oindex_lt' o) ‹_›]
  · rfl

/-- Write `v` into the own field `o` of `x`. -/
@[inline] def setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    ⟨s.modifyFld (cls k) fun fld => writeOwnG fld x.raw o v, pars⟩

/-- Empty the own fields `os` of the slot that starts at `base`.

The list is in the `@[specialize]`, so a call whose list is a ground term — `owns k` for a kind
that is a constructor, which is every call a schema makes — is specialized on it and the walk is
unrolled: one specialization per step, each one its own write, and no list left at run time. It
buys 16 instructions per allocation (measured on `b-own-gen-0e` at n = 10⁶, 632.5·10⁶ against
616.5·10⁶, one allocation per node). The operations a generated schema uses take the straight line
of `ClearsOwns` below instead and do not come here at all; this is the path of `alloc`, of `free`
and of a store whose kind is not a constructor where it is allocated. -/
@[specialize os] def clearOwnsAt (m : Mem) (base : Nat) {k : K} (os : List (Own k)) : Mem :=
  match os with
  | [] => m
  | o :: os => clearOwnsAt (m.write (base + oindex o) 0) base os

/-- Empty every own field of the object `x`. -/
@[inline] def clearOwns (u : OwnStore K) {k : K} (x : Ptr k) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    ⟨s.modifyFld (cls k) fun fld => clearOwnsAt fld (slotBase (slotWidth k) x.raw) (owns k),
      pars⟩

/-- Write the back-pointer of the slot of the raw pointer `r`, guarding the address once:
`writeOwnG`'s shape on the back-pointer memory, where the address is the slot number alone.
`writeParG_eq` is the bridge. -/
@[inline] def writeParG (m : Mem) (r v : Nat) : Mem :=
  let u := r.toUSize
  if _h : u.toNat = r then m.writeAt (slotOfU u) v else m.write (slotOf r) v

theorem writeParG_eq (m : Mem) (r v : Nat) : writeParG m r v = m.write (slotOf r) v := by
  simp only [writeParG]
  split
  · rw [Mem.writeAt_eq, slotOfU_toNat ‹_›]
  · rfl

/-- Set the back-pointer of the object whose raw pointer is `w`, of kind `k'`. -/
@[inline] def setPar (u : OwnStore K) (k' : K) (w v : Nat) : OwnStore K :=
  u.modifyPar (cls k') fun m => writeParG m w v

/-! ## The operations -/

/-- A new object whose field words `wr` writes, with empty own fields and no owner.

The own fields are emptied by the same run of writes that writes the data fields, while the
memories are out of the array for the allocation, and the back-pointer memory is not touched: the
back-pointer of a slot that is not in use is `0` already, which is `OWf.dead`. `alloc` below takes
the field memory out a second time to empty the own fields and writes the `0`, and `allocW_eq` says the
two leave the same store when the invariant holds. -/
@[inline] def allocW (u : OwnStore K) (k : K) (wr : Mem → Nat → Mem) : Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.allocW k fun m base => clearOwnsAt (wr m base) base (owns k) with
    | (p, s') => (p, ⟨s', pars⟩)

/-- What it takes for `cl` to empty a kind's own fields: it is `clearOwnsAt` over `owns k`.

`clearOwnsAt` walks `owns k` at run time, and each step adds the field's index to the slot's
address as a `Nat`, because the field it holds is a list element and not a constructor. A straight
line of writes — one per own field, at a literal offset — satisfies this, the way a straight line
of `writeField`s satisfies `WritesFields`, and the operations below take one: `allocCW_eq` and
`allocLinkCW_eq` say they allocate what the operations above them allocate. That is what
`slot_schema` generates and hands to every `new`. -/
def ClearsOwns {K : Type} [OwnSchema K] (k : K) (cl : Mem → Nat → Mem) : Prop :=
  ∀ (m : Mem) (base : Nat), cl m base = clearOwnsAt m base (owns k)

/-- A run of writes that writes what `clearOwnsAt` writes empties a new object's own fields. -/
theorem clearsOwns_of {K : Type} [OwnSchema K] (k : K) (cl : Mem → Nat → Mem)
    (h : ∀ (m : Mem) (base : Nat), cl m base = clearOwnsAt m base (owns k)) :
    ClearsOwns k cl := h

/-- `allocW` with the emptying of the own fields written out: `cl` does what the run over `owns k`
does, so the whole allocation is one straight line of writes. `allocCW_eq` is the bridge, and no
law below is stated about this form. -/
@[inline] def allocCW (u : OwnStore K) (k : K) (wr cl : Mem → Nat → Mem) :
    Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.allocW k fun m base => cl (wr m base) base with
    | (p, s') => (p, ⟨s', pars⟩)

theorem allocCW_eq (u : OwnStore K) (k : K) (wr cl : Mem → Nat → Mem) (hc : ClearsOwns k cl) :
    u.allocCW k wr cl = u.allocW k wr := by
  simp only [allocCW, allocW, hc _ _]

/-- A new object with the given data fields, empty own fields and no owner. This is the definition
the laws are proved about: allocate, then empty the own fields, then clear the back-pointer. -/
@[inline] def alloc (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.alloc k init with
    | (p, s') => (p, (OwnStore.clearOwns ⟨s', pars⟩ p).setPar k p.raw 0)

/-- Put `c` in the own field `o` of `n`: the own word holds `c`, and `c`'s back-pointer names the
field. It writes without testing anything; `owf_put` is what asks for the four conditions under
which the write keeps the invariant. -/
@[inline] def put (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnStore K :=
  (u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCodeG n o)

/-- Whether `put n o c` keeps the invariant: `n` and `c` alive, `c` unowned, the field empty. -/
@[inline] def putOk (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    Bool :=
  u.s.alive n && u.s.alive c && u.parW c == 0 && u.ownW n o == 0

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. The liveness
of `n` is not tested — `owf_take` asks for it — and the own word is, because an empty field has
nothing to hand back and no back-pointer to clear. -/
@[inline] def take (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) :
    Ptr? (target o) × OwnStore K :=
  let w := u.ownW n o
  if w == 0 then (.nil, u)
  else (⟨w⟩, (u.setOwnW n o 0).setPar (target o) w 0)

/-- A new object whose data words `wr` writes and whose own field `o` holds `v`: the own fields
are emptied and `o` filled by the same run of writes that writes the data fields, while the
memories are out of the array for the allocation. `allocLinkW_eq` says this is `allocW` and a write to the
field afterwards, and `allocLinkW_zero` says that linking nothing is `allocW` itself.

Linking nothing is a case, and it is a case in the code and not only in a theorem: the clearing
left the field `0` already, so the write is skipped rather than written. It buys 15.0·10⁶
instructions on `b-own-gen-1e` at n = 10⁶, where every push links nothing, against 12 per push on
the pushes that do link, which are a compare each. -/
@[inline] def allocLinkW (u : OwnStore K) (k : K) (o : Own k) (v : Nat) (wr : Mem → Nat → Mem) :
    Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.allocW k fun m base =>
        let m := clearOwnsAt (wr m base) base (owns k)
        if v == 0 then m else m.write (base + oindex o) v with
    | (p, s') => (p, ⟨s', pars⟩)

/-- `allocLinkW` with the emptying of the own fields written out, as `allocCW` is to `allocW`.
`allocLinkCW_eq` is the bridge, and no law below is stated about this form. -/
@[inline] def allocLinkCW (u : OwnStore K) (k : K) (o : Own k) (v : Nat)
    (wr cl : Mem → Nat → Mem) : Ptr k × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.allocW k fun m base =>
        let m := cl (wr m base) base
        if v == 0 then m else m.write (base + oindex o) v with
    | (p, s') => (p, ⟨s', pars⟩)

theorem allocLinkCW_eq (u : OwnStore K) (k : K) (o : Own k) (v : Nat)
    (wr cl : Mem → Nat → Mem) (hc : ClearsOwns k cl) :
    u.allocLinkCW k o v wr cl = u.allocLinkW k o v wr := by
  simp only [allocLinkCW, allocLinkW, hc _ _]

/-- Push a new object onto the head of the own list that the field `o` of `n` starts: the object
`wr` writes takes the old head over in its own field `o'`, and `o` of `n` takes the new object.

One pass: the old head is read once; the field of `n` is written once, where the three steps empty
it and then fill it; the old head's back-pointer is written once, where they clear it and then set
it; and the link is written inside the allocation's own run of writes, where they take the field
memory out a second time for it. `pushOwnW_eq` is what says it is those three steps.

One thing here is written for the compiler and the reader can read past it. It is about the one
cell a loop has to spend: `ResetReuse` hands a record the cell of a record of the same shape that
dies just before it, and it pairs the two by looking forward from the death for a constructor —
one that is still inside the branch it is looking in. The counts below were taken when a memory
was an `Array Nat`.

The old head's back-pointer is written by one unconditional pass over the class's memory, with the
case an empty field is **inside** the memory: `modifyPar_ite_setPar` is that step, and its comment
is why the case is not around the store. The `put` stays above it. 1484.0·10⁶ instructions with the
case around the store, 1442.5·10⁶ here, and the pass costs a swap of the vector on the pushes that
write nothing.

A third shape is cheaper to count and dearer to run, which is why the `put` is not below the case:
with the old head's back-pointer in a case below the `put`, `b-own-gen-1e` is 1412.5·10⁶
instructions, the fewest of the three, and `own-gen`'s `build` is 247.0 ms against 187.6 here,
because the loop body of two pushes per node drops from 2.72 to 2.16 instructions per cycle. -/
@[inline] def pushOwnW (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (wr : Mem → Nat → Mem) : Ptr (target o) × OwnStore K :=
  let w := u.ownW n o
  match u.allocLinkW (target o) o' w wr with
  | (p, u1) =>
    let u2 := u1.put n o p
    (p, u2.modifyPar (cls (target o')) fun m =>
      if w == 0 then m else writeParG m w (ownerCodeG p o'))

/-- `pushOwnW` with the emptying of the own fields written out, as `allocCW` is to `allocW`: the
same shape, so the back-pointer is one pass here too. `pushOwnCW_eq` is
the bridge, and no law below is stated about this form. -/
@[inline] def pushOwnCW (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (wr cl : Mem → Nat → Mem) : Ptr (target o) × OwnStore K :=
  let w := u.ownW n o
  match u.allocLinkCW (target o) o' w wr cl with
  | (p, u1) =>
    let u2 := u1.put n o p
    (p, u2.modifyPar (cls (target o')) fun m =>
      if w == 0 then m else writeParG m w (ownerCodeG p o'))

theorem pushOwnCW_eq (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (wr cl : Mem → Nat → Mem) (hc : ClearsOwns (target o) cl) :
    u.pushOwnCW n o o' wr cl = u.pushOwnW n o o' wr := by
  simp only [pushOwnCW, pushOwnW, allocLinkCW_eq _ _ _ _ _ _ hc]

/-- The handle a push hands out is the one an allocation would. -/
theorem fst_pushOwnW (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (wr : Mem → Nat → Mem) : (u.pushOwnW n o o' wr).1 = (u.allocW (target o) wr).1 := by
  obtain ⟨s, pars⟩ := u
  have key : ∀ (f g : Mem → Nat → Mem),
      (s.allocW (target o) f).1 = (s.allocW (target o) g).1 := fun f g =>
    MemPrim.fst_allocW_congr (K := K) s (target o) f g
  simp only [pushOwnW, allocLinkW, allocW]
  exact key _ _

/-- Clear the back-pointers of what the own fields `os` of `x` hold. -/
@[specialize] def clearPars (u : OwnStore K) {k : K} (x : Ptr k) : List (Own k) → OwnStore K
  | [] => u
  | o :: os =>
    let w := u.ownW x o
    clearPars (if w == 0 then u else u.setPar (target o) w 0) x os

/-- Free the slot of `p`, leaving the back-pointers alone. -/
@[inline] def freeSlot (u : OwnStore K) {k : K} (p : Ptr k) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.free p, pars⟩

/-- Free `p`: what its own fields held stays alive and loses its owner. A dead pointer is left
alone, which is what makes a double free do nothing; that `p` has no owner is not tested —
`owf_free` asks for it. -/
@[inline] def free (u : OwnStore K) {k : K} (p : Ptr k) : OwnStore K :=
  if u.s.alive p then (clearPars u p (owns k)).freeSlot p else u

/-! The slot map's own operations, on the owning store. -/

@[inline] def alive (u : OwnStore K) {k : K} (p : Ptr k) : Bool := u.s.alive p

@[inline] def get (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.s.get p f

@[inline] def getA (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) : Ty f :=
  u.s.getA p f h

/-- Test whether `p` is alive and, if it is, read its data field `f`: `live` is given the proof and
the value, `dead` runs otherwise. It is `alive` and then `getA`, which `visit_eq` says, with the
address worked out once. -/
@[inline] def visit {β : Type} (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k)
    (live : u.alive p → Ty f → β) (dead : Unit → β) : β :=
  u.s.visit p f live dead

/-- Two data fields of one object, read with one liveness check. -/
@[inline] def get2 (u : OwnStore K) {k : K} (p : Ptr k) (f g : Field k) : Ty f × Ty g :=
  u.s.get2 p f g

/-- Each of the three writes below takes the slot map out of the record first, so that the write
is in place rather than through a shared projection. -/
@[inline] def set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.set p f v, pars⟩

/-- `set` for a pointer known to be alive: it does not check liveness at run time. -/
@[inline] def setA (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.setA p f v h, pars⟩

/-- Change one data field: the read and the write back share one liveness check. -/
@[inline] def modify (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.modify p f g, pars⟩

/-! ## What an owning store keeps true -/

/-- Every own field of a live object is empty, or holds a live object of the field's target kind
whose back-pointer names the field. -/
structure OWf (u : OwnStore K) : Prop where
  store : Wf u.s
  own : ∀ {k : K} (x : Ptr k) (o : Own k), u.s.alive x = true →
    u.ownW x o = 0 ∨
      (u.s.alive (⟨u.ownW x o⟩ : Ptr (target o)) = true ∧
        u.parW (⟨u.ownW x o⟩ : Ptr (target o)) = ownerCode x o)
  /-- The back-pointer of a slot that is not in use is `0`: a slot never used, and one that was
  freed, which `free` asks to have no owner. This is what lets an allocation leave the
  back-pointer memory alone. -/
  dead : ∀ (c : Fin numCls) (s : Nat),
    hdrAlive ((u.s.tab c).hdr.read s) = false → (u.par c).read s = 0

/-! ### One code, one field

The argument every frame step rests on: two live objects whose own fields have the same code are
the same object, and the fields are the same field.
-/

theorem cls_of_ownerCode {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k} {o' : Own k'}
    (h : ownerCode x o = ownerCode y o') : cls k = cls k' ∧ oaddr x o = oaddr y o' := by
  have h1 : (cls k).val < 32 := (cls k).isLt
  have h2 : (cls k').val < 32 := (cls k').isLt
  unfold ownerCode at h
  exact ⟨Fin.ext (by omega), by omega⟩

/-- The code of an own field of a live object is never `0`, which is what lets a back-pointer of
`0` mean unowned with no offset: slot `0` is retired, so a live object's slot is at least one, and
a slot that has an own field is at least one word wide. -/
theorem ownerCode_ne_zero {st : Store K} (_hw : Wf st) {k : K} {x : Ptr k} (o : Own k)
    (hx : st.alive x = true) : ownerCode x o ≠ 0 := by
  have hslot : 1 ≤ slotOf x.raw := Nat.pos_of_ne_zero (Store.slot_ne_zero_of_alive hx)
  have hwid : 1 ≤ slotWidth k := by have := oindex_lt o; omega
  have hprod := Nat.mul_pos hslot hwid
  unfold ownerCode oaddr slotBase
  omega

theorem owner_unique {u : OwnStore K} {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k}
    {o' : Own k'} (hx : u.s.alive x = true) (hy : u.s.alive y = true)
    (h : ownerCode x o = ownerCode y o') :
    kindIdx k = kindIdx k' ∧ x.raw = y.raw ∧ oindex o = oindex o' := by
  obtain ⟨hc, ha⟩ := cls_of_ownerCode h
  have ho := oindex_lt o
  have ho' := oindex_lt o'
  unfold oaddr at ha
  -- One class, one window: the slots and the field indices meet.
  obtain ⟨hs, hb1, hb2⟩ :=
    slot_eq_of_window (x := x) (p := y) (j := oindex o) (b := oindex o') (n := 1) hc
      ho (by omega) (by unfold off; omega)
      (by unfold off; omega)
  obtain ⟨hk, hraw⟩ :=
    eq_of_alive_same_slot (p := x) (q := y) hc.symm hx hy hs.symm
  exact ⟨hk, hraw, by omega⟩

/-- Two own fields of live objects are the same field when their codes agree. -/
theorem own_eq_of_code {u : OwnStore K} {k : K} {x y : Ptr k} {o o' : Own k}
    (hx : u.s.alive x = true) (hy : u.s.alive y = true) (h : ownerCode x o = ownerCode y o') :
    x.raw = y.raw ∧ o = o' := by
  obtain ⟨-, hraw, hidx⟩ := owner_unique hx hy h
  exact ⟨hraw, oindex_inj hidx⟩

/-! ### What each write touches

`setOwnW` writes one word of one class's field memory and nothing else; `setPar` writes one word
of one class's back-pointer memory and nothing else. Everything below is a frame step on one of
the two.
-/

theorem fmem_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).s.fmem (cls k) = (u.s.fmem (cls k)).write (oaddr x o) v := by
  obtain ⟨s, pars⟩ := u
  show (s.modifyFld (cls k) _).fmem (cls k) = _
  rw [fmem_modifyFld_self]
  exact writeOwnG_eq _ _ o v

theorem fmem_setOwnW_other (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat)
    (c : Fin numCls) (hc : c ≠ cls k) : (u.setOwnW x o v).s.fmem c = u.s.fmem c := by
  obtain ⟨s, pars⟩ := u
  exact fmem_modifyFld_other s (cls k) c (fun e => hc e.symm) _

theorem tab_setOwnW_other (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat)
    (c : Fin numCls) (hc : c ≠ cls k) : (u.setOwnW x o v).s.tab c = u.s.tab c := by
  obtain ⟨s, pars⟩ := u
  exact tab_modifyFld_other s (cls k) c (fun e => hc e.symm) _

theorem hdr_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat)
    (c : Fin numCls) :
    ((u.setOwnW x o v).s.tab c).hdr = (u.s.tab c).hdr := by
  obtain ⟨s, pars⟩ := u
  exact hdr_modifyFld s (cls k) c _

@[simp] theorem pars_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).pars = u.pars := by cases u; rfl

@[simp] theorem s_setPar (u : OwnStore K) (k' : K) (w v : Nat) : (u.setPar k' w v).s = u.s := by
  cases u; rfl

/-- Swapping the memory out and putting the changed one back is a single `set`: the first write is
the one `swapAt` does, and the second overwrites it. -/
theorem modifyPar_eq (u : OwnStore K) (c : Fin numCls) (g : Mem → Mem) :
    u.modifyPar c g = ⟨u.s, u.pars.set c.val (g u.pars[c.val]) c.isLt⟩ := by
  cases u with
  | mk s pars => simp [modifyPar, swapAt_eq, Vector.set_set]

theorem par_setPar_self (u : OwnStore K) (k' : K) (w v : Nat) :
    (u.setPar k' w v).par (cls k') = (u.par (cls k')).write (slotOf w) v := by
  unfold setPar
  simp only [writeParG_eq]
  rw [modifyPar_eq]
  exact Vector.getElem_set_self (cls k').isLt

theorem par_setPar_other (u : OwnStore K) (k' : K) (w v : Nat) (c : Fin numCls)
    (hc : c ≠ cls k') : (u.setPar k' w v).par c = u.par c := by
  unfold setPar
  simp only [writeParG_eq]
  rw [modifyPar_eq]
  exact Vector.getElem_set_ne (cls k').isLt c.isLt (fun e => hc (Fin.ext e.symm))

/-- Changing a back-pointer memory to itself changes nothing: the slot of the vector is set to what
it already holds. -/
theorem modifyPar_id (u : OwnStore K) (c : Fin numCls) : (u.modifyPar c fun m => m) = u := by
  rw [modifyPar_eq]
  cases u with
  | mk s pars => simp

/-- One pass over a class's back-pointer memory that writes it only when there is something to
write is the store itself when there is not, and `setPar` when there is.

This is the shape `pushOwnW` takes the old head's back-pointer in: a single unconditional pass,
with the case inside the memory rather than around the store. Around the store, each branch builds
a record of its own, `ResetReuse` finds one of the two first and reuses the cell of the store the
push was handed in that one alone, and the other branch allocates. -/
theorem modifyPar_ite_setPar (u : OwnStore K) (k' : K) (b : Bool) (w v : Nat) :
    (u.modifyPar (cls k') fun m => if b then m else writeParG m w v)
      = if b then u else u.setPar k' w v := by
  cases b with
  | true => simpa using modifyPar_id u (cls k')
  | false => rfl

/-! ### Reading after a write -/

theorem alive_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (q : Ptr k') :
    (u.setOwnW x o v).s.alive q = u.s.alive q := by
  simp only [Store.alive_def, aliveRaw_eq]
  rw [hdr_setOwnW u x o v (cls k')]

@[simp] theorem alive_setPar (u : OwnStore K) {k' : K} (k'' : K) (w v : Nat) (q : Ptr k') :
    (u.setPar k'' w v).s.alive q = u.s.alive q := by rw [s_setPar]

@[simp] theorem ownW_setPar (u : OwnStore K) {k : K} (k'' : K) (w v : Nat) (x : Ptr k)
    (o : Own k) : (u.setPar k'' w v).ownW x o = u.ownW x o := by
  simp only [ownW_eq]
  rw [s_setPar]

@[simp] theorem parW_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (q : Ptr k') : (u.setOwnW x o v).parW q = u.parW q := by
  simp only [parW_eq]; unfold par
  rw [pars_setOwnW]

theorem ownW_setOwnW_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).ownW x o = v := by
  simp only [ownW_eq]
  rw [fmem_setOwnW u x o v, Mem.read_write_self]

theorem ownW_setOwnW_other (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat)
    (y : Ptr k') (o' : Own k')
    (hne : cls k' ≠ cls k ∨ oaddr y o' ≠ oaddr x o) :
    (u.setOwnW x o v).ownW y o' = u.ownW y o' := by
  simp only [ownW_eq]
  by_cases hc : cls k' = cls k
  · rw [hc, fmem_setOwnW u x o v, Mem.read_write_of_ne _ _ (hne.resolve_left (· hc))]
  · rw [fmem_setOwnW_other u x o v (cls k') hc]

theorem parW_setPar_self (u : OwnStore K) (k' : K) (q : Ptr k') (v : Nat) :
    (u.setPar k' q.raw v).parW q = v := by
  simp only [parW_eq]
  rw [par_setPar_self u k' q.raw v, Mem.read_write_self]

theorem parW_setPar_other (u : OwnStore K) (k' k'' : K) (w v : Nat) (q : Ptr k'')
    (hne : cls k'' ≠ cls k' ∨ slotOf q.raw ≠ slotOf w) :
    (u.setPar k' w v).parW q = u.parW q := by
  simp only [parW_eq]
  by_cases hc : cls k'' = cls k'
  · rw [hc, par_setPar_self u k' w v, Mem.read_write_of_ne _ _ (hne.resolve_left (· hc))]
  · rw [par_setPar_other u k' w v (cls k'') hc]

/-! ### Writes against writes

A run of writes to a store can be sorted and collapsed, because each write is one word of one
memory: two writes to one word leave the second, two writes to different words commute, and an own
word and a back-pointer are in two different fields of the record, so those two never meet at all.
What it buys is `pushOwnW_eq`: an operation that writes each word once is the composition of
operations that write three of them twice.
-/

/-- Writing an own field twice is writing it once, with the second word. -/
theorem setOwnW_setOwnW_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (a b : Nat) :
    (u.setOwnW x o a).setOwnW x o b = u.setOwnW x o b := by
  obtain ⟨s, pars⟩ := u
  show (⟨(s.modifyFld (cls k) _).modifyFld (cls k) _, pars⟩ : OwnStore K) = ⟨_, _⟩
  rw [modifyFld_modifyFld_self]
  exact congrArg (fun g => (⟨s.modifyFld (cls k) g, pars⟩ : OwnStore K))
    (funext fun m => by simp only [writeOwnG_eq, Mem.write_write_self])

/-- An own word and a back-pointer are different fields of the record, so the two writes commute
whatever they are. -/
theorem setOwnW_setPar_comm (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (a : Nat)
    (k' : K) (w v : Nat) :
    (u.setPar k' w v).setOwnW x o a = (u.setOwnW x o a).setPar k' w v := by
  cases u with
  | mk s pars => rfl

/-- Writing a back-pointer twice is writing it once, with the second word. -/
theorem setPar_setPar_self (u : OwnStore K) (k' : K) (w a b : Nat) :
    (u.setPar k' w a).setPar k' w b = u.setPar k' w b := by
  simp only [setPar, modifyPar_eq, writeParG_eq, Vector.getElem_set_self, Vector.set_set,
    Mem.write_write_self]

/-- Writes to two back-pointers of one class that are not the same slot commute. -/
theorem setPar_setPar_comm (u : OwnStore K) (k' : K) (w a w' b : Nat)
    (hne : slotOf w' ≠ slotOf w) :
    (u.setPar k' w a).setPar k' w' b = (u.setPar k' w' b).setPar k' w a := by
  simp only [setPar, modifyPar_eq, writeParG_eq, Vector.getElem_set_self, Vector.set_set]
  rw [Mem.write_comm _ (Ne.symm hne)]

/-- Writes to two own fields that are not the same word commute. -/
theorem setOwnW_setOwnW_comm (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (a : Nat)
    (y : Ptr k') (o' : Own k') (b : Nat)
    (hne : cls k' ≠ cls k ∨ oaddr y o' ≠ oaddr x o) :
    (u.setOwnW x o a).setOwnW y o' b = (u.setOwnW y o' b).setOwnW x o a := by
  obtain ⟨s, pars⟩ := u
  show (⟨(s.modifyFld (cls k) _).modifyFld (cls k') _, pars⟩ : OwnStore K) = ⟨_, _⟩
  by_cases hc : cls k' = cls k
  · have ha : oaddr y o' ≠ oaddr x o := hne.resolve_left (· hc)
    rw [hc, modifyFld_modifyFld_self, modifyFld_modifyFld_self]
    exact congrArg (fun g => (⟨s.modifyFld (cls k) g, pars⟩ : OwnStore K))
      (funext fun m => by
        simp only [writeOwnG_eq]
        rw [Mem.write_comm _ (fun e => ha (by unfold oaddr; omega))])
  · exact congrArg (fun t => (⟨t, pars⟩ : OwnStore K))
      (modifyFld_modifyFld_comm s (cls k) (cls k') (fun e => hc e.symm) _ _)

/-! ### A data write touches no own word and no back-pointer -/

@[simp] theorem s_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).s = u.s.set p f v := by cases u; rfl

@[simp] theorem pars_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).pars = u.pars := by cases u; rfl

@[simp] theorem parW_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).parW q = u.parW q := by
  simp only [parW_eq]; unfold par
  rw [pars_set]

theorem ownW_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (x : Ptr k')
    (o : Own k') (hx : u.s.alive x = true) :
    (u.set p f v).ownW x o = u.ownW x o := by
  simp only [ownW_eq, s_set]
  by_cases hp : u.s.alive p = true
  case neg =>
    -- A write through a dead pointer changes nothing.
    rw [Store.set_eq, ite_eq_right hp]
  case pos =>
  have h0 := oaddr_ne_zero (Store.slot_ne_zero_of_alive hx) o
  rw [← read_fld_tab _ _ h0, ← read_fld_tab _ _ h0]
  refine read_fld_set u.s p f v (cls k') (oaddr x o) ?_
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  case pos =>
  refine Or.inr fun ⟨h1, h2⟩ => ?_
  -- One class: either another slot, whose words are other words, or the same slot, where a data
  -- field's words are never an own field's word.
  obtain ⟨hs, hb1, hb2⟩ :=
    slot_eq_of_window (x := x) (p := p) (j := oindex o) (b := index f) hc (oindex_lt o)
      (index_fit (K := K) f) h1 h2
  -- One slot and both live: one object of one kind, where `oindex_ne` forbids the meeting.
  obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := p) (q := x) hc hp hx hs
  obtain rfl : k = k' := kindIdx_inj hk
  exact oindex_ne (K := K) f o (oindex o - index f) (by omega) (by omega)

/-! ### The invariant is kept

Each step is the same shape: the write lands on one word, and every own field other than the one
written is framed by `owner_unique`.
-/

/-- The third part of the invariant, by itself: the back-pointer of a slot not in use is `0`. -/
def DeadPar (u : OwnStore K) : Prop :=
  ∀ (c : Fin numCls) (s : Nat),
    hdrAlive ((u.s.tab c).hdr.read s) = false → (u.par c).read s = 0

theorem deadPar_empty : DeadPar (empty : OwnStore K) := by
  intro c s _
  show ((Vector.replicate numCls Mem.empty)[c.val]).read s = 0
  simp

/-- A step that touches no header and no back-pointer keeps it. -/
theorem deadPar_of_eq {u u' : OwnStore K} (h : DeadPar u)
    (hh : ∀ c, (u'.s.tab c).hdr = (u.s.tab c).hdr) (hp : u'.pars = u.pars) : DeadPar u' := by
  intro c s hd
  simpa only [par, hp] using h c s (by rwa [hh c] at hd)

/-- Clearing a back-pointer keeps it, whatever the slot. -/
theorem deadPar_setPar_zero {u : OwnStore K} (h : DeadPar u) (k' : K) (w : Nat) :
    DeadPar (u.setPar k' w 0) := by
  intro c s hd
  rw [s_setPar] at hd
  by_cases hc : c = cls k'
  · subst hc
    rw [par_setPar_self, Mem.read_write]
    split <;> first | rfl | exact h _ s hd
  · rw [par_setPar_other u k' w 0 c hc]
    exact h c s hd

/-- Setting the back-pointer of a slot in use keeps it. -/
theorem deadPar_setPar_alive {u : OwnStore K} (h : DeadPar u) (k' : K) (w v : Nat)
    (ha : hdrAlive ((u.s.tab (cls k')).hdr.read (slotOf w)) = true) :
    DeadPar (u.setPar k' w v) := by
  intro c s hd
  rw [s_setPar] at hd
  by_cases hc : c = cls k'
  · subst hc
    rw [par_setPar_self]
    by_cases hs : s = slotOf w
    · subst hs
      rw [ha] at hd
      exact absurd hd (by simp)
    · rw [Mem.read_write_of_ne _ _ hs]
      exact h _ s hd
  · rw [par_setPar_other u k' w v c hc]
    exact h c s hd

theorem deadPar_set {u : OwnStore K} (h : DeadPar u) {k : K} (p : Ptr k) (f : Field k)
    (v : Ty f) : DeadPar (u.set p f v) :=
  deadPar_of_eq h (fun c => by rw [s_set]; exact hdr_set u.s p f v c) (pars_set u p f v)

theorem deadPar_setOwnW {u : OwnStore K} (h : DeadPar u) {k : K} (x : Ptr k) (o : Own k)
    (v : Nat) : DeadPar (u.setOwnW x o v) :=
  deadPar_of_eq h (hdr_setOwnW u x o v) (pars_setOwnW u x o v)

theorem owf_empty : OWf (empty : OwnStore K) := by
  refine ⟨wf_empty, fun x o hx => ?_, deadPar_empty⟩
  rw [show (empty : OwnStore K).s = Store.empty from rfl, alive_empty x] at hx
  exact absurd hx (by simp)

theorem owf_set {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    OWf (u.set p f v) := by
  refine ⟨by rw [s_set]; exact wf_set hw.store p f v, fun x o hx => ?_,
    deadPar_set hw.dead p f v⟩
  rw [s_set, alive_set _ p f v _] at hx
  rw [ownW_set u p f v x o hx, parW_set, s_set, alive_set _ p f v _]
  exact hw.own x o hx

/-- A write through a dead pointer changes nothing: the data write is the slot map's, which
answers the map itself, and the back-pointer memories are not touched at all. -/
theorem set_dead (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p = false) : u.set p f v = u := by
  show (⟨u.s.set p f v, u.pars⟩ : OwnStore K) = u
  rw [MemPrim.set_dead u.s p f v h]

/-- A write that skips the liveness check writes what `set` writes, so it keeps the invariant for
the same reason. -/
theorem setA_eq_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : u.setA p f v h = u.set p f v := by
  have h' : u.s.alive p := h
  show (⟨u.s.setA p f v h', u.pars⟩ : OwnStore K) = ⟨u.s.set p f v, u.pars⟩
  rw [Store.setA_eq u.s p f v h']

/-- One liveness check for a read and a write back does what `set` of `get` does. -/
theorem modify_eq (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    u.modify p f g = u.set p f (g (u.get p f)) := by
  show (⟨u.s.modify p f g, u.pars⟩ : OwnStore K) = ⟨u.s.set p f (g (u.s.get p f)), u.pars⟩
  rw [Store.modify_eq]

theorem owf_setA {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : OWf (u.setA p f v h) := by
  rw [setA_eq_set]
  exact owf_set hw p f v

theorem owf_modify {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : OWf (u.modify p f g) := by
  rw [modify_eq]
  exact owf_set hw p f _

/-! ### `put` and `take`

Both write one own word and one back-pointer. The frame step for every *other* own field is
`owner_unique`: if that field's child were the one whose back-pointer moved, the two codes would
agree and the fields would be the same field.
-/

/-- Two own fields of live objects with the same address in the same class are the same field. -/
theorem code_eq_of_addr {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k}
    {o' : Own k'} (hc : cls k' = cls k) (ha : oaddr y o' = oaddr x o) :
    ownerCode y o' = ownerCode x o := by
  unfold ownerCode
  rw [ha, hc]

private theorem wf_setOwnW {u : OwnStore K} (hw : Wf u.s) {k : K} (n : Ptr k)
    (o : Own k) (v : Nat) (hn : slotOf n.raw ≠ 0) : Wf (u.setOwnW n o v).s := by
  simp only [setOwnW]
  have h : (fun fld => writeOwnG fld n.raw o v) = fun fld => fld.write (oaddr n o) v :=
    funext fun m => writeOwnG_eq m _ o v
  rw [h]
  exact wf_modifyFld hw _ (safe_write (oaddr_ne_zero hn o) v)

/-- The four conditions `putOk` tests, as propositions. -/
theorem putOk_iff {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} {c : Ptr (target o)} :
    u.putOk n o c = true ↔
      u.s.alive n = true ∧ u.s.alive c = true ∧ u.parW c = 0 ∧ u.ownW n o = 0 := by
  unfold putOk
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem put_eq {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} {c : Ptr (target o)} :
    u.put n o c = (u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCode n o) := by
  unfold put
  rw [ownerCodeG_eq]

theorem owf_put {u : OwnStore K} (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn : u.s.alive n = true) (hc : u.s.alive c = true)
    (hpc : u.parW c = 0) (hno : u.ownW n o = 0) : OWf (u.put n o c) := by
  rw [put_eq]
  -- Nothing about liveness or the tables' shape changed.
  have halive : ∀ {k' : K} (q : Ptr k'),
      ((u.setOwnW n o c.raw).setPar (target o) c.raw (ownerCode n o)).s.alive q =
        u.s.alive q := fun q => by rw [alive_setPar, alive_setOwnW u n o c.raw q]
  refine ⟨?_, fun {k'} x o' hx => ?_,
    deadPar_setPar_alive (deadPar_setOwnW hw.dead n o c.raw) (target o) c.raw (ownerCode n o)
      (by rw [hdr_setOwnW u n o c.raw (cls (target o))]; exact hdrAlive_of_alive hc)⟩
  · -- The slot map is untouched but for one field word, which `Wf` does not speak about.
    rw [s_setPar]
    exact wf_setOwnW hw.store n o c.raw (Store.slot_ne_zero_of_alive hn)
  · rw [halive] at hx
    -- The field that was written, or another one.
    by_cases hsame : cls k' = cls k ∧ oaddr x o' = oaddr n o
    · -- The written field: it holds `c`, which is alive and whose back-pointer names the field.
      obtain ⟨hk, hraw, hidx⟩ := owner_unique hx hn (code_eq_of_addr hsame.1 hsame.2)
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hoo : x = n := by
        cases x
        cases n
        simp only [Ptr.mk.injEq]
        exact hraw
      have hoo' : o' = o := oindex_inj hidx
      subst hoo
      subst hoo'
      refine Or.inr ⟨?_, ?_⟩
      · rw [ownW_setPar, ownW_setOwnW_self u x o' c.raw, halive]
        exact hc
      · rw [ownW_setPar, ownW_setOwnW_self u x o' c.raw]
        exact parW_setPar_self (u.setOwnW x o' c.raw) (target o') c _
    · -- Another field: its word is untouched, and so is its child's back-pointer.
      have hne : cls k' ≠ cls k ∨ oaddr x o' ≠ oaddr n o :=
        if hcl : cls k' = cls k then Or.inr fun e => hsame ⟨hcl, e⟩ else Or.inl hcl
      rw [ownW_setPar, ownW_setOwnW_other u n o c.raw x o' hne]
      rcases hw.own x o' hx with hz | ⟨hal, hpar⟩
      · exact Or.inl hz
      refine Or.inr ⟨(halive _).trans hal, ?_⟩
      -- The child's back-pointer moved only for `c`, and `c` had none.
      have hne2 : cls (target o') ≠ cls (target o) ∨
          slotOf (⟨u.ownW x o'⟩ : Ptr (target o')).raw ≠ slotOf c.raw := by
        refine if hcl : cls (target o') = cls (target o) then Or.inr fun hs => ?_ else Or.inl hcl
        have hsame' : u.parW c = u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
          simp only [parW_eq]
          rw [hcl, hs]
        rw [hsame', hpar] at hpc
        exact absurd hpc (ownerCode_ne_zero hw.store o' hx)
      rw [parW_setPar_other (u.setOwnW n o c.raw) (target o) (target o') c.raw
        (ownerCode n o) _ hne2, parW_setOwnW]
      exact hpar

theorem take_eq {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} (h : u.ownW n o ≠ 0) :
    u.take n o = (⟨u.ownW n o⟩,
      (u.setOwnW n o 0).setPar (target o) (u.ownW n o) 0) := by
  unfold take
  rw [ite_eq_right (by simpa using h)]

theorem take_eq_self {u : OwnStore K} {k : K} {n : Ptr k} {o : Own k} (h : u.ownW n o = 0) :
    u.take n o = (.nil, u) := by
  unfold take
  rw [ite_eq_left (by simpa using h)]

theorem owf_take {u : OwnStore K} (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.s.alive n = true) : OWf (u.take n o).2 := by
  by_cases hwz : u.ownW n o = 0
  case pos => rw [take_eq_self hwz]; exact hw
  case neg =>
  -- What the taken field held is alive, and its back-pointer named the field.
  obtain ⟨hal, hpar⟩ : u.s.alive (⟨u.ownW n o⟩ : Ptr (target o)) = true ∧
      u.parW (⟨u.ownW n o⟩ : Ptr (target o)) = ownerCode n o := (hw.own n o hn).resolve_left hwz
  rw [take_eq hwz]
  simp only
  have halive : ∀ {k' : K} (q : Ptr k'),
      ((u.setOwnW n o 0).setPar (target o) (u.ownW n o) 0).s.alive q = u.s.alive q :=
    fun q => by rw [alive_setPar, alive_setOwnW u n o 0 q]
  refine ⟨?_, fun {k'} x o' hx => ?_,
    deadPar_setPar_zero (deadPar_setOwnW hw.dead n o 0) (target o) (u.ownW n o)⟩
  · rw [s_setPar]
    exact wf_setOwnW hw.store n o 0 (Store.slot_ne_zero_of_alive hn)
  · rw [halive] at hx
    by_cases hsame : cls k' = cls k ∧ oaddr x o' = oaddr n o
    · -- The emptied field reads `0`.
      obtain ⟨hk, hraw, hidx⟩ := owner_unique hx hn (code_eq_of_addr hsame.1 hsame.2)
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hoo : x = n := by
        cases x
        cases n
        simp only [Ptr.mk.injEq]
        exact hraw
      have hoo' : o' = o := oindex_inj hidx
      subst hoo
      subst hoo'
      exact Or.inl (by rw [ownW_setPar, ownW_setOwnW_self u x o' 0])
    · -- Another field: its word stands, and its child's back-pointer is not the one cleared.
      have hne : cls k' ≠ cls k ∨ oaddr x o' ≠ oaddr n o :=
        if hcl : cls k' = cls k then Or.inr fun e => hsame ⟨hcl, e⟩ else Or.inl hcl
      rw [ownW_setPar, ownW_setOwnW_other u n o 0 x o' hne]
      rcases hw.own x o' hx with hz | ⟨hal', hpar'⟩
      · exact Or.inl hz
      refine Or.inr ⟨(halive _).trans hal', ?_⟩
      have hne2 : cls (target o') ≠ cls (target o) ∨
          slotOf (⟨u.ownW x o'⟩ : Ptr (target o')).raw ≠ slotOf (u.ownW n o) := by
        refine if hcl : cls (target o') = cls (target o) then Or.inr fun hs => ?_ else Or.inl hcl
        -- Both children are live at one slot of one class, so they are one object, and then
        -- the two codes in its back-pointer agree, so the two fields are one field.
        have hsame' : u.parW (⟨u.ownW n o⟩ : Ptr (target o)) =
            u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
          simp only [parW_eq]
          rw [hcl, hs]
        rw [hpar, hpar'] at hsame'
        obtain ⟨hk, hraw, hidx⟩ := owner_unique hn hx hsame'
        have hkk : k = k' := kindIdx_inj hk
        subst hkk
        exact hsame ⟨rfl, by unfold oaddr; rw [hraw, hidx]⟩
      rw [parW_setPar_other (u.setOwnW n o 0) (target o) (target o') (u.ownW n o) 0 _
        hne2, parW_setOwnW]
      exact hpar'

/-! ### `alloc`

The new object's own fields are emptied and its back-pointer cleared. Everything else is in
another slot, because the slot the claim took was dead and every live object's is not.
-/

@[simp] theorem pars_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) :
    (u.clearOwns x).pars = u.pars := by cases u; rfl

@[simp] theorem parW_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k') :
    (u.clearOwns x).parW q = u.parW q := by
  simp only [parW_eq]; unfold par
  rw [pars_clearOwns]

/-- Clearing own fields writes at those fields' addresses and nowhere else. -/
theorem safe_clearOwnsAt (base : Nat) {k : K} :
    ∀ (os : List (Own k)), (∀ o ∈ os, base + oindex o ≠ 0) → Safe fun m => clearOwnsAt m base os
  | [], _ => safe_id
  | o :: os, h =>
    (safe_write (h o List.mem_cons_self) 0).comp
      (safe_clearOwnsAt base os fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

theorem read_fld_clearOwns_other (base : Nat) {k : K}
    (os : List (Own k)) (j : Nat) (hj : ∀ o' ∈ os, j ≠ base + oindex o')
    (m : Mem) : (clearOwnsAt m base os).read j = m.read j := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    show (clearOwnsAt (m.write (base + oindex o) 0) base os).read j = _
    rw [ih (fun o' ho' => hj o' (List.mem_cons_of_mem _ ho')), Mem.read_write_of_ne _ _ (hj o List.mem_cons_self)]

/-- An own field that was cleared reads `0`. -/
theorem read_fld_clearOwns_self (base : Nat) {k : K}
    (os : List (Own k)) {o : Own k} (ho : o ∈ os) (m : Mem) :
    (clearOwnsAt m base os).read (base + oindex o) = 0 := by
  induction os generalizing m with
  | nil => exact absurd ho (by simp)
  | cons o' os ih =>
    show (clearOwnsAt (m.write (base + oindex o') 0) base os).read _ = _
    by_cases hin : o ∈ os
    · exact ih hin _
    · have he : o = o' := (List.mem_cons.mp ho).resolve_right hin
      subst he
      rw [read_fld_clearOwns_other base os _ (fun o'' ho'' he' => hin ?_) _, Mem.read_write_self]
      -- A later field of the kind is a different word, since the indices are injective.
      exact oindex_inj (by omega : oindex o'' = oindex o) ▸ ho''

theorem read_fmem_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) (c : Fin numCls) (j : Nat)
    (hj : c ≠ cls k ∨ ¬ (slotBase (slotWidth k) x.raw ≤ j ∧ j < slotEnd (slotWidth k) x.raw)) :
    (((u.clearOwns x).s).fmem c).read j = (u.s.fmem c).read j := by
  obtain ⟨st, pars⟩ := u
  show ((st.modifyFld (cls k) _).fmem c).read j = _
  by_cases hc : c = cls k
  case neg => rw [fmem_modifyFld_other st (cls k) c (fun e => hc e.symm) _]
  case pos =>
    subst hc
    rw [fmem_modifyFld_self]
    have hjj := hj.resolve_left (· rfl)
    exact read_fld_clearOwns_other (slotBase (slotWidth k) x.raw)
      (owns k) j (fun o' _ => by
        have := oindex_lt o'
        unfold slotEnd at hjj
        omega) _

@[simp] theorem hdr_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) (c : Fin numCls) :
    (((u.clearOwns x).s).tab c).hdr = (u.s.tab c).hdr := by
  obtain ⟨st, pars⟩ := u
  exact hdr_modifyFld st (cls k) c _

theorem alive_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k') :
    ((u.clearOwns x).s).alive q = u.s.alive q := by
  simp only [Store.alive_def, aliveRaw_eq]
  rw [hdr_clearOwns u x (cls k')]

theorem ownW_clearOwns_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) :
    (u.clearOwns x).ownW x o = 0 := by
  simp only [ownW_eq]
  obtain ⟨st, pars⟩ := u
  show ((st.modifyFld (cls k) _).fmem (cls k)).read (oaddr x o) = 0
  rw [fmem_modifyFld_self]
  exact read_fld_clearOwns_self (slotBase (slotWidth k) x.raw)
    (owns k) (mem_owns o) _

/-- Clearing own fields leaves every own word of another slot, or another class, alone. -/
theorem ownW_clearOwns_other (u : OwnStore K) {k k' : K} (x : Ptr k) (y : Ptr k') (o' : Own k')
    (hne : cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf x.raw) :
    (u.clearOwns x).ownW y o' = u.ownW y o' := by
  simp only [ownW_eq]
  refine read_fmem_clearOwns u x (cls k') (oaddr y o') ?_
  by_cases hc : cls k' = cls k
  · exact Or.inr fun ⟨h1, h2⟩ => hne.resolve_left (· hc)
      (slot_eq_of_in_slot (x := y) (p := x) (j := oindex o') hc (oindex_lt o') h1 h2)
  · exact Or.inl hc


theorem alloc_eq (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    u.alloc k init =
      ((u.s.alloc k init).1,
        ((OwnStore.clearOwns ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1).setPar k
          ((u.s.alloc k init).1).raw 0)) := by
  cases u with
  | mk st pars => rfl

/-- The store the ownership layer leaves differs from the slot map's only in field words, which
is not what `Wf` speaks about. -/
theorem wf_of_fld (st : Store K) (pars : Vector Mem numCls) {k : K} (x : Ptr k) (hw : Wf st)
    (hx : slotOf x.raw ≠ 0) : Wf ((OwnStore.clearOwns ⟨st, pars⟩ x).s) := by
  simp only [clearOwns]
  exact wf_modifyFld hw _ (safe_clearOwnsAt _ _ fun o _ =>
    field_addr_ne_zero (k := k) hx (oindex_lt o))

private theorem alloc_slot_dead (u : OwnStore K) (hw : OWf u) (k : K)
    (init : (f : Field k) → Ty f) :
    hdrAlive ((u.s.tab (cls k)).hdr.read (slotOf (u.s.alloc k init).1.raw)) = false := by
  have ht := hw.store.tabs (cls k)
  obtain ⟨hd, hg, -⟩ := claim_slot_dead ht
  rw [fst_alloc hw.store, claim_eq ht]
  simp only [slotOf_mkRaw _ (show claimGen (u.s.tab (cls k)) ≤ maxGen by unfold claimGen; omega)]
  exact hd

/-- A live object is not the one a claim is about to hand out, and not in its slot: the claimed
slot was dead. -/
theorem slot_ne_alloc_of_alive (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (y : Ptr k') (hy : u.s.alive y = true) :
    cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf ((u.s.alloc k init).1).raw := by
  by_cases hc : cls k' = cls k
  · refine Or.inr fun hs => ?_
    have ha := hdrAlive_of_alive hy
    rw [hc, hs, alloc_slot_dead u hw k init] at ha
    contradiction
  · exact Or.inl hc

/-- A live object is not the object a claim is about to hand out: the claimed slot was dead. -/
theorem ne_alloc_of_alive (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (y : Ptr k') (hy : u.s.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ ((u.s.alloc k init).1).raw := by
  exact (slot_ne_alloc_of_alive u hw k init y hy).imp
    (fun hc e => hc (by rw [kindIdx_inj e])) (fun hs e => hs (by rw [e]))

/-- Neither initializing data nor clearing own fields writes an old object's own word. -/
private theorem ownW_alloc_other (u : OwnStore K) (hw : OWf u) (k : K)
    (init : (f : Field k) → Ty f) {k' : K} (x : Ptr k') (o : Own k') (hx : u.s.alive x) :
    (u.alloc k init).2.ownW x o = u.ownW x o := by
  have hne := slot_ne_alloc_of_alive u hw k init x hx
  rw [alloc_eq]
  simp only
  rw [ownW_setPar, ownW_clearOwns_other _ _ x o hne]
  simp only [ownW_eq]
  have h0 := oaddr_ne_zero (Store.slot_ne_zero_of_alive hx) o
  rw [← read_fld_tab _ _ h0, ← read_fld_tab _ _ h0]
  apply read_fld_alloc hw.store k init
  by_cases hc : cls k' = cls k
  · refine Or.inr fun ⟨h1, h2⟩ => ?_
    exact hne.resolve_left (· hc)
      (slot_eq_of_in_slot (x := x) (p := (u.s.alloc k init).1) hc (oindex_lt o) h1 h2)
  · exact Or.inl hc

/-- `alloc` keeps the invariant. Stated about the claim's result, so that the proof does not carry
the whole of `alloc` around. -/
theorem owf_alloc_of {u : OwnStore K} (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    (p : Ptr k) (st' : Store K) (halloc : u.s.alloc k init = (p, st')) :
    OWf ((OwnStore.clearOwns ⟨st', u.pars⟩ p).setPar k p.raw 0) := by
  obtain ⟨-, -, -, hframe⟩ := alloc_fresh hw.store k init
  have hother {j : K} (y : Ptr j) := slot_ne_alloc_of_alive u hw k init y
  have hne_of_alive {j : K} (y : Ptr j) := ne_alloc_of_alive u hw k init y
  have hwa := wf_alloc hw.store k init
  have e2 : (u.s.alloc k init).2 = st' := by rw [halloc]
  rw [halloc] at hframe hother hne_of_alive hwa
  have halive : ∀ {k' : K} (q : Ptr k'),
      (((OwnStore.clearOwns ⟨st', u.pars⟩ p).setPar k p.raw 0).s).alive q = st'.alive q :=
    fun q => by
      rw [alive_setPar]
      exact alive_clearOwns ⟨st', u.pars⟩ p q
  refine ⟨?_, fun {k'} x o' hx => ?_,
    deadPar_setPar_zero
      (deadPar_of_eq (u := ⟨st', u.pars⟩)
        (fun c s hd => hw.dead c s (hdr_alloc_dead hw.store k init c s (e2 ▸ hd)))
        (hdr_clearOwns ⟨st', u.pars⟩ p) (pars_clearOwns ⟨st', u.pars⟩ p)) k p.raw⟩
  · rw [s_setPar]
    refine wf_of_fld st' u.pars p hwa ?_
    have ha := (alloc_fresh hw.store k init).1
    rw [halloc] at ha
    exact Store.slot_ne_zero_of_alive ha
  · rw [halive] at hx
    by_cases hnew : kindIdx k' = kindIdx k ∧ x.raw = p.raw
    · -- The new object: every own field of it was just emptied.
      obtain ⟨hk, hraw⟩ := hnew
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hxx : x = p := by
        cases x
        cases p
        simp only [Ptr.mk.injEq]
        exact hraw
      subst hxx
      refine Or.inl ?_
      rw [ownW_setPar]
      exact ownW_clearOwns_self ⟨st', u.pars⟩ x o'
    · -- An old object: it is in another slot, so its own words and its child stand.
      have hnex : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw :=
        if hk : kindIdx k' = kindIdx k then Or.inr fun e => hnew ⟨hk, e⟩ else Or.inl hk
      have hxold : u.s.alive x = true := (hframe x hnex).1.symm.trans hx
      have hownW := ownW_alloc_other u hw k init x o' hxold
      rw [alloc_eq, halloc] at hownW
      rw [hownW]
      rcases hw.own x o' hxold with hz | ⟨hal, hpar⟩
      · exact Or.inl hz
      refine Or.inr ⟨?_, ?_⟩
      · rw [halive, (hframe (⟨u.ownW x o'⟩ : Ptr (target o')) (hne_of_alive _ hal)).1]
        exact hal
      · -- The only back-pointer written is the new object's, which nothing owned.
        rw [parW_setPar_other _ k (target o') p.raw 0 _ (hother _ hal), parW_clearOwns]
        exact hpar

theorem owf_alloc {u : OwnStore K} (hw : OWf u) (k : K) (init : (f : Field k) → Ty f) :
    OWf (u.alloc k init).2 := by
  rw [alloc_eq]
  exact owf_alloc_of hw k init (u.s.alloc k init).1 (u.s.alloc k init).2 rfl

/-- Emptying the own fields in the run of writes of the allocation leaves what emptying them
afterwards leaves: the address the allocation hands the writes is the address of the new object's
slot, which is `baseOf_claimSlot`. -/
theorem allocW_clear (st : Store K) (pars : Vector Mem numCls) (k : K) (wr : Mem → Nat → Mem)
    (hw : Wf st) :
    (st.allocW k fun m base => clearOwnsAt (wr m base) base (owns k)) =
      ((st.allocW k wr).1,
        (OwnStore.clearOwns ⟨(st.allocW k wr).2, pars⟩ (st.allocW k wr).1).s) := by
  exact allocW_then st hw k wr fun base m => clearOwnsAt m base (owns k)

/-- Writing the `0` a back-pointer already holds changes nothing. -/
theorem setPar_zero_of_read (u : OwnStore K) (k' : K) (w : Nat)
    (h : (u.par (cls k')).read (slotOf w) = 0) : u.setPar k' w 0 = u := by
  unfold setPar
  simp only [writeParG_eq]
  rw [modifyPar_eq]
  obtain ⟨s, pars⟩ := u
  have hm : (pars[(cls k').val]).write (slotOf w) 0 = pars[(cls k').val] := Mem.write_eq_self _ h
  simp [hm]

/-- A run of writes that writes a new object's fields allocates what `alloc` allocates, in a
store that keeps the invariant. -/
theorem allocW_eq (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) (wr : Mem → Nat → Mem)
    (h : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k))
    (hw : OWf u) : u.allocW k wr = u.alloc k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) :=
    funext fun m => funext (h m)
  subst hwr
  -- The slot the claim takes is not in use, so its back-pointer is `0`.
  have hz := hw.dead (cls k) _ (alloc_slot_dead u hw k init)
  rw [alloc_eq]
  obtain ⟨st, pars⟩ := u
  have e := allocW_clear st pars k (fun m base => initFields (K := K) m base init (fields k))
    hw.store
  rw [setPar_zero_of_read _ k _ (by
    show ((OwnStore.clearOwns ⟨(st.alloc k init).2, pars⟩ (st.alloc k init).1).pars[(cls k).val]).read _ = 0
    rw [pars_clearOwns]
    exact hz)]
  unfold OwnStore.allocW
  simp only [e]
  rfl

theorem owf_allocW {u : OwnStore K} (hw : OWf u) (k : K) (wr : Mem → Nat → Mem)
    (hwr : WritesFields k wr) : OWf (u.allocW k wr).2 := by
  obtain ⟨init, hi⟩ := hwr
  rw [allocW_eq u k init wr hi hw]
  exact owf_alloc hw k init

/-! ### `allocLinkW` and `pushOwnW`

A one-pass head insertion. The three steps a user writes — take the old head out, allocate the new
object into the field, hang the old head under it — write three words twice each: the own field of
the object pushed onto (emptied, then filled), the old head's back-pointer (cleared, then set), and
the new object's own field (emptied by the allocation, then filled). `pushOwnW` writes each once,
and the theorems below say it is those three steps.

The argument is that the three steps, with the allocation moved to the front, make six writes in an
order that sorts: an own word against a back-pointer always commutes, two back-pointers of one
class commute when they are two slots, and the two writes of each of the three words come together
and collapse. The allocation has to be first for the sorting to stay inside this file's lemmas — a
write cannot be carried across it, because what the allocation writes depends on where the claim
put the new object.
-/

/-- The run of writes the allocation is given: skipping the link when there is nothing to link
leaves what writing it leaves, because the clearing put a `0` in the field. -/
theorem allocLink_writer (k : K) (o : Own k) (v : Nat) (wr : Mem → Nat → Mem) :
    (fun (m : Mem) (base : Nat) =>
        let m' := clearOwnsAt (wr m base) base (owns k)
        if v == 0 then m' else m'.write (base + oindex o) v)
      = fun m base => (clearOwnsAt (wr m base) base (owns k)).write (base + oindex o) v := by
  funext m base
  by_cases hv : v = 0
  · subst hv
    exact (Mem.write_eq_self _ (read_fld_clearOwns_self base (owns k) (mem_owns o) _)).symm
  · simp only [beq_iff_eq, hv, ite_false]

/-- Linking nothing is allocating: the write is the one the clearing already made. -/
theorem allocLinkW_zero (u : OwnStore K) (k : K) (o : Own k) (wr : Mem → Nat → Mem) :
    u.allocLinkW k o 0 wr = u.allocW k wr := by
  cases u with
  | mk s pars => rfl

/-- Writing the own word inside the allocation's run of writes leaves what writing it afterwards
leaves. -/
theorem allocLinkW_eq (u : OwnStore K) (hw : Wf u.s) (k : K) (o : Own k) (v : Nat)
    (wr : Mem → Nat → Mem) :
    u.allocLinkW k o v wr =
      ((u.allocW k wr).1, (u.allocW k wr).2.setOwnW (u.allocW k wr).1 o v) := by
  obtain ⟨s, pars⟩ := u
  show (match s.allocW k (fun m base =>
      let m' := clearOwnsAt (wr m base) base (owns k)
      if v == 0 then m' else m'.write (base + oindex o) v) with
    | (p, s') => (p, (⟨s', pars⟩ : OwnStore K))) = _
  rw [allocLink_writer k o v wr]
  show (match s.allocW k (fun m base =>
      (clearOwnsAt (wr m base) base (owns k)).write (base + oindex o) v) with
    | (p, s') => (p, (⟨s', pars⟩ : OwnStore K))) = _
  rw [allocW_post s hw k (fun m base => clearOwnsAt (wr m base) base (owns k)) (oindex o) v]
  refine Prod.ext rfl ?_
  show (⟨_, pars⟩ : OwnStore K) = setOwnW ⟨_, pars⟩ _ o v
  unfold setOwnW
  exact congrArg (fun g => (⟨Store.modifyFld _ (cls k) g, pars⟩ : OwnStore K))
    (funext fun m => by simp only [writeOwnG_eq]; rfl)

/-- The six writes of the three steps, sorted and collapsed into four: the own word of `n` is
written once, the old head's back-pointer once, and the new object's own word once. -/
theorem push_chain (A : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (p : Ptr (target o))
    (o' : Own (target o)) (kc : K) (w c2 r : Nat)
    (hne : cls (target o) ≠ cls k ∨ oaddr p o' ≠ oaddr n o) :
    ((((A.setOwnW n o 0).setPar kc w 0).setOwnW p o' w).setPar kc w c2).setOwnW n o r
      = ((A.setOwnW p o' w).setPar kc w c2).setOwnW n o r := by
  rw [← setOwnW_setPar_comm A n o 0 kc w 0,
    setOwnW_setOwnW_comm (A.setPar kc w 0) n o 0 p o' w hne,
    ← setOwnW_setPar_comm ((A.setPar kc w 0).setOwnW p o' w) n o 0 kc w c2,
    setOwnW_setOwnW_self (((A.setPar kc w 0).setOwnW p o' w).setPar kc w c2) n o 0 r,
    setOwnW_setPar_comm A p o' w kc w 0,
    setPar_setPar_self (A.setOwnW p o' w) kc w 0 c2]

/-- The same sort with the last back-pointer write — the one that names the new object's owner —
carried along, which is the order the one pass writes in: the new object's own word, then the own
word of `n` and its back-pointer, then the old head's back-pointer. The two back-pointers are two
slots of one class, so the last two writes cross. -/
theorem push_chain' (A : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (p : Ptr (target o))
    (o' : Own (target o)) (kc : K) (w c2 r cr : Nat)
    (hne : cls (target o) ≠ cls k ∨ oaddr p o' ≠ oaddr n o) (hpar : slotOf r ≠ slotOf w) :
    (((((A.setOwnW n o 0).setPar kc w 0).setOwnW p o' w).setPar kc w c2).setOwnW n o r).setPar kc
        r cr
      = (((A.setOwnW p o' w).setOwnW n o r).setPar kc r cr).setPar kc w c2 := by
  rw [push_chain A n o p o' kc w c2 r hne,
    setOwnW_setPar_comm (A.setOwnW p o' w) n o r kc w c2,
    setPar_setPar_comm ((A.setOwnW p o' w).setOwnW n o r) kc w c2 r cr hpar]

/-- The one pass is the three steps: allocate the new object, take the old head out of the field,
link it under the new object, and put the new object in the field.

The three facts the caller brings are what the invariant gives at the layer above: the allocation
leaves the field it is about to be put in alone, the new object's own word is not the own word the
push empties, and — because the push writes the new object's back-pointer before the old head's —
the two are not one slot. -/
theorem pushOwnW_eq {u : OwnStore K} (hw : Wf u.s) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hframe : (u.allocW (target o) wr).2.ownW n o = u.ownW n o)
    (hne : cls (target o) ≠ cls k ∨ oaddr (u.allocW (target o) wr).1 o' ≠ oaddr n o)
    (hpar : u.ownW n o ≠ 0 →
      slotOf (u.allocW (target o) wr).1.raw ≠ slotOf (u.ownW n o)) :
    u.pushOwnW n o o' wr =
      ((u.allocW (target o) wr).1,
        (if u.ownW n o == 0 then ((u.allocW (target o) wr).2.take n o).2
         else (((u.allocW (target o) wr).2.take n o).2).put (u.allocW (target o) wr).1 o'
                ⟨u.ownW n o⟩).put n o (u.allocW (target o) wr).1) := by
  simp only [pushOwnW, modifyPar_ite_setPar]
  by_cases hz : u.ownW n o = 0
  · simp only [hz, beq_self_eq_true, ite_true]
    rw [allocLinkW_zero, take_eq_self (hframe.trans hz)]
  · rw [allocLinkW_eq u hw (target o) o' (u.ownW n o) wr]
    simp only [beq_iff_eq, hz, ite_false]
    rw [take_eq (by rw [hframe]; exact hz)]
    simp only [hframe, put_eq, ownerCodeG_eq]
    rw [htgt]
    exact Prod.ext rfl
      (push_chain' (u.allocW (target o) wr).2 n o (u.allocW (target o) wr).1 o' (target o)
        (u.ownW n o) (ownerCode (u.allocW (target o) wr).1 o')
        (u.allocW (target o) wr).1.raw (ownerCode n o) hne (hpar hz)).symm

/-! ### `free`

The back-pointers of what the freed object held are cleared, and then its slot is freed. Every
other live object's child keeps its back-pointer, because if it were one of these the two codes
would agree and the owners would be the same object.
-/

@[simp] theorem s_clearPars (u : OwnStore K) {k : K} (x : Ptr k) (os : List (Own k)) :
    (clearPars u x os).s = u.s := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    show (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) x os).s = _
    rw [ih]
    split <;> simp only [s_setPar]

theorem ownW_clearPars (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k)) (y : Ptr k')
    (o' : Own k') : (clearPars u x os).ownW y o' = u.ownW y o' := by
  simp only [ownW_eq]
  rw [s_clearPars]

theorem alive_clearPars (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k)) (q : Ptr k') :
    ((clearPars u x os).s).alive q = u.s.alive q := by rw [s_clearPars]

/-- Clearing the back-pointers of what one object holds leaves every other back-pointer alone. -/
theorem parW_clearPars_other (u : OwnStore K) {k k' : K} (x : Ptr k) (os : List (Own k))
    (q : Ptr k')
    (hne : ∀ o ∈ os, u.ownW x o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW x o))) :
    (clearPars u x os).parW q = u.parW q := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    show (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0)
      x os).parW q = _
    by_cases hz : u.ownW x o = 0
    · simp only [hz, beq_self_eq_true, ite_true]
      exact ih u (fun o' ho' => hne o' (List.mem_cons_of_mem _ ho'))
    · simp only [beq_iff_eq, hz, ite_false]
      rw [ih (u.setPar (target o) (u.ownW x o) 0)
        (fun o' ho' => by
          rw [ownW_setPar]
          exact hne o' (List.mem_cons_of_mem _ ho')),
        parW_setPar_other u (target o) k' (u.ownW x o) 0 q
          (hne o List.mem_cons_self hz)]

@[simp] theorem s_freeSlot (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.freeSlot p).s = u.s.free p := by cases u; rfl

@[simp] theorem pars_freeSlot (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.freeSlot p).pars = u.pars := by cases u; rfl

@[simp] theorem parW_freeSlot (u : OwnStore K) {k k' : K} (p : Ptr k) (q : Ptr k') :
    (u.freeSlot p).parW q = u.parW q := by
  simp only [parW_eq]; unfold par
  rw [pars_freeSlot]

theorem ownW_freeSlot (u : OwnStore K) {k k' : K} (p : Ptr k) (x : Ptr k') (o' : Own k') :
    (u.freeSlot p).ownW x o' = u.ownW x o' := by
  simp only [ownW_eq]
  rw [s_freeSlot, fmem_free u.s p (cls k')]

theorem free_eq {u : OwnStore K} {k : K} {p : Ptr k} (h : u.s.alive p = true) :
    u.free p = (clearPars u p (owns k)).freeSlot p := by
  unfold free
  rw [ite_eq_left h]

theorem free_eq_self {u : OwnStore K} {k : K} {p : Ptr k} (h : u.s.alive p = false) :
    u.free p = u := by
  unfold free
  rw [ite_eq_right (by simp [h])]

theorem deadPar_clearPars {u : OwnStore K} (h : DeadPar u) {k : K} (x : Ptr k)
    (os : List (Own k)) : DeadPar (clearPars u x os) := by
  induction os generalizing u with
  | nil => exact h
  | cons o os ih =>
    show DeadPar (clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0)
      x os)
    apply ih
    split <;> first | exact h | exact deadPar_setPar_zero h _ _

/-- Clearing back-pointers only writes zeros: a back-pointer after it is `0` or what it was. -/
theorem par_clearPars_read (u : OwnStore K) {k : K} (x : Ptr k) (os : List (Own k))
    (c : Fin numCls) (s : Nat) :
    ((clearPars u x os).par c).read s = 0 ∨ ((clearPars u x os).par c).read s = (u.par c).read s := by
  induction os generalizing u with
  | nil => exact Or.inr rfl
  | cons o os ih =>
    show ((clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0)
      x os).par c).read s = 0 ∨ _ = _
    rcases ih (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0) with h0 | h1
    · exact Or.inl h0
    · show _ ∨ ((clearPars (if u.ownW x o == 0 then u else u.setPar (target o) (u.ownW x o) 0)
        x os).par c).read s = _
      rw [h1]
      split
      · exact Or.inr rfl
      · by_cases hc : c = cls (target o)
        · subst hc
          rw [par_setPar_self, Mem.read_write]
          split <;> first | exact Or.inl rfl | exact Or.inr rfl
        · rw [par_setPar_other u (target o) (u.ownW x o) 0 c hc]
          exact Or.inr rfl

/-- Freeing an object nothing owns keeps the back-pointers of unused slots `0`: its own slot's
is `0` because it has no owner, and the rest were only cleared. -/
theorem deadPar_free {u : OwnStore K} (h : DeadPar u) {k : K} (p : Ptr k)
    (hpar0 : u.parW p = 0) : DeadPar ((clearPars u p (owns k)).freeSlot p) := by
  intro c s hd
  rw [s_freeSlot, s_clearPars] at hd
  show (((clearPars u p (owns k)).freeSlot p).pars[c.val]).read s = 0
  rw [pars_freeSlot]
  show ((clearPars u p (owns k)).par c).read s = 0
  by_cases he : ((u.s.free p).tab c).hdr.read s = (u.s.tab c).hdr.read s
  · rw [he] at hd
    exact deadPar_clearPars h p (owns k) c s (by rw [s_clearPars]; exact hd)
  · obtain ⟨rfl, rfl⟩ := hdr_free_read u.s p c s he
    exact (par_clearPars_read u p (owns k) (cls k) (slotOf p.raw)).elim id
      (·.trans ((parW_eq u p).symm.trans hpar0))

theorem owf_free {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (hpar0 : u.parW p = 0) :
    OWf (u.free p) := by
  by_cases hp : u.s.alive p = true
  case neg => rw [free_eq_self (by simpa using hp)]; exact hw
  case pos =>
  rw [free_eq hp]
  -- Liveness: only `p` dies.
  have halive : ∀ {k' : K} (q : Ptr k'), kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw →
      ((clearPars u p (owns k)).freeSlot p).s.alive q = u.s.alive q := fun q hne => by
    rw [s_freeSlot, alive_free_other p q hne, s_clearPars]
  have hdeadp : ((clearPars u p (owns k)).freeSlot p).s.alive p = false := by
    rw [s_freeSlot]
    exact (free_dead p).1
  refine ⟨?_, fun {k'} x o' hx => ?_, deadPar_free hw.dead p hpar0⟩
  · rw [s_freeSlot, s_clearPars]
    exact wf_free hw.store p
  · -- A live object after the free is not `p`, so its own word and its child stand.
    have hxne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw := by
      refine if hk : kindIdx k' = kindIdx k then Or.inr fun e => ?_ else Or.inl hk
      have hkk : k' = k := kindIdx_inj hk
      subst hkk
      have hxp : x = p := by
        cases x
        cases p
        simp only [Ptr.mk.injEq]
        exact e
      subst hxp
      rw [hdeadp] at hx
      exact absurd hx (by simp)
    have hxold : u.s.alive x = true := (halive x hxne).symm.trans hx
    rw [ownW_freeSlot _ p x o', ownW_clearPars]
    rcases hw.own x o' hxold with hz | ⟨hal, hparx⟩
    · exact Or.inl hz
    refine Or.inr ⟨?_, ?_⟩
    · -- The child is alive: it is not `p`, since `p` had no owner and the child has one.
      refine (halive _ ?_).trans hal
      refine if hk : kindIdx (target o') = kindIdx k then Or.inr fun e => ?_ else Or.inl hk
      rw [show u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) = u.parW p from by
        rw [parW_eq, parW_eq, congrArg cls (kindIdx_inj hk), e]] at hparx
      rw [hpar0] at hparx
      exact absurd hparx.symm (ownerCode_ne_zero hw.store o' hxold)
    · -- Its back-pointer was not one of those cleared, by the same uniqueness.
      rw [parW_freeSlot, parW_clearPars_other u p (owns k) _ (fun o ho hzo => ?_)]
      · exact hparx
      -- If it were, the child's back-pointer would name both fields.
      refine if hc : cls (target o') = cls (target o) then Or.inr fun hs => ?_ else Or.inl hc
      obtain ⟨-, hparo⟩ := (hw.own p o hp).resolve_left hzo
      have hsame : u.parW (⟨u.ownW p o⟩ : Ptr (target o)) =
          u.parW (⟨u.ownW x o'⟩ : Ptr (target o')) := by
        simp only [parW_eq]
        rw [hc, hs]
      rw [hparo, hparx] at hsame
      obtain ⟨hk, hraw, -⟩ := owner_unique hp hxold hsame
      exact hxne.elim (· hk.symm) (· hraw.symm)

/-- Clearing own fields leaves every data field of a live object alone. -/
theorem get_clearOwns (u : OwnStore K) {k k' : K} (x : Ptr k) (q : Ptr k') (f : Field k')
    (hq : u.s.alive q = true) (hx : u.s.alive x = true) :
    ((u.clearOwns x).s).get q f = u.s.get q f := by
  simp only [Store.get_eq]
  rw [alive_clearOwns u x q, ite_eq_left hq, ite_eq_left hq]
  congr 1
  funext i
  unfold readF
  obtain ⟨st, pars⟩ := u
  show ((st.modifyFld (cls k) _).tab (cls k')).fld.read _ = _
  by_cases hc : cls k' = cls k
  case neg => rw [tab_modifyFld_other st (cls k) (cls k') (fun e => hc e.symm) _]
  case pos =>
    have hfit := index_fit (K := K) f
    have hi := i.isLt
    rw [hc, tab_modifyFld_self st (cls k) (safe_clearOwnsAt _ _ fun o _ =>
      field_addr_ne_zero (k := k) (Store.slot_ne_zero_of_alive hx) (oindex_lt o))]
    refine read_fld_clearOwns_other (slotBase (slotWidth k) x.raw)
      (owns k) _ (fun o _ he => ?_) _
    -- One class: another slot, or the same slot, where the indices cannot meet.
    have ho := oindex_lt o
    obtain ⟨hs, hb1, hb2⟩ :=
      slot_eq_of_window (x := q) (p := x) (j := index f + i.val) (b := oindex o) (n := 1) hc
        (by omega) (by omega) (by unfold off; omega) (by unfold off; omega)
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := x) (q := q) hc hx hq hs
    obtain rfl : k = k' := kindIdx_inj hk
    exact oindex_ne (K := K) f o i.val hi (by omega)

/-- `free` kills the object it names. -/
theorem alive_free_self (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.free p).s.alive p = false := by
  by_cases ha : u.s.alive p = true
  case pos =>
    rw [free_eq ha, s_freeSlot, s_clearPars]
    exact (MemPrim.free_dead p).1
  case neg =>
    rw [free_eq_self (by simpa using ha)]
    simpa using ha

/-- `free` leaves every other object alive. -/
theorem alive_free (u : OwnStore K) {k k' : K} (q : Ptr k') (p : Ptr k)
    (hne : kindIdx k ≠ kindIdx k' ∨ p.raw ≠ q.raw) :
    (u.free q).s.alive p = u.s.alive p := by
  by_cases h : u.s.alive q = true
  case neg => rw [free_eq_self (by simpa using h)]
  case pos =>
    rw [free_eq h, s_freeSlot, alive_free_other q p hne, s_clearPars]

/-! ## The laws

What a user is told. Each one is about the definitions above, which are the ones that run.
-/

/-- An own-word write leaves every data field of a live object alone: a data field's words are
never an own field's word. -/
theorem get_setOwnW (u : OwnStore K) {k k' : K} (x : Ptr k) (o : Own k) (v : Nat) (q : Ptr k')
    (f : Field k') (hq : u.s.alive q = true) (hx : u.s.alive x = true) :
    (u.setOwnW x o v).s.get q f = u.s.get q f := by
  simp only [Store.get_eq]
  rw [alive_setOwnW u x o v q]
  by_cases hqa : u.s.alive q = true
  case neg => rw [ite_eq_right hqa, ite_eq_right hqa]
  case pos =>
  rw [ite_eq_left hqa, ite_eq_left hqa]
  congr 1
  funext i
  unfold readF
  by_cases hc : cls k' = cls k
  case neg => rw [tab_setOwnW_other u x o v (cls k') hc]
  case pos =>
    have htab : ((u.setOwnW x o v).s.tab (cls k)).fld
        = (u.s.tab (cls k)).fld.write (oaddr x o) v := by
      obtain ⟨st, pars⟩ := u
      show ((st.modifyFld (cls k) _).tab (cls k)).fld = _
      have h : (fun fld => writeOwnG fld x.raw o v) = fun fld => fld.write (oaddr x o) v :=
        funext fun m => writeOwnG_eq m _ o v
      rw [h, tab_modifyFld_self st (cls k)
        (safe_write (oaddr_ne_zero (Store.slot_ne_zero_of_alive hx) o) v)]
    rw [hc, htab, Mem.read_write_of_ne]
    -- One class: another slot, or the same slot, where the indices cannot meet.
    have hfit := index_fit (K := K) f
    have ho := oindex_lt o
    have hi := i.isLt
    intro he
    unfold oaddr at he
    obtain ⟨hs, hb1, hb2⟩ :=
      slot_eq_of_window (x := q) (p := x) (j := index f + i.val) (b := oindex o) (n := 1) hc
        (by omega) (by omega) (by unfold off; omega) (by unfold off; omega)
    obtain ⟨hk, hraw⟩ := eq_of_alive_same_slot (p := x) (q := q) hc hx hqa hs
    have hkk : k = k' := kindIdx_inj hk
    subst hkk
    exact oindex_ne (K := K) f o i.val hi (by omega)

/-- A data write touches no own field. -/
theorem child_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (x : Ptr k')
    (o : Own k') : (u.set p f v).child x o = u.child x o := by
  unfold child
  rw [s_set, alive_set u.s p f v x]
  by_cases hx : u.s.alive x = true
  case neg => rw [ite_eq_right hx, ite_eq_right hx]
  case pos =>
    rw [ite_eq_left hx, ite_eq_left hx, ownW_set u p f v x o hx]

/-- A data write touches no owner word. -/
theorem owned_set (u : OwnStore K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (u.set p f v).owned q = u.owned q := by
  unfold owned
  rw [parW_set]

/-- `put` fills the field it names, and that field reads the object back. -/
theorem child_put (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn : u.s.alive n) : (u.put n o c).child n o = .of c := by
  rw [put_eq]
  unfold child
  rw [alive_setPar, alive_setOwnW u n o c.raw n, ite_eq_left hn, ownW_setPar, ownW_setOwnW_self u n o c.raw]
  rfl

/-- After `take`, the field is empty. -/
theorem child_take (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.s.alive n) : (u.take n o).2.child n o = .nil := by
  by_cases hz : u.ownW n o = 0
  · -- The field was already empty, so `take` did nothing.
    rw [take_eq_self hz]
    unfold child
    rw [ite_eq_left hn, hz]
    rfl
  · rw [take_eq hz]
    unfold child
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 n, ite_eq_left hn, ownW_setPar, ownW_setOwnW_self u n o 0]
    rfl

/-- What `take` hands back is what the field held. -/
theorem take_fst (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (hn : u.s.alive n) :
    (u.take n o).1 = u.child n o := by
  unfold child
  rw [ite_eq_left hn]
  by_cases hz : u.ownW n o = 0
  · rw [take_eq_self hz, hz]; rfl
  · rw [take_eq hz]

/-- What a non-empty own field of a live object holds is alive: this is the invariant. -/
theorem alive_child (u : OwnStore K) (hw : OWf u) {k : K} (x : Ptr k) (o : Own k)
    (hx : u.s.alive x) (hz : u.ownW x o ≠ 0) :
    u.s.alive (⟨u.ownW x o⟩ : Ptr (target o)) = true := by
  rcases hw.own x o hx with h | ⟨h, -⟩
  · exact absurd h hz
  · exact h

/-! ### What `put` and `take` leave alone -/

/-- `put` does not change which objects are alive. -/
theorem alive_put (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') : (u.put n o c).s.alive q = u.s.alive q := by
  rw [put_eq, alive_setPar, alive_setOwnW u n o c.raw q]

/-- `take` does not change which objects are alive. -/
theorem alive_take (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') :
    (u.take n o).2.s.alive q = u.s.alive q := by
  by_cases h : u.ownW n o = 0
  case pos => rw [take_eq_self h]
  case neg =>
    rw [take_eq h]
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 q]

/-- `put` writes one own word, so every live object's data fields read as before. -/
theorem get_put (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (f : Field k') (hq : u.s.alive q) (hn : u.s.alive n) :
    (u.put n o c).s.get q f = u.s.get q f := by
  rw [put_eq, s_setPar]
  exact get_setOwnW u n o c.raw q f hq hn

/-- `take` writes one own word, so every live object's data fields read as before. -/
theorem get_take (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k') (f : Field k')
    (hq : u.s.alive q) (hn : u.s.alive n) :
    (u.take n o).2.s.get q f = u.s.get q f := by
  by_cases h : u.ownW n o = 0
  case pos => rw [take_eq_self h]
  case neg =>
    rw [take_eq h]
    simp only
    rw [s_setPar]
    exact get_setOwnW u n o 0 q f hq hn

/-- Two own fields of live objects are the same field, or their words are different words. -/
theorem own_ne (u : OwnStore K) {k k' : K} {x : Ptr k} {y : Ptr k'} {o : Own k} {o' : Own k'}
    (hx : u.s.alive x = true) (hy : u.s.alive y = true)
    (hne : kindIdx k' ≠ kindIdx k ∨ y.raw ≠ x.raw ∨ oindex o' ≠ oindex o) :
    cls k' ≠ cls k ∨ oaddr y o' ≠ oaddr x o := by
  by_cases hc : cls k' = cls k
  case neg => exact Or.inl hc
  case pos =>
    refine Or.inr (fun ha => ?_)
    obtain ⟨hk, hraw, hidx⟩ := owner_unique hy hx (code_eq_of_addr (K := K) hc ha)
    rcases hne with h | h | h
    · exact h hk
    · exact h hraw
    · exact h hidx

/-- `put` fills one own field; every other own field of a live object reads as before. -/
theorem child_put_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (x : Ptr k') (o' : Own k') (hx : u.s.alive x) (hn : u.s.alive n)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.put n o c).child x o' = u.child x o' := by
  rw [put_eq]
  unfold child
  rw [alive_setPar, alive_setOwnW u n o c.raw x, ite_eq_left hx, ite_eq_left hx, ownW_setPar, ownW_setOwnW_other u n o c.raw x o' (own_ne u hn hx hne)]

/-- `take` empties one own field; every other own field of a live object reads as before. -/
theorem child_take_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (x : Ptr k')
    (o' : Own k') (hx : u.s.alive x) (hn : u.s.alive n)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ n.raw ∨ oindex o' ≠ oindex o) :
    (u.take n o).2.child x o' = u.child x o' := by
  by_cases h : u.ownW n o = 0
  case pos => rw [take_eq_self h]
  case neg =>
    rw [take_eq h]
    unfold child
    simp only
    rw [alive_setPar, alive_setOwnW u n o 0 x, ite_eq_left hx, ite_eq_left hx, ownW_setPar, ownW_setOwnW_other u n o 0 x o' (own_ne u hn hx hne)]

/-- `put` gives one object an owner; every other object's owner word reads as before. -/
theorem owned_put_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (q : Ptr k') (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf c.raw) :
    (u.put n o c).owned q = u.owned q := by
  unfold owned
  rw [put_eq, parW_setPar_other (u.setOwnW n o c.raw) (target o) k' c.raw _ q hne,
    parW_setOwnW]

/-- `take` takes one object's owner away; every other object's owner word reads as before. -/
theorem owned_take_other (u : OwnStore K) {k k' : K} (n : Ptr k) (o : Own k) (q : Ptr k')
    (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW n o)) :
    (u.take n o).2.owned q = u.owned q := by
  unfold owned
  by_cases h : u.ownW n o = 0
  case pos => rw [take_eq_self h]
  case neg =>
    rw [take_eq h]
    simp only
    rw [parW_setPar_other (u.setOwnW n o 0) (target o) k' (u.ownW n o) _ q hne,
      parW_setOwnW]

/-- `put` gives `c` an owner: the code of a live object's own field is not `0`. -/
theorem owned_put_self (u : OwnStore K) (hw : Wf u.s) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.s.alive n = true) (c : Ptr (target o)) : (u.put n o c).owned c = true := by
  unfold owned
  rw [put_eq, parW_setPar_self (u.setOwnW n o c.raw) (target o) c _]
  simpa using ownerCode_ne_zero hw o hn

/-- After `take`, what it held has no owner. -/
theorem owned_take_self (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (hz : u.ownW n o ≠ 0) :
    (u.take n o).2.owned (⟨u.ownW n o⟩ : Ptr (target o)) = false := by
  unfold owned
  rw [take_eq hz]
  simp only
  rw [parW_setPar_self (u.setOwnW n o 0) (target o) (⟨u.ownW n o⟩ : Ptr (target o)) _]
  simp

/-! ### What `alloc` and `free` leave alone -/

theorem alive_alloc (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') : (u.alloc k init).2.s.alive q = (u.s.alloc k init).2.alive q := by
  rw [alloc_eq, alive_setPar]
  exact alive_clearOwns ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1 q

/-- The new object has no owner. -/
theorem owned_alloc_self (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.owned (u.alloc k init).1 = false := by
  unfold owned
  rw [alloc_eq]
  simp only
  rw [parW_setPar_self _ k (u.s.alloc k init).1 0]
  simp

/-- Every own field of the new object is empty. -/
theorem child_alloc_self (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f)
    (o : Own k) : (u.alloc k init).2.child (u.alloc k init).1 o = .nil := by
  unfold child
  rw [alloc_eq]
  simp only
  rw [ownW_setPar,
    ownW_clearOwns_self ⟨(u.s.alloc k init).2, u.pars⟩ (u.s.alloc k init).1 o]
  split <;> rfl

/-- `alloc` writes the new object's own words and owner word only. -/
theorem child_alloc_other (u : OwnStore K) (hw : OWf u) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (x : Ptr k') (o' : Own k') (hx : u.s.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ ((u.s.alloc k init).1).raw) :
    (u.alloc k init).2.child x o' = u.child x o' := by
  unfold child
  rw [alive_alloc u k init x, alive_alloc_other hw.store k init x hne,
    ownW_alloc_other u hw k init x o' hx]

/-- `alloc` clears the new object's owner word and no other. -/
theorem owned_alloc_other (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k')
    (hne : cls k' ≠ cls k ∨ slotOf q.raw ≠ slotOf ((u.s.alloc k init).1).raw) :
    (u.alloc k init).2.owned q = u.owned q := by
  unfold owned
  rw [alloc_eq]
  simp only
  rw [parW_setPar_other _ k k' ((u.s.alloc k init).1).raw 0 q hne, parW_clearOwns]
  rfl

/-- `free` leaves every other object's own fields alone. -/
theorem child_free_other (u : OwnStore K) {k k' : K} (p : Ptr k) (x : Ptr k')
    (o' : Own k') (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) :
    (u.free p).child x o' = u.child x o' := by
  by_cases h : u.s.alive p = true
  case neg => rw [free_eq_self (by simpa using h)]
  case pos =>
    unfold child
    rw [free_eq h]
    rw [ownW_freeSlot _ p x o', ownW_clearPars, s_freeSlot, alive_free_other p x hne, s_clearPars]

/-- `free` clears the owner words of what the freed object held, and no others. -/
theorem owned_free_other (u : OwnStore K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : ∀ o : Own k, u.ownW p o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.ownW p o))) :
    (u.free p).owned q = u.owned q := by
  unfold owned
  by_cases h : u.s.alive p = true
  case neg => rw [free_eq_self (by simpa using h)]
  case pos =>
    rw [free_eq h, parW_freeSlot, parW_clearPars_other u p (owns k) q (fun o _ hz => hne o hz)]

/-! ### The conditions in the words a user reads

`put`, `take` and `free` are asked for their conditions as facts about `owned` and `child`, which
are what a user has; the proofs above are about the words those read.
-/

theorem parW_eq_zero (u : OwnStore K) {k : K} (p : Ptr k) (h : u.owned p = false) :
    u.parW p = 0 := by
  unfold owned at h
  simpa using h

theorem ownW_eq_zero (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (hn : u.s.alive n)
    (h : u.child n o = Ptr?.nil) : u.ownW n o = 0 := by
  unfold child at h
  rw [ite_eq_left hn] at h
  exact congrArg Ptr?.raw h

/-- `owf_put` with the conditions as a user states them. -/
theorem owf_put' {u : OwnStore K} (hw : OWf u) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn : u.s.alive n) (hc : u.s.alive c) (hc0 : u.owned c = false)
    (he : u.child n o = Ptr?.nil) : OWf (u.put n o c) :=
  owf_put hw n o c hn hc (parW_eq_zero u c hc0) (ownW_eq_zero u n o hn he)

/-- `owf_free` with the condition as a user states it. -/
theorem owf_free' {u : OwnStore K} (hw : OWf u) {k : K} (p : Ptr k) (h : u.owned p = false) :
    OWf (u.free p) :=
  owf_free hw p (parW_eq_zero u p h)

/-! ### The heap

The heap is in the slot map `s`, and the back-pointer memories do not touch it. Its operations
leave every class's table and every back-pointer memory alone, so they keep the invariant, and the
owning operations below are built from writes to one class's table and to one back-pointer memory,
neither of which is the heap's entry.
-/

/-- The heap with `v` at address `a`. -/
@[inline] def heapWrite (u : OwnStore K) (a v : Nat) : OwnStore K :=
  match u with
  | ⟨s, pars⟩ => ⟨s.heapWrite a v, pars⟩

/-- A block of `n` words; see `Store.malloc`. -/
@[inline] def malloc (u : OwnStore K) (n : Nat) : Nat × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.malloc n with
    | (a, s') => (a, ⟨s', pars⟩)

/-- A block that holds `ws`; see `Store.mallocWrite`. -/
@[inline] def mallocWrite (u : OwnStore K) (ws : Array Nat) : Nat × OwnStore K :=
  match u with
  | ⟨s, pars⟩ =>
    match s.mallocWrite ws with
    | (a, s') => (a, ⟨s', pars⟩)

/-- Everything the invariant reads is the tables of the classes and the back-pointer memories. -/
theorem owf_of_tabs {u u' : OwnStore K} (hs : ∀ c, u'.s.tab c = u.s.tab c)
    (hp : u'.pars = u.pars) (h : OWf u) : OWf u' := by
  have hal : ∀ {k : K} (x : Ptr k), u'.s.alive x = u.s.alive x := fun x => alive_of_tabs hs x
  have how : ∀ {k : K} (x : Ptr k) (o : Own k), u.s.alive x = true →
      u'.ownW x o = u.ownW x o := by
    intro k x o hx
    have h0 := oaddr_ne_zero (Store.slot_ne_zero_of_alive hx) o
    rw [ownW_eq, ownW_eq, ← read_fld_tab _ _ h0, ← read_fld_tab _ _ h0, hs]
  have hpw : ∀ {k : K} (x : Ptr k), u'.parW x = u.parW x := by
    intro k x; simp only [parW, par, hp]
  refine ⟨⟨fun c => by rw [hs]; exact h.store.tabs c⟩, ?_, ?_⟩
  · intro k x o hx
    rw [hal] at hx
    rw [how x o hx, hal, hpw]
    exact h.own x o hx
  · intro c s' hd
    rw [hs] at hd
    have := h.dead c s' hd
    simpa only [par, hp] using this

theorem owf_heapWrite {u : OwnStore K} (h : OWf u) (a v : Nat) : OWf (u.heapWrite a v) :=
  owf_of_tabs (u := u) (fun c => tab_heapWrite u.s a v c) rfl h

theorem owf_malloc {u : OwnStore K} (h : OWf u) (n : Nat) : OWf (u.malloc n).2 :=
  owf_of_tabs (u := u) (fun c => tab_malloc u.s n c) rfl h

theorem owf_mallocWrite {u : OwnStore K} (h : OWf u) (ws : Array Nat) : OWf (u.mallocWrite ws).2 :=
  owf_of_tabs (u := u) (fun c => tab_mallocWrite u.s ws c) rfl h

theorem malloc_fst (u : OwnStore K) (n : Nat) : (u.malloc n).1 = u.s.heapTop := by
  cases u; exact MemPrim.malloc_fst _ n

theorem mallocWrite_fst (u : OwnStore K) (ws : Array Nat) : (u.mallocWrite ws).1 = u.s.heapTop := by
  cases u; exact MemPrim.mallocWrite_fst _ ws

theorem heapTab_malloc (u : OwnStore K) (n : Nat) :
    (u.malloc n).2.s = (u.s.malloc n).2 := by
  cases u; rfl

theorem heapTab_mallocWrite (u : OwnStore K) (ws : Array Nat) :
    (u.mallocWrite ws).2.s = (u.s.mallocWrite ws).2 := by
  cases u; rfl

/-! The owning operations leave the heap's table alone. -/

theorem heapTab_setOwnW (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).s.heapTab = u.s.heapTab := by
  cases u; exact heapTab_modifyFld _ _ _

theorem heapTab_clearOwns (u : OwnStore K) {k : K} (x : Ptr k) :
    (u.clearOwns x).s.heapTab = u.s.heapTab := by
  cases u; exact heapTab_modifyFld _ _ _

theorem heapTab_setPar (u : OwnStore K) (k' : K) (w v : Nat) :
    (u.setPar k' w v).s.heapTab = u.s.heapTab := by
  cases u; rfl

theorem heapTab_allocW (u : OwnStore K) (k : K) (wr : Mem → Nat → Mem) :
    (u.allocW k wr).2.s.heapTab = u.s.heapTab := by
  obtain ⟨s, pars⟩ := u
  have h := MemPrim.heapTab_allocW s k (fun m base => clearOwnsAt (wr m base) base (owns k))
  show (match s.allocW k (fun m base => clearOwnsAt (wr m base) base (owns k)) with
    | (p, s') => (p, (⟨s', pars⟩ : OwnStore K))).2.s.heapTab = _
  revert h
  cases s.allocW k (fun m base => clearOwnsAt (wr m base) base (owns k))
  intro h; exact h

theorem heapTab_alloc (u : OwnStore K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).2.s.heapTab = u.s.heapTab := by
  cases u with
  | mk s pars =>
    show ((OwnStore.clearOwns ⟨(s.alloc k init).2, pars⟩ (s.alloc k init).1).setPar k _ 0).s.heapTab
      = _
    rw [heapTab_setPar, heapTab_clearOwns]
    exact MemPrim.heapTab_alloc _ k init

theorem heapTab_put (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    (u.put n o c).s.heapTab = u.s.heapTab := by
  rw [put, heapTab_setPar, heapTab_setOwnW]

theorem heapTab_take (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k) :
    (u.take n o).2.s.heapTab = u.s.heapTab := by
  unfold take
  dsimp only
  split
  · rfl
  · rw [heapTab_setPar, heapTab_setOwnW]

theorem heapTab_freeSlot (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.freeSlot p).s.heapTab = u.s.heapTab := by
  cases u; exact MemPrim.heapTab_free _ p

theorem heapTab_clearPars (u : OwnStore K) {k : K} (x : Ptr k) :
    ∀ (os : List (Own k)), (clearPars u x os).s.heapTab = u.s.heapTab
  | [] => rfl
  | o :: os => by
    simp only [clearPars]
    rw [heapTab_clearPars]
    split
    · rfl
    · exact heapTab_setPar _ _ _ _

theorem heapTab_free (u : OwnStore K) {k : K} (p : Ptr k) :
    (u.free p).s.heapTab = u.s.heapTab := by
  unfold free
  split
  · rw [heapTab_freeSlot, heapTab_clearPars]
  · rfl

theorem heapTab_set (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).s.heapTab = u.s.heapTab := by
  cases u; exact MemPrim.heapTab_set _ p f v

theorem heapTab_setA (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.setA p f v h).s.heapTab = u.s.heapTab := by
  cases u; exact MemPrim.heapTab_setA _ p f v h

theorem heapTab_modify (u : OwnStore K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    (u.modify p f g).s.heapTab = u.s.heapTab := by
  cases u; exact MemPrim.heapTab_modify _ p f g


end OwnStore

open OwnStore

/-! ## The owning slot map a user works with

An owning store that keeps the invariant. As for `MemMap`, there is no seal and no unsafe cast:
the store is the implementation, and each law below is the corresponding law above with its
hypotheses discharged by the invariant.
-/
structure OwnMap (K : Type) [OwnSchema K] where
  private mk ::
  private store : OwnStore K
  private wf : OWf store

namespace OwnMap

/-- An owning slot map with no objects. -/
def empty : OwnMap K := ⟨OwnStore.empty, owf_empty⟩

instance : Inhabited (OwnMap K) := ⟨empty⟩

/-- An owning slot map with no objects and room for the ones `caps` names: an entry `(k, n)` asks
for room for `n` objects of kind `k`'s size class, in the class's table and in its back-pointer
memory both.

It **is** `empty` (`withCapacity_eq_empty`), so every law below applies to it unchanged and
`own_tactic` discharges a condition about it the way it does for `empty`. -/
def withCapacity (caps : List (K × Nat)) : OwnMap K :=
  ⟨OwnStore.withCapacity caps, by rw [OwnStore.withCapacity_eq_empty]; exact owf_empty⟩

theorem mk_eq {a b : OwnStore K} (ha : OWf a) (hb : OWf b) (h : a = b) :
    (⟨a, ha⟩ : OwnMap K) = ⟨b, hb⟩ := by subst h; rfl

@[simp, own_facts] theorem withCapacity_eq_empty (caps : List (K × Nat)) :
    withCapacity caps = (empty : OwnMap K) :=
  mk_eq _ _ (OwnStore.withCapacity_eq_empty caps)

/-- Whether `p` points at a live object. -/
@[inline] def alive (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.store.alive p

/-- A data field of `p`; a dead pointer reads `dflt f`. -/
@[inline] def get (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) : Ty f := u.store.get p f

/-- A data field of a pointer that is alive: no liveness check at run time. The proof is an
`autoParam`, so a caller that holds one writes nothing and `own_tactic` finds it. -/
@[inline] def getA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (h : u.alive p := by own_tactic) : Ty f :=
  u.store.getA p f h

/-- The object in own field `o` of `x`; `nil` when the field is empty or `x` is dead. -/
@[inline] def child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) : Ptr? (target o) :=
  u.store.child x o

/-- `child` for a pointer that is alive: it does not test liveness. A walk down a chain of own
fields goes through this one, with `alive_childA` giving the next step's proof. -/
@[inline] def childA (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k)
    (h : u.alive x := by own_tactic) : Ptr? (target o) := u.store.childA x o h

/-- Whether some own field holds `p`. `free` asks for a proof that none does. -/
@[inline] def owned (u : OwnMap K) {k : K} (p : Ptr k) : Bool := u.store.owned p

/-- Test whether `p` is alive and, if it is, read its data field `f`: `live` is given the proof and
the value, `dead` runs otherwise. It is `alive` and then `getA`, which `visit_eq` says, with the
address worked out once. -/
@[inline] def visit {β : Type} (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (live : u.alive p → Ty f → β) (dead : Unit → β) : β :=
  u.store.visit p f live dead

/-- Two data fields of one object, read with one liveness check rather than one per field. It is
the pair of `get`s, which `get2_eq` says, so a dead pointer reads the two defaults. -/
@[inline] def get2 (u : OwnMap K) {k : K} (p : Ptr k) (f g : Field k) : Ty f × Ty g :=
  u.store.get2 p f g

/-- Write a data field. Writing through a dead pointer changes nothing.

Each operation below takes the store out of the record first, so that the write is in place. -/
@[inline] def set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.set p f v, owf_set h p f v⟩

/-- `set` for a pointer that is alive: it does not check liveness at run time. -/
@[inline] def setA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p := by own_tactic) : OwnMap K :=
  match u with
  | ⟨st, hw⟩ => ⟨st.setA p f v h, owf_setA hw p f v h⟩

/-- Change one data field: the read and the write back share one liveness check. It is the `set`
of the `get`, which `modify_eq` says, so a dead pointer changes nothing. -/
@[inline] def modify (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.modify p f g, owf_modify h p f g⟩

/-- A new object with the given data fields, empty own fields and no owner. -/
@[inline] def alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    Alloced (Ptr k) (OwnMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.allocW k fun m base => initFields (K := K) m base init (fields k)
    ⟨r.1, ⟨r.2, owf_allocW h k _ ⟨init, fun _ _ => rfl⟩⟩⟩

/-- A new object whose field words `wr` writes, with empty own fields and no owner.
`WritesFields` says `wr` writes what `alloc` writes, so this is `alloc` (`allocW_eq`), and
`slot_schema` passes the straight line of one write per field that a kind's `new` uses. -/
@[inline] def allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    Alloced (Ptr k) (OwnMap K) :=
  match u with
  | ⟨st, hs⟩ =>
    let r := st.allocW k wr
    ⟨r.1, ⟨r.2, owf_allocW hs k wr h⟩⟩

theorem allocW_eq (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    u.allocW k wr h = u.alloc k init := by
  have hwr : wr = fun m base => initFields (K := K) m base init (fields k) := by
    funext m base; exact hi m base
  subst hwr; rfl

/-- `alloc` runs the one pass `allocW` runs; this is what it allocates, in the three steps the laws
are proved about: allocate, empty the own fields, clear the back-pointer. -/
theorem alloc_def (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    u.alloc k init =
      ⟨(u.store.alloc k init).1, ⟨(u.store.alloc k init).2, owf_alloc u.wf k init⟩⟩ := by
  obtain ⟨st, hs⟩ := u
  have key : ∀ (a b : Ptr k × OwnStore K) (_ : a = b) (ha : OWf a.2) (hb : OWf b.2),
      (⟨a.1, ⟨a.2, ha⟩⟩ : Alloced (Ptr k) (OwnMap K)) = ⟨b.1, ⟨b.2, hb⟩⟩ := by
    intro a b e ha hb; subst e; rfl
  exact key _ _ (OwnStore.allocW_eq st k init _ (fun _ _ => rfl) hs) _ _

theorem ptr_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).ptr = (u.store.s.alloc k init).1 := by
  rw [alloc_def]
  show (u.store.alloc k init).1 = _
  rw [OwnStore.alloc_eq]

/-! ## Two objects that are not the same object

The laws that say an operation left something alone need to know the something is not what the
operation touched. `Distinct` is that, in the form the two ways a user's code gets it fit: two
kinds with different kind numbers never share an object, and a freshly allocated object is not
one that was alive. `OwnNe` is the same for a pair of own fields.
-/

/-- Two pointers that never name one object: either their kinds are different, or their raw
values are. -/
def Distinct {k k' : K} (p : Ptr k) (q : Ptr k') : Prop :=
  kindIdx k ≠ kindIdx k' ∨ p.raw ≠ q.raw

/-- Two own fields that are not the same field of the same object. -/
def OwnNe {k k' : K} (x : Ptr k) (o : Own k) (y : Ptr k') (o' : Own k') : Prop :=
  Distinct x y ∨ oindex o ≠ oindex o'

theorem Distinct.symm {k k' : K} {p : Ptr k} {q : Ptr k'} (h : Distinct p q) : Distinct q p := by
  rcases h with h | h
  · exact Or.inl (fun e => h e.symm)
  · exact Or.inr (fun e => h e.symm)

/-- Pointers to kinds with different kind numbers are distinct, whatever they hold. -/
@[own_facts] theorem distinct_kind {k k' : K} (p : Ptr k) (q : Ptr k')
    (h : kindIdx k ≠ kindIdx k') : Distinct p q = True :=
  eq_true (Or.inl h)

/-- A live object is not the one a claim is about to hand out. -/
@[own_facts high] theorem distinct_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (h : u.alive q) : Distinct q (u.alloc k init).ptr = True := by
  refine eq_true ?_
  rw [ptr_alloc u k init]
  exact OwnStore.ne_alloc_of_alive u.store u.wf k init q h

@[own_facts high] theorem distinct_alloc' (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (h : u.alive q) : Distinct (u.alloc k init).ptr q = True :=
  eq_true (Distinct.symm (of_eq_true (distinct_alloc u k init q h)))

@[own_facts high] theorem distinct_allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) {k' : K} (q : Ptr k') (h : u.alive q) :
    Distinct q (u.allocW k wr hw).ptr = True :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact distinct_alloc u k init q h

@[own_facts high] theorem distinct_allocW' (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) {k' : K} (q : Ptr k') (h : u.alive q) :
    Distinct (u.allocW k wr hw).ptr q = True :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact distinct_alloc' u k init q h

@[own_facts] theorem ownNe_of_distinct {k k' : K} (x : Ptr k) (o : Own k) (y : Ptr k')
    (o' : Own k') (h : Distinct x y) : OwnNe x o y o' = True :=
  eq_true (Or.inl h)

@[own_facts] theorem ownNe_of_index {k k' : K} (x : Ptr k) (o : Own k) (y : Ptr k')
    (o' : Own k') (h : oindex o ≠ oindex o') : OwnNe x o y o' = True :=
  eq_true (Or.inr h)

/-- Two live pointers that are distinct are not in the same slot of the same class, which is the
form the frame laws of the back-pointer memories need. -/
theorem slot_ne (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (hp : u.alive p)
    (hq : u.alive q) (hne : Distinct p q) :
    cls k ≠ cls k' ∨ slotOf p.raw ≠ slotOf q.raw := by
  by_cases hc : cls k = cls k'
  case neg => exact Or.inl hc
  case pos =>
    refine Or.inr (fun hs => ?_)
    obtain ⟨hk, hraw⟩ :=
      eq_of_alive_same_slot (p := p) (q := q) hc.symm (show u.store.s.alive p = true from hp)
        (show u.store.s.alive q = true from hq) hs.symm
    rcases hne with h | h
    · exact h hk
    · exact h hraw

/-! ## What a data write and an allocation leave alone -/

@[own_facts] theorem alive_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).alive q = u.alive q :=
  MemPrim.alive_set u.store.s p f v q

/-- A write that skips the check writes what `set` writes. -/
@[own_facts] theorem setA_eq_set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : u.setA p f v h = u.set p f v :=
  mk_eq _ _ (OwnStore.setA_eq_set u.store p f v h)

/-- One liveness check for a read and a write does what `set` of `get` does. -/
@[own_facts] theorem modify_eq (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (g : Ty f → Ty f) : u.modify p f g = u.set p f (g (u.get p f)) :=
  mk_eq _ _ (OwnStore.modify_eq u.store p f g)

/-- An allocation leaves every object that is alive alive: the slot it took was dead. -/
@[own_facts] theorem alive_alloc (u : OwnMap K) (k' : K) (init : (f : Field k') → Ty f)
    {k : K} (q : Ptr k) (h : u.alive q) : (u.alloc k' init).store.alive q = true := by
  rw [alloc_def]
  show (u.store.alloc k' init).2.s.alive q = true
  rw [OwnStore.alive_alloc u.store k' init q,
    alive_alloc_other u.wf.store k' init q
      (OwnStore.ne_alloc_of_alive u.store u.wf k' init q h)]
  exact h

/-- The same of `allocW`, which is the form a generated `new` has. -/
@[own_facts] theorem alive_allocW (u : OwnMap K) (k' : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k' wr) {k : K} (q : Ptr k) (h : u.alive q) :
    (u.allocW k' wr hw).store.alive q = true :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k' wr hw init hi]
    exact alive_alloc u k' init q h

/-- The new object is alive. -/
@[own_facts high] theorem alive_alloc_self (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.alive (u.alloc k init).ptr = true := by
  rw [alloc_def]
  show (u.store.alloc k init).2.s.alive _ = true
  rw [OwnStore.alive_alloc u.store k init]
  exact (MemPrim.alloc_fresh u.wf.store k init).1

/-- Nothing owns the new object. -/
@[own_facts high] theorem owned_alloc_self (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.owned (u.alloc k init).ptr = false := by
  rw [alloc_def] at *
  exact OwnStore.owned_alloc_self u.store k init

/-- Every own field of the new object is empty. -/
@[own_facts high] theorem child_alloc_self (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f)
    (o : Own k) : (u.alloc k init).store.child (u.alloc k init).ptr o = Ptr?.nil := by
  rw [alloc_def] at *
  exact OwnStore.child_alloc_self u.store k init o

@[own_facts high] theorem alive_allocW_self (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) : (u.allocW k wr hw).store.alive (u.allocW k wr hw).ptr = true :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact alive_alloc_self u k init

@[own_facts high] theorem owned_allocW_self (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) : (u.allocW k wr hw).store.owned (u.allocW k wr hw).ptr = false :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact owned_alloc_self u k init

@[own_facts high] theorem child_allocW_self (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) (o : Own k) :
    (u.allocW k wr hw).store.child (u.allocW k wr hw).ptr o = Ptr?.nil :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact child_alloc_self u k init o

/-- Allocating an object of another kind leaves a pointer's liveness alone, with no condition on
the pointer: two kinds with different kind numbers never share a slot. -/
theorem alive_alloc_kind_ne (u : OwnMap K) (k' : K) (init : (f : Field k') → Ty f)
    {k : K} (p : Ptr k) (h : kindIdx k ≠ kindIdx k') :
    (u.alloc k' init).store.alive p = u.alive p := by
  rw [alloc_def]
  show (u.store.alloc k' init).2.s.alive p = u.store.s.alive p
  rw [OwnStore.alive_alloc u.store k' init p]
  exact ((MemPrim.alloc_fresh u.wf.store k' init).2.2.2 p (Or.inl h)).1

/-- The same of `allocW`, which is the form a generated `new` has. -/
theorem alive_allocW_kind_ne (u : OwnMap K) (k' : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k' wr) {k : K} (p : Ptr k) (h : kindIdx k ≠ kindIdx k') :
    (u.allocW k' wr hw).store.alive p = u.alive p :=
  -- The field values stay inside the proof: naming them in the goal would make `hw` their
  -- `Exists.intro`, which is `WritesFields` only up to unfolding it.
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k' wr hw init hi]
    exact alive_alloc_kind_ne u k' init p h

theorem child_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (x : Ptr k') (o' : Own k') (hx : u.alive x)
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ ((u.alloc k init).ptr).raw) :
    (u.alloc k init).store.child x o' = u.child x o' := by
  rw [alloc_def] at *
  exact OwnStore.child_alloc_other u.store u.wf k init x o' hx hne

/-- An allocation writes the new object's words only, so an object that was alive keeps its own
fields. -/
@[own_facts] theorem child_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (x : Ptr k') (o' : Own k') (hx : u.alive x) :
    (u.alloc k init).store.child x o' = u.child x o' :=
  child_alloc_other u k init x o' hx
    (by rw [ptr_alloc u k init]; exact OwnStore.ne_alloc_of_alive u.store u.wf k init x hx)

@[own_facts] theorem child_allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) {k' : K} (x : Ptr k') (o' : Own k') (hx : u.alive x) :
    (u.allocW k wr hw).store.child x o' = u.child x o' :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact child_alloc u k init x o' hx

theorem owned_alloc_other (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) {k' : K}
    (q : Ptr k') (hne : cls k' ≠ cls k ∨ slotOf q.raw ≠ slotOf ((u.alloc k init).ptr).raw) :
    (u.alloc k init).store.owned q = u.owned q := by
  rw [alloc_def] at *
  exact OwnStore.owned_alloc_other u.store k init q hne

/-- The same, for an object that is alive: it is not in the slot the claim took. -/
@[own_facts] theorem owned_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (q : Ptr k') (hq : u.alive q) : (u.alloc k init).store.owned q = u.owned q := by
  refine owned_alloc_other u k init q ?_
  rw [ptr_alloc u k init]
  exact OwnStore.slot_ne_alloc_of_alive u.store u.wf k init q hq

@[own_facts] theorem owned_allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem)
    (hw : WritesFields k wr) {k' : K} (q : Ptr k') (hq : u.alive q) :
    (u.allocW k wr hw).store.owned q = u.owned q :=
  Exists.elim hw fun init hi => by
    rw [allocW_eq u k wr hw init hi]; exact owned_alloc u k init q hq

/-! ## Reading an own field -/

@[own_facts] theorem childA_eq_child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k)
    (h : u.alive x) : u.childA x o h = u.child x o := by
  unfold childA child OwnStore.childA OwnStore.child
  rw [ite_eq_left (show u.store.s.alive x = true from h)]

/-- What a non-empty own field of a live object holds is alive. -/
theorem alive_child (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) {c : Ptr (target o)}
    (hx : u.alive x) (h : (u.child x o).toOption = some c) : u.alive c = true := by
  have hz : u.store.ownW x o ≠ 0 := by
    unfold child OwnStore.child at h
    rw [ite_eq_left (show u.store.s.alive x = true from hx)] at h
    unfold Ptr?.toOption at h
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      intro e
      rw [e] at hne
      exact hne rfl
  have hal := OwnStore.alive_child u.store u.wf x o hx hz
  unfold child OwnStore.child at h
  rw [ite_eq_left (show u.store.s.alive x = true from hx)] at h
  unfold Ptr?.toOption at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact hal

/-- What an own field of a live object holds is alive, without the `Option`: this is what lets a
walk down a chain of own fields allocate nothing and check nothing. -/
@[own_facts] theorem alive_childA (u : OwnMap K) {k : K} (x : Ptr k) (o : Own k) (hx : u.alive x)
    (h : (u.child x o).raw ≠ 0) :
    u.alive (⟨(u.child x o).raw⟩ : Ptr (target o)) = true := by
  refine OwnMap.alive_child u x o (c := ⟨(u.child x o).raw⟩) hx ?_
  unfold Ptr?.toOption
  rw [ite_eq_right (by simpa using h)]

/-! ## `put`, `take` and `free`: the three forms

Each operation that cannot run under every condition comes in three forms, as `a[i]`, `a[i]?` and
`a[i]!` do for an array: the plain one takes the conditions as proofs and tests nothing, the `?`
one tests them and answers `none`, and the `!` one tests them and panics, leaving the store as it
was. The proofs are `autoParam`s, so a caller that holds the facts writes nothing.
-/

/-- Put `c` in the own field `o` of `n`: `n` and `c` are alive, `c` has no owner, and the field is
empty. -/
@[inline] def put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n := by own_tactic) (hc : u.alive c := by own_tactic)
    (hc0 : u.owned c = false := by own_tactic)
    (he : u.child n o = Ptr?.nil := by own_tactic) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.put n o c, OwnStore.owf_put' h n o c hn hc hc0 he⟩

/-- Whether `put n o c` can run: `n` and `c` alive, `c` unowned, the field empty. -/
@[inline] def putOk (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) : Bool :=
  u.store.putOk n o c

theorem putOk_iff (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    u.putOk n o c = true ↔
      u.alive n ∧ u.alive c ∧ u.owned c = false ∧ u.child n o = Ptr?.nil := by
  rw [show u.putOk n o c = u.store.putOk n o c from rfl, OwnStore.putOk_iff]
  refine ⟨fun ⟨hn, hc, hp, hw⟩ => ⟨hn, hc, ?_, ?_⟩, fun ⟨hn, hc, hp, hw⟩ => ⟨hn, hc, ?_, ?_⟩⟩
  · show u.store.owned c = false
    unfold OwnStore.owned; simp [hp]
  · show u.store.child n o = Ptr?.nil
    unfold OwnStore.child; rw [ite_eq_left hn, hw]; rfl
  · exact OwnStore.parW_eq_zero u.store c hp
  · exact OwnStore.ownW_eq_zero u.store n o hn hw

/-- `put` when the four conditions hold, `none` when they do not. -/
@[inline] def put? (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    Option (OwnMap K) :=
  if h : u.putOk n o c then
    some (u.put n o c ((u.putOk_iff n o c).mp h).1 ((u.putOk_iff n o c).mp h).2.1
      ((u.putOk_iff n o c).mp h).2.2.1 ((u.putOk_iff n o c).mp h).2.2.2)
  else none

/-- `put` when the four conditions hold; otherwise it panics and the store is unchanged. -/
@[inline] def put! (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o)) :
    OwnMap K :=
  if h : u.putOk n o c then
    u.put n o c ((u.putOk_iff n o c).mp h).1 ((u.putOk_iff n o c).mp h).2.1
      ((u.putOk_iff n o c).mp h).2.2.1 ((u.putOk_iff n o c).mp h).2.2.2
  else
    have : Inhabited (OwnMap K) := ⟨u⟩
    panic! "FlatStore.OwnMap.put!: what is put is dead or owned, or the field is not empty"

/-- Empty the own field `o` of `n` and return what it held, which now has no owner. `n` is alive;
an empty field is not a failure, it is the `nil` that comes back. -/
@[inline] def take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.alive n := by own_tactic) : Taken (Ptr? (target o)) (OwnMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.take n o
    ⟨r.1, ⟨r.2, owf_take h n o hn⟩⟩

/-- `take` when `n` is alive, `none` when it is dead. -/
@[inline] def take? (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    Option (Taken (Ptr? (target o)) (OwnMap K)) :=
  if h : u.alive n then some (u.take n o h) else none

/-- `take` when `n` is alive; otherwise it panics and the store is unchanged. -/
@[inline] def take! (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    Taken (Ptr? (target o)) (OwnMap K) :=
  if h : u.alive n then u.take n o h
  else
    have : Inhabited (Taken (Ptr? (target o)) (OwnMap K)) := ⟨⟨Ptr?.nil, u⟩⟩
    panic! "FlatStore.OwnMap.take!: the object taken from is dead"

/-- Free `p`, which nothing owns. What its own fields held stays alive and loses its owner; a
dead pointer is left alone, so freeing twice does nothing the second time. -/
@[inline] def free (u : OwnMap K) {k : K} (p : Ptr k)
    (h : u.owned p = false := by own_tactic) : OwnMap K :=
  match u with
  | ⟨st, hw⟩ => ⟨st.free p, OwnStore.owf_free' hw p h⟩

/-- `free` when nothing owns `p`, `none` when something does. -/
@[inline] def free? (u : OwnMap K) {k : K} (p : Ptr k) : Option (OwnMap K) :=
  if h : u.owned p = false then some (u.free p h) else none

/-- `free` when nothing owns `p`; otherwise it panics and the store is unchanged. -/
@[inline] def free! (u : OwnMap K) {k : K} (p : Ptr k) : OwnMap K :=
  if h : u.owned p = false then u.free p h
  else
    have : Inhabited (OwnMap K) := ⟨u⟩
    panic! "FlatStore.OwnMap.free!: the object is owned, so its owner frees it"

/-! ### The tested forms are the proved one

Each `?` and `!` form runs the proved operation when its conditions hold, and leaves the store as
it was when they do not. The proofs the `?` form passes are not the caller's, but a proof is a
proof: the two terms are equal.
-/

theorem put?_eq_some (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hc0 : u.owned c = false)
    (he : u.child n o = Ptr?.nil) : u.put? n o c = some (u.put n o c hn hc hc0 he) := by
  have h : u.putOk n o c = true := (u.putOk_iff n o c).mpr ⟨hn, hc, hc0, he⟩
  rw [put?, dite_eq_left h]

theorem put?_eq_none (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (h : u.putOk n o c = false) : u.put? n o c = none := by
  rw [put?, dite_eq_right (by simp [h])]

theorem put!_eq_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hc0 : u.owned c = false)
    (he : u.child n o = Ptr?.nil) : u.put! n o c = u.put n o c hn hc hc0 he := by
  have h : u.putOk n o c = true := (u.putOk_iff n o c).mpr ⟨hn, hc, hc0, he⟩
  rw [put!, dite_eq_left h]

/-- When the conditions do not hold, `put!` panics and the store is the one it was given. -/
theorem put!_eq_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (h : u.putOk n o c = false) : u.put! n o c = u := by
  rw [put!, dite_eq_right (by simp [h])]
  rfl

theorem take?_eq_some (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    u.take? n o = some (u.take n o hn) := by
  rw [take?, dite_eq_left hn]

theorem take?_eq_none (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (h : u.alive n = false) :
    u.take? n o = none := by
  rw [take?, dite_eq_right (by simp [h])]

theorem take!_eq_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    u.take! n o = u.take n o hn := by
  rw [take!, dite_eq_left hn]

/-- When `n` is dead, `take!` panics and gives back `nil` and the store it was given. -/
theorem take!_eq_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (h : u.alive n = false) :
    u.take! n o = ⟨Ptr?.nil, u⟩ := by
  rw [take!, dite_eq_right (by simp [h])]
  rfl

theorem free?_eq_some (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = false) :
    u.free? p = some (u.free p h) := by
  rw [free?, dite_eq_left h]

theorem free?_eq_none (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = true) :
    u.free? p = none := by
  rw [free?, dite_eq_right (by simp [h])]

theorem free!_eq_free (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = false) :
    u.free! p = u.free p h := by
  rw [free!, dite_eq_left h]

/-- When something owns `p`, `free!` panics and the store is the one it was given. -/
theorem free!_eq_self (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = true) :
    u.free! p = u := by
  rw [free!, dite_eq_right (by simp [h])]
  rfl

/-! ### What `put` and `take` do and leave alone -/

@[own_facts] theorem alive_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn hc hc0 he) (q : Ptr k') :
    (u.put n o c hn hc hc0 he).alive q = u.alive q :=
  OwnStore.alive_put u.store n o c q

@[own_facts] theorem alive_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (hn)
    (q : Ptr k') : (u.take n o hn).store.alive q = u.alive q :=
  OwnStore.alive_take u.store n o q

/-- `put` fills the field it names. -/
@[own_facts high] theorem child_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn hc hc0 he) : (u.put n o c hn hc hc0 he).child n o = Ptr?.of c :=
  OwnStore.child_put u.store n o c hn

/-- `put` gives `c` an owner, so `free` leaves it alone. -/
@[own_facts high] theorem owned_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn hc hc0 he) : (u.put n o c hn hc hc0 he).owned c = true :=
  OwnStore.owned_put_self u.store u.wf.store n o hn c

/-- After `take`, the field is empty. -/
@[own_facts high] theorem child_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn) :
    (u.take n o hn).store.child n o = Ptr?.nil :=
  OwnStore.child_take u.store n o hn

/-- What `take` hands back is what the field held. -/
theorem taken_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    (u.take n o hn).taken = u.child n o :=
  OwnStore.take_fst u.store n o hn

/-- What `take` hands back is alive. -/
@[own_facts high] theorem alive_taken (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn)
    {c : Ptr (target o)} (hq : (u.take n o hn).taken.toOption = some c) :
    (u.take n o hn).store.alive c = true := by
  rw [alive_take u n o hn c]
  exact OwnMap.alive_child u n o hn (by rw [← taken_take u n o hn]; exact hq)

/-- What `take` hands back has no owner: that is what `take` is for. -/
@[own_facts high] theorem owned_taken (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn)
    {c : Ptr (target o)} (hq : (u.take n o hn).taken.toOption = some c) :
    (u.take n o hn).store.owned c = false := by
  rw [taken_take u n o hn] at hq
  have hc : c = (⟨u.store.ownW n o⟩ : Ptr (target o)) ∧ u.store.ownW n o ≠ 0 := by
    unfold child OwnStore.child Ptr?.toOption at hq
    rw [ite_eq_left (show u.store.s.alive n = true from hn)] at hq
    split at hq
    · exact absurd hq (by simp)
    · rename_i hne
      refine ⟨by simpa using hq.symm, fun e => hne (by simp [e])⟩
  rw [hc.1]
  exact OwnStore.owned_take_self u.store n o hc.2

/-- `put` fills one own field; every other own field of a live object reads as before. -/
@[own_facts] theorem child_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn hc hc0 he) (x : Ptr k') (o' : Own k') (hx : u.alive x)
    (hne : OwnNe x o' n o) :
    (u.put n o c hn hc hc0 he).child x o' = u.child x o' :=
  OwnStore.child_put_other u.store n o c x o' hx hn
    (by rcases hne with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))

/-- `take` empties one own field; every other own field of a live object reads as before. -/
@[own_facts] theorem child_take_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (hn)
    (x : Ptr k') (o' : Own k') (hx : u.alive x) (hne : OwnNe x o' n o) :
    (u.take n o hn).store.child x o' = u.child x o' :=
  OwnStore.child_take_other u.store n o x o' hx hn
    (by rcases hne with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))

/-- `put` gives one object an owner; every other live object's owner word reads as before. -/
@[own_facts] theorem owned_put_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (c : Ptr (target o)) (hn hc hc0 he) (q : Ptr k') (hq : u.alive q) (hne : Distinct q c) :
    (u.put n o c hn hc hc0 he).owned q = u.owned q :=
  OwnStore.owned_put_other u.store n o c q (slot_ne u q c hq hc hne)

theorem owned_take_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (hn) (q : Ptr k')
    (hne : cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.store.ownW n o)) :
    (u.take n o hn).store.owned q = u.owned q :=
  OwnStore.owned_take_other u.store n o q hne

/-- Two allocations that handed out the same pointer and left the same store are equal. -/
theorem alloced_eq {α : Type} (p : α) {a b : OwnMap K} (h : a.store = b.store) :
    (⟨p, a⟩ : Alloced α (OwnMap K)) = ⟨p, b⟩ :=
  congrArg (Alloced.mk p) (mk_eq a.wf b.wf h)

/-- An empty field has nothing to take: the store is the one that went in. -/
theorem take_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn)
    (hz : u.store.ownW n o = 0) : (u.take n o hn).store = u := by
  obtain ⟨st, hw⟩ := u
  exact mk_eq _ hw (by rw [OwnStore.take_eq_self hz])

/-- `take` takes one object's owner away; every other live object keeps the owner it had. -/
@[own_facts] theorem owned_take_other_live (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (hn)
    (q : Ptr k') (hq : u.alive q)
    (hne : ∀ c : Ptr (target o), (u.take n o hn).taken.toOption = some c → Distinct q c) :
    (u.take n o hn).store.owned q = u.owned q := by
  by_cases hz : u.store.ownW n o = 0
  · rw [take_self u n o hn hz]
  refine owned_take_other u n o hn q ?_
  have hal : u.store.s.alive (⟨u.store.ownW n o⟩ : Ptr (target o)) = true :=
    OwnStore.alive_child u.store u.wf n o hn hz
  refine slot_ne u q (⟨u.store.ownW n o⟩ : Ptr (target o)) hq hal (hne _ ?_)
  rw [taken_take u n o hn]
  unfold child OwnStore.child Ptr?.toOption
  rw [ite_eq_left (show u.store.s.alive n = true from hn)]
  simp [hz]

/-! ### `free` -/

/-- `free` kills the object it names. The plain store's law word for word: that nothing owns the
object is `free`'s own argument now rather than an extra hypothesis here. -/
theorem free_dead (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = false) :
    (u.free p h).alive p = false :=
  OwnStore.alive_free_self u.store p

/-- `free` leaves every other object alive. -/
theorem alive_free (u : OwnMap K) {k k' : K} (p : Ptr k) (h) (q : Ptr k')
    (hne : Distinct p q) : (u.free p h).alive q = u.alive q :=
  OwnStore.alive_free u.store p q
    (show kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw from Distinct.symm hne)

theorem child_free_other (u : OwnMap K) {k k' : K} (p : Ptr k) (h) (x : Ptr k') (o' : Own k')
    (hne : kindIdx k' ≠ kindIdx k ∨ x.raw ≠ p.raw) :
    (u.free p h).child x o' = u.child x o' :=
  OwnStore.child_free_other u.store p x o' hne

theorem owned_free_other (u : OwnMap K) {k k' : K} (p : Ptr k) (h) (q : Ptr k')
    (hne : ∀ o : Own k, u.store.ownW p o ≠ 0 →
      (cls k' ≠ cls (target o) ∨ slotOf q.raw ≠ slotOf (u.store.ownW p o))) :
    (u.free p h).owned q = u.owned q :=
  OwnStore.owned_free_other u.store p q hne

/-! ## `allocInto` and `freeAt`

Both are the pair of operations a user would write, with the conditions the second half needs
proved from the first: nothing between them can make the `put` or the `free` refuse.
-/

/-- Allocate an object and put it in the own field `o` of `n`, which is alive and whose field is
empty. -/
@[inline] def allocInto (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn : u.alive n := by own_tactic)
    (he : u.child n o = Ptr?.nil := by own_tactic) : Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.alloc (target o) init
  ⟨r.ptr, r.store.put n o r.ptr (alive_alloc u (target o) init n hn)
    (alive_alloc_self u (target o) init) (owned_alloc_self u (target o) init)
    (by rw [child_alloc u (target o) init n o hn]; exact he)⟩

/-- Whether `allocInto n o` can run: `n` alive and its field empty. -/
@[inline] def allocIntoOk (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) : Bool :=
  u.alive n && (u.child n o).raw == 0

theorem allocIntoOk_iff (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) :
    u.allocIntoOk n o = true ↔ u.alive n ∧ u.child n o = Ptr?.nil := by
  unfold allocIntoOk
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by cases e : u.child n o; simp only [e] at h2; simp [h2, Ptr?.nil]⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]; rfl⟩⟩

/-- `allocInto` when `n` is alive and its field empty, `none` when it is not. -/
@[inline] def allocInto? (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Option (Alloced (Ptr (target o)) (OwnMap K)) :=
  if h : u.allocIntoOk n o then
    some (u.allocInto n o init ((u.allocIntoOk_iff n o).mp h).1 ((u.allocIntoOk_iff n o).mp h).2)
  else none

/-- `allocInto` when `n` is alive and its field empty; otherwise it panics and the store is
unchanged. -/
@[inline] def allocInto! (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) : Alloced (Ptr (target o)) (OwnMap K) :=
  if h : u.allocIntoOk n o then
    u.allocInto n o init ((u.allocIntoOk_iff n o).mp h).1 ((u.allocIntoOk_iff n o).mp h).2
  else
    have : Inhabited (Alloced (Ptr (target o)) (OwnMap K)) := ⟨⟨⟨0⟩, u⟩⟩
    panic! "FlatStore.OwnMap.allocInto!: the object is dead or its field is not empty"

/-- Take the object out of the own field `o` of `n` and free it. -/
@[inline] def freeAt (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (hn : u.alive n := by own_tactic) : OwnMap K :=
  let r := u.take n o hn
  match hq : r.taken.toOption with
  | some c => r.store.free c (owned_taken u n o hn hq)
  | none => r.store

/-- `freeAt` when `n` is alive, `none` when it is dead. -/
@[inline] def freeAt? (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) : Option (OwnMap K) :=
  if h : u.alive n then some (u.freeAt n o h) else none

/-- `freeAt` when `n` is alive; otherwise it panics and the store is unchanged. -/
@[inline] def freeAt! (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) : OwnMap K :=
  if h : u.alive n then u.freeAt n o h
  else
    have : Inhabited (OwnMap K) := ⟨u⟩
    panic! "FlatStore.OwnMap.freeAt!: the object taken from is dead"

theorem allocInto?_eq_some (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn : u.alive n) (he : u.child n o = Ptr?.nil) :
    u.allocInto? n o init = some (u.allocInto n o init hn he) := by
  have h : u.allocIntoOk n o = true := (u.allocIntoOk_iff n o).mpr ⟨hn, he⟩
  rw [allocInto?, dite_eq_left h]

theorem allocInto?_eq_none (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (h : u.allocIntoOk n o = false) :
    u.allocInto? n o init = none := by
  rw [allocInto?, dite_eq_right (by simp [h])]

theorem allocInto!_eq_allocInto (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn : u.alive n) (he : u.child n o = Ptr?.nil) :
    u.allocInto! n o init = u.allocInto n o init hn he := by
  have h : u.allocIntoOk n o = true := (u.allocIntoOk_iff n o).mpr ⟨hn, he⟩
  rw [allocInto!, dite_eq_left h]

theorem freeAt?_eq_some (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    u.freeAt? n o = some (u.freeAt n o hn) := by
  rw [freeAt?, dite_eq_left hn]

theorem freeAt?_eq_none (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (h : u.alive n = false) :
    u.freeAt? n o = none := by
  rw [freeAt?, dite_eq_right (by simp [h])]

theorem freeAt!_eq_freeAt (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    u.freeAt! n o = u.freeAt n o hn := by
  rw [freeAt!, dite_eq_left hn]

/-- When `n` is dead, `freeAt!` panics and the store is the one it was given. -/
theorem freeAt!_eq_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (h : u.alive n = false) :
    u.freeAt! n o = u := by
  rw [freeAt!, dite_eq_right (by simp [h])]
  rfl

/-- `allocInto` is the allocation and then the `put`, which is what it is defined as. -/
theorem allocInto_ptr (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) :
    (u.allocInto n o init hn he).ptr = (u.alloc (target o) init).ptr := rfl

theorem allocInto_store (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) :
    (u.allocInto n o init hn he).store =
      (u.alloc (target o) init).store.put n o (u.alloc (target o) init).ptr
        (alive_alloc u (target o) init n hn) (alive_alloc_self u (target o) init)
        (owned_alloc_self u (target o) init)
        (by rw [child_alloc u (target o) init n o hn]; exact he) := rfl

/-- What `allocInto` allocates is not an object that was alive. -/
@[own_facts high] theorem distinct_allocInto (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (q : Ptr k') (h : u.alive q) :
    Distinct q (u.allocInto n o init hn he).ptr = True := by
  rw [allocInto_ptr]; exact distinct_alloc u (target o) init q h

@[own_facts high] theorem distinct_allocInto' (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (q : Ptr k') (h : u.alive q) :
    Distinct (u.allocInto n o init hn he).ptr q = True := by
  rw [allocInto_ptr]; exact distinct_alloc' u (target o) init q h

@[own_facts] theorem alive_allocInto (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (q : Ptr k') (h : u.alive q) :
    (u.allocInto n o init hn he).store.alive q = true := by
  rw [allocInto_store, alive_put]
  exact alive_alloc u (target o) init q h

@[own_facts high] theorem alive_allocInto_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) :
    (u.allocInto n o init hn he).store.alive (u.allocInto n o init hn he).ptr = true := by
  rw [allocInto_ptr, allocInto_store, alive_put]
  exact alive_alloc_self u (target o) init

/-- What `allocInto` allocates is owned by the object it was put in. -/
@[own_facts high] theorem owned_allocInto_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) :
    (u.allocInto n o init hn he).store.owned (u.allocInto n o init hn he).ptr = true := by
  rw [allocInto_ptr, allocInto_store, owned_put]

/-- Every own field of what `allocInto` allocates is empty. -/
@[own_facts high] theorem child_allocInto_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (o' : Own (target o)) :
    (u.allocInto n o init hn he).store.child (u.allocInto n o init hn he).ptr o' = Ptr?.nil := by
  rw [allocInto_ptr, allocInto_store,
    child_put_other (u.alloc (target o) init).store n o (u.alloc (target o) init).ptr _ _ _ _
      (u.alloc (target o) init).ptr o' (alive_alloc_self u (target o) init)
      (Or.inl (Distinct.symm (of_eq_true (distinct_alloc u (target o) init n hn))))]
  exact child_alloc_self u (target o) init o'

/-- The own field `allocInto` filled holds what it allocated. -/
@[own_facts high] theorem child_allocInto (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) :
    (u.allocInto n o init hn he).store.child n o = Ptr?.of (u.allocInto n o init hn he).ptr := by
  rw [allocInto_ptr, allocInto_store, child_put]

/-- Every other live object keeps its owner across an `allocInto`. -/
@[own_facts] theorem owned_allocInto (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (q : Ptr k') (hq : u.alive q)
    (hne : Distinct q (u.allocInto n o init hn he).ptr) :
    (u.allocInto n o init hn he).store.owned q = u.owned q := by
  rw [allocInto_ptr] at hne
  rw [allocInto_store,
    owned_put_other (u.alloc (target o) init).store n o (u.alloc (target o) init).ptr _ _ _ _
      q (alive_alloc u (target o) init q hq) hne]
  exact owned_alloc u (target o) init q hq

/-- Every other live object keeps its own fields across an `allocInto`. -/
@[own_facts] theorem child_allocInto_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (init : (f : Field (target o)) → Ty f) (hn he) (x : Ptr k') (o' : Own k')
    (hx : u.alive x) (hne : OwnNe x o' n o) :
    (u.allocInto n o init hn he).store.child x o' = u.child x o' := by
  rw [allocInto_store,
    child_put_other (u.alloc (target o) init).store n o (u.alloc (target o) init).ptr _ _ _ _
      x o' (alive_alloc u (target o) init x hx) hne]
  exact child_alloc u (target o) init x o' hx

/-! ### `allocInto` with the writes written out

`allocInto` initializes the new object by walking the schema's field list, as `alloc` does.
`allocIntoW` takes the straight line of writes instead, the way `allocW` does for `alloc`, which
is the form a generated `new` has — so a kind's `newIntoX` costs an `allocW` and a `put` and
nothing else.
-/

/-- Allocate an object by `wr`'s writes and put it in the own field `o` of `n`. -/
@[inline] def allocIntoW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn : u.alive n := by own_tactic)
    (he : u.child n o = Ptr?.nil := by own_tactic) : Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.allocW (target o) wr hw
  ⟨r.ptr, r.store.put n o r.ptr (alive_allocW u (target o) wr hw n hn)
    (alive_allocW_self u (target o) wr hw) (owned_allocW_self u (target o) wr hw)
    (by rw [child_allocW u (target o) wr hw n o hn]; exact he)⟩

theorem allocIntoW_ptr (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn he) :
    (u.allocIntoW n o wr hw hn he).ptr = (u.allocW (target o) wr hw).ptr := rfl

theorem allocIntoW_store (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn he) :
    (u.allocIntoW n o wr hw hn he).store =
      (u.allocW (target o) wr hw).store.put n o (u.allocW (target o) wr hw).ptr
        (alive_allocW u (target o) wr hw n hn) (alive_allocW_self u (target o) wr hw)
        (owned_allocW_self u (target o) wr hw)
        (by rw [child_allocW u (target o) wr hw n o hn]; exact he) := rfl

@[own_facts high] theorem distinct_allocIntoW (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (q : Ptr k')
    (h : u.alive q) : Distinct q (u.allocIntoW n o wr hw hn he).ptr = True := by
  rw [allocIntoW_ptr]; exact distinct_allocW u (target o) wr hw q h

@[own_facts high] theorem distinct_allocIntoW' (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (q : Ptr k')
    (h : u.alive q) : Distinct (u.allocIntoW n o wr hw hn he).ptr q = True := by
  rw [allocIntoW_ptr]; exact distinct_allocW' u (target o) wr hw q h

@[own_facts] theorem alive_allocIntoW (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (q : Ptr k')
    (h : u.alive q) : (u.allocIntoW n o wr hw hn he).store.alive q = true := by
  rw [allocIntoW_store, alive_put]
  exact alive_allocW u (target o) wr hw q h

@[own_facts high] theorem alive_allocIntoW_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) :
    (u.allocIntoW n o wr hw hn he).store.alive (u.allocIntoW n o wr hw hn he).ptr = true := by
  rw [allocIntoW_ptr, allocIntoW_store, alive_put]
  exact alive_allocW_self u (target o) wr hw

/-- What `allocIntoW` allocates is owned by the object it was put in. -/
@[own_facts high] theorem owned_allocIntoW_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) :
    (u.allocIntoW n o wr hw hn he).store.owned (u.allocIntoW n o wr hw hn he).ptr = true := by
  rw [allocIntoW_ptr, allocIntoW_store, owned_put]

/-- Every own field of what `allocIntoW` allocates is empty. -/
@[own_facts high] theorem child_allocIntoW_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (o' : Own (target o)) :
    (u.allocIntoW n o wr hw hn he).store.child (u.allocIntoW n o wr hw hn he).ptr o' = Ptr?.nil := by
  rw [allocIntoW_ptr, allocIntoW_store,
    child_put_other (u.allocW (target o) wr hw).store n o (u.allocW (target o) wr hw).ptr _ _ _ _
      (u.allocW (target o) wr hw).ptr o' (alive_allocW_self u (target o) wr hw)
      (Or.inl (Distinct.symm (of_eq_true (distinct_allocW u (target o) wr hw n hn))))]
  exact child_allocW_self u (target o) wr hw o'

/-- The own field `allocIntoW` filled holds what it allocated. -/
@[own_facts high] theorem child_allocIntoW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) :
    (u.allocIntoW n o wr hw hn he).store.child n o =
      Ptr?.of (u.allocIntoW n o wr hw hn he).ptr := by
  rw [allocIntoW_ptr, allocIntoW_store, child_put]

/-- Every other live object keeps its owner across an `allocIntoW`. -/
@[own_facts] theorem owned_allocIntoW (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (q : Ptr k')
    (hq : u.alive q) (hne : Distinct q (u.allocIntoW n o wr hw hn he).ptr) :
    (u.allocIntoW n o wr hw hn he).store.owned q = u.owned q := by
  rw [allocIntoW_ptr] at hne
  rw [allocIntoW_store,
    owned_put_other (u.allocW (target o) wr hw).store n o (u.allocW (target o) wr hw).ptr _ _ _ _
      q (alive_allocW u (target o) wr hw q hq) hne]
  exact owned_allocW u (target o) wr hw q hq

/-- Every other live object keeps its own fields across an `allocIntoW`. -/
@[own_facts] theorem child_allocIntoW_other (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn he) (x : Ptr k') (o' : Own k')
    (hx : u.alive x) (hne : OwnNe x o' n o) :
    (u.allocIntoW n o wr hw hn he).store.child x o' = u.child x o' := by
  rw [allocIntoW_store,
    child_put_other (u.allocW (target o) wr hw).store n o (u.allocW (target o) wr hw).ptr _ _ _ _
      x o' (alive_allocW u (target o) wr hw x hx) hne]
  exact child_allocW u (target o) wr hw x o' hx

/-! ## `allocOwning`: a new object that takes over one nothing owns

`allocInto` allocates a child into a parent that is already there. The mirror of it is this one:
the child is already there, with no owner, and what is allocated is the **parent** that takes it
over — which is the direction a chain or a tree built from the leaves up goes in. A push onto a
stack of cells is exactly it: the new cell owns the old root.

Like `allocInto` it is the pair of operations a user would write, with the conditions the `put`
needs proved from the allocation rather than asked for again: the new object is alive, nothing
owns it, and its own fields are empty, so the only facts left for the caller are the two about the
child.
-/

/-- Allocate an object whose own field `o` holds `child`, which is alive and has no owner. -/
@[inline] def allocOwning (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (hc : u.alive child := by own_tactic)
    (hc0 : u.owned child = false := by own_tactic) : Alloced (Ptr k) (OwnMap K) :=
  let r := u.alloc k init
  ⟨r.ptr, r.store.put r.ptr o child (alive_alloc_self u k init)
    (alive_alloc u k init child hc) ((owned_alloc u k init child hc).trans hc0)
    (child_alloc_self u k init o)⟩

/-- Whether `allocOwning` can run: the child is alive and has no owner. It is a condition on the
child alone, so the field it is about to go in does not come into it. -/
@[inline] def allocOwningOk (u : OwnMap K) {k : K} (child : Ptr k) : Bool :=
  u.alive child && !u.owned child

theorem allocOwningOk_iff (u : OwnMap K) {k : K} (child : Ptr k) :
    u.allocOwningOk child = true ↔ u.alive child ∧ u.owned child = false := by
  unfold allocOwningOk
  cases hv : u.alive child <;> cases ho : u.owned child <;> simp_all

/-- `allocOwning` when the child is alive and unowned, `none` when it is not. -/
@[inline] def allocOwning? (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) : Option (Alloced (Ptr k) (OwnMap K)) :=
  if h : u.allocOwningOk child then
    some (u.allocOwning k o child init ((u.allocOwningOk_iff child).mp h).1
      ((u.allocOwningOk_iff child).mp h).2)
  else none

/-- `allocOwning` when the child is alive and unowned; otherwise it panics and the store is
unchanged. -/
@[inline] def allocOwning! (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) : Alloced (Ptr k) (OwnMap K) :=
  if h : u.allocOwningOk child then
    u.allocOwning k o child init ((u.allocOwningOk_iff child).mp h).1
      ((u.allocOwningOk_iff child).mp h).2
  else
    have : Inhabited (Alloced (Ptr k) (OwnMap K)) := ⟨⟨⟨0⟩, u⟩⟩
    panic! "FlatStore.OwnMap.allocOwning!: what the new object would own is dead or already owned"

theorem allocOwning?_eq_some (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (hc : u.alive child) (hc0 : u.owned child = false) :
    u.allocOwning? k o child init = some (u.allocOwning k o child init hc hc0) := by
  have h : u.allocOwningOk child = true := (u.allocOwningOk_iff child).mpr ⟨hc, hc0⟩
  rw [allocOwning?, dite_eq_left h]

theorem allocOwning?_eq_none (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (h : u.allocOwningOk child = false) :
    u.allocOwning? k o child init = none := by
  rw [allocOwning?, dite_eq_right (by simp [h])]

theorem allocOwning!_eq_allocOwning (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (hc : u.alive child) (hc0 : u.owned child = false) :
    u.allocOwning! k o child init = u.allocOwning k o child init hc hc0 := by
  have h : u.allocOwningOk child = true := (u.allocOwningOk_iff child).mpr ⟨hc, hc0⟩
  rw [allocOwning!, dite_eq_left h]

/-- `allocOwning` is the allocation and then the `put`, which is what it is defined as. -/
theorem allocOwning_ptr (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).ptr = (u.alloc k init).ptr := rfl

theorem allocOwning_store (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).store =
      (u.alloc k init).store.put (u.alloc k init).ptr o child (alive_alloc_self u k init)
        (alive_alloc u k init child hc) ((owned_alloc u k init child hc).trans hc0)
        (child_alloc_self u k init o) := rfl

/-- What `allocOwning` allocates is not an object that was alive. -/
@[own_facts high] theorem distinct_allocOwning (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) {k' : K} (q : Ptr k')
    (h : u.alive q) : Distinct q (u.allocOwning k o child init hc hc0).ptr = True := by
  rw [allocOwning_ptr]; exact distinct_alloc u k init q h

@[own_facts high] theorem distinct_allocOwning' (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) {k' : K} (q : Ptr k')
    (h : u.alive q) : Distinct (u.allocOwning k o child init hc hc0).ptr q = True := by
  rw [allocOwning_ptr]; exact distinct_alloc' u k init q h

@[own_facts] theorem alive_allocOwning (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) {k' : K} (q : Ptr k')
    (h : u.alive q) : (u.allocOwning k o child init hc hc0).store.alive q = true := by
  rw [allocOwning_store, alive_put]
  exact alive_alloc u k init q h

@[own_facts high] theorem alive_allocOwning_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).store.alive
      (u.allocOwning k o child init hc hc0).ptr = true := by
  rw [allocOwning_ptr, allocOwning_store, alive_put]
  exact alive_alloc_self u k init

/-- Nothing owns what `allocOwning` allocates: it is the new root of what it took over, so it is
a handle its caller holds and the next `allocOwning` may hand to a parent of its own. -/
@[own_facts high] theorem owned_allocOwning_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).store.owned
      (u.allocOwning k o child init hc hc0).ptr = false := by
  rw [allocOwning_ptr, allocOwning_store,
    owned_put_other (u.alloc k init).store (u.alloc k init).ptr o child _ _ _ _
      (u.alloc k init).ptr (alive_alloc_self u k init)
      (of_eq_true (distinct_alloc' u k init child hc))]
  exact owned_alloc_self u k init

/-- The own field of the new object holds the child. -/
@[own_facts high] theorem child_allocOwning (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).store.child
      (u.allocOwning k o child init hc hc0).ptr o = Ptr?.of child := by
  rw [allocOwning_ptr, allocOwning_store, child_put]

/-- The child has an owner now, so `free` leaves it alone and the owner frees it. -/
@[own_facts high] theorem owned_allocOwning_child (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) :
    (u.allocOwning k o child init hc hc0).store.owned child = true := by
  rw [allocOwning_store, owned_put]

/-- Every **other** own field of the new object is empty: one `allocOwning` fills one field. The
condition is stated about the two fields rather than their indices, so that a caller discharges it
by `decide`; `own_tactic` closes it where the context holds it, as a `have` or a parameter, and
not otherwise. -/
@[own_facts high] theorem child_allocOwning_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) (o' : Own k)
    (hne : o' ≠ o) :
    (u.allocOwning k o child init hc hc0).store.child
      (u.allocOwning k o child init hc hc0).ptr o' = Ptr?.nil := by
  rw [allocOwning_ptr, allocOwning_store,
    child_put_other (u.alloc k init).store (u.alloc k init).ptr o child _ _ _ _
      (u.alloc k init).ptr o' (alive_alloc_self u k init)
      (Or.inr (fun h => hne (oindex_inj h)))]
  exact child_alloc_self u k init o'

/-- Every object other than the child keeps the owner it had: the one own word written is the new
object's. -/
@[own_facts] theorem owned_allocOwning (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) {k' : K} (q : Ptr k')
    (hq : u.alive q) (hne : Distinct q child) :
    (u.allocOwning k o child init hc hc0).store.owned q = u.owned q := by
  rw [allocOwning_store,
    owned_put_other (u.alloc k init).store (u.alloc k init).ptr o child _ _ _ _
      q (alive_alloc u k init q hq) hne]
  exact owned_alloc u k init q hq

/-- Every object that was alive keeps its own fields across an `allocOwning`. -/
@[own_facts] theorem child_allocOwning_other (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (init : (f : Field k) → Ty f) (hc hc0) {k' : K} (x : Ptr k')
    (o' : Own k') (hx : u.alive x) :
    (u.allocOwning k o child init hc hc0).store.child x o' = u.child x o' := by
  rw [allocOwning_store,
    child_put_other (u.alloc k init).store (u.alloc k init).ptr o child _ _ _ _
      x o' (alive_alloc u k init x hx)
      (Or.inl (of_eq_true (distinct_alloc u k init x hx)))]
  exact child_alloc u k init x o' hx

/-! ### `allocOwning` with the writes written out

As `allocIntoW` is to `allocInto`, so this is to `allocOwning`: the new object's field words are
written by a straight line of writes rather than by walking the schema's field list, which is the
form a generated `new` has — so a kind's `newOwningX` costs an `allocW` and a `put` and nothing
else.
-/

/-- Allocate an object by `wr`'s writes, whose own field `o` holds `child`. -/
@[inline] def allocOwningW (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc : u.alive child := by own_tactic)
    (hc0 : u.owned child = false := by own_tactic) : Alloced (Ptr k) (OwnMap K) :=
  let r := u.allocW k wr hw
  ⟨r.ptr, r.store.put r.ptr o child (alive_allocW_self u k wr hw)
    (alive_allocW u k wr hw child hc) ((owned_allocW u k wr hw child hc).trans hc0)
    (child_allocW_self u k wr hw o)⟩

theorem allocOwningW_ptr (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).ptr = (u.allocW k wr hw).ptr := rfl

theorem allocOwningW_store (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).store =
      (u.allocW k wr hw).store.put (u.allocW k wr hw).ptr o child
        (alive_allocW_self u k wr hw) (alive_allocW u k wr hw child hc)
        ((owned_allocW u k wr hw child hc).trans hc0)
        (child_allocW_self u k wr hw o) := rfl

@[own_facts high] theorem distinct_allocOwningW (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) {k' : K}
    (q : Ptr k') (h : u.alive q) :
    Distinct q (u.allocOwningW k o child wr hw hc hc0).ptr = True := by
  rw [allocOwningW_ptr]; exact distinct_allocW u k wr hw q h

@[own_facts high] theorem distinct_allocOwningW' (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) {k' : K}
    (q : Ptr k') (h : u.alive q) :
    Distinct (u.allocOwningW k o child wr hw hc hc0).ptr q = True := by
  rw [allocOwningW_ptr]; exact distinct_allocW' u k wr hw q h

@[own_facts] theorem alive_allocOwningW (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) {k' : K}
    (q : Ptr k') (h : u.alive q) :
    (u.allocOwningW k o child wr hw hc hc0).store.alive q = true := by
  rw [allocOwningW_store, alive_put]
  exact alive_allocW u k wr hw q h

@[own_facts high] theorem alive_allocOwningW_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).store.alive
      (u.allocOwningW k o child wr hw hc hc0).ptr = true := by
  rw [allocOwningW_ptr, allocOwningW_store, alive_put]
  exact alive_allocW_self u k wr hw

/-- Nothing owns what `allocOwningW` allocates. -/
@[own_facts high] theorem owned_allocOwningW_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).store.owned
      (u.allocOwningW k o child wr hw hc hc0).ptr = false := by
  rw [allocOwningW_ptr, allocOwningW_store,
    owned_put_other (u.allocW k wr hw).store (u.allocW k wr hw).ptr o child _ _ _ _
      (u.allocW k wr hw).ptr (alive_allocW_self u k wr hw)
      (of_eq_true (distinct_allocW' u k wr hw child hc))]
  exact owned_allocW_self u k wr hw

/-- The own field of the new object holds the child. -/
@[own_facts high] theorem child_allocOwningW (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).store.child
      (u.allocOwningW k o child wr hw hc hc0).ptr o = Ptr?.of child := by
  rw [allocOwningW_ptr, allocOwningW_store, child_put]

/-- The child has an owner now. -/
@[own_facts high] theorem owned_allocOwningW_child (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) :
    (u.allocOwningW k o child wr hw hc hc0).store.owned child = true := by
  rw [allocOwningW_store, owned_put]

/-- Every other own field of the new object is empty. -/
@[own_facts high] theorem child_allocOwningW_self (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0)
    (o' : Own k) (hne : o' ≠ o) :
    (u.allocOwningW k o child wr hw hc hc0).store.child
      (u.allocOwningW k o child wr hw hc hc0).ptr o' = Ptr?.nil := by
  rw [allocOwningW_ptr, allocOwningW_store,
    child_put_other (u.allocW k wr hw).store (u.allocW k wr hw).ptr o child _ _ _ _
      (u.allocW k wr hw).ptr o' (alive_allocW_self u k wr hw)
      (Or.inr (fun h => hne (oindex_inj h)))]
  exact child_allocW_self u k wr hw o'

/-- Every object other than the child keeps the owner it had. -/
@[own_facts] theorem owned_allocOwningW (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) {k' : K}
    (q : Ptr k') (hq : u.alive q) (hne : Distinct q child) :
    (u.allocOwningW k o child wr hw hc hc0).store.owned q = u.owned q := by
  rw [allocOwningW_store,
    owned_put_other (u.allocW k wr hw).store (u.allocW k wr hw).ptr o child _ _ _ _
      q (alive_allocW u k wr hw q hq) hne]
  exact owned_allocW u k wr hw q hq

/-- Every object that was alive keeps its own fields. -/
@[own_facts] theorem child_allocOwningW_other (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr : Mem → Nat → Mem) (hw : WritesFields k wr) (hc hc0) {k' : K}
    (x : Ptr k') (o' : Own k') (hx : u.alive x) :
    (u.allocOwningW k o child wr hw hc hc0).store.child x o' = u.child x o' := by
  rw [allocOwningW_store,
    child_put_other (u.allocW k wr hw).store (u.allocW k wr hw).ptr o child _ _ _ _
      x o' (alive_allocW u k wr hw x hx)
      (Or.inl (of_eq_true (distinct_allocW u k wr hw x hx)))]
  exact child_allocW u k wr hw x o' hx

/-! ## `pushOwnW`: a head insertion in one pass

The three operations a user writes to push an object onto the head of an own list — take the old
head out of the field, allocate the new object into the field, hang the old head under it — write
three words twice each. `pushOwnW` writes each once, in one allocation and three writes, and
`pushOwnW_eq` says it is those three operations with the allocation moved to the front.

`pushRefW` is that composition, written out, with its conditions discharged: it is what the
equality is against, and it is where the invariant of the one-pass operation comes from.
-/

/-- A pointer read at a kind the schema says is that kind reads the same. The own field a push
links the old head into is a field of the kind that is pushed, and that it targets the same kind
is what makes the list a list — but it is a fact about the schema, so the two types have to be
brought together by hand. -/
theorem alive_kind_eq {k k' : K} (h : k = k') (u : OwnMap K) (p : Ptr k) :
    u.alive (⟨p.raw⟩ : Ptr k') = u.alive p := by subst h; rfl

theorem owned_kind_eq {k k' : K} (h : k = k') (u : OwnMap K) (p : Ptr k) :
    u.owned (⟨p.raw⟩ : Ptr k') = u.owned p := by subst h; rfl

/-- An allocation leaves the field alone, so what a `take` after it hands back is what the field
held before it. -/
theorem taken_allocW_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn : u.alive n) (hn') :
    ((u.allocW (target o) wr hw).store.take n o hn').taken = u.child n o := by
  rw [taken_take _ n o hn', child_allocW u (target o) wr hw n o hn]

/-- What the field held is not what the allocation handed out: it was alive before it. -/
theorem distinct_allocW_child (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn : u.alive n)
    {c : Ptr (target o)} (hq : (u.child n o).toOption = some c) :
    Distinct (u.allocW (target o) wr hw).ptr c :=
  of_eq_true (distinct_allocW' u (target o) wr hw c (alive_child u n o hn hq))

/-- Nothing owns what the allocation handed out, after the `take` as before it. -/
theorem owned_allocW_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn : u.alive n) (hn') :
    ((u.allocW (target o) wr hw).store.take n o hn').store.owned
        (u.allocW (target o) wr hw).ptr = false := by
  refine (owned_take_other_live _ n o hn' _ (alive_allocW_self u (target o) wr hw) ?_).trans
    (owned_allocW_self u (target o) wr hw)
  intro c hc
  exact distinct_allocW_child u n o wr hw hn
    (by rw [← taken_allocW_take u n o wr hw hn hn']; exact hc)

/-- The three steps a one-pass push stands for: allocate the new object, take the old head out of
the field, link it under the new object, and put the new object in the field. -/
def pushRefW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr)
    (hn : u.alive n := by own_tactic) : Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.allocW (target o) wr hw
  let t := r.store.take n o
  ⟨r.ptr,
    match hq : (u.child n o).toOption with
    | none =>
      t.store.put n o r.ptr (by own_tactic) (by own_tactic)
        (owned_allocW_take u n o wr hw hn _) (by own_tactic)
    | some c =>
      (t.store.put r.ptr o' (⟨c.raw⟩ : Ptr (target o'))
        (by own_tactic)
        (by rw [alive_kind_eq htgt.symm]
            exact alive_taken r.store n o _
              (by rw [taken_allocW_take u n o wr hw hn]; exact hq))
        (by rw [owned_kind_eq htgt.symm]
            exact owned_taken r.store n o _
              (by rw [taken_allocW_take u n o wr hw hn]; exact hq))
        (by own_tactic)).put n o r.ptr (by own_tactic) (by own_tactic)
        ((owned_put_other t.store r.ptr o' (⟨c.raw⟩ : Ptr (target o')) _ _ _ _ r.ptr
            (by own_tactic)
            (Or.inr (by
              rcases distinct_allocW_child u n o wr hw hn hq with h | h
              · exact absurd rfl h
              · exact h))).trans (owned_allocW_take u n o wr hw hn _))
        (by own_tactic)⟩

/-- An allocation leaves every other own word alone. -/
theorem ownW_allocW (u : OwnMap K) (kc : K) (wr : Mem → Nat → Mem) (hw : WritesFields kc wr)
    {k' : K} (x : Ptr k') (o'' : Own k') (hx : u.alive x) :
    (u.store.allocW kc wr).2.ownW x o'' = u.store.ownW x o'' := by
  have h := child_allocW u kc wr hw x o'' hx
  have hx' : (u.allocW kc wr hw).store.alive x = true := alive_allocW u kc wr hw x hx
  unfold child OwnStore.child at h
  rw [ite_eq_left (show (u.allocW kc wr hw).store.store.s.alive x = true from hx'),
    ite_eq_left (show u.store.s.alive x = true from hx)] at h
  exact congrArg Ptr?.raw h

/-- The new object's own word is not the own word the push empties: the one is in the slot the
claim took, the other in a slot that is in use. -/
theorem own_ne_allocW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn : u.alive n) :
    cls (target o) ≠ cls k ∨
      OwnStore.oaddr (u.store.allocW (target o) wr).1 o' ≠ OwnStore.oaddr n o :=
  OwnStore.own_ne (u.allocW (target o) wr hw).store.store
    (show (u.allocW (target o) wr hw).store.store.s.alive n = true from
      alive_allocW u (target o) wr hw n hn)
    (show (u.allocW (target o) wr hw).store.store.s.alive
        (u.allocW (target o) wr hw).ptr = true from
      alive_allocW_self u (target o) wr hw)
    (by
      rcases of_eq_true (distinct_allocW' u (target o) wr hw n hn) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))

/-- The new object is not in the slot the old head sits in: the old head was alive before the
allocation, and the claim took a slot that was dead. This is what lets the push write the new
object's back-pointer before the old head's. -/
theorem slot_ne_allocW_child (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hn : u.alive n)
    {c : Ptr (target o)} (hq : (u.child n o).toOption = some c) :
    slotOf (u.store.allocW (target o) wr).1.raw ≠ slotOf c.raw := by
  rcases slot_ne (u.allocW (target o) wr hw).store (u.allocW (target o) wr hw).ptr c
      (alive_allocW_self u (target o) wr hw)
      (alive_allocW u (target o) wr hw c (alive_child u n o hn hq))
      (distinct_allocW_child u n o wr hw hn hq) with h | h
  · exact absurd rfl h
  · exact h

/-- The store the one pass leaves is the store the three steps leave. -/
theorem pushOwnW_store_eq (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr)
    (hn : u.alive n) :
    (u.store.pushOwnW n o o' wr).2 = (u.pushRefW n o o' htgt wr hw hn).store.store := by
  have hch : u.child n o = (⟨u.store.ownW n o⟩ : Ptr? (target o)) := by
    unfold child OwnStore.child
    rw [ite_eq_left (show u.store.s.alive n = true from hn)]
  have hch2 : (u.child n o).toOption
      = (if u.store.ownW n o = 0 then none else some (⟨u.store.ownW n o⟩ : Ptr (target o))) := by
    rw [hch]; unfold Ptr?.toOption; simp
  rw [OwnStore.pushOwnW_eq u.wf.store n o o' htgt wr
    (ownW_allocW u (target o) wr hw n o hn) (own_ne_allocW u n o o' wr hw hn)
    (fun hz => slot_ne_allocW_child u n o wr hw hn (by rw [hch2]; exact ite_eq_right hz))]
  unfold pushRefW
  by_cases hz : u.store.ownW n o = 0
  · simp only [hz, beq_self_eq_true, ite_true]
    split
    · rfl
    · rename_i c hq
      rw [hch2] at hq
      simp only [hz, ite_true] at hq
      exact absurd hq (by simp)
  · simp only [beq_iff_eq, hz, ite_false]
    split
    · rename_i hq
      rw [hch2] at hq
      simp only [hz, ite_false] at hq
      exact absurd hq (by simp)
    · rename_i c hq
      rw [hch2] at hq
      simp only [hz, ite_false, Option.some.injEq] at hq
      subst hq
      rfl

/-- Push a new object onto the head of the own list the field `o` of `n` starts: the object `wr`
writes goes in the field and takes the old head over in its own field `o'`, which targets the same
kind. The one condition is that `n` is alive; what the old head needs is the invariant's. -/
@[inline] def pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr)
    (hn : u.alive n := by own_tactic) : Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.store.pushOwnW n o o' wr
  ⟨r.1, ⟨r.2, by
    rw [pushOwnW_store_eq u n o o' htgt wr hw hn]
    exact (u.pushRefW n o o' htgt wr hw hn).store.wf⟩⟩

/-- The one pass is the three steps. Every law of a push is a law of `pushRefW`, which is a law of
the allocation, the `take` and the two `put`s it is made of. -/
theorem pushOwnW_eq (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr : Mem → Nat → Mem) (hw : WritesFields (target o) wr)
    (hn : u.alive n) :
    u.pushOwnW n o o' htgt wr hw hn = u.pushRefW n o o' htgt wr hw hn := by
  have h := pushOwnW_store_eq u n o o' htgt wr hw hn
  have hp : (u.store.pushOwnW n o o' wr).1 = (u.pushRefW n o o' htgt wr hw hn).ptr :=
    OwnStore.fst_pushOwnW u.store n o o' wr
  show (⟨(u.store.pushOwnW n o o' wr).1, (u.pushOwnW n o o' htgt wr hw hn).store⟩ : Alloced _ _)
    = ⟨(u.pushRefW n o o' htgt wr hw hn).ptr, (u.pushRefW n o o' htgt wr hw hn).store⟩
  rw [hp]
  exact alloced_eq _ h

/-! ### The laws of a push

Each one is the law of `pushRefW`, which is the law of the allocation, the `take` and the `put`s
the three steps are; the two branches of the old head being there or not are where they split.
-/

@[own_facts] theorem alive_pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) {k' : K} (q : Ptr k') (hq : u.alive q) :
    (u.pushOwnW n o o' htgt wr hw hn).store.alive q = true := by
  rw [pushOwnW_eq]
  unfold pushRefW
  split <;>
    simp only [alive_put, alive_take, alive_allocW u (target o) wr hw q hq]

@[own_facts high] theorem alive_pushOwnW_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) :
    (u.pushOwnW n o o' htgt wr hw hn).store.alive
      (u.pushOwnW n o o' htgt wr hw hn).ptr = true := by
  rw [pushOwnW_eq]
  unfold pushRefW
  split <;>
    simp only [alive_put, alive_take, alive_allocW_self u (target o) wr hw]

/-- What a push allocates is not an object that was alive. -/
@[own_facts high] theorem distinct_pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) {k' : K} (q : Ptr k') (hq : u.alive q) :
    Distinct q (u.pushOwnW n o o' htgt wr hw hn).ptr = True := by
  rw [pushOwnW_eq]
  exact distinct_allocW u (target o) wr hw q hq

@[own_facts high] theorem distinct_pushOwnW' (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) {k' : K} (q : Ptr k') (hq : u.alive q) :
    Distinct (u.pushOwnW n o o' htgt wr hw hn).ptr q = True := by
  rw [pushOwnW_eq]
  exact distinct_allocW' u (target o) wr hw q hq

/-- The field holds what the push allocated. -/
@[own_facts high] theorem child_pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) :
    (u.pushOwnW n o o' htgt wr hw hn).store.child n o =
      Ptr?.of (u.pushOwnW n o o' htgt wr hw hn).ptr := by
  rw [pushOwnW_eq]
  unfold pushRefW
  split <;> simp only [child_put]

/-- What a push allocates is owned by the object it was pushed onto. -/
@[own_facts high] theorem owned_pushOwnW_self (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) :
    (u.pushOwnW n o o' htgt wr hw hn).store.owned
      (u.pushOwnW n o o' htgt wr hw hn).ptr = true := by
  rw [pushOwnW_eq]
  unfold pushRefW
  split <;> simp only [owned_put]

/-- The own field of what a push allocated holds the old head. -/
@[own_facts high] theorem child_pushOwnW_link (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) :
    (u.pushOwnW n o o' htgt wr hw hn).store.child (u.pushOwnW n o o' htgt wr hw hn).ptr o' =
      ⟨(u.child n o).raw⟩ := by
  have hne : OwnNe (u.allocW (target o) wr hw).ptr o' n o :=
    Or.inl (of_eq_true (distinct_allocW' u (target o) wr hw n hn))
  rw [pushOwnW_eq]
  unfold pushRefW
  split
  · rename_i hq
    rw [child_put_other _ n o _ _ _ _ _ _ o'
        (alive_take _ n o _ _ |>.trans (alive_allocW_self u (target o) wr hw)) hne,
      child_take_other _ n o _ _ o' (alive_allocW_self u (target o) wr hw) hne,
      child_allocW_self u (target o) wr hw o']
    unfold Ptr?.toOption at hq
    split at hq
    · rename_i h; rw [show (u.child n o).raw = 0 from by simpa using h]; rfl
    · exact absurd hq (by simp)
  · rename_i c hq
    rw [child_put_other _ n o _ _ _ _ _ _ o'
        (by own_tactic) hne, child_put]
    unfold Ptr?.toOption at hq
    split at hq
    · exact absurd hq (by simp)
    · rename_i h
      rw [show c = ⟨(u.child n o).raw⟩ from by simpa using hq.symm]
      rfl

/-- Every object that was alive keeps its own fields, except the one the push filled. -/
@[own_facts] theorem child_pushOwnW_other (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) {k' : K} (x : Ptr k') (o'' : Own k') (hx : u.alive x)
    (hne : OwnNe x o'' n o) :
    (u.pushOwnW n o o' htgt wr hw hn).store.child x o'' = u.child x o'' := by
  have hxa : (u.allocW (target o) wr hw).store.alive x = true := alive_allocW u (target o) wr hw x hx
  have hne' : OwnNe x o'' (u.allocW (target o) wr hw).ptr o' :=
    Or.inl (of_eq_true (distinct_allocW u (target o) wr hw x hx))
  rw [pushOwnW_eq]
  unfold pushRefW
  split
  · rw [child_put_other _ n o _ _ _ _ _ x o'' (by rw [alive_take]; exact hxa) hne,
      child_take_other _ n o _ x o'' hxa hne, child_allocW u (target o) wr hw x o'' hx]
  · rw [child_put_other _ n o _ _ _ _ _ x o'' (by own_tactic) hne,
      child_put_other _ _ o' _ _ _ _ _ x o'' (by rw [alive_take]; exact hxa) hne',
      child_take_other _ n o _ x o'' hxa hne, child_allocW u (target o) wr hw x o'' hx]

/-- Every object that was alive, and that is neither what the push allocated nor the old head,
keeps whether it has an owner. The old head is left out because it keeps its owner but not the
field that is its owner, which is `child_pushOwnW_link`. -/
@[own_facts] theorem owned_pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hn) {k' : K} (q : Ptr k') (hq : u.alive q)
    (hqne : Distinct q (u.pushOwnW n o o' htgt wr hw hn).ptr)
    (hqo : ∀ c : Ptr (target o), (u.child n o).toOption = some c → Distinct q c) :
    (u.pushOwnW n o o' htgt wr hw hn).store.owned q = u.owned q := by
  have hqa : (u.allocW (target o) wr hw).store.alive q = true :=
    alive_allocW u (target o) wr hw q hq
  have hqne' : Distinct q (u.allocW (target o) wr hw).ptr := by
    rw [pushOwnW_eq] at hqne; exact hqne
  have htake : ∀ c : Ptr (target o),
      ((u.allocW (target o) wr hw).store.take n o
        (alive_allocW u (target o) wr hw n hn)).taken.toOption = some c → Distinct q c := by
    intro c hc
    exact hqo c (by rw [← taken_allocW_take u n o wr hw hn]; exact hc)
  rw [pushOwnW_eq]
  unfold pushRefW
  split
  · dsimp only
    rw [owned_put_other _ n o _ _ _ _ _ q (by rw [alive_take]; exact hqa) hqne',
      owned_take_other_live _ n o _ q hqa htake, owned_allocW u (target o) wr hw q hq]
  · rename_i c hc
    dsimp only
    rw [owned_put_other _ n o _ _ _ _ _ q (by own_tactic) hqne',
      owned_put_other _ _ o' _ _ _ _ _ q (by rw [alive_take]; exact hqa)
        (by rcases hqo c hc with h | h
            · exact Or.inl (by rw [htgt]; exact h)
            · exact Or.inr h),
      owned_take_other_live _ n o _ q hqa htake, owned_allocW u (target o) wr hw q hq]

/-! ## The laws of the slot map, on the owning store -/

theorem get_set_self (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.set p f v).get p f = v :=
  MemPrim.get_set_self u.store.s p f v h

theorem get_set_other (u : OwnMap K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) :
    (u.set p f v).get q g = u.get q g :=
  MemPrim.get_set_other u.store.s p q f g v hne

/-- `get_set_other` for two fields of the same object. -/
theorem get_set_field (u : OwnMap K) {k : K} (p : Ptr k) {f g : Field k} (v : Ty f)
    (h : f ≠ g) : (u.set p f v).get p g = u.get p g :=
  get_set_other u p p f g v fun e => h (index_inj (by simp [loc] at e; exact e))

theorem get_dead (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p = false) :
    u.get p f = dflt f :=
  MemPrim.get_dead u.store.s p f h

/-- A write through a dead pointer changes nothing. `get_dead`, `alive_set` and `get_set_other`
say this much of what a reader can see; this says it of the map itself, so a write through a
handle that has been freed can be rewritten away wherever the store appears. -/
theorem set_dead (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p = false) : u.set p f v = u :=
  mk_eq _ _ (OwnStore.set_dead u.store p f v h)

theorem getA_eq_get (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (h : u.alive p) :
    u.getA p f h = u.get p f :=
  MemPrim.getA_eq_get u.store.s p f h

/-- `visit` is the test and then the read. -/
theorem visit_eq {β : Type} (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k)
    (live : u.alive p → Ty f → β) (dead : Unit → β) :
    u.visit p f live dead = if h : u.alive p then live h (u.get p f) else dead () :=
  Store.visit_eq u.store.s p f live dead

/-- One liveness check for two fields reads what two `get`s read. -/
theorem get2_eq (u : OwnMap K) {k : K} (p : Ptr k) (f g : Field k) :
    u.get2 p f g = (u.get p f, u.get p g) :=
  Store.get2_eq u.store.s p f g

theorem raw_ne_zero (u : OwnMap K) {k : K} (p : Ptr k) (h : u.alive p) : p.raw ≠ 0 :=
  MemPrim.raw_ne_zero u.wf.store p h

theorem get_put (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn hc hc0 he) (q : Ptr k') (f : Field k') (hq : u.alive q) :
    (u.put n o c hn hc hc0 he).get q f = u.get q f :=
  OwnStore.get_put u.store n o c q f hq hn

theorem get_take (u : OwnMap K) {k k' : K} (n : Ptr k) (o : Own k) (hn) (q : Ptr k')
    (f : Field k') (hq : u.alive q) : (u.take n o hn).store.get q f = u.get q f :=
  OwnStore.get_take u.store n o q f hq hn

@[own_facts] theorem child_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (x : Ptr k') (o : Own k') : (u.set p f v).child x o = u.child x o :=
  OwnStore.child_set u.store p f v x o

@[own_facts] theorem owned_set (u : OwnMap K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (q : Ptr k') : (u.set p f v).owned q = u.owned q :=
  OwnStore.owned_set u.store p f v q

theorem alloc_fresh (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.alive (u.alloc k init).ptr ∧ u.alive (u.alloc k init).ptr = false ∧
      (u.alloc k init).store.owned (u.alloc k init).ptr = false ∧
      (∀ o : Own k, (u.alloc k init).store.child (u.alloc k init).ptr o = Ptr?.nil) ∧
      (∀ f, (u.alloc k init).store.get (u.alloc k init).ptr f = init f) := by
  obtain ⟨halive, hbefore, hfields, -⟩ := MemPrim.alloc_fresh u.wf.store k init
  have hp : (u.alloc k init).ptr = (u.store.s.alloc k init).1 := ptr_alloc u k init
  refine ⟨alive_alloc_self u k init, by rw [hp]; exact hbefore, owned_alloc_self u k init,
    child_alloc_self u k init, ?_⟩
  · intro f
    rw [alloc_def]
    show (u.store.alloc k init).2.s.get (u.store.alloc k init).1 f = init f
    rw [OwnStore.alloc_eq]
    show ((OwnStore.clearOwns ⟨(u.store.s.alloc k init).2, u.store.pars⟩
      (u.store.s.alloc k init).1).setPar k ((u.store.s.alloc k init).1).raw 0).s.get
        (u.store.s.alloc k init).1 f = init f
    rw [s_setPar,
      get_clearOwns ⟨(u.store.s.alloc k init).2, u.store.pars⟩ (u.store.s.alloc k init).1
        (u.store.s.alloc k init).1 f halive halive]
    exact hfields f

/-! ## The same allocations with the own fields emptied in the straight line

`allocW` and the three operations built on it empty the new object's own fields by walking
`owns k` at run time: one list step, one `Nat` addition and one write per own field. Each
operation here takes a `cl` that does those writes in a straight line instead, at literal
offsets, the way `wr` does the data fields — which is what `slot_schema` generates and what a
kind's `new` passes. `ClearsOwns` is what says `cl` is that line.

Nothing below is a new law. Each operation comes with two bridges, one for the pointer and one for
the store, and they are in the `own_facts` set: a goal about one of these operations becomes a
goal about the operation above it, where every law already stands.

What the line buys over the walk, measured on the ring at n = 10⁶: 30 instructions per
allocation against the walk the `@[specialize]` on `clearOwnsAt` has already unrolled
(`b-own-gen-0e`, one allocation per node, 616.5·10⁶ against 586.5·10⁶), 46 against the walk
before it, and 96.0·10⁶ on `own-gen`, which allocates three times per node. What is left of the
emptying is the write itself, which a reused slot needs: the allocation loop is 408 instructions
per node against the plain store's 393.
-/

/-- `allocW` with the own fields emptied by `cl`'s straight line. -/
@[inline] def allocCW (u : OwnMap K) (k : K) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields k wr) (hc : ClearsOwns k cl) : Alloced (Ptr k) (OwnMap K) :=
  match u with
  | ⟨st, hs⟩ =>
    let r := st.allocCW k wr cl
    ⟨r.1, ⟨r.2, by
      show OWf (st.allocCW k wr cl).2
      rw [OwnStore.allocCW_eq st k wr cl hc]
      exact owf_allocW hs k wr hw⟩⟩

@[simp, own_facts high] theorem allocCW_ptr (u : OwnMap K) (k : K) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields k wr) (hc : ClearsOwns k cl) :
    (u.allocCW k wr cl hw hc).ptr = (u.allocW k wr hw).ptr := by
  obtain ⟨st, hs⟩ := u
  exact congrArg Prod.fst (OwnStore.allocCW_eq st k wr cl hc)

@[simp, own_facts high] theorem allocCW_store (u : OwnMap K) (k : K) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields k wr) (hc : ClearsOwns k cl) :
    (u.allocCW k wr cl hw hc).store = (u.allocW k wr hw).store := by
  obtain ⟨st, hs⟩ := u
  exact mk_eq _ _ (congrArg Prod.snd (OwnStore.allocCW_eq st k wr cl hc))

/-- `allocCW` is `alloc` with the initializer that `wr` writes, as a whole `Alloced`: pointer and
store. `hi` names that initializer field by field, independently of `wr` and its witness `hw`, so a
writer that swapped two arguments of one type fails `hi` even though `hw` still holds. `cl` drops
out by `ClearsOwns`, through `allocCW_ptr` and `allocCW_store`, and `wr` by `allocW_eq`. This is
the law of a kind's `new` in an owning store. -/
theorem allocCW_eq_alloc (u : OwnMap K) (k : K) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields k wr) (hc : ClearsOwns k cl) (init : (f : Field k) → Ty f)
    (hi : ∀ (m : Mem) (base : Nat), wr m base = initFields (K := K) m base init (fields k)) :
    u.allocCW k wr cl hw hc = u.alloc k init := by
  rw [← allocW_eq u k wr hw init hi]
  have hp := allocCW_ptr u k wr cl hw hc
  have hs := allocCW_store u k wr cl hw hc
  revert hp hs
  cases u.allocCW k wr cl hw hc
  cases u.allocW k wr hw
  intro hp hs
  cases hp; cases hs; rfl

/-- `allocIntoW` with the own fields emptied by `cl`'s straight line. -/
@[inline] def allocIntoCW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr cl : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hc : ClearsOwns (target o) cl)
    (hn : u.alive n := by own_tactic)
    (he : u.child n o = Ptr?.nil := by own_tactic) : Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.allocCW (target o) wr cl hw hc
  ⟨r.ptr, r.store.put n o r.ptr (by own_tactic) (by own_tactic) (by own_tactic)
    (by own_tactic)⟩

@[simp, own_facts high] theorem allocIntoCW_ptr (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr cl : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hc : ClearsOwns (target o) cl)
    (hn he) :
    (u.allocIntoCW n o wr cl hw hc hn he).ptr = (u.allocIntoW n o wr hw hn he).ptr :=
  allocCW_ptr u (target o) wr cl hw hc

@[simp, own_facts high] theorem allocIntoCW_store (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (wr cl : Mem → Nat → Mem) (hw : WritesFields (target o) wr) (hc : ClearsOwns (target o) cl)
    (hn he) :
    (u.allocIntoCW n o wr cl hw hc hn he).store = (u.allocIntoW n o wr hw hn he).store := by
  refine mk_eq _ _ ?_
  rw [allocCW_ptr u (target o) wr cl hw hc,
    show (u.allocCW (target o) wr cl hw hc).store.store
        = (u.allocW (target o) wr hw).store.store from
      congrArg OwnMap.store (allocCW_store u (target o) wr cl hw hc)]

/-- `allocOwningW` with the own fields emptied by `cl`'s straight line. -/
@[inline] def allocOwningCW (u : OwnMap K) (k : K) (o : Own k) (child : Ptr (target o))
    (wr cl : Mem → Nat → Mem) (hw : WritesFields k wr) (hcl : ClearsOwns k cl)
    (hc : u.alive child := by own_tactic)
    (hc0 : u.owned child = false := by own_tactic) : Alloced (Ptr k) (OwnMap K) :=
  let r := u.allocCW k wr cl hw hcl
  ⟨r.ptr, r.store.put r.ptr o child (by own_tactic) (by own_tactic) (by own_tactic)
    (by own_tactic)⟩

@[simp, own_facts high] theorem allocOwningCW_ptr (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr cl : Mem → Nat → Mem) (hw : WritesFields k wr)
    (hcl : ClearsOwns k cl) (hc hc0) :
    (u.allocOwningCW k o child wr cl hw hcl hc hc0).ptr
      = (u.allocOwningW k o child wr hw hc hc0).ptr :=
  allocCW_ptr u k wr cl hw hcl

@[simp, own_facts high] theorem allocOwningCW_store (u : OwnMap K) (k : K) (o : Own k)
    (child : Ptr (target o)) (wr cl : Mem → Nat → Mem) (hw : WritesFields k wr)
    (hcl : ClearsOwns k cl) (hc hc0) :
    (u.allocOwningCW k o child wr cl hw hcl hc hc0).store
      = (u.allocOwningW k o child wr hw hc hc0).store := by
  refine mk_eq _ _ ?_
  rw [allocCW_ptr u k wr cl hw hcl,
    show (u.allocCW k wr cl hw hcl).store.store = (u.allocW k wr hw).store.store from
      congrArg OwnMap.store (allocCW_store u k wr cl hw hcl)]

/-- `pushOwnW` with the own fields emptied by `cl`'s straight line. -/
@[inline] def pushOwnCW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr cl : Mem → Nat → Mem) (hw : WritesFields (target o) wr)
    (hc : ClearsOwns (target o) cl) (hn : u.alive n := by own_tactic) :
    Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.store.pushOwnCW n o o' wr cl
  ⟨r.1, ⟨r.2, by
    show OWf (u.store.pushOwnCW n o o' wr cl).2
    rw [OwnStore.pushOwnCW_eq u.store n o o' wr cl hc,
      pushOwnW_store_eq u n o o' htgt wr hw hn]
    exact (u.pushRefW n o o' htgt wr hw hn).store.wf⟩⟩

@[simp, own_facts high] theorem pushOwnCW_ptr (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hc : ClearsOwns (target o) cl) (hn) :
    (u.pushOwnCW n o o' htgt wr cl hw hc hn).ptr = (u.pushOwnW n o o' htgt wr hw hn).ptr :=
  congrArg Prod.fst (OwnStore.pushOwnCW_eq u.store n o o' wr cl hc)

@[simp, own_facts high] theorem pushOwnCW_store (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr cl : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hc : ClearsOwns (target o) cl) (hn) :
    (u.pushOwnCW n o o' htgt wr cl hw hc hn).store = (u.pushOwnW n o o' htgt wr hw hn).store :=
  mk_eq _ _ (congrArg Prod.snd (OwnStore.pushOwnCW_eq u.store n o o' wr cl hc))


/-! ### The heap, in the owning slot map

As in `MemMap`: `malloc` and `mallocWrite` give a block's address in `.ptr`, and the owning
operations leave the heap alone, as the heap's operations leave every slot-map read alone. The
`?` and `!` forms are the proved forms when their conditions hold, so the laws of the proved forms
are theirs. -/

/-- The first heap address no `malloc` has handed out; `1` to begin with. -/
@[inline] def heapTop (u : OwnMap K) : Nat := u.store.s.heapTop

/-- The heap word at address `a`; `0` where nothing was written. -/
@[inline] def heapRead (u : OwnMap K) (a : Nat) : Nat := u.store.s.heapRead a

/-- The heap with `v` at address `a`. -/
@[inline] def heapWrite (u : OwnMap K) (a v : Nat) : OwnMap K :=
  match u with
  | ⟨st, h⟩ => ⟨st.heapWrite a v, OwnStore.owf_heapWrite h a v⟩

/-- A block of `n` words: `.ptr` is its address, the old top. It writes nothing. -/
@[inline] def malloc (u : OwnMap K) (n : Nat) : Alloced Nat (OwnMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.malloc n
    ⟨r.1, ⟨r.2, OwnStore.owf_malloc h n⟩⟩

/-- A block that holds `ws`, allocated and written in one pass; `.ptr` is its address. -/
@[inline] def mallocWrite (u : OwnMap K) (ws : Array Nat) : Alloced Nat (OwnMap K) :=
  match u with
  | ⟨st, h⟩ =>
    let r := st.mallocWrite ws
    ⟨r.1, ⟨r.2, OwnStore.owf_mallocWrite h ws⟩⟩

theorem malloc_ptr (u : OwnMap K) (n : Nat) : (u.malloc n).ptr = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact OwnStore.malloc_fst st n

theorem heapTop_malloc (u : OwnMap K) (n : Nat) : (u.malloc n).store.heapTop = u.heapTop + n := by
  obtain ⟨st, h⟩ := u
  exact (congrArg Store.heapTop (OwnStore.heapTab_malloc st n)).trans (MemPrim.heapTop_malloc _ n)

theorem heapRead_malloc (u : OwnMap K) (n a : Nat) :
    (u.malloc n).store.heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact (congrArg (fun s : Store K => s.heapRead a) (OwnStore.heapTab_malloc st n)).trans
    (MemPrim.heapRead_malloc _ n a)

theorem mallocWrite_ptr (u : OwnMap K) (ws : Array Nat) : (u.mallocWrite ws).ptr = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact OwnStore.mallocWrite_fst st ws

theorem heapTop_mallocWrite (u : OwnMap K) (ws : Array Nat) :
    (u.mallocWrite ws).store.heapTop = u.heapTop + ws.size := by
  obtain ⟨st, h⟩ := u
  exact (congrArg Store.heapTop (OwnStore.heapTab_mallocWrite st ws)).trans
    (MemPrim.heapTop_mallocWrite _ ws)

theorem heapRead_mallocWrite (u : OwnMap K) (ws : Array Nat) (j : Nat) :
    (u.mallocWrite ws).store.heapRead j =
      if u.heapTop ≤ j ∧ j < u.heapTop + ws.size then ws.getD (j - u.heapTop) 0
      else u.heapRead j := by
  obtain ⟨st, h⟩ := u
  exact (congrArg (fun s : Store K => s.heapRead j) (OwnStore.heapTab_mallocWrite st ws)).trans
    (MemPrim.heapRead_mallocWrite _ ws j)

theorem heapRead_mallocWrite_block (u : OwnMap K) (ws : Array Nat) {i : Nat} (h : i < ws.size) :
    (u.mallocWrite ws).store.heapRead (u.heapTop + i) = ws[i] := by
  rw [heapRead_mallocWrite, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

theorem heapRead_mallocWrite_of_lt (u : OwnMap K) (ws : Array Nat) {j : Nat} (h : j < u.heapTop) :
    (u.mallocWrite ws).store.heapRead j = u.heapRead j := by
  rw [heapRead_mallocWrite, ite_eq_right (by omega)]

theorem heapTop_heapWrite (u : OwnMap K) (a v : Nat) : (u.heapWrite a v).heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact MemPrim.heapTop_heapWrite _ a v

theorem heapRead_heapWrite (u : OwnMap K) (a v j : Nat) :
    (u.heapWrite a v).heapRead j = if j = a then v else u.heapRead j := by
  obtain ⟨st, h⟩ := u
  exact MemPrim.heapRead_heapWrite _ a v j

theorem heapRead_heapWrite_self (u : OwnMap K) (a v : Nat) : (u.heapWrite a v).heapRead a = v := by
  obtain ⟨st, h⟩ := u
  exact MemPrim.heapRead_heapWrite_self _ a v

theorem heapRead_heapWrite_of_ne (u : OwnMap K) {a j : Nat} (v : Nat) (h : j ≠ a) :
    (u.heapWrite a v).heapRead j = u.heapRead j := by
  obtain ⟨st, h'⟩ := u
  exact MemPrim.heapRead_heapWrite_of_ne _ v h

/-- A block is disjoint from every block before it: a block taken from any later map starts at
or after where this one ends. -/
theorem malloc_disjoint (u u' : OwnMap K) (n m : Nat)
    (h : (u.malloc n).store.heapTop ≤ u'.heapTop) : (u.malloc n).ptr + n ≤ (u'.malloc m).ptr := by
  rw [malloc_ptr, malloc_ptr, heapTop_malloc] at *
  omega

theorem mallocWrite_disjoint (u u' : OwnMap K) (ws vs : Array Nat)
    (h : (u.mallocWrite ws).store.heapTop ≤ u'.heapTop) :
    (u.mallocWrite ws).ptr + ws.size ≤ (u'.mallocWrite vs).ptr := by
  rw [mallocWrite_ptr, mallocWrite_ptr, heapTop_mallocWrite] at *
  omega

/-- The heap's operations leave every slot-map read alone. -/
theorem alive_heapWrite (u : OwnMap K) (a v : Nat) {k : K} (p : Ptr k) :
    (u.heapWrite a v).alive p = u.alive p :=
  alive_of_tabs (st := u.store.s) (tab_heapWrite u.store.s a v) p

theorem get_heapWrite (u : OwnMap K) (a v : Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.heapWrite a v).get p f = u.get p f :=
  get_of_tabs (tab_heapWrite u.store.s a v) p f

theorem child_heapWrite (u : OwnMap K) (a v : Nat) {k : K} (x : Ptr k) (o : Own k) :
    (u.heapWrite a v).child x o = u.child x o := by
  obtain ⟨st, h⟩ := u
  show OwnStore.child ⟨st.s.heapWrite a v, st.pars⟩ x o = OwnStore.child st x o
  have hf : (st.s.heapWrite a v).fmem (cls k) = st.s.fmem (cls k) :=
    fmem_modifyHeapMem _ _ _
  simp only [OwnStore.child, OwnStore.ownW, hf, alive_of_tabs (tab_heapWrite st.s a v) x]

theorem owned_heapWrite (u : OwnMap K) (a v : Nat) {k : K} (p : Ptr k) :
    (u.heapWrite a v).owned p = u.owned p := rfl

theorem alive_malloc (u : OwnMap K) (n : Nat) {k : K} (p : Ptr k) :
    (u.malloc n).store.alive p = u.alive p := by
  obtain ⟨st, h⟩ := u
  exact alive_of_tabs (st := st.s) (st' := (st.s.malloc n).2) (fun c => tab_malloc st.s n c) p

theorem get_malloc (u : OwnMap K) (n : Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.malloc n).store.get p f = u.get p f := by
  obtain ⟨st, h⟩ := u
  exact get_of_tabs (st := st.s) (st' := (st.s.malloc n).2) (fun c => tab_malloc st.s n c) p f

theorem alive_mallocWrite (u : OwnMap K) (ws : Array Nat) {k : K} (p : Ptr k) :
    (u.mallocWrite ws).store.alive p = u.alive p := by
  obtain ⟨st, h⟩ := u
  exact alive_of_tabs (st := st.s) (st' := (st.s.mallocWrite ws).2) (fun c => tab_mallocWrite st.s ws c) p

theorem get_mallocWrite (u : OwnMap K) (ws : Array Nat) {k : K} (p : Ptr k) (f : Field k) :
    (u.mallocWrite ws).store.get p f = u.get p f := by
  obtain ⟨st, h⟩ := u
  exact get_of_tabs (st := st.s) (st' := (st.s.mallocWrite ws).2) (fun c => tab_mallocWrite st.s ws c) p f

/-- The owning operations leave the heap alone: the top and every word. Each is one lemma about the
heap's table, `heapTop` and `heapRead` its two projections. -/
theorem heapTop_set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) :
    (u.set p f v).heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_set st p f v)

theorem heapRead_set (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) (a : Nat) :
    (u.set p f v).heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_set st p f v)

theorem heapTop_setA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) : (u.setA p f v h).heapTop = u.heapTop := by
  obtain ⟨st, hw⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_setA st p f v h)

theorem heapRead_setA (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : u.alive p) (a : Nat) : (u.setA p f v h).heapRead a = u.heapRead a := by
  obtain ⟨st, hw⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_setA st p f v h)

theorem heapTop_modify (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f) :
    (u.modify p f g).heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_modify st p f g)

theorem heapRead_modify (u : OwnMap K) {k : K} (p : Ptr k) (f : Field k) (g : Ty f → Ty f)
    (a : Nat) : (u.modify p f g).heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_modify st p f g)

theorem heapTop_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) :
    (u.alloc k init).store.heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_allocW st k (fun m base => initFields (K := K) m base init (fields k)))

theorem heapRead_alloc (u : OwnMap K) (k : K) (init : (f : Field k) → Ty f) (a : Nat) :
    (u.alloc k init).store.heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_allocW st k (fun m base => initFields (K := K) m base init (fields k)))

theorem heapTop_allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr) :
    (u.allocW k wr h).store.heapTop = u.heapTop := by
  obtain ⟨st, hw⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_allocW st k wr)

theorem heapRead_allocW (u : OwnMap K) (k : K) (wr : Mem → Nat → Mem) (h : WritesFields k wr)
    (a : Nat) : (u.allocW k wr h).store.heapRead a = u.heapRead a := by
  obtain ⟨st, hw⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_allocW st k wr)

theorem heapTop_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hc0 : u.owned c = false) (he : u.child n o = Ptr?.nil) :
    (u.put n o c hn hc hc0 he).heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_put st n o c)

theorem heapRead_put (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (c : Ptr (target o))
    (hn : u.alive n) (hc : u.alive c) (hc0 : u.owned c = false) (he : u.child n o = Ptr?.nil)
    (a : Nat) : (u.put n o c hn hc hc0 he).heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_put st n o c)

theorem heapTop_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) :
    (u.take n o hn).store.heapTop = u.heapTop := by
  obtain ⟨st, h⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_take st n o)

theorem heapRead_take (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (hn : u.alive n) (a : Nat) :
    (u.take n o hn).store.heapRead a = u.heapRead a := by
  obtain ⟨st, h⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_take st n o)

theorem heapTop_free (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = false) :
    (u.free p h).heapTop = u.heapTop := by
  obtain ⟨st, hw⟩ := u
  exact congrArg Table.next (OwnStore.heapTab_free st p)

theorem heapRead_free (u : OwnMap K) {k : K} (p : Ptr k) (h : u.owned p = false) (a : Nat) :
    (u.free p h).heapRead a = u.heapRead a := by
  obtain ⟨st, hw⟩ := u
  exact congrArg (fun t => t.fld.read a) (OwnStore.heapTab_free st p)

end OwnMap


end MemPrim
end FlatStore

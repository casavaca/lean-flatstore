import FlatStore.Codec

/-!
# Schemas and pointers

A schema lists the kinds of objects and, for each kind, its fields and their types. Every field
type has a `Codec`, which fixes how many words the field takes. An `OwnSchema` adds own fields,
which hold a pointer and own what it points at.
-/

namespace FlatStore

/-! ## What a field codec is inside the library

`Schema` asks for a `FieldCodec`, which has both levels: the `Nat` words the memory holds and the
`UInt64` words a field that is not `wide` is read and written as, and says they agree below
`2^64`. Its constructor
is private, and the only ways to get one are the instances below: from a user's `Codec`, where
`wide` is `false` and each `Nat` word is the word itself; and for a pointer type, where `wide` is
`true` because a pointer is an unbounded `Nat`. So a user cannot claim a lossy encoding by writing
`wide := true` themselves.
-/

/-- A field codec: the number of words, the model's `Nat` words, the implementation's `UInt64`
words, and the agreement between them. `wide` says a `Nat` word can reach `2^64`, which only a
pointer's does. -/
class FieldCodec (α : Type) where
  private mk ::
  words : Nat
  encN : α → Fin words → Nat
  decN : (Fin words → Nat) → α
  decN_encN : ∀ a, decN (encN a) = a
  encW : α → Fin words → UInt64
  decW : (Fin words → UInt64) → α
  wide : Bool
  encN_lt : wide = false → ∀ a i, encN a i < 2 ^ 64
  encW_eq : ∀ a i, encN a i < 2 ^ 64 → (encW a i).toNat = encN a i
  decW_eq : ∀ ws, decW ws = decN fun i => (ws i).toNat
  /-- A word that is not `wide` is read back from its low 64 bits alone. Together with `decW_eq`
  this is what lets a field of such a type be read as a machine word rather than as a `Nat`:
  the two are equal, with no bound on what the memory holds. -/
  decN_mod : wide = false → ∀ ns, decN ns = decN fun i => ns i % 2 ^ 64

attribute [simp] FieldCodec.decN_encN

/-- A user's codec is a field codec whose `Nat` words are the words. -/
instance (priority := low) {α : Type} {n : Nat} [Codec α n] : FieldCodec α where
  words := n
  encN a i := (Codec.encW a i).toNat
  decN ns := Codec.decW fun i => (ns i).toUInt64
  decN_encN a := by simp
  encW := Codec.encW
  decW := Codec.decW
  wide := false
  encN_lt _ a i := (Codec.encW a i).toNat_lt
  encW_eq _ _ _ := rfl
  decW_eq ws := by simp
  decN_mod _ ns := by
    congr 1
    funext i
    apply UInt64.toNat_inj.mp
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact (Nat.mod_mod_of_dvd _ (by decide)).symm

/-- How many size classes there are. A class number is a `Fin numCls`, so it indexes a store's
tables with no bounds check and no law needs a hypothesis about it. -/
abbrev numCls : Nat := 32

class Schema (K : Type) where
  Field : K → Type
  Ty : {k : K} → Field k → Type
  /-- A number for each kind, written into the header of every object of that kind. Distinct
  kinds get distinct numbers, which is what makes a `Ptr k` dead on an object of another kind. -/
  kindIdx : K → Nat
  kindIdx_lt : ∀ k, kindIdx k < 2 ^ 31
  kindIdx_inj : ∀ {k k' : K}, kindIdx k = kindIdx k' → k = k'
  /-- The size class of a kind: objects of kinds in one class share a table of slots, and with it
  the slot numbers and the free list. It is a `Fin numCls`, so it is a store's table index as it
  stands. -/
  cls : K → Fin numCls
  /-- The number of field words in a slot of a kind's class: the kind's fields fit in it. -/
  slotWidth : K → Nat
  slotWidth_lt : ∀ k, slotWidth k < 2 ^ 16
  /-- Kinds of one class have slots of one width. -/
  slotWidth_cls : ∀ {k k'}, cls k = cls k' → slotWidth k = slotWidth k'
  codec : {k : K} → (f : Field k) → FieldCodec (Ty f)
  /-- The first word of the slot that a field lives in; it takes `(codec f).words` words. -/
  index : {k : K} → Field k → Nat
  index_fit : ∀ {k} (f : Field k), index f + (codec f).words ≤ slotWidth k
  index_inj : ∀ {k} {f g : Field k}, index f = index g → f = g
  /-- The words of two fields of a kind do not overlap. -/
  index_disj : ∀ {k} {f g : Field k}, f ≠ g →
    index f + (codec f).words ≤ index g ∨ index g + (codec g).words ≤ index f
  /-- Every field of a kind, so that `alloc` can initialize them all. -/
  fields : (k : K) → List (Field k)
  mem_fields : ∀ {k} (f : Field k), f ∈ fields k

namespace Schema

/-- What a dead pointer reads: the value the field's codec decodes all-zero words to.

A slot that was never used holds zeros, so this is what reading one *would* give, and it costs the
schema nothing: `decN` is total, so every field type already has this value and none needs an
`Inhabited` instance for it. -/
@[inline] def dflt {K : Type} [Schema K] {k : K} (f : Field k) : Ty f :=
  (codec f).decN fun _ => 0

end Schema

/-! ## Vector fields

A **vector field** of a kind holds a vector of values of one type: the slot takes one word, the
address of a block of the store's heap laid out `[len, e0, e1, …]`, each element `words` words wide.
It is not a `Field` of the kind, because a `Field` is written by `set` with any value of its type and
a block address is only meaningful together with the heap; the operations that write one keep the
blocks disjoint (`VecWf` in `Spec.lean`). `VecSchema` says where a kind's vector fields live; a
schema without any gets `noVecs`, and its store is exactly what it was.
-/

/-- The vector fields of each kind of a schema: their element types, the word of the slot each takes
and the proofs that the words are in the slot and are not a data field's words. -/
class VecSchema (K : Type) [Schema K] where
  /-- The vector fields of a kind. -/
  Vec : K → Type
  /-- The type of a vector field's elements. -/
  VecTy : {k : K} → Vec k → Type
  vcodec : {k : K} → (v : Vec k) → FieldCodec (VecTy v)
  /-- The word of the slot a vector field's block address lives in. -/
  vindex : {k : K} → Vec k → Nat
  vindex_lt : ∀ {k : K} (v : Vec k), vindex v < Schema.slotWidth k
  vindex_inj : ∀ {k : K} {v w : Vec k}, vindex v = vindex w → v = w
  /-- No data field's word is a vector field's word. -/
  vindex_ne : ∀ {k : K} (f : Schema.Field k) (v : Vec k),
    ∀ i < (Schema.codec f).words, Schema.index f + i ≠ vindex v
  /-- Every vector field of a kind, so that `alloc` can empty them. -/
  vecs : (k : K) → List (Vec k)
  mem_vecs : ∀ {k : K} (v : Vec k), v ∈ vecs k

/-- A schema with no vector fields. Low priority: `slot_schema` declares the instance of a schema
that has some. -/
instance (priority := low) noVecs {K : Type} [Schema K] : VecSchema K where
  Vec _ := Empty
  VecTy v := nomatch v
  vcodec v := nomatch v
  vindex v := nomatch v
  vindex_lt v := nomatch v
  vindex_inj {_ v} := nomatch v
  vindex_ne _ v := nomatch v
  vecs _ := []
  mem_vecs v := nomatch v

/-! ## A nested vector field's offsets

A field written `rows : Vec (Vec α)` is laid out flat (CSR): an **offsets** field of `UInt64` and a
**data** field of `α` holding every row's elements concatenated. Row `i` of the field is the range
`[off i, off (i+1))` of the data, counted **in elements, not words**.

The offsets carry the leading `0`, so `off` has one more entry than there are rows: `rowStarts`
below is what builds them. Two things fall out of the leading `0` and are why it is there rather
than the shorter convention:

* a row's length is `off (i+1) - off i` for **every** row, with no case for row `0`;
* a field that was never written has no block, so its offsets read as length `0`, and the number of
  rows is `0 - 1 = 0` by `Nat`'s truncated subtraction — with no branch.

-/

/-- The offsets of a nested vector field built from `arrs`: the leading `0` and then the running
total of the rows' sizes, so `rowStarts #[#[1, 2], #[], #[3]] = #[0, 2, 2, 3]` and
`rowStarts #[] = #[0]`. The data of that field is `arrs.flatten`. -/
def rowStarts {α : Type} (arrs : Array (Array α)) : Array UInt64 :=
  (arrs.foldl (init := (#[(0 : UInt64)], 0)) fun p row =>
    (p.1.push ((p.2 + row.size : Nat)).toUInt64, p.2 + row.size)).1

private theorem rowStarts_go_size {α : Type} (l : List (Array α)) (acc : Array UInt64) (n : Nat) :
    (l.foldl (fun p row => (p.1.push ((p.2 + row.size : Nat)).toUInt64, p.2 + row.size))
      (acc, n)).1.size = acc.size + l.length := by
  induction l generalizing acc n with
  | nil => simp
  | cons a as ih => rw [List.foldl_cons, ih]; simp; omega

/-- One offset per row, and one more: this is what makes the number of rows `off.length - 1`. -/
theorem rowStarts_size {α : Type} (arrs : Array (Array α)) :
    (rowStarts arrs).size = arrs.size + 1 := by
  rw [rowStarts, ← Array.foldl_toList, rowStarts_go_size]
  simp; omega

/-- The size classes `FlatStore` suggests: slot widths of 1, 2, 3, 4, 6, 8, 12, 16, … words, each at
most half again as wide as the one before, so a kind's slot is less than half again as wide as its
fields. `classOf n` is the class for a kind of `n` words and `classWidth c` the width of class `c`;
a schema written by hand, or generated, writes the numbers these give for each kind — `classOf n`
as the `Fin numCls` numeral `cls k` and `classWidth (classOf n)` as `slotWidth k`. -/
def classWidth (c : Nat) : Nat :=
  if c < 3 then c + 1 else if c % 2 = 1 then 2 ^ ((c + 1) / 2) else 3 * 2 ^ (c / 2 - 1)

/-- The smallest class at least `n` words wide, searching up from class `c`. -/
def classOfFrom (n c : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => c
  | fuel + 1 => if n ≤ classWidth c then c else classOfFrom n (c + 1) fuel

/-- The smallest class at least `n` words wide; `n` up to `49152`, class `30`. -/
def classOf (n : Nat) : Nat := classOfFrom n 0 30

/-- A pointer to an object of kind `k`: `slot * 2^19 + generation`, as `MemPrim/Bits.lean` packs
it.

A pointer from `alloc`, or read out of a field, has `raw < 2^64`, so it fits one machine word.
`Ptr.mk` takes any `Nat`, and a pointer field stores the `Nat` itself, so even a larger one reads
back as it was written. -/
structure Ptr {K : Type} (k : K) where
  raw : Nat
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

/-- The word a pointer would be stored as, which is the `Nat` itself when it fits.

A pointer field is `wide`, so the store writes its `Nat` with `Mem.write` and never this word: a
pointer of `2^64` or more is stored whole, in the memory's encoded form, rather than truncated, so a
field never reads back a different pointer from the one written. `alloc` returns no such pointer
before the slot limit, and only a pointer built by hand with `Ptr.mk` can reach it. -/
@[inline] def ptrWord (n : Nat) : UInt64 := n.toUInt64

instance {K : Type} {k : K} : FieldCodec (Ptr k) where
  words := 1
  encN p _ := p.raw
  decN ns := ⟨ns 0⟩
  decN_encN _ := rfl
  encW p _ := ptrWord p.raw
  decW ws := ⟨(ws 0).toNat⟩
  wide := true
  encN_lt h := nomatch h
  encW_eq p _ h := by simp [ptrWord, Nat.mod_eq_of_lt h]
  decW_eq _ := rfl
  decN_mod h := nomatch h

/-- A pointer field that can be absent. `nil` is `0`, which is never a live pointer. -/
structure Ptr? {K : Type} (k : K) where
  raw : Nat
  deriving BEq, Hashable, DecidableEq, Inhabited, Repr

namespace Ptr?
variable {K : Type} {k : K}

@[inline] def nil : Ptr? k := ⟨0⟩
@[inline] def of (p : Ptr k) : Ptr? k := ⟨p.raw⟩
@[inline] def toOption (q : Ptr? k) : Option (Ptr k) :=
  if q.raw == 0 then none else some ⟨q.raw⟩

@[simp] theorem toOption_nil : (nil : Ptr? k).toOption = none := by simp [toOption, nil]

@[simp] theorem toOption_of {p : Ptr k} (h : p.raw ≠ 0) : (of p).toOption = some p := by
  simp [toOption, of, h]

end Ptr?

instance {K : Type} {k : K} : FieldCodec (Ptr? k) where
  words := 1
  encN q _ := q.raw
  decN ns := ⟨ns 0⟩
  decN_encN _ := rfl
  encW q _ := ptrWord q.raw
  decW ws := ⟨(ws 0).toNat⟩
  wide := true
  encN_lt h := nomatch h
  encW_eq q _ h := by simp [ptrWord, Nat.mod_eq_of_lt h]
  decW_eq _ := rfl
  decN_mod h := nomatch h

/-! ## What an operation hands back together with the store

An operation that makes an object, or takes one out of an own field, hands it back *and* the
changed store. Those two come back in one of the structures below rather than in a pair, so that a
call site reads `r.ptr` and `r.store` instead of `r.1` and `r.2`.

The result is meant to be bound whole, with `let r := …`. `own_tactic` proves an operation's side
conditions by looking at the operations the store it is given was made by, so the store has to
reach the next call as an expression the tactic can see through, and a pattern `let` would hand it
an opaque local instead. Naming the fields is what makes that writing read.

Each is two fields and no more — no proof travels in them, so nothing has to be moved to the next
store by hand — and at run time each is what the pair was: one constructor, two fields.
-/

/-- A new object and the store it is in: what `alloc`, `allocW`, `allocInto`, `allocIntoW` and a
generated `new` or `newIntoX` hand back. -/
structure Alloced (α : Type) (σ : Type) where
  /-- The object that was allocated. -/
  ptr : α
  /-- The store it is in. -/
  store : σ

/-- What an own field held and the store it came out of: what `take` hands back. The field is
called `taken` and not `ptr` because it may be empty — taking from an empty field answers `nil`,
which is an answer and not a failure. -/
structure Taken (α : Type) (σ : Type) where
  /-- What the own field held, `nil` when it was empty. -/
  taken : α
  /-- The store the field was emptied in. -/
  store : σ

/-- The two fields as a pair, for a caller that wants one — `StateM.modifyGet` asks for a
`σ → α × σ`. -/
@[inline] def Alloced.pair {α σ : Type} (r : Alloced α σ) : α × σ := (r.ptr, r.store)

/-- The two fields as a pair. -/
@[inline] def Taken.pair {α σ : Type} (r : Taken α σ) : α × σ := (r.taken, r.store)

open Schema

/-- Where a field of an object lives. Two field accesses touch the same word exactly when their
locations are equal. -/
def loc {K : Type} [Schema K] {k : K} (p : Ptr k) (f : Field k) : Nat × Nat × Nat :=
  (kindIdx k, p.raw, index f)

/-! ## Ownership

An `OwnSchema` adds *own fields* to a schema: pointer fields that own their target. Every object
has at most one owner, so the own fields form trees, and an object is freed only when nothing owns
it. Own fields live in words of the slot that no data field touches, which `oindex_ne` states.
-/

class OwnSchema (K : Type) extends Schema K where
  /-- The own fields of each kind. -/
  Own : K → Type
  /-- The kind of object an own field holds. -/
  target : {k : K} → Own k → K
  /-- The word of the slot an own field lives in; disjoint from the data fields' words. -/
  oindex : {k : K} → Own k → Nat
  oindex_lt : ∀ {k : K} (o : Own k), oindex o < slotWidth k
  oindex_inj : ∀ {k : K} {o o' : Own k}, oindex o = oindex o' → o = o'
  oindex_ne : ∀ {k : K} (f : Field k) (o : Own k), ∀ i < (codec f).words, index f + i ≠ oindex o
  /-- Every own field of a kind, so that `alloc` can empty them and `free` can release them. -/
  owns : (k : K) → List (Own k)
  mem_owns : ∀ {k : K} (o : Own k), o ∈ owns k

open OwnSchema

/-- An own field's word is a word of the slot, and a slot is at most `2^16` words. -/
theorem oindex_lt' {K : Type} [OwnSchema K] {k : K} (o : Own k) : oindex o < 2 ^ 16 := by
  have := oindex_lt o
  have := slotWidth_lt k
  omega


end FlatStore

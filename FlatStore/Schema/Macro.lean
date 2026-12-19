import Lean
import FlatStore.MemPrim.Own
import FlatStore.Schema.Walk

/-!
# `slot_schema`: a schema, its accessors and its store, generated

```lean
slot_schema Graph where
  node where
    label : UInt32
    firstEdge : Ptr? edge
  edge where
    src : Ptr node
    dst : Ptr node
    next : Ptr? edge
```

generates the kinds, a field type per kind, the `Schema` instance with its proofs, and the typed
accessors. A field type without a `Codec` is reported where it is written.

The generated names, for a schema `K` with a kind `node` and a field `label`:

| name | what |
|---|---|
| `K.Kind` | the kinds, an `inductive`, with `K.Kind.node` a constructor |
| `K.NodeField` | the fields of `node`, an `inductive` |
| `K.NodePtr` | `Ptr K.Kind.node`, an `abbrev` |
| `instance : Schema K.Kind` | the schema, with every proof |
| `K.Store` | the store, an `abbrev` for `MemMap K.Kind` |
| `K.node.label` | `fun s p => s.get p .label`, of the field's own type |
| `K.node.setLabel` | `fun s p v => s.set p .label v` |
| `K.node.new` | `alloc` with one argument per field, in the order written |

A schema with an own field (`next : edge?`) gets one store too, also called `K.Store`: it is the
owning `OwnMap K.Kind` rather than `MemMap K.Kind`. Its data fields carry the same functions and
the same theorems under the same names, so the table above reads the same for it, and what the own
fields add is `K.node.next`, `K.node.putNext`, `K.node.takeNext` and `K.node.owned`. The one
theorem whose statement differs is `K.node.free_dead`, which there holds of an object nothing
owns.

This file holds the part that does not depend on the user's declaration: how a field's width is
found (by synthesizing its `FieldCodec` and reducing `words`), and how the words of a kind are laid
out into a slot. `Syntax.lean` holds the command itself.
-/

namespace FlatStore.Macro
open Lean Meta Elab Command Schema

/-- A field as written: its name and its type. -/
structure FieldSpec where
  name : Name
  type : Expr
  /-- How many words the field takes, from its `FieldCodec`. -/
  words : Nat
  /-- The first word of the slot it takes. -/
  index : Nat
  deriving Inhabited

/-- An own field as written (`next : edge?`): its name and the kind it holds. An own field is one
word, a pointer to an object of that kind, and it owns what it holds. -/
structure OwnSpec where
  name : Name
  /-- The name of the kind the field holds, as written. -/
  target : Name
  /-- The word of the slot it takes, after the data fields. -/
  index : Nat
  deriving Inhabited

/-- A vector field as written (`xs : Vec UInt32`): its name and the type of its elements. A vector
field is one word of the slot, the address of a block of the heap. -/
structure VecSpec where
  name : Name
  /-- The type of the elements. -/
  type : Expr
  /-- How many words one element takes, from its `FieldCodec`. -/
  words : Nat
  /-- The word of the slot it takes, after the data and own fields. -/
  index : Nat
  deriving Inhabited

/-- A nested vector field as written (`rows : Vec (Vec α)`): its name, the type of the innermost
elements, and the names of the two plain vector fields it is laid out as — an offsets field of
`UInt64` and a data field of `α`. Both of those are in `KindSpec.vecs` like any other vector field,
so everything downstream of the layout sees two ordinary vector fields and nothing nested. -/
structure NestSpec where
  name : Name
  /-- The type of the innermost elements. -/
  type : Expr
  /-- How many words one element takes, from its `FieldCodec`. -/
  words : Nat
  /-- The name of the offsets field in `KindSpec.vecs`. -/
  offName : Name
  /-- The name of the data field in `KindSpec.vecs`. -/
  datName : Name
  deriving Inhabited

/-- A kind as written. -/
structure KindSpec where
  name : Name
  fields : Array FieldSpec
  /-- The own fields, laid out after the data fields. -/
  owns : Array OwnSpec := #[]
  /-- The vector fields, laid out after the own fields. A nested field contributes two of these. -/
  vecs : Array VecSpec := #[]
  /-- The nested vector fields, each naming the two entries of `vecs` it is laid out as. -/
  nests : Array NestSpec := #[]
  /-- The number of words the data and own fields take together. -/
  size : Nat
  deriving Inhabited

/-- The width of a field's codec, or an error naming the type that has none.

This is where a field type without a `Codec` is caught: `FieldCodec α` is derived from `Codec α n`,
so a type with no codec has no `FieldCodec` either, and the message says so in the user's words. -/
def fieldWidth (ref : Syntax) (fieldName : Name) (type : Expr) : MetaM Nat := do
  let cls ← mkAppM ``FieldCodec #[type]
  let inst ← withRef ref do
    match ← trySynthInstance cls with
    | .some inst => pure inst
    | .undef | .none =>
      throwError "the field `{fieldName}` has type{indentExpr type}\n\
        which has no `Codec`, so it cannot be stored in a slot.\n\n\
        A `Codec α n` says how to store an `α` in `n` words and how to read it back, and it must \
        be lossless. If this type has more values than words can hold, store it as objects with \
        pointer fields, or in a table beside the store."
  let words ← mkAppOptM ``FieldCodec.words #[type, inst]
  match ← evalNat (← whnf words) with
  | some n => pure n
  | none =>
    withRef ref <| throwError "the `FieldCodec` of the field `{fieldName}` does not say how many \
      words it takes: `FieldCodec.words` for{indentExpr type}\nis not a literal."

/-- Lay the fields of a kind out in a slot: the data fields in the order written, then the own
fields, one word each. Own fields come last so that `oindex_ne` — no own word is a data word — is
a comparison of literals. -/
def layout (specs : Array (Name × Expr × Nat)) (ownSpecs : Array (Name × Name))
    (vecSpecs : Array (Name × Expr × Nat) := #[]) :
    Array FieldSpec × Array OwnSpec × Array VecSpec × Nat :=
  let (fields, size) := specs.foldl (init := (#[], 0)) fun (acc, at_) (name, type, words) =>
    (acc.push { name, type, words, index := at_ }, at_ + words)
  let (owns, size) := ownSpecs.foldl (init := (#[], size)) fun (acc, at_) (name, target) =>
    (acc.push { name, target, index := at_ }, at_ + 1)
  let (vecs, size) := vecSpecs.foldl (init := (#[], size)) fun (acc, at_) (name, type, words) =>
    (acc.push { name, type, words, index := at_ }, at_ + 1)
  (fields, owns, vecs, size)

end FlatStore.Macro

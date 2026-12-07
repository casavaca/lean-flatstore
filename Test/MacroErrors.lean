import FlatStore

/-!
# What `slot_schema` says when a schema does not make sense

Every way of writing a schema that the command refuses, with the message it gives. These are
checked by `#guard_msgs`, so a change to the wording is a change to this file.
-/

namespace MacroErrors
open FlatStore

/-! An own field holds a child that may be absent, so it is written with a `?`. Owning a child
that is always there is a different layout — there is no empty value to allocate the parent
with — and the command does not do it yet. -/

/--
error: `next : node` would own a `node` that is always there, which is not supported yet.
An owned field may be empty, so write `next : node?`. For a reference that does not own what
it points at, write `next : Ptr node`.
-/
#guard_msgs (whitespace := lax) in
slot_schema OwnAlways where
  node where
    label : UInt32
    next : node

/-! A pointer field names a kind of the same schema, by its bare name. A name that is not one of
them is reported with the kinds there are. -/

/--
error: `nodes` is not a kind of the schema `UnknownKind`, whose kinds are `node`, `edge`.
A pointer field names the kind it points at by its bare name, as in `Ptr node`.
-/
#guard_msgs (whitespace := lax) in
slot_schema UnknownKind where
  node where
    label : UInt32
  edge where
    src : Ptr nodes

/-! A field's type has to say how to store it. Without a `Codec` there is no width and no
encoding, and the type is named where it is written. -/

/--
error: the field `name` has type
  String
which has no `Codec`, so it cannot be stored in a slot.
A `Codec α n` says how to store an `α` in `n` words and how to read it back, and it must be
lossless. If this type has more values than words can hold, store it as objects with pointer
fields, or in a table beside the store.
-/
#guard_msgs (whitespace := lax) in
slot_schema NoCodec where
  node where
    name : String

/-! A kind's slot holds its words, so a kind made of nothing but own fields has nothing to store
and no size. -/

/--
error: the kind `node` has no data fields; a kind needs at least one field whose value is
stored, so that its slot holds a word
-/
#guard_msgs (whitespace := lax) in
slot_schema OnlyOwn where
  node where
    child : node?

/-! A name written twice is caught before anything is declared, and the message points at the
second one. -/

/--
error: the schema `TwoKinds` has two kinds called `node`.
Each kind needs a name of its own: it becomes a constructor of `TwoKinds.Kind` and the
namespace its accessors live in.
-/
#guard_msgs (whitespace := lax) in
slot_schema TwoKinds where
  node where
    label : UInt32
  node where
    other : UInt32

/--
error: the kind `node` has two fields called `label`.
Each field needs a name of its own: it is the name of the kind's accessors for that field, as
in `TwoFields.node.label`.
-/
#guard_msgs (whitespace := lax) in
slot_schema TwoFields where
  node where
    label : UInt32
    label : UInt64

/-! An own field and a data field share the namespace of the kind's accessors, so the same name
twice is the same clash. -/

/--
error: the kind `node` has two fields called `next`.
Each field needs a name of its own: it is the name of the kind's accessors for that field, as
in `TwoMixed.node.next`.
-/
#guard_msgs (whitespace := lax) in
slot_schema TwoMixed where
  node where
    next : Ptr node
    next : node?

end MacroErrors

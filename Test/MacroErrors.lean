import FlatStore

/-!
# What `slot_schema` says when a schema does not make sense

Every way of writing a schema that the command refuses, with the message it gives. These are
checked by `#guard_msgs`, so a change to the wording is a change to this file.

A kind with no field at all is refused by the grammar instead (`many1Indent(slotField)`), with a
parse error that `#guard_msgs` does not see, so it has no case here. A kind whose fields are own
fields alone is accepted: `Test/OwnOnly.lean`.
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

/-! A vector field (`xs : Vec α`) in a schema that also has an own field is not supported yet: what
freeing an owner does to a block its vector holds is not decided. -/

/--
error: the vector field `xs` cannot be used in a schema that has an own field: this is not
supported yet.
A schema has either own fields (`x : kind?`, which make the store an owning one) or vector fields
(`xs : Vec α`), not both. Keep the vector in a separate schema, or hold its elements as objects
with pointer fields.
-/
#guard_msgs (whitespace := lax) in
slot_schema VecWithOwn where
  node where
    label : UInt32
    next : node?
    xs : Vec UInt32

/-! A vector's element type needs a `Codec`, like a field's. -/

/--
error: the field `xs` has type
  String
which has no `Codec`, so it cannot be stored in a slot.

A `Codec α n` says how to store an `α` in `n` words and how to read it back, and it must be
lossless. If this type has more values than words can hold, store it as objects with pointer
fields, or in a table beside the store.
-/
#guard_msgs (whitespace := lax) in
slot_schema VecNoCodec where
  node where
    xs : Vec String

/-! A vector of vectors (`rows : Vec (Vec α)`) compiles: it is laid out flat, as an offsets field
and a data field. Three deep does not, because that would need a second offsets field over the
first, and it is caught where the third `Vec` is written. -/

/--
error: the vector field `rows` is nested three deep, and only two is supported.

A field `rows : Vec (Vec α)` is laid out flat, as an offsets field and a data field holding every
row's elements; a third level needs a second offsets field over the first, which `slot_schema`
does not build. Write the middle level out by hand: give this kind a field `rows : Vec (Vec α)`
for the elements and a field of offsets into it of your own, as `Vec UInt64`.
-/
#guard_msgs (whitespace := lax) in
slot_schema VecOfVecOfVec where
  node where
    rows : Vec (Vec (Vec UInt32))

/-! The innermost element type of a nested field needs a `Codec`, like any other element's: the
nested field's data field holds those elements, and nothing else about the nesting is special. -/

/--
error: the field `rows` has type
  String
which has no `Codec`, so it cannot be stored in a slot.

A `Codec α n` says how to store an `α` in `n` words and how to read it back, and it must be
lossless. If this type has more values than words can hold, store it as objects with pointer
fields, or in a table beside the store.
-/
#guard_msgs (whitespace := lax) in
slot_schema NestedNoCodec where
  node where
    rows : Vec (Vec String)

/-! A nested field is two vector fields, so it is refused beside an own field for the same reason
a plain one is. -/

/--
error: the vector field `rows` cannot be used in a schema that has an own field: this is not
supported yet.
A schema has either own fields (`x : kind?`, which make the store an owning one) or vector fields
(`xs : Vec α`), not both. Keep the vector in a separate schema, or hold its elements as objects
with pointer fields.
-/
#guard_msgs (whitespace := lax) in
slot_schema NestedWithOwn where
  node where
    label : UInt32
    next : node?
    rows : Vec (Vec UInt32)

end MacroErrors

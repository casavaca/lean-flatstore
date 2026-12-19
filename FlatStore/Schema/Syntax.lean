import FlatStore.Schema.Macro

/-!
# The `slot_schema` command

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

A schema is a name of the user's choosing and, under it, one indented block per kind. The kinds,
the field types, the `Schema` instance with its proofs, and the typed accessors are generated
under that name: the kinds are `Graph.Kind`, the store is `Graph.Store`, a node's pointer type is
`Graph.NodePtr` and its accessors are `Graph.node.*`. What each name is, and how a field's width is
found, is in `Macro.lean`.

A field's type says what the slot word holds:

* `label : UInt32` — a value of a type with a `Codec`.
* `src : Ptr node` — a pointer to another object of this schema, written with the kind's bare
  name; `Ptr? node` for one that may be empty.
* `next : edge?` — an own field: the slot word holds a child of kind `edge`, or nothing, and owns
  what it holds.
* `xs : Vec UInt32` — a vector field: the slot word holds the address of a block of the store's
  heap, `[len, e0, e1, …]`, with each element as wide as its codec says.
* `rows : Vec (Vec UInt32)` — a nested vector field, laid out **flat**: two slot words, an offsets
  field and a data field holding every row's elements concatenated, so it is two ordinary vector
  fields and nothing of the invariant is new. `elabNestOps` says what each operation costs and what
  the layout deliberately does not do.

A schema generates one store. A schema with an own field gets the owning one (`OwnMap`), which
has `put` and `take` for the own fields on top of what the plain one (`MemMap`) has; both are
called `Graph.Store`, and on the data fields they carry the same functions and the same theorems
under the same names.

The command elaborates in three passes, because each needs what the one before it declared: the
kinds, then the field types (whose types may mention the kinds), then the instance and the
accessors (which need the widths, and so the field types' codecs).
-/

namespace FlatStore
open Lean Meta Elab Command Term FlatStore.Macro

/-- One field: `label : UInt32`, `src : Ptr node`, or `next : edge?` for a field that owns what
it holds. An own field is one word, a pointer to an object of the kind named before the `?`. -/
syntax slotField := ppLine ident " : " term

/-- One kind: its name, then its fields, one per line, indented under it. -/
syntax slotKind := ppLine ident " where " many1Indent(slotField)

/-- A schema: the kinds and their fields. -/
syntax (name := slotSchema) "slot_schema " ident " where " many1Indent(slotKind) : command

/-- The type of the kinds of a schema: `Graph` becomes `Graph.Kind`. -/
private def kindTypeName (schema : Name) : Name := Name.str schema "Kind"

/-- A kind as a constructor: `node` of schema `Graph` becomes `Graph.Kind.node`. -/
private def kindCtorName (schema kind : Name) : Name :=
  Name.str (kindTypeName schema) kind.getString!

/-- The vector-field type of a kind: `node` of schema `Graph` becomes `Graph.NodeVec`. -/
private def vecTypeName (schema kind : Name) : Name :=
  Name.str schema ((kind.getString!.capitalize) ++ "Vec")

/-- `xsLength` from `xs`. -/
private def lengthName (field : Name) : Name := Name.mkSimple (field.getString! ++ "Length")

/-- `xsGet` from `xs`. -/
private def vgetName (field : Name) : Name := Name.mkSimple (field.getString! ++ "Get")

/-- `setXsAt` from `xs`: one element. -/
private def setAtName (field : Name) : Name :=
  Name.mkSimple ("set" ++ field.getString!.capitalize ++ "At")

/-- `xsToArray` from `xs`. -/
private def toArrayName (field : Name) : Name := Name.mkSimple (field.getString! ++ "ToArray")

/-- The offsets field of a nested field: `rowsᵒᶠᶠ` from `rows`.

The two fields a nested field is laid out as are hidden **by convention only**, and this is the one
honest limit of the layout rather than something proved around: `MemMap.vset` is generic over
`Vec k`, so a user who reaches past the generated names and writes this field directly can leave it
non-monotone, or longer than the data. The consequence is **wrong answers from the nested getter,
never a read outside a block** — every read goes through the plain field's bounds-checked `vget`,
which outside the data answers the all-zero-words value after a panic message.

The names carry modifier letters so that no field a user writes collides with them and none can be
written by accident. -/
private def offFieldName (field : Name) : Name := Name.mkSimple (field.getString! ++ "ᵒᶠᶠ")

/-- The data field of a nested field: `rowsᵈᵃᵗ` from `rows`. See `offFieldName`. -/
private def datFieldName (field : Name) : Name := Name.mkSimple (field.getString! ++ "ᵈᵃᵗ")

/-- `rowsRowLength` from `rows`: the length of one row, where `rowsLength` is the number of rows. -/
private def rowLengthName (field : Name) : Name :=
  Name.mkSimple (field.getString! ++ "RowLength")

/-- `rowsRowStart` from `rows`: where a row begins in the data, counted in elements. -/
private def rowStartName (field : Name) : Name := Name.mkSimple (field.getString! ++ "RowStart")

/-- `rowsRow` from `rows`: one row as an `Array α`. -/
private def rowName (field : Name) : Name := Name.mkSimple (field.getString! ++ "Row")

/-- `pushRowsElem` from `rows`: one element onto the last row. -/
private def pushElemName (field : Name) : Name :=
  Name.mkSimple ("push" ++ field.getString!.capitalize ++ "Elem")

/-- The own-field type of a kind: `node` of schema `Graph` becomes `Graph.NodeOwn`. -/
private def ownTypeName (schema kind : Name) : Name :=
  Name.str schema ((kind.getString!.capitalize) ++ "Own")

/-- The field type of a kind: `node` of schema `Graph` becomes `Graph.NodeField`. -/
private def fieldTypeName (schema kind : Name) : Name :=
  Name.str schema ((kind.getString!.capitalize) ++ "Field")

/-- The namespace a kind's accessors live in: `Graph.node`. -/
private def kindNamespace (schema kind : Name) : Name := Name.str schema kind.getString!

/-- The name of a kind's pointer type: `node` of schema `Graph` becomes `Graph.NodePtr`. A value
of it is a handle, not a node — the node's words are in the store — and the suffix says so where
it is read, in a signature and in an error message. Capitalised, and apart from the constructor
`Graph.Kind.node`, so that a field type written `Ptr node` still resolves to `FlatStore.Ptr`
inside the generated declarations. -/
private def ptrTypeName (schema kind : Name) : Name :=
  Name.str schema (kind.getString!.capitalize ++ "Ptr")

/-- The name of a kind's maybe-empty handle type: `node` of schema `Graph` becomes
`Graph.NodePtr?`. It is what an own field reads as and what a `take` hands back, so it is a type a
user writes. -/
private def ptrQTypeName (schema kind : Name) : Name :=
  Name.str schema (kind.getString!.capitalize ++ "Ptr?")

/-- `setLabel` from `label`. -/
private def setterName (field : Name) : Name :=
  Name.mkSimple ("set" ++ field.getString!.capitalize)

/-- `modifyLabel` from `label`. -/
private def modifierName (field : Name) : Name :=
  Name.mkSimple ("modify" ++ field.getString!.capitalize)

/-- `pushHead` from `head`: the head insertion on an own field that heads a list; `pushXs` from
`xs`: one element at the end of a vector field. -/
private def pushName (field : Name) : Name :=
  Name.mkSimple ("push" ++ field.getString!.capitalize)

/-- `moveXs` from `xs`: the vector moves from one object's field to another's. -/
private def moveName (field : Name) : Name :=
  Name.mkSimple ("move" ++ field.getString!.capitalize)

/-- The name a generated declaration written as `n` gets: `n` in the current namespace, or `n`
without its `_root_` when it is written with one. This is where `elabCommand` puts `def n`. -/
private def declaredName (n : Name) : CommandElabM Name := do
  if n.getRoot == `_root_ then return n.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ n

/-- The kinds of a schema, as the error messages name them. -/
private def kindList (kinds : Array Name) : MessageData :=
  MessageData.joinSep (kinds.toList.map fun k => m!"`{k}`") ", "

/-- Is this ident a bare name, written with no namespace? Those are the ones a schema's kinds are
written as. -/
private def bareName? (stx : Syntax) : Option Name :=
  match stx with
  | .ident _ _ (.str .anonymous s) _ => some (Name.mkSimple s)
  | _ => none

/-- The kind names in a field's type, qualified: `Ptr node` becomes `Ptr Graph.Kind.node`.

The argument of `Ptr` and of `Ptr?` is a kind of this schema, written bare, so a bare name there
that is not a kind is reported with the kinds there are. A qualified name is left alone, which is
what lets a field point into a schema declared elsewhere. -/
private partial def qualifyKinds (schema : Name) (kinds : Array Name) (stx : Syntax) :
    CommandElabM Syntax := do
  match stx with
  | .node info k args =>
    if k == ``Lean.Parser.Term.app && args.size == 2 then
      let f := args[0]!
      if f.isIdent && f.getId.isStr &&
          (f.getId.getString! == "Ptr" || f.getId.getString! == "Ptr?") then
        let args' ← args[1]!.getArgs.mapM fun a => do
          match bareName? a with
          | none => pure a
          | some n =>
            if kinds.contains n then
              pure (mkIdentFrom a (kindCtorName schema n))
            else
              withRef a <| throwError "`{n}` is not a kind of the schema `{schema}`, whose kinds \
                are {kindList kinds}.\n\n\
                A pointer field names the kind it points at by its bare name, as in `Ptr node`."
        return .node info k #[f, mkNullNode args']
    return .node info k (← args.mapM (qualifyKinds schema kinds))
  | s => return s

/-- What a field's type says. -/
private inductive FieldForm where
  /-- `label : UInt32`, `src : Ptr node`: a value stored in the slot, with the kinds it names
  qualified. -/
  | data (ty : Term)
  /-- `next : edge?`: a word that owns an object of the named kind, or is empty. -/
  | own (target : Name)
  /-- `xs : Vec UInt32`: a word that holds the address of a block of the heap holding a vector of
  values of the type, with the kinds it names qualified. -/
  | vec (elem : Term)
  /-- `rows : Vec (Vec UInt32)`: two words, an offsets field and a data field, holding the rows'
  elements concatenated. The term is the type of the innermost elements, with the kinds it names
  qualified. -/
  | nested (elem : Term)

/-- A term with the parentheses around it peeled off, so that `(Vec α)` reads as `Vec α`. A
vector's element type is written in brackets when it is an application, so this is what the
element of `Vec (Vec α)` has to be looked at through. -/
private partial def unparen (stx : Term) : Term :=
  match stx with
  | `(($x)) => unparen x
  | _ => stx

/-- Which of the two a field's type is. A bare kind name with a `?` after it is an own field; a
bare kind name without one would be an own field that is never empty, which is not supported yet;
anything else is a value, and the kinds its type names are qualified. -/
private def classifyField (schema : Name) (kinds : Array Name) (fieldName : Ident) (ty : Term) :
    CommandElabM FieldForm := do
  if let some n := bareName? ty then
    let s := n.getString!
    if s.endsWith "?" then
      let stem := Name.mkSimple (String.ofList s.toList.dropLast)
      if kinds.contains stem then return .own stem
    else if kinds.contains n then
      withRef ty <| throwError "`{fieldName.getId} : {n}` would own a `{n}` that is always \
        there, which is not supported yet.\n\n\
        An owned field may be empty, so write `{fieldName.getId} : {n}?`. For a reference that \
        does not own what it points at, write `{fieldName.getId} : Ptr {n}`."
  if let `($f:ident $a:term) := ty then
    if f.getId == `Vec then
      if let `($g:ident $b:term) := unparen a then
        if g.getId == `Vec then
          -- Depth 2: two plain vector fields, an offsets field and a data field. Depth 3 would be
          -- a second offsets field, which the layout below does not build.
          if let `($h:ident $_:term) := unparen b then
            if h.getId == `Vec then
              withRef b <| throwError "the vector field `{fieldName.getId}` is nested three deep, \
                and only two is supported.\n\n\
                A field `rows : Vec (Vec α)` is laid out flat, as an offsets field and a data \
                field holding every row's elements; a third level needs a second offsets field \
                over the first, which `slot_schema` does not build. Write the middle level out by \
                hand: give this kind a field `rows : Vec (Vec α)` for the elements and a field of \
                offsets into it of your own, as `Vec UInt64`."
          return .nested ⟨← qualifyKinds schema kinds b⟩
      return .vec ⟨← qualifyKinds schema kinds a⟩
  return .data ⟨← qualifyKinds schema kinds ty⟩

/-- What a kind's `new` passes to `allocW`: a straight line of writes, one `writeField` per field
at a literal offset, and the proof that it writes what `alloc`'s run over `fields k` writes.

The field each write names is a constructor, so its codec and its offset reduce where the write
is compiled; `alloc`'s run holds a list element instead, and has to read the codec out of the
schema and reach its encoder through a closure. Unfolding `initFields` gives this line by `rfl`.

When all data fields are one word, their offsets are 0, 1, … . For two or more such fields
generate a second line of pushes with one shared check in `Mem.writeBatch`. The size after
each push gives the next field's address. Own fields follow the data and are handled separately.

`vals` holds the value each data field is written with, one term per field of `spec.fields`, in
the same order. The writer, the fast path and the `WritesFields` witness all take the values from
there, so a field's value is found by its position and not by the field's name: a caller whose
binders are not spelled like the fields (the functions of `newBatch`) passes the terms that refer
to its own binders. -/
private def allocWriter (kindId ft : Ident) (spec : KindSpec) (vals : Array Term) :
    CommandElabM (Term × Term) := do
  unless vals.size == spec.fields.size do
    throwError "internal error in `slot_schema`: the writer of kind `{spec.name}` was given \
      {vals.size} values for its {spec.fields.size} data fields"
  withFreshMacroScope do
    let mId := mkIdent (← MonadQuotation.addMacroScope `m)
    let baseId := mkIdent (← MonadQuotation.addMacroScope `base)
    let aId := mkIdent (← MonadQuotation.addMacroScope `a)
    let batch := spec.fields.size >= 2 && spec.fields.all (·.words == 1)
    let mut pushes : Term := aId
    let mut body : Term := mId
    let mut newArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for (f, v) in spec.fields.zip vals do
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let idxLit := Syntax.mkNumLit (toString f.index)
      body ← `(_root_.FlatStore.MemPrim.writeField (k := $kindId) $body ($baseId + $idxLit)
        $fieldPat ($v : Schema.Ty (k := $kindId) $fieldPat))
      if batch then
        pushes ← `(_root_.FlatStore.MemPrim.pushField (k := $kindId) $pushes $fieldPat
          ($v : Schema.Ty (k := $kindId) $fieldPat) rfl)
      newArms := newArms.push (← `(Lean.Parser.Term.matchAltExpr| | $fieldPat:ident => $v))
    let wr ← `(fun $mId $baseId => $body)
    if batch then
      let fast ← `(fun $mId $baseId => _root_.FlatStore.Mem.writeBatch $mId $baseId
        (fun $aId => $pushes) $wr (by
          intro a
          simp only [_root_.FlatStore.MemPrim.pushField_eq, _root_.FlatStore.MemPrim.size_pushField]
          <;> rfl))
      let pf ← `(_root_.FlatStore.MemPrim.writesFields_of $kindId _
        (fun f => match f with $newArms:matchAlt*) (by
          intro m base
          rw [_root_.FlatStore.Mem.writeBatch_eq]
          <;> rfl))
      return (fast, pf)
    let pf ← `(_root_.FlatStore.MemPrim.writesFields_of $kindId _
      (fun f => match f with $newArms:matchAlt*) (by intro _ _; rfl))
    return (wr, pf)

/-- One explicit binder per data field of `spec`, named by `labels` (one per field, in order), and
the term each binder is referred to by. A label is the argument's public name, the one a named
application `(x := 1)` uses, so it is a plain name with no macro scope; the term is that same
identifier, which is how a value reaches `allocWriter` by its position. The labels of one
signature must be pairwise distinct. -/
private def valueBinders (spec : KindSpec) (labels : Array Name) :
    CommandElabM (Array (TSyntax [`ident, ``Lean.Parser.Term.hole,
      ``Lean.Parser.Term.bracketedBinder]) × Array Term) := do
  unless labels.size == spec.fields.size do
    throwError "internal error in `slot_schema`: {labels.size} argument names for the \
      {spec.fields.size} data fields of kind `{spec.name}`"
  let mut binders := #[]
  let mut vals : Array Term := #[]
  for (f, l) in spec.fields.zip labels do
    let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
    let id := mkIdent l
    -- `(x : T)` written as a quotation would parse as a type ascription where a declaration's
    -- binders go, so the binder node is built.
    binders := binders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
      #[mkAtom "(", mkNullNode #[id], mkNullNode #[mkAtom ":", tyStx.raw], mkNullNode #[],
        mkAtom ")"]⟩
    vals := vals.push id
  return (binders, vals)

/-- The vector-ish fields of a kind **as a user writes them**, in declaration order: the name the
field is known by, the type of its elements, and the nested field it is, when it is one.

A nested field stands where its offsets field stands, which is the first of the two plain fields it
is laid out as; its data field is not an entry of its own. So everything a user's eye sees — `new`'s
arguments, the operations, the laws about them — is one entry a field written, and everything below
the layout is two ordinary vector fields. -/
private def writtenVecs (spec : KindSpec) : Array (Name × Expr × Option NestSpec) :=
  spec.vecs.filterMap fun f =>
    match spec.nests.find? (·.offName == f.name) with
    | some n => some (n.name, n.type, some n)
    | none => if spec.nests.any (·.datName == f.name) then none else some (f.name, f.type, none)

/-- One explicit binder per vector field of `spec` as written, `(xs : Array α)` for a plain one and
`(rows : Array (Array α))` for a nested one, and the identifiers they bind. They are named like the
fields, or by a fresh macro scope of those names when `hygienic`. -/
private def vecBinders (spec : KindSpec) (hygienic : Bool) :
    CommandElabM (Array (TSyntax [`ident, ``Lean.Parser.Term.hole,
      ``Lean.Parser.Term.bracketedBinder]) × Array Ident) := do
  let mut binders := #[]
  let mut ids : Array Ident := #[]
  for (name, type, nest?) in writtenVecs spec do
    let tyStx ← liftTermElabM do PrettyPrinter.delab type
    let arrTy ← if nest?.isSome then `(Array (Array $tyStx)) else `(Array $tyStx)
    let id ← if hygienic then pure (mkIdent (← MonadQuotation.addMacroScope name))
      else pure (mkIdent name)
    binders := binders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
      #[mkAtom "(", mkNullNode #[id], mkNullNode #[mkAtom ":", arrTy.raw], mkNullNode #[],
        mkAtom ")"]⟩
    ids := ids.push id
  return (binders, ids)

/-- The vectors of a new object: its fresh handle `r.ptr` and its store, with each vector field
made the array its argument gives, in the order the fields are written. `r` is what `allocW` or
`alloc` handed back.

A nested field is two `vnew`s, the offsets then the data: `rowStarts` of the rows and the rows
concatenated. -/
private def vecChain (schema : Name) (spec : KindSpec) (r : Ident) (arrs : Array Ident) :
    CommandElabM Term := do
  let mut chain ← `(($r).store)
  let vt := vecTypeName schema spec.name
  for ((name, _, nest?), a) in (writtenVecs spec).zip arrs do
    match nest? with
    | none =>
      chain ← `(_root_.FlatStore.MemPrim.MemMap.vnew $chain ($r).ptr $(mkIdent (vt ++ name)) $a)
    | some n =>
      chain ← `(_root_.FlatStore.MemPrim.MemMap.vnew $chain ($r).ptr $(mkIdent (vt ++ n.offName))
        (_root_.FlatStore.rowStarts $a))
      chain ← `(_root_.FlatStore.MemPrim.MemMap.vnew $chain ($r).ptr $(mkIdent (vt ++ n.datName))
        (_root_.Array.flatten $a))
  `(_root_.FlatStore.Alloced.mk ($r).ptr $chain)

/-- The name of the law of a kind's `new`: `G.point.new.eq_alloc`, a child of the operation. -/
private def newLawName (newOp : Name) : Name := Name.str newOp "eq_alloc"

/-- The value variables of the law of `new` and the initializer they are stored by, as the law
states it: one hygienic binder per field, spelled like the field and of the field's type, the terms
that refer to them in order, and
`fun f => match f with | G.PointField.x => x | G.PointField.y => y | …`.

Its inputs are the kind's field type and the fields' names and types in declaration order, and
nothing else: the `i`-th field's constructor is mapped to the `i`-th variable by position in that
list. It does not see the values `new`'s writer was built from, the writer, its witness or the
offsets, so the initializer is not a restatement of what `new` was generated with. Call it under
`withFreshMacroScope`.

The match variable `f` is made in the caller's scope, the one `elabNewLaw`'s own `s`, `m` and
`base` are made in, and the field binders in a scope of their own, nested inside it. So a field
named `f`, `s`, `m` or `base` is a different hygienic name from the macro's binder of that
spelling and cannot capture it, and no name is off limits to a schema. -/
private def newLawInit (ft : Ident) (fields : Array (Name × Expr)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Array Term × Term) := do
  let fId := mkIdent (← MonadQuotation.addMacroScope `f)
  let (binders, args, arms) ← withFreshMacroScope do
    let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    let mut args : Array Term := #[]
    let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for (name, type) in fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab type
      let id := mkIdent (← MonadQuotation.addMacroScope name)
      binders := binders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
        #[mkAtom "(", mkNullNode #[id], mkNullNode #[mkAtom ":", tyStx.raw], mkNullNode #[],
          mkAtom ")"]⟩
      args := args.push id
      arms := arms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $(mkIdent (ft.getId ++ name)):ident => $id))
    return (binders, args, arms)
  let init ← `(fun $fId => match $fId:ident with $arms:matchAlt*)
  return (binders, args, init)

/-- The law of a kind's `new`: it is the generic `alloc` of the store's slot map with an
initializer that stores each argument in the field at its position, for every store and values:

    theorem G.point.new.eq_alloc (s : G.Store) (x y : UInt32) :
        G.point.new s x y =
          MemMap.alloc s G.Kind.point (fun f => match f with
            | G.PointField.x => x
            | G.PointField.y => y)

In an owning store (`owning`) the same statement is about `OwnMap.alloc`, which also leaves every
own field empty and the object unowned. The initializer still lists only the data fields, in
declaration order: an own field takes no argument of `new`. Every kind of an owning store gets it,
one without own fields too, since its store is `OwnMap` all the same.

The statement comes from `newLawInit`, so it is about the kind's declared fields and not about the
writer `new` was generated with. The proof unfolds `new`, applies `MemMap.allocW_eq` (in an owning
store `OwnMap.allocCW_eq_alloc`, whose clearing line is already tied to the generic one by its
`ClearsOwns` witness) and compares the writer with `initFields` of that initializer: by `rfl` for a
straight line of writes, and after `Mem.writeBatch_eq` for the batch line. A writer that stores a
value in the wrong field fails there, even though its own `WritesFields` witness holds.

Each failure is an error on the schema that names the law and the kind, and the rest of the
schema is declared all the same:

- the law's name is already declared;
- the law does not elaborate, or is not a theorem about `new` without `sorry`. -/
private def elabNewLaw (owning : Bool) (kind : Name) (storeId kindId ft : Ident)
    (spec : KindSpec) (newOp : Name) : CommandElabM Unit := do
  let lawFull := newLawName newOp
  if (← getEnv).contains lawFull then
    logError m!"`slot_schema` cannot declare `{lawFull}`, the law of the constructor of kind \
      `{kind}`: that name is already declared.\n\n\
      The law of `{newOp}` is always `{lawFull}`; rename or remove the declaration that has \
      that name."
    return
  let newId := mkIdent (`_root_ ++ newOp)
  withFreshMacroScope do
    let sId := mkIdent (← MonadQuotation.addMacroScope `s)
    let mId := mkIdent (← MonadQuotation.addMacroScope `m)
    let baseId := mkIdent (← MonadQuotation.addMacroScope `base)
    let (binders0, args0, init) ← newLawInit ft (spec.fields.map fun f => (f.name, f.type))
    let (vbinders, vargs) ← vecBinders spec true
    let binders := binders0 ++ vbinders
    let args := args0 ++ vargs.map (⟨·.raw⟩)
    -- The reference allocator and the lemma that takes `new`'s body to it.
    let (allocId, bridgeId) := if owning then
        (mkIdent `_root_.FlatStore.MemPrim.OwnMap.alloc,
          mkIdent `_root_.FlatStore.MemPrim.OwnMap.allocCW_eq_alloc)
      else
        (mkIdent `_root_.FlatStore.MemPrim.MemMap.alloc,
          mkIdent `_root_.FlatStore.MemPrim.MemMap.allocW_eq)
    let cmd ← if spec.vecs.isEmpty then
      `(command|
      theorem $(mkIdent (`_root_ ++ lawFull)) ($sId : $storeId) $binders* :
          $newId $sId $args* = $allocId $sId $kindId $init := by
        unfold $newId:ident
        apply $bridgeId:ident
        intro $mId:ident $baseId:ident
        first
          | (rw [_root_.FlatStore.Mem.writeBatch_eq] <;> rfl)
          | rfl)
    else do
      -- The constructor of a kind with vector fields is `alloc` and then one `vnew` per vector.
      let rId := mkIdent (← MonadQuotation.addMacroScope `r)
      let rhs ← vecChain (storeId.getId.getPrefix) spec rId vargs
      `(command|
      theorem $(mkIdent (`_root_ ++ lawFull)) ($sId : $storeId) $binders* :
          $newId $sId $args* = (let $rId := $allocId $sId $kindId $init; $rhs) := by
        unfold $newId:ident
        try dsimp only
        rw [$bridgeId:ident $sId $kindId _ _ $init ?hi]
        intro $mId:ident $baseId:ident
        first
          | (rw [_root_.FlatStore.Mem.writeBatch_eq] <;> rfl)
          | rfl)
    -- Elaborated in place rather than in the background, so a proof that fails is seen here.
    let saved := (← get).messages
    modify fun st => { st with messages := {} }
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      try elabCommand cmd catch e => logException e
    let msgs := (← get).messages
    modify fun st => { st with messages := saved ++ msgs }
    let proved := match (← getEnv).find? lawFull with
      | some (.thmInfo info) =>
        !info.value.hasSorry && !info.type.hasSorry && info.type.getUsedConstants.contains newOp
      | _ => false
    if msgs.hasErrors || !proved then
      let cause := if msgs.hasErrors then
          m!"\n\nThe errors from elaborating the law are reported with this one."
        else
          m!"\n\nThe law elaborated without an error, but `{lawFull}` is not a theorem about \
            `{newOp}` without `sorry`."
      logError m!"`slot_schema` could not prove `{lawFull}`, the law of the constructor of kind \
        `{kind}`: `{newOp}` could not be shown to equal `alloc` with each argument stored in the \
        field at its position, so the constructor may store a value in the wrong field. This is \
        a bug in `slot_schema`.{cause}"

/-- The name of the law of a kind's `newBatch`: `G.point.newBatch.eq_allocSeq`, a child of the
operation. -/
private def newBatchLawName (batchOp : Name) : Name := Name.str batchOp "eq_allocSeq"

/-- The function variables of the law of `newBatch` and the per-index initializer they are stored
by, as the law states it: one hygienic binder `xAt : Nat → UInt32`, `yAt : Nat → UInt32`, … per
field, named after that field with `At` after it, the terms that refer to them in order, and
`fun i f => match f with | G.PointField.x => xAt i | G.PointField.y => yAt i | …`.

Like `newLawInit`, its inputs are the kind's field type and the fields' names and types in
declaration order, and nothing else: the `i`-th field's constructor is mapped to the `i`-th
function at `i` by position in that list, which is also `newBatch`'s argument order. It does not
see the values `newBatch`'s writer was built from, the `let`s that bind them, the writer, its
witness or the offsets, so the initializer is not a restatement of what `newBatch` was generated
with. The binders are the law's own, so their names are free; they are spelled like `newBatch`'s
for readability, and rebuilt from the field names rather than taken from the declaration. Call it
under `withFreshMacroScope`. -/
private def newBatchLawInit (ft : Ident) (fields : Array (Name × Expr)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Array Term × Term) := do
  let iId := mkIdent (← MonadQuotation.addMacroScope `i)
  let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut args : Array Term := #[]
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (name, type) in fields do
    let tyStx ← liftTermElabM do PrettyPrinter.delab type
    let fnTy ← `(Nat → $tyStx)
    let id := mkIdent (← MonadQuotation.addMacroScope
      (Name.mkSimple (name.getString! ++ "At")))
    binders := binders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
      #[mkAtom "(", mkNullNode #[id], mkNullNode #[mkAtom ":", fnTy.raw], mkNullNode #[],
        mkAtom ")"]⟩
    args := args.push id
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $(mkIdent (ft.getId ++ name)):ident => $id $iId))
  let fId := mkIdent (← MonadQuotation.addMacroScope `f)
  let init ← `(fun $iId $fId => match $fId:ident with $arms:matchAlt*)
  return (binders, args, init)

/-- The law of a plain store's `newBatch`: it is `m` calls of the generic `MemMap.alloc`, the
`i`-th with an initializer that stores each function's value at `i` in the field at that
function's position, for every store, count and functions:

    theorem G.point.newBatch.eq_allocSeq (s : G.Store) (m : Nat) (xAt yAt : Nat → UInt32) :
        G.point.newBatch s m xAt yAt =
          MemMap.allocSeq s G.Kind.point (fun i f => match f with
            | G.PointField.x => xAt i
            | G.PointField.y => yAt i) m 0 (Array.emptyWithCapacity m)

`MemMap.allocSeq` is that sequence of `alloc`s, and the array the batch starts from is the one
`newBatch` itself passes. The statement comes from `newBatchLawInit`, so it is about the kind's
declared fields and not about the writer `newBatch` was generated with — that writer takes each
field's value from a `let` of its own, so a batch that stored `xAt i` in `y` would still have a
`WritesFields` witness, and would fail here.

The proof unfolds `newBatch`, applies `MemMap.allocBatchW_eq_allocSeq` and compares the writer of
the `i`-th object with `initFields` of that initializer: by `rfl` for a straight line of writes,
and after `Mem.writeBatch_eq` for the batch line, with the `let`s zeta-reduced either way.

The failures are reported like `elabNewLaw`'s, as errors on the schema that name the law and the
kind, and the rest of the schema is declared all the same:

- the law's name is already declared;
- the law does not elaborate, or is not a theorem about `newBatch` without `sorry`. -/
private def elabNewBatchLaw (kind : Name) (storeId kindId ft : Ident) (spec : KindSpec)
    (batchOp : Name) : CommandElabM Unit := do
  let lawFull := newBatchLawName batchOp
  if (← getEnv).contains lawFull then
    logError m!"`slot_schema` cannot declare `{lawFull}`, the law of the batch constructor of \
      kind `{kind}`: that name is already declared.\n\n\
      The law of `{batchOp}` is always `{lawFull}`; rename or remove the declaration that has \
      that name."
    return
  let batchId := mkIdent (`_root_ ++ batchOp)
  withFreshMacroScope do
    let sId := mkIdent (← MonadQuotation.addMacroScope `s)
    let mId := mkIdent (← MonadQuotation.addMacroScope `m)
    let iId := mkIdent (← MonadQuotation.addMacroScope `i)
    let memId := mkIdent (← MonadQuotation.addMacroScope `mem)
    let baseId := mkIdent (← MonadQuotation.addMacroScope `base)
    let (binders, args, init) ← newBatchLawInit ft (spec.fields.map fun f => (f.name, f.type))
    let cmd ← `(command|
      theorem $(mkIdent (`_root_ ++ lawFull)) ($sId : $storeId) ($mId : Nat) $binders* :
          $batchId $sId $mId $args* =
            _root_.FlatStore.MemPrim.MemMap.allocSeq $sId $kindId $init $mId 0
              (_root_.Array.emptyWithCapacity $mId) := by
        unfold $batchId:ident
        apply _root_.FlatStore.MemPrim.MemMap.allocBatchW_eq_allocSeq
        intro $iId:ident $memId:ident $baseId:ident
        first
          | (rw [_root_.FlatStore.Mem.writeBatch_eq] <;> rfl)
          | rfl)
    -- Elaborated in place rather than in the background, so a proof that fails is seen here.
    let saved := (← get).messages
    modify fun st => { st with messages := {} }
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      try elabCommand cmd catch e => logException e
    let msgs := (← get).messages
    modify fun st => { st with messages := saved ++ msgs }
    let proved := match (← getEnv).find? lawFull with
      | some (.thmInfo info) =>
        !info.value.hasSorry && !info.type.hasSorry && info.type.getUsedConstants.contains batchOp
      | _ => false
    if msgs.hasErrors || !proved then
      let cause := if msgs.hasErrors then
          m!"\n\nThe errors from elaborating the law are reported with this one."
        else
          m!"\n\nThe law elaborated without an error, but `{lawFull}` is not a theorem about \
            `{batchOp}` without `sorry`."
      logError m!"`slot_schema` could not prove `{lawFull}`, the law of the batch constructor of \
        kind `{kind}`: `{batchOp}` could not be shown to equal the sequence of `alloc`s whose \
        `i`-th stores each function's value at `i` in the field at that function's position, so \
        the batch may store a value in the wrong field or take it from the wrong index. This is \
        a bug in `slot_schema`.{cause}"

/-- What a kind's `new` passes as the run of writes that empties its own fields: a straight line
of writes, one per own field, at a literal offset, and the proof that it writes what
`clearOwnsAt`'s run over `owns k` writes.

`clearOwnsAt` takes a list step and adds the field's index to the slot's address as a `Nat` once
per own field, because the field it holds is a list element and not a constructor; here the offset
is a numeral and the writes are in the line the data fields' writes are in. The proof is `rfl`:
unfolding `clearOwnsAt` over the kind's own fields gives this very line. -/
private def clearWriter (kindId : Ident) (spec : KindSpec) :
    CommandElabM (Term × Term) :=
  withFreshMacroScope do
    let mId := mkIdent (← MonadQuotation.addMacroScope `m)
    let baseId := mkIdent (← MonadQuotation.addMacroScope `base)
    let mut body : Term := mId
    for o in spec.owns do
      let idxLit := Syntax.mkNumLit (toString o.index)
      body ← `(_root_.FlatStore.Mem.write $body ($baseId + $idxLit) 0)
    let cl ← `(fun $mId $baseId => $body)
    let pf ← `(_root_.FlatStore.MemPrim.OwnStore.clearsOwns_of $kindId _ (fun _ _ => rfl))
    return (cl, pf)

/-- The `Schema` instance: the field types, the types of the fields, the kind numbers, the
classes and the widths, the indices and the field lists, with every proof by cases. -/
private def elabSchemaInstance (schemaId kindTypeId : Ident) (fieldTypeIds : Array Ident)
    (specs : Array KindSpec) : CommandElabM Unit := do
  let schema := schemaId.getId
  -- `Field`: one arm per kind.
  let fieldArms ← (specs.zip fieldTypeIds).mapM fun (spec, ft) =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (kindCtorName schema spec.name)):ident => $ft)
  let fieldId := mkIdent (schema ++ `Field)
  elabCommand (← `(command|
    abbrev $fieldId : $kindTypeId → Type := fun k => match k with $fieldArms:matchAlt*))
  -- `Ty`, `index`: one arm per kind and field.
  let mut tyArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut idxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, ft) in specs.zip fieldTypeIds do
    for f in spec.fields do
      let kindPat := mkIdent (kindCtorName schema spec.name)
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let idxStx := Syntax.mkNumLit (toString f.index)
      tyArms := tyArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $kindPat:ident, $fieldPat:ident => $tyStx))
      idxArms := idxArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $kindPat:ident, $fieldPat:ident => $idxStx))
  let tyId := mkIdent (schema ++ `Ty)
  let idxId := mkIdent (schema ++ `index)
  elabCommand (← `(command|
    abbrev $tyId : {k : $kindTypeId} → $fieldId k → Type := fun {k} f => match k, f with
      $tyArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $idxId : {k : $kindTypeId} → $fieldId k → Nat := fun {k} f => match k, f with
      $idxArms:matchAlt*))
  -- The kind numbers, the classes and the widths.
  let mut kindIdxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut clsArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut widthArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, i) in specs.toList.zipIdx do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    let n := Syntax.mkNumLit (toString i)
    kindIdxArms := kindIdxArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident => $n))
    -- The class and its width are worked out **here**, by calling the same functions the
    -- definitions use, and emitted as numerals. A `classOf $sz` in the instance is a closed term
    -- the compiler evaluates once at run time and caches in a `lean_obj_once` cell, and a width
    -- that arrives that way makes `slot * width` a generic multiply with an overflow check
    -- instead of a multiply by a constant.
    let c := classOf spec.size
    let clsLit := Syntax.mkNumLit (toString c)
    let widthLit := Syntax.mkNumLit (toString (classWidth c))
    clsArms := clsArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => $clsLit))
    widthArms := widthArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => $widthLit))
  -- The field list of each kind.
  let mut fieldsArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, ft) in specs.zip fieldTypeIds do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    let elems ← spec.fields.mapM fun f =>
      `(term| $(mkIdent (ft.getId ++ f.name)):ident)
    fieldsArms := fieldsArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => [$elems,*]))
  let hasOwn := specs.any (!·.owns.isEmpty)
  let ownId := mkIdent (schema ++ `Own)
  let tgtId := mkIdent (schema ++ `target)
  let oidxId := mkIdent (schema ++ `oindex)
  let ownsId := mkIdent (schema ++ `ownsOf)
  -- `slotWidth_cls`, case by case: two kinds of one class have one width numeral, which `rfl`
  -- sees; two kinds of different classes have `h` between two distinct `Fin numCls` numerals,
  -- which `decide` refutes. `simp` is not used on `h`: it rewrites `(0 : Fin numCls) = 1` by
  -- `Fin.zero_eq_one_iff` to `numCls = 1`, which it then leaves standing, so a schema with a kind
  -- of class 0 and one of class 1 would fail.
  if hasOwn then
    elabCommand (← `(command|
      instance : OwnSchema $kindTypeId where
        Field := $fieldId
        Ty := $tyId
        kindIdx := fun k => match k with $kindIdxArms:matchAlt*
        kindIdx_lt k := by cases k <;> decide
        kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
        cls := fun k => match k with $clsArms:matchAlt*
        slotWidth := fun k => match k with $widthArms:matchAlt*
        slotWidth_lt k := by cases k <;> decide
        slotWidth_cls {k k'} h := by
          cases k <;> cases k' <;> first | rfl | exact absurd h (by decide)
        codec {k} f := by cases k <;> cases f <;> exact inferInstance
        index := $idxId
        index_fit {k} f := by cases k <;> cases f <;> decide
        index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [$idxId:ident]
        index_disj {k f g} h := by
          cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
        fields := fun k => match k with $fieldsArms:matchAlt*
        mem_fields {k} f := by cases k <;> cases f <;> simp
        Own := $ownId
        target := $tgtId
        oindex := $oidxId
        oindex_lt {k} o := by cases k <;> cases o <;> decide
        oindex_inj {k o o'} h := by cases k <;> cases o <;> cases o' <;> simp_all [$oidxId:ident]
        oindex_ne {k} f o := by cases k <;> cases f <;> cases o <;> decide
        owns := $ownsId
        mem_owns {k} o := by cases k <;> cases o <;> simp))
    return
  elabCommand (← `(command|
    instance : Schema $kindTypeId where
      Field := $fieldId
      Ty := $tyId
      kindIdx := fun k => match k with $kindIdxArms:matchAlt*
      kindIdx_lt k := by cases k <;> decide
      kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
      cls := fun k => match k with $clsArms:matchAlt*
      slotWidth := fun k => match k with $widthArms:matchAlt*
      slotWidth_lt k := by cases k <;> decide
      slotWidth_cls {k k'} h := by
        cases k <;> cases k' <;> first | rfl | exact absurd h (by decide)
      codec {k} f := by cases k <;> cases f <;> exact inferInstance
      index := $idxId
      index_fit {k} f := by cases k <;> cases f <;> decide
      index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [$idxId:ident]
      index_disj {k f g} h := by
        cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
      fields := fun k => match k with $fieldsArms:matchAlt*
      mem_fields {k} f := by cases k <;> cases f <;> simp))

/-- The `OwnSchema` instance, when the schema declares own fields: the own-field type of each
kind, the kind each field holds, the word it lives in, and the proofs. A kind with no own fields
gets `Empty`, so every kind has the instance and `owns` is `[]` for those. -/
private def elabOwnSchema (schemaId kindTypeId : Ident) (specs : Array KindSpec) :
    CommandElabM Unit := do
  let schema := schemaId.getId
  let ownId := mkIdent (schema ++ `Own)
  -- `Own`: the own-field type of each kind, or `Empty`.
  let mut ownArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for spec in specs do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    if spec.owns.isEmpty then
      ownArms := ownArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident => Empty))
    else
      let oid := mkIdent (ownTypeName schema spec.name)
      ownArms := ownArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident => $oid))
  elabCommand (← `(command|
    abbrev $ownId : $kindTypeId → Type := fun k => match k with $ownArms:matchAlt*))
  -- `target` and `oindex`: one arm per own field, and a vacuous arm for a kind with none.
  let mut tgtArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut oidxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for spec in specs do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    if spec.owns.isEmpty then
      tgtArms := tgtArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $kindPat:ident, o => nomatch o))
      oidxArms := oidxArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $kindPat:ident, o => nomatch o))
    else
      let oid := ownTypeName schema spec.name
      for o in spec.owns do
        let ownPat := mkIdent (oid ++ o.name)
        let tgt := mkIdent (kindCtorName schema o.target)
        let idx := Syntax.mkNumLit (toString o.index)
        tgtArms := tgtArms.push (← `(Lean.Parser.Term.matchAltExpr|
          | $kindPat:ident, $ownPat:ident => $tgt))
        oidxArms := oidxArms.push (← `(Lean.Parser.Term.matchAltExpr|
          | $kindPat:ident, $ownPat:ident => $idx))
  let tgtId := mkIdent (schema ++ `target)
  let oidxId := mkIdent (schema ++ `oindex)
  elabCommand (← `(command|
    abbrev $tgtId : {k : $kindTypeId} → $ownId k → $kindTypeId := fun {k} o => match k, o with
      $tgtArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $oidxId : {k : $kindTypeId} → $ownId k → Nat := fun {k} o => match k, o with
      $oidxArms:matchAlt*))
  -- The own-field list of each kind.
  let mut ownsArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for spec in specs do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    let oid := ownTypeName schema spec.name
    let elems ← spec.owns.mapM fun o => `(term| $(mkIdent (oid ++ o.name)):ident)
    ownsArms := ownsArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => [$elems,*]))
  let ownsId := mkIdent (schema ++ `ownsOf)
  elabCommand (← `(command|
    abbrev $ownsId : (k : $kindTypeId) → List ($ownId k) := fun k => match k with
      $ownsArms:matchAlt*))


/-- The `VecSchema` instance, when the schema declares a vector field: the vector-field type of each
kind, the type of its elements, the word it lives in, and the proofs. A kind with none gets `Empty`,
so every kind has the instance and `vecs` is `[]` for those. A schema with no vector field gets the
library's `noVecs`. -/
private def elabVecSchema (schemaId kindTypeId : Ident) (specs : Array KindSpec) :
    CommandElabM Unit := do
  let schema := schemaId.getId
  let vecId := mkIdent (schema ++ `VecOf)
  let vtyId := mkIdent (schema ++ `vecTy)
  let vidxId := mkIdent (schema ++ `vecIndex)
  let vecsId := mkIdent (schema ++ `vecsOf)
  let mut vecArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut tyArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut idxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut listArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for spec in specs do
    let kindPat := mkIdent (kindCtorName schema spec.name)
    let vt := vecTypeName schema spec.name
    if spec.vecs.isEmpty then
      vecArms := vecArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident => Empty))
      tyArms := tyArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident, v => nomatch v))
      idxArms := idxArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident, v => nomatch v))
    else
      vecArms := vecArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | $kindPat:ident => $(mkIdent vt)))
      for f in spec.vecs do
        let pat := mkIdent (vt ++ f.name)
        let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
        let idx := Syntax.mkNumLit (toString f.index)
        tyArms := tyArms.push (← `(Lean.Parser.Term.matchAltExpr|
          | $kindPat:ident, $pat:ident => $tyStx))
        idxArms := idxArms.push (← `(Lean.Parser.Term.matchAltExpr|
          | $kindPat:ident, $pat:ident => $idx))
    let elems ← spec.vecs.mapM fun f => `(term| $(mkIdent (vt ++ f.name)):ident)
    listArms := listArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => [$elems,*]))
  elabCommand (← `(command|
    abbrev $vecId : $kindTypeId → Type := fun k => match k with $vecArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $vtyId : {k : $kindTypeId} → $vecId k → Type := fun {k} v => match k, v with
      $tyArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $vidxId : {k : $kindTypeId} → $vecId k → Nat := fun {k} v => match k, v with
      $idxArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $vecsId : (k : $kindTypeId) → List ($vecId k) := fun k => match k with
      $listArms:matchAlt*))
  elabCommand (← `(command|
    instance : VecSchema $kindTypeId where
      Vec := $vecId
      VecTy := $vtyId
      vcodec {k} v := by cases k <;> cases v <;> exact inferInstance
      vindex := $vidxId
      vindex_lt {k} v := by cases k <;> cases v <;> decide
      vindex_inj {k v w} h := by
        cases k <;> cases v <;> cases w <;> first | rfl | exact absurd h (by decide)
      vindex_ne {k} f v := by cases k <;> cases f <;> cases v <;> decide
      vecs := $vecsId
      mem_vecs {k} v := by cases k <;> cases v <;> simp))


/-- The generic slot map a schema's store is: the owning one when the schema has an own field,
the plain one when it has none. The two carry the same data-field operations and the same laws
about them, under the same names, so a generated name resolves against whichever of them this
schema's store is. -/
private def storeBase (owning : Bool) : Name :=
  if owning then `_root_.FlatStore.MemPrim.OwnMap else `_root_.FlatStore.MemPrim.MemMap

/-- The laws about the vector fields of one kind: what each operation on a vector leaves of the
other fields, of the other objects and of the data, and what the vector itself reads back as.

It is its own function because `elabStore` is one of the largest definitions in the library and the
compiler has a budget for a definition's size; this is the part of it that grows with the number of
vector fields a schema has, squared. -/
private def elabVecLaws (schema : Name) (kindTypeId storeId : Ident) (specs : Array KindSpec)
    (fieldTypeIds : Array Ident) (spec : KindSpec) (ft : Ident) : CommandElabM Unit := do
  let ns := kindNamespace schema spec.name
  let ptrId := mkIdent (ptrTypeName schema spec.name)
  let aliveId := mkIdent (ns ++ `alive)
  -- Another vector field than the one written: its length, and its elements below the length,
  -- are as they were. A field of another kind, or another field of this kind, has a key that
  -- differs from this field's, which is what the generic laws ask.
  for f in spec.vecs do
    let vPat := mkIdent (vecTypeName schema spec.name ++ f.name)
    let elemStx ← liftTermElabM do PrettyPrinter.delab f.type
    let lenId := mkIdent (ns ++ lengthName f.name)
    let setAtId := mkIdent (ns ++ setAtName f.name)
    let setAllId := mkIdent (ns ++ setterName f.name)
    let pushId := mkIdent (ns ++ pushName f.name)
    let moveId := mkIdent (ns ++ moveName f.name)
    let capF := f.name.getString!.capitalize
    let mm (n : Name) := mkIdent (`_root_.FlatStore.MemPrim.MemMap ++ n)
    for (spec2, _) in specs.zip fieldTypeIds do
      let ns2 := kindNamespace schema spec2.name
      let ptr2Id := mkIdent (ptrTypeName schema spec2.name)
      for g in spec2.vecs do
        if spec2.name == spec.name && g.name == f.name then continue
        let wPat := mkIdent (vecTypeName schema spec2.name ++ g.name)
        let len2Id := mkIdent (ns2 ++ lengthName g.name)
        let vget2Id := mkIdent (ns2 ++ vgetName g.name)
        let capG := g.name.getString!
        -- The two keys differ: by kind number when the kinds differ, else by slot word.
        let kind1Id := mkIdent (kindCtorName schema spec.name)
        let kind2Id := mkIdent (kindCtorName schema spec2.name)
        let keyNe ← if spec2.name != spec.name then
            `(fun e => (by decide : ¬ (_root_.FlatStore.Schema.kindIdx $kind2Id =
              _root_.FlatStore.Schema.kindIdx $kind1Id)) (congrArg Prod.fst e))
          else
            `(fun e => (by decide :
              ¬ (_root_.FlatStore.VecSchema.vindex (K := $kindTypeId) (k := $kind1Id) $wPat =
                _root_.FlatStore.VecSchema.vindex (K := $kindTypeId) (k := $kind1Id) $vPat))
              (congrArg (fun t => t.2.2) e))
        let lenSetAtN := mkIdent (ns2 ++ Name.mkSimple (capG ++ "Length_set" ++ capF ++ "At"))
        let lenSetN := mkIdent (ns2 ++ Name.mkSimple (capG ++ "Length_set" ++ capF))
        elabCommand (← `(command|
          @[simp] theorem $lenSetAtN
              (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) (h : i < $lenId s p)
              (q : $ptr2Id) :
              $len2Id ($setAtId s p i x h) q = $len2Id s q :=
            $(mm `vlen_vset) s p $vPat i x h q $wPat))
        elabCommand (← `(command|
          theorem $(mkIdent (ns2 ++ Name.mkSimple (capG ++ "Get_set" ++ capF ++ "At")))
              (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) (h : i < $lenId s p)
              (q : $ptr2Id) (j : Nat) (hj : j < $len2Id s q) :
              $vget2Id ($setAtId s p i x h) q j (by rw [$lenSetAtN s p i x h q]; exact hj) =
                $vget2Id s q j hj :=
            $(mm `vget_vset_other) s p $vPat i x h q $wPat j hj $keyNe))
        elabCommand (← `(command|
          theorem $lenSetN
              (s : $storeId) (p : $ptrId) (arr : Array $elemStx) (q : $ptr2Id) :
              $len2Id ($setAllId s p arr) q = $len2Id s q :=
            $(mm `vlen_vnew_other) s p $vPat arr q $wPat $keyNe))
        elabCommand (← `(command|
          theorem $(mkIdent (ns2 ++ Name.mkSimple (capG ++ "Get_set" ++ capF)))
              (s : $storeId) (p : $ptrId) (arr : Array $elemStx) (q : $ptr2Id) (j : Nat)
              (hj : j < $len2Id s q) :
              $vget2Id ($setAllId s p arr) q j (by rw [$lenSetN s p arr q]; exact hj) =
                $vget2Id s q j hj :=
            $(mm `vget_vnew_other) s p $vPat arr q $wPat j hj $keyNe))
        let lenPushN := mkIdent (ns2 ++ Name.mkSimple (capG ++ "Length_push" ++ capF))
        elabCommand (← `(command|
          theorem $lenPushN
              (s : $storeId) (p : $ptrId) (x : $elemStx) (q : $ptr2Id) :
              $len2Id ($pushId s p x) q = $len2Id s q :=
            $(mm `vlen_vpush_other) s p $vPat x q $wPat $keyNe))
        elabCommand (← `(command|
          theorem $(mkIdent (ns2 ++ Name.mkSimple (capG ++ "Get_push" ++ capF)))
              (s : $storeId) (p : $ptrId) (x : $elemStx) (q : $ptr2Id) (j : Nat)
              (hj : j < $len2Id s q) :
              $vget2Id ($pushId s p x) q j (by rw [$lenPushN s p x q]; exact hj) =
                $vget2Id s q j hj :=
            $(mm `vget_vpush_other) s p $vPat x q $wPat j hj $keyNe))
        let lenMoveN := mkIdent (ns2 ++ Name.mkSimple (capG ++ "Length_move" ++ capF))
        elabCommand (← `(command|
          theorem $lenMoveN
              (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
              (hne : q.raw ≠ p.raw) (x : $ptr2Id) :
              $len2Id ($moveId s p q hp hq hne) x = $len2Id s x :=
            $(mm `vlen_vmove_other) s p $vPat q $vPat
              ⟨hp, hq, rfl, _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $vPat (Or.inr hne) $vPat⟩
              x $wPat $keyNe $keyNe))
        elabCommand (← `(command|
          theorem $(mkIdent (ns2 ++ Name.mkSimple (capG ++ "Get_move" ++ capF)))
              (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
              (hne : q.raw ≠ p.raw) (x : $ptr2Id) (j : Nat) (hj : j < $len2Id s x) :
              $vget2Id ($moveId s p q hp hq hne) x j
                  (by rw [$lenMoveN s p q hp hq hne x]; exact hj) = $vget2Id s x j hj :=
            $(mm `vget_vmove_other) s p $vPat q $vPat
              ⟨hp, hq, rfl, _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $vPat (Or.inr hne) $vPat⟩
              x $wPat j hj $keyNe $keyNe))
  -- Two vector fields of a kind are different, as a rewrite `own_tactic` finds: the side
  -- condition of the laws about a field that is not the one written.
  for f in spec.vecs do
    for g in spec.vecs do
      if f.name != g.name then
        let vf := mkIdent (vecTypeName schema spec.name ++ f.name)
        let vg := mkIdent (vecTypeName schema spec.name ++ g.name)
        let kind1Id := mkIdent (kindCtorName schema spec.name)
        elabCommand (← `(command|
          @[own_facts] theorem $(mkIdent (ns ++ Name.mkSimple ("vec_" ++ f.name.getString! ++ "_ne_" ++ g.name.getString!)))
              : (@Eq (_root_.FlatStore.VecSchema.Vec (K := $kindTypeId) $kind1Id) $vf $vg) = False :=
            eq_false (fun h => nomatch h)))
  -- The vector fields' laws: what each operation on a vector leaves, for every store.
  for f in spec.vecs do
    let vPat := mkIdent (vecTypeName schema spec.name ++ f.name)
    let elemStx ← liftTermElabM do PrettyPrinter.delab f.type
    let lenId := mkIdent (ns ++ lengthName f.name)
    let vgetId := mkIdent (ns ++ vgetName f.name)
    let setAtId := mkIdent (ns ++ setAtName f.name)
    let setAllId := mkIdent (ns ++ setterName f.name)
    let pushId := mkIdent (ns ++ pushName f.name)
    let moveId := mkIdent (ns ++ moveName f.name)
    let toArrId := mkIdent (ns ++ toArrayName f.name)
    let nm (suffix : String) := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ suffix))
    let capF := f.name.getString!.capitalize
    let mm (n : Name) := mkIdent (`_root_.FlatStore.MemPrim.MemMap ++ n)
    -- Writing an element.
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_set" ++ capF ++ "At")))
          (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) (h : i < $lenId s p)
          (q : $ptrId) : $lenId ($setAtId s p i x h) q = $lenId s q :=
        $(mm `vlen_vset) s p $vPat i x h q $vPat))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_set" ++ capF ++ "At_self")))
          (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) (h : i < $lenId s p) :
          $vgetId ($setAtId s p i x h) p i = x :=
        $(mm `vget_vset_self) s p $vPat i x h))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_set" ++ capF ++ "At_idx")))
          (s : $storeId) (p : $ptrId) (i j : Nat) (x : $elemStx) (h : i < $lenId s p)
          (hj : j < $lenId s p) (hij : j ≠ i) :
          $vgetId ($setAtId s p i x h) p j = $vgetId s p j hj :=
        $(mm `vget_vset_idx) s p $vPat i j x h hj hij))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_set" ++ capF ++ "At_obj")))
          (s : $storeId) (p q : $ptrId) (i j : Nat) (x : $elemStx) (h : i < $lenId s p)
          (hj : j < $lenId s q) (hne : q.raw ≠ p.raw) :
          $vgetId ($setAtId s p i x h) q j = $vgetId s q j hj :=
        $(mm `vget_vset_other) s p $vPat i x h q $vPat j hj
          (fun e => hne (congrArg (fun t => t.2.1) e))))
    -- Replacing the vector.
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_set" ++ capF)))
          (s : $storeId) (p : $ptrId) (arr : Array $elemStx) (hp : $aliveId s p) :
          $lenId ($setAllId s p arr) p = arr.size :=
        $(mm `vlen_vnew_self) s p $vPat arr hp))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_set" ++ capF ++ "_self")))
          (s : $storeId) (p : $ptrId) (arr : Array $elemStx) (hp : $aliveId s p) (i : Nat)
          (hi : i < arr.size) :
          $vgetId ($setAllId s p arr) p i
            (by unfold $lenId:ident $setAllId:ident
                rw [$(mm `vlen_vnew_self) s p $vPat arr hp]; exact hi) = arr[i] :=
        $(mm `vget_vnew_self) s p $vPat arr hp i hi))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "ToArray_set" ++ capF)))
          (s : $storeId) (p : $ptrId) (arr : Array $elemStx) (hp : $aliveId s p) :
          $toArrId ($setAllId s p arr) p = arr :=
        $(mm `vtoArray_vnew_self) s p $vPat arr hp))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_set" ++ capF ++ "_obj")))
          (s : $storeId) (p q : $ptrId) (arr : Array $elemStx) (hne : q.raw ≠ p.raw) :
          $lenId ($setAllId s p arr) q = $lenId s q :=
        $(mm `vlen_vnew_other) s p $vPat arr q $vPat (fun e => hne (congrArg (fun t => t.2.1) e))))
    -- Appending one element: the length is one more, the element appended is the last one, and
    -- every element that was there is where it was.
    let lenPushId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_push" ++ capF))
    elabCommand (← `(command|
      @[simp] theorem $lenPushId
          (s : $storeId) (p : $ptrId) (x : $elemStx) (hp : $aliveId s p) :
          $lenId ($pushId s p x) p = $lenId s p + 1 :=
        $(mm `vlen_vpush_self) s p $vPat x hp))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_push" ++ capF ++ "_last")))
          (s : $storeId) (p : $ptrId) (x : $elemStx) (hp : $aliveId s p) :
          $vgetId ($pushId s p x) p ($lenId s p)
            (by unfold $lenId:ident $pushId:ident
                rw [$(mm `vlen_vpush_self) s p $vPat x hp]; omega) = x :=
        $(mm `vget_vpush_last) s p $vPat x hp))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_push" ++ capF ++ "_old")))
          (s : $storeId) (p : $ptrId) (x : $elemStx) (hp : $aliveId s p) (i : Nat)
          (hi : i < $lenId s p) :
          $vgetId ($pushId s p x) p i (by rw [$lenPushId s p x hp]; omega) =
            $vgetId s p i hi :=
        $(mm `vget_vpush_old) s p $vPat x hp i hi))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "ToArray_push" ++ capF)))
          (s : $storeId) (p : $ptrId) (x : $elemStx) (hp : $aliveId s p) :
          $toArrId ($pushId s p x) p = ($toArrId s p).push x :=
        $(mm `vtoArray_vpush) s p $vPat x hp))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_push" ++ capF ++ "_obj")))
          (s : $storeId) (p q : $ptrId) (x : $elemStx) (hne : q.raw ≠ p.raw) :
          $lenId ($pushId s p x) q = $lenId s q :=
        $(mm `vlen_vpush_other) s p $vPat x q $vPat (fun e => hne (congrArg (fun t => t.2.1) e))))
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_push" ++ capF)))
          {k' : $kindTypeId} (s : $storeId) (p : $ptrId) (x : $elemStx) (q : Ptr k') :
          ($pushId s p x).alive q = s.alive q :=
        $(mm `alive_vpush) s p $vPat x q))
    -- Moving the vector: the length and the elements arrive, the field they left is empty, and
    -- the heap's top does not move because no block was made or given back.
    let movePf ← `(term|
      ⟨hp, hq, rfl, _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $vPat (Or.inr hne) $vPat⟩)
    let lenMoveId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_move" ++ capF))
    elabCommand (← `(command|
      @[simp] theorem $lenMoveId
          (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
          (hne : q.raw ≠ p.raw) : $lenId ($moveId s p q hp hq hne) q = $lenId s p :=
        $(mm `vlen_vmove_tgt) s p $vPat q $vPat $movePf))
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_move" ++ capF ++ "_src")))
          (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
          (hne : q.raw ≠ p.raw) : $lenId ($moveId s p q hp hq hne) p = 0 :=
        $(mm `vlen_vmove_src) s p $vPat q $vPat $movePf))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_move" ++ capF)))
          (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
          (hne : q.raw ≠ p.raw) (i : Nat) (hi : i < $lenId s p) :
          $vgetId ($moveId s p q hp hq hne) q i
              (by rw [$lenMoveId s p q hp hq hne]; exact hi) = $vgetId s p i hi :=
        $(mm `vget_vmove_self) s p q $vPat $movePf i hi))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "ToArray_move" ++ capF)))
          (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
          (hne : q.raw ≠ p.raw) : $toArrId ($moveId s p q hp hq hne) q = $toArrId s p :=
        $(mm `vtoArray_vmove_self) s p q $vPat $movePf))
    elabCommand (← `(command|
      theorem $(mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Length_move" ++ capF ++ "_obj")))
          (s : $storeId) (p q x : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
          (hne : q.raw ≠ p.raw) (h1 : x.raw ≠ p.raw) (h2 : x.raw ≠ q.raw) :
          $lenId ($moveId s p q hp hq hne) x = $lenId s x :=
        $(mm `vlen_vmove_other) s p $vPat q $vPat $movePf x $vPat
          (fun e => h1 (congrArg (fun t => t.2.1) e))
          (fun e => h2 (congrArg (fun t => t.2.1) e))))
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_move" ++ capF)))
          {k' : $kindTypeId} (s : $storeId) (p q : $ptrId) (hp : $aliveId s p)
          (hq : $aliveId s q) (hne : q.raw ≠ p.raw) (x : Ptr k') :
          ($moveId s p q hp hq hne).alive x = s.alive x :=
        $(mm `alive_vmove) s p $vPat q $vPat $movePf x))
    -- A vector's operations leave the liveness and every data field alone.
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_set" ++ capF)))
          {k' : $kindTypeId} (s : $storeId) (p : $ptrId)
          (arr : Array $elemStx) (q : Ptr k') :
          ($setAllId s p arr).alive q = s.alive q :=
        $(mm `alive_vnew) s p $vPat arr q))
    elabCommand (← `(command|
      @[simp] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_set" ++ capF ++ "At")))
          {k' : $kindTypeId} (s : $storeId) (p : $ptrId) (i : Nat)
          (x : $elemStx) (h : i < $lenId s p) (q : Ptr k') :
          ($setAtId s p i x h).alive q = s.alive q :=
        $(mm `alive_vset) s p $vPat i x h q))
    for g in spec.fields do
      let gGet := mkIdent (ns ++ g.name)
      let gTy ← liftTermElabM do PrettyPrinter.delab g.type
      elabCommand (← `(command|
        @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (g.name.getString! ++ "_set" ++ capF)))
            (s : $storeId) (p q : $ptrId) (arr : Array $elemStx) :
            ($gGet ($setAllId s p arr) q : $gTy) = $gGet s q :=
          $(mm `get_vnew) s p $vPat arr q $(mkIdent (ft.getId ++ g.name))))
      elabCommand (← `(command|
        @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (g.name.getString! ++ "_set" ++ capF ++ "At")))
            (s : $storeId) (p q : $ptrId) (i : Nat) (x : $elemStx) (h : i < $lenId s p) :
            ($gGet ($setAtId s p i x h) q : $gTy) = $gGet s q :=
          $(mm `get_vset) s p $vPat i x h q $(mkIdent (ft.getId ++ g.name))))
      elabCommand (← `(command|
        @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (g.name.getString! ++ "_push" ++ capF)))
            (s : $storeId) (p q : $ptrId) (x : $elemStx) :
            ($gGet ($pushId s p x) q : $gTy) = $gGet s q :=
          $(mm `get_vpush) s p $vPat x q $(mkIdent (ft.getId ++ g.name))))
      elabCommand (← `(command|
        @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (g.name.getString! ++ "_move" ++ capF)))
            (s : $storeId) (p q : $ptrId) (hp : $aliveId s p) (hq : $aliveId s q)
            (hne : q.raw ≠ p.raw) (x : $ptrId) :
            ($gGet ($moveId s p q hp hq hne) x : $gTy) = $gGet s x :=
          $(mm `get_vmove) s p $vPat q $vPat
            ⟨hp, hq, rfl, _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $vPat (Or.inr hne) $vPat⟩
            x $(mkIdent (ft.getId ++ g.name))))
    -- What a vector reads in a new object.
    let newId := mkIdent (ns ++ `new)
    let (binders0, args0, _) ← withFreshMacroScope do
      newLawInit ft (spec.fields.map fun f => (f.name, f.type))
    let (vbinders, vargs) ← vecBinders spec true
    let binders := binders0 ++ vbinders
    let args := args0 ++ vargs.map (⟨·.raw⟩)
    -- The two fields a nested field is laid out as take no argument of `new` of their own — the
    -- nested field's one argument is the rows — so these two laws are about the fields a user
    -- writes. What a nested field reads in a new object is `elabNestLaws`'s.
    let some myIdx := (writtenVecs spec).findIdx? (fun (name, _, _) => name == f.name) | continue
    let myArr := vargs[myIdx]!
    elabCommand (← `(command|
      @[simp, own_facts] theorem $(nm "Length_new") (s : $storeId) $binders* :
          $lenId ($newId s $args*).store ($newId s $args*).ptr = ($myArr).size := by
        unfold $newId:ident $lenId:ident
        try dsimp only
        simp +zetaDelta (maxDischargeDepth := 12) only [own_facts, *]))
    let getNewId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Get_new"))
    let ii := mkIdent (← MonadQuotation.addMacroScope `i)
    let hi := mkIdent (← MonadQuotation.addMacroScope `hi)
    elabCommand (← `(command|
      @[own_facts] theorem $getNewId (s : $storeId) $binders* ($ii : Nat) ($hi : $ii < ($myArr).size) :
          $vgetId ($newId s $args*).store ($newId s $args*).ptr $ii
            (by unfold $lenId:ident $newId:ident
                try dsimp only
                simp +zetaDelta (maxDischargeDepth := 12) only [own_facts, *] <;> omega) =
            ($myArr)[$ii] := by
        unfold $newId:ident $vgetId:ident
        try dsimp only
        simp +zetaDelta (maxDischargeDepth := 12) only [own_facts, *]))


/-- The operations of a kind's nested vector fields, `rows : Vec (Vec α)`.

**The representation is flat (CSR), not a block of blocks.** A nested field is laid out as two
plain vector fields — an offsets field of `UInt64` and a data field of `α` holding every row's
elements concatenated — so every operation below is operations of those two plain fields and index
arithmetic, and **no clause of `Wf`, `VecWf` or `FreeWf` and no fact of the allocator is new**:
two plain vector fields are exactly what the committed invariant already covers, `freeObj` already
gives both their blocks back, and there is no inner block that could leak.

Row `i` is the range `[off i, off (i+1))` of the data, counted **in elements, not words**. The
offsets carry the leading `0` (`FlatStore.rowStarts`), so `off` has one entry more than there are
rows; see the docstring there for why that convention and not the shorter one.

What each operation costs:

| operation | cost |
|---|---|
| `rowsLength`, `rowsRowStart`, `rowsRowLength`, `rowsGet`, `setRowsAt`, `pushRowsElem` | O(1) |
| `rowsRow`, `pushRows` | O(the row) |
| `rowsToArray`, `setRows`, `moveRows` | O(the field) — `moveRows` is two slot-word writes |

**Deliberately absent**: inserting into, or resizing, a row that is not the last. In this layout
that is O(the whole field), because every later row's elements move; a caller who needs it writes
`setRows` of the rows it wants. Making it O(1) needs the other representation — a block an inner
vector, the outer block's word holding the inner block's address — which `TODO.md` holds as the
option to take if and when someone needs it.

**The library guarantees a block; what goes inside a block is the codec's business.** A row of
variable-length records is written today over a plain `Vec UInt64` field with a codec that packs
and unpacks them, and needs nothing from here. -/
private def elabNestOps (schema : Name) (storeId : Ident) (spec : KindSpec) :
    CommandElabM Unit := do
  let ns := kindNamespace schema spec.name
  let ptrId := mkIdent (ptrTypeName schema spec.name)
  let aliveId := mkIdent (ns ++ `alive)
  let vt := vecTypeName schema spec.name
  for n in spec.nests do
    let offPat := mkIdent (vt ++ n.offName)
    let datPat := mkIdent (vt ++ n.datName)
    let elemStx ← liftTermElabM do PrettyPrinter.delab n.type
    -- The two hidden fields' own generated operations, which everything here is built from.
    let q (base : Name) (f : Name → Name) (suffix : String) : Ident :=
      mkIdent (ns ++ Name.mkSimple ((f base).getString! ++ suffix))
    let offLenId := q n.offName lengthName ""
    let offGetQId := q n.offName vgetName "?"
    let offSetAtBId := q n.offName setAtName "!"
    let offSetAllId := q n.offName setterName ""
    let offPushId := q n.offName pushName ""
    let datLenId := q n.datName lengthName ""
    let datGetQId := q n.datName vgetName "?"
    let datGetBId := q n.datName vgetName "!"
    let datSetAtQId := q n.datName setAtName "?"
    let datSetAtBId := q n.datName setAtName "!"
    let datSetAllId := q n.datName setterName ""
    let datPushId := q n.datName pushName ""
    -- The nested field's own names.
    let lenId := mkIdent (ns ++ lengthName n.name)
    let startId := mkIdent (ns ++ rowStartName n.name)
    let rowLenId := mkIdent (ns ++ rowLengthName n.name)
    let getId := mkIdent (ns ++ vgetName n.name)
    let getQId := mkIdent (ns ++ Name.mkSimple ((vgetName n.name).getString! ++ "?"))
    let getBId := mkIdent (ns ++ Name.mkSimple ((vgetName n.name).getString! ++ "!"))
    let setAtId := mkIdent (ns ++ setAtName n.name)
    let setAtQId := mkIdent (ns ++ Name.mkSimple ((setAtName n.name).getString! ++ "?"))
    let setAtBId := mkIdent (ns ++ Name.mkSimple ((setAtName n.name).getString! ++ "!"))
    let rowId := mkIdent (ns ++ rowName n.name)
    let toArrId := mkIdent (ns ++ toArrayName n.name)
    let setAllId := mkIdent (ns ++ setterName n.name)
    let pushId := mkIdent (ns ++ pushName n.name)
    let pushElemId := mkIdent (ns ++ pushElemName n.name)
    let moveId := mkIdent (ns ++ moveName n.name)
    let moveQId := mkIdent (ns ++ Name.mkSimple ((moveName n.name).getString! ++ "?"))
    let moveBId := mkIdent (ns ++ Name.mkSimple ((moveName n.name).getString! ++ "!"))
    let mm (nm : Name) := mkIdent (`_root_.FlatStore.MemPrim.MemMap ++ nm)
    -- The number of rows. A field that was never written, and a dead object's, have no block, so
    -- the offsets read as length `0` and this is `0 - 1 = 0` with no branch.
    elabCommand (← `(command|
      @[own_facts, reducible, inline] def $lenId (s : $storeId) (p : $ptrId) : Nat :=
        $offLenId s p - 1))
    -- Where a row begins in the data, in elements. `0` for a row that is not there, which is what
    -- makes `rowLength` of such a row `0`.
    elabCommand (← `(command|
      @[own_facts, inline] def $startId (s : $storeId) (p : $ptrId) (i : Nat) : Nat :=
        (($offGetQId s p i).getD 0).toNat))
    elabCommand (← `(command|
      @[own_facts, reducible, inline] def $rowLenId (s : $storeId) (p : $ptrId) (i : Nat) : Nat :=
        $startId s p (i + 1) - $startId s p i))
    -- Element `j` of row `i`, in the three forms a plain vector field's getter has. The read goes
    -- through the data field's own bounds check, so offsets a user has written by hand give a
    -- wrong answer and never a read outside a block. The proof the first form takes is therefore
    -- not what makes the read safe, and unlike a plain field's `vget` it does not buy the test
    -- away: `j < rowLength i` says nothing about the data's length, because nothing says the
    -- offsets lie inside the data. What it buys is the same thing it buys a plain field — the
    -- caller has to have established the index before it reads.
    elabCommand (← `(command|
      @[own_facts, inline] def $getId (s : $storeId) (p : $ptrId) (i j : Nat)
          (h : j < $rowLenId s p i := by own_tactic) : $elemStx :=
        $datGetBId s p ($startId s p i + j)))
    elabCommand (← `(command|
      @[inline] def $getQId (s : $storeId) (p : $ptrId) (i j : Nat) : Option $elemStx :=
        if j < $rowLenId s p i then $datGetQId s p ($startId s p i + j) else none))
    elabCommand (← `(command|
      @[inline] def $getBId (s : $storeId) (p : $ptrId) (i j : Nat) : $elemStx :=
        $datGetBId s p ($startId s p i + j)))
    -- Writing one element: the row's length does not change, so this is one write to the data.
    elabCommand (← `(command|
      @[own_facts, inline] def $setAtId (s : $storeId) (p : $ptrId) (i j : Nat) (x : $elemStx)
          (h : j < $rowLenId s p i := by own_tactic) : $storeId :=
        $datSetAtBId s p ($startId s p i + j) x))
    elabCommand (← `(command|
      @[inline] def $setAtQId (s : $storeId) (p : $ptrId) (i j : Nat) (x : $elemStx) :
          Option $storeId :=
        if j < $rowLenId s p i then $datSetAtQId s p ($startId s p i + j) x else none))
    elabCommand (← `(command|
      @[inline] def $setAtBId (s : $storeId) (p : $ptrId) (i j : Nat) (x : $elemStx) : $storeId :=
        $datSetAtBId s p ($startId s p i + j) x))
    -- One row, and the whole field. The row's start is read once for the whole row.
    elabCommand (← `(command|
      def $rowId (s : $storeId) (p : $ptrId) (i : Nat) : Array $elemStx :=
        let a := $startId s p i
        _root_.Array.ofFn (n := $rowLenId s p i) fun j => $datGetBId s p (a + j.val)))
    elabCommand (← `(command|
      def $toArrId (s : $storeId) (p : $ptrId) : Array (Array $elemStx) :=
        _root_.Array.ofFn (n := $lenId s p) fun i => $rowId s p i.val))
    -- The whole field at once: the offsets and the rows concatenated, two `vnew`s.
    elabCommand (← `(command|
      @[own_facts, inline] def $setAllId (s : $storeId) (p : $ptrId)
          (arrs : Array (Array $elemStx)) : $storeId :=
        $datSetAllId ($offSetAllId s p (_root_.FlatStore.rowStarts arrs)) p
          (_root_.Array.flatten arrs)))
    -- A whole row at the end: one offset and the row's elements, so O(the row) and not O(the
    -- field). The new offset is the data's length and the row's size, which is what the last
    -- offset already holds; a field with no offsets at all takes the leading `0` here.
    elabCommand (← `(command|
      @[own_facts, inline] def $pushId (s : $storeId) (p : $ptrId) (row : Array $elemStx) :
          $storeId :=
        let e := (($datLenId s p + row.size : Nat)).toUInt64
        let s := if $offLenId s p = 0 then $offSetAllId s p #[(0 : UInt64), e]
          else $offPushId s p e
        _root_.Array.foldl (fun s x => $datPushId s p x) s row))
    -- One element onto the last row: a push on the data and one more in the last offset, O(1). A
    -- field with no row to append to is left alone.
    elabCommand (← `(command|
      @[own_facts, inline] def $pushElemId (s : $storeId) (p : $ptrId) (x : $elemStx) :
          $storeId :=
        let m := $offLenId s p
        if m < 2 then s
        else $offSetAtBId ($datPushId s p x) p (m - 1) ((($offGetQId s p (m - 1)).getD 0) + 1)))
    -- The whole nested field moves: both underlying vectors move, by their addresses alone, so
    -- nothing is copied and the top does not move however many rows there are. The liveness of the
    -- second move is the first's, which moved no object in or out of life.
    elabCommand (← `(command|
      @[own_facts, inline] def $moveId (s : $storeId) (p q : $ptrId)
          (hp : $aliveId s p := by own_tactic) (hq : $aliveId s q := by own_tactic)
          (hne : q.raw ≠ p.raw := by own_tactic) : $storeId :=
        $(mm `vmove)
          ($(mm `vmove) s p $offPat q $offPat
            ⟨hp, hq, rfl,
              _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $offPat (Or.inr hne) $offPat⟩)
          p $datPat q $datPat
          ⟨($(mm `alive_vmove) s p $offPat q $offPat _ p).trans hp,
            ($(mm `alive_vmove) s p $offPat q $offPat _ q).trans hq, rfl,
            _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $datPat (Or.inr hne) $datPat⟩))
    elabCommand (← `(command|
      @[inline] def $moveQId (s : $storeId) (p q : $ptrId) : Option $storeId :=
        if h : $aliveId s p ∧ $aliveId s q ∧ q.raw ≠ p.raw then
          some ($moveId s p q h.1 h.2.1 h.2.2)
        else none))
    elabCommand (← `(command|
      @[inline] def $moveBId (s : $storeId) (p q : $ptrId) : $storeId :=
        if h : $aliveId s p ∧ $aliveId s q ∧ q.raw ≠ p.raw then
          $moveId s p q h.1 h.2.1 h.2.2
        else
          have : Inhabited $storeId := ⟨s⟩
          panic! "a dead object, or one object twice"))


/-- The laws about a kind's nested vector fields. Each is an existing plain-vector law of one of
the two fields the nested one is laid out as, plus index arithmetic: no new clause of the invariant
is at stake, so there is nothing here that is not a rewrite.

What is **not** here, and is covered by `Test/VecDiff.lean` against a model instead of by a
theorem, is the round trip `rowsToArray (setRows s p arrs) p = arrs`: that one is not a store fact
at all but a fact about `rowStarts` and `Array.flatten`, and it is the one piece of this layout
that would take a proof of its own. -/
private def elabNestLaws (schema : Name) (kindTypeId storeId : Ident) (spec : KindSpec)
    (ft : Ident) : CommandElabM Unit := do
  let ns := kindNamespace schema spec.name
  let ptrId := mkIdent (ptrTypeName schema spec.name)
  let aliveId := mkIdent (ns ++ `alive)
  let kindId := mkIdent (kindCtorName schema spec.name)
  let vt := vecTypeName schema spec.name
  for n in spec.nests do
    let offPat := mkIdent (vt ++ n.offName)
    let datPat := mkIdent (vt ++ n.datName)
    let elemStx ← liftTermElabM do PrettyPrinter.delab n.type
    let lenId := mkIdent (ns ++ lengthName n.name)
    let setAllId := mkIdent (ns ++ setterName n.name)
    let moveId := mkIdent (ns ++ moveName n.name)
    let offLenId := mkIdent (ns ++ lengthName n.offName)
    let capN := n.name.getString!.capitalize
    let nm (suffix : String) := mkIdent (ns ++ Name.mkSimple (n.name.getString! ++ suffix))
    let mm (nm : Name) := mkIdent (`_root_.FlatStore.MemPrim.MemMap ++ nm)
    -- The keys of the two fields differ: one kind, one object, two slot words. The offsets field
    -- is the one asked about in each law below, so its key stands on the left.
    let keyNe ← `(fun e => (by decide :
      ¬ (_root_.FlatStore.VecSchema.vindex (K := $kindTypeId) (k := $kindId) $offPat =
        _root_.FlatStore.VecSchema.vindex (K := $kindTypeId) (k := $kindId) $datPat))
      (congrArg (fun t => t.2.2) e))
    -- Building the field gives it exactly as many rows as the array has: the offsets are
    -- `rowStarts`, which has one entry a row and one more, and the data `vnew` on top of them
    -- leaves the offsets field alone because its key differs.
    elabCommand (← `(command|
      @[simp] theorem $(nm ("Length_set" ++ capN)) (s : $storeId) (p : $ptrId)
          (arrs : Array (Array $elemStx)) (hp : $aliveId s p) :
          $lenId ($setAllId s p arrs) p = arrs.size := by
        have h : $offLenId ($setAllId s p arrs) p = arrs.size + 1 :=
          (($(mm `vlen_vnew_other) _ p $datPat _ p $offPat $keyNe).trans
            ($(mm `vlen_vnew_self) s p $offPat _ hp)).trans
            (_root_.FlatStore.rowStarts_size arrs)
        show $offLenId ($setAllId s p arrs) p - 1 = arrs.size
        omega))
    -- Building it leaves every object's liveness alone, as the two `vnew`s do.
    elabCommand (← `(command|
      @[simp, own_facts] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_set" ++ capN)))
          {k' : $kindTypeId} (s : $storeId) (p : $ptrId) (arrs : Array (Array $elemStx))
          (q : Ptr k') : ($setAllId s p arrs).alive q = s.alive q :=
        (($(mm `alive_vnew) _ p $datPat _ q).trans ($(mm `alive_vnew) s p $offPat _ q))))
    -- A data field is not touched by it either.
    for g in spec.fields do
      let gGet := mkIdent (ns ++ g.name)
      let gTy ← liftTermElabM do PrettyPrinter.delab g.type
      let gPat := mkIdent (ft.getId ++ g.name)
      elabCommand (← `(command|
        @[simp] theorem $(mkIdent (ns ++ Name.mkSimple (g.name.getString! ++ "_set" ++ capN)))
            (s : $storeId) (p q : $ptrId) (arrs : Array (Array $elemStx)) :
            ($gGet ($setAllId s p arrs) q : $gTy) = $gGet s q :=
          (($(mm `get_vnew) _ p $datPat _ q $gPat).trans
            ($(mm `get_vnew) s p $offPat _ q $gPat))))
    -- A move takes the rows to the other object and leaves none behind: the offsets move, and the
    -- data move on top of them leaves the offsets alone.
    elabCommand (← `(command|
      @[simp] theorem $(nm ("Length_move" ++ capN)) (s : $storeId) (p q : $ptrId)
          (hp : $aliveId s p) (hq : $aliveId s q) (hne : q.raw ≠ p.raw) :
          $lenId ($moveId s p q hp hq hne) q = $lenId s p := by
        have h : $offLenId ($moveId s p q hp hq hne) q = $offLenId s p :=
          ($(mm `vlen_vmove_other) _ p $datPat q $datPat _ q $offPat $keyNe $keyNe).trans
            ($(mm `vlen_vmove_tgt) s p $offPat q $offPat _)
        show $offLenId ($moveId s p q hp hq hne) q - 1 = $offLenId s p - 1
        omega))
    elabCommand (← `(command|
      @[simp] theorem $(nm ("Length_move" ++ capN ++ "_src")) (s : $storeId) (p q : $ptrId)
          (hp : $aliveId s p) (hq : $aliveId s q) (hne : q.raw ≠ p.raw) :
          $lenId ($moveId s p q hp hq hne) p = 0 := by
        have h : $offLenId ($moveId s p q hp hq hne) p = 0 :=
          ($(mm `vlen_vmove_other) _ p $datPat q $datPat _ p $offPat $keyNe $keyNe).trans
            ($(mm `vlen_vmove_src) s p $offPat q $offPat _)
        show $offLenId ($moveId s p q hp hq hne) p - 1 = 0
        omega))
    elabCommand (← `(command|
      @[simp, own_facts] theorem $(mkIdent (ns ++ Name.mkSimple ("alive_move" ++ capN)))
          {k' : $kindTypeId} (s : $storeId) (p q : $ptrId) (hp : $aliveId s p)
          (hq : $aliveId s q) (hne : q.raw ≠ p.raw) (x : Ptr k') :
          ($moveId s p q hp hq hne).alive x = s.alive x :=
        (($(mm `alive_vmove) _ p $datPat q $datPat _ x).trans
          ($(mm `alive_vmove) s p $offPat q $offPat _ x))))


/-- The store: the generic `Mem`-based slot map itself, with the typed operations as the generic
ones at a concrete kind and field.

There is no separate representation, no `unsafeCast` and no `@[implemented_by]`: the generated
store **is** `MemMap`, or `OwnMap` when the schema has an own field, so its laws are the laws of
`Spec.lean` and `Own.lean` and nothing has to be related to anything. A kind and a field that are
concrete constructors reduce the class, the slot width, the field index and the codec at compile
time, so each access is one borrowed array get and a load.

One batch of names either way: the data fields get the same functions and the same theorems from
both maps, and `owning` only adds to the batch — `owned`, the own fields' reads, `put` and `take`,
and the laws about those. The one statement that differs is `free_dead`, which in an owning store
holds of an object nothing owns: refusing to free an owned object is what ownership is. -/
private def elabStore (owning : Bool) (schemaId kindTypeId : Ident) (fieldTypeIds : Array Ident)
    (specs : Array KindSpec) : CommandElabM Unit := do
  let schema := schemaId.getId
  let storeId := mkIdent (schema ++ `Store)
  let tyId := mkIdent (schema ++ `Ty)
  let base := storeBase owning
  elabCommand (← `(command| abbrev $storeId := $(mkIdent base) $kindTypeId))
  let emptyId := mkIdent (storeId.getId ++ `empty)
  elabCommand (← `(command| def $emptyId : $storeId := $(mkIdent (base ++ `empty))))
  -- `withCapacity`: an empty store with room for a stated number of objects of each kind, as one
  -- argument per kind named after it, each defaulting to `0`:
  --
  --     Graph.Store.withCapacity (node := n) (edge := 2 * n)
  --
  -- Room is per **size class**, because a table is: the counts of the kinds of one class are
  -- added up here and the class gets one entry, named by the first of those kinds. The store is
  -- `empty` whatever the numbers are — `withCapacity_eq_empty`, in `simp` and in `own_facts`, so
  -- a proof and `own_tactic` see `empty` and nothing about capacity reaches either.
  let capId := mkIdent (storeId.getId ++ `withCapacity)
  let capArgs := specs.map fun spec => mkIdent spec.name
  let mut capBinders :
      Array (TSyntax [`ident, ``Lean.Parser.Term.hole, ``Lean.Parser.Term.bracketedBinder]) := #[]
  for spec in specs do
    capBinders := capBinders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
      #[mkAtom "(", mkNullNode #[mkIdent spec.name],
        mkNullNode #[mkAtom ":", (← `(term| Nat)).raw],
        mkNullNode #[mkNode ``Lean.Parser.Term.binderDefault
          #[mkAtom ":=", (← `(term| 0)).raw]], mkAtom ")"]⟩
  -- One entry per class, in the order the classes first occur, with the counts of its kinds added.
  let mut capEntries : Array (Nat × Name × Array Name) := #[]
  for spec in specs do
    let c := classOf spec.size
    match capEntries.findIdx? (fun e => e.1 == c) with
    | some i =>
      let e := capEntries[i]!
      capEntries := capEntries.set! i (e.1, e.2.1, e.2.2.push spec.name)
    | none => capEntries := capEntries.push (c, spec.name, #[spec.name])
  let capList ← capEntries.mapM fun (_, kind, counts) => do
    let mut sum ← `(term| $(mkIdent counts[0]!):ident)
    for nm in counts.extract 1 counts.size do
      sum ← `(term| $sum + $(mkIdent nm):ident)
    `(term| ($(mkIdent (kindCtorName schema kind)):ident, $sum))
  elabCommand (← `(command|
    def $capId $capBinders* : $storeId := $(mkIdent (base ++ `withCapacity)) [$capList,*]))
  let capBinderAll : TSyntax ``Lean.Parser.Term.bracketedBinder :=
    ⟨mkNode ``Lean.Parser.Term.explicitBinder
      #[mkAtom "(", mkNullNode (capArgs.map (·.raw)),
        mkNullNode #[mkAtom ":", (← `(term| Nat)).raw], mkNullNode #[], mkAtom ")"]⟩
  elabCommand (← `(command|
    @[simp, own_facts] theorem $(mkIdent (storeId.getId ++ `withCapacity_eq_empty))
        $capBinderAll :
        $capId $capArgs* = $emptyId := by
      simp [$capId:ident, $emptyId:ident]))
  -- Every kind's pointer type first: an own field of one kind names the pointer type of another.
  for spec in specs do
    elabCommand (← `(command| abbrev $(mkIdent (ptrTypeName schema spec.name)) :=
      Ptr $(mkIdent (kindCtorName schema spec.name))))
    elabCommand (← `(command| abbrev $(mkIdent (ptrQTypeName schema spec.name)) :=
      Ptr? $(mkIdent (kindCtorName schema spec.name))))
  -- `alive` and `owned` of every kind first: an own field of one kind names the other kind's
  -- liveness and ownership in the conditions of its `put`.
  for spec in specs do
    let ns := kindNamespace schema spec.name
    let ptrId := mkIdent (ptrTypeName schema spec.name)
    -- Reducible, so that a liveness proof a user holds in this schema's words is the same
    -- proof as one in the store's words wherever the two meet: `own_tactic` unifies up to
    -- reducible unfolding, and a `def` would stop it there.
    elabCommand (← `(command|
      @[own_facts, reducible, inline] def $(mkIdent (ns ++ `alive)) (s : $storeId) (p : $ptrId) :
          Bool := s.alive p))
    if owning then
      -- Whether some own field holds the object: an owned one is freed through its owner, so
      -- `free` asks for a proof that none does, and the `?` and `!` forms test it.
      elabCommand (← `(command|
        @[own_facts, reducible, inline] def $(mkIdent (ns ++ `owned)) (s : $storeId)
            (p : $ptrId) : Bool := s.owned p))
  -- The `new` of each kind, for its law, which is declared at the end: the kind,
  -- its field type, its constructor's declared name, and whether this command declared it.
  let mut newLaws : Array (KindSpec × Ident × Ident × Name × Bool) := #[]
  -- The same for `newBatch`, whose law is declared in the same pass at the end.
  let mut newBatchLaws : Array (KindSpec × Ident × Ident × Name × Bool) := #[]
  for (spec, ft) in specs.zip fieldTypeIds do
    let ns := kindNamespace schema spec.name
    let kindId := mkIdent (kindCtorName schema spec.name)
    let ptrId := mkIdent (ptrTypeName schema spec.name)
    let oid := ownTypeName schema spec.name
    let aliveId := mkIdent (ns ++ `alive)
    -- `new`: the data fields in order, as named arguments; an own field starts empty.
    let newId := mkIdent (ns ++ `new)
    let (binders, vals) ← valueBinders spec (spec.fields.map (·.name))
    let (wrStx, pfStx) ← allocWriter kindId ft spec vals
    -- An owning store empties the new object's own fields, and the writes that do it are in the
    -- same straight line: `allocCW` is `allocW` handed that line (`ClearsOwns`) rather than a
    -- run over `owns k`.
    let newBody ← if owning then do
        let (clStx, clPfStx) ← clearWriter kindId spec
        `(s.allocCW $kindId $wrStx $clStx $pfStx $clPfStx)
      else if spec.vecs.isEmpty then
        `(s.allocW $kindId $wrStx $pfStx)
      else do
        let rId := mkIdent (← MonadQuotation.addMacroScope `r)
        let (_, vids) ← vecBinders spec false
        let chain ← vecChain schema spec rId vids
        `(let $rId := s.allocW $kindId $wrStx $pfStx; $chain)
    let (vbinders, _) ← vecBinders spec false
    let newOp ← declaredName (ns ++ `new)
    let newFresh := !(← getEnv).contains newOp
    -- The result type is written out rather than inferred: an inferred one is the type `allocW`
    -- gives, where the store and the handle have been unfolded to `OwnMap Graph.Kind` and
    -- `Ptr Graph.Kind.node`, and that is what `#check` and the error messages would then show.
    elabCommand (← `(command|
      @[own_facts, inline] def $newId (s : $storeId) $binders* $vbinders* :
          _root_.FlatStore.Alloced $ptrId $storeId :=
        $newBody))
    newLaws := newLaws.push (spec, ft, kindId, newOp, newFresh && (← getEnv).contains newOp)
    -- `newBatch`: `m` new objects in one go, the `i`-th taking each field's value from that
    -- field's function at `i`, with their pointers in order in a new array that has room for `m`. The size class's
    -- table is taken out of the store once for all of them (`MemMap.allocBatchW`), which an
    -- owning store has no counterpart of yet. Each field's function is named after the field with
    -- `At` after it, and the writer is `new`'s line written over fresh names, each `let`-bound to
    -- its field's function applied to `i`.
    unless owning || !spec.vecs.isEmpty do
      let iId := mkIdent (← MonadQuotation.addMacroScope `i)
      let mut bBinders :
          Array (TSyntax [`ident, ``Lean.Parser.Term.hole, ``Lean.Parser.Term.bracketedBinder]) :=
        #[]
      let mut atIds : Array Ident := #[]
      let mut vIds : Array Ident := #[]
      for f in spec.fields do
        let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
        let atId := mkIdent (Name.mkSimple (f.name.getString! ++ "At"))
        let fnTy ← `(Nat → $tyStx)
        bBinders := bBinders.push ⟨mkNode ``Lean.Parser.Term.explicitBinder
          #[mkAtom "(", mkNullNode #[atId],
            mkNullNode #[mkAtom ":", fnTy.raw], mkNullNode #[], mkAtom ")"]⟩
        atIds := atIds.push atId
        vIds := vIds.push (mkIdent (← withFreshMacroScope (MonadQuotation.addMacroScope `v)))
      let (wrW, pfW) ← allocWriter kindId ft spec (vIds.map (⟨·.raw⟩))
      let mut wrB := wrW
      let mut pfB := pfW
      for (atId, vId) in (atIds.zip vIds).reverse do
        wrB ← `(let $vId := $atId $iId; $wrB)
        pfB ← `(let $vId := $atId $iId; $pfB)
      let wrI ← `(fun ($iId : Nat) => $wrB)
      let pfI ← `(fun ($iId : Nat) => $pfB)
      let batchOp ← declaredName (ns ++ `newBatch)
      let batchFresh := !(← getEnv).contains batchOp
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ `newBatch)) (s : $storeId) (m : Nat) $bBinders* : Array $ptrId × $storeId :=
          s.allocBatchW $kindId $wrI $pfI m (Array.emptyWithCapacity m)))
      newBatchLaws := newBatchLaws.push
        (spec, ft, kindId, batchOp, batchFresh && (← getEnv).contains batchOp)
    let freeId := mkIdent (ns ++ `free)
    let ownedId := mkIdent (ns ++ `owned)
    if owning then
      elabCommand (← `(command|
        @[own_facts, inline] def $freeId (s : $storeId) (p : $ptrId)
            (h : $ownedId s p = false := by own_tactic) : $storeId := s.free p h))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ `free?)) (s : $storeId) (p : $ptrId) : Option $storeId :=
          s.free? p))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ `free!)) (s : $storeId) (p : $ptrId) : $storeId :=
          s.free! p))
    else
      elabCommand (← `(command|
        @[inline] def $freeId (s : $storeId) (p : $ptrId) : $storeId := s.free p))
    -- A getter, a setter and an unchecked getter per data field.
    for f in spec.fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let getId := mkIdent (ns ++ f.name)
      let setId := mkIdent (ns ++ setterName f.name)
      let uId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "U"))
      elabCommand (← `(command|
        @[inline] def $getId (s : $storeId) (p : $ptrId) : $tyStx :=
          (s.get p $fieldPat : $tyStx)))
      elabCommand (← `(command|
        @[own_facts, inline] def $setId (s : $storeId) (p : $ptrId) (v : $tyStx) : $storeId :=
          s.set p $fieldPat (show Schema.Ty (k := $kindId) $fieldPat from v)))
      elabCommand (← `(command|
        @[own_facts, inline] def $uId (s : $storeId) (p : $ptrId)
            (h : $aliveId s p := by own_tactic) : $tyStx :=
          (s.getA p $fieldPat h : $tyStx)))
      -- A write that skips the check, for a caller that already holds the liveness.
      let suId := mkIdent (ns ++ Name.mkSimple ((setterName f.name).getString! ++ "U"))
      elabCommand (← `(command|
        @[own_facts, inline] def $suId (s : $storeId) (p : $ptrId) (v : $tyStx)
            (h : $aliveId s p := by own_tactic) : $storeId :=
          s.setA p $fieldPat (show Schema.Ty (k := $kindId) $fieldPat from v) h))
      -- A read and a write back under one liveness check.
      let modId := mkIdent (ns ++ modifierName f.name)
      elabCommand (← `(command|
        @[own_facts, inline] def $modId (s : $storeId) (p : $ptrId) (g : $tyStx → $tyStx) :
            $storeId :=
          s.modify p $fieldPat
            (show Schema.Ty (k := $kindId) $fieldPat → Schema.Ty (k := $kindId) $fieldPat from g)))
    -- Two data fields of one object under one liveness check. One definition per kind rather than
    -- one per pair of fields: the two fields are arguments, and at a call site they are
    -- constructors, so the class, the width, the indices and the codecs are still literals.
    let get2Id := mkIdent (ns ++ `get2)
    elabCommand (← `(command|
      @[inline] def $get2Id (s : $storeId) (p : $ptrId) (f g : $ft) :
          @$tyId $kindId f × @$tyId $kindId g := s.get2 p f g))
    -- A field that holds a handle to its own kind threads a list through the store: a walk to
    -- read it, a walk to write along it, and a fold, named after the field. They are the generic
    -- loops of `Walk.lean` handed this kind's `alive` and this field's accessors, which are
    -- inlined into them where a loop is specialized. `walk` and `fold` test liveness once per
    -- object and pass the proof on, to the unchecked getter here and to the body.
    let ptrQId := mkIdent (ptrQTypeName schema spec.name)
    for f in spec.fields do
      -- The kind in the field's type is elaborated, so it carries the namespace the schema was
      -- declared in, which `schema` does not.
      let self := f.type.isAppOfArity ``FlatStore.Ptr? 2 &&
        f.type.appArg!.isConstOf ((← getCurrNamespace) ++ kindCtorName schema spec.name)
      unless self do continue
      let getId := mkIdent (ns ++ f.name)
      let uId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "U"))
      let cap := f.name.getString!.capitalize
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ Name.mkSimple ("walk" ++ cap))) (s : $storeId)
            (head : $ptrQId) (fuel : Nat) : _root_.FlatStore.Walk $aliveId s :=
          ⟨fun s p h => $uId s p h, head, fuel⟩))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ Name.mkSimple ("walk" ++ cap ++ "M")))
            (head : $ptrQId) (fuel : Nat) : _root_.FlatStore.WalkM $storeId $kindId :=
          ⟨fun s p => $getId s p, head, fuel⟩))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (ns ++ Name.mkSimple ("fold" ++ cap))) (s : $storeId)
            (head : $ptrQId) (fuel : Nat)
            (f : (s : $storeId) → (p : $ptrId) → $aliveId s p → $storeId) : $storeId :=
          _root_.FlatStore.foldWalk $aliveId (fun s p h => $uId s p h) f s fuel head.raw))
    -- The vector fields: length, element read, element write, whole-vector replace and read.
    -- Each of the first two and the write takes the index's bound as a proof in `autoParam`
    -- position, which `own_tactic` finds from the store's history or from a test; the `?` forms
    -- test it and the `!` forms test it and panic.
    for f in spec.vecs do
      let vPat := mkIdent (vecTypeName schema spec.name ++ f.name)
      let elemStx ← liftTermElabM do PrettyPrinter.delab f.type
      let lenId := mkIdent (ns ++ lengthName f.name)
      let vgetId := mkIdent (ns ++ vgetName f.name)
      let vgetQId := mkIdent (ns ++ Name.mkSimple ((vgetName f.name).getString! ++ "?"))
      let vgetBId := mkIdent (ns ++ Name.mkSimple ((vgetName f.name).getString! ++ "!"))
      let setAtId := mkIdent (ns ++ setAtName f.name)
      let setAtQId := mkIdent (ns ++ Name.mkSimple ((setAtName f.name).getString! ++ "?"))
      let setAtBId := mkIdent (ns ++ Name.mkSimple ((setAtName f.name).getString! ++ "!"))
      let setAllId := mkIdent (ns ++ setterName f.name)
      let pushId := mkIdent (ns ++ pushName f.name)
      let moveId := mkIdent (ns ++ moveName f.name)
      let moveQId := mkIdent (ns ++ Name.mkSimple ((moveName f.name).getString! ++ "?"))
      let moveBId := mkIdent (ns ++ Name.mkSimple ((moveName f.name).getString! ++ "!"))
      let toArrId := mkIdent (ns ++ toArrayName f.name)
      elabCommand (← `(command|
        @[own_facts, reducible, inline] def $lenId (s : $storeId) (p : $ptrId) : Nat :=
          s.vlen p $vPat))
      elabCommand (← `(command|
        @[own_facts, inline] def $vgetId (s : $storeId) (p : $ptrId) (i : Nat)
            (h : i < $lenId s p := by own_tactic) : $elemStx := s.vget p $vPat i h))
      elabCommand (← `(command|
        @[inline] def $vgetQId (s : $storeId) (p : $ptrId) (i : Nat) : Option $elemStx :=
          s.vget? p $vPat i))
      elabCommand (← `(command|
        @[inline] def $vgetBId (s : $storeId) (p : $ptrId) (i : Nat) : $elemStx :=
          s.vget! p $vPat i))
      elabCommand (← `(command|
        @[own_facts, inline] def $setAtId (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx)
            (h : i < $lenId s p := by own_tactic) : $storeId := s.vset p $vPat i x h))
      elabCommand (← `(command|
        @[inline] def $setAtQId (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) :
            Option $storeId := s.vset? p $vPat i x))
      elabCommand (← `(command|
        @[inline] def $setAtBId (s : $storeId) (p : $ptrId) (i : Nat) (x : $elemStx) :
            $storeId := s.vset! p $vPat i x))
      elabCommand (← `(command|
        @[own_facts, inline] def $setAllId (s : $storeId) (p : $ptrId) (arr : Array $elemStx) :
            $storeId := s.vnew p $vPat arr))
      -- Appending one element has no condition of its own — a dead object changes nothing, as
      -- `setXs` leaves one alone — so there is no `?` or `!` form, only this one.
      elabCommand (← `(command|
        @[own_facts, inline] def $pushId (s : $storeId) (p : $ptrId) (x : $elemStx) :
            $storeId := s.vpush p $vPat x))
      -- Moving the vector to another object's field of the same name: the address moves and
      -- nothing is copied. Two live objects and two different ones is a condition, so this one
      -- does have the three forms, the proofs in `autoParam` position as `put`'s are.
      elabCommand (← `(command|
        @[own_facts, inline] def $moveId (s : $storeId) (p q : $ptrId)
            (hp : $aliveId s p := by own_tactic) (hq : $aliveId s q := by own_tactic)
            (hne : q.raw ≠ p.raw := by own_tactic) : $storeId :=
          s.vmove p $vPat q $vPat
            ⟨hp, hq, rfl, _root_.FlatStore.MemPrim.vkey_ne_of_ptr_ne $vPat (Or.inr hne) $vPat⟩))
      elabCommand (← `(command|
        @[inline] def $moveQId (s : $storeId) (p q : $ptrId) : Option $storeId :=
          if h : $aliveId s p ∧ $aliveId s q ∧ q.raw ≠ p.raw then
            some ($moveId s p q h.1 h.2.1 h.2.2)
          else none))
      elabCommand (← `(command|
        @[inline] def $moveBId (s : $storeId) (p q : $ptrId) : $storeId :=
          if h : $aliveId s p ∧ $aliveId s q ∧ q.raw ≠ p.raw then
            $moveId s p q h.1 h.2.1 h.2.2
          else
            have : Inhabited $storeId := ⟨s⟩
            panic! "a dead object, or one object twice"))
      elabCommand (← `(command|
        @[inline] def $toArrId (s : $storeId) (p : $ptrId) : Array $elemStx :=
          s.vtoArray p $vPat))
    -- The nested vector fields, on top of the two plain ones each is laid out as.
    elabNestOps schema storeId spec
    -- The own fields: the child, the unchecked child, `put` and `take`. A kind with own fields
    -- is in an owning store, so this line of writes is the one its allocations empty them with.
    let (clStx, clPfStx) ← clearWriter kindId spec
    for o in spec.owns do
      let ownPat := mkIdent (oid ++ o.name)
      let tgtKindId := mkIdent (kindCtorName schema o.target)
      let tgtPtrId := mkIdent (ptrTypeName schema o.target)
      let tgtPtrQId := mkIdent (ptrQTypeName schema o.target)
      let getId := mkIdent (ns ++ o.name)
      let uId := mkIdent (ns ++ Name.mkSimple (o.name.getString! ++ "U"))
      let putId := mkIdent (ns ++ Name.mkSimple ("put" ++ o.name.getString!.capitalize))
      let takeId := mkIdent (ns ++ Name.mkSimple ("take" ++ o.name.getString!.capitalize))
      let tgtNs := kindNamespace schema o.target
      let tgtAliveId := mkIdent (tgtNs ++ `alive)
      let tgtOwnedId := mkIdent (tgtNs ++ `owned)
      elabCommand (← `(command|
        @[own_facts, reducible, inline] def $getId (s : $storeId) (p : $ptrId) :
            $tgtPtrQId := s.child p $ownPat))
      elabCommand (← `(command|
        @[own_facts, inline] def $uId (s : $storeId) (p : $ptrId)
            (h : $aliveId s p := by own_tactic) : $tgtPtrQId := s.childA p $ownPat h))
      -- `put` in its three forms: the conditions as proofs, as `none`, as a panic.
      elabCommand (← `(command|
        @[own_facts, inline] def $putId (s : $storeId) (p : $ptrId) (c : $tgtPtrId)
            (hp : $aliveId s p := by own_tactic) (hc : $tgtAliveId s c := by own_tactic)
            (hc0 : $tgtOwnedId s c = false := by own_tactic)
            (he : $getId s p = Ptr?.nil := by own_tactic) : $storeId :=
          s.put p $ownPat c hp hc hc0 he))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (putId.getId.getString! ++ "?" |> Name.mkSimple |> (ns ++ ·)))
            (s : $storeId) (p : $ptrId) (c : $tgtPtrId) : Option $storeId := s.put? p $ownPat c))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (putId.getId.getString! ++ "!" |> Name.mkSimple |> (ns ++ ·)))
            (s : $storeId) (p : $ptrId) (c : $tgtPtrId) : $storeId := s.put! p $ownPat c))
      elabCommand (← `(command|
        @[own_facts, inline] def $takeId (s : $storeId) (p : $ptrId)
            (h : $aliveId s p := by own_tactic) :
            _root_.FlatStore.Taken $tgtPtrQId $storeId :=
          s.take p $ownPat h))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (takeId.getId.getString! ++ "?" |> Name.mkSimple |> (ns ++ ·)))
            (s : $storeId) (p : $ptrId) :
            Option (_root_.FlatStore.Taken $tgtPtrQId $storeId) :=
          s.take? p $ownPat))
      elabCommand (← `(command|
        @[inline] def $(mkIdent (takeId.getId.getString! ++ "!" |> Name.mkSimple |> (ns ++ ·)))
            (s : $storeId) (p : $ptrId) :
            _root_.FlatStore.Taken $tgtPtrQId $storeId := s.take! p $ownPat))
      -- The mirror of `newInto`: allocate an object of **this** kind whose field holds a child
      -- that is already there and has no owner, which is the direction a chain or a tree built
      -- from the leaves up goes in. Its data fields are this kind's, so the writer is `new`'s.
      elabCommand (← `(command|
        @[own_facts, inline]
        def $(mkIdent (ns ++ Name.mkSimple ("newOwning" ++ o.name.getString!.capitalize)))
            (s : $storeId) (child : $tgtPtrId) $binders*
            (hc : $tgtAliveId s child := by own_tactic)
            (hc0 : $tgtOwnedId s child = false := by own_tactic) :
            _root_.FlatStore.Alloced $ptrId $storeId :=
          s.allocOwningCW $kindId $ownPat child $wrStx $clStx $pfStx $clPfStx hc hc0))
      -- Allocate straight into the field: the target kind's `new`, and the `put` with nothing
      -- in between, so a chain of own fields is built one operation per link.
      let some ti := specs.findIdx? (·.name == o.target) | throwError "unknown kind"
      let tgtSpec := specs[ti]!
      let tgtFt := fieldTypeIds[ti]!
      let tgtLabels := tgtSpec.fields.map (·.name)
      let (tgtBinders, tgtVals) ← valueBinders tgtSpec tgtLabels
      let (wrStx, pfStx) ← allocWriter tgtKindId tgtFt tgtSpec tgtVals
      let (tgtClStx, tgtClPfStx) ← clearWriter tgtKindId tgtSpec
      elabCommand (← `(command|
        @[own_facts, inline]
        def $(mkIdent (ns ++ Name.mkSimple ("newInto" ++ o.name.getString!.capitalize)))
            (s : $storeId) (p : $ptrId) $tgtBinders*
            (hp : $aliveId s p := by own_tactic)
            (he : $getId s p = Ptr?.nil := by own_tactic) :
            _root_.FlatStore.Alloced $tgtPtrId $storeId :=
          s.allocIntoCW p $ownPat $wrStx $tgtClStx $pfStx $tgtClPfStx hp he))
      -- A head insertion, when the kind the field holds has exactly one own field that holds its
      -- own kind — which is what makes the field the head of a list. The new object goes in the
      -- field and the old head goes under it, in one pass: `take`, `newInto` and `put` write three
      -- words twice each, and this writes two of them once: the field and the old head's
      -- back-pointer. The new object's link is still cleared by the allocation and then written,
      -- unless the list was empty. The field being empty is not a condition, so
      -- the only one left is that the object pushed onto is alive.
      let links := tgtSpec.owns.filter (·.target == o.target)
      if links.size == 1 then
        let link := links[0]!
        let linkPat := mkIdent (ownTypeName schema o.target ++ link.name)
        elabCommand (← `(command|
          @[own_facts, inline]
          def $(mkIdent (ns ++ pushName o.name))
              (s : $storeId) (p : $ptrId) $tgtBinders*
              (hp : $aliveId s p := by own_tactic) :
              _root_.FlatStore.Alloced $tgtPtrId $storeId :=
            s.pushOwnCW p $ownPat $linkPat rfl $wrStx $tgtClStx $pfStx $tgtClPfStx hp))
  -- A second pass for the laws, because each of the last three names another kind's operations:
  -- that a write to one kind leaves another kind's liveness alone is what carries a liveness proof
  -- across a write, and the same of an allocation across an allocation, so that one check covers a
  -- read of an object and a write back to it with other work in between.
  for (spec, ft) in specs.zip fieldTypeIds do
    let ns := kindNamespace schema spec.name
    let kindId := mkIdent (kindCtorName schema spec.name)
    let ptrId := mkIdent (ptrTypeName schema spec.name)
    let oid := ownTypeName schema spec.name
    let aliveId := mkIdent (ns ++ `alive)
    let freeId := mkIdent (ns ++ `free)
    -- The laws, which are the laws of the store.
    for f in spec.fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let getId := mkIdent (ns ++ f.name)
      let setId := mkIdent (ns ++ setterName f.name)
      let uId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "U"))
      let selfName := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "_set_self"))
      let deadName := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "_dead"))
      let uName := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "U_eq"))
      -- The write law of a dead handle is named after the setter, as `setLabelU_eq` is: a field
      -- `label` gets `label_dead` for the read and `setLabel_dead` for the write. A field whose
      -- own name is one of those takes it, and Lean reports that where the schema is written —
      -- `A.box.setLabel_dead has already been declared` — which is how `label_dead` and
      -- `label_set_self` have always answered a field named like one of them.
      let setDeadName := mkIdent (ns ++ Name.mkSimple ((setterName f.name).getString! ++ "_dead"))
      elabCommand (← `(command|
        theorem $selfName (s : $storeId) (p : $ptrId) (v : $tyStx) (h : $aliveId s p) :
            $getId ($setId s p v) p = v :=
          $(mkIdent (base ++ `get_set_self)) s p $fieldPat v h))
      elabCommand (← `(command|
        theorem $deadName (s : $storeId) (p : $ptrId) (h : $aliveId s p = false) :
            $getId s p =
              (_root_.FlatStore.Schema.dflt (k := $kindId) $fieldPat : $tyStx) :=
          $(mkIdent (base ++ `get_dead)) s p $fieldPat h))
      -- A write through a dead handle leaves the store itself alone, not only what reads back.
      elabCommand (← `(command|
        theorem $setDeadName (s : $storeId) (p : $ptrId) (v : $tyStx)
            (h : $aliveId s p = false) : $setId s p v = s :=
          $(mkIdent (base ++ `set_dead)) s p $fieldPat
            (show Schema.Ty (k := $kindId) $fieldPat from v) h))
      elabCommand (← `(command|
        theorem $uName (s : $storeId) (p : $ptrId) (h : $aliveId s p) :
            $uId s p h = $getId s p :=
          $(mkIdent (base ++ `getA_eq_get)) s p $fieldPat h))
      let suId := mkIdent (ns ++ Name.mkSimple ((setterName f.name).getString! ++ "U"))
      let suName := mkIdent (ns ++ Name.mkSimple ((setterName f.name).getString! ++ "U_eq"))
      elabCommand (← `(command|
        theorem $suName (s : $storeId) (p : $ptrId) (v : $tyStx) (h : $aliveId s p) :
            $suId s p v h = $setId s p v :=
          $(mkIdent (base ++ `setA_eq_set)) s p $fieldPat
            (show Schema.Ty (k := $kindId) $fieldPat from v) h))
      let modId := mkIdent (ns ++ modifierName f.name)
      let modName := mkIdent (ns ++ Name.mkSimple
        ((modifierName f.name).getString! ++ "_eq"))
      elabCommand (← `(command|
        theorem $modName (s : $storeId) (p : $ptrId) (g : $tyStx → $tyStx) :
            $modId s p g = $setId s p (g ($getId s p)) :=
          $(mkIdent (base ++ `modify_eq)) s p $fieldPat
            (show Schema.Ty (k := $kindId) $fieldPat → Schema.Ty (k := $kindId) $fieldPat
              from g)))
    let get2Id := mkIdent (ns ++ `get2)
    let get2Name := mkIdent (ns ++ `get2_eq)
    elabCommand (← `(command|
      theorem $get2Name (s : $storeId) (p : $ptrId) (f g : $ft) :
          $get2Id s p f g = (s.get p f, s.get p g) :=
        $(mkIdent (base ++ `get2_eq)) s p f g))
    -- Freeing kills the object. In an owning store that is so of an object nothing owns: `free`
    -- leaves an owned one alone, which is what makes an own field's child always alive.
    let freeDeadName := mkIdent (ns ++ `free_dead)
    if owning then
      let ownedId := mkIdent (ns ++ `owned)
      elabCommand (← `(command|
        theorem $freeDeadName (s : $storeId) (p : $ptrId) (h : $ownedId s p = false) :
            $aliveId ($freeId s p h) p = false :=
          _root_.FlatStore.MemPrim.OwnMap.free_dead s p h))
    else
      elabCommand (← `(command|
        theorem $freeDeadName (s : $storeId) (p : $ptrId) :
            $aliveId ($freeId s p) p = false :=
          (_root_.FlatStore.MemPrim.MemMap.free_dead s p).1))
    elabVecLaws schema kindTypeId storeId specs fieldTypeIds spec ft
    elabNestLaws schema kindTypeId storeId spec ft
    -- A write to one data field leaves every other data field of the kind alone.
    for f in spec.fields do
      for g in spec.fields do
        if f.name != g.name then
          let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
          let fPat := mkIdent (ft.getId ++ f.name)
          let gPat := mkIdent (ft.getId ++ g.name)
          let setId := mkIdent (ns ++ setterName f.name)
          let getId := mkIdent (ns ++ g.name)
          let lemName := mkIdent (ns ++ Name.mkSimple
            (g.name.getString! ++ "_set" ++ f.name.getString!.capitalize))
          elabCommand (← `(command|
            @[simp] theorem $lemName (s : $storeId) (p : $ptrId) (v : $tyStx) :
                $getId ($setId s p v) p = $getId s p :=
              $(mkIdent (base ++ `get_set_field)) s p (f := $fPat) (g := $gPat)
                (show Schema.Ty (k := $kindId) $fPat from v) (by intro he; cases he)))
    -- What a non-empty own field of a live object holds is alive: this is the invariant, and it
    -- is what lets a walk down an owned chain check nothing.
    for o in spec.owns do
      let ownPat := mkIdent (oid ++ o.name)
      let tgtKindId := mkIdent (kindCtorName schema o.target)
      let tgtAliveId := mkIdent (kindNamespace schema o.target ++ `alive)
      let getId := mkIdent (ns ++ o.name)
      let aliveChildId := mkIdent (ns ++ Name.mkSimple ("alive_" ++ o.name.getString!))
      elabCommand (← `(command|
        theorem $aliveChildId (s : $storeId) (p : $ptrId) (h : $aliveId s p)
            (hne : ($getId s p).raw ≠ 0) :
            $tgtAliveId s (⟨($getId s p).raw⟩ : Ptr $tgtKindId) :=
          _root_.FlatStore.MemPrim.OwnMap.alive_childA s p $ownPat h hne))
    -- A data write anywhere leaves a pointer's liveness alone, and so does an allocation of
    -- another kind, in either of the two forms.
    for (spec2, ft2) in specs.zip fieldTypeIds do
      let ns2 := kindNamespace schema spec2.name
      let ptr2Id := mkIdent (ptrTypeName schema spec2.name)
      for f in spec2.fields do
        let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
        let fieldPat := mkIdent (ft2.getId ++ f.name)
        let setId := mkIdent (ns2 ++ setterName f.name)
        let lemName := mkIdent (ns ++ Name.mkSimple
          ("alive_set_" ++ spec2.name.getString! ++ "_" ++ f.name.getString!))
        elabCommand (← `(command|
          @[simp, own_facts] theorem $lemName (s : $storeId) (p : $ptrId) (q : $ptr2Id)
              (v : $tyStx) : $aliveId ($setId s q v) p = $aliveId s p :=
            $(mkIdent (base ++ `alive_set)) s q $fieldPat v p))
      if spec2.name == spec.name then continue
      let kind2Id := mkIdent (kindCtorName schema spec2.name)
      let lemName := mkIdent (ns ++ Name.mkSimple ("alive_alloc_" ++ spec2.name.getString!))
      elabCommand (← `(command|
        @[simp, own_facts] theorem $lemName (s : $storeId) (p : $ptrId)
            (init : (f : $ft2) → @$tyId $kind2Id f) :
            $aliveId (s.alloc $kind2Id init).store p = $aliveId s p :=
          $(mkIdent (base ++ `alive_alloc_kind_ne)) s $kind2Id init p (by decide)))
      -- Two kinds with different kind numbers never name one object, which is what the
      -- `_other` laws of ownership ask for; `own_tactic` finds it here rather than deciding it.
      if owning then
        let distName := mkIdent (ns ++ Name.mkSimple ("distinct_" ++ spec2.name.getString!))
        elabCommand (← `(command|
          @[own_facts] theorem $distName (p : $ptrId) (q : $ptr2Id) :
              _root_.FlatStore.MemPrim.OwnMap.Distinct p q = True :=
            _root_.FlatStore.MemPrim.OwnMap.distinct_kind p q (by decide)))
      -- The same of `allocW`, which is the form a generated `new` has.
      let lemWName := mkIdent (ns ++ Name.mkSimple ("alive_allocW_" ++ spec2.name.getString!))
      elabCommand (← `(command|
        @[simp, own_facts] theorem $lemWName (s : $storeId) (p : $ptrId)
            (wr : _root_.FlatStore.Mem → Nat → _root_.FlatStore.Mem)
            (hw : _root_.FlatStore.MemPrim.WritesFields $kind2Id wr) :
            $aliveId (s.allocW $kind2Id wr hw).store p = $aliveId s p :=
          $(mkIdent (base ++ `alive_allocW_kind_ne)) s $kind2Id wr hw p (by decide)))
  -- The law of each kind's `new` and of each plain kind's `newBatch`, once every executable
  -- definition of the schema is there, so that elaborating the laws takes no macro scope a
  -- definition would have had.
  for (spec, ft, kindId, newOp, newOk) in newLaws do
    if newOk then
      elabNewLaw owning spec.name storeId kindId ft spec newOp
    else
      logError m!"`slot_schema` could not declare `{newOp}`, the constructor of kind \
        `{spec.name}` (see the error with this one), so its law `{newLawName newOp}` is not \
        declared either."
  for (spec, ft, kindId, batchOp, batchOk) in newBatchLaws do
    if batchOk then
      elabNewBatchLaw spec.name storeId kindId ft spec batchOp
    else
      logError m!"`slot_schema` could not declare `{batchOp}`, the batch constructor of kind \
        `{spec.name}` (see the error with this one), so its law `{newBatchLawName batchOp}` is \
        not declared either."


elab_rules : command
  | `(command| slot_schema $schemaId:ident where $kinds:slotKind*) => do
    let schema := schemaId.getId
    let kindTypeId := mkIdent (kindTypeName schema)
    -- Pass 0: the kind names, then what each field's type says. Both before anything is
    -- declared, so that a schema that does not make sense declares nothing. A name written
    -- twice is reported here, at the second one, rather than left to the `inductive` it would
    -- generate a repeated constructor for.
    let mut kindIdents : Array Ident := #[]
    let mut fieldStx : Array (Array (Ident × TSyntax `term)) := #[]
    for k in kinds do
      match k with
      | `(FlatStore.slotKind| $name:ident where $flds:slotField*) =>
        if kindIdents.any (·.getId == name.getId) then
          withRef name <| throwError "the schema `{schema}` has two kinds called \
            `{name.getId}`.\n\n\
            Each kind needs a name of its own: it becomes a constructor of `{kindTypeName schema}` \
            and the namespace its accessors live in."
        kindIdents := kindIdents.push name
        let mut fs : Array (Ident × TSyntax `term) := #[]
        for f in flds do
          match f with
          | `(FlatStore.slotField| $fname:ident : $ty:term) =>
            if fs.any (fun (g, _) => g.getId == fname.getId) then
              withRef fname <| throwError "the kind `{name.getId}` has two fields called \
                `{fname.getId}`.\n\n\
                Each field needs a name of its own: it is the name of the kind's accessors for \
                that field, as in `{kindNamespace schema name.getId ++ fname.getId}`."
            fs := fs.push (fname, ty)
          | _ => throwUnsupportedSyntax
        fieldStx := fieldStx.push fs
      | _ => throwUnsupportedSyntax
    let kindNames := kindIdents.map (·.getId)
    let forms ← fieldStx.mapM fun fs =>
      fs.mapM fun (fname, ty) => do pure (fname, ← classifyField schema kindNames fname ty)
    -- A vector field next to an own field is not supported yet: an own field's object is freed
    -- through its owner, and what that does to a block the object's vector holds is not decided.
    let anyOwn := forms.any fun fs => fs.any fun (_, f) => match f with | .own _ => true | _ => false
    if anyOwn then
      for (fs, fsForms) in fieldStx.zip forms do
        for ((fname, _), (_, form)) in fs.zip fsForms do
          let isVec := match form with
            | .vec _ | .nested _ => true
            | _ => false
          if isVec then
            withRef fname <| throwError "the vector field `{fname.getId}` cannot be used in a \
              schema that has an own field: this is not supported yet.\n\n\
              A schema has either own fields (`x : kind?`, which make the store an owning one) or \
              vector fields (`xs : Vec α`), not both. Keep the vector in a separate schema, or \
              hold its elements as objects with pointer fields."
    -- Pass 1: the kinds.
    let ctors ← kindIdents.mapM fun k => `(Lean.Parser.Command.ctor| | $k:ident)
    elabCommand (← `(command|
      inductive $kindTypeId where $ctors:ctor* deriving DecidableEq, Repr))
    -- Pass 2: one field type per kind.
    let mut fieldTypeIds : Array Ident := #[]
    for (kindId, fs) in kindIdents.zip forms do
      let ftId := mkIdent (fieldTypeName schema kindId.getId)
      fieldTypeIds := fieldTypeIds.push ftId
      let mut fctors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[]
      let mut octors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[]
      let mut vctors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[]
      for (name, form) in fs do
        match form with
        | .own _ => octors := octors.push (← `(Lean.Parser.Command.ctor| | $name:ident))
        | .vec _ => vctors := vctors.push (← `(Lean.Parser.Command.ctor| | $name:ident))
        | .nested _ =>
          -- Two plain vector fields, in the order they are laid out: the offsets, then the data.
          vctors := vctors.push (← `(Lean.Parser.Command.ctor|
            | $(mkIdent (offFieldName name.getId)):ident))
          vctors := vctors.push (← `(Lean.Parser.Command.ctor|
            | $(mkIdent (datFieldName name.getId)):ident))
        | .data _ => fctors := fctors.push (← `(Lean.Parser.Command.ctor| | $name:ident))
      -- A kind of own fields alone gets a field type with no constructors, and the arms the
      -- instance and `new` are built from are then empty matches. An own field takes a word of the
      -- slot as a data field does (`layout`), so such a kind has a slot, a class and a width like
      -- any other; `Test/OwnOnly.lean` runs everything generated for one. The grammar asks for at
      -- least one field per kind, so a kind with neither sort of field does not parse.
      elabCommand (← `(command|
        inductive $ftId where $fctors:ctor* deriving DecidableEq, Repr))
      -- The vector fields of the kind, when it has any.
      if !vctors.isEmpty then
        elabCommand (← `(command|
          inductive $(mkIdent (vecTypeName schema kindId.getId)) where $vctors:ctor*
            deriving DecidableEq, Repr))
      -- The own fields of the kind, when it has any.
      if !octors.isEmpty then
        elabCommand (← `(command|
          inductive $(mkIdent (ownTypeName schema kindId.getId)) where $octors:ctor*
            deriving DecidableEq, Repr))
    -- Pass 3: the widths, then the instance and the accessors.
    let mut kindSpecs : Array KindSpec := #[]
    for (kindId, fs) in kindIdents.zip forms do
      let mut raw : Array (Name × Expr × Nat) := #[]
      let mut rawOwns : Array (Name × Name) := #[]
      let mut rawVecs : Array (Name × Expr × Nat) := #[]
      let mut nests : Array NestSpec := #[]
      for (name, form) in fs do
        match form with
        | .own target => rawOwns := rawOwns.push (name.getId, target)
        | .nested ty =>
          -- Two words of the slot: an offsets field of `UInt64` and a data field of `α`.
          let (words, type, u64) ← liftTermElabM do
            let type ← instantiateMVars (← elabType ty)
            let words ← fieldWidth ty name.getId type
            pure (words, type, ← elabType (← `(UInt64)))
          let offName := offFieldName name.getId
          let datName := datFieldName name.getId
          rawVecs := rawVecs.push (offName, u64, 1)
          rawVecs := rawVecs.push (datName, type, words)
          nests := nests.push { name := name.getId, type, words, offName, datName }
        | .vec ty =>
          let (words, type) ← liftTermElabM do
            let type ← elabType ty
            let type ← instantiateMVars type
            let words ← fieldWidth ty name.getId type
            pure (words, type)
          rawVecs := rawVecs.push (name.getId, type, words)
        | .data ty =>
          let (words, type) ← liftTermElabM do
            let type ← elabType ty
            let type ← instantiateMVars type
            let words ← fieldWidth ty name.getId type
            pure (words, type)
          raw := raw.push (name.getId, type, words)
      let (fields, owns, vecs, size) := layout raw rawOwns rawVecs
      kindSpecs := kindSpecs.push { name := kindId.getId, fields, owns, vecs, nests, size }
    -- A schema with an own field gets the owning store, one without gets the plain one. Either
    -- way there is one store, called `Store`, and one set of accessors and laws under each kind.
    let owning := kindSpecs.any (!·.owns.isEmpty)
    if owning then
      elabOwnSchema schemaId kindTypeId kindSpecs
    elabSchemaInstance schemaId kindTypeId fieldTypeIds kindSpecs
    if kindSpecs.any (!·.vecs.isEmpty) then
      elabVecSchema schemaId kindTypeId kindSpecs
    elabStore owning schemaId kindTypeId fieldTypeIds kindSpecs

end FlatStore

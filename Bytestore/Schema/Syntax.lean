import Bytestore.Schema.Macro

/-!
# The `slot_schema` command

```lean
slot_schema Kind where
  | node => label : UInt32, firstEdge : PtrN Kind.edge
  | edge => src : Ptr Kind.node, dst : Ptr Kind.node, next : PtrN Kind.edge
```

The kinds, the field types, the `Schema` instance with its proofs, and the typed accessors are
generated. What each name is, and how a field's width is found, is in `Macro.lean`.

The command elaborates in three passes, because each needs what the one before it declared: the
kinds, then the field types (whose types may mention the kinds), then the instance and the
accessors (which need the widths, and so the field types' codecs).
-/

namespace Bytestore
open Lean Meta Elab Command Term Bytestore.Macro

/-- One field: `label : UInt32`. -/
syntax slotField := ident " : " term

/-- One kind: `| node => label : UInt32, firstEdge : PtrN Kind.edge`. -/
syntax slotKind := "| " ident " => " sepBy(slotField, ", ")

/-- A schema: the kinds and their fields. -/
syntax (name := slotSchema) "slot_schema " ident " where " withPosition((ppLine colGe slotKind)*) :
  command

/-- The field type of a kind: `Kind.node` becomes `Kind.NodeField`. -/
private def fieldTypeName (schema kind : Name) : Name :=
  Name.str schema ((kind.getString!.capitalize) ++ "Field")

/-- The namespace a kind's accessors live in: `Kind.node`. -/
private def kindNamespace (schema kind : Name) : Name := Name.str schema kind.getString!

/-- The name of a kind's pointer type: `Kind.node` becomes `Kind.Node`. Capitalised and outside
the kind's own namespace, so that a field type written `Ptr Kind.node` still resolves to
`Bytestore.Ptr` inside the generated declarations. -/
private def ptrTypeName (schema kind : Name) : Name :=
  Name.str schema kind.getString!.capitalize

/-- `setLabel` from `label`. -/
private def setterName (field : Name) : Name :=
  Name.mkSimple ("set" ++ field.getString!.capitalize)

/-- The `Schema` instance: the field types, the types of the fields, the kind numbers, the
classes and the widths, the indices and the field lists, with every proof by cases. -/
private def elabSchemaInstance (schemaId : Ident) (kindIdents fieldTypeIds : Array Ident)
    (specs : Array KindSpec) : CommandElabM Unit := do
  let schema := schemaId.getId
  -- `Field`: one arm per kind.
  let fieldArms ← (kindIdents.zip fieldTypeIds).mapM fun (k, ft) =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (schema ++ k.getId)):ident => $ft)
  let fieldId := mkIdent (schema ++ `Field)
  elabCommand (← `(command|
    abbrev $fieldId : $schemaId → Type := fun k => match k with $fieldArms:matchAlt*))
  -- `Ty`, `index`: one arm per kind and field.
  let mut tyArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut idxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, ft) in specs.zip fieldTypeIds do
    for f in spec.fields do
      let kindPat := mkIdent (schema ++ spec.name)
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
    abbrev $tyId : {k : $schemaId} → $fieldId k → Type := fun {k} f => match k, f with
      $tyArms:matchAlt*))
  elabCommand (← `(command|
    abbrev $idxId : {k : $schemaId} → $fieldId k → Nat := fun {k} f => match k, f with
      $idxArms:matchAlt*))
  -- The kind numbers, the classes and the widths.
  let mut kindIdxArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut clsArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut widthArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, i) in specs.toList.zipIdx do
    let kindPat := mkIdent (schema ++ spec.name)
    let n := Syntax.mkNumLit (toString i)
    let sz := Syntax.mkNumLit (toString spec.size)
    kindIdxArms := kindIdxArms.push (← `(Lean.Parser.Term.matchAltExpr| | $kindPat:ident => $n))
    clsArms := clsArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => classOf $sz))
    widthArms := widthArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => classWidth (classOf $sz)))
  -- The field list of each kind.
  let mut fieldsArms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for (spec, ft) in specs.zip fieldTypeIds do
    let kindPat := mkIdent (schema ++ spec.name)
    let elems ← spec.fields.mapM fun f =>
      `(term| $(mkIdent (ft.getId ++ f.name)):ident)
    fieldsArms := fieldsArms.push (← `(Lean.Parser.Term.matchAltExpr|
      | $kindPat:ident => [$elems,*]))
  elabCommand (← `(command|
    instance : Schema $schemaId where
      Field := $fieldId
      Ty := $tyId
      kindIdx := fun k => match k with $kindIdxArms:matchAlt*
      kindIdx_lt k := by cases k <;> decide
      kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
      cls := fun k => match k with $clsArms:matchAlt*
      cls_lt k := by cases k <;> decide
      slotWidth := fun k => match k with $widthArms:matchAlt*
      slotWidth_lt k := by cases k <;> decide
      slotWidth_cls {k k'} h := by cases k <;> cases k' <;> simp_all <;> decide
      codec {k} f := by cases k <;> cases f <;> exact inferInstance
      index := $idxId
      index_fit {k} f := by cases k <;> cases f <;> decide
      index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [$idxId:ident]
      index_disj {k f g} h := by
        cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
      fields := fun k => match k with $fieldsArms:matchAlt*
      mem_fields {k} f := by cases k <;> cases f <;> simp
      dflt {k} f := by cases k <;> cases f <;> exact default))

/-- The local names a destructured representation binds for class group `j`. -/
private def clsLocalNames (j : Nat) : Name × Name × Name × Name :=
  (Name.mkSimple s!"h{j}", Name.mkSimple s!"f{j}", Name.mkSimple s!"n{j}",
    Name.mkSimple s!"d{j}")

/-- The names of a class group's four fields in the representation. -/
private def clsFieldNames (j : Nat) : Name × Name × Name × Name :=
  (Name.mkSimple s!"hdr{j}", Name.mkSimple s!"fld{j}", Name.mkSimple s!"next{j}",
    Name.mkSimple s!"head{j}")

/-- The store: a representation with one group of four fields per class, the sealed store type,
the operations with their `implemented_by` wrappers, and the laws.

Every operation is the model's, so the laws below are the model's lemmas; only the run-time side
is generated, and it is linked by `implemented_by` on a wrapper that `unsafeCast`s the store to
the representation, exactly as `Spec.lean` does for `SlotMap`. -/
private def elabStore (schemaId : Ident) (fieldTypeIds : Array Ident) (specs : Array KindSpec) :
    CommandElabM Unit := do
  let schema := schemaId.getId
  let (classes, kindCls) := classesOf specs
  let repId := mkIdent (schema ++ `Rep)
  let storeId := mkIdent (schema ++ `Store)
  -- The representation: four fields per class.
  let mut repFields : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder) := #[]
  for j in [:classes.size] do
    let (h, f, n, hd) := clsFieldNames j
    repFields := repFields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(mkIdent h):ident : ByteArray))
    repFields := repFields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(mkIdent f):ident : ByteArray))
    repFields := repFields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(mkIdent n):ident : UInt64))
    repFields := repFields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(mkIdent hd):ident : UInt64))
  elabCommand (← `(command|
    structure $repId where $repFields:structSimpleBinder* deriving Inhabited))
  -- The store, and the plumbing to the model.
  elabCommand (← `(command|
    structure $storeId where
      private mk ::
      private sealed : Sealed (Model $schemaId)))
  let toModelId := mkIdent (storeId.getId ++ `toModel)
  let ofModelId := mkIdent (storeId.getId ++ `ofModel)
  elabCommand (← `(command|
    private noncomputable def $toModelId (s : $storeId) : Model $schemaId := s.sealed.val))
  elabCommand (← `(command|
    private noncomputable def $ofModelId (m : Model $schemaId) : $storeId := ⟨Sealed.wrap m⟩))
  let simpId := mkIdent (storeId.getId ++ `toModel_ofModel)
  elabCommand (← `(command|
    @[simp] private theorem $simpId (m : Model $schemaId) :
        $toModelId ($ofModelId m) = m := by
      simp [$toModelId:ident, $ofModelId:ident]))
  -- `empty`.
  let mut emptyArgs : Array Term := #[]
  for _ in [:classes.size] do
    emptyArgs := emptyArgs.push (← `(term| ByteArray.empty))
    emptyArgs := emptyArgs.push (← `(term| ByteArray.empty))
    emptyArgs := emptyArgs.push (← `(term| 0))
    emptyArgs := emptyArgs.push (← `(term| 0))
  let emptyImplId := mkIdent (storeId.getId ++ `emptyImpl)
  let emptyId := mkIdent (storeId.getId ++ `empty)
  elabCommand (← `(command|
    private unsafe def $emptyImplId : $storeId :=
      unsafeCast (show $repId from ⟨$emptyArgs,*⟩)))
  elabCommand (← `(command|
    @[implemented_by $emptyImplId] def $emptyId : $storeId := $ofModelId Model.empty))
  elabCommand (← `(command| instance : Inhabited $storeId := ⟨$emptyId⟩))
  -- One group of operations per kind.
  for ((spec, ft), i) in (specs.zip fieldTypeIds).toList.zipIdx do
    let ns := kindNamespace schema spec.name
    let kindId := mkIdent (schema ++ spec.name)
    let ptrId := mkIdent (ptrTypeName schema spec.name)
    elabCommand (← `(command| abbrev $ptrId := Ptr $kindId))
    let j := kindCls[i]!
    let (hN, fN, nN, hdN) := clsFieldNames j
    let hId := mkIdent hN; let fId := mkIdent fN; let nId := mkIdent nN; let hdId := mkIdent hdN
    let kd := Syntax.mkNumLit (toString i)
    let w := Syntax.mkNumLit (toString (classWidth (classOf spec.size)))
    -- `alive`.
    let aliveImplId := mkIdent (ns ++ `aliveImpl)
    let aliveId := mkIdent (ns ++ `alive)
    elabCommand (← `(command|
      @[inline] private unsafe def $aliveImplId (s : $storeId) (p : $ptrId) : Bool :=
        let r : $repId := unsafeCast s
        Impl.fitsW p && Runtime.aliveIn r.$hId:ident r.$nId:ident $kd p.raw.toUInt64))
    elabCommand (← `(command|
      @[implemented_by $aliveImplId] def $aliveId (s : $storeId) (p : $ptrId) : Bool :=
        Model.alive ($toModelId s) p))
    -- A getter and a setter per field.
    for f in spec.fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let idx := Syntax.mkNumLit (toString f.index)
      let words := Syntax.mkNumLit (toString f.words)
      let getImplId := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "Impl"))
      let getId := mkIdent (ns ++ f.name)
      elabCommand (← `(command|
        @[inline] private unsafe def $getImplId (s : $storeId) (p : $ptrId) : $tyStx :=
          let r : $repId := unsafeCast s
          if Impl.fitsW p && Runtime.aliveIn r.$hId:ident r.$nId:ident $kd p.raw.toUInt64 then
            FieldCodec.decW (α := $tyStx)
              (fun i => rdW r.$fId:ident (Runtime.offIn $w $idx p.raw.toUInt64 i.val))
          else default))
      elabCommand (← `(command|
        @[implemented_by $getImplId] def $getId (s : $storeId) (p : $ptrId) : $tyStx :=
          Model.get ($toModelId s) p $fieldPat))
      let setImplId := mkIdent (ns ++ Name.mkSimple ("set" ++ f.name.getString!.capitalize ++ "Impl"))
      let setId := mkIdent (ns ++ setterName f.name)
      -- The representation is rebuilt with this class's field array written.
      let mut setArgs : Array Term := #[]
      let mut pat : Array Term := #[]
      for j' in [:classes.size] do
        let (hL, fL, nL, dL) := clsLocalNames j'
        pat := pat.push (← `(term| $(mkIdent hL):ident))
        pat := pat.push (← `(term| $(mkIdent fL):ident))
        pat := pat.push (← `(term| $(mkIdent nL):ident))
        pat := pat.push (← `(term| $(mkIdent dL):ident))
        if j' = j then
          setArgs := setArgs.push (← `(term| $(mkIdent hL):ident))
          setArgs := setArgs.push (← `(term|
            wrWs $(mkIdent fL):ident (Runtime.offIn $w $idx p.raw.toUInt64 0) $words
              (FieldCodec.encW (α := $tyStx) v)))
          setArgs := setArgs.push (← `(term| $(mkIdent nL):ident))
          setArgs := setArgs.push (← `(term| $(mkIdent dL):ident))
        else
          setArgs := setArgs.push (← `(term| $(mkIdent hL):ident))
          setArgs := setArgs.push (← `(term| $(mkIdent fL):ident))
          setArgs := setArgs.push (← `(term| $(mkIdent nL):ident))
          setArgs := setArgs.push (← `(term| $(mkIdent dL):ident))
      -- The representation is taken apart before the write, so the array it writes is not
      -- shared with it: otherwise every write would copy the array.
      elabCommand (← `(command|
        @[inline] private unsafe def $setImplId (s : $storeId) (p : $ptrId) (v : $tyStx) :
            $storeId :=
          let r : $repId := unsafeCast s
          if Impl.fitsW p && Runtime.aliveIn r.$hId:ident r.$nId:ident $kd p.raw.toUInt64 then
            match r with
            | ⟨$pat,*⟩ => unsafeCast (show $repId from ⟨$setArgs,*⟩)
          else s))
      elabCommand (← `(command|
        @[implemented_by $setImplId] def $setId (s : $storeId) (p : $ptrId) (v : $tyStx) :
            $storeId := $ofModelId (Model.set ($toModelId s) p $fieldPat v)))
    -- `new`: the slot, then the fields at literal offsets.
    let newImplId := mkIdent (ns ++ `newImpl)
    let newId := mkIdent (ns ++ `new)
    let binders ← spec.fields.mapM fun f => do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      `(Lean.Parser.Term.funBinder| ($(mkIdent f.name):ident : $tyStx))
    let mut writes : Array (Term → CommandElabM Term) := #[]
    for f in spec.fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let idx := Syntax.mkNumLit (toString f.index)
      let words := Syntax.mkNumLit (toString f.words)
      let nameId := mkIdent f.name
      writes := writes.push fun body => `(term|
        let fld := wrWs fld (Runtime.offIn $w $idx q 0) $words
          (FieldCodec.encW (α := $tyStx) $nameId:ident)
        $body)
    let mut newArgs : Array Term := #[]
    let mut newPat : Array Term := #[]
    for j' in [:classes.size] do
      let (hL, fL, nL, dL) := clsLocalNames j'
      newPat := newPat.push (← `(term| $(mkIdent hL):ident))
      newPat := newPat.push (← `(term| $(mkIdent fL):ident))
      newPat := newPat.push (← `(term| $(mkIdent nL):ident))
      newPat := newPat.push (← `(term| $(mkIdent dL):ident))
      if j' = j then
        newArgs := newArgs.push (← `(term| hdr))
        newArgs := newArgs.push (← `(term| fld))
        newArgs := newArgs.push (← `(term| next))
        newArgs := newArgs.push (← `(term| head))
      else
        newArgs := newArgs.push (← `(term| $(mkIdent hL):ident))
        newArgs := newArgs.push (← `(term| $(mkIdent fL):ident))
        newArgs := newArgs.push (← `(term| $(mkIdent nL):ident))
        newArgs := newArgs.push (← `(term| $(mkIdent dL):ident))
    let initArms ← spec.fields.mapM fun f =>
      `(Lean.Parser.Term.matchAltExpr|
        | $(mkIdent (ft.getId ++ f.name)):ident => $(mkIdent f.name):ident)
    let mut newBody ← `(term|
      ((⟨q.toNat⟩ : $ptrId), (unsafeCast (show $repId from ⟨$newArgs,*⟩) : $storeId)))
    for wr in writes.reverse do
      newBody ← wr newBody
    let (hL, fL, nL, dL) := clsLocalNames j
    elabCommand (← `(command|
      @[inline] private unsafe def $newImplId := fun (s : $storeId) $binders* =>
        match (unsafeCast s : $repId) with
        | ⟨$newPat,*⟩ =>
          match Runtime.claimIn ⟨$(mkIdent hL):ident, $(mkIdent fL):ident, $(mkIdent nL):ident,
              $(mkIdent dL):ident⟩ $kd $w with
          | (q, ⟨hdr, fld, next, head⟩) => $newBody))
    elabCommand (← `(command|
      @[implemented_by $newImplId] def $newId := fun (s : $storeId) $binders* =>
        let pm := Model.alloc ($toModelId s) $kindId fun f => match f with $initArms:matchAlt*
        ((pm.1 : $ptrId), $ofModelId pm.2)))
    -- `free`.
    let freeImplId := mkIdent (ns ++ `freeImpl)
    let freeId := mkIdent (ns ++ `free)
    let mut freeArgs : Array Term := #[]
    for j' in [:classes.size] do
      let (hL, fL, nL, dL) := clsLocalNames j'
      if j' = j then
        freeArgs := freeArgs.push (← `(term| hdr))
        freeArgs := freeArgs.push (← `(term| fld))
        freeArgs := freeArgs.push (← `(term| next))
        freeArgs := freeArgs.push (← `(term| head))
      else
        freeArgs := freeArgs.push (← `(term| $(mkIdent hL):ident))
        freeArgs := freeArgs.push (← `(term| $(mkIdent fL):ident))
        freeArgs := freeArgs.push (← `(term| $(mkIdent nL):ident))
        freeArgs := freeArgs.push (← `(term| $(mkIdent dL):ident))
    elabCommand (← `(command|
      @[inline] private unsafe def $freeImplId (s : $storeId) (p : $ptrId) : $storeId :=
        let r : $repId := unsafeCast s
        if Impl.fitsW p && Runtime.aliveIn r.$hId:ident r.$nId:ident $kd p.raw.toUInt64 then
          match r with
          | ⟨$newPat,*⟩ =>
            match Runtime.freeIn ⟨$(mkIdent hL):ident, $(mkIdent fL):ident, $(mkIdent nL):ident,
                $(mkIdent dL):ident⟩ p.raw.toUInt64 with
            | ⟨hdr, fld, next, head⟩ => unsafeCast (show $repId from ⟨$freeArgs,*⟩)
        else s))
    elabCommand (← `(command|
      @[implemented_by $freeImplId] def $freeId (s : $storeId) (p : $ptrId) : $storeId :=
        $ofModelId (Model.free ($toModelId s) p)))
    -- The laws of this kind.
    let freeDeadName := mkIdent (ns ++ `free_dead)
    for f in spec.fields do
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let getId := mkIdent (ns ++ f.name)
      let setId := mkIdent (ns ++ setterName f.name)
      let selfName := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "_set_self"))
      let deadName := mkIdent (ns ++ Name.mkSimple (f.name.getString! ++ "_dead"))
      elabCommand (← `(command|
        theorem $selfName (s : $storeId) (p : $ptrId) (v : $tyStx) (h : $aliveId s p) :
            $getId ($setId s p v) p = v := by
          simp only [$getId:ident, $setId:ident, $aliveId:ident, $simpId:ident]
          exact Model.get_set_self _ p $fieldPat v h))
      elabCommand (← `(command|
        theorem $deadName (s : $storeId) (p : $ptrId) (h : $aliveId s p = false) :
            $getId s p = default := by
          simp only [$getId:ident, $aliveId:ident]
          exact Model.get_dead _ p $fieldPat h))
    elabCommand (← `(command|
      theorem $freeDeadName (s : $storeId) (p : $ptrId) : $aliveId ($freeId s p) p = false := by
        simp only [$aliveId:ident, $freeId:ident, $simpId:ident]
        exact (Model.free_dead _ p).1))


/-- The typed accessors: a getter and a setter per field, of the field's own type, and `new`
per kind. -/
private def elabAccessors (schemaId : Ident) (_kindIdents fieldTypeIds : Array Ident)
    (specs : Array KindSpec) : CommandElabM Unit := do
  let schema := schemaId.getId
  for (spec, ft) in specs.zip fieldTypeIds do
    let ns := kindNamespace schema spec.name
    let kindId := mkIdent (schema ++ spec.name)
    let ptrId := mkIdent (ptrTypeName schema spec.name)
    elabCommand (← `(command| abbrev $ptrId := Ptr $kindId))
    for f in spec.fields do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      let fieldPat := mkIdent (ft.getId ++ f.name)
      let getId := mkIdent (ns ++ f.name)
      let setId := mkIdent (ns ++ setterName f.name)
      elabCommand (← `(command|
        @[inline] def $getId (s : SlotMap $schemaId) (p : $ptrId) : $tyStx :=
          s.get p $fieldPat))
      elabCommand (← `(command|
        @[inline] def $setId (s : SlotMap $schemaId) (p : $ptrId) (v : $tyStx) :
            SlotMap $schemaId := s.set p $fieldPat v))
    -- `new`, with one argument per field in the order written.
    let newId := mkIdent (ns ++ `new)
    let binders ← spec.fields.mapM fun f => do
      let tyStx ← liftTermElabM do PrettyPrinter.delab f.type
      `(Lean.Parser.Term.funBinder| ($(mkIdent f.name):ident : $tyStx))
    let initArms ← spec.fields.mapM fun f =>
      `(Lean.Parser.Term.matchAltExpr|
        | $(mkIdent (ft.getId ++ f.name)):ident => $(mkIdent f.name):ident)
    elabCommand (← `(command|
      @[inline] def $newId := fun (s : SlotMap $schemaId) $binders* =>
        s.alloc $kindId fun f => match f with $initArms:matchAlt*))

elab_rules : command
  | `(command| slot_schema $schemaId:ident where $kinds:slotKind*) => do
    let schema := schemaId.getId
    -- Pass 1: the kinds.
    let kindIdents := kinds.map fun k =>
      match k with
      | `(Bytestore.slotKind| | $name:ident => $_:slotField,*) => name
      | _ => default
    let ctors ← kindIdents.mapM fun k => `(Lean.Parser.Command.ctor| | $k:ident)
    elabCommand (← `(command|
      inductive $schemaId where $ctors:ctor* deriving DecidableEq, Repr))
    -- Pass 2: one field type per kind.
    let mut fieldTypeIds : Array Ident := #[]
    for k in kinds do
      match k with
      | `(Bytestore.slotKind| | $kindId:ident => $flds:slotField,*) =>
        let ftName := fieldTypeName schema kindId.getId
        let ftId := mkIdent ftName
        fieldTypeIds := fieldTypeIds.push ftId
        let fctors ← flds.getElems.mapM fun f =>
          match f with
          | `(Bytestore.slotField| $name:ident : $_:term) => `(Lean.Parser.Command.ctor| | $name:ident)
          | _ => throwUnsupportedSyntax
        elabCommand (← `(command|
          inductive $ftId where $fctors:ctor* deriving DecidableEq, Repr))
      | _ => throwUnsupportedSyntax
    -- Pass 3: the widths, then the instance and the accessors.
    let mut kindSpecs : Array KindSpec := #[]
    for k in kinds do
      match k with
      | `(Bytestore.slotKind| | $kindId:ident => $flds:slotField,*) =>
        let mut raw : Array (Name × Expr × Nat) := #[]
        for f in flds.getElems do
          match f with
          | `(Bytestore.slotField| $name:ident : $ty:term) =>
            let (fname, words, type) ← liftTermElabM do
              let type ← elabType ty
              let type ← instantiateMVars type
              let words ← fieldWidth ty name.getId type
              pure (name.getId, words, type)
            raw := raw.push (fname, type, words)
          | _ => throwUnsupportedSyntax
        let (fields, size) := layout raw
        kindSpecs := kindSpecs.push { name := kindId.getId, fields, size }
      | _ => throwUnsupportedSyntax
    elabSchemaInstance schemaId kindIdents fieldTypeIds kindSpecs
    elabStore schemaId fieldTypeIds kindSpecs

end Bytestore

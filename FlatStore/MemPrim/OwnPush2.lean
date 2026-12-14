import FlatStore.MemPrim.Own

/-!
# Two pushes in one pass

`OwnStore.pushOwn2CW` pushes two objects onto the same own list, and `pushOwn2CW_eq` says it is two
`pushOwnCW`s. The intermediate head — the first object, written into the field of `n` and read
back by the second push — is never written, and the first object's back-pointer is written once.

What the proof needs beyond `Own.lean` is that an allocation commutes with a write to the own
word of an object that is alive: the second allocation of the one pass happens before the writes
the first push makes, and in the two pushes it happens after them.
-/

namespace FlatStore
namespace MemPrim
open Schema OwnSchema

variable {K : Type} [OwnSchema K]

/-- Any allocation keeps the invariant, whatever its run of writes writes: `claim` alone decides
the header, the free list and the next slot, and `wr` only ever reaches the field memory, which
`Wf` says nothing about. `wf_allocW` gets the same conclusion from `WritesFields`, which this does
not need. -/
theorem wf_allocW_any {st : Store K} (h : Wf st) (k : K) (wr : Mem → Nat → Mem) :
    Wf (st.allocW k wr).2 := by
  rw [allocW_eq']
  refine ⟨fun c => ?_⟩
  show TabWf ((st.tabs.set (cls k).val (allocTabW (st.tab (cls k)) k wr) (cls k).isLt)[c.val])
  by_cases hc : c = cls k
  · subst hc
    rw [Vector.getElem_set_self]
    exact tabWf_fld (tabWf_claim (h.tabs (cls k)) (kindIdx k)) _
  · rw [Vector.getElem_set_ne (cls k).isLt c.isLt (fun e => hc (Fin.ext e.symm))]
    exact h.tabs c

/-- A field write across an address outside the window it is not in. -/
theorem writeField_write_comm (m : Mem) {k : K} (f : Field k) (v : Ty f) (o a w : Nat)
    (ha : a < o ∨ o + (codec f).words ≤ a) :
    writeField (m.write a w) o f v = (writeField m o f v).write a w := by
  apply Mem.ext
  intro j
  rw [Mem.read_write]
  by_cases hj : o ≤ j ∧ j < o + (codec f).words
  · have hne : j ≠ a := by omega
    rw [read_writeField_self _ _ _ _ hj.1 hj.2, ite_eq_right_iff.mpr (absurd · hne),
      read_writeField_self _ _ _ _ hj.1 hj.2]
  · rw [read_writeField_other _ _ _ _ hj]
    split
    · rename_i h; subst h; rw [Mem.read_write_self]
    · rename_i h; rw [read_writeField_other _ _ _ _ hj, Mem.read_write, ite_eq_right_iff.mpr (absurd · h)]

theorem initFields_write_comm {k : K} (init : (f : Field k) → Ty f) (fs : List (Field k))
    (m : Mem) (base a w : Nat) (ha : a < base ∨ base + slotWidth k ≤ a) :
    initFields (K := K) (m.write a w) base init fs = (initFields (K := K) m base init fs).write a w := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    simp only [initFields]
    rw [writeField_write_comm _ f _ _ _ _ (by have := index_fit (K := K) f; omega), ih]

theorem clearOwnsAt_write_comm {k : K} (os : List (Own k)) (m : Mem) (base a w : Nat)
    (ha : a < base ∨ base + slotWidth k ≤ a) :
    (OwnStore.clearOwnsAt m base os).write a w = OwnStore.clearOwnsAt (m.write a w) base os := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    simp only [OwnStore.clearOwnsAt]
    have hlt := oindex_lt (K := K) o
    rw [Mem.write_comm _ (by omega : a ≠ base + oindex o), ih (m.write (base + oindex o) 0)]

/-- The run of writes `allocW` makes leaves a write outside the new slot where it is. -/
theorem allocWriter_write_comm {k : K} (wr : Mem → Nat → Mem) (hw : WritesFields k wr)
    (m : Mem) (base a w : Nat) (ha : a < base ∨ base + slotWidth k ≤ a) :
    OwnStore.clearOwnsAt (wr (m.write a w) base) base (owns k) =
      (OwnStore.clearOwnsAt (wr m base) base (owns k)).write a w := by
  obtain ⟨init, hi⟩ := hw
  rw [hi, hi, initFields_write_comm _ _ _ _ _ _ ha, clearOwnsAt_write_comm _ _ _ _ _ ha]

/-- Two slots' words, at a width that fits an own field's index, do not overlap. -/
theorem disjoint_of_slot_ne {w s s' j : Nat} (hs : s ≠ s') (hj : j < w) :
    s' * w + j < s * w ∨ s * w + w ≤ s' * w + j := by
  rcases Nat.lt_or_gt_of_ne hs with h | h
  · right
    have : (s + 1) * w ≤ s' * w := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at this
    omega
  · left
    have : (s' + 1) * w ≤ s * w := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at this
    omega

/-- Own fields at different slots never share an address: a slot's own words all sit inside its
own window, and distinct slots have disjoint windows. -/
theorem oaddr_ne_of_slot_ne {k k' : K} (hc : cls k = cls k') {x : Ptr k} {y : Ptr k'}
    (hs : slotOf x.raw ≠ slotOf y.raw) (o : Own k) (o' : Own k') : OwnStore.oaddr x o ≠ OwnStore.oaddr y o' := by
  unfold OwnStore.oaddr
  rw [slotWidth_cls hc, slotBase_eq, slotBase_eq]
  intro he
  have hj := oindex_lt (K := K) o
  have hj' := oindex_lt (K := K) o'
  rw [slotWidth_cls hc] at hj
  rcases disjoint_of_slot_ne (w := slotWidth k') (s := slotOf y.raw) (s' := slotOf x.raw) hs.symm hj
      with h | h
  · omega
  · omega

/-- `Store.allocW` as a `claim` and a `modifyTab`, `alloc_eq`'s shape with the field list read off
replaced by the run of writes. -/
theorem allocW_eq_modifyTab (st : Store K) (k : K) (wr' : Mem → Nat → Mem) :
    st.allocW k wr' =
      (⟨(claim (st.tab (cls k)) (kindIdx k)).1⟩, st.modifyTab (cls k) fun t => allocTabW t k wr') := by
  rw [allocW_eq', modifyTab_eq]; rfl

/-- The run of writes `allocTabW` makes on a table whose field memory was changed first is the
same change made to the field memory `allocTabW` leaves, as long as that first change does not
touch the slot the claim takes: `claim`'s formula (`claim_eq`) reads only the header and the free
list out of the table and passes the field memory through untouched, so the slot and generation it
hands out, and every other table it leaves, are the same either way. -/
theorem allocTabW_fld_comm (t : Table) (ht : TabWf t) (k : K) (wr' : Mem → Nat → Mem) (a v : Nat)
    (hcomm : wr' (t.fld.write a v) (baseOf (slotWidth k) (claimSlot t)) =
      (wr' t.fld (baseOf (slotWidth k) (claimSlot t))).write a v) :
    allocTabW (Table.mk t.hdr (t.fld.write a v) t.next t.freeHead) k wr' =
      let r := allocTabW t k wr'
      Table.mk r.hdr (r.fld.write a v) r.next r.freeHead := by
  have hu : TabWf (Table.mk t.hdr (t.fld.write a v) t.next t.freeHead) := tabWf_fld ht _
  have hslot : claimSlot (Table.mk t.hdr (t.fld.write a v) t.next t.freeHead) = claimSlot t := rfl
  have hgen : claimGen (Table.mk t.hdr (t.fld.write a v) t.next t.freeHead) = claimGen t := rfl
  unfold allocTabW
  rw [claim_eq ht, claim_eq hu, hslot, hgen]
  simp only
  rw [hcomm]

/-- An allocation on one class commutes with a write to an existing live object's own word on
another class, or — on the same class — with one at a slot the claim cannot take, which
`claim_slot_dead` gives for any live slot. -/
theorem allocW_modifyTab_comm {st : Store K} (hw : Wf st) {k' : K} (p : Ptr k') (o : Own k')
    (v : Nat) (hp : st.alive p) (k : K) (wr2 : Mem → Nat → Mem)
    (hcomm2 : ∀ (m : Mem) (a v' base : Nat), a < base ∨ base + slotWidth k ≤ a →
      wr2 (m.write a v') base = (wr2 m base).write a v') :
    (st.modifyTab (cls k')
        (fun t => Table.mk t.hdr (OwnStore.writeOwnG t.fld p.raw o v) t.next t.freeHead)).allocW k wr2 =
      ((st.allocW k wr2).1,
        (st.allocW k wr2).2.modifyTab (cls k')
          fun t => Table.mk t.hdr (OwnStore.writeOwnG t.fld p.raw o v) t.next t.freeHead) := by
  let upd := fun t : Table => Table.mk t.hdr (OwnStore.writeOwnG t.fld p.raw o v) t.next t.freeHead
  show (st.modifyTab (cls k') upd).allocW k wr2 = _
  rw [allocW_eq_modifyTab (st.modifyTab (cls k') upd) k wr2, allocW_eq_modifyTab st k wr2]
  by_cases hc : cls k' = cls k
  · rw [hc, tab_modifyTab_self, modifyTab_modifyTab_self, modifyTab_modifyTab_self]
    have ht := hw.tabs (cls k)
    have hs : slotOf p.raw ≠ claimSlot (st.tab (cls k)) := by
      intro h
      have hd := (claim_slot_dead ht).1
      have hl := (alive_iff st p).mp hp
      rw [hc, h] at hl
      rw [hl, mkHdr_alive _ (genOf_le _)] at hd
      contradiction
    have hw' : slotWidth k' = slotWidth k := slotWidth_cls hc
    have hdisj := disjoint_of_slot_ne (w := slotWidth k) (s := claimSlot (st.tab (cls k)))
      (s' := slotOf p.raw) (j := oindex o) (Ne.symm hs) (by rw [← hw']; exact oindex_lt o)
    have haddr : slotBase (slotWidth k) p.raw + oindex o
        < baseOf (slotWidth k) (claimSlot (st.tab (cls k))) ∨
      baseOf (slotWidth k) (claimSlot (st.tab (cls k))) + slotWidth k
        ≤ slotBase (slotWidth k) p.raw + oindex o := by
      rw [slotBase_eq]; exact hdisj
    have hcm := hcomm2 (st.tab (cls k)).fld (slotBase (slotWidth k) p.raw + oindex o) v
      (baseOf (slotWidth k) (claimSlot (st.tab (cls k)))) haddr
    have hc2 := allocTabW_fld_comm (st.tab (cls k)) ht k wr2
      (slotBase (slotWidth k) p.raw + oindex o) v hcm
    have hu : TabWf (upd (st.tab (cls k))) := tabWf_fld ht _
    have hslot : claimSlot (upd (st.tab (cls k))) = claimSlot (st.tab (cls k)) := rfl
    have hgen : claimGen (upd (st.tab (cls k))) = claimGen (st.tab (cls k)) := rfl
    have hptr : (claim (upd (st.tab (cls k))) (kindIdx k)).1 =
        (claim (st.tab (cls k)) (kindIdx k)).1 := by
      rw [claim_eq hu, claim_eq ht, hslot, hgen]
    have hwog : ∀ (m : Mem) (r : Nat), OwnStore.writeOwnG m r o v
        = m.write (slotBase (slotWidth k) r + oindex o) v := fun m r => by
      rw [OwnStore.writeOwnG_eq, hw']
    simp only [modifyTab_eq]
    rw [hptr]
    congr 3
    show allocTabW (Table.mk (st.tab (cls k)).hdr (OwnStore.writeOwnG (st.tab (cls k)).fld p.raw o v)
        (st.tab (cls k)).next (st.tab (cls k)).freeHead) k wr2 = _
    rw [hwog]
    rw [hc2]
    show _ = Table.mk _ (OwnStore.writeOwnG _ p.raw o v) _ _
    rw [hwog]
    rfl
  · rw [tab_modifyTab_other _ _ _ hc, modifyTab_modifyTab_comm _ _ _ hc]

/-- An allocation of kind `k` commutes with a write to an existing live object's own word: the
window the allocation's run of writes touches is one slot, the claimed one, dead until the
allocation hands it back, and the live object's own word is in a different slot — on another
class trivially, and on the same class because a live slot cannot be the one `claim` takes. -/
theorem setOwnW_allocW_comm {u : OwnStore K} (hw : Wf u.s) {k' : K} (p : Ptr k') (o : Own k')
    (v : Nat) (hp : u.s.alive p) (k : K) (wr : Mem → Nat → Mem) (hwr : WritesFields k wr) :
    (u.setOwnW p o v).allocW k wr = ((u.allocW k wr).1, (u.allocW k wr).2.setOwnW p o v) := by
  obtain ⟨s, pars⟩ := u
  have hcm : ∀ (m : Mem) (a v' base : Nat), a < base ∨ base + slotWidth k ≤ a →
      OwnStore.clearOwnsAt (wr (m.write a v') base) base (owns k) =
        (OwnStore.clearOwnsAt (wr m base) base (owns k)).write a v' :=
    fun m a v' base h => allocWriter_write_comm wr hwr m base a v' h
  have key := allocW_modifyTab_comm hw p o v hp k
    (fun m base => OwnStore.clearOwnsAt (wr m base) base (owns k)) hcm
  show (match (s.modifyTab (cls k') fun t =>
        Table.mk t.hdr (OwnStore.writeOwnG t.fld p.raw o v) t.next t.freeHead).allocW k
        (fun m base => OwnStore.clearOwnsAt (wr m base) base (owns k)) with
      | (ptr, s') => (ptr, (⟨s', pars⟩ : OwnStore K))) =
    (match s.allocW k (fun m base => OwnStore.clearOwnsAt (wr m base) base (owns k)) with
      | (ptr0, s0) =>
        (ptr0, ((⟨s0, pars⟩ : OwnStore K).setOwnW p o v)))
  rw [key]
  rfl

/-- A claimed slot is dead: `OwnStore.alloc_slot_dead` without its `OWf`, which the claim itself
never reads — only the header and the free list, both `Wf`'s. -/
theorem alloc_slot_dead' {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f) :
    hdrAlive ((st.tab (cls k)).hdr.read (slotOf (st.alloc k init).1.raw)) = false := by
  have ht := hw.tabs (cls k)
  obtain ⟨hd, hg, -⟩ := claim_slot_dead ht
  rw [fst_alloc, claim_eq ht]
  simp only [slotOf_mkRaw _ (show claimGen (st.tab (cls k)) ≤ maxGen by unfold claimGen; omega)]
  exact hd

/-- `allocTabW` and `allocTab` both come from the one `claim` call on the same table, and differ
in nothing but the field memory it hands back. -/
theorem hdr_allocTabW_eq_allocTab (t : Table) (k : K) (wr : Mem → Nat → Mem)
    (init : (f : Field k) → Ty f) :
    (allocTabW t k wr).hdr = (allocTab t k init).hdr := by
  unfold allocTabW allocTab
  obtain ⟨r, s, tab⟩ := claim t (kindIdx k)
  cases tab
  rfl

/-- The pointer, and every other pointer's liveness, that `allocW` leaves is what `alloc` leaves:
the pointer and `alive` read the header and nothing else, and the header is the one `claim`
writes, the same for `allocW` as for `alloc`. -/
theorem allocW_eq_alloc_alive {st : Store K} (k : K) (wr : Mem → Nat → Mem)
    (init : (f : Field k) → Ty f) :
    (st.allocW k wr).1 = (st.alloc k init).1 ∧
      ∀ {k' : K} (q : Ptr k'), (st.allocW k wr).2.alive q = (st.alloc k init).2.alive q := by
  rw [allocW_eq', alloc_eq]
  refine ⟨rfl, fun {k'} q => ?_⟩
  unfold Store.alive
  rw [aliveRaw_eq, aliveRaw_eq]
  show
    (((⟨st.tabs.set (cls k).val (allocTabW (st.tab (cls k)) k wr) (cls k).isLt⟩ : Store K).tab
          (cls k')).hdr.read (slotOf q.raw) == mkHdr (kindIdx k') (genOf q.raw)) =
      (((⟨st.tabs.set (cls k).val (allocTab (st.tab (cls k)) k init) (cls k).isLt⟩ :
            Store K).tab (cls k')).hdr.read (slotOf q.raw) == mkHdr (kindIdx k') (genOf q.raw))
  simp only [Store.tab]
  by_cases hc : cls k' = cls k
  · rw [hc, Vector.getElem_set_self, Vector.getElem_set_self,
      hdr_allocTabW_eq_allocTab (init := init)]
  · rw [Vector.getElem_set_ne (cls k).isLt (cls k').isLt (fun e => hc (Fin.ext e.symm)),
      Vector.getElem_set_ne (cls k).isLt (cls k').isLt (fun e => hc (Fin.ext e.symm))]

/-- A live object's slot is not the one a claim of the same class is about to take. -/
theorem slot_ne_alloc_of_alive' {st : Store K} (hw : Wf st) (k : K)
    (init : (f : Field k) → Ty f) {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf ((st.alloc k init).1).raw := by
  by_cases hc : cls k' = cls k
  · refine Or.inr fun hs => ?_
    have ha := hdrAlive_of_alive hy
    rw [hc, hs, alloc_slot_dead' hw k init] at ha
    contradiction
  · exact Or.inl hc

/-- A live object is not the one a claim of another kind is about to hand out. -/
theorem ne_alloc_of_alive' {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ ((st.alloc k init).1).raw :=
  (slot_ne_alloc_of_alive' hw k init y hy).imp
    (fun hc e => hc (by rw [← kindIdx_inj e])) (fun hs e => hs (by rw [e]))

/-- `ne_alloc_of_alive'` for a run of writes, whatever it writes: `allocW_eq_alloc_alive` moves it
to `alloc`, with a dummy field assignment that is never read. -/
theorem ne_allocW_of_alive' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ (st.allocW k wr).1.raw := by
  rw [(allocW_eq_alloc_alive k wr fun f => dflt f).1]
  exact ne_alloc_of_alive' hw k _ y hy

/-- `slot_ne_alloc_of_alive'` for a run of writes, whatever it writes. -/
theorem slot_ne_allocW_of_alive' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    cls k' ≠ cls k ∨ slotOf y.raw ≠ slotOf (st.allocW k wr).1.raw := by
  rw [(allocW_eq_alloc_alive k wr fun f => dflt f).1]
  exact slot_ne_alloc_of_alive' hw k _ y hy

/-- The object an allocation hands out is alive after it, whatever the run of writes writes. -/
theorem alive_allocW_self' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem) :
    (st.allocW k wr).2.alive (st.allocW k wr).1 := by
  obtain ⟨hp, ha⟩ := allocW_eq_alloc_alive k wr fun f => dflt f
  rw [hp, ha]
  exact (alloc_fresh hw k _).1

/-- An allocation leaves every other pointer's liveness alone, whatever the run of writes
writes. -/
theorem alive_allocW_other' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    {k' : K} (q : Ptr k') (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (st.allocW k wr).1.raw) :
    (st.allocW k wr).2.alive q = st.alive q := by
  obtain ⟨hp, ha⟩ := allocW_eq_alloc_alive k wr fun f => dflt f
  rw [ha]
  rw [hp] at hne
  exact alive_alloc_other hw k _ q hne

/-- Writing an own word changes no header, so it keeps the invariant: `Wf` is only about the
header and the free list of each class, and `setOwnW` never touches either. -/
theorem wf_setOwnW {u : OwnStore K} (hw : Wf u.s) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    Wf (u.setOwnW x o v).s := by
  obtain ⟨s, pars⟩ := u
  refine ⟨fun c => ?_⟩
  show TabWf ((s.modifyTab (cls k) fun t =>
    Table.mk t.hdr (OwnStore.writeOwnG t.fld x.raw o v) t.next t.freeHead).tab c)
  by_cases hc : c = cls k
  · subst hc
    rw [tab_modifyTab_self]
    exact tabWf_fld (hw.tabs _) _
  · rw [tab_modifyTab_other _ _ _ (fun e => hc e.symm)]
    exact hw.tabs c

/-- `modifyPar` never touches `.s`, so it never touches an own word. -/
@[simp] theorem ownW_modifyPar (u : OwnStore K) (c : Fin numCls) (g : Mem → Mem) {k : K}
    (x : Ptr k) (o : Own k) : (u.modifyPar c g).ownW x o = u.ownW x o := by
  simp only [OwnStore.ownW_eq]
  rw [OwnStore.modifyPar_eq]

@[simp] theorem ownWN_modifyPar (u : OwnStore K) (c : Fin numCls) (g : Mem → Mem) {k : K}
    (x : Ptr k) (o : Own k) : (u.modifyPar c g).ownWN x o = u.ownWN x o := by
  rw [OwnStore.ownWN_eq, OwnStore.ownWN_eq, ownW_modifyPar]

@[simp] theorem ownWN_setPar (u : OwnStore K) (k'' : K) (w v : Nat) {k : K}
    (x : Ptr k) (o : Own k) : (u.setPar k'' w v).ownWN x o = u.ownWN x o := by
  rw [OwnStore.ownWN_eq, OwnStore.ownWN_eq, OwnStore.ownW_setPar]

@[simp] theorem ownWN_setOwnW_self (u : OwnStore K) {k : K} (x : Ptr k) (o : Own k) (v : Nat) :
    (u.setOwnW x o v).ownWN x o = v := by
  rw [OwnStore.ownWN_eq, OwnStore.ownW_setOwnW_self]

/-- A back-pointer write never touches `.s`, so it commutes with any allocation. -/
theorem setPar_allocW_comm (u : OwnStore K) (k'' : K) (w v : Nat) (k : K)
    (wr : Mem → Nat → Mem) :
    (u.setPar k'' w v).allocW k wr = ((u.allocW k wr).1, (u.allocW k wr).2.setPar k'' w v) := by
  obtain ⟨s, pars⟩ := u
  rfl

/-- A pass over one class's back-pointer memory never touches `.s`, so it commutes with any
allocation. -/
theorem modifyPar_allocW_comm (u : OwnStore K) (c : Fin numCls) (g : Mem → Mem) (k : K)
    (wr : Mem → Nat → Mem) :
    (u.modifyPar c g).allocW k wr = ((u.allocW k wr).1, (u.allocW k wr).2.modifyPar c g) := by
  obtain ⟨s, pars⟩ := u
  simp only [OwnStore.modifyPar_eq]
  rfl


/-- The one-pass write a push's own back-pointer makes, with its own `if` written out: first the
old head's back-pointer, conditionally, then the new object's, always. -/
theorem modifyPar_writeParG_ite (u : OwnStore K) (k' : K) (b : Bool) (w v w2 v2 : Nat) :
    (u.modifyPar (cls k') fun m => OwnStore.writeParG (if b then m else OwnStore.writeParG m w v)
        w2 v2) =
      (if b then u else u.setPar k' w v).setPar k' w2 v2 := by
  cases b with
  | true => rfl
  | false =>
    show u.modifyPar (cls k') (fun m => OwnStore.writeParG (OwnStore.writeParG m w v) w2 v2) =
      (u.setPar k' w v).setPar k' w2 v2
    unfold OwnStore.setPar
    rw [OwnStore.modifyPar_eq, OwnStore.modifyPar_eq, OwnStore.modifyPar_eq,
      Vector.getElem_set_self, Vector.set_set]

/-- Two back-pointer passes at kinds of the same class are the same pass. -/
theorem setPar_cls_eq (u : OwnStore K) {k1 k2 : K} (h : cls k1 = cls k2) (w v : Nat) :
    u.setPar k1 w v = u.setPar k2 w v := by
  unfold OwnStore.setPar; rw [h]

/-- `pushOwn2CW` with the emptying of the own fields written out: both allocations become plain
`allocLinkW`, so only `wr1` and `wr2` are left. -/
theorem pushOwn2CW_eq_allocLinkW (u : OwnStore K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (wr1 wr2 cl : Mem → Nat → Mem) (hc : OwnStore.ClearsOwns (target o) cl) :
    u.pushOwn2CW n o o' wr1 wr2 cl =
      let w := u.ownWN n o
      match u.allocLinkW (target o) o' w wr1 with
      | (p1, u1) =>
        match u1.allocLinkW (target o) o' p1.raw wr2 with
        | (p2, u2) =>
          let u3 := u2.put n o p2
          (p2, u3.modifyPar (cls (target o')) fun m =>
            let m := if w == 0 then m else OwnStore.writeParG m w (OwnStore.ownerCodeG p1 o')
            OwnStore.writeParG m p1.raw (OwnStore.ownerCodeG p2 o')) := by
  unfold OwnStore.pushOwn2CW
  simp only [OwnStore.allocLinkCW_eq _ _ _ _ _ _ hc]

/-- `pushOwnW`, with the allocation `allocLinkW_eq` already bridges to a plain `allocW`, and `put`
unfolded to its two writes: the explicit normal form the proof below rewrites both sides to. -/
theorem pushOwnW_explicit {u : OwnStore K} (hw : Wf u.s) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (wr : Mem → Nat → Mem) :
    u.pushOwnW n o o' wr =
      let w := u.ownWN n o
      let A := u.allocW (target o) wr
      (A.1,
        (((A.2.setOwnW A.1 o' w).setOwnW n o A.1.raw).setPar (target o) A.1.raw
            (OwnStore.ownerCodeG n o)).modifyPar (cls (target o')) fun m =>
          if w == 0 then m else OwnStore.writeParG m w (OwnStore.ownerCodeG A.1 o')) := by
  unfold OwnStore.pushOwnW OwnStore.put
  simp only [OwnStore.allocLinkW_eq u hw]

theorem pushOwnCW_pushOwnCW_eq {u : OwnStore K} (hw : Wf u.s) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hwr2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn : u.s.alive n)
    (hw0 : u.ownWN n o = 0 ∨ u.s.alive (⟨u.ownWN n o⟩ : Ptr (target o)) = true) :
    u.pushOwn2CW n o o' wr1 wr2 cl =
      (u.pushOwnCW n o o' wr1 cl).2.pushOwnCW n o o' wr2 cl := by
  rw [pushOwn2CW_eq_allocLinkW u n o o' wr1 wr2 cl hc,
    OwnStore.pushOwnCW_eq u n o o' wr1 cl hc,
    OwnStore.pushOwnCW_eq (u.pushOwnW n o o' wr1).2 n o o' wr2 cl hc,
    pushOwnW_explicit hw n o o' wr1]
  have hw1 : Wf (((((u.allocW (target o) wr1).2.setOwnW (u.allocW (target o) wr1).1 o'
          (u.ownWN n o)).setOwnW n o (u.allocW (target o) wr1).1.raw).setPar (target o)
        (u.allocW (target o) wr1).1.raw (OwnStore.ownerCodeG n o)).modifyPar (cls (target o'))
      fun m => if u.ownWN n o == 0 then m
        else OwnStore.writeParG m (u.ownWN n o)
          (OwnStore.ownerCodeG (u.allocW (target o) wr1).1 o')).s := by
    rw [OwnStore.modifyPar_eq]
    exact wf_setOwnW
      (wf_setOwnW (u := (u.allocW (target o) wr1).2)
        (wf_allocW_any hw (target o)
          (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o))))
        (u.allocW (target o) wr1).1 o' (u.ownWN n o))
      n o (u.allocW (target o) wr1).1.raw
  rw [pushOwnW_explicit hw1 n o o' wr2]
  simp only [OwnStore.allocLinkW_eq u hw]
  generalize hw0_def : u.ownWN n o = w0
  generalize hp1_def : (u.allocW (target o) wr1).1 = p1
  generalize hs1_def : (u.allocW (target o) wr1).2 = s1
  have hw_s1 : Wf s1.s := by
    rw [← hs1_def]
    exact wf_allocW_any hw (target o)
      (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o)))
  have hp1_alive : s1.s.alive p1 := by
    rw [← hs1_def, ← hp1_def]
    exact alive_allocW_self' hw (target o)
      (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o)))
  have hne_n_p1 : kindIdx k ≠ kindIdx (target o) ∨ n.raw ≠ p1.raw := by
    rw [← hp1_def]
    exact ne_allocW_of_alive' hw (target o)
      (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o))) n hn
  have hn_s1 : s1.s.alive n := by
    rw [← hs1_def]
    show (u.s.allocW (target o)
        (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o)))).2.alive n = true
    rw [alive_allocW_other' hw (target o)
      (fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o))) n
      (hp1_def ▸ hne_n_p1)]
    exact hn
  have hn_s1' : (s1.setOwnW p1 o' w0).s.alive n := by
    rw [OwnStore.alive_setOwnW]; exact hn_s1
  rw [OwnStore.allocLinkW_eq (s1.setOwnW p1 o' w0) (wf_setOwnW hw_s1 p1 o' w0) (target o) o'
    p1.raw wr2,
    modifyPar_allocW_comm _ _ _ (target o) wr2,
    setPar_allocW_comm _ _ _ _ (target o) wr2,
    setOwnW_allocW_comm (wf_setOwnW hw_s1 p1 o' w0) n o p1.raw hn_s1' (target o) wr2 hwr2,
    setOwnW_allocW_comm hw_s1 p1 o' w0 hp1_alive (target o) wr2 hwr2]
  dsimp only
  generalize hB_def : s1.allocW (target o) wr2 = B
  simp only [ownWN_modifyPar, ownWN_setPar, ownWN_setOwnW_self]
  let wr2' := fun m base => OwnStore.clearOwnsAt (wr2 m base) base (owns (target o))
  have hp2_alive : B.2.s.alive B.1 := by
    rw [← hB_def]; exact alive_allocW_self' hw_s1 (target o) wr2'
  have hslot_p1_p2 : slotOf p1.raw ≠ slotOf B.1.raw := by
    rw [← hB_def]
    exact (slot_ne_allocW_of_alive' hw_s1 (target o) wr2' p1 hp1_alive).resolve_left (· rfl)
  have hoaddr_n_p2 : cls k ≠ cls (target o) ∨ OwnStore.oaddr B.1 o' ≠ OwnStore.oaddr n o := by
    by_cases hcls : cls k = cls (target o)
    · have hslot : slotOf n.raw ≠ slotOf B.1.raw := by
        rw [← hB_def]
        exact (slot_ne_allocW_of_alive' hw_s1 (target o) wr2' n hn_s1).resolve_left (fun h => h hcls)
      exact Or.inr (oaddr_ne_of_slot_ne (k := target o) (k' := k) hcls.symm hslot.symm o' o)
    · exact Or.inl hcls
  have hu_w0 : w0 = 0 ∨ u.s.alive (⟨w0⟩ : Ptr (target o)) = true := hw0_def ▸ hw0
  have hp1_ne_zero : p1.raw ≠ 0 := raw_ne_zero hw_s1 p1 hp1_alive
  unfold OwnStore.put
  simp only [modifyPar_writeParG_ite, OwnStore.modifyPar_ite_setPar]
  by_cases hz : w0 = 0
  · subst hz
    simp only [beq_self_eq_true, if_true, OwnStore.modifyPar_id, beq_iff_eq,
      show (p1.raw == 0) = false from by simpa using hp1_ne_zero, Bool.false_eq_true, if_false,
      ite_false]
    rw [OwnStore.setOwnW_setPar_comm _ B.1 o' p1.raw _ p1.raw (OwnStore.ownerCodeG n o),
      OwnStore.setOwnW_setOwnW_comm (B.2.setOwnW p1 o' 0) n o p1.raw B.1 o' p1.raw
        (hoaddr_n_p2.imp_left Ne.symm),
      OwnStore.setOwnW_setPar_comm _ n o B.1.raw _ p1.raw (OwnStore.ownerCodeG n o),
      OwnStore.setOwnW_setOwnW_self,
      OwnStore.setPar_setPar_comm _ (target o) p1.raw (OwnStore.ownerCodeG n o) B.1.raw
        (OwnStore.ownerCodeG n o) hslot_p1_p2.symm,
      setPar_cls_eq _ (congrArg cls htgt.symm) p1.raw (OwnStore.ownerCodeG n o),
      OwnStore.setPar_setPar_self]
  · have hu_w0' := hu_w0.resolve_left hz
    let wr1' := fun m base => OwnStore.clearOwnsAt (wr1 m base) base (owns (target o))
    have hne_w0_p1 : w0 ≠ p1.raw := by
      rw [← hp1_def]
      exact (ne_allocW_of_alive' hw (target o) wr1' (⟨w0⟩ : Ptr (target o)) hu_w0').resolve_left
        (· rfl)
    have hw0_alive_s1 : s1.s.alive (⟨w0⟩ : Ptr (target o)) := by
      rw [← hs1_def]
      show (u.s.allocW (target o) wr1').2.alive (⟨w0⟩ : Ptr (target o)) = true
      rw [alive_allocW_other' hw (target o) wr1' (⟨w0⟩ : Ptr (target o)) (Or.inr
        (hp1_def ▸ hne_w0_p1))]
      exact hu_w0'
    have hslot_w0_p2 : slotOf w0 ≠ slotOf B.1.raw := by
      rw [← hB_def]
      exact (slot_ne_allocW_of_alive' hw_s1 (target o) wr2' (⟨w0⟩ : Ptr (target o)) hw0_alive_s1)
        |>.resolve_left (· rfl)
    have hslot_w0_p1 : slotOf w0 ≠ slotOf p1.raw := by
      rw [← hp1_def]
      exact (slot_ne_allocW_of_alive' hw (target o) wr1' (⟨w0⟩ : Ptr (target o)) hu_w0')
        |>.resolve_left (· rfl)
    simp only [beq_iff_eq, show (p1.raw == 0) = false from by simpa using hp1_ne_zero,
      show (w0 == 0) = false from by simpa using hz, Bool.false_eq_true, if_false, ite_false]
    rw [← OwnStore.setOwnW_setPar_comm (B.2.setOwnW p1 o' w0) n o p1.raw (target o) p1.raw
          (OwnStore.ownerCodeG n o),
        ← OwnStore.setOwnW_setPar_comm ((B.2.setOwnW p1 o' w0).setPar (target o) p1.raw
          (OwnStore.ownerCodeG n o)) n o p1.raw (target o') w0 (OwnStore.ownerCodeG p1 o')]
    rw [OwnStore.setOwnW_setOwnW_comm (((B.2.setOwnW p1 o' w0).setPar (target o) p1.raw
        (OwnStore.ownerCodeG n o)).setPar (target o') w0 (OwnStore.ownerCodeG p1 o')) n o p1.raw
        B.1 o' p1.raw (hoaddr_n_p2.imp_left Ne.symm),
      OwnStore.setOwnW_setOwnW_self]
    rw [OwnStore.setOwnW_setPar_comm _ B.1 o' p1.raw (target o') w0 (OwnStore.ownerCodeG p1 o')]
    rw [OwnStore.setOwnW_setPar_comm _ B.1 o' p1.raw (target o) p1.raw (OwnStore.ownerCodeG n o)]
    rw [OwnStore.setOwnW_setPar_comm _ n o B.1.raw (target o') w0 (OwnStore.ownerCodeG p1 o')]
    rw [OwnStore.setOwnW_setPar_comm _ n o B.1.raw (target o) p1.raw (OwnStore.ownerCodeG n o)]
    simp only [setPar_cls_eq (k2 := target o') _ (congrArg cls htgt.symm)]
    rw [OwnStore.setPar_setPar_comm _ (target o') p1.raw (OwnStore.ownerCodeG n o) w0
        (OwnStore.ownerCodeG p1 o') hslot_w0_p1,
      OwnStore.setPar_setPar_comm _ (target o') p1.raw (OwnStore.ownerCodeG n o) B.1.raw
        (OwnStore.ownerCodeG n o) hslot_p1_p2.symm,
      OwnStore.setPar_setPar_self,
      OwnStore.setPar_setPar_comm _ (target o') w0 (OwnStore.ownerCodeG p1 o') B.1.raw
        (OwnStore.ownerCodeG n o) hslot_w0_p2.symm]

namespace OwnMap

/-- Push `b` then `c` onto the head of the own list the field `o` of `n` starts, in one pass:
`pushOwnCW_pushOwnCW_eq` is what it equals two `pushOwnCW`s, which is where the invariant comes
from. -/
@[inline] def pushOwn2CW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn : u.alive n := by own_tactic) :
    Alloced (Ptr (target o)) (OwnMap K) :=
  let r := u.toStore.pushOwn2CW n o o' wr1 wr2 cl
  ⟨r.1, OwnMap.ofStore r.2 (by
    show OwnStore.OWf (u.toStore.pushOwn2CW n o o' wr1 wr2 cl).2
    have hw0 : u.toStore.ownWN n o = 0 ∨
        u.toStore.s.alive (⟨u.toStore.ownWN n o⟩ : Ptr (target o)) = true := by
      rw [OwnStore.ownWN_eq]
      exact u.ownW_zero_or_alive n o hn
    rw [pushOwnCW_pushOwnCW_eq u.owf.store n o o' htgt wr1 wr2 cl hw2 hc hn hw0]
    exact ((u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc
      (by own_tactic)).store.owf)⟩

/-- `pushOwn2CW`'s `OwnMap` form read as a rule: pushing `b` then `c` with two `pushOwnCW` calls is
one `pushOwn2CW`. Both `.toStore`s unfold, by the two operations' own definitions, to the
`OwnStore`-level composition `pushOwnCW_pushOwnCW_eq` (above `OwnMap`, in this file) already
settles; `toStore_inj` lifts that to the `OwnMap` values themselves. -/
theorem pushOwnCW_twice_eq (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k) (o' : Own (target o))
    (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn : u.alive n := by own_tactic)
    (hn' : (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.alive n := by own_tactic) :
    ((u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc hn').store
      = (u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn).store := by
  apply toStore_inj
  show ((u.toStore.pushOwnCW n o o' wr1 cl).2.pushOwnCW n o o' wr2 cl).2
    = (u.toStore.pushOwn2CW n o o' wr1 wr2 cl).2
  have hw0 : u.toStore.ownWN n o = 0 ∨
      u.toStore.s.alive (⟨u.toStore.ownWN n o⟩ : Ptr (target o)) = true := by
    rw [OwnStore.ownWN_eq]
    exact u.ownW_zero_or_alive n o hn
  exact congrArg Prod.snd
    (MemPrim.pushOwnCW_pushOwnCW_eq u.owf.store n o o' htgt wr1 wr2 cl hw2 hc hn hw0).symm

/-- `pushOwn2CW` is two `pushOwnCW` calls as a whole `Alloced` value: the returned handle (the
second object) and the store are both those of pushing `wr1` and then, on the returned store,
`wr2`. `pushOwnCW_twice_eq` above gives only the store; the handle is the first component of the
same `OwnStore`-level `pushOwnCW_pushOwnCW_eq`. The fused call is on the left, as the generated
`push2<Field>_eq` states it.

The second call's liveness proof `hn'` is a hypothesis, discharged by `own_tactic` by default,
exactly as in `pushOwnCW_twice_eq`: it depends on the first call's result, and since proofs are
irrelevant any proof a caller builds (e.g. `by unfold …; own_tactic` in a generated equation) is
accepted. No premise restricts the store beyond `n` being alive. -/
theorem pushOwn2CW_eq_pushOwnCW_pushOwnCW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn : u.alive n := by own_tactic)
    (hn' : (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.alive n := by own_tactic) :
    u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn
      = (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc hn' := by
  have hs := (pushOwnCW_twice_eq u n o o' htgt wr1 wr2 cl hw1 hw2 hc hn hn').symm
  have hw0 : u.toStore.ownWN n o = 0 ∨
      u.toStore.s.alive (⟨u.toStore.ownWN n o⟩ : Ptr (target o)) = true := by
    rw [OwnStore.ownWN_eq]
    exact u.ownW_zero_or_alive n o hn
  have hp : (u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn).ptr
      = ((u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc
          hn').ptr :=
    congrArg Prod.fst
      (MemPrim.pushOwnCW_pushOwnCW_eq u.owf.store n o o' htgt wr1 wr2 cl hw2 hc hn hw0)
  revert hp hs
  cases u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn
  cases (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc hn'
  intro hp hs
  cases hp; cases hs; rfl

/-! ### What `own_tactic` knows after a fused push

A fused push is read as the two pushes it equals, so every law of `pushOwnW` holds of it: the
object pushed onto is still alive, which is what lets a third push on it go unproved. These two are
the bridges `pushOwnCW_ptr`/`pushOwnCW_store` are for one push, and like those they are in `simp`
and `own_facts`. They expand the fused push for reasoning; fusing for compiled code is
`pushOwnCW_twice_eq`, and only `store_opt_rule` makes a theorem a `store_opt` rule. -/

/-- Two `pushOwnW`s on stores that are equal are equal, whichever liveness proofs they carry. -/
private theorem pushOwnW_congr {u v : OwnMap K} (h : u = v) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr : Mem → Nat → Mem)
    (hw : WritesFields (target o) wr) (hu : u.alive n) (hv : v.alive n) :
    u.pushOwnW n o o' htgt wr hw hu = v.pushOwnW n o o' htgt wr hw hv := by
  subst h; rfl

/-- `pushOwn2CW` as two `pushOwnW`s, the second on the store the first returns. The second
push's liveness proof is `alive_pushOwnW` of the first's, so nothing is left for a caller. -/
theorem pushOwn2CW_eq_pushOwnW_pushOwnW (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn : u.alive n) :
    u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn
      = (u.pushOwnW n o o' htgt wr1 hw1 hn).store.pushOwnW n o o' htgt wr2 hw2
          (alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn) := by
  have hs := pushOwnCW_store u n o o' htgt wr1 cl hw1 hc hn
  have hn' : (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.alive n := by
    rw [hs]; exact alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn
  rw [pushOwn2CW_eq_pushOwnCW_pushOwnCW u n o o' htgt wr1 wr2 cl hw1 hw2 hc hn hn']
  have e := pushOwnW_congr hs n o o' htgt wr2 hw2 hn' (alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn)
  have hp := (pushOwnCW_ptr _ n o o' htgt wr2 cl hw2 hc hn').trans (congrArg Alloced.ptr e)
  have hs2 := (pushOwnCW_store _ n o o' htgt wr2 cl hw2 hc hn').trans (congrArg Alloced.store e)
  revert hp hs2
  cases (u.pushOwnCW n o o' htgt wr1 cl hw1 hc hn).store.pushOwnCW n o o' htgt wr2 cl hw2 hc hn'
  cases (u.pushOwnW n o o' htgt wr1 hw1 hn).store.pushOwnW n o o' htgt wr2 hw2
    (alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn)
  intro hp hs2
  cases hp; cases hs2; rfl

@[simp, own_facts high] theorem pushOwn2CW_ptr (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn) :
    (u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn).ptr
      = ((u.pushOwnW n o o' htgt wr1 hw1 hn).store.pushOwnW n o o' htgt wr2 hw2
          (alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn)).ptr :=
  congrArg Alloced.ptr (pushOwn2CW_eq_pushOwnW_pushOwnW u n o o' htgt wr1 wr2 cl hw1 hw2 hc hn)

@[simp, own_facts high] theorem pushOwn2CW_store (u : OwnMap K) {k : K} (n : Ptr k) (o : Own k)
    (o' : Own (target o)) (htgt : target o' = target o) (wr1 wr2 cl : Mem → Nat → Mem)
    (hw1 : WritesFields (target o) wr1) (hw2 : WritesFields (target o) wr2)
    (hc : OwnStore.ClearsOwns (target o) cl) (hn) :
    (u.pushOwn2CW n o o' htgt wr1 wr2 cl hw1 hw2 hc hn).store
      = ((u.pushOwnW n o o' htgt wr1 hw1 hn).store.pushOwnW n o o' htgt wr2 hw2
          (alive_pushOwnW u n o o' htgt wr1 hw1 hn n hn)).store :=
  congrArg Alloced.store (pushOwn2CW_eq_pushOwnW_pushOwnW u n o o' htgt wr1 wr2 cl hw1 hw2 hc hn)

end OwnMap

end MemPrim
end FlatStore

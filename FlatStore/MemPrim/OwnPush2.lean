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

/-- A live object is not the one a claim of another kind is about to hand out. -/
theorem ne_alloc_of_alive' {st : Store K} (hw : Wf st) (k : K) (init : (f : Field k) → Ty f)
    {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ ((st.alloc k init).1).raw := by
  by_cases hc : cls k' = cls k
  · refine Or.inr fun hs => ?_
    have ha := hdrAlive_of_alive hy
    rw [hc, hs, alloc_slot_dead' hw k init] at ha
    contradiction
  · exact Or.inl fun e => hc (by rw [← kindIdx_inj e])

/-- `ne_alloc_of_alive'` for a run of writes. -/
theorem ne_allocW_of_alive' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    (hwr : WritesFields k wr) {k' : K} (y : Ptr k') (hy : st.alive y = true) :
    kindIdx k' ≠ kindIdx k ∨ y.raw ≠ (st.allocW k wr).1.raw := by
  obtain ⟨init, hi⟩ := hwr
  rw [Store.allocW_eq st k init wr hi]
  exact ne_alloc_of_alive' hw k init y hy

/-- The object an allocation hands out is alive after it, whatever the run of writes writes. -/
theorem alive_allocW_self' {st : Store K} (hw : Wf st) (k : K) (wr : Mem → Nat → Mem)
    (hwr : WritesFields k wr) : (st.allocW k wr).2.alive (st.allocW k wr).1 := by
  obtain ⟨init, hi⟩ := hwr
  rw [Store.allocW_eq st k init wr hi]
  exact (alloc_fresh hw k init).1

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

end MemPrim
end FlatStore

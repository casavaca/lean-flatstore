import Std.Data.HashMap
import FlatStore.Schema.Class

/-!
# The model

The model is the slot map with unbounded numbers, all `Nat`, kept in `NatMem`s: one header word
per slot and the field words of each slot. Each size class hands out its own slot numbers, from its
free list first, then by bumping its `next`, which has no bound. The invariant `Inv` lives in the
structure, so the laws hold for every model without preconditions.

The model puts the slots of all classes in one space: slot `s` of class `c` is the model's slot
`s * 32 + c`, and the object `r` of class `c` is the model's object `graw c r`, which is `r` with its
slot renumbered so. Everything below the pointer-level operations works on those numbers, so
objects of different classes never share a header or a field word, although their pointers can be
the same number.

The laws at the end of this file are the ones `Spec.lean` states for `MemMap`.
-/

namespace FlatStore

/-! ## The model's own packing

A pointer and a header, packed the model's way, which is **not** the implementation's: a pointer
is `slot * 2^20 + gen` and a live header is `1 + 2 * kind + gen * 2^32`, where the implementation
packs both the other way round and in different widths. That is the point — the differential test
compares what is read, not how it is stored, so an encoding bug on one side cannot hide behind the
same bug on the other.

The one number that must agree is `maxGen`: a slot freed at it is retired rather than reused, and
that is behaviour a test can see. It is the implementation's `MemPrim.maxGen`.

Everything here is `+`, `*`, `/` and `%` by powers of two, so `omega` proves it.
-/

namespace ModelBits

/-- The last generation a slot is used under; the same number as `MemPrim.maxGen`. -/
def maxGen : Nat := 2 ^ 19 - 1

@[inline] def mkHdr (kd g : Nat) : Nat := 1 + 2 * kd + g * 2 ^ 32
@[inline] def deadHdr (g : Nat) : Nat := g * 2 ^ 32
/-- The generation recorded in a header. -/
@[inline] def genH (h : Nat) : Nat := h / 2 ^ 32

@[inline] def mkRaw (s g : Nat) : Nat := s * 2 ^ 20 + g
@[inline] def slotOf (r : Nat) : Nat := r / 2 ^ 20
@[inline] def genOf (r : Nat) : Nat := r % 2 ^ 20

theorem mkHdr_inj {kd kd' g g' : Nat} (hk : kd < 2 ^ 31) (hk' : kd' < 2 ^ 31)
    (h : mkHdr kd g = mkHdr kd' g') : kd = kd' ∧ g = g' := by
  unfold mkHdr at h; omega

theorem mkHdr_odd (kd g : Nat) : mkHdr kd g % 2 = 1 := by unfold mkHdr; omega
theorem deadHdr_even (g : Nat) : deadHdr g % 2 = 0 := by unfold deadHdr; omega

theorem genH_mkHdr {kd : Nat} (g : Nat) (hk : kd < 2 ^ 31) : genH (mkHdr kd g) = g := by
  unfold genH mkHdr; omega

theorem genH_deadHdr (g : Nat) : genH (deadHdr g) = g := by unfold genH deadHdr; omega

theorem ne_mkHdr_of_even {x : Nat} (h : x % 2 = 0) (kd g : Nat) : x ≠ mkHdr kd g := by
  intro e; have := mkHdr_odd kd g; omega

theorem slotOf_mkRaw (s : Nat) {g : Nat} (hg : g < 2 ^ 20) : slotOf (mkRaw s g) = s := by
  unfold slotOf mkRaw; omega

theorem genOf_mkRaw (s : Nat) {g : Nat} (hg : g < 2 ^ 20) : genOf (mkRaw s g) = g := by
  unfold genOf mkRaw; omega

theorem genOf_lt (r : Nat) : genOf r < 2 ^ 20 := by unfold genOf; omega

/-- A pointer is determined by its slot and generation. -/
theorem raw_eq {r r' : Nat} (h1 : slotOf r = slotOf r') (h2 : genOf r = genOf r') : r = r' := by
  unfold slotOf genOf at *; omega

/-- A pointer with a nonzero generation is not `0`. -/
theorem raw_ne_zero {r : Nat} (h : 1 ≤ genOf r) : r ≠ 0 := by unfold genOf at h; omega

end ModelBits

open ModelBits

/-! ## The memories the model is kept in

Words indexed by `Nat`, each holding a `Nat`: what the model stores. Only the model uses them —
the library's own memory is `MemPrim.Mem`, five primitives over an array of words.
-/

/-- Words indexed by `Nat`, each a `Nat`; missing words read as `0`. -/
structure NatMem where
  map : Std.HashMap Nat Nat := {}

namespace NatMem

@[inline] def read (m : NatMem) (i : Nat) : Nat := m.map.getD i 0
@[inline] def write (m : NatMem) (i w : Nat) : NatMem := ⟨m.map.insert i w⟩

theorem read_write (m : NatMem) (i w j : Nat) :
    (m.write i w).read j = if i = j then w else m.read j := by
  simp only [read, write, Std.HashMap.getD_insert, beq_iff_eq]

/-- Write `ws i` at word `o + i` for every `i < n`: the words of one field. -/
def writeN (m : NatMem) (o : Nat) : (n : Nat) → (Fin n → Nat) → NatMem
  | 0, _ => m
  | n + 1, ws => (m.writeN o n fun i => ws i.castSucc).write (o + n) (ws (Fin.last n))

theorem read_writeN (m : NatMem) (o n : Nat) (ws : Fin n → Nat) (j : Nat) :
    (m.writeN o n ws).read j =
      if h : o ≤ j ∧ j < o + n then ws ⟨j - o, by omega⟩ else m.read j := by
  induction n with
  | zero => simp [writeN]; omega
  | succ n ih =>
    rw [writeN, read_write, ih]
    by_cases h1 : o + n = j
    · subst h1; rw [ite_eq_left rfl, dite_eq_left (by omega)]; congr 1; ext; simp
    · rw [ite_eq_right h1]
      by_cases h2 : o ≤ j ∧ j < o + n
      · rw [dite_eq_left h2, dite_eq_left (by omega)]; rfl
      · rw [dite_eq_right h2, dite_eq_right (by omega)]

@[simp] theorem read_empty (j : Nat) : ({} : NatMem).read j = 0 := by
  simp [read]

end NatMem

/-- A list for each `Nat`, each `[]` until it is set. -/
structure ListMem where
  map : Std.HashMap Nat (List Nat) := {}

namespace ListMem

@[inline] def get (m : ListMem) (i : Nat) : List Nat := m.map.getD i []
@[inline] def set (m : ListMem) (i : Nat) (l : List Nat) : ListMem := ⟨m.map.insert i l⟩

theorem get_set (m : ListMem) (i : Nat) (l : List Nat) (j : Nat) :
    (m.set i l).get j = if i = j then l else m.get j := by
  simp only [get, set, Std.HashMap.getD_insert, beq_iff_eq]

@[simp] theorem get_empty (j : Nat) : ({} : ListMem).get j = [] := by
  simp [get]

end ListMem
open Schema

variable {K : Type} [Schema K]

/-! ## Numbering the slots of all classes -/

/-- The model's number for the object `r` of class `c`. -/
@[inline] def graw (c r : Nat) : Nat := mkRaw (slotOf r * 32 + c) (genOf r)

/-- The pointer number of the model's object `g`: its slot within its class. -/
@[inline] def lraw (g : Nat) : Nat := mkRaw (slotOf g / 32) (genOf g)

theorem slotOf_graw (c r : Nat) : slotOf (graw c r) = slotOf r * 32 + c :=
  slotOf_mkRaw _ (genOf_lt r)

theorem genOf_graw (c r : Nat) : genOf (graw c r) = genOf r := genOf_mkRaw _ (genOf_lt r)

theorem graw_inj {c c' r r' : Nat} (hc : c < 32) (hc' : c' < 32) (h : graw c r = graw c' r') :
    c = c' ∧ r = r' := by
  have h1 := slotOf_graw c r; have h2 := slotOf_graw c' r'
  have g1 := genOf_graw c r; have g2 := genOf_graw c' r'
  rw [h] at h1 g1
  have hs : slotOf r = slotOf r' := by omega
  exact ⟨by omega, raw_eq hs (by omega)⟩

theorem graw_lraw {c g : Nat} (h : slotOf g % 32 = c) : graw c (lraw g) = g := by
  unfold graw lraw
  rw [slotOf_mkRaw _ (genOf_lt g), genOf_mkRaw _ (genOf_lt g)]
  unfold mkRaw slotOf genOf at *; omega

/-! ## The state -/

/-- The invariant, for every class `c`. `next.read c` is the first slot of class `c` never used,
and `free.get c` its free list, as the model's slot numbers. -/
structure Inv (hdr next : NatMem) (free : ListMem) : Prop where
  /-- A slot on a free list is of that class, in use, dead, and can take another generation. -/
  free_ok : ∀ c, ∀ g ∈ free.get c, g % 32 = c ∧ g / 32 < next.read c ∧ hdr.read g % 2 = 0 ∧
    genH (hdr.read g) < maxGen
  nodup : ∀ c, (free.get c).Nodup
  /-- Slots from `next` on have never been used. -/
  above : ∀ g, next.read (g % 32) ≤ g / 32 → hdr.read g = 0
  /-- A live slot's generation is at least `1`, so no live pointer is `0`. -/
  live_gen : ∀ g, hdr.read g % 2 = 1 → 1 ≤ genH (hdr.read g)

structure Model (K : Type) [Schema K] where
  hdr : NatMem
  fld : NatMem
  next : NatMem
  freeL : ListMem
  inv : Inv hdr next freeL

namespace Model

/-! ## Operations

Every operation that returns a model takes its argument apart first, so that the memories are not
shared with the old model while they are written.
-/

/-- The field word `j` of the slot of the model's object `r`. A slot is at most `2^16` words. -/
@[inline] def off (r j : Nat) : Nat := slotOf r * 2 ^ 16 + j

/-- Whether the model's object `r` is alive with kind number `kd`. -/
@[inline] def aliveRaw (m : Model K) (kd r : Nat) : Bool :=
  decide (slotOf r / 32 < m.next.read (slotOf r % 32)) && m.hdr.read (slotOf r) == mkHdr kd (genOf r)

def empty : Model K :=
  ⟨{}, {}, {}, {}, ⟨by simp, by simp, by simp, by simp⟩⟩

/-- The model's number for the object `p`. -/
@[inline] def gr {k : K} (p : Ptr k) : Nat := graw (cls k) p.raw

@[inline] def alive (m : Model K) {k : K} (p : Ptr k) : Bool := m.aliveRaw (kindIdx k) (gr p)

/-- The words of field `f` of the model's object `r`. -/
@[inline] def readF (m : Model K) (r : Nat) {k : K} (f : Field k) : Fin (codec f).words → Nat :=
  fun i => m.fld.read (off r (index f + i))

@[inline] def get (m : Model K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if m.alive p then (codec f).decN (m.readF (gr p) f) else dflt f

/-- `get` for a pointer known to be alive. -/
@[inline] def getA (m : Model K) {k : K} (p : Ptr k) (f : Field k) (_ : m.alive p) : Ty f :=
  (codec f).decN (m.readF (gr p) f)

/-- Write `n` words from word `o` on. -/
@[inline] def setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) : Model K :=
  match m with
  | ⟨hdr, fld, next, fl, inv⟩ => ⟨hdr, fld.writeN o n ws, next, fl, inv⟩

@[inline] def set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Model K :=
  if m.alive p then m.setW (off (gr p) (index f)) (codec f).words ((codec f).encN v)
  else m

theorem inv_reuse {hdr next : NatMem} {free : ListMem} (I : Inv hdr next free) {c : Nat}
    (hne : free.get c ≠ []) {kd : Nat} (hk : kd < 2 ^ 31) :
    Inv (hdr.write (free.get c).head!
        (mkHdr kd (genH (hdr.read (free.get c).head!) + 1))) next
      (free.set c (free.get c).tail) := by
  obtain ⟨g, rest, hc⟩ := List.exists_cons_of_ne_nil hne
  have hg := I.free_ok c g (by rw [hc]; exact List.mem_cons_self)
  have hnd : g ∉ rest ∧ rest.Nodup := by
    have := I.nodup c; rw [hc] at this; exact List.nodup_cons.mp this
  rw [hc]
  show Inv (hdr.write g (mkHdr kd (genH (hdr.read g) + 1))) next (free.set c rest)
  refine ⟨fun c' g' hg' => ?_, fun c' => ?_, fun g' hg' => ?_, fun g' hg' => ?_⟩
  · rw [ListMem.get_set] at hg'
    have hmem : g' ∈ free.get c' := by
      split at hg'
      · rename_i e; subst e; rw [hc]; exact List.mem_cons_of_mem _ hg'
      · exact hg'
    have h := I.free_ok c' g' hmem
    have hne' : g ≠ g' := by
      split at hg'
      · rename_i e; subst e; exact fun e => hnd.1 (e ▸ hg')
      · rename_i e; intro e'; subst e'; exact e (hg.1.symm.trans h.1)
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · rw [NatMem.read_write, ite_eq_right hne']; exact h.2.2.1
    · rw [NatMem.read_write, ite_eq_right hne']; exact h.2.2.2
  · rw [ListMem.get_set]; split
    · exact hnd.2
    · exact I.nodup c'
  · rw [NatMem.read_write, ite_eq_right ?ne]
    · exact I.above g' hg'
    · intro e; subst e; rw [hg.1] at hg'; omega
  · rw [NatMem.read_write] at hg' ⊢
    split
    · rw [genH_mkHdr _ hk]; omega
    · rename_i h; rw [ite_eq_right h] at hg'; exact I.live_gen g' hg'

theorem inv_bump {hdr next : NatMem} {free : ListMem} (I : Inv hdr next free) {c : Nat}
    (hc : c < 32) {kd : Nat} (hk : kd < 2 ^ 31) :
    Inv (hdr.write (next.read c * 32 + c) (mkHdr kd (genH (hdr.read (next.read c * 32 + c)) + 1)))
      (next.write c (next.read c + 1)) free := by
  have grow : ∀ c', next.read c' ≤ (next.write c (next.read c + 1)).read c' := by
    intro c'; rw [NatMem.read_write]; split
    · rename_i e; subst e; omega
    · omega
  refine ⟨fun c' g' hg' => ?_, I.nodup, fun g' hg' => ?_, fun g' hg' => ?_⟩
  · have h := I.free_ok c' g' hg'
    have hne : next.read c * 32 + c ≠ g' := by
      intro e
      have e1 : g' % 32 = c := by rw [← e]; omega
      have e2 : g' / 32 = next.read c := by rw [← e]; omega
      have : c = c' := by rw [← e1]; exact h.1
      subst this
      rw [e2] at h; omega
    refine ⟨h.1, Nat.lt_of_lt_of_le h.2.1 (grow c'), ?_, ?_⟩
    · rw [NatMem.read_write, ite_eq_right hne]; exact h.2.2.1
    · rw [NatMem.read_write, ite_eq_right hne]; exact h.2.2.2
  · have hne : next.read c * 32 + c ≠ g' := by
      intro e
      subst e
      have e1 : (next.read c * 32 + c) % 32 = c := by omega
      have e2 : (next.read c * 32 + c) / 32 = next.read c := by omega
      rw [e1, e2, NatMem.read_write, ite_eq_left rfl] at hg'; omega
    rw [NatMem.read_write, ite_eq_right hne]
    exact I.above g' (Nat.le_trans (grow _) hg')
  · rw [NatMem.read_write] at hg' ⊢
    split
    · rw [genH_mkHdr _ hk]; omega
    · rename_i h; rw [ite_eq_right h] at hg'; exact I.live_gen g' hg'

/-- Take a slot of the class of `k` for an object of kind `k`, mark it live under a new
generation, and return the model's number for it. The free list is taken apart with `head!` and
`tail` rather than by a dependent match, so that the definition reduces in the proofs. -/
@[inline] def claim (m : Model K) (k : K) : Nat × Model K :=
  match m with
  | ⟨hdr, fld, next, fl, inv⟩ =>
    if hne : ListMem.get fl (cls k) = [] then
      let g := next.read (cls k) * 32 + cls k
      let gen := genH (hdr.read g) + 1
      (mkRaw g gen, ⟨hdr.write g (mkHdr (kindIdx k) gen), fld,
        next.write (cls k) (next.read (cls k) + 1), fl, inv_bump inv (cls k).isLt (kindIdx_lt k)⟩)
    else
      let g := (ListMem.get fl (cls k)).head!
      let gen := genH (hdr.read g) + 1
      (mkRaw g gen, ⟨hdr.write g (mkHdr (kindIdx k) gen), fld, next,
        fl.set (cls k) (ListMem.get fl (cls k)).tail, inv_reuse inv hne (kindIdx_lt k)⟩)

/-! `claim`'s pieces, so that proofs about it need not take the model apart. -/

section Claim
variable (m : Model K) (k : K)

/-- The slot `claim` takes: the first on the class's free list, or the next never-used one. -/
@[inline] def claimSlot : Nat :=
  if m.freeL.get (cls k) = [] then m.next.read (cls k) * 32 + cls k
  else (m.freeL.get (cls k)).head!

/-- The generation `claim` gives the slot: one more than the one in its header. -/
@[inline] def claimGen : Nat := genH (m.hdr.read (m.claimSlot k)) + 1

theorem fst_claim : (m.claim k).1 = mkRaw (m.claimSlot k) (m.claimGen k) := by
  cases m with
  | mk hdr fld next fl inv =>
    dsimp only [claim, claimSlot, claimGen]
    by_cases h1 : fl.get (cls k) = []
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1]

theorem hdr_claim : (m.claim k).2.hdr =
    m.hdr.write (m.claimSlot k) (mkHdr (kindIdx k) (m.claimGen k)) := by
  cases m with
  | mk hdr fld next fl inv =>
    dsimp only [claim, claimSlot, claimGen]
    by_cases h1 : fl.get (cls k) = []
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1]

theorem fld_claim : (m.claim k).2.fld = m.fld := by
  cases m with
  | mk hdr fld next fl inv =>
    dsimp only [claim]
    by_cases h1 : fl.get (cls k) = []
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]

theorem next_claim : (m.claim k).2.next =
    if m.freeL.get (cls k) = [] then m.next.write (cls k) (m.next.read (cls k) + 1)
    else m.next := by
  cases m with
  | mk hdr fld next fl inv =>
    dsimp only [claim]
    by_cases h1 : fl.get (cls k) = []
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1]

theorem freeL_claim : (m.claim k).2.freeL =
    if m.freeL.get (cls k) = [] then m.freeL
    else m.freeL.set (cls k) (m.freeL.get (cls k)).tail := by
  cases m with
  | mk hdr fld next fl inv =>
    dsimp only [claim]
    by_cases h1 : fl.get (cls k) = []
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1]

end Claim

/-- Write every field in `fs` of the model's object `r`. -/
def initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f) :
    List (Field k) → Model K
  | [] => m
  | f :: fs =>
    (m.setW (off r (index f)) (codec f).words ((codec f).encN (init f))).initFields r init fs

@[inline] def alloc (m : Model K) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Model K :=
  let (r, m') := m.claim k
  (⟨lraw r⟩, m'.initFields r init (fields k))

theorem aliveRaw_iff {m : Model K} {kd r : Nat} :
    m.aliveRaw kd r = true ↔ slotOf r / 32 < m.next.read (slotOf r % 32) ∧
      m.hdr.read (slotOf r) = mkHdr kd (genOf r) := by
  simp [aliveRaw]

theorem inv_free {hdr next : NatMem} {free : ListMem} (I : Inv hdr next free) {kd r : Nat}
    (hs : slotOf r / 32 < next.read (slotOf r % 32)) (hh : hdr.read (slotOf r) = mkHdr kd (genOf r)) :
    Inv (hdr.write (slotOf r) (deadHdr (genOf r))) next
      (if genOf r < maxGen then free.set (slotOf r % 32) (slotOf r :: free.get (slotOf r % 32))
        else free) := by
  have notin : ∀ c, slotOf r ∉ free.get c := fun c hm => by
    have := (I.free_ok c _ hm).2.2.1; rw [hh, mkHdr_odd] at this; exact absurd this (by decide)
  have other : ∀ c, ∀ j ∈ free.get c,
      (hdr.write (slotOf r) (deadHdr (genOf r))).read j = hdr.read j := by
    intro c j hj
    rw [NatMem.read_write, ite_eq_right (fun (e : slotOf r = j) => notin c (e ▸ hj))]
  have base : ∀ j, next.read (j % 32) ≤ j / 32 →
      (hdr.write (slotOf r) (deadHdr (genOf r))).read j = 0 := by
    intro j hj
    rw [NatMem.read_write, ite_eq_right (by intro e; subst e; omega)]; exact I.above j hj
  have live : ∀ j, (hdr.write (slotOf r) (deadHdr (genOf r))).read j % 2 = 1 →
      1 ≤ genH ((hdr.write (slotOf r) (deadHdr (genOf r))).read j) := by
    intro j hj; rw [NatMem.read_write] at hj ⊢
    split
    · rename_i h; rw [ite_eq_left h, deadHdr_even] at hj; exact absurd hj (by decide)
    · rename_i h; rw [ite_eq_right h] at hj; exact I.live_gen j hj
  split
  · rename_i hg
    refine ⟨fun c j hj => ?_, fun c => ?_, base, live⟩
    · rw [ListMem.get_set] at hj
      split at hj
      · rename_i e; subst e
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [NatMem.read_write, ite_eq_left rfl, genH_deadHdr]
          exact ⟨rfl, hs, deadHdr_even _, hg⟩
        · rw [other _ j hj]; exact I.free_ok _ j hj
      · rw [other c j hj]; exact I.free_ok c j hj
    · rw [ListMem.get_set]; split
      · rename_i e; subst e; exact List.nodup_cons.mpr ⟨notin _, I.nodup _⟩
      · exact I.nodup c
  · exact ⟨fun c j hj => by rw [other c j hj]; exact I.free_ok c j hj, I.nodup, base, live⟩

/-- Mark the slot of the live object `r` dead; return it to its class's free list unless its
generation is the last one, which retires it. -/
@[inline] def freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) : Model K :=
  match m, h with
  | ⟨hdr, fld, next, freeL, inv⟩, h =>
    ⟨hdr.write (slotOf r) (deadHdr (genOf r)), fld, next,
      if genOf r < maxGen then freeL.set (slotOf r % 32) (slotOf r :: freeL.get (slotOf r % 32))
        else freeL,
      inv_free inv (aliveRaw_iff.mp h).1 (aliveRaw_iff.mp h).2⟩

@[inline] def free (m : Model K) {k : K} (p : Ptr k) : Model K :=
  if h : m.aliveRaw (kindIdx k) (gr p) then m.freeAt h else m

/-- The model's object `r` was freed: its slot has moved on to a later generation, or is dead at
the object's own generation. -/
def Freed (m : Model K) (r : Nat) : Prop :=
  slotOf r / 32 < m.next.read (slotOf r % 32) ∧
    (genOf r < genH (m.hdr.read (slotOf r)) ∨
      (genOf r = genH (m.hdr.read (slotOf r)) ∧ m.hdr.read (slotOf r) % 2 = 0))

/-! ## Lemmas -/

@[simp] theorem hdr_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) : (m.setW o n ws).hdr = m.hdr :=
  by cases m; rfl
@[simp] theorem next_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).next = m.next := by cases m; rfl
@[simp] theorem fld_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).fld = m.fld.writeN o n ws := by cases m; rfl
@[simp] theorem freeL_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) :
    (m.setW o n ws).freeL = m.freeL := by cases m; rfl

@[simp] theorem aliveRaw_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) (kd r : Nat) :
    (m.setW o n ws).aliveRaw kd r = m.aliveRaw kd r := by simp [aliveRaw]

/-- Write one word. -/
@[inline] def setW1 (m : Model K) (o w : Nat) : Model K :=
  match m with
  | ⟨hdr, fld, next, fl, inv⟩ => ⟨hdr, fld.write o w, next, fl, inv⟩

@[simp] theorem hdr_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).hdr = m.hdr := by cases m; rfl
@[simp] theorem next_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).next = m.next := by
  cases m; rfl
@[simp] theorem fld_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).fld = m.fld.write o w := by
  cases m; rfl
@[simp] theorem freeL_setW1 (m : Model K) (o w : Nat) : (m.setW1 o w).freeL = m.freeL := by
  cases m; rfl
@[simp] theorem aliveRaw_setW1 (m : Model K) (o w kd r : Nat) :
    (m.setW1 o w).aliveRaw kd r = m.aliveRaw kd r := by simp [aliveRaw]

/-- Writing one word leaves a field that does not include it unchanged. -/
theorem get_setW1_other (m : Model K) (o w : Nat) {k : K} (q : Ptr k) (g : Field k)
    (h : ∀ i : Fin (codec g).words, off (gr q) (index g + i) ≠ o) :
    (m.setW1 o w).get q g = m.get q g := by
  have hread : (m.setW1 o w).readF (gr q) g = m.readF (gr q) g := by
    funext i
    simp only [readF, fld_setW1]
    rw [NatMem.read_write, ite_eq_right (fun e => h i e.symm)]
  simp only [get, alive, aliveRaw_setW1, hread]
  rfl

theorem off_add (r j i : Nat) : off r j + i = off r (j + i) := by
  unfold off; omega

/-- A word of a field is a word of the slot. -/
theorem index_add_le {k : K} (f : Field k) (i : Nat) (hi : i ≤ (codec f).words) :
    index f + i ≤ slotWidth k := by
  have := index_fit f; omega

theorem index_add_lt {k : K} (f : Field k) (i : Fin (codec f).words) : index f + i < 2 ^ 16 := by
  have := index_fit f; have := slotWidth_lt k; omega

/-- Two words of two fields of one object coincide only if they are the same word of the same
field. -/
theorem word_eq {k : K} {f g : Field k} {i j : Nat} (hi : i < (codec f).words)
    (hj : j < (codec g).words) (h : index f + i = index g + j) : f = g ∧ i = j := by
  by_cases hfg : f = g
  · subst hfg; exact ⟨rfl, by omega⟩
  · rcases index_disj hfg with e | e <;> omega

theorem off_inj {r r' j j' : Nat} (hj : j < 2 ^ 16) (hj' : j' < 2 ^ 16)
    (h : off r j = off r' j') : slotOf r = slotOf r' ∧ j = j' := by
  unfold off at h; omega

/-- The model's number of a pointer of class `c` is in class `c`. -/
theorem gr_class {k : K} (p : Ptr k) : slotOf (gr p) % 32 = cls k := by
  unfold gr; rw [slotOf_graw]; have : (cls k).val < 32 := (cls k).isLt; omega

theorem gr_inj {k k' : K} {p : Ptr k} {q : Ptr k'} (h : gr p = gr q) :
    cls k = cls k' ∧ p.raw = q.raw :=
  match graw_inj (cls k).isLt (cls k').isLt h with
  | ⟨hc, hr⟩ => ⟨Fin.ext hc, hr⟩

@[simp] theorem hdr_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) : (m.initFields r init fs).hdr = m.hdr := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih => simp [initFields, ih]

@[simp] theorem next_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) : (m.initFields r init fs).next = m.next := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih => simp [initFields, ih]

@[simp] theorem aliveRaw_initFields (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (kd r' : Nat) :
    (m.initFields r init fs).aliveRaw kd r' = m.aliveRaw kd r' := by
  simp [aliveRaw]

theorem read_initFields_other (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (o : Nat)
    (h : ∀ f ∈ fs, ∀ i < (codec f).words, off r (index f + i) ≠ o) :
    (m.initFields r init fs).fld.read o = m.fld.read o := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    simp only [initFields]
    rw [ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg)), fld_setW, NatMem.read_writeN,
      dite_eq_right]
    intro c
    exact h f List.mem_cons_self (o - off r (index f)) (by omega)
      (by rw [← off_add]; omega)

theorem read_initFields_self (m : Model K) (r : Nat) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (f : Field k) (hf : f ∈ fs) (i : Fin (codec f).words) :
    (m.initFields r init fs).fld.read (off r (index f + i)) =
      (codec f).encN (init f) i := by
  induction fs generalizing m with
  | nil => simp at hf
  | cons g fs ih =>
    simp only [initFields]
    by_cases hm : f ∈ fs
    · exact ih _ hm
    · have hgf : g = f := by
        rcases List.mem_cons.mp hf with e | e
        · exact e.symm
        · exact absurd e hm
      subst hgf
      rw [read_initFields_other _ _ _ _ _ (fun f' hf' j hj e => hm (by
        have := (off_inj (index_add_lt f' ⟨j, hj⟩) (index_add_lt g i) e).2
        exact (word_eq hj i.isLt this).1 ▸ hf'))]
      rw [fld_setW, NatMem.read_writeN, dite_eq_left (by rw [← off_add]; omega)]
      congr 1; apply Fin.ext; simp only; unfold off; omega

/-- Two live pointers to the same slot are the same pointer, of the same kind. -/
theorem alive_unique {m : Model K} {kd kd' r r' : Nat} (hk : kd < 2 ^ 31) (hk' : kd' < 2 ^ 31)
    (h : m.aliveRaw kd r = true) (h' : m.aliveRaw kd' r' = true) (hs : slotOf r = slotOf r') :
    kd = kd' ∧ r = r' := by
  rw [aliveRaw_iff] at h h'
  rw [hs] at h
  obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' (h.2.symm.trans h'.2)
  exact ⟨e1, raw_eq hs e2⟩

/-- What `claim` does: the slot it hands out is live, was dead, and nothing else changes
liveness or field words. -/
theorem claim_spec (m : Model K) (k : K) :
    (m.claim k).2.aliveRaw (kindIdx k) (m.claim k).1 = true ∧
    (∀ kd', m.aliveRaw kd' (m.claim k).1 = false) ∧
    (∀ kd' r', kd' < 2 ^ 31 → (kd' ≠ kindIdx k ∨ r' ≠ (m.claim k).1) →
      (m.claim k).2.aliveRaw kd' r' = m.aliveRaw kd' r') ∧
    (m.claim k).2.fld = m.fld ∧ slotOf (m.claim k).1 % 32 = cls k := by
  obtain ⟨hdr, fld, next, fl, I⟩ := m
  have hk := kindIdx_lt k
  have hc : (cls k).val < 32 := (cls k).isLt
  cases hcl : ListMem.get fl (cls k) with
  | cons g rest =>
    have hg := I.free_ok (cls k) g (by rw [hcl]; exact List.mem_cons_self)
    have hgen : genH (hdr.read g) + 1 < 2 ^ 20 := by
      have := hg.2.2.2; unfold maxGen at this; omega
    simp only [claim, hcl, List.head!, List.tail, reduceCtorEq, dite_false]
    have hs := slotOf_mkRaw g hgen
    have hgn := genOf_mkRaw g hgen
    refine ⟨?_, ?_, ?_, ?_, by rw [hs]; exact hg.1⟩
    · rw [aliveRaw_iff, hs, hgn]
      rw [hg.1]
      exact ⟨hg.2.1, by simp [NatMem.read_write]⟩
    · intro kd'
      apply Bool.eq_false_iff.mpr; intro e
      rw [aliveRaw_iff, hs] at e
      exact absurd e.2 (ne_mkHdr_of_even hg.2.2.1 _ _)
    · intro kd' r' hk' hne
      by_cases hsl : slotOf r' = g
      · have before : aliveRaw (K := K) ⟨hdr, fld, next, fl, I⟩ kd' r' = false := by
          apply Bool.eq_false_iff.mpr; intro e
          rw [aliveRaw_iff, hsl] at e
          exact absurd e.2 (ne_mkHdr_of_even hg.2.2.1 _ _)
        rw [before]
        apply Bool.eq_false_iff.mpr; intro e
        rw [aliveRaw_iff] at e
        simp only [hsl, NatMem.read_write, ite_true] at e
        obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' e.2
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hgn, e2]))
      · simp only [aliveRaw, NatMem.read_write, Ne.symm hsl, ite_false]
    · trivial
  | nil =>
    have hgz : (next.read (cls k) * 32 + cls k) % 32 = cls k := by omega
    have hgd : (next.read (cls k) * 32 + cls k) / 32 = next.read (cls k) := by omega
    have h0 : hdr.read (next.read (cls k) * 32 + cls k) = 0 := by
      apply I.above; rw [hgz, hgd]; omega
    have hgen : genH (hdr.read (next.read (cls k) * 32 + cls k)) + 1 < 2 ^ 20 := by
      rw [h0]; decide
    simp only [claim, hcl, dite_true]
    have hs := slotOf_mkRaw (next.read (cls k) * 32 + cls k) hgen
    have hgn := genOf_mkRaw (next.read (cls k) * 32 + cls k) hgen
    refine ⟨?_, ?_, ?_, ?_, by rw [hs, hgz]⟩
    · rw [aliveRaw_iff, hs, hgn, hgz, hgd]
      refine ⟨by rw [NatMem.read_write, ite_eq_left rfl]; omega, by simp [NatMem.read_write]⟩
    · intro kd'
      apply Bool.eq_false_iff.mpr; intro e
      rw [aliveRaw_iff, hs, hgz, hgd] at e
      exact absurd e.1 (Nat.lt_irrefl _)
    · intro kd' r' hk' hne
      by_cases hsl : slotOf r' = next.read (cls k) * 32 + cls k
      · have before : aliveRaw (K := K) ⟨hdr, fld, next, fl, I⟩ kd' r' = false := by
          apply Bool.eq_false_iff.mpr; intro e
          rw [aliveRaw_iff, hsl, hgz, hgd] at e
          exact absurd e.1 (Nat.lt_irrefl _)
        rw [before]
        apply Bool.eq_false_iff.mpr; intro e
        rw [aliveRaw_iff] at e
        simp only [hsl, NatMem.read_write, ite_true] at e
        obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' e.2
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hgn, e2]))
      · -- Another slot: the header is untouched, and `next` only grew for this class.
        have hcls : slotOf r' % 32 = cls k → slotOf r' / 32 ≠ next.read (cls k) := by
          intro e1 e2
          refine hsl ?_
          have : slotOf r' = slotOf r' / 32 * 32 + slotOf r' % 32 := by omega
          rw [this, e1, e2]
        simp only [aliveRaw, NatMem.read_write, Ne.symm hsl, ite_false]
        congr 2
        by_cases he : cls k = slotOf r' % 32
        · have hne2 := hcls he.symm
          rw [ite_eq_left he, ← he]
          apply propext; omega
        · rw [ite_eq_right he]
    · trivial

/-! ## The laws -/

theorem get_set_self (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : m.alive p = true) : (m.set p f v).get p f = v := by
  simp only [alive] at h
  simp only [get, set, alive, h, ite_true, aliveRaw_setW]
  have : (m.setW (off (gr p) (index f)) (codec f).words ((codec f).encN v)).readF (gr p) f =
      (codec f).encN v := by
    funext i
    simp only [readF, fld_setW, NatMem.read_writeN]
    rw [dite_eq_left (by rw [← off_add]; omega)]
    congr 1; apply Fin.ext; simp only; unfold off; omega
  rw [this, (codec f).decN_encN]

theorem get_set_other (m : Model K) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k)
    (g : Field k') (v : Ty f) (hne : loc p f ≠ loc q g) : (m.set p f v).get q g = m.get q g := by
  unfold set
  by_cases hp : m.aliveRaw (kindIdx k) (gr p) = true
  · simp only [alive, hp, ite_true]
    unfold get alive
    rw [aliveRaw_setW]
    by_cases hq : m.aliveRaw (kindIdx k') (gr q) = true
    · rw [ite_eq_left hq, ite_eq_left hq]
      congr 1; funext j
      simp only [readF, fld_setW, NatMem.read_writeN]
      rw [dite_eq_right]
      intro c
      have e : off (gr p) (index f + (off (gr q) (index g + j) - off (gr p) (index f))) =
          off (gr q) (index g + j) := by rw [← off_add]; omega
      obtain ⟨hsl, hj⟩ := off_inj (index_add_lt f ⟨_, by omega⟩) (index_add_lt g j) e
      obtain ⟨hkd, hr⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hp hq hsl
      have hk : k = k' := kindIdx_inj hkd
      subst hk
      have := (word_eq (by omega) j.isLt hj).1
      subst this
      exact hne (by simp [loc, (gr_inj hr).2])
    · simp only [hq, Bool.false_eq_true, ite_false]
  · simp only [alive, hp, Bool.false_eq_true, ite_false]

theorem get_dead (m : Model K) {k : K} (p : Ptr k) (f : Field k) (h : m.alive p = false) :
    m.get p f = dflt f := by
  simp [get, h]

theorem getA_eq_get (m : Model K) {k : K} (p : Ptr k) (f : Field k) (h : m.alive p = true) :
    m.getA p f h = m.get p f := by
  simp [getA, get, h]

theorem alive_set (m : Model K) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (m.set p f v).alive q = m.alive q := by
  unfold set alive; split <;> simp

theorem alive_raw_ne_zero (m : Model K) {k : K} (p : Ptr k) (h : m.alive p = true) : p.raw ≠ 0 := by
  simp only [alive, aliveRaw_iff] at h
  have hgen : 1 ≤ genOf (gr p) := by
    have := m.inv.live_gen _ (by rw [h.2]; exact mkHdr_odd _ _)
    rwa [h.2, genH_mkHdr _ (kindIdx_lt k)] at this
  rw [gr, genOf_graw] at hgen
  exact raw_ne_zero hgen

theorem alloc_fresh (m : Model K) (k : K) (init : (f : Field k) → Ty f) :
    (m.alloc k init).2.alive (m.alloc k init).1 = true ∧ m.alive (m.alloc k init).1 = false ∧
    (∀ f, (m.alloc k init).2.get (m.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (m.alloc k init).1.raw) →
      (m.alloc k init).2.alive q = m.alive q ∧ (m.alloc k init).2.get q g = m.get q g := by
  obtain ⟨hnew, hold, hframe, hfld, hcls⟩ := claim_spec m k
  -- The new pointer's model number is the claimed slot's number.
  have hgr : gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ = (m.claim k).1 := graw_lraw hcls
  simp only [alloc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (_ : Model K).aliveRaw _ (gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩) = true
    rw [show gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ = (m.claim k).1 from hgr,
      aliveRaw_initFields]
    exact hnew
  · show m.aliveRaw _ (gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩) = false
    rw [show gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ = (m.claim k).1 from hgr]
    exact hold _
  · intro f
    show (if (_ : Model K).aliveRaw _ (gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩) = true then _
      else _) = init f
    rw [show gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ = (m.claim k).1 from hgr,
      aliveRaw_initFields, ite_eq_left hnew]
    have : ((m.claim k).2.initFields (m.claim k).1 init (fields k)).readF (m.claim k).1 f =
        (codec f).encN (init f) := by
      funext i; exact read_initFields_self _ _ _ _ f (mem_fields f) i
    rw [this, (codec f).decN_encN]
  · intro k' q g hne
    have hne' : kindIdx k' ≠ kindIdx k ∨ gr q ≠ (m.claim k).1 := by
      rcases hne with h | h
      · exact Or.inl h
      · refine Or.inr fun e => h ?_
        have : gr q = gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ := by rw [hgr]; exact e
        exact (gr_inj this).2
    have ha : (m.claim k).2.aliveRaw (kindIdx k') (gr q) = m.aliveRaw (kindIdx k') (gr q) :=
      hframe _ _ (kindIdx_lt k') hne'
    refine ⟨by simp only [alive, aliveRaw_initFields]; exact ha, ?_⟩
    by_cases hq : m.aliveRaw (kindIdx k') (gr q) = true
    · have hfldq : ((m.claim k).2.initFields (m.claim k).1 init (fields k)).readF (gr q) g =
          m.readF (gr q) g := by
        funext j
        simp only [readF]
        rw [read_initFields_other, hfld]
        intro f _ i hi e
        obtain ⟨hsl, -⟩ := off_inj (index_add_lt f ⟨i, hi⟩) (index_add_lt g j) e
        obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hnew (ha.trans hq) hsl
        rcases hne' with hne' | hne'
        · exact hne' e1.symm
        · exact hne' e2.symm
      simp only [get, alive, aliveRaw_initFields, ha, hq, ite_true, hfldq]
    · simp only [Bool.not_eq_true] at hq
      simp only [get, alive, aliveRaw_initFields, ha, hq, Bool.false_eq_true, ite_false]

@[simp] theorem hdr_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).hdr = m.hdr.write (slotOf r) (deadHdr (genOf r)) := by
  cases m; rfl
@[simp] theorem fld_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).fld = m.fld := by cases m; rfl
@[simp] theorem next_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).next = m.next := by cases m; rfl
@[simp] theorem freeL_freeAt (m : Model K) {kd r : Nat} (h : m.aliveRaw kd r = true) :
    (m.freeAt h).freeL =
      if genOf r < maxGen then m.freeL.set (slotOf r % 32) (slotOf r :: m.freeL.get (slotOf r % 32))
      else m.freeL := by cases m; rfl

/-- The frame part of `free`: every object other than the freed one keeps its liveness. -/
theorem aliveRaw_free_other (m : Model K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) {h : m.aliveRaw (kindIdx k) (gr p) = true} :
    (m.freeAt h).aliveRaw (kindIdx k') (gr q) = m.aliveRaw (kindIdx k') (gr q) := by
  by_cases hsl : slotOf (gr q) = slotOf (gr p)
  · have before : m.aliveRaw (kindIdx k') (gr q) = false := by
      cases e : m.aliveRaw (kindIdx k') (gr q); · rfl
      obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') h e hsl.symm
      rcases hne with hne | hne
      · exact absurd e1.symm hne
      · exact absurd ((gr_inj e2).2).symm hne
    rw [before]
    cases e : (m.freeAt h).aliveRaw (kindIdx k') (gr q); · rfl
    rw [aliveRaw_iff] at e
    simp only [hdr_freeAt, hsl, NatMem.read_write, ite_true] at e
    exact absurd e.2 (ne_mkHdr_of_even (deadHdr_even _) _ _)
  · simp only [aliveRaw, hdr_freeAt, next_freeAt, NatMem.read_write, Ne.symm hsl, ite_false]

theorem free_dead (m : Model K) {k : K} (p : Ptr k) :
    (m.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (m.free p).alive q = m.alive q ∧ (m.free p).get q g = m.get q g := by
  unfold free
  split
  · rename_i h
    have dead : (m.freeAt h).aliveRaw (kindIdx k) (gr p) = false := by
      cases e : (m.freeAt h).aliveRaw (kindIdx k) (gr p); · rfl
      rw [aliveRaw_iff] at e
      simp only [hdr_freeAt, NatMem.read_write, ite_true] at e
      exact absurd e.2 (ne_mkHdr_of_even (deadHdr_even _) _ _)
    refine ⟨dead, fun {k'} q g hne => ⟨aliveRaw_free_other m p q hne, ?_⟩⟩
    by_cases hq : m.aliveRaw (kindIdx k') (gr q) = true
    · simp only [get, alive, aliveRaw_free_other m p q hne, hq, ite_true]
      rfl
    · simp only [Bool.not_eq_true] at hq
      simp only [get, alive, aliveRaw_free_other m p q hne, hq, Bool.false_eq_true, ite_false]
  · rename_i h
    simp only [Bool.not_eq_true] at h
    refine ⟨by simpa [alive] using h, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- `free p` leaves the liveness of every other pointer as it was. -/
theorem alive_free_other (m : Model K) {k k' : K} (p : Ptr k) (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) : (m.free p).alive q = m.alive q := by
  unfold free
  split
  · exact aliveRaw_free_other m p q hne
  · rfl

/-- `alloc` leaves the liveness of every pointer other than the new one as it was. -/
theorem alive_alloc_other (m : Model K) (k : K) (init : (f : Field k) → Ty f) {k' : K} (q : Ptr k')
    (hne : kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (m.alloc k init).1.raw) :
    (m.alloc k init).2.alive q = m.alive q := by
  obtain ⟨-, -, hframe, -, hcls⟩ := claim_spec m k
  have hgr : gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ = (m.claim k).1 := graw_lraw hcls
  have hne' : kindIdx k' ≠ kindIdx k ∨ gr q ≠ (m.claim k).1 := by
    rcases hne with h | h
    · exact Or.inl h
    · refine Or.inr fun e => h ?_
      have : gr q = gr (K := K) (k := k) ⟨lraw (m.claim k).1⟩ := by rw [hgr]; exact e
      exact (gr_inj this).2
  simp only [alloc, alive, aliveRaw_initFields]
  exact hframe _ _ (kindIdx_lt k') hne'

/-! ## Freed pointers stay dead -/

theorem not_alive_of_freed (m : Model K) {k : K} (p : Ptr k) (h : m.Freed (gr p)) :
    m.alive p = false := by
  cases e : m.alive p; · rfl
  simp only [alive, aliveRaw_iff] at e
  have hg := genH_mkHdr (genOf (gr p)) (kindIdx_lt k)
  rw [← e.2] at hg
  rcases h.2 with h2 | h2
  · omega
  · rw [e.2, mkHdr_odd] at h2; exact absurd h2.2 (by decide)

theorem freed_free_self (m : Model K) {k : K} (p : Ptr k) (h : m.alive p = true) :
    (m.free p).Freed (gr p) := by
  simp only [alive] at h
  have hs := (aliveRaw_iff.mp h).1
  simp only [free, h, dite_true, Freed, next_freeAt, hdr_freeAt, NatMem.read_write, ite_true,
    genH_deadHdr]
  exact ⟨hs, Or.inr ⟨trivial, deadHdr_even _⟩⟩

theorem freed_setW (m : Model K) (o n : Nat) (ws : Fin n → Nat) {r : Nat} (h : m.Freed r) :
    (m.setW o n ws).Freed r := by simpa [Freed] using h

theorem freed_setW1 (m : Model K) (o w : Nat) {r : Nat} (h : m.Freed r) :
    (m.setW1 o w).Freed r := by simpa [Freed] using h

theorem freed_set (m : Model K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) {r : Nat}
    (h : m.Freed r) : (m.set p f v).Freed r := by
  unfold set; split
  · simpa [Freed] using h
  · exact h

theorem freed_free (m : Model K) {k : K} (p : Ptr k) {r : Nat} (h : m.Freed r) :
    (m.free p).Freed r := by
  unfold free; split
  · rename_i ha
    have hl := aliveRaw_iff.mp ha
    simp only [Freed, next_freeAt, hdr_freeAt, NatMem.read_write]
    refine ⟨h.1, ?_⟩
    split
    · rename_i e
      rw [genH_deadHdr]
      -- The freed slot was live under `p`'s generation, so `r` was already behind it.
      rcases h.2 with h2 | h2
      · rw [← e, hl.2, genH_mkHdr _ (kindIdx_lt k)] at h2; exact Or.inl h2
      · rw [← e, hl.2, mkHdr_odd] at h2; exact absurd h2.2 (by decide)
    · exact h.2
  · exact h

theorem freed_alloc (m : Model K) (k : K) (init : (f : Field k) → Ty f) {r : Nat}
    (h : m.Freed r) : (m.alloc k init).2.Freed r := by
  simp only [alloc]
  unfold Freed at h ⊢
  rw [hdr_initFields, next_initFields]
  obtain ⟨hdr, fld, next, fl, I⟩ := m
  have hk := kindIdx_lt k
  have hc : (cls k).val < 32 := (cls k).isLt
  cases hcl : ListMem.get fl (cls k) with
  | cons g rest =>
    simp only [claim, hcl, List.head!, List.tail, reduceCtorEq, dite_false] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [NatMem.read_write]
    by_cases hi : g = slotOf r
    · subst hi
      rw [ite_eq_left rfl, genH_mkHdr _ hk]
      rcases h.2 with h2 | h2 <;> omega
    · rw [ite_eq_right hi]; exact h.2
  | nil =>
    simp only [claim, hcl, dite_true] at h ⊢
    have hgz : (next.read (cls k) * 32 + cls k) % 32 = cls k := by omega
    have hgd : (next.read (cls k) * 32 + cls k) / 32 = next.read (cls k) := by omega
    refine ⟨?_, ?_⟩
    · rw [NatMem.read_write]
      split
      · rename_i e; rw [← e] at h; omega
      · exact h.1
    · rw [NatMem.read_write, ite_eq_right ?ne]
      · exact h.2
      · intro e
        rw [← e, hgz, hgd] at h
        omega

end Model

end FlatStore

import Bytestore.Store
import Bytestore.Mem
import Bytestore.Bits

/-!
# The arena: one store implementation over any word memory

An arena has two memories: one header word per slot, and `width` field words per slot. Slots are
handed out from a free list first, then by bumping `next`. The invariant `Inv` lives in the
structure, so the `Store` laws hold for every arena without preconditions.

`ByteStore` and `HashStore` are this arena over `ByteMem` and `HashMem`.
-/

namespace Bytestore
open Schema

variable {K : Type} [Schema K] {M : Type} [Mem M]

structure Inv (hdr fld : M) (next : Nat) (free : List Nat) (W : Nat) : Prop where
  next_le : next ≤ 2 ^ 32
  hdr_cap : next ≤ Mem.cap hdr
  fld_cap : next * W ≤ Mem.cap fld
  free_lt : ∀ i ∈ free, i < next
  free_dead : ∀ i ∈ free, Mem.read hdr i % 2 = 0
  nodup : free.Nodup

variable (K M) in
structure Arena where
  hdr : M
  fld : M
  next : Nat
  freeList : List Nat
  inv : Inv hdr fld next freeList (width K)

namespace Arena

/-! ## Operations -/

@[inline] def off (r : UInt64) (j : Nat) : Nat := slotOf r * width K + j

@[inline] def aliveRaw (a : Arena K M) (kd : Nat) (r : UInt64) : Bool :=
  decide (slotOf r < a.next) && Mem.read a.hdr (slotOf r) == mkHdr kd (genOf r)

@[inline] def setW (a : Arena K M) (r : UInt64) (j : Nat) (w : UInt64) : Arena K M :=
  { a with fld := Mem.write a.fld (off (K := K) r j) w,
           inv := { a.inv with fld_cap := by rw [Mem.cap_write]; exact a.inv.fld_cap } }

/-- The compiled form of `setW`: the record is destructured first, so it no longer holds `fld`
while the write runs. Written as a `@[csimp]` replacement rather than as the definition, so that
the proofs can stay with the readable form. -/
@[inline] def setWImpl (a : Arena K M) (r : UInt64) (j : Nat) (w : UInt64) : Arena K M :=
  match a with
  | ⟨hdr, fld, next, freeList, inv⟩ =>
    ⟨hdr, Mem.write fld (off (K := K) r j) w, next, freeList,
      { inv with fld_cap := by rw [Mem.cap_write]; exact inv.fld_cap }⟩

@[csimp] theorem setW_eq_setWImpl : @setW = @setWImpl := by
  funext K _ M _ a r j w; cases a; rfl

def empty : Arena K M :=
  { hdr := Mem.empty, fld := Mem.empty, next := 0, freeList := [],
    inv := ⟨by omega, by omega, by simp, by simp, by simp, List.nodup_nil⟩ }

@[inline] def get (a : Arena K M) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if a.aliveRaw (kindIdx k) p.raw then (codec f).dec (Mem.read a.fld (off (K := K) p.raw (index f)))
  else dflt f

@[inline] def set (a : Arena K M) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Arena K M :=
  if a.aliveRaw (kindIdx k) p.raw then a.setW p.raw (index f) ((codec f).enc v) else a

@[inline] def alive (a : Arena K M) {k : K} (p : Ptr k) : Bool := a.aliveRaw (kindIdx k) p.raw

def canAlloc (a : Arena K M) : Bool := !a.freeList.isEmpty || decide (a.next < 2 ^ 32)

theorem inv_reuse (a : Arena K M) {i : Nat} {rest : List Nat} (h : a.freeList = i :: rest) (w : UInt64) :
    Inv (Mem.write a.hdr i w) a.fld a.next rest (width K) := by
  have I := a.inv
  rw [h] at I
  refine ⟨I.next_le, by rw [Mem.cap_write]; exact I.hdr_cap, I.fld_cap,
    fun j hj => I.free_lt j (List.mem_cons_of_mem _ hj), fun j hj => ?_, (List.nodup_cons.mp I.nodup).2⟩
  have hji : i ≠ j := fun e => (List.nodup_cons.mp I.nodup).1 (e ▸ hj)
  rw [Mem.read_write, if_neg (fun c => hji c.1)]
  exact I.free_dead j (List.mem_cons_of_mem _ hj)

theorem inv_bump (a : Arena K M) (h : a.freeList = []) (hn : a.next < 2 ^ 32) (w : UInt64) :
    Inv (Mem.write (Mem.grow a.hdr (a.next + 1)) a.next w)
      (Mem.grow a.fld ((a.next + 1) * width K)) (a.next + 1) [] (width K) := by
  refine ⟨by omega, ?_, Mem.cap_grow _ _, by simp, by simp, List.nodup_nil⟩
  rw [Mem.cap_write]; exact Mem.cap_grow _ _

/-- Take a slot for an object of kind number `kd`, mark it live under a new generation, and
return its pointer. `none` when all `2^32` slots are taken. -/
@[inline] def claim (a : Arena K M) (kd : Nat) : Option (UInt64 × Arena K M) :=
  match h : a.freeList with
  | i :: rest =>
    let g := nextGen (Mem.read a.hdr i)
    some (mkRaw i g,
      { hdr := Mem.write a.hdr i (mkHdr kd g), fld := a.fld, next := a.next, freeList := rest,
        inv := a.inv_reuse h _ })
  | [] =>
    if hn : a.next < 2 ^ 32 then
      let i := a.next
      let hdr := Mem.grow a.hdr (i + 1)
      let g := nextGen (Mem.read hdr i)
      some (mkRaw i g,
        { hdr := Mem.write hdr i (mkHdr kd g), fld := Mem.grow a.fld ((i + 1) * width K),
          next := i + 1, freeList := [], inv := a.inv_bump h hn _ })
    else none

/-- The compiled form of `claim`; see `setWImpl`. -/
@[inline] def claimImpl (a : Arena K M) (kd : Nat) : Option (UInt64 × Arena K M) :=
  match a with
  | ⟨hdr₀, fld₀, next₀, freeList₀, inv₀⟩ =>
    match h : freeList₀, inv₀ with
    | i :: rest, inv =>
      let g := nextGen (Mem.read hdr₀ i)
      some (mkRaw i g,
        ⟨Mem.write hdr₀ i (mkHdr kd g), fld₀, next₀, rest,
          Arena.inv_reuse ⟨hdr₀, fld₀, next₀, i :: rest, inv⟩ rfl _⟩)
    | [], inv =>
      if hn : next₀ < 2 ^ 32 then
        let hdr := Mem.grow hdr₀ (next₀ + 1)
        let g := nextGen (Mem.read hdr next₀)
        some (mkRaw next₀ g,
          ⟨Mem.write hdr next₀ (mkHdr kd g), Mem.grow fld₀ ((next₀ + 1) * width K), next₀ + 1, [],
            Arena.inv_bump ⟨hdr₀, fld₀, next₀, [], inv⟩ rfl hn _⟩)
      else none

@[csimp] theorem claim_eq_claimImpl : @claim = @claimImpl := by
  funext K _ M _ a kd
  obtain ⟨hdr, fld, next, freeList, inv⟩ := a
  unfold claim claimImpl
  cases freeList <;> rfl

/-- Write every field in `fs` of the object at `r`. -/
def initFields (a : Arena K M) (r : UInt64) {k : K} (init : (f : Field k) → Ty f) :
    List (Field k) → Arena K M
  | [] => a
  | f :: fs => (a.setW r (index f) ((codec f).enc (init f))).initFields r init fs

@[inline] def alloc (a : Arena K M) (k : K) (init : (f : Field k) → Ty f) : Ptr k × Arena K M :=
  match a.claim (kindIdx k) with
  | some (r, a') => (⟨r⟩, a'.initFields r init (fields k))
  | none => (⟨0⟩, a)

theorem inv_free (a : Arena K M) {kd : Nat} {r : UInt64} (h : a.aliveRaw kd r = true) :
    Inv (Mem.write a.hdr (slotOf r) (deadHdr (genOf r))) a.fld a.next (slotOf r :: a.freeList)
      (width K) := by
  have I := a.inv
  simp only [aliveRaw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hlt, hh⟩ := h
  have notin : slotOf r ∉ a.freeList := fun hm =>
    ne_mkHdr_of_dead (I.free_dead _ hm) kd (genOf r) hh
  refine ⟨I.next_le, by rw [Mem.cap_write]; exact I.hdr_cap, I.fld_cap, ?_, ?_,
    List.nodup_cons.mpr ⟨notin, I.nodup⟩⟩
  · intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact hlt
    · exact I.free_lt j hj
  · intro j hj; rw [Mem.read_write]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [if_pos ⟨rfl, by have := I.hdr_cap; omega⟩]; exact deadHdr_dead _
    · have : slotOf r ≠ j := fun e => notin (e ▸ hj)
      rw [if_neg (fun c => this c.1)]; exact I.free_dead j hj

/-- Mark the slot of the live pointer `r` dead and push it on the free list. -/
@[inline] def freeAt (a : Arena K M) {kd : Nat} {r : UInt64} (h : a.aliveRaw kd r = true) :
    Arena K M :=
  { hdr := Mem.write a.hdr (slotOf r) (deadHdr (genOf r)), fld := a.fld, next := a.next,
    freeList := slotOf r :: a.freeList, inv := a.inv_free h }

/-- The compiled form of `freeAt`; see `setWImpl`. -/
@[inline] def freeAtImpl (a : Arena K M) {kd : Nat} {r : UInt64} (h : a.aliveRaw kd r = true) :
    Arena K M :=
  match a, h with
  | ⟨hdr, fld, next, freeList, inv⟩, h =>
    ⟨Mem.write hdr (slotOf r) (deadHdr (genOf r)), fld, next, slotOf r :: freeList,
      Arena.inv_free ⟨hdr, fld, next, freeList, inv⟩ h⟩

@[csimp] theorem freeAt_eq_freeAtImpl : @freeAt = @freeAtImpl := by
  funext K _ M _ a kd r h; cases a; rfl

@[inline] def free (a : Arena K M) {k : K} (p : Ptr k) : Arena K M :=
  if h : a.aliveRaw (kindIdx k) p.raw then a.freeAt h else a

/-! ## Lemmas -/

theorem off_lt {r : UInt64} {j : Nat} {n : Nat} (hs : slotOf r < n) (hj : j < width K) :
    off (K := K) r j < n * width K := by
  unfold off
  have : (slotOf r + 1) * width K ≤ n * width K := Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at this; omega

theorem off_inj {r r' : UInt64} {j j' : Nat} (hj : j < width K) (hj' : j' < width K)
    (h : off (K := K) r j = off (K := K) r' j') : slotOf r = slotOf r' ∧ j = j' := by
  unfold off at h
  rcases Nat.lt_trichotomy (slotOf r) (slotOf r') with hl | he | hl
  · have : (slotOf r + 1) * width K ≤ slotOf r' * width K := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega
  · rw [he] at h; exact ⟨he, by omega⟩
  · have : (slotOf r' + 1) * width K ≤ slotOf r * width K := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega

theorem aliveRaw_iff {a : Arena K M} {kd : Nat} {r : UInt64} :
    a.aliveRaw kd r = true ↔ slotOf r < a.next ∧ Mem.read a.hdr (slotOf r) = mkHdr kd (genOf r) := by
  simp [aliveRaw]

/-- Two live pointers to the same slot are the same pointer, of the same kind. -/
theorem alive_unique {a : Arena K M} {kd kd' : Nat} {r r' : UInt64} (hk : kd < 2 ^ 31)
    (hk' : kd' < 2 ^ 31) (h : a.aliveRaw kd r = true) (h' : a.aliveRaw kd' r' = true)
    (hs : slotOf r = slotOf r') : kd = kd' ∧ r = r' := by
  rw [aliveRaw_iff] at h h'
  rw [hs] at h
  obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' (genOf_lt r) (genOf_lt r') (h.2.symm.trans h'.2)
  exact ⟨e1, raw_eq hs e2⟩

@[simp] theorem aliveRaw_setW (a : Arena K M) (r : UInt64) (j : Nat) (w : UInt64) (kd : Nat)
    (r' : UInt64) : (a.setW r j w).aliveRaw kd r' = a.aliveRaw kd r' := rfl

@[simp] theorem fld_setW (a : Arena K M) (r : UInt64) (j : Nat) (w : UInt64) :
    (a.setW r j w).fld = Mem.write a.fld (off (K := K) r j) w := rfl

@[simp] theorem aliveRaw_initFields (a : Arena K M) (r : UInt64) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (kd : Nat) (r' : UInt64) :
    (a.initFields r init fs).aliveRaw kd r' = a.aliveRaw kd r' := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => simp [initFields, ih]

@[simp] theorem next_initFields (a : Arena K M) (r : UInt64) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) : (a.initFields r init fs).next = a.next := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => simp only [initFields, ih]; rfl

theorem read_initFields_other (a : Arena K M) (r : UInt64) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (o : Nat) (h : ∀ f ∈ fs, off (K := K) r (index f) ≠ o) :
    Mem.read (a.initFields r init fs).fld o = Mem.read a.fld o := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih =>
    simp only [initFields]
    rw [ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg)), fld_setW, Mem.read_write,
      if_neg (fun c => h f List.mem_cons_self c.1)]

theorem read_initFields_self (a : Arena K M) (r : UInt64) {k : K} (init : (f : Field k) → Ty f)
    (fs : List (Field k)) (f : Field k) (hf : f ∈ fs) (hc : off (K := K) r (index f) < Mem.cap a.fld) :
    Mem.read (a.initFields r init fs).fld (off (K := K) r (index f)) = (codec f).enc (init f) := by
  induction fs generalizing a with
  | nil => simp at hf
  | cons g fs ih =>
    simp only [initFields]
    by_cases hm : f ∈ fs
    · exact ih _ hm (by rw [fld_setW, Mem.cap_write]; exact hc)
    · have hgf : g = f := by
        rcases List.mem_cons.mp hf with e | e
        · exact e.symm
        · exact absurd e hm
      subst hgf
      rw [read_initFields_other _ _ _ _ _ (fun f' hf' e => hm (by
        have := (off_inj (K := K) (index_lt f') (index_lt g) e).2
        exact index_inj this ▸ hf'))]
      rw [fld_setW, Mem.read_write, if_pos ⟨rfl, hc⟩]

/-! ## The laws -/

theorem get_set_eq (a : Arena K M) {k : K} (p : Ptr k) (f : Field k) (v : Ty f)
    (h : a.alive p = true) : (a.set p f v).get p f = v := by
  simp only [alive] at h
  have hs := (aliveRaw_iff.mp h).1
  have hc : off (K := K) p.raw (index f) < Mem.cap a.fld :=
    Nat.lt_of_lt_of_le (off_lt hs (index_lt f)) a.inv.fld_cap
  simp only [get, set, h, ite_true, aliveRaw_setW, fld_setW, Mem.read_write, hc, and_self,
    WordCodec.dec_enc]

theorem get_set_ne (a : Arena K M) {k k' : K} (p : Ptr k) (q : Ptr k') (f : Field k) (g : Field k')
    (v : Ty f) (hne : loc p f ≠ loc q g) : (a.set p f v).get q g = a.get q g := by
  unfold set
  by_cases hp : a.aliveRaw (kindIdx k) p.raw = true
  · rw [if_pos hp]
    unfold get
    rw [aliveRaw_setW]
    by_cases hq : a.aliveRaw (kindIdx k') q.raw = true
    · rw [if_pos hq, if_pos hq, fld_setW, Mem.read_write, if_neg]
      rintro ⟨e, -⟩
      obtain ⟨hsl, hj⟩ := off_inj (K := K) (index_lt f) (index_lt g) e
      obtain ⟨hkd, hr⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hp hq hsl
      exact hne (by simp [loc, hkd, hr, hj])
    · simp only [hq, Bool.false_eq_true, ite_false]
  · simp only [hp, Bool.false_eq_true, ite_false]

theorem get_dead (a : Arena K M) {k : K} (p : Ptr k) (f : Field k) (h : a.alive p = false) :
    a.get p f = dflt f := by
  simp only [alive] at h; simp [get, h]

theorem alive_set (a : Arena K M) {k k' : K} (p : Ptr k) (f : Field k) (v : Ty f) (q : Ptr k') :
    (a.set p f v).alive q = a.alive q := by
  unfold set alive; split <;> rfl

theorem claim_spec {a a' : Arena K M} {kd : Nat} {r : UInt64} (hk : kd < 2 ^ 31)
    (h : a.claim kd = some (r, a')) :
    a'.aliveRaw kd r = true ∧ (∀ kd', a.aliveRaw kd' r = false) ∧
    (∀ kd' r', kd' < 2 ^ 31 → (kd' ≠ kd ∨ r' ≠ r) → a'.aliveRaw kd' r' = a.aliveRaw kd' r') ∧
    (∀ o, Mem.read a'.fld o = Mem.read a.fld o) := by
  have I := a.inv
  unfold claim at h
  split at h
  · -- Reuse a free slot.
    rename_i i rest hfl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hfl] at I
    have hi : i < a.next := I.free_lt i List.mem_cons_self
    have hic : i < Mem.cap a.hdr := by have := I.hdr_cap; omega
    have hi32 : i < 2 ^ 32 := by have := I.next_le; omega
    have hdead := I.free_dead i List.mem_cons_self
    have hs : slotOf (mkRaw i (nextGen (Mem.read a.hdr i))) = i := slotOf_mkRaw _ hi32 (nextGen_lt _)
    have hg : genOf (mkRaw i (nextGen (Mem.read a.hdr i))) = nextGen (Mem.read a.hdr i) :=
      genOf_mkRaw hi32 (nextGen_lt _)
    refine ⟨?_, ?_, ?_, fun o => rfl⟩
    · rw [aliveRaw_iff, hs, hg]; exact ⟨hi, by rw [Mem.read_write, ite_cond_eq_true _ _ (eq_true ⟨rfl, hic⟩)]⟩
    · intro kd'; cases e : a.aliveRaw kd' _; · rfl
      rw [aliveRaw_iff, hs] at e; exact absurd e.2 (ne_mkHdr_of_dead hdead _ _)
    · intro kd' r' hk' hne
      by_cases hsl : slotOf r' = i
      · -- The same slot: dead before, and alive after only for the new pointer.
        have before : a.aliveRaw kd' r' = false := by
          cases e : a.aliveRaw kd' r'; · rfl
          rw [aliveRaw_iff, hsl] at e; exact absurd e.2 (ne_mkHdr_of_dead hdead _ _)
        rw [before]
        apply Bool.eq_false_iff.mpr; intro e
        rw [aliveRaw_iff] at e
        simp only [hsl, Mem.read_write, hic, and_self, ite_true] at e
        obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' (nextGen_lt _) (genOf_lt r') e.2
        exfalso; rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hg, e2]))
      · simp only [aliveRaw, Mem.read_write, Ne.symm hsl, false_and, ite_false]
  · -- Bump a new slot.
    rename_i hfl
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hic : a.next < Mem.cap (Mem.grow a.hdr (a.next + 1)) := by
        have := Mem.cap_grow a.hdr (a.next + 1); omega
      have hs : slotOf (mkRaw a.next (nextGen (Mem.read (Mem.grow a.hdr (a.next + 1)) a.next))) = a.next :=
        slotOf_mkRaw _ hn (nextGen_lt _)
      have hg : genOf (mkRaw a.next (nextGen (Mem.read (Mem.grow a.hdr (a.next + 1)) a.next))) =
          nextGen (Mem.read (Mem.grow a.hdr (a.next + 1)) a.next) := genOf_mkRaw hn (nextGen_lt _)
      refine ⟨?_, ?_, ?_, fun o => Mem.read_grow _ _ _⟩
      · rw [aliveRaw_iff, hs, hg]; exact ⟨Nat.lt_succ_self _, by rw [Mem.read_write, ite_cond_eq_true _ _ (eq_true ⟨rfl, hic⟩)]⟩
      · intro kd'; cases e : a.aliveRaw kd' _; · rfl
        rw [aliveRaw_iff, hs] at e; omega
      · intro kd' r' hk' hne
        by_cases hsl : slotOf r' = a.next
        · have before : a.aliveRaw kd' r' = false := by
            cases e : a.aliveRaw kd' r'; · rfl
            rw [aliveRaw_iff, hsl] at e; omega
          rw [before]
          apply Bool.eq_false_iff.mpr; intro e
          rw [aliveRaw_iff] at e
          simp only [hsl, Mem.read_write, hic, and_self, ite_true] at e
          obtain ⟨e1, e2⟩ := mkHdr_inj hk hk' (nextGen_lt _) (genOf_lt r') e.2
          exfalso; rcases hne with hne | hne
          · exact hne e1.symm
          · exact hne (raw_eq (by rw [hsl, hs]) (by rw [hg, e2]))
        · have : (slotOf r' < a.next + 1) = (slotOf r' < a.next) := by
            apply propext; omega
          simp only [aliveRaw, Mem.read_write, Ne.symm hsl, false_and, ite_false, Mem.read_grow, this]
    · simp at h

theorem claim_none {a : Arena K M} {kd : Nat} (h : a.claim kd = none) : a.canAlloc = false := by
  unfold claim at h
  split at h
  · simp at h
  · rename_i hfl
    split at h
    · simp at h
    · rename_i hn; simp [canAlloc, hfl, hn]

theorem alloc_eq {a a' : Arena K M} {k : K} (init : (f : Field k) → Ty f) {r : UInt64}
    (h : a.claim (kindIdx k) = some (r, a')) :
    a.alloc k init = (⟨r⟩, a'.initFields r init (fields k)) := by
  simp [alloc, h]

theorem alloc_fresh (a : Arena K M) (k : K) (init : (f : Field k) → Ty f) (hc : a.canAlloc = true) :
    (a.alloc k init).2.alive (a.alloc k init).1 ∧ a.alive (a.alloc k init).1 = false ∧
    (∀ f, (a.alloc k init).2.get (a.alloc k init).1 f = init f) ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'),
      (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ (a.alloc k init).1.raw) →
      (a.alloc k init).2.alive q = a.alive q ∧ (a.alloc k init).2.get q g = a.get q g := by
  match hcl : a.claim (kindIdx k) with
  | none => rw [claim_none hcl] at hc; simp at hc
  | some (r, a') =>
    rw [alloc_eq init hcl]
    obtain ⟨hnew, hold, hframe, hfld⟩ := claim_spec (kindIdx_lt k) hcl
    have hs : slotOf r < a'.next := (aliveRaw_iff.mp hnew).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [alive, aliveRaw_initFields]; exact hnew
    · exact hold _
    · intro f
      have hcap : off (K := K) r (index f) < Mem.cap a'.fld :=
        Nat.lt_of_lt_of_le (off_lt hs (index_lt f)) a'.inv.fld_cap
      simp only [get, aliveRaw_initFields, hnew, ite_true,
        read_initFields_self _ _ _ _ f (mem_fields f) hcap, WordCodec.dec_enc]
    · intro k' q g hne
      have ha : a'.aliveRaw (kindIdx k') q.raw = a.aliveRaw (kindIdx k') q.raw :=
        hframe _ _ (kindIdx_lt k') hne
      refine ⟨by simp only [alive, aliveRaw_initFields]; exact ha, ?_⟩
      simp only [get, aliveRaw_initFields, ha]
      split
      · rename_i hq
        rw [read_initFields_other, hfld]
        intro f _ e
        obtain ⟨hsl, -⟩ := off_inj (K := K) (index_lt f) (index_lt g) e
        obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') hnew (ha.trans hq) hsl
        rcases hne with hne | hne
        · exact hne e1.symm
        · exact hne e2.symm
      · rfl

theorem free_dead (a : Arena K M) {k : K} (p : Ptr k) :
    (a.free p).alive p = false ∧
    ∀ {k' : K} (q : Ptr k') (g : Field k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
      (a.free p).alive q = a.alive q ∧ (a.free p).get q g = a.get q g := by
  unfold free
  split
  · rename_i h
    have hs := (aliveRaw_iff.mp h).1
    have hc : slotOf p.raw < Mem.cap a.hdr := by have := a.inv.hdr_cap; omega
    have dead : (a.freeAt h).aliveRaw (kindIdx k) p.raw = false := by
      cases e : (a.freeAt h).aliveRaw (kindIdx k) p.raw; · rfl
      rw [aliveRaw_iff] at e
      simp only [freeAt, Mem.read_write, hc, and_self, ite_true] at e
      exact absurd e.2 (ne_mkHdr_of_dead (deadHdr_dead _) _ _)
    have frame : ∀ {k' : K} (q : Ptr k'), (kindIdx k' ≠ kindIdx k ∨ q.raw ≠ p.raw) →
        (a.freeAt h).aliveRaw (kindIdx k') q.raw = a.aliveRaw (kindIdx k') q.raw := by
      intro k' q hne
      by_cases hsl : slotOf q.raw = slotOf p.raw
      · have before : a.aliveRaw (kindIdx k') q.raw = false := by
          cases e : a.aliveRaw (kindIdx k') q.raw; · rfl
          obtain ⟨e1, e2⟩ := alive_unique (kindIdx_lt k) (kindIdx_lt k') h e hsl.symm
          rcases hne with hne | hne
          · exact absurd e1.symm hne
          · exact absurd e2.symm hne
        rw [before]
        cases e : (a.freeAt h).aliveRaw (kindIdx k') q.raw; · rfl
        rw [aliveRaw_iff] at e
        simp only [freeAt, hsl, Mem.read_write, hc, and_self, ite_true] at e
        exact absurd e.2 (ne_mkHdr_of_dead (deadHdr_dead _) _ _)
      · (simp only [aliveRaw, freeAt, Mem.read_write, Ne.symm hsl, false_and, ite_false]) <;> rfl
    refine ⟨dead, fun q g hne => ⟨frame q hne, ?_⟩⟩
    simp only [get]; rw [frame q hne]; rfl
  · rename_i h
    exact ⟨by simpa [alive] using h, fun _ _ _ => ⟨rfl, rfl⟩⟩

end Arena

instance : Store (Arena K M) K where
  empty := Arena.empty
  get a _ p f := a.get p f
  set a _ p f v := a.set p f v
  alive a _ p := a.alive p
  canAlloc a := a.canAlloc
  alloc a k init := a.alloc k init
  free a _ p := a.free p
  get_set_eq := Arena.get_set_eq
  get_set_ne := Arena.get_set_ne
  get_dead := Arena.get_dead
  alive_set := Arena.alive_set
  alloc_fresh := Arena.alloc_fresh
  free_dead := Arena.free_dead

/-- The store on one byte array per memory. -/
abbrev ByteStore (K : Type) [Schema K] := Arena K ByteArray
/-- The store on hash maps: the reference implementation. -/
abbrev HashStore (K : Type) [Schema K] := Arena K HashMem

end Bytestore

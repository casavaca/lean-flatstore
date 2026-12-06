import Bytestore
import Test.Model

/-!
# A schema with kinds of very different sizes

`small` holds one word, `wide` sixteen. Without size classes every slot is as wide as the widest
kind, so a store of mostly small objects pays sixteen words for each of them; with size classes it
pays one. This allocates `n` small objects and `n / 8` wide ones, writes and reads them, and
reports the time and the peak resident memory, which is what the layout is about.
-/

namespace Wide
open Bytestore Bytestore.Schema Bytestore.MemPrim

inductive K | small | wide
  deriving DecidableEq, Repr

inductive SmallF | a
  deriving DecidableEq, Repr
inductive WideF | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f9 | fa | fb | fc | fd | fe | ff
  deriving DecidableEq, Repr

abbrev KF : K → Type
  | .small => SmallF
  | .wide => WideF

abbrev KT : {k : K} → KF k → Type
  | .small, _ => UInt64
  | .wide, _ => UInt64

abbrev kIdx : {k : K} → KF k → Nat
  | .small, .a => 0
  | .wide, f => match f with
    | .f0 => 0 | .f1 => 1 | .f2 => 2 | .f3 => 3 | .f4 => 4 | .f5 => 5 | .f6 => 6 | .f7 => 7
    | .f8 => 8 | .f9 => 9 | .fa => 10 | .fb => 11 | .fc => 12 | .fd => 13 | .fe => 14 | .ff => 15

instance : Schema K where
  Field := KF
  Ty := KT
  kindIdx | .small => 0 | .wide => 1
  kindIdx_lt k := by cases k <;> decide
  kindIdx_inj {k k'} h := by cases k <;> cases k' <;> simp_all
  cls | .small => classOf 1 | .wide => classOf 16
  cls_lt k := by cases k <;> decide
  slotWidth | .small => classWidth (classOf 1) | .wide => classWidth (classOf 16)
  slotWidth_lt k := by cases k <;> decide
  slotWidth_cls {k k'} h := by cases k <;> cases k' <;> simp_all <;> decide
  codec {k} f := match k, f with
    | .small, _ => inferInstance
    | .wide, _ => inferInstance
  index := kIdx
  index_fit {k} f := by cases k <;> cases f <;> decide
  index_inj {k f g} h := by cases k <;> cases f <;> cases g <;> simp_all [kIdx]
  index_disj {k f g} h := by
    cases k <;> cases f <;> cases g <;> first | exact absurd rfl h | decide
  fields
    | .small => [.a]
    | .wide => [.f0, .f1, .f2, .f3, .f4, .f5, .f6, .f7, .f8, .f9, .fa, .fb, .fc, .fd, .fe, .ff]
  mem_fields {k} f := by cases k <;> cases f <;> simp
  dflt {k} f := match k, f with
    | .small, _ => 0
    | .wide, _ => 0

@[noinline] def build (n : Nat) : Array (Ptr K.small) × Array (Ptr K.wide) × MemMap K := Id.run do
  let mut s : MemMap K := MemMap.empty
  let mut ss : Array (Ptr K.small) := #[]
  let mut ws : Array (Ptr K.wide) := #[]
  for i in [:n] do
    let (p, s') := s.alloc K.small fun _ => i.toUInt64
    s := s'
    ss := ss.push p
    if i % 8 == 0 then
      let (q, s') := s.alloc K.wide fun _ => i.toUInt64
      s := s'
      ws := ws.push q
  return (ss, ws, s)

/-! Accessors of the type the user means, as `Test/Graph.lean` writes them. -/

@[inline] def getSmall (s : MemMap K) (p : Ptr K.small) : UInt64 := s.get p SmallF.a
@[inline] def setSmall (s : MemMap K) (p : Ptr K.small) (v : UInt64) : MemMap K :=
  s.set p SmallF.a v
@[inline] def getWide0 (s : MemMap K) (q : Ptr K.wide) : UInt64 := s.get q WideF.f0
@[inline] def getWideF (s : MemMap K) (q : Ptr K.wide) : UInt64 := s.get q WideF.ff
@[inline] def setWideF (s : MemMap K) (q : Ptr K.wide) (v : UInt64) : MemMap K :=
  s.set q WideF.ff v

@[noinline] def pass (s : MemMap K) (ss : Array (Ptr K.small)) (ws : Array (Ptr K.wide)) :
    MemMap K × UInt64 := Id.run do
  let mut s := s
  for p in ss do
    s := setSmall s p (getSmall s p + 1)
  for q in ws do
    s := setWideF s q (getWide0 s q + 1)
  let mut acc : UInt64 := 0
  for p in ss do
    acc := acc + getSmall s p
  for q in ws do
    acc := acc + getWideF s q
  return (s, acc)

def peakKB : IO Nat := do
  let txt ← IO.FS.readFile "/proc/self/status"
  for line in txt.splitOn "\n" do
    if line.startsWith "VmHWM:" then
      let digits := String.ofList (line.toList.filter Char.isDigit)
      return digits.toNat?.getD 0
  return 0

def run (args : List String) : IO Unit := do
  let n := (args[0]?.bind (·.toNat?)).getD 1000000
  let reps := (args[1]?.bind (·.toNat?)).getD 3
  let mut bt : Nat := 0
  let mut pt : Nat := 0
  for _ in [:reps] do
    let t0 ← IO.monoNanosNow
    let (ss, ws, s) := build n
    let t1 ← IO.monoNanosNow
    let (s, acc) := pass s ss ws
    let t2 ← IO.monoNanosNow
    if bt == 0 || t1 - t0 < bt then bt := t1 - t0
    if pt == 0 || t2 - t1 < pt then pt := t2 - t1
    if acc == 0 then IO.eprintln "unexpected"
    if s.alive (⟨0⟩ : Ptr K.small) then IO.eprintln "unexpected"
  IO.println s!"n={n} build {bt / 1000000} ms  pass {pt / 1000000} ms  peak {(← peakKB) / 1024} MB"

end Wide

def main (args : List String) : IO Unit := Wide.run args

import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# A value that does not fit a word

A memory is a byte array of 64-bit words until a value of `2 ^ 64` or more is written to it, and an
encoded array of numbers from then on. These checks run the compiled code across that switch.
-/

namespace BigWord
open FlatStore

/-- Words, then the switch, then ordinary writes through all four write operations. -/
def mem : Mem :=
  let m := (Mem.emptyWithCapacity 4).write 0 (2 ^ 64 - 1)
  let m := (m.writeU64 1 7).writeAt 2 (2 ^ 64 - 1)
  let m := m.write 3 (2 ^ 64)
  let m := m.write 9 (2 ^ 200 + 5)
  let m := (m.writeU64 1 8).write 4 11
  (m.writeAt 5 12).writeAtU64 6 13

/-- Every address of `mem`, read by all four read operations. -/
def reads (m : Mem) : List (Nat × Nat × UInt64 × UInt64) :=
  (List.range 12).map fun i =>
    (m.read i, m.readAt i.toUSize, m.readU64 i, m.readAtU64 i.toUSize)

def expected : List (Nat × Nat × UInt64 × UInt64) :=
  [2 ^ 64 - 1, 8, 2 ^ 64 - 1, 2 ^ 64, 11, 12, 13, 0, 0, 2 ^ 200 + 5, 0, 0].map fun v =>
    (v, v, v.toUInt64, v.toUInt64)

example : reads mem = expected := by native_decide

/-- A big value overwritten by a small one, and a big value past the end of an empty memory. -/
example : ((mem.write 9 1).read 9, (mem.write 9 1).read 3) = (1, 2 ^ 64) := by native_decide

example : ((Mem.empty.writeAt 100 (2 ^ 64)).read 100, (Mem.empty.writeAt 100 (2 ^ 64)).read 99)
    = (2 ^ 64, 0) := by native_decide

/-- Words alone: a run of writes past the end, which extends the array several times. -/
example : (let m := (List.range 1000).foldl (fun m i => m.write i (i * i)) Mem.empty
    (List.range 1001).all fun i => m.read i == if i < 1000 then i * i else 0) = true := by
  native_decide

/-- The same in the encoded form. -/
example : (let m := (List.range 200).foldl (fun m i => m.write i (i * 2 ^ 70)) Mem.empty
    (List.range 201).all fun i => m.read i == if i < 200 then i * 2 ^ 70 else 0) = true := by
  native_decide

end BigWord

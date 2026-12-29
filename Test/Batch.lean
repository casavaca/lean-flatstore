import Test.Shapes

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-! A four-word slot initialized by either writer. Both kinds share the same table. -/

namespace Batch
open FlatStore

slot_schema Rows where
  single where
    a : UInt64
    b : UInt64
    c : UInt64
    d : UInt64
  multi where
    pair : Shapes.Pair
    x : UInt32
    y : UInt32

/-- The first slot leaves a gap for slot zero. The second appends four words, including a
heap number. Each kind then reuses a slot freed by the other. -/
def check : Bool := Id.run do
  let first := Rows.multi.new Rows.Store.empty ⟨1, 2⟩ 3 4
  let second := Rows.single.new first.store 5 6 7 (2^63 + 8)
  let third := Rows.single.new (Rows.multi.free second.store first.ptr) 9 10 11 12
  unless Rows.single.d third.store second.ptr == 2^63 + 8 do return false
  let last := Rows.multi.new (Rows.single.free third.store second.ptr) ⟨13, 14⟩ 15 16
  return Rows.single.a last.store third.ptr == 9 && Rows.single.d last.store third.ptr == 12 &&
    (Rows.multi.pair last.store last.ptr).hi == 14 && Rows.multi.y last.store last.ptr == 16

example : check = true := by native_decide

end Batch

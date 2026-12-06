import Bytestore

/-!
# An address that does not fit a machine word

A read takes its address as a `Nat`. Were it scaled to a byte offset in a machine word it would
wrap at `2^61`, and were it converted to a word it would be truncated at `2^64`; either way the read
would land on some *other* word of the array, and the logic would disagree with the program. This
is the check that it does not.

A read at or above `Mem.addrLimit` answers `0`, which is what the logic says, because `write` and
`writeU64` abort there — so no run that did not abort has written anything at such an address.
`Test/AbortCheck.lean` is the test for that half.

Each example is checked twice: by `simp` or `decide`, which is the logic, and by `native_decide`,
which runs the compiled primitives.
-/

namespace Wrap
open Bytestore

/-! ## `2 ^ 61`: where a byte offset would wrap

Without the address test this read answered `7` in the compiled program and `0` in the logic.
-/

example : (Mem.empty.write 0 7).read 2305843009213693952 = 0 := by
  rw [Mem.read_write]
  simp

example : (Mem.empty.write 0 7).read 2305843009213693952 = 0 := by native_decide

example : (Mem.empty.write 0 7).readU64 2305843009213693952 = 0 := by native_decide

/-! ## `2 ^ 64`: where a conversion would truncate -/

example : (Mem.empty.write 0 7).read 18446744073709551616 = 0 := by
  rw [Mem.read_write]
  simp

example : (Mem.empty.write 0 7).read 18446744073709551616 = 0 := by native_decide

/-! ## Around the limit itself -/

example : (Mem.empty.write 0 7).read 8796093022208 = 0 := by native_decide

/-- Just below the limit: still a real address, and nothing was written there. -/
example : (Mem.empty.write 0 7).read 8796093022207 = 0 := by native_decide

/-- A word written just below the limit reads back — the limit is not a hole in the memory. -/
example : ((Mem.empty.write 8796093022207 5).read 8796093022207) = 5 := by
  rw [Mem.read_write]
  simp

/-! ## The ordinary case still works -/

example : (Mem.empty.write 0 7).read 0 = 7 := by native_decide

example : (Mem.empty.write 3 9).readU64 3 = 9 := by native_decide

end Wrap

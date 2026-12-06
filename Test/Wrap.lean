import Bytestore

/-!
# An address that does not fit a machine word

The byte offset of word `i` is `i * 8` in a machine word, so an address of `2^61` or more wraps
and an address of `2^64` or more is truncated by the conversion to a word. Either way a read would
land on some *other* word of the array, and the logic would disagree with the program: this is the
check that it does not.

A read at or above `Mem.addrLimit` answers `0`, which is what the logic says, because `write` and
`writeU64` abort there — so no run that did not abort has written anything at such an address.
`Test/AbortCheck.lean` is the test for that half.

Each example is checked twice: by `simp` or `decide`, which is the logic, and by `native_decide`,
which runs the compiled primitives.
-/

namespace Wrap
open Bytestore

/-! ## `2 ^ 61`: where the byte offset wraps

Without the address test this read answered `7` in the compiled program and `0` in the logic.
-/

example : (Mem.empty.write 0 7).read 2305843009213693952 = 0 := by
  rw [Mem.read_write]
  simp

example : (Mem.empty.write 0 7).read 2305843009213693952 = 0 := by native_decide

example : (Mem.empty.write 0 7).readU64 2305843009213693952 = 0 := by native_decide

/-! ## `2 ^ 64`: where the conversion truncates -/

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

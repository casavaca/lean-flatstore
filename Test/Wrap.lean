import FlatStore

-- `native_decide` below evaluates compiled code and trusts the compiler for the result.
set_option trustEvalAsAxioms true

/-!
# An address that does not fit a machine word

A read takes its address as a `Nat`. Were it scaled to a byte offset in a machine word it would
wrap at `2^61`, and were it converted to a word it would be truncated at `2^64`; either way the read
would land on some *other* word of the array, and the logic would disagree with the program. This
is the check that it does not.

A memory is an array read with `Array.getD`, which takes a `Nat` index, so a read at an address
that large is past the end of the array and answers `0`, as the logic says.

Each example is checked twice: by `simp` or `decide`, which is the logic, and by `native_decide`,
which runs the compiled primitives.
-/

namespace Wrap
open FlatStore

/-! ## `2 ^ 61`: where a byte offset would wrap

A carrier that scaled the address to a byte offset in a machine word would answer `7` here.
-/

example : (Mem.empty.write 0 7).read (2 ^ 61) = 0 := by
  rw [Mem.read_write]
  simp

example : (Mem.empty.write 0 7).read (2 ^ 61) = 0 := by native_decide

example : (Mem.empty.write 0 7).readU64 (2 ^ 61) = 0 := by native_decide

/-! ## `2 ^ 64`: where a conversion would truncate -/

example : (Mem.empty.write 0 7).read (2 ^ 64) = 0 := by
  rw [Mem.read_write]
  simp

example : (Mem.empty.write 0 7).read (2 ^ 64) = 0 := by native_decide

/-! ## The ordinary case still works -/

example : (Mem.empty.write 0 7).read 0 = 7 := by native_decide

example : (Mem.empty.write 3 9).readU64 3 = 9 := by native_decide

end Wrap

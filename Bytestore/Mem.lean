/-!
# The words under a memory

At run time a memory is a `Words`: a growable array of 64-bit words, word `i` at index `i`. It is
a Lean scalar array whose elements are 8 bytes wide, and the functions below are the ones in
`c/mem.c`, which read and write those elements as `uint64_t`.

They are `opaque`: the logic knows nothing about them, and no proof uses them. What they are
trusted to compute is stated once, in `MemPrim/Mem.lean`, where the five primitives of a memory
call them.
-/

namespace Bytestore

/-- What a `Words` is made of: a type the logic only knows to be nonempty. -/
opaque WordsPointed : NonemptyType

/-- A growable array of 64-bit words; at run time a Lean scalar array with 8-byte elements. -/
def Words : Type := WordsPointed.type

instance : Nonempty Words := WordsPointed.property

namespace Words

/-- The array of no words. -/
@[extern "bytestore_words_empty"]
opaque empty (u : Unit) : Words

/-- Word `i`, or `0` if the array does not reach that far. An index too large to be a machine word
is past the end of every array, so it reads `0` too. -/
@[extern "bytestore_words_read"]
opaque read (a : @& Words) (i : @& Nat) : UInt64

/-- The array with `w` at word `i`, grown with zeros to reach it if it does not. In place when the
array is not shared. Aborts at an index of `2^43` or more, as `abortOutOfMemory` does. -/
@[extern "bytestore_words_write"]
opaque write (a : Words) (i : UInt64) (w : UInt64) : Words

end Words

/-- The address space is exhausted: this aborts the process the way Lean's own runtime does when an
array capacity cannot be represented.

It asks for `Nonempty α` rather than `Inhabited α` on purpose. The call never returns, so a *value*
of the result type is not needed, and requiring one would mean every type an abort can occur in
needs a public way to produce an arbitrary value of itself — which for a type whose contents are a
property of the memory behind it is a value with the property missing. `Nonempty` is a proof, and a
proof cannot be run. -/
@[never_extract, extern "bytestore_panic_out_of_memory"]
opaque abortOutOfMemory {α : Type} [Nonempty α] (u : Unit) : α

end Bytestore

import Test.Graph

/-!
# A store value cannot be taken apart

`SlotMap` and `OwnMap` hold their model in a `Sealed`, so eliminating one yields a predicate, a
proof and a `Squash` of an opaque type: nothing a program can read. These are the attempts, as
`example`s that must fail; each is spelled out in a comment, since a file cannot contain code
that does not compile.

- Reading a field of the model, as `SlotMap.casesOn s (fun m => m.next)` did while the model was
  the structure's own field: the field is now a `Sealed`, which has no `next`.
- Consuming the run-time handle: `Squash.lift handle (fun _ => 1)` needs `Subsingleton Nat`.
- Recovering the model from the predicate: `Classical.choose uniq` is noncomputable.
-/

namespace Example
open Bytestore

/-- Eliminating a store is allowed, and gives nothing: this is the only computable use. -/
def constantly (s : SlotMap Kind) : Nat := SlotMap.casesOn (motive := fun _ => Nat) s fun _ => 0

example (s : SlotMap Kind) : constantly s = 0 := rfl

end Example

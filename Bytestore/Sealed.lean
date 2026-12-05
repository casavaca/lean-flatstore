/-!
# Sealed values

`Sealed α` holds an `α` in the logic and nothing a program can look at. A store type wraps its
model in it: the laws speak about the model, while at run time the value is the byte
implementation, put there by `unsafeCast` in the `implemented_by` wrappers.

Eliminating a `Sealed α` gives a predicate, a proof and a `Squash` of an opaque type. Predicates
and proofs are erased by the compiler, and a `Squash` can only be consumed by a function into a
subsingleton, so no compiled program can read the model out of a sealed value, or tell what the
run-time object is. Reading the model is `Sealed.val`, which is noncomputable.

The handle is a `Squash` of an opaque type so that the compiler keeps the value as a reference
counted object: a structure whose fields are all erased is compiled as a scalar.
-/

namespace Bytestore

/-- What a sealed value is at run time. Opaque: the logic knows nothing about it. -/
opaque HandlePointed : NonemptyType

/-- The run-time object of a sealed value, as seen by the logic. -/
def Handle : Type := Squash HandlePointed.type

instance : Nonempty Handle := ⟨Squash.mk (Classical.choice HandlePointed.property)⟩

instance : Subsingleton Handle := inferInstanceAs (Subsingleton (Squash _))

/-- An `α` in the logic; at run time, an object no program can inspect. -/
structure Sealed (α : Type) where
  private mk ::
  private pred : α → Prop
  private uniq : ∃ a, pred = (· = a)
  private handle : Handle

namespace Sealed

variable {α : Type}

/-- Wrap a value. -/
noncomputable def wrap (a : α) : Sealed α := ⟨(· = a), ⟨a, rfl⟩, Classical.ofNonempty⟩

/-- The sealed value. -/
noncomputable def val (s : Sealed α) : α := Classical.choose s.uniq

@[simp] theorem val_wrap (a : α) : (wrap a).val = a := by
  have h := congrFun (Classical.choose_spec (wrap a).uniq) a
  exact (cast h (rfl : a = a)).symm

@[simp] theorem wrap_val (s : Sealed α) : wrap s.val = s := by
  obtain ⟨p, ⟨a, rfl⟩, h⟩ := s
  have hv : (⟨(· = a), ⟨a, rfl⟩, h⟩ : Sealed α).val = a := by
    have e := congrFun (Classical.choose_spec (⟨(· = a), ⟨a, rfl⟩, h⟩ : Sealed α).uniq) a
    exact (cast e (rfl : a = a)).symm
  simp only [wrap, hv]
  congr 1
  exact Subsingleton.elim _ _

theorem val_inj {s t : Sealed α} (h : s.val = t.val) : s = t := by
  rw [← wrap_val s, ← wrap_val t, h]

end Sealed

end Bytestore

import Lake
open Lake DSL System

package flatstore

/-- The library itself: the interface, the laws and the implementation. -/
@[default_target]
lean_lib FlatStore

/-- The differential tests, the models they compare against, and the example schemas. A default
target so that every file under `Test/` is checked by `lake build`, including the ones no
executable imports. -/
@[default_target]
lean_lib Test where
  globs := #[.andSubmodules `Test]

/-- The benchmarks. -/
lean_lib Bench

@[default_target]
lean_exe difftest where
  root := `Test.DiffTest

@[default_target]
lean_exe bench where
  root := `Bench.Bench

@[default_target]
lean_exe owndiff where
  root := `Test.OwnDiff

/-- Times `alloc` on a `UInt64` field, with values below and at or above `2^63`: above it a word
is a heap number in the field memory rather than a tagged scalar. A default target so that
`lake build` keeps it compiling. -/
@[default_target]
lean_exe encbench where
  root := `Bench.EncBench

@[default_target]
lean_exe ownfuzz where
  root := `Test.OwnFuzz

/-- Kinds of different sizes and fields of several words, against the model. -/
@[default_target]
lean_exe shapetest where
  root := `Test.Shapes

/-- Checks that the ring workload's time grows linearly in the number of objects: a silent copy of
a store's byte arrays would make it quadratic. -/
@[default_target]
lean_exe lincheck where
  root := `Bench.Linear
  exeName := "lincheck"

/-- A schema whose kinds have very different sizes: what the size classes are for. -/
@[default_target]
lean_exe widebench where
  root := `Bench.Wide

/-- The store `slot_schema` generates, against the model. -/
@[default_target]
lean_exe gendiff where
  root := `Test.GenDiff

/-- The vector fields `slot_schema` generates, against a model of arrays. -/
@[default_target]
lean_exe vecdiff where
  root := `Test.VecDiff

/-- The owning store `slot_schema` generates, against the ownership model. -/
@[default_target]
lean_exe owngendiff where
  root := `Test.OwnGenDiff

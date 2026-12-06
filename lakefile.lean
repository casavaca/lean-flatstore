import Lake
open Lake DSL System

package bytestore

/-- The library itself: the interface, the laws and the byte implementation. -/
@[default_target]
lean_lib Bytestore where
  -- So that `#eval` and other interpreted code can call the functions of `c/mem.c`.
  precompileModules := true

/-- The differential tests, the models they compare against, and the example schemas. A default
target so that every file under `Test/` is checked by `lake build`, including the ones no
executable imports, such as the `#guard_msgs` tests of `Test/Sealed.lean`. -/
@[default_target]
lean_lib Test where
  globs := #[.andSubmodules `Test]

/-- The benchmarks. -/
lean_lib Bench

/-- `c/mem.c`: the 64-bit load and store, and the out-of-memory abort. -/
target «mem.o» pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mem.c"
  let oFile := pkg.buildDir / "c" / "mem.o"
  buildO oFile src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-DNDEBUG", "-fPIC"] "cc"

extern_lib «bytestore-c» pkg := do
  let o ← fetch <| pkg.target ``«mem.o»
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "bytestore-c") #[o]

@[default_target]
lean_exe difftest where
  root := `Test.DiffTest

@[default_target]
lean_exe bench where
  root := `Bench.Bench

@[default_target]
lean_exe owndiff where
  root := `Test.OwnDiff

/-- Times `alloc` on `UInt64` fields, with values below and at or above `2^63`. -/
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

/-- The owning store `slot_schema` generates, against the ownership model. -/
@[default_target]
lean_exe owngendiff where
  root := `Test.OwnGenDiff

/-- Checks that the out-of-memory abort really aborts: a write past the address limit, and one of a
value too wide for a word, must each stop the process rather than return. It spawns itself, so it
exits `0` when both children aborted. -/
@[default_target]
lean_exe abortcheck where
  root := `Test.AbortCheck

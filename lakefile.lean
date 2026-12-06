import Lake
open Lake DSL System

package bytestore

/-- The library itself: the interface, the laws and the byte implementation. -/
@[default_target]
lean_lib Bytestore where
  -- So that `#eval` and other interpreted code can call the functions of `c/mem.c`.
  precompileModules := true

/-- The differential test and the example schema it uses. -/
lean_lib Test

/-- The benchmarks. -/
lean_lib Bench

/-- `c/mem.c`: the 64-bit load and store, and the out-of-memory abort. -/
target «mem.o» pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mem.c"
  let oFile := pkg.buildDir / "c" / "mem.o"
  buildO oFile src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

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

/-- The one-definition owning store on `Mem`, against the model. -/
@[default_target]
lean_exe ownmemdiff where
  root := `Test.OwnMemDiff
  exeName := "ownmemdiff"

/-- The one-definition slot map on `Mem`, against the model. -/
@[default_target]
lean_exe memdiff where
  root := `Test.MemDiff
  exeName := "memdiff"

/-- The store `slot_schema` generates, against the model. -/
@[default_target]
lean_exe gendiff where
  root := `Test.GenDiff

/-- The owning store `slot_schema` generates, against `OwnMap`. -/
@[default_target]
lean_exe owngendiff where
  root := `Test.OwnGenDiff

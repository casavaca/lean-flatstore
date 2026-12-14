import FlatStore.MemPrim.OwnPush2

/-! `#guard_msgs` fails the build if the generic `push2` law (fused push = two single pushes, as a
whole `Alloced`) or the store-level facts it rests on ever depend on more than Lean's three
standard axioms. -/

/--
info: 'FlatStore.MemPrim.OwnMap.pushOwn2CW_eq_pushOwnCW_pushOwnCW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlatStore.MemPrim.OwnMap.pushOwn2CW_eq_pushOwnCW_pushOwnCW

/--
info: 'FlatStore.MemPrim.OwnMap.pushOwn2CW_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlatStore.MemPrim.OwnMap.pushOwn2CW_store

/--
info: 'FlatStore.MemPrim.OwnMap.pushOwn2CW_ptr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FlatStore.MemPrim.OwnMap.pushOwn2CW_ptr

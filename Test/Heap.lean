import FlatStore

/-!
# The heap: a bump allocator inside the store

`MemMap.malloc` hands out a block of the store's heap and `MemMap.mallocWrite` hands out one that
holds given words. This file runs them on a concrete store — a plain one and an owning one — and
states each law of the heap once, closing it by the law, so that a change to the statement of a law
shows here.
-/

open FlatStore FlatStore.Schema FlatStore.MemPrim

namespace Heap

slot_schema Shapes where
  circle where
    radius : UInt64
    tag : UInt32

slot_schema OwnShapes where
  circle where
    radius : UInt64
    next : circle?

/-! ## A plain store -/

abbrev M := MemMap Shapes.Kind

def m0 : M := MemMap.empty

-- The heap starts at `1`: address `0` is no block.
#guard m0.heapTop == 1

-- `malloc` hands out the old top and moves it on, and writes nothing.
def a1 : Alloced Nat M := m0.malloc 3
#guard a1.ptr == 1
#guard a1.store.heapTop == 4
#guard (List.range 8).all fun i => a1.store.heapRead i == 0

-- A word written into the block reads back; the words around it do not move.
def w1 : M := (a1.store.heapWrite 2 77).heapWrite 3 88
#guard (List.range 6).map w1.heapRead == [0, 0, 77, 88, 0, 0]
#guard w1.heapTop == 4

-- A second block starts where the first one ends, and `mallocWrite` writes its words.
def a2 : Alloced Nat M := w1.mallocWrite #[10, 20, 30]
#guard a2.ptr == 4
#guard a2.store.heapTop == 7
#guard (List.range 9).map a2.store.heapRead == [0, 0, 77, 88, 10, 20, 30, 0, 0]

-- An empty block is a block of no words at the top.
def a3 : Alloced Nat M := a2.store.mallocWrite #[]
#guard a3.ptr == 7 && a3.store.heapTop == 7

-- The slot map is not touched by the heap, and the heap is not touched by the slot map.
def c0 : Shapes.CirclePtr × Shapes.Store :=
  let r := Shapes.circle.new Shapes.Store.empty 10 11
  (r.ptr, r.store)

def hp : Shapes.Store := (c0.2.mallocWrite #[5, 6, 7]).store
#guard Shapes.circle.alive hp c0.1 == true
#guard (Shapes.circle.radius hp c0.1, Shapes.circle.tag hp c0.1) == (10, 11)

def afterSet : Shapes.Store := Shapes.circle.setRadius hp c0.1 99
#guard (afterSet.heapTop, (List.range 5).map afterSet.heapRead) == (4, [0, 5, 6, 7, 0])
#guard Shapes.circle.radius afterSet c0.1 == 99

def afterFree : Shapes.Store := Shapes.circle.free afterSet c0.1
#guard (afterFree.heapTop, (List.range 5).map afterFree.heapRead) == (4, [0, 5, 6, 7, 0])

def afterNew : Shapes.Store := (Shapes.circle.new afterFree 1 2).store
#guard (afterNew.heapTop, (List.range 5).map afterNew.heapRead) == (4, [0, 5, 6, 7, 0])

-- A word of the heap that is not a word of a machine: values are `Nat`s.
def big : M := (m0.malloc 1).store.heapWrite 1 (2 ^ 70)
#guard big.heapRead 1 == 2 ^ 70

-- A heap address past the end, far off: unbounded addresses, no capacity.
def far : M := m0.heapWrite 1000000 5
#guard far.heapRead 1000000 == 5 && far.heapRead 999999 == 0 && far.heapTop == 1

/-! ## The laws, each stated by hand -/

example (u : M) (n : Nat) : (u.malloc n).ptr = u.heapTop := MemMap.malloc_ptr u n
example (u : M) (n : Nat) : (u.malloc n).store.heapTop = u.heapTop + n := MemMap.heapTop_malloc u n
example (u : M) (n a : Nat) : (u.malloc n).store.heapRead a = u.heapRead a :=
  MemMap.heapRead_malloc u n a
example (u u' : M) (n m : Nat) (h : (u.malloc n).store.heapTop ≤ u'.heapTop) :
    (u.malloc n).ptr + n ≤ (u'.malloc m).ptr := MemMap.malloc_disjoint u u' n m h
example (u : M) (a v : Nat) : (u.heapWrite a v).heapRead a = v := MemMap.heapRead_heapWrite_self u a v
example (u : M) {a j : Nat} (v : Nat) (h : j ≠ a) : (u.heapWrite a v).heapRead j = u.heapRead j :=
  MemMap.heapRead_heapWrite_of_ne u v h
example (u : M) (ws : Array Nat) {i : Nat} (h : i < ws.size) :
    (u.mallocWrite ws).store.heapRead (u.heapTop + i) = ws[i] :=
  MemMap.heapRead_mallocWrite_block u ws h
example (u : M) (ws : Array Nat) {j : Nat} (h : j < u.heapTop) :
    (u.mallocWrite ws).store.heapRead j = u.heapRead j :=
  MemMap.heapRead_mallocWrite_of_lt u ws h
example (u u' : M) (ws vs : Array Nat) (h : (u.mallocWrite ws).store.heapTop ≤ u'.heapTop) :
    (u.mallocWrite ws).ptr + ws.size ≤ (u'.mallocWrite vs).ptr :=
  MemMap.mallocWrite_disjoint u u' ws vs h

-- The heap's operations leave the slot map alone, and the slot map's leave the heap alone.
example (u : M) (a v : Nat) {k : Shapes.Kind} (p : Ptr k) (f : Field k) :
    (u.heapWrite a v).get p f = u.get p f := MemMap.get_heapWrite u a v p f
example (u : M) (ws : Array Nat) {k : Shapes.Kind} (p : Ptr k) :
    (u.mallocWrite ws).store.alive p = u.alive p := MemMap.alive_mallocWrite u ws p
example (u : M) {k : Shapes.Kind} (p : Ptr k) (f : Field k) (v : Ty f) (a : Nat) :
    (u.set p f v).heapRead a = u.heapRead a := MemMap.heapRead_set u p f v a
example (u : M) {k : Shapes.Kind} (p : Ptr k) :
    (u.free p).heapTop = u.heapTop := MemMap.heapTop_free u p

/-! ## An owning store -/

abbrev O := OwnMap OwnShapes.Kind

def o0 : O := OwnMap.empty
def o1 : Alloced Nat O := (OwnShapes.circle.new OwnShapes.Store.empty 10).store.mallocWrite #[1, 2]
#guard o1.ptr == 1 && o1.store.heapTop == 3
#guard (List.range 4).map o1.store.heapRead == [0, 1, 2, 0]
#guard OwnShapes.circle.radius o1.store (OwnShapes.circle.new OwnShapes.Store.empty 10).ptr == 10

example (u : O) (n : Nat) : (u.malloc n).ptr = u.heapTop := OwnMap.malloc_ptr u n
example (u : O) (ws : Array Nat) {j : Nat} (h : j < u.heapTop) :
    (u.mallocWrite ws).store.heapRead j = u.heapRead j := OwnMap.heapRead_mallocWrite_of_lt u ws h
example (u : O) {k : OwnShapes.Kind} (p : Ptr k) (f : Field k) (v : Ty f) (a : Nat) :
    (u.set p f v).heapRead a = u.heapRead a := OwnMap.heapRead_set u p f v a
example (u : O) (a v : Nat) {k : OwnShapes.Kind} (p : Ptr k) :
    (u.heapWrite a v).alive p = u.alive p := OwnMap.alive_heapWrite u a v p

#print axioms MemMap.malloc_disjoint
#print axioms MemMap.heapRead_mallocWrite
#print axioms MemMap.heapRead_set
#print axioms OwnMap.malloc_disjoint
#print axioms OwnMap.heapRead_put

end Heap

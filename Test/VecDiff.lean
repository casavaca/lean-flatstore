import Test.Vec

/-!
# The vector fields against a model

A random sequence of operations on the store `slot_schema` generates for `Test/Vec.lean`'s schema
and, beside it, a plain model: for each object an optional record holding its `Array`s. After every
operation every object's data field and three vectors are read back and compared with the model, so
a block that overlapped another, an old block that was reused, or a write that landed one word off
fails at the operation that did it.

The operations are `new` and `free` of each kind, a write to one element, a write to the whole
vector, a write to the data field, a **push** of one element, and a **move** of a whole vector from
one object's field to another's. Those last two are the operations whose mechanics the model cannot
see: whether a push went in where the block was or moved the vector to a bigger block, and that a
move neither copies an element nor makes a block, show up only in the top, which is why the top is
predicted below.

## The model also predicts the top of the heap, so a leaked block fails

A block that is never given back cannot be seen by reading the vectors — it is simply heap the
store never uses again — so the model tracks it separately, as the exact address the top should
hold:

> `heapTop = 1 + Σ class c: 2 ^ c * (the most blocks of class c ever live at once)`

That equality is what the size-class allocator means. A class's blocks are each either held by a
vector field or on that class's free list, because a block never changes class and nothing merges;
so the list is empty exactly when every block of the class is live, and that is exactly when
`vmalloc` grows the heap by one more `2 ^ c`. So the number of class-`c` blocks the allocator ever
made is the high-water mark of the live ones, which the model counts from its own arrays after
every operation — no intermediate state of an operation passes it, because `vnew` and a push that
has to move both free before they allocate, and `new` allocates one block at a time.

A leak makes the store's top run ahead of the model's; `free` not giving a block back, or `vnew`
asking for a block before it hands the old one over, both fail here at the first operation that
does it.
-/

open FlatStore FlatStore.MemPrim VecFixture

structure BagM where
  tag : UInt32
  nums : Array UInt32
  pts : Array Pt

structure Sys where
  st : V.Store
  bags : Array (V.BagPtr × Option BagM)
  others : Array (V.OtherPtr × Option (Array UInt64))
  /-- Per size class, the most blocks of that class the model ever had live at once — which is how
  many the allocator has ever made. `main` updates it after every step. -/
  hw : Array Nat

/-- `a`, with zeros appended until it has at least `n` entries. -/
def padTo (a : Array Nat) (n : Nat) : Array Nat :=
  if n ≤ a.size then a else a ++ Array.replicate (n - a.size) 0

/-- One more block of class `c`. -/
def bump (a : Array Nat) (c : Nat) : Array Nat :=
  let a := padTo a (c + 1)
  a.set! c (a[c]! + 1)

/-- How many blocks of each class the model says are live. A live object's vector field always has
a block, the empty array included: the block holds the length word. A dead one has none — which is
the whole point. The element widths are the schema's: `UInt32` and `UInt64` one word, `Pt` two. -/
def liveClasses (s : Sys) : Array Nat := Id.run do
  let mut a : Array Nat := #[]
  for (_, m?) in s.bags do
    if let some m := m? then
      a := bump a (szCls (1 + m.nums.size * 1))
      a := bump a (szCls (1 + m.pts.size * 2))
  for (_, m?) in s.others do
    if let some ys := m? then
      a := bump a (szCls (1 + ys.size * 1))
  return a

/-- The running high-water mark, class by class. -/
def maxWith (hw a : Array Nat) : Array Nat := Id.run do
  let mut hw := padTo hw a.size
  for c in [0:a.size] do
    if a[c]! > hw[c]! then hw := hw.set! c a[c]!
  return hw

/-- Where the top must be if every block the allocator ever made is accounted for. -/
def predTop (hw : Array Nat) : Nat := Id.run do
  let mut t := 1
  for c in [0:hw.size] do
    t := t + hw[c]! * 2 ^ c
  return t

/-- The next state of a 64-bit LCG. -/
def next (r : Nat) : Nat := (r * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A random array of `len` values. -/
def randArr {α : Type} (mk : Nat → α) (r : Nat) : Nat → Array α × Nat
  | 0 => (#[], r)
  | n + 1 =>
    let r := next r
    let (a, r) := randArr mk r n
    (a.push (mk (r >>> 33)), r)

def mkPt (n : Nat) : Pt := ⟨n.toUInt32, (n >>> 7).toUInt32⟩

def check (s : Sys) : Option String := Id.run do
  for (p, m?) in s.bags do
    match m? with
    | some m =>
      if V.bag.tag s.st p != m.tag then return some "tag"
      if V.bag.numsToArray s.st p != m.nums then return some "nums"
      if V.bag.ptsToArray s.st p != m.pts then return some "pts"
      if V.bag.numsLength s.st p != m.nums.size then return some "numsLength"
    | none =>
      if V.bag.numsLength s.st p != 0 || V.bag.ptsLength s.st p != 0 then return some "dead bag"
  for (p, m?) in s.others do
    match m? with
    | some ys => if V.other.ysToArray s.st p != ys then return some "ys"
    | none => if V.other.ysLength s.st p != 0 then return some "dead other"
  if s.st.heapTop != predTop s.hw then
    return some s!"heap top: store {s.st.heapTop}, model {predTop s.hw} (classes {s.hw})"
  return none

/-- One random operation. -/
def step (s : Sys) (r : Nat) : Sys × Nat :=
  let r := next r
  let op := (r >>> 33) % 16
  let r := next r
  let pick := r >>> 33
  let r := next r
  let pick2 := r >>> 33
  let r := next r
  let len := (r >>> 33) % 5
  let (a, r) := randArr (·.toUInt32) r len
  let (b, r) := randArr mkPt r ((r >>> 33) % 4)
  let (c, r) := randArr (·.toUInt64) r ((r >>> 33) % 4)
  let nb := s.bags.size
  let no := s.others.size
  let bi := if nb = 0 then 0 else pick % nb
  let oi := if no = 0 then 0 else pick % no
  match op with
  | 0 =>
    let t := (pick2 % 1000).toUInt32
    let res := V.bag.new s.st t a b
    ({ s with st := res.store, bags := s.bags.push (res.ptr, some ⟨t, a, b⟩) }, r)
  | 1 =>
    let res := V.other.new s.st c
    ({ s with st := res.store, others := s.others.push (res.ptr, some c) }, r)
  | 2 | 3 =>
    if h : bi < s.bags.size then
      let (p, m?) := s.bags[bi]
      match m? with
      | none => (s, r)
      | some m =>
        let i := pick2 % (m.nums.size + 1)
        if op = 2 then
          match V.bag.setNumsAt? s.st p i 4242 with
          | some st =>
            let m' := if i < m.nums.size then some { m with nums := m.nums.set! i 4242 } else none
            match m' with
            | some m' => ({ s with st := st, bags := s.bags.set! bi (p, some m') }, r)
            | none => (s, r) -- the store accepted an index the model says is out of range
          | none => (s, r)
        else
          let i := pick2 % (m.pts.size + 1)
          match V.bag.setPtsAt? s.st p i ⟨7, 8⟩ with
          | some st =>
            if i < m.pts.size then
              ({ s with st := st, bags := s.bags.set! bi (p, some { m with pts := m.pts.set! i ⟨7, 8⟩ }) }, r)
            else (s, r)
          | none => (s, r)
    else (s, r)
  | 4 | 5 =>
    if h : bi < s.bags.size then
      let (p, m?) := s.bags[bi]
      match m? with
      | none => (s, r)
      | some m =>
        if op = 4 then
          ({ s with st := V.bag.setNums s.st p a, bags := s.bags.set! bi (p, some { m with nums := a }) }, r)
        else
          ({ s with st := V.bag.setPts s.st p b, bags := s.bags.set! bi (p, some { m with pts := b }) }, r)
    else (s, r)
  | 6 =>
    if h : oi < s.others.size then
      let (p, m?) := s.others[oi]
      match m? with
      | none => (s, r)
      | some _ => ({ s with st := V.other.setYs s.st p c, others := s.others.set! oi (p, some c) }, r)
    else (s, r)
  | 7 =>
    if h : bi < s.bags.size then
      let (p, _) := s.bags[bi]
      ({ s with st := V.bag.free s.st p, bags := s.bags.set! bi (p, none) }, r)
    else (s, r)
  | 8 =>
    if h : oi < s.others.size then
      let (p, _) := s.others[oi]
      ({ s with st := V.other.free s.st p, others := s.others.set! oi (p, none) }, r)
    else (s, r)
  | 9 =>
    if h : bi < s.bags.size then
      let (p, m?) := s.bags[bi]
      match m? with
      | none => (s, r)
      | some m =>
        let t := (pick2 % 1000).toUInt32
        ({ s with st := V.bag.setTag s.st p t, bags := s.bags.set! bi (p, some { m with tag := t }) }, r)
    else (s, r)
  | 10 =>
    if h : oi < s.others.size then
      let (p, m?) := s.others[oi]
      match m? with
      | none => (s, r)
      | some ys =>
        let i := pick2 % (ys.size + 1)
        match V.other.setYsAt? s.st p i 77 with
        | some st =>
          if i < ys.size then
            ({ s with st := st, others := s.others.set! oi (p, some (ys.set! i 77)) }, r)
          else (s, r)
        | none => (s, r)
    else (s, r)
  -- The three pushes. A push onto a dead object changes nothing, which is what the `none` branch
  -- leaves; a push onto a live one is the model's `Array.push`, whatever the block does.
  | 11 | 12 =>
    if h : bi < s.bags.size then
      let (p, m?) := s.bags[bi]
      match m? with
      | none => (s, r)
      | some m =>
        if op = 11 then
          let x : UInt32 := (pick2 % 1000).toUInt32
          let m' := { m with nums := m.nums.push x }
          ({ s with st := V.bag.pushNums s.st p x, bags := s.bags.set! bi (p, some m') }, r)
        else
          let y : Pt := mkPt pick2
          let m' := { m with pts := m.pts.push y }
          ({ s with st := V.bag.pushPts s.st p y, bags := s.bags.set! bi (p, some m') }, r)
    else (s, r)
  | 13 =>
    if h : oi < s.others.size then
      let (p, m?) := s.others[oi]
      match m? with
      | none => (s, r)
      | some ys =>
        let z : UInt64 := (pick2 % 1000).toUInt64
        ({ s with st := V.other.pushYs s.st p z, others := s.others.set! oi (p, some (ys.push z)) },
          r)
    else (s, r)
  -- The two moves, each followed by an empty `setNums`/`setYs` of the field the vector left.
  -- The move itself leaves that field with **no block**, which the model — an `Array` per field —
  -- has no way to say: an empty array is a block of one word, the length. Setting it empty is what
  -- brings the two back into step, and it also exercises the block the move gave back, since an
  -- empty vector takes a class-0 block.
  | 14 =>
    let bj := if nb = 0 then 0 else pick2 % nb
    if h : bi < s.bags.size then
      if h2 : bj < s.bags.size then
        let (p, mp?) := s.bags[bi]'h
        let (q, mq?) := s.bags[bj]'h2
        match V.bag.moveNums? s.st p q with
        | none => (s, r)
        | some st =>
          match mp?, mq? with
          | some mp, some mq =>
            let bags := s.bags.set! bi (p, some { mp with nums := #[] })
            let bags := bags.set! bj (q, some { mq with nums := mp.nums })
            ({ s with st := V.bag.setNums st p #[], bags := bags }, r)
          | _, _ => ({ s with st := st }, r)
      else (s, r)
    else (s, r)
  | _ =>
    let oj := if no = 0 then 0 else pick2 % no
    if h : oi < s.others.size then
      if h2 : oj < s.others.size then
        let (p, mp?) := s.others[oi]'h
        let (q, mq?) := s.others[oj]'h2
        match V.other.moveYs? s.st p q with
        | none => (s, r)
        | some st =>
          match mp?, mq? with
          | some mp, some _ =>
            let others := s.others.set! oi (p, some #[])
            let others := others.set! oj (q, some mp)
            ({ s with st := V.other.setYs st p #[], others := others }, r)
          | _, _ => ({ s with st := st }, r)
      else (s, r)
    else (s, r)

def main (args : List String) : IO UInt32 := do
  let steps := (args.head?.bind String.toNat?).getD 20000
  let mut s : Sys := { st := V.Store.empty, bags := #[], others := #[], hw := #[] }
  let mut r := 12345
  for i in [0:steps] do
    let (s', r') := step s r
    s := { s' with hw := maxWith s'.hw (liveClasses s') }
    r := r'
    if let some e := check s then
      IO.eprintln s!"vecdiff: mismatch at step {i}: {e}"
      return 1
  IO.println s!"vecdiff: {steps} steps ok, {s.bags.size} bags, {s.others.size} others, \
heap top {s.st.heapTop} = the model's, blocks per class {s.hw}"
  return 0

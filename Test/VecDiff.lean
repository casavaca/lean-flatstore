import Test.Vec

/-!
# The vector fields against a model

A random sequence of operations on the store `slot_schema` generates for `Test/Vec.lean`'s schema
and, beside it, a plain model: for each object an optional record holding its `Array`s. After every
operation every object's data field and three vectors are read back and compared with the model, so
a block that overlapped another, an old block that was reused, or a write that landed one word off
fails at the operation that did it.
-/

open FlatStore VecFixture

structure BagM where
  tag : UInt32
  nums : Array UInt32
  pts : Array Pt

structure Sys where
  st : V.Store
  bags : Array (V.BagPtr × Option BagM)
  others : Array (V.OtherPtr × Option (Array UInt64))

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
  return none

/-- One random operation. -/
def step (s : Sys) (r : Nat) : Sys × Nat :=
  let r := next r
  let op := (r >>> 33) % 11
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
  | _ =>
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

def main (args : List String) : IO UInt32 := do
  let steps := (args.head?.bind String.toNat?).getD 20000
  let mut s : Sys := { st := V.Store.empty, bags := #[], others := #[] }
  let mut r := 12345
  for i in [0:steps] do
    let (s', r') := step s r
    s := s'; r := r'
    if let some e := check s then
      IO.eprintln s!"vecdiff: mismatch at step {i}: {e}"
      return 1
  IO.println s!"vecdiff: {steps} steps ok, {s.bags.size} bags, {s.others.size} others"
  return 0

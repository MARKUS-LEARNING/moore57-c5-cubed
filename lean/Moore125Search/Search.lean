/-! # Search for a five-step table of size 10 (program only; its correctness is proved in Sound.lean) -/
namespace Moore57.Search

/-- a set of pairs of digits, as two 50-bit numbers -/
structure M where
  lo : Nat
  hi : Nat
deriving Inhabited, DecidableEq

@[inline] def M.mem (m : M) (a b : Nat) : Bool := if a < 5 then m.lo.testBit (10*a+b) else m.hi.testBit (10*(a-5)+b)
@[inline] def M.add (m : M) (a b : Nat) : M := if a < 5 then ⟨m.lo ||| (1 <<< (10*a+b)), m.hi⟩ else ⟨m.lo, m.hi ||| (1 <<< (10*(a-5)+b))⟩
@[inline] def M.row (m : M) (a : Nat) : Nat := if a < 5 then (m.lo >>> (10*a)) &&& 1023 else (m.hi >>> (10*(a-5))) &&& 1023

/-- `u1`, `u2`: pairs used at distance 1 and 2; `c1`, `c2`: the same with the pair reversed (only used to choose where to branch);
symbols below `k` have been named -/
structure St where
  u1 : M
  u2 : M
  c1 : M
  c2 : M
  k : Nat
deriving Inhabited

/-- does the cycle x,y,z,u,w use some pair twice? -/
@[inline] def rep (x y z u w : Nat) : Bool :=
  let p0 := 10*x+y; let p1 := 10*y+z; let p2 := 10*z+u; let p3 := 10*u+w; let p4 := 10*w+x
  let q0 := 10*x+z; let q1 := 10*y+u; let q2 := 10*z+w; let q3 := 10*u+x; let q4 := 10*w+y
  p0 == p1 || p0 == p2 || p0 == p3 || p0 == p4 || p1 == p2 || p1 == p3 || p1 == p4 || p2 == p3 || p2 == p4 || p3 == p4 ||
  q0 == q1 || q0 == q2 || q0 == q3 || q0 == q4 || q1 == q2 || q1 == q3 || q1 == q4 || q2 == q3 || q2 == q4 || q3 == q4

/-- names allowed when `k` are in use -/
@[inline] def al (k : Nat) : Nat := if k < 10 then (2 <<< k) - 1 else 1023
@[inline] def up (k a : Nat) : Nat := if a < k then k else a+1

/-- number of ways to complete the cycle x,y,..., stopping at `cap` (heuristic) -/
partial def cnt (s : St) (x y cap : Nat) : Nat :=
  let fa := s.u1.row y ||| s.u2.row x
  let fb := s.u2.row y ||| s.c2.row x
  let fe := s.c1.row x ||| s.c2.row y
  let rec le (b a k f e c : Nat) : Nat :=
    if e ≥ 10 then c else if c ≥ cap then c else
    if f.testBit e then le b a k f (e+1) c else
    if rep x y a b e then le b a k f (e+1) c else le b a k f (e+1) (c+1)
  let rec lb (a k f b c : Nat) : Nat :=
    if b ≥ 10 then c else if c ≥ cap then c else
    if f.testBit b then lb a k f (b+1) c else
    let k' := up k b
    lb a k f (b+1) (le b a k' ((s.u1.row b ||| fe ||| s.u2.row a) ||| (1023 ^^^ al k')) 0 c)
  let rec la (f a c : Nat) : Nat :=
    if a ≥ 10 then c else if c ≥ cap then c else
    if f.testBit a then la f (a+1) c else
    let k' := up s.k a
    la f (a+1) (lb a k' ((s.u1.row a ||| fb) ||| (1023 ^^^ al k')) 0 c)
  la (fa ||| (1023 ^^^ al s.k)) 0 0

/-- the open pair with the fewest completions; 100 if there is none -/
partial def pick (s : St) : Nat :=
  let rec go (p best bp : Nat) : Nat :=
    if p ≥ 100 then bp else
    let x := p / 10; let y := p % 10
    if x ≥ s.k then bp else
    if y ≥ s.k || s.u1.mem x y then go (p+1) best bp else
    let c := cnt s x y best
    if c < best then (if c == 0 then p else go (p+1) c p) else go (p+1) best bp
  go 0 1000 100

@[inline] def ok1 (s : St) (x y z : Nat) : Bool := !s.u1.mem y z && !s.u2.mem x z
@[inline] def ok2 (s : St) (x y z u : Nat) : Bool := !s.u1.mem z u && !s.u2.mem y u && !s.u2.mem u x
@[inline] def ok3 (s : St) (x y z u w : Nat) : Bool :=
  !s.u1.mem u w && !s.u1.mem w x && !s.u2.mem z w && !s.u2.mem w y && !rep x y z u w

def addb (s : St) (x y z u w k : Nat) : St where
  u1 := ((((s.u1.add x y).add y z).add z u).add u w).add w x
  u2 := ((((s.u2.add x z).add y u).add z w).add u x).add w y
  c1 := ((((s.c1.add y x).add z y).add u z).add w u).add x w
  c2 := ((((s.c2.add z x).add u y).add w z).add x u).add y w
  k := k

def digs (k : Nat) : List Nat := List.range (min (k+1) 10)

/-- all ways to add the cycle through an open pair; `none` means that the program gives up (never happens) -/
def children (s : St) : Option (List St) :=
  let p := pick s
  let x := p / 10; let y := p % 10
  if x < s.k && y < s.k && !s.u1.mem x y then
    some <| (digs s.k).flatMap fun z => if ok1 s x y z then
      let k1 := max s.k (z+1)
      (digs k1).flatMap fun u => if ok2 s x y z u then
        let k2 := max k1 (u+1)
        (digs k2).flatMap fun w => if ok3 s x y z u w then [addb s x y z u w (max k2 (w+1))] else []
      else [] else []
  else if s.k < 10 then some [{ s with k := s.k + 1 }] else none

/-- `true` if nothing below `s` survives -/
def dead : Nat → St → Bool
  | 0, _ => false
  | n+1, s => match children s with
    | none => false
    | some l => l.all (dead n)

def layer : Nat → List St → Option (List St)
  | 0, l => some l
  | n+1, l => match l.mapM children with
    | none => none
    | some ll => layer n ll.flatten

def st0 : St := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,1⟩
def parts : Nat := 64
/-- the starts at depth 4 whose position is `r` modulo `parts` -/
def part (r : Nat) : Bool := match layer 4 [st0] with
  | none => false
  | some l => (l.zipIdx).all fun p => p.2 % parts != r || dead 60 p.1

def nodes : Nat → St → Nat
  | 0, _ => 1
  | n+1, s => match children s with
    | none => 1
    | some l => l.foldl (fun c t => c + nodes n t) 1
end Moore57.Search

/-!
# A small certificate checker, run by Lean's kernel

Cells are numbers `o = 10*c + x` (`c < 20` a column, `x < 10` a value: side `x/5`, position `x%5`).
Sets of cells are 200-bit numbers. `it` packs the item masks, `nb` packs, for each cell,
the mask of cells compatible with it. A certificate is a stream of base-128 digits: which item to
branch on next.  The functions return `0` for "rejected", and otherwise the unread rest of the stream.
No Mathlib is needed here.
-/
namespace FourRow

/-- Evaluate `x` to a numeral before continuing (lets the kernel share work). -/
def force (x : Nat) (k : Nat → Nat) : Nat := Nat.rec (k 0) (fun n _ => k (n+1)) x

def run (J nb it : Nat) (leaf : Nat → Nat → Nat) (f : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ ih A S s =>
    bif Nat.beq s 0 then 0 else
    Nat.rec s (fun S' _ => force (Nat.succ S') fun S =>
      force (Nat.log2 S) fun o =>
      force (Nat.land A (Nat.shiftRight nb (Nat.mul 200 o))) fun A' =>
      force (Nat.mod s 128) fun d =>
      force (Nat.shiftRight s 7) fun s' =>
      force (bif Nat.blt d J then ih A' (Nat.land A' (Nat.shiftRight it (Nat.mul 200 d))) s'
        else leaf A' s') fun s1 =>
      ih A (Nat.sub S (Nat.pow 2 o)) s1) S) f

def enter (J nb it : Nat) (leaf : Nat → Nat → Nat) (f A s : Nat) : Nat :=
  bif Nat.beq s 0 then 0 else
  force (Nat.mod s 128) fun d =>
  force (Nat.shiftRight s 7) fun s' =>
  bif Nat.blt d J then run J nb it leaf f A (Nat.land A (Nat.shiftRight it (Nat.mul 200 d))) s'
  else leaf A s'

/-- slot of a pair of values: both sides and the difference of positions -/
def slot (a x : Nat) : Nat := (a/5)*10+(x/5)*5+((x%5+5-a%5) % 5)

def orN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun i acc => force acc fun a => Nat.lor a (f i)) n
def andN (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i acc => f i && acc) n
def orL (l : List Nat) (f : Nat → Nat) : Nat := l.foldr (fun j acc => Nat.lor (f j) acc) 0

/-- the `c`-th hexadecimal digit of `r`: rows are stored as 20 digits -/
def dig (r c : Nat) : Nat := Nat.mod (Nat.shiftRight r (4*c)) 16

/-- items met by the cell `o`: its column, and one slot against each given row -/
def js (o : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | k, r :: rs => (k + slot (dig r (o/10)) (o%10)) :: js o (k+20) rs
def its (rs : List Nat) (o : Nat) : List Nat := (o/10) :: js o 20 rs

def full : Nat := 2^200-1
def itOf (rs : List Nat) : Nat := orN 200 fun o => orL (its rs o) fun j => Nat.pow 2 (200*j+o)
def nbOf (rs : List Nat) (it : Nat) : Nat := orN 200 fun o =>
  Nat.shiftLeft (Nat.lor (Nat.xor full (orL (its rs o) fun j => Nat.land (Nat.shiftRight it (200*j)) full))
    (Nat.pow 2 o)) (200*o)

/-- rows 1 and 2 in normal form -/
def R1 : Nat := 0x55555555550000000000
def R2 : Nat := 0x98765432109876543210

/-- start mask for a fourth row: value 0 in column 0, first column on side 1 is `k`, with value 5 -/
def start4 (k : Nat) : Nat := orN 20 fun c =>
  Nat.shiftLeft (bif Nat.beq c 0 then 1 else bif Nat.blt c k then 31 else bif Nat.beq c k then 32 else 1023) (10*c)

/-- no fourth row extends `R1, R2, r` -/
def check4 (r s : Nat) : Bool :=
  Nat.blt 0 (force (itOf [R1,R2,r]) fun it => force (nbOf [R1,R2,r] it) fun nb =>
    Nat.rec s (fun k s => force s fun s => enter 80 nb it (fun _ _ => 0) 200 (start4 (k+1)) s) 19)

/-- flip/shift/scale of a value -/
def phi (m f t0 t1 y : Nat) : Nat := 5*((y/5+f)%2) + (m*(y%5) + (bif Nat.beq (y/5) 0 then t0 else t1))%5

def d7 (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (7*i)) 128

/-- check that rows `R1, R2, r` (with `r` read off the mask `A`) are carried to `R1, R2, rep` -/
def move (r A sg m f1 f2 f3 a0 a1 b0 b1 c0 c1 : Nat) : Bool :=
  Nat.blt 0 (m%5) && andN 20 fun c =>
    Nat.blt 0 (force (Nat.mod (Nat.shiftRight A (10*c)) 1024) fun w => force (Nat.log2 w) fun x =>
      bif Nat.beq w (Nat.pow 2 x) then
        let y1 := dig R1 c; let y2 := dig R2 c
        let k := fun u v w => bif
          (Nat.beq (dig r (slot (phi m f1 a0 a1 u) (phi m f2 b0 b1 v)))
            (slot (phi m f1 a0 a1 u) (phi m f3 c0 c1 w) % 10)) then 1 else 0
        match sg with
        | 0 => k y1 y2 x | 1 => k y1 x y2 | 2 => k y2 y1 x | 3 => k y2 x y1 | 4 => k x y1 y2 | _ => k x y2 y1
      else 0)

def rep (reps i : Nat) : Nat := Nat.mod (Nat.shiftRight reps (80*i)) (Nat.pow 2 80)

def leaf3 (reps : Nat) (A s : Nat) : Nat :=
  force (d7 s 3) fun m => force (d7 s 4) fun f =>
  bif Nat.blt (d7 s 0) 62 && move (rep reps (d7 s 0)) A (d7 s 2) m (f%2) (f/2%2) (f/4)
    (d7 s 5) (d7 s 6) (d7 s 7) (d7 s 8) (d7 s 9) (d7 s 10) then Nat.shiftRight s 77 else 0

/-- every chunk `(A, s)` in the list is verified: no third row inside mask `A` extends -/
def chunks (reps : Nat) (l : List (Nat × Nat)) : Bool :=
  Nat.blt 0 (force (itOf [R1,R2]) fun it => force (nbOf [R1,R2] it) fun nb =>
    l.foldr (fun p acc => bif Nat.beq (enter 60 nb it (leaf3 reps) 200 p.1 p.2) 0 then 0 else acc) 1)

/-- start mask for the third row -/
def start3 : Nat := orN 20 fun c =>
  Nat.shiftLeft (bif Nat.beq c 0 then 1 else bif Nat.beq c 1 then 31 else bif Nat.beq c 5 then 32
    else bif Nat.beq c 10 then 992 else 1023) (10*c)

/-- the top of the third-row tree: every leaf is one of the listed masks -/
def top (masks : List Nat) (s : Nat) : Bool :=
  Nat.blt 0 (force (itOf [R1,R2]) fun it => force (nbOf [R1,R2] it) fun nb =>
    enter 60 nb it (fun A s => bif masks.contains A then Nat.shiftRight s 14 else 0) 200 start3 s)
end FourRow

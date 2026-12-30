# The C5×C5×C5 proof, for a human reader

**Claim.** If a Moore graph Γ of degree 57 and diameter 2 exists, the group P = C5×C5×C5 (order 125) is not a group of
symmetries of Γ.

Lean has checked the whole claim. This page explains the argument. The Lean version follows the same cases with small
changes, noted at the end.

## The idea

Γ has 3250 points. Two joined points share no neighbour, and two unjoined points share exactly one. So Γ has no triangle
and no 4-cycle, and that is used at every step.

P folds the 3250 points into *orbits*, sets of points that P moves among themselves. An orbit has 125 points (call it
*full*), 25 or 5. The small orbits lie in copies of the 50-point Hoffman–Singleton graph or in pentagons. Each copy must
be joined to many full orbits, and there are never enough full orbits to go round.

## Facts used

1. A symmetry of order 5 fixes nothing, a pentagon, or a Hoffman–Singleton graph (known: Mačaj and Širáň, 2010).
2. Let a₁(x) be the number of points that x moves to a neighbour. It is 50, 10 or 25 plus a multiple of 75, in the order
   of fact 1 (known). It is the same for x, x², x³ and x⁴, because the trace of x on the 7-eigenspace,
   (8a₀ + a₁ − 65)/15, is a whole number. Here a₀ counts fixed points.
3. In a full orbit, at most one pair x, x⁻¹ moves points to neighbours. Two different pairs a, b would give the 4-cycle
   v, av, abv, bv, because P is commutative.
4. A point outside a Hoffman–Singleton subgraph has at most one neighbour in it.
5. Let C5×C5 act faithfully on the Hoffman–Singleton graph. Either it has two orbits of 25, or it has five pentagon
   orbits and one orbit of 25. In the first case exactly 4 of its 25 elements move points to neighbours, 25 points each.
   That makes 20 elements of P, since 5 elements of P act as each one.
6. P fixes no point of Γ. Otherwise the 55 or 50 remaining neighbours of a fixed point would need fixed graphs larger
   than fact 1 allows.

Call the 31 subgroups of order 5 **lines** and the 31 subgroups of order 25 **planes**. For a line R that fixes a
Hoffman–Singleton graph, call that graph X(R).

**Separation.** If x is fixed by exactly R, and v is fixed by some R′ and moved by R, then x and v are not joined
whenever v lies in a Hoffman–Singleton graph or pentagon that P preserves and x is outside it. Otherwise x would be
joined to all five points R·v, against fact 4.

**Consequence.** If X(R) has two orbits of 25, each is joined to exactly 10 full orbits, and the two sets of 10 are
disjoint. So there must be at least 20 full orbits.

## Five cases

Let 𝒜 be the set of planes that fix a pentagon. By fact 5, a line lies in 0, 1 or 5 planes of 𝒜. Counting in the
projective plane of order 5 leaves only |𝒜| = 0, 1, 5 or 25.

| Case | Full orbits | Why it fails |
|---|---|---|
| A. \|𝒜\| = 1 | not needed | A line in that plane needs a₁ = 10 plus a multiple of 75, but every contribution is a multiple of 25 |
| B. \|𝒜\| = 25 | 19 | The 25 pentagons need 25 different full orbits |
| C. \|𝒜\| = 5 | 24 | Four Hoffman–Singleton lines lie in one plane, which the four-row lemma forbids |
| D. 𝒜 empty, some plane fixes a Hoffman–Singleton graph | 24 or fewer | Needs three mutually perpendicular ±1 vectors of length 10, which do not exist |
| E. 𝒜 empty, no such plane | 26 − 2k, with 5k Hoffman–Singleton lines | See below |

### Case B

The 25 planes are those missing one line. The other 30 lines each fix a Hoffman–Singleton graph, which uses 875 points
and leaves 19 full orbits. A pentagon point has 2 neighbours in its pentagon and 5 in each of 6 orbits of 25, so 25 in
full orbits. That is exactly one full orbit per pentagon. Two pentagons lie in a common Hoffman–Singleton graph, so by
fact 4 they cannot use the same full orbit.

### Case C

The five planes share a line R₀. Every other Hoffman–Singleton line has two orbits of 25 and lies in none of the five
planes, so it lies in the sixth plane K through R₀. Counting points modulo 125, the number of these lines is 4 modulo 5.
K holds only 5 lines other than R₀, so the number is exactly 4.

Take two of them, R and R′. A point of one orbit of X(R) and the 25 points of an orbit of X(R′) are unjoined, so each
pair has one common neighbour, and it lies in a full orbit. Each full orbit joined to both supplies 5 of these. So every
orbit of X(R) shares exactly 5 full orbits with every orbit of X(R′), and all four lines use the same 20 full orbits.

Label each of the 20 full orbits, for each line, by a side (which of the two orbits it is joined to) and a number modulo
5 (the position modulo K). For any two lines and any choice of sides, the 5 shared full orbits must show all 5
differences.

**Four-row lemma (computer).** Four such rows on 20 columns do not exist. Three do.

### Case D

Suppose the plane Q fixes a Hoffman–Singleton graph Y. Then Y has 10 orbits of 5, each joined to 2 full orbits, 20
different ones in all. Counting modulo 125 gives at least 4 lines R outside Q with their own graph X(R). Each orbit of Y
shares exactly one full orbit with each side of X(R). So the sides of R form a sign vector (u, −u) with u of length 10.
As in case C, different lines give perpendicular vectors. Three mutually perpendicular ±1 vectors need a length divisible
by 4, and 10 is not.

### Case E

There are 5k Hoffman–Singleton lines and 26 − 2k full orbits. For k ≥ 1 at least 20 full orbits are needed, so k ≤ 3.

- **k = 0.** Each of the 62 pairs x, x⁻¹ needs its own full orbit by fact 3. There are 26.
- **k = 1.** The 26 lines that fix nothing give 52 pairs. A pair without a full orbit needs two contributions of 25 from
  Hoffman–Singleton graphs. With 24 full orbits, at least 28 pairs need 56 contributions, and only 50 exist.
- **k = 2.** Write a₁ = 50 + 75g on lines that fix nothing and 25 + 75g on the others. Whole-number multiplicities make
  the sum of g over each plane 1 modulo 5, and the total 1 modulo 25. Counting contributions gives 6·(total) = 5r − 4
  with r ≤ 22, so the total is 1. Then a plane missing the single line with g = 1 has sum 0, a contradiction.
- **k = 3.** All 15 lines use the same 20 full orbits. By the four-row lemma no plane contains 4 of them. The 6 planes
  through one of them then hold at most 1 + 6 × 2 = 13 lines, fewer than 15.

All cases fail, which proves the claim.

## The computer part

- **Search 1** built rows one at a time up to symmetry. It found 416,400 possible third rows in 166 classes, and none
  extends to a fourth.
- **Search 2** generated the same 416,400 rows in a different way, then tested all 27,890,576,000 sign-compatible pairs
  with no symmetry reduction. None is compatible.
- **Fact 5** was checked on an explicit copy of the Hoffman–Singleton graph, which is enough because that graph is unique
  (Hoffman and Singleton, 1960). Lean does not use this check, see below.
- **Lean** does not trust either search. It checks certificates for the four-row lemma in its own kernel.

## How the Lean proof differs

- Facts 1 and 2 are proved from scratch rather than taken from the literature.
- Lean never says that a 50-point fixed graph *is* the Hoffman–Singleton graph. It proves that the graph has 50 points and
  degree 7 and is itself a Moore graph, and that is all it needs.
- Fact 5 is replaced by counting. For a line R whose graph X(R) has two orbits of 25, a trace argument shows that the
  numbers of points of X(R) moved to a neighbour, added over all 125 elements of P, make 500. This is the same total as
  20 elements moving 25 points each. The orbit sizes come from counting points by stabiliser.
- In case C it uses only that there are at least 4 further lines in the plane K.
- In case D it counts points with equal signs instead of using vectors of length 10.

What a person still has to check is that the Lean statement says what it should, and that nobody proved it earlier.

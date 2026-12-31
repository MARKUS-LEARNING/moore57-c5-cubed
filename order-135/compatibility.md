# Compatibility of two degree-six orbits

Let b count the neighbours of each vertex in one orbit that belong to the other.
The orbits have equal size, so the same count works in reverse.

**In a Moore graph, b ≤ 5. If b = 5 the two rows must be complementary
on every other regular orbit.** The local girth test alone permits b = 6.

## Getting the two rows

Write F for the ten fixed vertices of P. Each of the ten has 54 neighbours
outside F. No exterior vertex can see two points of F, since two points of
F are adjacent or already have a common neighbour in F. Thus four regular
orbits lie next to F and twenty lie farther away.

In a regular orbit next to F the ten possible parents reduce to one
pentagon by equivariance. An internal neighbour must have a different
parent nonadjacent to the original one, to avoid triangles and squares.
Only two parents qualify, and there can be at most one such neighbour
per parent. Thus every degree-six orbit is among the twenty farther away.

Let B record neighbour counts between the 24 regular orbits. It is symmetric
by equal sizes. For an orbit i farther away, its row sums to 57. The Moore
identity A² + A = 56I + J gives

$$
  (B^2)_{ij}+B_{ij}=56[ i=j ]+135
$$

because a walk from i cannot have an intermediate vertex in F. Thus two
degree-six rows have squared norms 185 and scalar product 135 − b.

## The integer constraint

Sum the two rows and omit columns i and j, which both have sum 6 + b.
For the remaining 22 integer entries x the moments are

$$
  \sum x=102-2b,\qquad \sum x^2=568-26b-2b^2.
$$

Every integer satisfies (x − 4)(x − 5) ≥ 0. Summing gives

$$
  0\le 90-8b-2b^2=2(5-b)(9+b).
$$

At b = 5 all 22 entries are four or five. Their sum is 92, forcing four
fives and eighteen fours.

Each vertex farther away has exactly one common neighbour with each
vertex in F. Therefore each of our two rows contributes ten edges per
vertex to the four orbits next to F. The four corresponding column sums
must all be five, consuming all four fives. The other eighteen sums are
four. Consequently the pairs with b = 5 form a matching among degree-six
orbits. Any two such pairs have a connecting block of the form

$$
  \begin{pmatrix}u&4-u\\4-u&u\end{pmatrix},\qquad 0\le u\le4.
$$


## What the checks establish

- `Moore57.OrbitDegree.pair_bound` in [Reduction.lean](../lean/Moore135/Reduction.lean)
  proves b ≤ 5 and the equality multiplicities from the stated row sums,
  norms and scalar product. The derivation of those inputs and the
  identification of the four columns above are hand arguments.
- Run `python3 order-135/compatibility.py` from the repository root.
  For each group the script constructs two labelled orbits of 135 vertices
  with internal degree six. For each b from zero through six it verifies
  the full 270-vertex graph at every vertex. Every radius-two ball has
  exactly 1 + (6+b)² vertices. At b = 6 the global equations require
  a sum of squares of 340, while the smallest possible value is 370.
  At b = 5 both values are 388.

These examples show local feasibility only. The argument excludes no
additional total N on its own. A full graph would have to satisfy these
constraints simultaneously on all pairs.

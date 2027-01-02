# Comparing two 343-intersections

Fix a 400-vertex independent set C in a hypothetical degree-57 Moore graph.
Call another independent set B of size 400 a *partner* of C if they share 343 vertices.

* **Lean theorem.** Two different partners of C share exactly **295** vertices.
  In particular three 400-sets cannot all pairwise meet in 343 vertices.
* **Paper argument with Lean-checked arithmetic.** The number of partners of C is
  **at most 318 or exactly 400**. In the latter case the incidence geometry is
  PG(3,7), so the repository's regular-spread obstruction applies if all spreads are regular.

Neither a 400-set nor a partner is known here to exist. The number 318 is an upper
bound in one case. There is no claim that it can be reached.

## Sources and scope

- Tyler B. Hughes, [Automorphisms and cocliques in degree-57 Moore graphs](https://mathdiscoveries.org/results/moore-graph-57),
  edition 8, unrefereed. His [SubgraphRigidity.lean](https://github.com/mathdiscoveries/moore-graph-57/blob/cd797d21a74ca6f774fb6c13e32e5014046cc7a6/MooreGraph57/SubgraphRigidity.lean)
  gives the single-pair boundary and its geometry in
  `coclique_400_inter_le_343`, `coclique_343_projective_plane_axioms` and
  `coclique_343_equitable_quotient`. We reprove the required neighbour counts
  using this repository's [spectral lemmas](../lean/Rules/Part.lean).
  No dependency on Hughes's Lean project is required.
- For the 400-point design and the projective construction see
  [Gordon Royle and Chris Godsil's discussion](https://symomega.wordpress.com/2009/09/11/i-want-more-moore-graphs/)
  and [the repository's projective-space notes](../projective-space/README.md).
- Comparing partners, counting missing planes and drawing the conditional consequence
  below are deductions in this contribution, developed with OpenAI Codex. No priority claim.
  The paper argument has not been independently reviewed.

## From partners to planes

Use C as points. Each vertex outside C gives a line consisting of its eight
neighbours in C (equality in the Hoffman bound). Two points have a unique common
neighbour, so this is a Steiner 2-(400,8,1) design with 2850 lines, 57 per point.

For a partner B, write P = C ∖ B and Y = B ∖ C. Hughes's single-pair
description makes P a plane with 57 points and 57 lines Y. Each point of P is on
eight of those lines. Each other line meets P once. Each point outside P
lies on no line contained in P.

Conversely, any 57-point subset closed under taking the whole line through
two of its points gives a partner. It has 56/7 = 8 internal lines per point,
hence 57 internal lines. Each point has 49 more lines meeting the subset
only there, accounting for all 57 × 49 = 2793 remaining lines. Every two
internal lines meet since the eight points of any one line account for
8 × 7 = 56 other internal lines. Their corresponding graph vertices cannot
be adjacent, as that would create a triangle. Replacing the plane's points
in C by the internal line vertices thus gives an independent 400-set.
This establishes a bijection with **all** such planes.

## Two partners

Write Q and Z for the points and lines from a different partner D. Choose a
point of P outside Q. Its eight lines in P each meet Q exactly once and
account for every point in P ∩ Q. Thus the intersection has size eight.
It is closed, hence one line. So Y and Z share one vertex, and

    |B ∩ D| = 400 − 57 − 57 + 8 + 1 = 295.

[Moore57.two_swaps](../lean/Rules/Swaps.lean) proves all three intersection
sizes directly from the graph assumptions. It uses the incidence count
8|P ∩ Q| = 57 + 7|Y ∩ Z| and a bound of eight on the left-hand intersection.

## Counting missing planes (paper proof)

Let m count all planes. At most eight contain any line L since their
49-point parts outside L are disjoint. In fact **seven force eight**.
If seven contain L, take L and the 49 points outside their union.
A line through two of these 49 points cannot miss L. Otherwise it would
also have seven distinct intersections with the seven planes, requiring
nine points. A line meeting L and containing a residual point meets each
old plane only on L. Thus the new 57 points are closed and give another plane.

Write b(L) for eight minus the number of planes on L. It is zero or at least
two. At any point x, each plane through x contains eight lines through x.
The 57 lines on x each occur at most eight times, so at most 57 planes
pass through x. Put d(x) = 57 minus that number. Similarly m ≤ 400 by
counting plane-point incidences. Put D = 400 − m.

**Local count.** At fixed x write d = d(x), summing over lines through x.
Counting incidences and ordered pairs of distinct planes through x gives

    Σ (8 − b) = 8(57 − d)
    Σ (8 − b)(7 − b) = (57 − d)(56 − d).

Each pair shares exactly one line through x. Expanding gives
Σ b = 8d and Σ b(b − 2) = d(d − 9). Thus positive d is at least nine.
On each plane through x, its eight lines through x have deficits summing
to d, since the other 56 − d planes through x each use one of them.
If d is odd every such plane needs an odd-deficit line. Writing nᵢ for
the number of lines through x of deficit i, we obtain

    57 − d ≤ 5n₃ + 3n₅ + n₇    (d odd).

For d = 9 all deficits are even, a contradiction. For d = 10 the moment
sum would be 10, impossible with positive summands 3, 8, 15, 24, 35, 48.
For d = 11 it would be 22, but each odd line contributes at most 5/3
times its moment summand to the odd bound, too little to cover 46 planes.
Thus every positive d is at least 12.

**Global count.** If a line has b = 2, all eight points on it have
positive deficit. Every plane meets the line once or contains it, giving

    96 ≤ Σ_{x on L} d(x) = 8 × 57 − m − 7 × 6 = D + 14.

Thus D ≥ 82. Otherwise every nonzero b is at least three.
Counting all plane-line incidences and ordered pairs of planes gives
Σ (8 − b) = 57m and Σ (8 − b)(7 − b) = m(m − 1) over 2850 lines.
Hence Σ b = 57D and Σ b(b − 1) = D(D − 1). The latter is at least
2 × 57D, so D = 0 or D ≥ 115. Together these give the claimed gap.

The Lean lemmas `point_deficit_gap` and `plane_count_gap` verify only the
numerical implications from their displayed hypotheses. The counting,
completion and geometry steps in this section are on paper.

## The case of 400 partners

All lines then lie in eight planes. Those planes cover all 400 points,
so any noncollinear triple determines a plane. Each such plane is a
projective plane. By the Veblen–Young characterization (see
[Godsil, Finite Geometry, §2.2](https://www.math.uwaterloo.ca/~cgodsil/pdfs/fgeom.pdf)),
this is projective space. Its line size and point count give PG(3,7).

Each line vertex has 49 line neighbours. They and the original line are
pairwise disjoint as point sets by the triangle and four-cycle restrictions,
and 50 × 8 = 400, so they give a spread. By the
[regular-spread result](../projective-space/README.md), at least one of
these spreads must be nonregular. That result also has a paper step.
This leaves the mixed and all-nonregular cases open.

## Reproduce

Run `lake build Rules` in `lean/`. Import `Rules.Swaps` and run
`#print axioms Moore57.two_swaps` for the graph theorem.

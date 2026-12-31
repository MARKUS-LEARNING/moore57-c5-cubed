# Order 135: no commutative group of 135 symmetries

**Theorem.** A Moore graph of degree 57 and diameter 2 has no commutative group of 135 symmetries.

Lean has checked this: see [`lean/Moore135/`](../lean/Moore135). It appears to be new. No expert has reviewed the
statement or the claim of novelty. Whether the graph exists is still open.

There are five groups of order 135, each of the form C5×P with P of order 27. Two are **not** settled.

| Group | Commutative | Status |
|---|---|---|
| C135 | Yes | Impossible, checked in Lean |
| C45×C3 | Yes | Impossible, checked in Lean |
| C15×C3×C3 | Yes | Impossible, checked in Lean |
| C5×((C3×C3)⋊C3) | No | **Open** |
| C5×(C9⋊C3) | No | **Open** |

## The idea

Count one number in two ways. One way shows that it is a multiple of 3. The other shows that it is 8 plus a multiple of 3.

## The proof, for a human reader

Let G be a commutative group of order 135 = 5 × 27 acting on the graph. The *order* of a symmetry is the number of times
it must be repeated to get back to the start.

1. **What stays fixed.** A symmetry of order 3 fixes exactly 10 points, which form a Petersen graph F. A symmetry of order
   5 fixes nothing. It follows that all 27 symmetries whose order is a power of 3 fix every point of F.
2. **The rest splits evenly.** Only the identity fixes a point outside F. So the other 3240 points split into 24 *orbits*
   (sets of points that G moves among themselves) of 135 points each.
3. **The number to count.** For a symmetry g, let n(g) be the number of these orbits in which g moves points to their
   neighbours. Let N be the sum of n(g) over all g in G.
4. **Order 3.** Here n(g) = 0. If g moved v to a neighbour, then v, gv and ggv would form a triangle.
5. **Order 5.** Here n(g) = 2. The number of points moved to a neighbour is 5 + 135n(g), where the 5 comes from F. The
   eigenvalues of the graph (57, 7 and −8) force this number to leave remainder 50 when divided by 75, and it is at most
   500. Only 5 + 270 = 275 fits. There are 4 such symmetries, so they add 8 to N.
6. **Order 15.** The same test gives n(g) = 0.
7. **Orders 9, 27, 45 and 135.** Here n(g) = n(g³¹), because 31 shares no factor with 135 and the counts depend only on
   the subgroup that g generates. Repeatedly raising to the power 31 sorts these symmetries into sets of 3 or 9. So
   together they add a multiple of 3 to N.
8. **First count.** By steps 4 to 7, N is 8 plus a multiple of 3.
9. **Second count.** Apply the eigenvalue condition to the whole group. It says that N leaves remainder 3 when divided by
   15. So N is a multiple of 3, which contradicts step 8.

The argument uses commutativity. In the two other groups, symmetries of order 15 come in families of a different size, and
the multiple of 3 is lost.

## A local bound for both noncommutative groups

The internal degree of a regular orbit is at most six. This excludes the
case in `heis20b.py`. Both groups remain open.

Run `sh order-135/check-local.sh` from the repository root with Lean 4.37.1.
The three standalone files use Std. They are separate from the commutative theorem.

| File | Checked scope |
|---|---|
| [FixedCycles.lean](../lean/Moore135/FixedCycles.lean) | Pointwise fixation on two five-cycles, exclusion of exterior fixed points given the fixed-set data, and the mixed-order step |
| [OrbitDegree.lean](../lean/Moore135/OrbitDegree.lean) | Degree bound and parity for a labelled regular orbit, using two compiler-backed searches |
| [Reduction.lean](../lean/Moore135/Reduction.lean) | Partition into 24 orbits given compatible regular charts, possible totals given spectral inputs, and the two-row bound given quotient moments |

These are conditional results. Deriving the prime-order data, constructing
the labelled action from the abstract subgroup, and deriving the spectral
and quotient inputs from the Moore graph remain hand arguments. The
fixed-point lemmas are separate from the chart-based reduction.

### Why the orbit decomposition still holds

Write G = C5 × P. Take z of order 3 in the centre of P and x generating C5.
Use the prime-order fixed point facts proved below. The ten vertices fixed
by z form a connected cubic graph F preserved by G. If x fixes one vertex
of F it fixes its three neighbours and hence all of F. Then z acting on
Fix(x) gives |Fix(x)| ≡ 10 mod 3, impossible for 0, 5 or 50. Thus x fixes
nothing on F, and |Fix(x)| ≡ 0 mod 3 forces it to act freely everywhere.

P preserves each of the two x-cycles on F because its order is odd.
On each cycle it commutes with x, so acts by rotations, necessarily
trivially. Every element of order 3 therefore fixes exactly F. A nontrivial
stabilizer outside F would contain an element of prime order. This gives
24 regular orbits even when P is noncommutative.

To check the fixed point facts, let f count the vertices fixed by an
automorphism of prime order p = 3 or 5. For p = 3 no vertex moves to a
neighbour. The projection onto the 7-eigenspace is (A + 8I − J/50)/15,
so the trace there is (8f − 65)/15. It is an integer congruent to 1729
mod 3 since the nonreal eigenvalues occur in conjugate pairs and the
space has dimension 1729. Hence f ≡ 10 mod 45, ruling out isolated
fixed vertices (a nonadjacent fixed pair has a unique, fixed common
neighbour). Fixed degrees are 57 mod p, so the minimum degree for a
nonempty fixed graph is at least 3 or 2 respectively.

For its adjacency matrix D and diagonal degree matrix K we have
D² + D = J + K − I. Commuting both sides with D shows that the degrees
of **nonadjacent** vertices agree. To see regularity directly, for any
edge uv choose a neighbour w of u other than v and a neighbour t of v
other than u. Then w and t are nonadjacent by girth, as are w and v,
and t and u. Thus the degrees at u and v agree too. Consequently
f = 1 + d² for common degree d. An outside vertex has at most one
fixed neighbour, giving (1 + d²)(58 − d) ≤ 3250. For 2 ≤ d < 57
this leaves d ≤ 8 (the difference factors as (57 − d)(d² − d − 56)).
The congruences give d = 3 for p = 3 and d = 2 or 7 for p = 5.

### Why internal degree eight is impossible

Identify one regular orbit with G by choosing a base vertex. Its internal
edges are g to gs for an inverse-closed set S of nonidentity elements.
At the identity the endpoints of walks of lengths zero, one and two,
omitting immediate reversals, must all be distinct by girth. Equivalently
the union of S and SS has size 1 + |S|² for nonempty S.

Run `python3 order-135/orbit_degree.py` from the repository root.
The search adds inverse pairs in increasing index order and drops a
branch as soon as a collision occurs. Adding edges preserves a triangle
or square. Every set of size at least eight contains four inverse pairs
since the group has odd order. These are counts before taking isomorphisms.

| P | Degree 0 | 2 | 4 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| Heis | 1 | 54 | 864 | 3024 | 0 |
| C9⋊C3 | 1 | 63 | 1215 | 4644 | 0 |

For completeness, take any generator x of the central C5. Its two cycles
on F are pentagons joined by a matching (cross-degree three would
force a square). Their steps differ up to sign, again to avoid a square.
Thus x moves five vertices of F to neighbours. By centrality the total
number moved to neighbours is h = 5 + 135n. These vertices induce disjoint
pentagons, since an edge between two such cycles and its x-translate
would give a square. Applying the lower eigenvalue bound −8 to their
indicator after subtracting its mean gives 2h ≥ 65h²/3250 − 8h,
so h ≤ 500. The trace (h − 65)/15 = 9n − 4 on the rational 7-eigenspace
is 1729 mod 5 (the four primitive fifth roots have equal multiplicity).
Hence n = 2 for each generator.

Their eight incidences occupy four different orbits of degree two.
Indeed, two distinct commuting inverse pairs give a square through
1, a, ab, b. Thus the total internal degree N is at most 8 + 20 × 6 = 128.
This removes all 49 patterns with N = 138 and all 10 with N = 168 from
`m27.py`. The surviving counts for N = 18, 48, 78, 108 are 2, 25, 70, 88.
For clarity, the trace of the 26-orbit quotient is 4 + N. Its eigenvalues
are 57 once, 7 with multiplicity r and −8 with multiplicity 25 − r, since
the orbit-constant functions form an invariant subspace. Thus N + 147 = 15r.
Together with parity and the cap, this gives exactly the four candidate totals.
In the Lean definition `Spectral`, the congruence uses 9n + 1 in place of
9n − 4 to keep arithmetic in the natural numbers.

## Two degree-six orbits

[The compatibility argument](compatibility.md) gives at most five neighbours
per vertex across the pair. At equality the two rows sum to five on the
four regular orbits next to F and four on the remaining eighteen. The
local triangle and square constraints alone permit six cross neighbours.
This restricts quotient rows without further reducing the 185 aggregate patterns.

## Programs

The Lean proof does not use these. They are working notes.

| File | What it does |
|---|---|
| `count.py` | Counts the possibilities for all five groups in a separate way. It finds none for the three commutative groups, and some for the other two |
| `heis20b.py` | Tests one pattern for C5×((C3×C3)⋊C3). Some quotient tables survive, but the degree bound above excludes their lifts |
| `compatibility.py` | Verifies two-orbit examples and compares their counts with the quotient constraint |
| `orbit_degree.py` | Independently counts all admissible sets through degree eight |
| `m27.py` | Lists counting patterns for C5×(C9⋊C3). 185 of the original 244 pass the degree bound |

`count.py`, `m27.py`, `compatibility.py` and `orbit_degree.py` need only Python 3. `heis20b.py` also needs SymPy.

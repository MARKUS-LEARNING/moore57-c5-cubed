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

## Programs

The Lean proof does not use these. They are working notes.

| File | What it does |
|---|---|
| `count.py` | Counts the possibilities for all five groups in a separate way. It finds none for the three commutative groups, and some for the other two |
| `heis20b.py` | Tests one pattern for C5×((C3×C3)⋊C3). Some tables survive, so the pattern is not excluded |
| `m27.py` | Lists counting patterns for C5×(C9⋊C3). 244 are left |

`count.py` and `m27.py` need only Python 3. `heis20b.py` also needs SymPy.

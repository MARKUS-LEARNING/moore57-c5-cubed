# Three rules with no symmetry assumed

Every Moore graph of degree 57, if one exists, obeys all three rules. All three are proved in Lean. **They do not settle whether the graph exists,
and they exclude no group of symmetries.**

## The rules

**The join rule.** The Hoffman–Singleton graph is the Moore graph of degree 7, with 50 points. Suppose the degree 57 graph contains two
copies of it with no point in common. Then the number of joins between the two copies is **0 or at least 4**. It is never 1, 2 or 3.

Whether the degree 57 graph must contain such a copy at all is not known.

**The 9-branch rule.** Pick a point, and call the 56 further points behind one of its neighbours a *branch*. Take any 9 of the 57 branches, with
the joins between them. This piece of 504 points is **connected**, and it **cannot be coloured with two colours** so that joined
points always differ.

**The 8-branch rule.** Take any 8 branches. Every component has **56t points for an integer t ≥ 2**.
It meets each selected branch in 7t points. Every point in each of the other 49 branches has exactly t neighbours in the component.
The [Lean theorem](../lean/Rules/Eight.lean) `Moore57.eight_branches` applies to any nonempty union of components.

Thus there are at most four components. If disconnected, the only splits left by this count, in units of 56, are
2+6, 3+5, 4+4, 2+2+4, 2+3+3 and 2+2+2+2. Whether any can occur remains open.

The first two statements in Lean, from [`lean/Rules/Main.lean`](../lean/Rules/Main.lean), using only Mathlib's own definitions:

```lean
theorem Moore57.joins_zero_or_at_least_four (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (F K : Finset V)
    (hF : F.card = 50) (hK : K.card = 50) (hd : Disjoint F K)
    (rF : ∀ u ∈ F, (F.filter (G.Adj u)).card = 7) (rK : ∀ u ∈ K, (K.filter (G.Adj u)).card = 7) :
    ∑ u ∈ F, (K.filter (G.Adj u)).card = 0 ∨ 4 ≤ ∑ u ∈ F, (K.filter (G.Adj u)).card

theorem Moore57.nine_branches (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (r : V) (N : Finset V)
    (hN : ∀ b ∈ N, G.Adj r b) (h9 : N.card = 9) :
    (G.induce {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u}).Connected ∧
      ¬ (G.induce {u | u ≠ r ∧ ∃ b ∈ N, G.Adj b u}).Colorable 2
```

The join rule is stated for any 50 points in which each has 7 neighbours among the others. Inside this graph, such a set is a Hoffman–Singleton graph.

## The proofs, for a human reader

Put a number on every point. The graph *stretches* the numbers by a factor λ if, at every point, the numbers of its neighbours add up to λ times
its own number. If the numbers add up to 0, the only possible factors are 7 and −8. More generally, write *q* for the sum of x(u)·x(v) over ordered joined pairs
and *n* for the sum of the squares. If the numbers add up to 0, then −8*n* ≤ *q* ≤ 7*n*, and if *q* = −8*n* then the graph stretches them by exactly −8.

**The join rule.**
1. Put +1 on the first copy, −1 on the second and 0 elsewhere. At each point, let *y* be the sum over its neighbours minus 7 times its own number.
2. A point outside a copy has at most one neighbour in it. (The 50 points of a copy already contain the common neighbour of any two of them that are not joined.) So *y* is always 1, 0 or −1.
3. The graph stretches *y* by −8. So a point with *y* = −1 has at least 8 neighbours with *y* = 1.
4. There are equally many points with *y* = 1 and with *y* = −1, say *m* of each. Adding up the squares gives *m* = 15*e*, where *e* is the number of joins between the copies.
5. Two points have at most one common neighbour. Counting pairs among the *m* points with *y* = 1 gives 8·7·*m* ≤ *m*(*m* − 1). So *m* = 0 or *m* ≥ 57.
6. 15*e* ≥ 57 means *e* ≥ 4. ∎

**The 9-branch rule.** Inside 9 branches every point has exactly 8 neighbours, one in each of the other 8 branches.
- *Connected.* If the piece fell into two parts P and Q with no join between them, put |Q| on P and −|P| on Q. The sum is 0 and *q* = 8*n*, more than 7*n*. Impossible.
- *Not two-colourable.* Otherwise put +1 on one colour and −1 on the other. Each colour has the same number of points, so the sum is 0, and *q* = −8*n*. So the graph
  stretches these numbers by −8 everywhere. Take a point of a tenth branch. Its own number is 0, so the numbers of its neighbours add up to 0. But it has
  one neighbour in each of the 9 branches, and nine numbers +1 or −1 add up to an odd number. ∎

**The 8-branch rule.** Write U for the 448 points and P for a nonempty union of components.
As in the connectivity proof, put |U \ P| on P, −|P| on the rest of U and 0 elsewhere.
Now *q* = 7*n*. Equality forces the graph to stretch these weights by 7, since the sum of squares
of the neighbour sums minus 7 times the weights (squaring each difference) is zero.
Thus every point outside U sends the fraction |P|/448 of its joins into U to P.
A point in an unselected branch has 8 such joins, so |P| = 56t for an integer t.
Each of the eight selected neighbours of the root has 56 such joins, giving 7t points per branch.

Suppose t = 1. Let A be the adjacency matrix on P, J the all-ones matrix and K the matrix recording
membership in the same branch, including the diagonal. Then

$$A^2 + A = 7I + J - K.$$

Indeed, each point has degree 7. Two points in the same branch have their unique common neighbour
at the parent outside U. For different branches, a nonadjacent pair must have its common neighbour in P.
It cannot lie in U outside P by the cut, cannot be a common parent, and a point in an unselected branch
has only one neighbour in P. Adjacent pairs have no common neighbour.

Work modulo 29. Set T = A + 15I, so T² = J − K since 30 ≡ 1 and 225 ≡ −7.
Regularity gives TJ = JT, hence TK = KT. Each branch has seven points in P, so
(J − K)K = 7(J − K). Consequently D = T(7I − K) satisfies D² = 0 and has trace zero.
But AK has zero diagonal because no two points of a branch are joined. Each diagonal entry of D
is 15·6, giving trace 56·90 ≡ 23 modulo 29, a contradiction. ∎

## What is proved, and what it rests on

All three theorems use only Lean's three standard axioms, with no `sorry` and no `native_decide`. They assume no result from a paper. To check only them, run
`lake build Rules` in [`lean/`](../lean).

## Earlier work

**The earlier search covered the join and 9-branch rules only.** It found neither rule. That is not a claim that they are new: the search was short, the proofs use standard tools, and
some sources come close.

- **T. B. Hughes, [moore-graph-57](https://github.com/mathdiscoveries/moore-graph-57), December 2026, with a Lean proof: the closest to the 9-branch rule.** It proves that a
  two-colourable part of the graph has at most 8 neighbours per point on average, by the same +1 and −1 weights. That already shows that 10 or more branches cannot be
  two-coloured. With 9 branches the average is exactly 8, so that bound allows it, and the tenth-branch step above is needed. It was searched, not read in full.
- M. Mačaj and J. Širáň, *Search for properties of the missing Moore graph*, 2010. Lemma 10: a set S of points has an average of between
  −8 + |S|/50 and 7 + |S|/65 neighbours inside S. Applied directly to these sets, it gives neither rule. Their conclusion also mentions
  15 copies of the Hoffman–Singleton graph with no joins between them, as something that can appear.
- C. Dalfó, [*A survey on the missing Moore graph*](https://upcommons.upc.edu/server/api/core/bitstreams/d914c5d2-c2e2-430b-aa8a-8cd8b484deff/content), Proposition 4.2: at most 15 copies can have no joins between them.
  No statement was found there about copies with a few joins.
- Limits on the eigenvalues of part of a graph (interlacing), and on how few points can carry nonzero numbers that a graph stretches
  ([survey](https://arxiv.org/abs/2102.11142)), are well known.
- **Not read:** *Sylvester graph and Moore graphs*, which could not be opened, and the repository `LING71671/moore57`.

Made with heavy use of AI: Claude, by Anthropic, contributed the join and 9-branch rules. OpenAI Codex contributed the 8-branch rule. No expert has reviewed it.

# Conditions on a degree 57 Moore graph

Computer-checked results, mostly proofs in Lean 4, about a Moore graph of degree 57 and diameter 2. Two results exclude groups of symmetries:

1. It has no group of symmetries isomorphic to **C5×C5×C5** (order 125).
2. It has no **commutative group of order 135**. That covers C135, C45×C3 and C15×C3×C3. The two non-commutative groups of
   order 135 are still open.

A third result narrows a case without closing it, and its proof also trusts Lean's compiler:

3. If the group **C25⋊C5** (order 125) acts on the graph, no element except the identity fixes a point. The group itself is
   **not** excluded.

A fourth result assumes no symmetry at all, and **only part of it is proved in Lean**:

4. Around any point, the matchings between the 57 branches generate a group of permutations of 56 points. That group is
   **A56 or S56**: all even permutations, or all permutations.
   - Lean proves, with nothing assumed, that the group is primitive.
   - Lean narrows it to A56, S56 and two groups built from PSL(3,4), *assuming the published list of primitive groups of degree 56*.
   - A computer search, *not in Lean*, removes those two groups.

A fifth result also assumes no symmetry, and is proved in Lean. It gives [two rules](structure-rules/README.md) that every such graph obeys:

5. Two copies of the Hoffman–Singleton graph inside it, with no point in common, have **0 joins between them or at least 4**. And
   **any 9 of the 57 branches** around a point form a connected piece that cannot be coloured with two colours.

A sixth result rules out one way to build the graph, and **only part of it is proved in Lean**:

6. The graph cannot be built from the points and lines of **PG(3,7)**, projective geometry of dimension 3 over 7 elements, by giving every line a
   **regular spread** ([statement and proof](projective-space/README.md)).
   - On paper, with textbook geometry: such a graph would give a set of planes in a 6-dimensional space that obeys certain rules.
   - Lean proves that no such set of planes exists.

There are also [explicit partial graphs](partial-graphs/README.md) with 21 and 22 of the 57 branches. The largest we found in print has 20.
None of ours can be extended, so they are not evidence for or against the full graph. They are checked by programs, not in Lean.

**This does not settle whether the graph exists.** That question, open since Hoffman and Singleton (1960), stays open.

## Status

| Question | Answer |
|---|---|
| Are the proofs checked? | Results 1 to 3: yes, Lean accepts all three, with no `sorry`. Result 4: only in part. Its last step is a computer search, run by two programs that agree (see [no-symmetry](no-symmetry/README.md#what-each-part-rests-on)). Result 5: yes, by Lean. Result 6: only in part. Lean checks the algebra, and the step from the graph to that algebra is on paper (see [projective-space](projective-space/README.md#what-lean-checks-and-what-is-on-paper)). |
| What do they trust? | Results 1 and 2: only Lean's three standard axioms, no `native_decide`. Result 3 also trusts Lean's compiler, because it uses `native_decide` to run one computer search (see [order-125](order-125/README.md#what-it-relies-on)). Result 4: the Lean part uses only the three standard axioms; the last step trusts the search programs and a short hand argument. Result 5: only the three standard axioms. Result 6: the Lean part uses only the three standard axioms; the first step is a hand argument. |
| Do they assume results from papers? | Results 1 to 3: no. What is not in Mathlib is proved here. Result 4: yes, one, the published list of primitive groups of degree 56. Its first part, that the group is primitive, assumes nothing. Result 5: no. Result 6: its step on paper uses textbook facts about PG(3,7). |
| Are they new? | They appear to be. Searches of arXiv, Zenodo and GitHub on 29 December 2026 (C5×C5×C5) and 30 December 2026 (order 135) found no earlier exclusion of these groups. For C25⋊C5, no earlier statement of result 3 was found on 30 December 2026, but parts of its proof are not new (see [order-125](order-125/README.md#earlier-work)). For result 4, no earlier statement in full was found on 30 December 2026, but Hughes had already proved part of "primitive" (see [no-symmetry](no-symmetry/README.md#earlier-work)). Result 5 was not found in the literature we checked, which is not a claim that it is new (see [structure-rules](structure-rules/README.md#earlier-work)). The same holds for result 6, whose construction plan is due to others (see [projective-space](projective-space/README.md#earlier-work)). The searches could have missed one, and one repository could not be read (see [Related work](#related-work)). |
| Has an expert reviewed them? | No. Neither the statements nor the claims of novelty have been reviewed. |
| How were they made? | With heavy use of AI (artificial intelligence): Claude, made by Anthropic, did the searches, the proofs and the Lean code. |

## The problem

A graph is a set of points, some pairs of which are joined. Suppose every point is joined to exactly 57 others, and any
two points that are not joined have a common neighbour. Counting out from one point gives at most
1 + 57 + 57·56 = 3250 points. A graph that reaches this limit is a *Moore graph* of degree 57 and diameter 2.

Hoffman and Singleton showed that a Moore graph of diameter 2 must have degree 2, 3, 7 or 57. The first three exist:
the pentagon, the Petersen graph and the Hoffman–Singleton graph. Nobody knows about 57.

One way in is to ask which symmetries such a graph could have. This repository rules out four
candidate groups, and narrows a fifth. The fourth and fifth results go another way: they do not assume any symmetry. The sixth
tests one way to build the graph.

## The theorems

### C5×C5×C5

From [`lean/Moore/Main.lean`](lean/Moore/Main.lean), using only Mathlib's own definitions:

```lean
theorem Moore57.no_C5_cubed_subgroup {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (H : Subgroup (G ≃g G)) :
    IsEmpty (H ≃* Multiplicative (ZMod 5 × ZMod 5 × ZMod 5))
```

In words: if `G` has 3250 points, every point has 57 neighbours, and unjoined points always have a common neighbour,
then no subgroup of the symmetries of `G` is isomorphic to C5×C5×C5.

[PROOF.md](PROOF.md) gives the argument for a human reader.

### Commutative groups of order 135

From [`lean/Moore135/Main.lean`](lean/Moore135/Main.lean):

```lean
theorem Moore57.no_comm_135_subgroup {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (H : Subgroup (G ≃g G))
    (hH : Nat.card H = 135) (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : False
```

In words: for the same kind of graph `G`, no subgroup of its symmetries has 135 elements that all commute with each other.

[order-135/README.md](order-135/README.md) gives the argument, which is short, and says what is still open at this order.

### C25⋊C5: only without fixed points

From [`lean/Moore125/Main.lean`](lean/Moore125/Main.lean):

```lean
theorem Moore57.C25C5_free {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3250) (hreg : G.IsRegularOfDegree 57)
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c, G.Adj u c ∧ G.Adj v c) (a b : G ≃g G)
    (a25 : a^25 = 1) (a5 : a^5 ≠ 1) (b5 : b^5 = 1) (rel : b*a*b⁻¹ = a^6) :
    ∀ g ∈ Subgroup.closure {a, b}, g ≠ 1 → ∀ v, g v ≠ v
```

In words: for the same kind of graph `G`, let `a` and `b` be symmetries that generate a copy of C25⋊C5. Then every element of
that group except the identity moves every point.

This is a narrowing result: whether C25⋊C5 can act in that way stays open. [order-125/README.md](order-125/README.md) gives the
argument and says exactly what the proof trusts.

### No symmetry assumed: the matchings generate A56 or S56

From [`lean/Holonomy/Main.lean`](lean/Holonomy/Main.lean):

```lean
theorem loopGroup_primitive (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p) :
    IsPreprimitive (loopGroup p) (Fin 56)

theorem loopGroup_groups (list : PrimitiveGroupsOfDegree56) (h : IsMoore57 G) (b : Branches G v0 a l) (hp : IsMatching G l p) :
    alternatingGroup (Fin 56) ≤ loopGroup p ∨ SameUpToNames (loopGroup p) (small 3) ∨ SameUpToNames (loopGroup p) (small 4)
```

In words: label the 57 branches around a point `v0` and the matchings `p` between them. The first theorem says that the group they
generate preserves no way of cutting the 56 points into equal blocks. The second assumes the published list of primitive groups, and says that the group contains
all even permutations or is PSL(3,4).2_2 or PSL(3,4).2^2. The search that removes those last two is not in Lean.

This is a condition the graph must meet, not a contradiction. [no-symmetry/README.md](no-symmetry/README.md) gives the argument, the search, and what
each part rests on.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), the Lean version manager.

```
cd lean
lake exe cache get
lake build
```

The build takes about 20 minutes on 4 cores once Mathlib is downloaded. Most of that is the search for C25⋊C5. To check only the
first two results, which takes a few minutes, run `lake build Moore Moore135` instead. For the Lean part of the fourth, run `lake build Holonomy` (about 2 minutes). For the fifth, run `lake build Rules`. For the Lean part of the sixth, run `lake build RegularSpread`.

The output lists the axioms each final theorem uses. For the first two results, the Lean part of the fourth, the fifth and the Lean part of the sixth they are `propext`, `Classical.choice` and
`Quot.sound`. For C25⋊C5 there are 64 more, one for each `native_decide`.

## What is here

| Folder | Content |
|---|---|
| [`lean/`](lean) | The Lean project: Lean 4.37.1, Mathlib v4.37.1 |
| [`order-135/`](order-135) | The order 135 proof for a human reader, and the programs behind it |
| [`order-125/`](order-125) | The C25⋊C5 proof for a human reader, and separate programs that check its search |
| [`no-symmetry/`](no-symmetry) | The result that assumes no symmetry: the argument, the two search programs and their logs |
| [`structure-rules/`](structure-rules) | The two rules with no symmetry assumed: statements, proofs for a human reader, and earlier work |
| [`projective-space/`](projective-space) | The result on regular spreads of PG(3,7): statement, proof for a human reader, and what Lean checks |
| [`partial-graphs/`](partial-graphs) | Partial graphs with 21 and 22 branches, and the programs that find and check them |
| [`search/`](search) | The original computer searches for C5×C5×C5, and the generator of the certificates that Lean checks |
| [`order-275/`](order-275) | Side work on a group of order 275. **Not a new result**, see below |

## Related work

- A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM Journal of Research and Development, 1960.
- M. Mačaj and J. Širáň, *Search for properties of the missing Moore graph*, Linear Algebra and its Applications, 2010.
  They show that the graph has at most 375 symmetries. The theorems here do not change that bound.
- Yawara Ishida, [arXiv:2606.29183](https://arxiv.org/abs/2606.29183): the graph has no symmetry of order 2. Ishida also
  keeps a [list of groups that are still possible](https://yawara.github.io/moore57/automorphisms.html). On 29 December
  2026 it listed C5×C5×C5, `SmallGroup(125,5)`, as open, and on 30 December 2026 all five groups of order 135
  and C25⋊C5, `SmallGroup(125,4)`. It rules out the two groups of order 375 that contain
  C5×C5×C5, `SmallGroup(375,6)` and `SmallGroup(375,7)`.
- Josh Roberts, [quotient classification](https://github.com/jrobert1430-cyber/moore57-automorphism-quotient-classification),
  7 December 2026: the closest work found. It excludes C5×C5×C5 when there is also a symmetry of order 3 (order 375).
  Acting alone, C125 and C25×C5 are also excluded there, but not C5×C5×C5.
  It also has the 1,582 order-375 orbit matrices that `order-275/orb.cpp` and `order-275/filt.py` lead to.
- Tyler B. Hughes, [Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree
  57](https://github.com/mathdiscoveries/moore-graph-57), December 2026, with a Lean proof. It shows that a symmetry of
  order 5 fixes 0, 5 or 50 points, which `lean/Moore/Fix.lean` also proves, and that no symmetry of order 3 commutes with
  a group of order 25. No statement about C5×C5×C5 or other groups of order 125 was found in it. It was searched, not read
  in full. It also proves part of result 4: see [no-symmetry](no-symmetry/README.md#earlier-work).
- Tomás Correia, Zenodo, 5 December 2026: [24866417](https://doi.org/10.5281/zenodo.24866417) and
  [24867715](https://doi.org/10.5281/zenodo.24867715). The first, and the source notes of the second, exclude two of the
  three cases for the order 275 group.
  The work in `order-275/` reached the same two exclusions separately and later, so the credit is Correia's.
  The third case is not settled here.
- P. Müller and G. P. Nagy, [arXiv:1005.1598](https://arxiv.org/abs/1005.1598): sets of permutations of which exactly one takes x to y. One step of result 4 is
  an argument of their kind.
- D. H. Smith and R. Montemanni, [*Potential Subgraphs of the Missing Moore Graph*](https://www.mdpi.com/2073-8994/16/12/1563), 2024: partial graphs with up to 20 branches.
  See [partial-graphs](partial-graphs/README.md).
- D. H. Smith and R. Montemanni, 2026: the matchings cannot come from a group of derangements. See [no-symmetry](no-symmetry/README.md#earlier-work).
- V3R1T4S [pull request 770](https://github.com/elder-plinius/V3R1T4S/pull/770), a submission dated 26 October 2026 and
  since closed. It claims to exclude C11×C5×C5 (order 275) and C7×C5×C5 (order 175), and gives restrictions on C55, C65
  and C35. C11×C5×C5 is not the order 275 group studied in `order-275/`, which is not commutative. Only part of the
  description was read, from screenshots that stop at its summary table. That part does not mention C5×C5×C5 or any
  group of order 125. Its claims were not checked here.
- **Not read:** the repository `LING71671/moore57` was not publicly accessible when checked on 29 December 2026, so its
  contents, and any overlap with this work, are unknown.

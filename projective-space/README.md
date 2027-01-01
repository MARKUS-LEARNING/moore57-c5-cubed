# Regular spreads on PG(3,7) give no Moore graph

One natural way to build a degree 57 Moore graph copies the way the degree 7 graph can be built. **The simplest version of that plan is impossible.**
This does not settle whether the graph exists.

## The plan, and the result

PG(3,q) is projective geometry of dimension 3 over the field with q elements. For q = 2 it has 15 points and 35 lines, and 15 + 35 = 50 is the
size of the Hoffman–Singleton graph. For q = 7 it has 400 points and 2850 lines, and 400 + 2850 = 3250 is the size of the missing graph.

The plan: the vertices are the points and lines of PG(3,7). Join each point to the lines through it. Join each line l to the other 49 lines of a
*spread* S(l), a set of 50 lines that covers every point exactly once. Points are not joined to each other.

A spread is *regular* if it comes from the field with q² elements. Every spread of PG(3,2) is regular, so regular spreads are the natural first choice.

**Result.** If every S(l) is a regular spread, the graph is not a Moore graph.

**What this leaves open.** Spreads that are not regular, and every degree 57 graph that does not have this shape. The shape needs 400 points with no
joins among them, arranged like PG(3,7). Nobody has shown that the graph must contain such a set.

## What Lean checks, and what is on paper

| Step | Checked by |
|---|---|
| 1. The graph gives the list of rules called `Rules`, about planes in a 6-dimensional space | **On paper only.** It uses textbook geometry (the Klein correspondence) |
| 2 to 4. No choice of planes obeys those rules | **Lean**, using only its three standard axioms, with no `sorry` and no `native_decide` |

So Lean does not prove a statement about graphs here, unlike the other Lean results in this repository. The final theorem, from
[`lean/RegularSpread/Klein.lean`](../lean/RegularSpread/Klein.lean):

```lean
theorem RegularSpread.no_regular_spread_assignment (L : (Fin 6 → F) → Submodule F (Fin 6 → F)) :
    ¬ Rules klein L
```

Here `F` is the field with 7 elements, `klein` is the form below, and `L` gives each line a plane, which stands for its regular spread. To check it, run
`lake build RegularSpread` in [`lean/`](../lean).

## The proof

### 1. From the graph to the algebra (on paper, not in Lean)
Vertices: the 400 points and 2850 lines of PG(3,7). A point is joined to its lines. Each line l is joined to the
other 49 lines of a spread S(l), which is a set of 50 disjoint lines covering all points. In a Moore graph joined
vertices have no common neighbour and other pairs have exactly one. So, for different lines l and m:
- S(l) and S(m) share no line if l and m meet (their common neighbour is the point where they meet);
- they share exactly l and m if l and m are joined;
- they share exactly one line otherwise.

Klein's dictionary (textbook): lines of PG(3,7) are the singular points (Q = 0) of the 6-dimensional space V
with Q = x0x1 + x2x3 + x4x5. Write B for its bilinear form. Two lines meet exactly when their points are orthogonal.
A regular spread is the set of singular points orthogonal to a plane L that has no singular point.
So S(P) is given by a plane L(P), and R is joined to P exactly when R is orthogonal to L(P).
The structure `Rules` in [`Main.lean`](../lean/RegularSpread/Main.lean) lists exactly these facts.

### 2. Every neighbour has a mate
Let T be joined to P, scaled so B(P,T) = 1. Let W be the 4-space orthogonal to P and T, and W0 the plane in W
orthogonal to L(P). The 49 neighbours of P are T_a = T + a + cP with a in W0.
Let N_a be the plane in W orthogonal to L(T_a).

Two neighbours of P share only P. This says the translates a + N_a are pairwise disjoint.

**Claim.** For T = T_0 there is another neighbour T' = T_a with N_a = N_0.

Two planes with N_a + N_b = W would have meeting translates, so any two planes share a line. Hence either
all planes lie in one 3-space H, or all contain one vector h.
- *All in H.* W0 meets H in some w, not 0. If N_w and N_0 differ, they span H, so w = n + n' and the translates
  meet. So N_w = N_0.
- *All contain h.* Pick y in W outside W0 + span(h), and d_a in N_a with d_a - y in W0. Let b(x,y) = B(x,y)B(h,h) - B(x,h)B(y,h), which is
  the form with the direction h removed. Let s(d) = b(d,d_0) and m(d) = b(d,d) b(d_0,d_0), and use the quintic
  Phi(d) = s (s^2 - 2m)(s^2 - 4m).
  Since N_a has no singular vector and -1 is not a square mod 7, m(d_a) is a nonzero square: 1, 2 or 4.
  So Phi(d_a) = 0 unless s^2 = m, which forces N_a = N_0. Also Phi(d_0) is not 0.
  For each t the map a -> a + t d_a is a bijection from W0 to W0 + ty, by disjointness. Phi has degree 5 < 6,
  so it sums to 0 along every line, hence over W0 + ty. Taking the sum over t of t Phi(a + t d_a) = -Phi(d_a)
  gives: the sum of Phi(d_a) over all a is 0. So the term at a = 0 cannot be the only nonzero one.

If N_a = N_0 then L(T') lies in span(P) + L(T). So L(T) = span(u, v) and L(T') = span(u, v + sP) with s not 0 and v orthogonal
to u: the two planes share the vector u.

### 3. At most four mates per direction
Fix T and u, and scale each P so that L(T'_i) = span(u, v + P_i). For i and j different, look at the 3-space M orthogonal
to u, v + P_i, v + P_j. A 3-space over F always has a singular point, so T'_i and T'_j do not meet. They are not joined,
since M would then hold a third singular point. So M has exactly one singular point X, and X must be
orthogonal to all of M. Then X is a combination of v + P_i and v + P_j, which gives
B(P_i,P_j) (B(P_i,P_j) + 2B(v,v)) = 0. Since P_i, P_j lie in the spread S(T), B(P_i,P_j) is not 0. So
**B(P_i,P_j) = -2 B(v,v) for every pair.**
Five such P_i, together with u and v, would be 7 independent vectors in a 6-dimensional space. So there are at most 4.

### 4. Count
T has 49 neighbours P. Each gives a mate and a direction u in the plane L(T), which has 8 directions.
49 > 8 x 4, so some direction is used 5 times. Contradiction.

The proof uses that 7 is odd and that −1 is not a square modulo 7. It says nothing at q = 2, where the plan works. Other values of q are not claimed.
Two computer searches, not included here, also found no solution for q = 7.

Files: [`Mate.lean`](../lean/RegularSpread/Mate.lean) and [`Main.lean`](../lean/RegularSpread/Main.lean) hold the argument, and `Klein.lean` the final statement.

## Earlier work

- Gordon Royle described [the PG(3,7) plan](https://symomega.wordpress.com/2009/09/11/i-want-more-moore-graphs/) in 2009. Chris Godsil's
  [problem list](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v2i1f1/pdf) notes that 400 vertices with no joins among them would
  form a design with the same numbers as PG(3,7). The plan is theirs, not ours.
- **The result itself was not found in the literature we checked.** The search was short, so this is not a claim that it is new.

Made with heavy use of AI: Claude, by Anthropic, found the proof and wrote the Lean code and this page. No expert has reviewed it.

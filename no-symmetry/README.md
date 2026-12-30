# A condition that assumes no symmetry: the matchings generate A56 or S56

**This does not settle whether the graph exists.** It is a condition that every Moore graph of degree 57 would have to meet, whether or
not it has any symmetry. No contradiction follows from it. No expert has reviewed it.

## The statement

Pick any point ∞ of the graph. Its 57 neighbours each carry a *branch*: their 56 other neighbours. Between two different branches the edges
form a perfect matching, so each point of one is joined to exactly one point of the other.

```
            ∞
        /   |   \
      a₁   a₂ ... a₅₇          57 neighbours
     /|\   /|\    /|\
     56    56      56          57 branches, joined in pairs by matchings
```

Identify every branch with branch 1 through its matching. The matching from branch i to branch j then becomes a permutation g_ij of 56 points:
the walk from branch 1 to i, to j, and back to 1. Let G be the group that all the g_ij generate. A different choice of branch 1 only renames G.

**Result.** For every point ∞, G is A56 (all even permutations) or S56 (all permutations).

## What each part rests on

| Part | Says | Rests on |
|---|---|---|
| 1 | G is *primitive*: it moves any point to any other, and preserves no way of cutting the 56 points into equal blocks (except the two trivial ways) | **Lean, nothing assumed** |
| 2 | G is A56, S56, PSL(3,4).2_2 or PSL(3,4).2^2 | **Lean, assuming one published result**: the list of primitive groups of degree 56 |
| 3 | G is not PSL(3,4).2_2 or PSL(3,4).2^2 | **A computer search and a short hand argument, not in Lean** |

- PSL is the projective special linear group; the names of the groups are those of the GAP library. GAP stands for Groups, Algorithms, Programming.
- The list used in part 2 is in GAP's library of primitive groups, and depends on the classification of finite simple groups. In Lean it is the
  explicit hypothesis `PrimitiveGroupsOfDegree56`, not a hidden axiom.
- Part 3 was run to the end by two separately written programs, which agree. Both were written by Claude, and both rely on the same hand argument.

## The Lean theorems

In [`lean/Holonomy/Main.lean`](../lean/Holonomy/Main.lean). They use only Lean's three standard axioms: no `sorry`, no `native_decide`.

| Theorem | Says | Assumes |
|---|---|---|
| `exists_setup` | branches and matchings can be labelled around every point | nothing |
| `loopGroup_primitive` | part 1 | nothing |
| `loopGroup_groups` | part 2: G contains A56, or is one of the two PSL(3,4) groups up to renaming points | `PrimitiveGroupsOfDegree56` |
| `not_in_group_of_derangements` | the matchings never all lie in a group where only the identity fixes a point | nothing |

The last one is **not a new result**: Smith and Montemanni proved it, and Hughes has a Lean proof (see [Earlier work](#earlier-work)).

`check_tables.py` confirms separately that the generators written in `lean/Holonomy/Data.lean` give groups of the published orders.

## The proof, for a human reader

**The key fact.** Between two branches run 56 routes: the direct matching, and 55 through a third branch. Two points in different branches are
joined directly or through exactly one common neighbour, never both; and a common neighbour next to ∞ would put them in the same branch. So
exactly one of the 56 routes takes x to y, for every x and y. A set of 56 permutations with this property is called *sharply transitive*.

**Eigenvalues.** Let M be the 57 × 57 array of blocks with the permutation matrix of g_ij in place (i, j), and zero on the diagonal. The key fact
says M² + M − 56 = J − K, where J is all ones and K is all ones inside each branch.

1. **Divisible by 5.** Let V be a space of functions on the 56 points with sum zero, preserved by G, of dimension d. J and K vanish on it, so M
   acts on 57 copies of V with M² + M − 56 = 0. Its eigenvalues are 7 (a times) and −8 (b times). The diagonal of M is zero, so 7a = 8b, and
   a + b = 57d. Hence 15a = 8·57·d, and 5 divides d.
2. **One orbit.** By the key fact, some route takes x to y, so G moves any point to any other.
3. **No blocks.** Suppose G preserves m equal blocks. The functions constant on blocks with sum zero have dimension m − 1. So m divides 56 and
   m leaves remainder 1 modulo 5. The divisors of 56 are 1, 2, 4, 7, 8, 14, 28, 56, so m is 1 or 56. This proves part 1.
4. **The list.** There are nine primitive groups of degree 56 (`primitive56.txt`): A56, S56, A8, S8 and five of type PSL(3,4).
5. **A8 and S8.** They preserve a space of dimension 7, which 5 does not divide.
6. **PSL(3,4), .2_3 and .2_1.** Work modulo 3. On a one-dimensional layer of the sum-zero functions where G acts trivially, M becomes J − I of
   size 57. Then M² + M − 56 becomes 56(J − I), which is not 0 modulo 3. So there is no such layer: the trivial piece occurs only once in
   the functions on 56 points modulo 3. For these groups it occurs 3, 2 and 2 times (`linear_factors.txt`), so they are excluded. For .2_2
   and .2^2 it occurs once, so this argument does not touch them. This proves part 2.

Step 6 is an argument of the "contradicting subset" kind of **Müller and Nagy**, [arXiv:1005.1598](https://arxiv.org/abs/1005.1598). Their theorems
do not cover these groups in degree 56.

Lean uses a simpler form of steps 5 and 6. If G permutes m sets of size a, any two sharing b points, each set goes to each other set
exactly n = (a² − 56b)/(a − b) times, so n must be whole, and m must leave remainder 1 modulo 5. A8 and S8 permute 8 sets. PSL(3,4) and .2_3 permute 21
sets with a = 16 and b = 4, so n = 32/12, which is not whole. For .2_1 the same count is done modulo 3, with weights on the points.

`recheck.py` recomputes the counts of step 6 without GAP. `control.py` runs the graph that does exist, of degree 7 (Hoffman–Singleton), through the
same test: there G is S6, primitive, at all 50 points. So the argument does not prove too much. (It also prints two side computations that are not used here.)

## The computer search (part 3)

By the key fact, the 56 routes between two branches form a sharply transitive set inside G. **The search shows that PSL(3,4).2^2, of order
80,640, contains no such set.** The symmetries of the Gewirtz graph (56 points, degree 10) form this group, and it contains .2_2, so both are excluded.

**Step A, by hand: two permutations may be assumed.** Let S be a sharply transitive set. Multiplying by an inverse, we may assume that it contains the
identity. A *difference* is s⁻¹t for two different s, t in S. It moves every point.

- G acts on a 20-dimensional space of functions with sum zero. Adding up its character over the 55 differences from one s gives −20.
- On elements that move every point, that character is never positive. On those of order 7 and 14 it is −1 in the half of G used below. So each s
  has at most 20 differences of those orders in that half.
- That half is the subgroup of index 2 whose everywhere-moving elements are 2,520 of order 4, 5,040 of order 8, and those of order 7 and 14. It cuts S in two parts,
  and on average an element shares its part with at least 27 others.
- As 27 > 20, some difference has order 4 (**case 1**), or none has and some difference is one of the 5,040 of order 8 (**case 2**). All elements of each of
  these two kinds are conjugate, so one starting pair is enough for each case.

**Step B, exhaustive search.** Take the pair (x, y) with the fewest remaining permutations that take x to y. Try each one, drop everything that agrees with it
somewhere, and repeat. Stop when some (x, y) has none left.

| Program | Case | Search nodes | Largest partial set | Result |
|---|---|---|---|---|
| `first-search/` | 1 | about 350 million | 20 | none |
| `first-search/` | 2 | about 70 million | 9 | none |
| `second-search/` | 1 | 347,407,152 | 20 | none |
| `second-search/` | 2 | 8,010,361 | 9 | none |

The programs break ties differently, and the first uses no symmetry in case 2, so the node counts differ. The second one gets its group from the binary Golay
code instead of GAP, and `build_group.py` rechecks the class sizes and character values used in step A.

**Positive control.** Both programs were run on S8 acting on the 56 triples of 8 points, where a sharply transitive set is known to exist: AGL(1,8), the
affine general linear group. Both find a set.

### Run it

This needs a processor with AVX-512 (Advanced Vector Extensions, 512 bits), g++, and Python 3 with numpy.

```
cd second-search
g++ -std=c++17 -O3 -march=native search2.cpp -o search2
python3 make_control.py && ./search2 control.bin control.txt 0 0 2 60      # must print FOUND
python3 build_group.py
for p in 0 1 2 3; do ./search2 group.bin case2.txt 1 $p 4 200 & done; wait    # under a minute
for p in 0 1 2 3; do ./search2 group.bin case1.txt 0 $p 4 5000 & done; wait   # about 25 minutes on 4 cores
```

The first program, in `first-search/` (`g5.txt` is the group, `g7.txt` the control):

```
g++ -std=c++17 -O3 -march=native -fopenmp search1.cpp -o search1
./search1 g7.txt 3 - run 60 0 1                 # control
./search1 g5.txt 6 - run 5000 0 3 sym           # case 1, part 0 of 3; also parts 1 and 2
./search1 g5.txt 8 6 run 5000 0 1               # case 2
```

`run_2x2_case1.txt` and `run_2x2_case2.txt` are its logs. Parts of case 1 were started with an earlier, slower version of the same program that visits the same nodes.

## Earlier work

- D. H. Smith and R. Montemanni, *The Moore Graph of Diameter 2 and Degree 57 via Cyclic Derangements*, [Axioms 15 (2026) 332](https://doi.org/10.3390/axioms15050332), and
  *A Moore Graph of Diameter 2 and Degree 57 Cannot Be Constructed Using a Group of Derangements*, [Mathematics 14 (2026) 4318](https://doi.org/10.3390/math14234318):
  the matchings cannot all lie in a group of 56 permutations in which only the identity fixes a point.
- T. B. Hughes, [moore-graph-57](https://github.com/mathdiscoveries/moore-graph-57), December 2026, with a Lean proof: **this covers part of part 1.** It
  proves that the matchings cannot preserve two blocks of 28, and cannot preserve equal blocks when the blocks themselves are moved by a
  group in which only the identity fixes a block. It also reproves the result of Smith and Montemanni. Part 1 here removes the
  condition on how the blocks are moved.
- P. Müller and G. P. Nagy, *On the non-existence of sharply transitive sets of permutations in certain finite permutation groups*,
  [arXiv:1005.1598](https://arxiv.org/abs/1005.1598): the method behind step 6. Anyone using this result should cite them.
- V. Faber and J. Keegan, [arXiv:2210.09577](https://arxiv.org/abs/2210.09577): existence of the graph is still open, and equals a question about
  permutations of this kind.

Searches of the web and GitHub on 30 December 2026 found no earlier statement of part 1 in full, or of parts 2 and 3. They could have missed one. The repository
`LING71671/moore57` could not be read.

## What it means

The matchings cannot hide inside any smaller group: together they generate every permutation, or every even one. A56 and S56 have no smaller pieces for
this method to use, so a contradiction, if there is one, must come from somewhere else.

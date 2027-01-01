# Partial graphs with 21 and 22 branches

Pieces of what a Moore graph of degree 57 would look like. **They do not settle whether the graph exists, and none of them can grow into it.**

## What a partial graph is

Pick a point of the graph. It has 57 neighbours, and behind each neighbour lie 56 further points: a *branch*. Any two branches are
joined by a perfect matching: every point has exactly one neighbour in every other branch. So *t* branches give a graph on 56*t*
points in which every point has *t* − 1 joins, with no triangle and no 4-cycle. The full graph has all 57 branches.

The largest value of *t* that we found in print is 20: [Smith and Montemanni, *Potential Subgraphs of the Missing Moore
Graph*, 2024](https://www.mdpi.com/2073-8994/16/12/1563), repeated in their 2026 papers. That rests on a short search of the web on 30 and
31 December 2026, and parts of some papers were not read. Larger ones may exist that we did not find.

## What is here

| File | Branches | Points | Graphs | Every eigenvalue except the largest in [−8, 7] |
|---|---|---|---|---|
| `graphs_21.txt` | 21 | 1,176 | 18 | yes for all 18 (one has −8 exactly) |
| `graphs_22.txt` | 22 | 1,232 | 23 | no, for all 23 |

Some of the graphs may be copies of each other under renaming.

- **Why the eigenvalues matter.** The full graph has eigenvalues 57, 7 and −8. By interlacing, a known theorem, any part of it has all its
  eigenvalues except the largest between −8 and 7. So the 22-branch graphs cannot be parts of a Moore graph. The 21-branch graphs pass this test.
  Mačaj and Širáň (2010, Lemma 10) use the same limits for the average degree of a part.
- **They are all dead ends.** For each of the 41 graphs, a complete search shows that not one point of a further branch can be added. So
  the 21-branch graphs, too, are not the branches around a point of any Moore graph.
- **What this does not show.** Other graphs with 21 or 22 branches may behave differently. A larger partial graph is not evidence that
  the full graph exists, and a dead end is not evidence that it does not.

The graph with the most room inside the limits is the first in `graphs_21.txt`: its eigenvalues, except the largest, lie between −7.380 and 6.579.

## Check it yourself

`check.py` rebuilds every graph and tests it: the matchings, the shortest cycle (5), and the eigenvalues. It shares no code with the
search. It needs Python 3 with numpy and scipy, and takes a few minutes. `extend.cpp` looks for a further point, and uses only a plain list of joins.

```
python3 check.py graphs_21.txt graphs_22.txt

g++ -O2 -o extend extend.cpp
python3 check.py --edges 0 graphs_21.txt joins.txt     # graph number 0, as a list of joins
./extend 21 < joins.txt                                # prints: no further point fits
```

The file format is explained at the top of `check.py`. The eigenvalues are computed in ordinary floating-point arithmetic, and the yes or no is
confirmed by a second method (Cholesky factorization), except for the one graph that sits exactly on the limit.
The dead-end result was found by two programs; the second, `extend.cpp`, is the one given here. Nothing in this folder is checked in Lean.

## How they were found

Adding branches one at a time stops at 20 in our searches. Two changes got further (`search.cpp`):

1. **Built-in structure.** A group of 56 elements moves the points inside each branch, and a second group moves the branches around. Then
   about 10 to 20 choices fix all the joins. For the best graph the groups are 2³:7, built from the field with 8 elements, and 7:3, of order 21.
2. **All joins at once.** The search starts with a full set of joins that has many clashes, and removes the clashes step by step (simulated annealing).

```
g++ -O3 -march=native -o search search.cpp
./search 1 -21 1 60 1 out21.txt 1.2 0.2 0.3 0       # 21 branches, one minute
./search 2 22 1 60 1 out22.txt 1.2 0.2 0.6 13       # 22 branches, one minute
```

Many graphs found this way break the eigenvalue limits: only about one in ten of our 21-branch graphs passed. `graphs_21.txt` has only those that pass.
The same search for 23 to 27 branches found nothing. That is a limit of a short search, not a proof.

These groups have even order, and a Moore graph of degree 57 has no symmetry of order 2 ([Ishida](https://arxiv.org/abs/2606.29183)). So the
structure is a tool for finding partial graphs, not a plan for the full one.

Made with heavy use of AI: Claude, by Anthropic, wrote the programs and this page. No expert has reviewed it.

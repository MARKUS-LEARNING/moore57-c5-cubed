# Symmetry groups that a degree 57 Moore graph cannot have: Lean proofs

Lean 4.37.1, Mathlib tag v4.37.1 (commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
Build: `lake exe cache get && lake build` (about 6 minutes on 4 cores, after Mathlib is downloaded).

## Final theorems

C5 x C5 x C5 (Moore/Main.lean)
- `Moore57.no_C5_cubed_subgroup`: let G be a simple graph with 3250 points, regular of degree 57, in which any two
  distinct unjoined points have a common neighbour. No subgroup of its symmetry group `G ≃g G` is isomorphic to
  `Multiplicative (ZMod 5 × ZMod 5 × ZMod 5)`.
- `Moore57.no_C5_cubed`: the same for injective homomorphisms, with G strongly regular (3250, 57, 0, 1).

Order 135 (Moore135/Main.lean)
- `Moore57.no_comm_135_subgroup`: for the same graphs G, no subgroup of `G ≃g G` of order 135 is commutative.
- `Moore57.no_comm_135`: the same for injective homomorphisms, with G strongly regular (3250, 57, 0, 1).

## What it relies on
- Axioms: propext, Classical.choice, Quot.sound (Lean's standard three). No `sorry`, no `native_decide`, no added axiom.
- Outside results: none assumed. Everything not in Mathlib is proved in these files.
- To trust it, read the statements in Moore/Main.lean and Moore135/Main.lean. They use only Mathlib definitions.

## Files
| File | Content |
|---|---|
| Moore/Trace.lean | a subgroup's trace sum is divisible by its order; a1(x) = a1(2x), by working modulo the prime 3257 |
| Moore/Grp.lean | the subgroups of C5^3, orbits, divisibility |
| Moore/Fix.lean | an order 5 or 25 subgroup fixes 0, 5 or 50 points; the group fixes none; separation rule |
| Moore/Count.lean | counting by stabiliser; cases A and B |
| Moore/Four.lean | from orbits to the four rows; case C |
| Moore/CaseD.lean, Moore/CaseE.lean | cases D and E; `no_sys` joins all five |
| Moore/Main.lean | final theorems about Mathlib's graphs and groups |
| FourRow/Counting.lean | "only 0, 1, 5 or 25 planes", and arithmetic |
| FourRow/Main.lean | four-row lemma |
| FourRow/Core, Sound1-3, Normal, Reps, Chunk0-7, Top | certificate checker, its soundness, and the certificates, run by Lean's kernel |
| Moore135/Graph.lean | facts about Moore graphs that do not involve a group |
| Moore135/Act.lean | trace facts and orbits, for any finite commutative group |
| Moore135/Fixed.lean | what the elements of a commutative group of order 135 fix |
| Moore135/Main.lean | the count modulo 3, and the final theorems for order 135 |

`Moore135` stands alone. It repeats some definitions of `Moore` under the same names, so do not import both in one file.

The certificates come from ../search/gen.cpp and ../search/mkdata.py, which need not be trusted.

# Order 275: an independent check of known results

**Nothing here is a new result.** Tomás Correia excluded cases 1 and 2 first, on 5 December 2026
([24866417](https://doi.org/10.5281/zenodo.24866417) for case 1, and the source notes of
[24867715](https://doi.org/10.5281/zenodo.24867715) for case 2).
Josh Roberts published the 1,582 order-375 matrices first, on 7 December 2026
([repository](https://github.com/jrobert1430-cyber/moore57-automorphism-quotient-classification)).
Case 3 is not settled here. These are working notes and rough scripts, with no Lean proof.

```
Case I (order 275), reproduce in under 3 minutes:
  g++ -O3 -o dm dm.cpp && ./dm > dm.txt        # 1,249,125 tables
  g++ -O2 -o cls cls.cpp && ./cls              # 19 classes -> rep.txt
  for i in 0 1 2 3; do python3 chk.py $i; done # at most 1 mutually orthogonal extra row; 4 are needed
ty.cpp: first, separate C++ search for the extra rows (its row counts agree with chk.py).
Both searches start from the same dm.cpp table list, which was only checked for closure under its symmetries.
orb.cpp, canon.py, filt.py: order 375 orbit matrices. filt.py does not apply the hand argument a = c = 0;
  with it, only the (0, b, 0) rows survive: 479 + 751 + 352 = 1582 matrices.

Added later the same day:
  indep.py: rebuilds the 1,249,125 case 1 tables by a different method; the two sets are identical.
  a275b.cpp (no edges), a3.cpp (args: part, parts, edge list such as 01 or 0123): folded tables for case 3. f3.py filters them.
  case3_tables_*.txt: raw tables. After the trace-30 test and removing duplicates, 375 remain (29, 287, 57, 2, 0 for the five edge patterns).
Prior work: cases 1 and 2 were already excluded by Tomas Correia, 5 December 2026 (doi 10.5281/zenodo.24866417 and 24867715).
```

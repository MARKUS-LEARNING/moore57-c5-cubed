"""Control for search2: S8 acting on the 56 triples of 8 points, where a sharply transitive set of 56 is known to exist.
Writes control.bin (the group) and control.txt (the starting permutation, of order 7)."""
import numpy as np
a = np.array(open('../first-search/g7.txt').read().split(), int) - 1
gens = a.reshape(-1, 56)
q = [np.arange(56)]; seen = {tuple(q[0])}
for x in q:
    for h in gens:
        b = h[x]
        if tuple(b) not in seen: seen.add(tuple(b)); q.append(b)
assert len(q) == 40320
np.array(q, dtype=np.uint8).tofile('control.bin')
r = open('../first-search/fix7.txt').read().splitlines()[3].split()[3:]
open('control.txt', 'w').write(' '.join(r) + '\n0\n')

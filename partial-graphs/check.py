"""Rebuild and test the partial graphs in graphs_21.txt and graphs_22.txt.

Usage: python3 check.py graphs_21.txt graphs_22.txt      (needs numpy and scipy)
       python3 check.py --edges N FILE OUT               (write graph number N of FILE, from 0, as a list of joins)

A line is: t  H  K,twist  q  then a t x t table c (-1 on the diagonal).
Points are numbered 56*i + x, with branch i = 0..t-1 and x = 0..55. x stands for an element of a group H of order 56.
Point x of branch i is joined to point x*c[i][j] of branch j.  (K, twist and q only record how the table was found.)
The elements of H are built here as permutations, so the group law does not come from the search program.
"""
import sys
from collections import deque
import numpy as np
from scipy.linalg import cholesky, LinAlgError


def elements(h):
    """the 56 elements of H as permutations, in the numbering used by the tables"""
    def double(y):                                   # multiply by g in the field with 8 elements, g^3 = g + 1
        return (y << 1) ^ (11 if y & 4 else 0)

    def one(n):
        if h == 1:                                   # y -> g^k y + v on the field with 8 elements
            v, k = divmod(n, 7)
            out = []
            for y in range(8):
                for _ in range(k):
                    y = double(y)
                out.append(y ^ v)
            return tuple(out)
        if h == 2:                                   # symmetries of a regular 28-gon
            a, b = divmod(n, 2)
            return tuple(((-y if b else y) + a) % 28 for y in range(28))
        if h == 3:                                   # C7 with C8 acting by y -> -y; the C8 part is recorded on 8 extra points
            a, b = divmod(n, 8)
            return tuple(((-y if b % 2 else y) + a) % 7 for y in range(7)) + tuple(7 + (y + b) % 8 for y in range(8))
        raise ValueError(h)
    return [one(n) for n in range(56)]


def joins(line):
    f = line.split()
    t, h, c = int(f[0]), int(f[1]), list(map(int, f[4:]))
    assert len(c) == t * t
    E = elements(h)
    index = {e: n for n, e in enumerate(E)}
    assert len(index) == 56
    out = set()
    for i in range(t):
        for j in range(t):
            if i != j:
                g = E[c[i * t + j]]
                for x in range(56):
                    y = index[tuple(E[x][v] for v in g)]
                    out.add((56 * i + x, 56 * j + y))
    return t, out


def test(t, directed):
    """everything below uses only the list of joins"""
    n = 56 * t
    nb = [[] for _ in range(n)]
    for u, v in directed:
        assert (v, u) in directed
        nb[u].append(v)
    for u in range(n):                               # one neighbour in every other branch, none in its own
        assert sorted(v // 56 for v in nb[u]) == [b for b in range(t) if b != u // 56]
    shortest = n
    for s in range(n):
        dist, parent, queue = {s: 0}, {s: -1}, deque([s])
        while queue:
            u = queue.popleft()
            if 2 * dist[u] >= shortest:
                break
            for w in nb[u]:
                if w not in dist:
                    dist[w], parent[w] = dist[u] + 1, u
                    queue.append(w)
                elif parent[u] != w:
                    shortest = min(shortest, dist[u] + dist[w] + 1)
    A = np.zeros((n, n))
    for u, v in directed:
        A[u, v] = 1
    w = np.linalg.eigvalsh(A)

    def positive(M):
        try:
            cholesky(M)
            return True
        except LinAlgError:
            return False
    inside = w[0] > -8 - 1e-6 and w[-2] < 7 + 1e-6
    edge = min(abs(w[0] + 8), abs(w[-2] - 7)) < 1e-6
    # second method for the same question, without computing eigenvalues; it applies when no eigenvalue sits exactly on a limit
    if not edge:
        assert inside == (positive(8 * np.eye(n) + A) and positive(7 * np.eye(n) - A + 1))
    return shortest, w[0], w[-2], ('exactly on' if edge else 'within') if inside else 'OUTSIDE'


if __name__ == '__main__':
    if sys.argv[1] == '--edges':
        t, d = joins(open(sys.argv[3]).readlines()[int(sys.argv[2])])
        with open(sys.argv[4], 'w') as f:
            f.writelines(f'{u} {v}\n' for u, v in sorted(d) if u < v)
        sys.exit()
    for name in sys.argv[1:]:
        for n, line in enumerate(open(name)):
            t, d = joins(line)
            g, lo, hi, where = test(t, d)
            print(f'{name} {n:2d}: branches {t}, points {56 * t}, joins {len(d) // 2}, shortest cycle {g}, '
                  f'smallest eigenvalue {lo:.3f}, second largest {hi:.3f}, {where} the limits', flush=True)

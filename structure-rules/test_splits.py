"""Local witnesses for all six disconnected splits allowed by eight_branches.

Run with Python 3.10+ without -O. No dependencies. Each row gives shifts for
one component on eight fibres of size 7t, for t = 2 through 6, in lexicographic
order of fibre pairs. The shifts were found by local search penalizing repeated
offsets among one- and two-step paths between distinct fibres.

Vertices 0..447 are eight branches of size 56. Vertices 448..503 are a ninth.
Check every branch matching, exclude triangles and squares, check the component
sizes, ninth-branch neighbour counts, connectivity and non-bipartiteness.
These are partial graphs only. No extension to 57 branches is asserted.
"""
from itertools import combinations
rows = [
    [5, 0, 8, 0, 8, 9, 6, 11, 9, 13, 6, 13, 0, 13, 1, 1, 11, 10, 9, 13, 7, 9, 12, 7, 13, 6, 0, 0],
    [1, 13, 20, 0, 15, 14, 5, 5, 0, 4, 0, 8, 5, 8, 0, 4, 11, 12, 18, 7, 19, 14, 18, 2, 19, 10, 0, 0],
    [16, 10, 12, 0, 14, 27, 21, 20, 26, 0, 27, 22, 18, 13, 12, 0, 3, 9, 0, 23, 12, 0, 17, 7, 4, 26, 0, 0],
    [7, 0, 8, 13, 29, 4, 11, 0, 0, 11, 9, 13, 31, 19, 3, 0, 7, 2, 0, 13, 15, 1, 23, 6, 0, 11, 0, 0],
    [22, 12, 0, 0, 40, 9, 23, 37, 18, 9, 8, 0, 13, 41, 17, 6, 0, 27, 26, 19, 0, 31, 15, 37, 0, 0, 20, 0]]

def check(parts):
    g = [set() for _ in range(504)]

    def edge(i, j):
        assert i != j and j not in g[i]
        g[i].add(j)
        g[j].add(i)
    off = 0
    for t in parts:
        m = 7 * t

        def v(i, x):
            return i * 56 + off * 7 + x % m
        for (i, j), a in zip(combinations(range(8), 2), rows[t - 2], strict=True):
            for x in range(m):
                edge(v(i, x), v(j, x + a))
        # Each batch of seven new points meets this component in t branches.
        # Translating x by t generates the seven vertices for one assignment.
        used = [set() for i in range(8)]

        def fill(k):
            if k == 8 * t:
                return True
            b, r = divmod(k, t)
            i = (b + off + r) % 8
            w = 448 + b * 7
            for x in range(m):
                if x % t in used[i]:
                    continue
                u = v(i, x)
                if any((p in g[u] or g[u] & g[p] for p in g[w])):
                    continue
                used[i].add(x % t)
                for a in range(7):
                    edge(w + a, v(i, x + a * t))
                if fill(k + 1):
                    return True
                for a in range(7):
                    g[w + a].remove(v(i, x + a * t))
                    g[v(i, x + a * t)].remove(w + a)
                used[i].remove(x % t)
            return False
        assert fill(0)
        off += t
    # Verify from adjacency sets alone, independently of the cyclic construction.
    for i, N in enumerate(g):
        assert sorted((j // 56 for j in N)) == [b for b in range(9) if b != i // 56]
        for j in N:
            assert i in g[j] and (not N & g[j]), (i, j, N & g[j])
        for j, k in combinations(N, 2):
            assert g[j] & g[k] == {i}

    def components(n):
        left = set(range(n))
        while left:
            q = [left.pop()]
            col = {q[0]: 0}
            odd = False
            for i in q:
                for j in g[i]:
                    if j >= n:
                        continue
                    if j in left:
                        left.remove(j)
                        col[j] = 1 - col[i]
                        q.append(j)
                    if col[j] == col[i]:
                        odd = True
            yield (set(q), odd)
    cc = list(components(448))
    assert sorted((len(c) for c, _ in cc)) == [56 * t for t in parts]
    for c, _ in cc:
        assert all((len(c & g[w]) * 56 == len(c) for w in range(448, 504)))
    assert list(components(504)) == [(set(range(504)), True)]
    print(parts, 'OK')
if not __debug__:
    raise RuntimeError('Run without -O to enable all checks')
for p in [(2, 6), (3, 5), (4, 4), (2, 2, 4), (2, 3, 3), (2, 2, 2, 2)]:
    check(p)

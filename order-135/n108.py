"""Check the quotient, internal labels and pairwise extensions at N=108."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from orbit_degree import group
import m27

ROOT = Path(__file__).parent
B = [list(map(int, line.split())) for line in (ROOT / 'n108.txt').read_text().splitlines()]
M = group('C9:C3')
G = range(135)
inv = [row.index(0) for row in M]
lines = [(0, 1), (1, 0), (1, 1), (1, 2)]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def quotient():
    sizes = [5, 5] + [135]*24
    require(len(B) == 26 and all(len(row) == 26 for row in B), 'dimensions')
    for i, row in enumerate(B):
        require(min(row) >= 0 and sum(row) == 57, ('row', i))
        for j, b in enumerate(row):
            require(sizes[i]*b == sizes[j]*B[j][i], ('balance', i, j))
            walks = sum(row[k]*B[k][j] for k in range(26))
            require(walks+b == sizes[j]+56*(i == j), ('Moore identity', i, j))
    require(sum(B[i][i] for i in range(2, 26)) == 108, 'trace')
    require(B[0] == [2,1,27,27]+[0]*22 and B[1] == [1,2,0,0,27,27]+[0]*20, 'parents')


def internal(pattern, labels):
    k0, triples, n, _ = pattern
    counts = [[0]*5 for _ in lines]
    require(len(labels) == 20 and n == 108, 'assignment size')
    for reps in labels:
        for g in reps:
            require(g in G, g)
            counts[lines.index(((g//3) % 3, g % 3))][g//27] += 1
    require(counts == [[s,k,k,k,k] for s,k in ((0,k0),)+triples], 'class totals')
    edges = [(), ()]
    for i, reps in enumerate([[54], [54], [27], [27]] + labels, 2):
        S = tuple(reps + [inv[g] for g in reps])
        require(len(S) == B[i][i] and len(set(S)) == len(S) and 0 not in S, i)
        require(len(ball(S)) == 1+len(S)**2, ('internal girth', i))
        edges.append(S)
    return edges


def ball(S):
    return {0, *S} | {M[a][b] for a in S for b in S}


@lru_cache(4096)
def extend(S, U, b, steps, forbidden):
    # Each offset t joins (left,g) to (right,g*t) for every g.
    # Distinct cross endpoints and both sets of return walks must stay disjoint.
    def search(T, cross, left, right, start):
        if len(T) == b:
            return T
        choices = range(start, 135) if not steps else range(27*steps[len(T)], 27*steps[len(T)]+27)
        for t in choices:
            if t in forbidden:
                continue
            C = {t} | {M[s][t] for s in S} | {M[t][u] for u in U}
            if len(C) != 1+len(S)+len(U) or C & cross:
                continue
            L = {M[t][inv[y]] for y in T}
            R = {M[inv[t]][y] for y in T}
            L |= {inv[g] for g in L}
            R |= {inv[g] for g in R}
            if len(L) != 2*len(T) or len(R) != 2*len(T) or L & left or R & right:
                continue
            result = search(T+(t,), cross | C, left | L, right | R, t+1)
            if result is not None:
                return result
        return None
    return search((), set(), ball(S), ball(U), 0)


def offsets(i, j, S, U, forbidden):
    b = B[i][j]
    steps = ()
    if i < 6 and j >= 6:
        steps = tuple(range(b)) if i % 2 == 0 else tuple(range(5-b, 5))
    elif i < 4 and 4 <= j < 6:
        steps = (1, 2) if (i+j) % 2 == 0 else (3, 4)
    T = extend(S, U, b, steps, forbidden)
    require(T is not None and len(T) == b, ('no extension', i, j, S, U))
    return T


def graph(E):
    # Vertices 0..9 form the Petersen graph, followed by 24 blocks of 135.
    adj = [set() for _ in range(3250)]
    def edge(x, y):
        adj[x].add(y)
        adj[y].add(x)
    for x in range(5):
        edge(x, (x+1) % 5)
        edge(5+x, 5+(x+2) % 5)
        edge(x, 5+x)
    for i in range(2, 26):
        base = 10 + 135*(i-2)
        for g in G:
            if i < 6:
                edge(base+g, (0 if i < 4 else 5) + g//27)
            for a in E[i]:
                edge(base+g, base+M[g][a])
    # Add the most constrained blocks first. Avoid every triangle whose
    # other two edges have already been placed.
    blocks = sorted(combinations(range(2, 26), 2), key=lambda ij: -B[ij[0]][ij[1]])
    for i, j in blocks:
        base, other = 10+135*(i-2), 10+135*(j-2)
        forbidden = frozenset(x-other for w in adj[base] for x in adj[w]
                              if other <= x < other+135)
        for t in offsets(i, j, E[i], E[j], forbidden):
            for g in G:
                edge(base+g, other+M[g][t])
    return adj


def orbit(v):
    return v//5 if v < 10 else 2+(v-10)//135


def test(E):
    adj = graph(E)
    # Left multiplication is transitive within each orbit and preserves
    # every union of orbits. One root per orbit therefore suffices.
    roots = [0, 5] + list(range(10, 3250, 135))
    squares = Counter()
    for i, v in enumerate(roots):
        counts = [0]*26
        for w in adj[v]:
            counts[orbit(w)] += 1
        require(counts == B[i] and v not in adj[v], ('degree', i))
        middle = {}
        for w in adj[v]:
            require(not adj[v] & adj[w], (i, "triangle"))
            for x in adj[w]:
                if x == v:
                    continue
                previous = middle.setdefault(x, [])
                for y in previous:
                    support = {i, orbit(w), orbit(x), orbit(y)}
                    require(min(support) >= 2 and len(support) >= 3,
                            ('square through F or at most two regular orbits', v,w,x,y))
                    squares[len(support)] += 135
                previous.append(w)
    # Each square is seen from each of its four vertices.
    require(all(v % 4 == 0 for v in squares.values()), 'square multiplicity')
    return tuple(squares[k] // 4 for k in (3, 4))


if __name__ == '__main__':
    quotient()
    patterns = [o for o in m27.before if o[2] == 108]
    data = (ROOT / 'n108.jsonl').read_text().splitlines()
    require(len(patterns) == len(data) == 70, 'patterns')
    results = [test(internal(pattern, json.loads(row)))
               for pattern, row in zip(patterns, data)]
    print('Checked 70 assignments and 19320 pair extensions')
    alive = [i for i, o in enumerate(patterns, 1) if o in m27.out]
    print(len(alive), 'of the 70 patterns pass every character test, lines', *alive)
    for k, counts in enumerate(zip(*results), 3):
        print('Squares meeting', k, 'orbits:', min(counts), 'to', max(counts))

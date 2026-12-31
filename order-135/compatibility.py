"""Two-orbit witnesses and an independent check of the quotient obstruction.

Run with Python 3 from the repository root. Labels index group() in
orbit_degree.py (lexicographic tuples, not Lean's mixed radix order).
"""
from orbit_degree import group

# Internal neighbours of each base vertex, then the six cross offsets.
EXAMPLES = {
    "Heis": ((30, 114, 36, 126, 39, 133), (33, 111, 42, 131, 67, 105),
             (0, 22, 51, 55, 100, 108)),
    "C9:C3": ((3, 24, 4, 8, 28, 110), (5, 16, 29, 109, 35, 112),
              (0, 10, 37, 73, 87, 105)),
}


def verify(kind, b):
    """Build all 270 vertices explicitly and check every radius-two ball."""
    left, right, offsets = EXAMPLES[kind]
    table = group(kind)
    graph = [set() for _ in range(270)]
    for g, row in enumerate(table):
        for a in left:
            graph[g].add(row[a])
        for a in right:
            graph[g + 135].add(row[a] + 135)
        for a in offsets[:b]:
            graph[g].add(row[a] + 135)
            graph[row[a] + 135].add(g)
    for v, neighbours in enumerate(graph):
        internal = sum(w // 135 == v // 135 for w in neighbours)
        if v in neighbours or internal != 6 or len(neighbours) != 6 + b:
            raise ValueError((kind, v, "wrong degrees or loop"))
        ball = {v} | neighbours
        for w in neighbours:
            if v not in graph[w]:
                raise ValueError((kind, v, w, "asymmetric edge"))
            ball.update(graph[w])
        if len(ball) != 1 + (6 + b)**2:
            raise ValueError((kind, v, "triangle or square"))


def min_squares(total, n):
    """Balancing two entries differing by at least two lowers the sum of squares."""
    q, r = divmod(total, n)
    return (n-r)*q*q + r*(q+1)**2


if __name__ == "__main__":
    for name in EXAMPLES:
        for b in range(7):
            verify(name, b)
        print(name, "local witnesses verified for b = 0 through 6")
    feasible = []
    for b in range(52):  # 57 minus six internal neighbours
        required = 568 - 26*b - 2*b*b
        minimum = min_squares(102 - 2*b, 22)
        if required >= minimum:
            feasible.append(b)
        if b in (5, 6):
            print("b =", b, "required", required, "minimum", minimum)
    if feasible != list(range(6)):
        raise ValueError(feasible)

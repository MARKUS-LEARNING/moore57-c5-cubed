"""Count labelled inverse-closed connection sets with girth at least five.

Run with Python 3. No quotient, character or conjugacy filters are used.
"""
from itertools import product


def group(kind):
    """Return a multiplication table with identity at index zero."""
    if kind == "Heis":
        elements = list(product(range(5), range(3), range(3), range(3)))

        def multiply(g, h):
            x, a, b, c = g
            y, d, e, f = h
            return (x+y) % 5, (a+d) % 3, (b+e) % 3, (c+f+a*e) % 3
    elif kind == "C9:C3":
        elements = list(product(range(5), range(9), range(3)))

        def multiply(g, h):
            x, a, b = g
            y, d, e = h
            return (x+y) % 5, (a+4**b*d) % 9, (b+e) % 3
    else:
        raise ValueError(kind)

    index = {g: i for i, g in enumerate(elements)}
    return [[index[multiply(g, h)] for h in elements] for g in elements]


def counts(table):
    inverse = [row.index(0) for row in table]
    pairs = [(g, h) for g, h in enumerate(inverse) if g < h]
    if len(pairs) != 67:
        raise ValueError("Expected 67 nonidentity inverse pairs")
    totals = [0] * 5

    def visit(start, edges):
        totals[len(edges) // 2] += 1
        if len(edges) == 8:
            return
        for i in range(start, len(pairs)):
            s = edges + pairs[i]
            # The identity accounts for all backtracks. Every other
            # endpoint at distance at most two must occur exactly once.
            ball = set(s)
            ball.update(table[a][b] for a in s for b in s)
            if len(ball) == 1 + len(s)**2:
                visit(i + 1, s)

    visit(0, ())
    return totals


if __name__ == "__main__":
    print("degree    0  2    4     6  8")
    for name in ("Heis", "C9:C3"):
        result = counts(group(name))
        print(name, result)
        if result[4] or not result[3]:
            raise SystemExit("Expected maximum degree six")

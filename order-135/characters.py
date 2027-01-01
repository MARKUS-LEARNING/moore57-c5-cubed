"""Test the counting patterns of both open groups C5 x P of order 135 against every irreducible character.

Run with Python 3. Exact integers only. Shares no code with m27.py or count.py.

P has order 27 and centre Z. P/Z = C3 x C3 has four lines. On line i let s_i count the inner neighbours in one
conjugacy class of elements of P (zero if these have order 3) and k_i the same after multiplying by an element of
order 5. A symmetry with f fixed points that moves h points to neighbours has trace (8f + h - 65)/15 on the
eigenspace of 7. Every character must occur a whole number of times, not negative, in both eigenspaces.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def classes(lines):
    """(elements, fixed points, trace on the eigenspace of 7, centre part, order 5 part, line)"""
    yield 1, 3250, 1729, 'one', False, None
    yield 2, 10, 1, 'z', False, None
    yield 4, 0, 14, 'one', True, None          # h = 5 + 2 * 135
    yield 8, 0, -4, 'z', True, None            # h = 5
    for i, (s, k) in enumerate(lines):
        yield 6, 10, 1 + 3*s, None, False, i   # h = 45 s
        yield 24, 0, 3*k - 4, None, True, i    # h = 5 + 45 k


def value(kind, twisted, centre, five, line):
    """Average of the character over a class and its powers: the traces are the same on all of these."""
    if kind == 'faithful':                     # degree 3, zero outside the centre
        v = Q(0) if line is not None else Q(3) if centre == 'one' else Q(-3, 2)
    elif kind == 'trivial' or line is None or line == kind:
        v = Q(1)
    else:                                      # kind = the line on which this character is 1
        v = Q(-1, 2)
    return v * Q(-1, 4) if twisted and five else v


def allowed(lines):
    for kind in ('trivial', 0, 1, 2, 3, 'faithful'):
        for twisted in (False, True):          # twisted: nontrivial on C5
            seven = eight = Q(0)
            for size, fixed, trace, centre, five, line in classes(lines):
                v = size * value(kind, twisted, centre, five, line)
                seven += v * trace
                eight += v * (fixed - 1 - trace)
            if any(m < 0 or (m / 135).denominator != 1 for m in (seven, eight)):
                return False
    return True


def patterns(order_nine_lines):
    pairs = [(s, k) for s in range(11) for k in range(12)   # 45 s <= 490 and 5 + 45 k <= 500
             if 2*s + 8*k <= 40 and (s - k) % 5 == 0]       # one inverse pair per line in each of 20 orbits
    plain = [(0, k) for k in range(6) if k % 5 == 0]
    found = Counter()
    for lines in product(*([pairs if i in order_nine_lines else plain for i in range(4)])):
        total = 8 + sum(2*s + 8*k for s, k in lines)
        if total <= 128 and allowed(lines):
            # forget the order of lines of the same type
            found[total, tuple(sorted(lines[i] for i in range(4) if i not in order_nine_lines)),
                  tuple(sorted(lines[i] for i in order_nine_lines))] += 1
    return found


if __name__ == '__main__':
    heis = patterns(())
    print('P = (C3 x C3):C3, patterns', len(heis), list(heis))
    m = patterns((1, 2, 3))
    print('P = C9:C3, patterns', len(m), dict(sorted(Counter(p[0] for p in m).items())))
    import m27
    same = {(n, ((0, k0),), tuple(sorted(t))) for k0, t, n, _ in m27.out} == set(m)
    print('same list as m27.py:', same)
    if len(heis) != 1 or not same:
        raise SystemExit('unexpected result')

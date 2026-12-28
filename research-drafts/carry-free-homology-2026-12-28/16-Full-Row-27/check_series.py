"""Comparison graphs, projection ranks and exact generating-function identities."""

from functools import cache
from itertools import combinations_with_replacement

triples = [
    (1, 3, 22),
    (1, 7, 18),
    (1, 9, 16),
    (1, 12, 13),
    (2, 6, 18),
    (3, 9, 14),
    (3, 10, 13),
    (4, 9, 13),
]
eligible = [(1,), (0, 1), (1,), (2,), (0, 1, 2), (1,), (), (1,)]
active = [1, 3, 4, 5, 7, 9, 10, 11, 12]


def top(t):
    return all(sum(x % d for x in t) == d - 1 for d in (3, 9, 27))


@cache
def steps(r):
    return [
        i for i in range(len(r)) if top([2 * x + (j == i) for j, x in enumerate(r)])
    ]


def extend(t, a):
    if not a:
        yield t
        return
    for i in steps(tuple(x % 27 for x in t)):
        yield from extend(tuple(2 * x + (j == i) for j, x in enumerate(t)), a - 1)


def choices(t):
    return tuple(
        i
        for i in range(3)
        if all(
            sum((x + 27 * (i == j)) % d for j, x in enumerate(t)) == d - 1
            for d in (2, 6, 18, 54)
        )
    )


def prefixes(t, a, k):
    return {tuple(x >> (a - k) for x in v) for v in extend(t, a)}


def crossings(h, a):
    n = 1 << a
    return {
        (y % n, n - 1 - z % n)
        for _, y, z in extend((0, h, 26 - h), a)
        if y % n < n // 2 <= n - 1 - z % n
    }


def seeds():
    # Independent pair elimination on the proper-divisor normalization.
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "independent-checks"))
    from check_07 import direct, elim

    for a, g in enumerate((0, 0, 2, 9, 30, 66, 137)):
        n = 27 << a
        assert n - len(elim(direct(n))) == g


def tests():
    nonzero = [
        t
        for t in combinations_with_replacement(range(1, 27), 3)
        if sum(t) == 26 and top(t) and any(extend(t, 4))
    ]
    assert nonzero == triples and list(map(choices, triples)) == eligible
    for h in range(14):
        assert choices((0, h, 26 - h)) == ((0, 1, 2) if h in (0, 2, 6, 8) else (1, 2))
    for i, t in enumerate(triples):
        print(t, choices(t), sorted(prefixes(t, 3, 3)))
    assert prefixes(triples[1], 4, 1) == {(3, 14, 36)}
    assert prefixes((3, 14, 9), 5, 3) == {(28, 115, 72), (29, 114, 72), (27, 116, 72)}
    assert prefixes((1, 3, 9, 13), 3, 3) == {(8, 27, 72, 108)}
    for h, a in [
        (1, 1),
        (4, 1),
        (7, 1),
        (10, 1),
        (13, 1),
        (3, 3),
        (5, 3),
        (12, 3),
        (2, 5),
    ]:
        assert not crossings(h, a)
    assert crossings(6, 2) == {(0, 2)}
    assert crossings(8, 4) == {(7, 15)}
    assert crossings(11, 4) == {(4, 12)}


class Parts:
    def __init__(self, n):
        self.p = list(range(n))

    def root(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, x, y):
        i, j = self.root(x), self.root(y)
        self.p[i] = j
        return int(i != j)


def components(h, a):
    n = 1 << a
    d = Parts(n)
    for _, y, z in extend((0, h, 26 - h), a):
        d.join(y % n, n - 1 - z % n)
    return [d.root(i) for i in range(n)]


def direct(a):
    n = 1 << a
    K = [components(h, a) for h in range(14)]
    counts = [len(set(v)) for v in K]
    P = len(set(K[8][3 * n // 4 :])) if a >= 2 else 0
    d = Parts(2 * n)
    edges = {
        (K[3][x % n], n + K[12][n - 1 - y % n]) for x, y, _ in extend((3, 14, 9), a)
    }
    E = sum(d.join(x, y) for x, y in sorted(edges))
    L = len({x for x, _ in edges})
    R = len({y for _, y in edges})
    return [*counts, P, E, L, R]


def law(row):
    # row(lag,index) supplies the earlier coefficient or shifted series.
    K = [row(1, min(h, 26 - h)) for h in range(27)]
    C = [K[2 * h] + K[2 * h + 1] for h in range(13)] + [K[13]]
    C[0] = K[0]
    C[6] = row(2, 1) + 2 * K[0]
    C[8] -= row(2, 14)
    C[11] -= row(2, 14)
    C[9] -= row(2, 17)
    P = row(2, 8) - row(2, 14) + K[0]
    E = row(3, 8) + row(2, 15)
    L = K[0] + row(2, 17)
    R = row(3, 8) + row(2, 16)
    return [*C, P, E, L, R]


def difference(row):
    return (
        sum(row(0, i) for i in active)
        - 2 * row(0, 0)
        - row(1, 15)
        + row(1, 6)
        - row(3, 8)
        - row(1, 14)
    )


def samples():
    rows = []
    g = [0, 0, 2, 9, 30, 66, 137]
    for a in range(112):
        if a < 8:
            rows.append(direct(a))
        else:
            rows.append(law(lambda k, h: rows[a - k][h]))
        if a >= 6:
            g.append(g[-1] + difference(lambda k, h: rows[a - k][h]))
        if a < 12:
            print(a, rows[a], g[a], flush=True)
            if a >= 8:
                assert rows[a] == direct(a)
    assert g[:11] == [0, 0, 2, 9, 30, 66, 137, 266, 506, 942, 1740]
    return rows, g


# Coefficients are in ascending order. P is the reciprocal of Paper 11's polynomial.
P = [1, -1, -1, 0, -2, 1, 0, -2, 1, -1, 1, 2, -2, -1, 5, -1, 2, -1]
N = [
    0,
    0,
    2,
    3,
    5,
    -7,
    -5,
    4,
    -7,
    7,
    -3,
    -8,
    2,
    -7,
    32,
    -20,
    -35,
    45,
    5,
    -32,
    38,
    -16,
    -12,
    14,
    -1,
    -5,
    2,
]


def product(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i + j] += x * y
    return h


def schur(f):
    from math import gcd

    while f[-1] == 0:
        f.pop()
    if len(f) == 1:
        return 0
    a, b = f[0], f[-1]
    assert abs(a) != abs(b)
    if abs(a) > abs(b):
        h = [a * x - b * y for x, y in zip(f, f[::-1])][:-1]
        inc = 0
    else:
        h = [b * x - a * y for x, y in zip(f, f[::-1])][1:]
        inc = 1
    d = gcd(*h)
    return inc + schur([k // d for k in h])


def evaluate(f, x):
    s = 0
    for c in reversed(f):
        s = s * x + c
    return s


def certificate(rows, g):
    from fractions import Fraction

    D = product(P, [1, -2, 0, 2, -1])
    assert len(D) == 22
    assert len(g) >= 7 + 21 + 73
    assert product(g, D)[: len(g)] == N + [0] * (len(g) - len(N))
    print("g", g[:22])
    print("numerator", N)
    print("denominator", D)
    assert schur([c * 2**i * 3 ** (17 - i) for i, c in enumerate(P)]) == 1
    l, r = Fraction(10**10, 18257807731), Fraction(10**10, 18257807730)
    assert evaluate(P, l) > 0 > evaluate(P, r)
    C = [
        2 + sum(row[h] for h in active) - (rows[i - 1][15] if i else 0)
        for i, row in enumerate(rows)
    ]
    assert C[6:9] == [130, 242, 441]
    for name, seq in [("ghost", g), ("components (from length 6)", C)] + [
        (str(i), [row[i] for row in rows]) for i in range(1, 13)
    ]:
        num = product(seq, D)[: len(seq)]
        assert not any(num[28:])
        lower = sum(c * (l if c >= 0 else r) ** i for i, c in enumerate(num[:28]))
        assert lower > 0
        print(
            "positive leading coefficient",
            name,
            len(num[:28]) - 1 - next(i for i, c in enumerate(reversed(num[:28])) if c),
        )


if __name__ == "__main__":
    seeds()
    tests()
    certificate(*samples())

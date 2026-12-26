"""Exact checks for binary-rank.tex using Pluecker relations."""
from itertools import combinations
from math import gcd
from random import Random


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            j = next(i for i, a in enumerate(row) if a)
            if j not in pivots:
                pivots[j] = row
                break
            other = pivots[j]
            g = gcd(row[j], other[j])
            row = tuple(a*(other[j]//g)-b*(row[j]//g) for a, b in zip(row, other))
    return len(pivots)


def plus(u, v):
    return tuple(a+b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v))


def orbit(u, v):
    zero = (0,)*len(u)
    return ((u, v), (v, u), (sub(zero, u), sub(v, u)), (sub(zero, v), sub(u, v)),
            (sub(u, v), sub(zero, v)), (sub(v, u), sub(zero, u)))


def graph_count(edges):
    groups = []
    for e in edges:
        if len(e) == 2:
            new = e.union(*[s for s in groups if s & e])
            groups = [s for s in groups if not s & e]+[new]
    return len(groups)


def check(k):
    # Labels are infinity, zero, one, then k indeterminates.
    points = list(range(k+3))
    factors = [(a, b) for a, b in combinations(points[1:], 2) if b >= 3]

    def difference(a, b):
        return tuple(int((a, b) == p) for p in factors)

    units = []
    for a, b, c, d in combinations(points, 4):
        # [ab][cd]+[ad][bc]=[ac][bd] in homogeneous coordinates.
        num = plus(difference(a, b), difference(c, d))
        alt = plus(difference(a, d), difference(b, c))
        den = plus(difference(a, c), difference(b, d))
        u, v = sub(num, den), sub(alt, den)
        assert len(set(orbit(u, v))) == 6
        units.append((u, v, frozenset({a, b, c, d}).difference({0, 1, 2})))
    assert all(len(row[2]) == 1 for row in units[:k])
    base = units[:k]
    extras = units[k:]

    # Use reverse lexicographic priority in q to test differing flags.
    def image(row, corner):
        out = [0]*k
        for e, (a, b) in zip(row, factors):
            if a == corner:
                out[b-3] += e
            elif a >= 3:
                out[(max(a, b) if corner == 1 else min(a, b))-3] += e
        return tuple(out)

    p0 = (0,)*k
    axes = [tuple(int(i == j) for j in range(k)) for i in range(k)]

    def label(u, v, corner):
        a, b = image(u, corner), image(v, corner)
        if corner == 2:
            a, b = a[::-1], b[::-1]
        if a == p0:
            assert b >= p0
            return (None, p0) if b == p0 else (1, b)
        if b == p0:
            assert a > p0
            return (0, a)
        assert a == b and a < p0
        return 2, sub(p0, a)

    def record(u, v):
        all_rows = [(label(a, b, 1), label(a, b, 2)) for a, b in orbit(u, v)]
        assert len({a[1] for a, b in all_rows}) == len({b[1] for a, b in all_rows}) == 1
        same = [p for p in all_rows if p[0][0] in (1, None) and p[1][0] in (1, None)]
        if same:
            assert not any(a[0] == 0 and b[0] == 1 for a, b in all_rows)
            return all_rows[0][0][1], all_rows[0][1][1], set()
        targets = [(a[1], b[1]) for a, b in all_rows if a[0] == 0 and b[0] == 1]
        assert len(targets) == 1
        a, b = targets[0]
        edge = {axes.index(a), axes.index(b[::-1])} if a in axes and b in axes else set()
        return a, b, edge

    records = [record(u, v) for u, v, _ in extras]
    n = len(extras)
    if n <= 12:
        choices = range(1 << n)
    else:
        rng = Random(613+k)
        choices = [0, (1 << n)-1]+[rng.getrandbits(n) for _ in range(128)]
    count = 0
    for bits in choices:
        selected = [i for i in range(n) if (bits >> i) & 1]
        forms = [extras[i] for i in selected]
        h = rank(w for u, v, _ in base+forms for w in (u, v))-2*k
        assert rank(w for u, v, _ in forms for w in (u, v)) <= 9*h
        assert len(set().union(*(e for u, v, e in forms))) <= 4*h
        for j in (0, 1):
            magnitudes = {records[i][j] for i in selected}
            assert len(magnitudes.difference(axes+[p0])) <= h
        assert graph_count([records[i][2] for i in selected]) <= h
        count += 1
    return len(units)*6, count


if __name__ == "__main__":
    results = [check(k) for k in range(1, 7)]
    print("transformed rows, sublists", tuple(map(sum, zip(*results))))

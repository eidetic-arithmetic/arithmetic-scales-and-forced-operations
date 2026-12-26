"""Rational checks of normalized affine paths and the radial Taylor formula."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def graph():
    left = [F(x, 3) for x in (2, 7, 13, -5)]
    right = [F(x, 5) for x in (1, 3, -4, 11)]
    assert set(left).isdisjoint(right)
    edges = defaultdict(list)
    for index, (a, b, _) in enumerate(product(left, right, range(2))):
        x = F(index + 2, 37)
        u, v = x / a, (1 - x) / b
        assert u * a + v * b == 1 and u and v
        edges[a].append((b, u, v))
        edges[b].append((a, v, u))
    for row in edges.values():
        assert len({u for _, u, _ in row}) == len(row)
    return edges


def move(z, q, u, v):
    return (1 - u * z) / v, -q * v / u


def height(q):
    return max(abs(q.numerator), q.denominator)


def excess(z):
    # Exponential of L(z) over the rationals at k=4.
    return max(1, abs(z) / 2)


def walks():
    edges = graph()
    steps = terminal = distinct = 0
    for start in edges:
        layer = [(start, F(0), F(1))]
        for _ in range(4):
            next_layer = []
            for a, z, q in layer:
                for b, u, v in edges[a]:
                    y, r = move(z, q, u, v)
                    assert r * (b - y) == start
                    assert move(y, r, v, u) == (z, q)
                    assert height(r) <= height(q) * height(v) * height(u)
                    assert excess(b) <= 2 * excess(a) * height(u) * height(v)
                    next_layer.append((b, y, r))
                    steps += 1
            layer = next_layer
        refs = {}
        for b, z, q in layer:
            y, r = refs.setdefault(b, (z, q))
            terminal += 1
            if r == q:
                assert y == z
            else:
                assert b == (q * z - r * y) / (q - r)
                assert excess(b) <= (2 * excess(z) * excess(y) *
                                     height(q) * height(r) * height(q - r))
                distinct += 1
    return steps, terminal, distinct


def taylor():
    tested = 0
    units = [(F(a, 5), F(b, 5))
             for a, b in product(range(-5, 6), repeat=2) if a * a + b * b == 25]
    for x, y, (a, b), r in product(range(-4, 5), range(-4, 5), units, (2, 5, 16, 100)):
        # Here r = R^2. Expand r*(p - p^2/2) through degree two.
        radius = x * x + y * y
        p1 = 2 * (x * a + y * b) / (r + radius)
        p2 = (a * a + b * b) / (r + radius)
        s = F(radius, r)
        first = 2 * (x * a + y * b) / (1 + s)
        real2 = (x * x - y * y) * (a * a - b * b) + 4 * x * y * a * b
        second = (1 - real2 / r) / (1 + s) ** 2
        assert first == r * p1
        assert second == r * (p2 - p1 * p1 / 2)
        tested += 1
    return tested


if __name__ == "__main__":
    print("Steps, terminals and distinct reference multipliers", *walks())
    print("Taylor pairs", taylor())

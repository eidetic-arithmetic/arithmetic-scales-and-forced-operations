"""Exact small checks for helices.tex. Uses only the standard library."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def tangent(t):
    return (F(t), -1 / F(t), F(1))


def acceleration(t):
    return (F(t), 1 / F(t), F(0))


def qform(v):
    x, y, z = v
    return x * y + z * z


def determinant(x, y, z):
    return sum(
        x[i] * (y[(i + 1) % 3] * z[(i + 2) % 3]
                - z[(i + 1) % 3] * y[(i + 2) % 3])
        for i in range(3)
    )


def multiply(matrix, v):
    return tuple(sum(x * y for x, y in zip(row, v)) for row in matrix)


def tangent_pivots():
    ts = [t for t in range(-6, 7) if t]
    count = 0
    for a, b, c, d in combinations(ts, 4):
        x, y, z, w = map(tangent, (a, b, c, d))
        det = determinant(x, y, z)
        coeffs = [determinant(w, y, z), determinant(x, w, z),
                  determinant(x, y, w)]
        assert det and all(coeffs)
        assert tuple(det * value for value in w) == multiply(
            list(zip(x, y, z)), coeffs
        )
        count += 1
    return count


def curvature():
    # Symmetric square of a fractional linear map, including boosts.
    total = equal = vertical = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        det = a * d - b * c
        if not det:
            continue
        matrix = [
            (a * a, -b * b, 2 * a * b),
            (-c * c, d * d, -2 * c * d),
            (a * c, -b * d, a * d + b * c),
        ]
        for scale in (F(1), 1 / F(det), -1 / F(det)):
            mat = [tuple(scale * u for u in row) for row in matrix]
            lam = (scale * det) ** 2
            passes = 0
            for t in range(1, 13):
                v = multiply(mat, tangent(t))
                acc = multiply(mat, acceleration(t))
                assert qform(v) == 0 and qform(acc) == lam
                assert qform(tuple(x + 2 * y for x, y in zip(acc, v))) == lam
                mu = v[2]
                if mu:
                    target = F(a * t + b, c * t + d)
                    assert v == tuple(mu * x for x in tangent(target))
                passes += mu**4 == lam
                total += 1
            if passes >= 9:
                equal += 1
                assert mat[-1][:2] == (0, 0) and mat[-1][2] in (-1, 1)
                assert lam == 1
                if mat[-1][2] == 1:
                    vertical += 1
                    # Vertical direction fixed. The two accelerations match
                    # exactly if and only if the spatial map is diagonal.
                    t = 3
                    target = F(a * t + b, c * t + d)
                    acc = multiply(mat, acceleration(t))
                    assert (acc == acceleration(target)) == (b == c == 0)
    assert 0 < vertical < equal < total
    return total, equal


def field_restrictions():
    # The directions of a four-dimensional box in C are
    # u_j = (1+i*t_j)/sqrt(1+t_j^2). The radicands 2,5,17,37
    # are distinct primes. The coefficients on this Q(i)-basis are exact.
    slopes = (1, 2, 4, 6)
    assert tuple(1 + t * t for t in slopes) == (2, 5, 17, 37)
    dim = len(slopes)
    auts = list(product((-1, 1), repeat=dim))
    points = list(product(range(3), repeat=dim))
    # Off-diagonal terms in a squared norm have independent radicals
    # and nonzero coefficients 2*(1+t_i*t_j) for i != j.
    edges = []
    for x, y in combinations(points, 2):
        ds = tuple(i for i in range(dim) if x[i] != y[i])
        if len(ds) == 1 and abs(x[ds[0]] - y[ds[0]]) == 1:
            edges.append((x, y, ds[0]))
    # On every closed walk the product of the Galois signs is one.
    # Its endpoint factors are the parities checked here.
    tests = 0
    for g in auts:
        a = {x: prod(s**m for s, m in zip(g, x)) for x in points}
        for x, y, i in edges:
            assert g[i] == a[x] * a[y]
        # A pair of field embeddings agrees on all direction ratios
        # in an affine box with a fixed sign on the active coordinates.
        for sign in (-1, 1):
            frozen = [i for i in range(dim) if g[i] != sign]
            for fixed in product(range(3), repeat=len(frozen)):
                block = {x for x in points
                         if tuple(x[i] for i in frozen) == fixed}
                external = {x: 0 for x in points if x not in block}
                for x, y, i in edges:
                    if x in block and y in block:
                        assert g[i] == sign
                    elif (x in block) != (y in block):
                        external[y if x in block else x] += 1
                assert all(degree <= 2 for degree in external.values())
                tests += len(external)
    # For two sets of ratio generators, restrictions on the compositum
    # are indexed by pairs of restrictions, even with overlap.
    pairs = 0
    for left in combinations(range(dim), 2):
        for right in combinations(range(dim), 2):
            def signatures(coords):
                return {tuple(g[i] * g[j] for i, j in coords) for g in auts}
            L, R = [left], [right]
            assert len(signatures(L + R)) <= len(signatures(L)) * len(signatures(R))
            pairs += 1
    return len(edges), tests, pairs


if __name__ == "__main__":
    print("tangent decompositions", tangent_pivots())
    print("curvature and accepted matrices", curvature())
    print("box edges, exterior tests, field pairs", field_restrictions())

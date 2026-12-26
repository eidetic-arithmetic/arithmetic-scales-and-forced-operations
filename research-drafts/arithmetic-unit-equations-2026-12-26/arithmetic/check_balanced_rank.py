"""Exact finite tests for balanced-rank.tex using rational linear algebra."""

from fractions import Fraction as F
from itertools import product
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def outer(x, y):
    return [[a * b for b in y] for a in x]


def sum_matrices(matrices):
    return [[sum(xs) for xs in zip(*rows)] for rows in zip(*matrices)]


def frob(a, b):
    return sum(dot(row, col) for row, col in zip(a, b))


def projectors():
    """Project onto spans of disjoint blocks of a rational vector."""
    rng = Random(3137)
    pairs = tests = 0
    for _ in range(200):
        n = rng.randrange(3, 12)
        split = rng.randrange(1, n)
        left = [F(rng.randrange(1, 10)) if i < split else F(0) for i in range(n)]
        right = [F(0) if i < split else F(rng.randrange(1, 10)) for i in range(n)]
        proj = sum_matrices([outer(x, [a / dot(x, x) for a in x]) for x in (left, right)])
        assert frob(proj, proj) == 2
        m = rng.randrange(2, 9)
        rows, weights, residual = [], [], F(0)
        for _ in range(m):
            u, v = rng.randrange(-5, 6), rng.randrange(-5, 6)
            b = [F(rng.randrange(12)) for _ in range(n)]
            r = [u * x + v * y - z for x, y, z in zip(left, right, b)]
            scale = max(n, dot(b, b))
            rows.append(b)
            weights.append(F(1, scale))
            residual += dot(r, r) / n
        covariance = sum_matrices([outer(x, [y * w for y in x]) for x, w in zip(rows, weights)])
        trace = sum(covariance[i][i] for i in range(n))
        captured = frob(covariance, proj)
        assert 0 <= trace - captured <= residual
        assert captured ** 2 <= 2 * frob(covariance, covariance)
        for i in range(n):
            for j in range(i):
                # min(p_i,p_j) * max(p_i,p_j)^2 with common scale.
                # Clear radicals by applying Cauchy directly with
                # min(b_i,b_j) and max(b_i,b_j) / scale.
                s1 = sum(min(x[i], x[j]) for x in rows)
                s2 = sum(min(x[i], x[j]) * max(x[i], x[j]) ** 2 * w ** 2
                         for x, w in zip(rows, weights))
                assert covariance[i][j] ** 2 <= s1 * s2
                pairs += 1
        tests += 1
    return tests, pairs


def min_mass():
    tests = 0
    for x in product(range(5), repeat=7):
        # p_i = x_i / 11 when sum x_i^2 <= 121.
        if sum(a * a for a in x) > 121:
            continue
        ordered = sorted(x, reverse=True)
        cross = 2 * sum(i * y for i, y in enumerate(ordered))
        assert sum(x) ** 3 <= 27 * (11 + cross) * 11 ** 2
        assert sum(min(a, b) * max(a, b) ** 2
                   for i, a in enumerate(x) for j, b in enumerate(x) if i != j) <= 242 * sum(x)
        tests += 1
    return tests


def cancellation():
    tests = 0
    for values in product(range(4), repeat=4):
        for coeffs in product(range(-2, 3), repeat=4):
            loss = sum(a * abs(b) for a, b in zip(values, coeffs)) - abs(dot(values, coeffs))
            bound = 2 * sum(min(a, b) * max(abs(coeffs[i]), abs(coeffs[j]))
                            for i, a in enumerate(values) for j, b in enumerate(values) if i < j)
            assert loss <= bound
            tests += 1
    return tests


if __name__ == "__main__":
    print("Projection tests and pair estimates", *projectors())
    print("Nonnegative vectors", min_mass())
    print("Cancellations", cancellation())

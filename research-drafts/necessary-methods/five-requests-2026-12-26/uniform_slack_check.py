"""Exact toy checks for the construction in uniform-slack.tex.

Check the cyclic certificate, quadratic packing, probe ranks and numerical
bounds. The general proofs, number fields and rounding construction are outside
the scope of these checks.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def rank(columns):
    """Rank over Q of columns given as dictionaries of row coefficients."""
    pivots = {}
    for column in columns:
        vector = {row: Fraction(value) for row, value in column.items() if value}
        while vector:
            row = min(vector)
            coefficient = vector[row]
            if row not in pivots:
                pivots[row] = {key: value / coefficient for key, value in vector.items()}
                break
            for key, value in pivots[row].items():
                residual = vector.get(key, 0) - coefficient * value
                if residual:
                    vector[key] = residual
                else:
                    vector.pop(key, None)
    return len(pivots)


def cycle(vector):
    return vector[-1:] + vector[:-1]


def group_check(a):
    """Explore the semidirect product, including its quadratic base field."""
    n = 2**a + 1
    identity = (0, 0, 0, 0)

    def multiply(left, right):
        # Translation, then g exponent, then s exponent in the written word.
        x, y, j, flip = left
        u, v, k, other_flip = right
        if flip:
            u, v, k = v, u, -k
        return ((x + pow(2, j, n) * u) % n,
                (y + pow(2, -j, n) * v) % n,
                (j + k) % (2 * a), flip ^ other_flip)

    def generated(*letters):
        found = {identity}
        stack = [identity]
        while stack:
            current = stack.pop()
            for letter in letters:
                result = multiply(current, letter)
                if result not in found:
                    stack.append(result)
                    found.add(result)
        return found

    c, cp = (1, 0, 0, 0), (0, 1, 0, 0)
    g, s = (0, 0, 1, 0), (0, 0, 0, 1)
    d = (0, 0, a, 0)
    letters = (d, multiply(c, d), s, multiply(s, g))
    assert all(multiply(t, t) == identity for t in letters)
    order = len(generated(*letters))
    h1, h2 = generated(cp, g), generated(c, g)
    assert order == 4 * a * n**2
    assert order == 2 * len(generated(c, cp, g))
    assert order == 2 * n * len(h1) == 2 * n * len(h2)
    assert order == 2 * n**2 * len(h1 & h2)


def conjugation_check():
    # The degree-two tensor of [1:i] has rank one and satisfies x^2+y^2=0.
    # Gaussian integers here have exactly representable real and imaginary parts.
    tensor = (1, 1j, 1j, -1)
    assert tensor[0] + tensor[3] == 0 and tensor[0] * tensor[3] == tensor[1]**2
    assert tensor != tuple(z.conjugate() for z in tensor)
    real_tensor = (1, -2, -2, 4)
    assert real_tensor == tuple(z.conjugate() for z in real_tensor)


def trace_inverse(vector):
    n = len(vector)
    weights = [Fraction(n - 1 - 2 * j, 2 * n) for j in range(n)]
    return tuple(sum(weights[j] * vector[(i - j) % n] for j in range(n)) for i in range(n))


def trace_check(n):
    def double(vector):
        inverse = (n + 1) // 2
        return tuple(vector[(inverse * j) % n] for j in range(n))

    def difference(vector):
        return tuple(a - b for a, b in zip(vector, cycle(vector)))

    def extra_relation(vector):
        doubled = double(vector)
        return tuple(y - a - b for y, a, b in zip(vector, doubled, cycle(doubled)))

    basis = [tuple(int(j == i) for j in range(n)) for i in range(n)]
    for vector in basis:
        average = Fraction(sum(vector), n)
        assert difference(trace_inverse(vector)) == tuple(a - average for a in vector)

    # Orbit indicators span the vectors fixed by doubling.
    remaining = set(range(n))
    while remaining:
        start = min(remaining)
        orbit = {start}
        label = 2 * start % n
        while label != start:
            orbit.add(label)
            label = 2 * label % n
        remaining.difference_update(orbit)
        fixed = tuple(int(j in orbit) for j in range(n))
        assert double(fixed) == fixed
        assert extra_relation(trace_inverse(fixed)) == (0,) * n

    # Include the constant output Z as an unknown in the homogeneous equations.
    columns = [dict(enumerate(difference(v) + extra_relation(v))) for v in basis]
    columns.append(dict.fromkeys(range(n), 1))
    assert rank(columns) == n + 1


def packing_check(matrix):
    m, l = len(matrix), len(matrix[0])
    width = m * l
    positions = list(product(range(m), range(l)))

    def encode(a, b):
        return {a * r + b * s: matrix[r][s] for r, s in positions}

    packed = defaultdict(int)
    for sign, left, right in (
        (1, encode(1, m), encode(width, m * width)),
        (-1, encode(width, m), encode(1, m * width)),
    ):
        assert len(left) == len(right) == width
        for i, x in left.items():
            for j, y in right.items():
                packed[i + j] += sign * x * y

    expected = {
        r + m * s + width * u + m * width * v: matrix[r][s] * matrix[u][v] - matrix[r][v] * matrix[u][s]
        for (r, s), (u, v) in product(positions, repeat=2)
    }
    assert set(expected) == set(range(width**2))
    assert packed == expected


def monomials(variables, degree):
    if variables == 1:
        yield (degree,)
        return
    for exponent in range(degree + 1):
        for tail in monomials(variables - 1, degree - exponent):
            yield (exponent,) + tail


def probe_check(weights, degree):
    """Check the rank of the sum of Y^j A_j inside Sym^degree V."""
    m = len(weights)
    powers = [{(0,) * m: 1}]
    for _ in range(7):
        next_power = defaultdict(int)
        for exponent, coefficient in powers[-1].items():
            for j, weight in enumerate(weights):
                if weight:
                    shifted = exponent[:j] + (exponent[j] + 1,) + exponent[j + 1 :]
                    next_power[shifted] += coefficient * weight
        powers.append(next_power)

    def columns():
        for j, coefficients in enumerate(powers):
            for first in range(0, degree - j + 1, 8):
                for tail in monomials(m - 1, degree - j - first):
                    # Order rows by decreasing e0 exponent.
                    yield {
                        (-(first + shift[0]),) + tuple(a + b for a, b in zip(tail, shift[1:])): value
                        for shift, value in coefficients.items()
                    }

    if weights[0]:
        expected_rank = comb(degree + m - 1, m - 1)
    else:
        expected_rank = sum(comb(degree - a + m - 2, m - 2) for a in range(0, degree + 1, 8))
    assert rank(columns()) == expected_rank


def probe_size_check():
    for m in range(4, 17):
        M = comb(1025 * m - 1, m - 1)
        assert M >= 1024 ** (m - 1) >= m**14


def bounds_check():
    width = 2 + 11 + 12 + 13 * 5 + 4
    assert width <= 100
    k, D = 12, 150_000
    assert 2 * 7 * 100**2 + 2 <= D
    assert 4 * k * D <= 10**7
    kappa, epsilon = Fraction(1, 1000), Fraction(1, 100_000)
    assert 2 / (kappa**2 / 2 - 2 * epsilon**2) <= 5_000_000
    P = 12 * (k - 1)
    B = 12 + P
    E = 3 * B
    A = 30_000_000 * E
    T = 15 + 2 * P + 2 * k * (2 * B + A)
    assert T == 311_040_007_191
    error = Fraction(max(T + 2, E + A) * 2 * k * D, 10**20)
    assert error < Fraction(1, 64)
    assert Fraction(1, 7) + Fraction(1, 32) < Fraction(1, 4)
    assert Fraction(1, 8) + Fraction(1, 1024) < Fraction(1, 7)
    return error


def main():
    for a in (2, 3, 4, 5):
        group_check(a)
    conjugation_check()
    print("Group, fixed-field indices and conjugation checks passed.")

    for n in (1, 3, 5, 7, 9, 15):
        trace_check(n)
    print("Cyclic trace and kernel checks passed.")

    for m, l in ((1, 1), (2, 2), (2, 4), (3, 9)):
        packing_check([[((r * l + s)**2 + 3 * r - 2 * s) % 17 - 8 for s in range(l)] for r in range(m)])
        packing_check([[(2 * r - 3) * (s + 1) for s in range(l)] for r in range(m)])
    print("Mixed-radix packing checks passed.")

    for weights, degree in (
        ((0, 2, -3), 17),
        ((Fraction(-1, 2), 2, -3), 17),
        ((0, 2, 0, 0, 0, 0, 0, -3), 8),
        ((1, 2, 0, 0, 0, 0, 0, -3), 8),
    ):
        probe_check(weights, degree)
    probe_size_check()
    print("Symmetric-power probe ranks and sample dimension bounds passed.")

    print(f"Size and error bounds passed (exact error {bounds_check()}).")


if __name__ == "__main__":
    main()

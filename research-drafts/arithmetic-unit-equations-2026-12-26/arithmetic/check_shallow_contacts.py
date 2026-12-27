"""Exact checks of shallow contacts for rational binary unit equations."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt


@cache
def prime_support(value):
    """Prime divisors of a positive integer."""
    assert value > 0
    root = isqrt(value)
    if root > 1 and root * root == value:
        return prime_support(root)
    primes = set()
    candidate = 2
    while candidate * candidate <= value:
        if value % candidate == 0:
            primes.add(candidate)
            while value % candidate == 0:
                value //= candidate
        candidate = 3 if candidate == 2 else candidate + 2
    if value > 1:
        primes.add(value)
    return frozenset(primes)


def supported_primes(*values):
    primes = set()
    for z in values:
        primes.update(prime_support(abs(z.numerator)))
        primes.update(prime_support(z.denominator))
    return primes


def order(z, prime):
    numerator, denominator = z.as_integer_ratio()
    assert numerator != 0
    result = 0
    while numerator % prime == 0:
        numerator //= prime
        result += 1
    while denominator % prime == 0:
        denominator //= prime
        result -= 1
    return result


def contact(x, y, prime):
    first, second = order(x, prime), order(y, prime)
    if first == second == 0:
        mark, depth = None, 0
    elif first > 0 and second == 0:
        mark, depth = "0", first
    elif first == 0 and second > 0:
        mark, depth = "1", second
    else:
        assert first == second < 0
        mark, depth = "infinity", -first
    return first, second, mark, depth


def modular_rank(rows, prime):
    basis = {}
    for row in rows:
        reduced = [entry % prime for entry in row]
        for j in range(len(reduced)):
            entry = reduced[j]
            if entry == 0:
                continue
            if j not in basis:
                inverse = pow(entry, -1, prime)
                basis[j] = [value * inverse % prime for value in reduced]
                break
            reduced = [(value - entry * pivot) % prime
                       for value, pivot in zip(reduced, basis[j])]
    return len(basis)


def support_mask(row):
    return sum(1 << j for j, entry in enumerate(row) if entry)


def triangular_length(masks):
    masks = set(masks) - {0}

    @cache
    def longest(covered):
        residuals = {mask & ~covered for mask in masks} - {0}
        if not residuals:
            return 0
        smallest = min(residuals, key=lambda residual: (residual.bit_count(), residual))
        if smallest.bit_count() == 1:
            # Starting with a lone fresh coordinate displaces at most
            # the first row that introduced it in an optimal sequence.
            return 1 + longest(covered | smallest)
        return max(1 + longest(covered | residual) for residual in residuals)

    return longest(0)


def check_rational_contacts():
    height_limit = 40
    values = [Fraction(a, b) for b in range(1, height_limit + 1)
              for a in range(-height_limit, height_limit + 1)
              if a not in (0, b) and gcd(a, b) == 1]
    assert len(set(values)) == len(values)
    # The numerator of 1-x can be twice the original height bound.
    primes = [q for q in range(2, 2 * height_limit + 1) if prime_support(q) == {q}]
    rows = [[contact(x, 1 - x, q) for q in primes] for x in values]
    projected = [tuple((first + second) % 5 for first, second, _, _ in row)
                 for row in rows]
    shallow_depths = Counter()
    for row, residues in zip(rows, projected):
        for (first, second, mark, depth), residue in zip(row, residues):
            expected = -2 * depth if mark == "infinity" else depth
            assert first + second == expected
            assert bool(residue) == (depth % 5 != 0)
            if 1 <= depth <= 4:
                assert residue != 0
                shallow_depths[mark, depth] += 1
    assert set(shallow_depths) == {(mark, depth) for mark in ("0", "1", "infinity")
                                  for depth in range(1, 5)}
    rank_five = modular_rank(projected, 5)
    longest = triangular_length(map(support_mask, projected))
    assert longest <= rank_five

    squarefree_ranks = [modular_rank([[int(1 <= depth <= cutoff) for _, _, _, depth in row]
                                     for row in rows], 2)
                        for cutoff in range(1, 5)]
    # A nontrivial branch in the mask recursion, with a strict rank bound.
    triangle = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    assert triangular_length(map(support_mask, triangle)) == 2
    assert modular_rank(triangle, 5) == 3
    assert modular_rank(triangle, 2) == 2
    return len(values), len(primes), longest, rank_five, squarefree_ranks


def curve_add(left, right, coefficient):
    """Add on Y^2 = X^3 + coefficient*X + constant over Q."""
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    other_x, other_y = right
    if x == other_x:
        if y == -other_y:
            return None
        slope = (3 * x * x + coefficient) / (2 * y)
    else:
        slope = (other_y - y) / (other_x - x)
    new_x = slope * slope - x - other_x
    return new_x, slope * (x - new_x) - y


def first_multiples(a, b, point):
    assert 4 * a**3 + 27 * b**2 != 0
    point = tuple(map(Fraction, point))
    multiples = []
    current = None
    for _ in range(6):
        current = curve_add(current, point, a)
        assert current is not None
        X, Y = current
        assert Y * Y == X**3 + a * X + b
        multiples.append(current)
    assert len(set(multiples)) == 6
    return multiples


def check_cubic():
    multiples = first_multiples(0, -432 * 9**2, (36, -108))
    assert multiples[3][0] == Fraction(87948, 1369)
    assert multiples[3][0].denominator > 1
    samples = set()
    depth_three = []
    for X, Y in multiples:
        u, v = (324 + Y) / (6 * X), (324 - Y) / (6 * X)
        assert u**3 + v**3 == 9
        assert 108 / (u + v) == X
        assert 324 * (u - v) / (u + v) == Y
        x, y = u**3 / 9, v**3 / 9
        assert x + y == 1 and x * y != 0
        samples.add(x)
        for q in supported_primes(u, v) | {3}:
            first, second, _, depth = contact(x, y, q)
            expected = int(q == 3)
            assert first % 3 == second % 3 == expected
            if 1 <= depth <= 2:
                assert q == 3
            if q == 3:
                depth_three.append(depth)
    assert len(samples) == 6
    assert 2 in depth_three
    return depth_three


def check_quartic():
    multiples = first_multiples(-36, 0, (12, 36))
    assert multiples[1][0] == Fraction(25, 4)
    samples = set()
    projected_poles = set()
    for X, Y in multiples:
        x = X**2 / 36
        assert Y**2 == X * (X - 6) * (X + 6)
        assert x not in (0, 1)
        samples.add(x)
        t = x / (x - 1)
        assert 1 - t == 1 / (1 - x)
        # These factors cover x, 1-x, t, and 1-t, including their denominators.
        primes = supported_primes(X, X - 6, X + 6) | {2, 3}
        for q in primes - {2, 3}:
            _, _, mark, depth = contact(x, 1 - x, q)
            first, second, moved_mark, moved_depth = contact(t, 1 - t, q)
            assert depth % (2 if mark == "1" else 4) == 0
            assert moved_mark == {None: None, "0": "0", "1": "infinity", "infinity": "1"}[mark]
            assert moved_depth == depth
            assert moved_depth % (2 if moved_mark == "infinity" else 4) == 0
            assert (first + second) % 4 == 0
            if moved_mark == "infinity" and moved_depth == 2:
                projected_poles.add(q)
    assert len(samples) == 6
    assert 7 in projected_poles
    return sorted(projected_poles)


if __name__ == "__main__":
    count, primes, length, rank, incidence_ranks = check_rational_contacts()
    print(f"{count} rational rows on {primes} primes. F5 rank {rank}, triangular length {length}.")
    print(f"F2 shallow incidence ranks at cutoffs 1–4: {incidence_ranks}.")
    cubic_depths = check_cubic()
    print(f"Cubic multiples 1–6 verified. Depths at 3: {cubic_depths}. 4P is nonintegral.")
    quartic_poles = check_quartic()
    print(f"Quartic multiples 1–6 verified. Transformed depth-two good-prime poles: {quartic_poles}. "
          "2P is nonintegral.")
